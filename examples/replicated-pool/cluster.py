"""Use only loopback. Tests control real crash-stop processes and durable directories."""
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import time

BIN = sys.argv[1]
def ports():
    sockets = []
    try:
        peers = []
        while len(peers) < 4:
            tcp = socket.socket()
            tcp.bind(("127.0.0.1",0))
            udp = socket.socket(socket.AF_INET,socket.SOCK_DGRAM)
            try:
                udp.bind(tcp.getsockname())
            except OSError:
                tcp.close()
                udp.close()
                continue
            sockets.extend([tcp,udp])
            peers.append("127.0.0.1:%s" % tcp.getsockname()[1])
        return peers
    finally:
        for s in sockets:
            s.close()

def wait(predicate, timeout=12):
    deadline = time.monotonic()+timeout
    while time.monotonic()<deadline:
        value = predicate()
        if value is not None and value is not False:
            return value
        time.sleep(.06)
    raise AssertionError("timed out: "+str(predicate))

def stop(p):
    if p is not None and p.poll() is None:
        p.kill()
        p.wait(timeout=5)

class Cluster:
    def __init__(self,root,with_worker=False):
        self.root=Path(root)
        self.addr=ports()
        self.group=",".join(self.addr[:3])
        self.procs=[None]*3
        self.worker=None
        self.work=[self.addr[3],"1500"] if with_worker else []
        for i in range(3):
            subprocess.run([BIN,"init",str(i),self.group,self.root/str(i)],check=True,timeout=4)

    def start(self,i,cut=""):
        assert self.procs[i] is None or self.procs[i].poll() is not None
        self.procs[i]=subprocess.Popen([BIN,"serve",str(i),self.group,self.root/str(i),*self.work],
                                       env=dict(os.environ,REPLICA_CUT=cut))
    def kill(self,i):
        stop(self.procs[i])

    def call(self,i,*args):
        r=subprocess.run([BIN,args[0],self.addr[i],*map(str,args[1:])],capture_output=True,
                         text=True,timeout=7)
        return r.stdout.strip() if r.returncode in (0,3) else None

    def leader(self,ids=(0,1,2)):
        def probe():
            active=[i for i in ids if (self.call(i,"status") or "").startswith("leader ")]
            if len(active)==1 and self.call(active[0],"get",99999)=="ABSENT":
                return active[0]
        return wait(probe)

    def close(self):
        for p in [*self.procs,self.worker]:
            stop(p)

def invalid(c):
    def refuse(*args):
        r=subprocess.run([BIN,*args],capture_output=True,timeout=3)
        assert r.returncode != 0, args
    # A restart may not silently turn a lost or misplaced voter into a fresh one.
    refuse("serve","0",c.group,c.root/"missing")
    refuse("serve","1",c.group,c.root/"0")
    refuse("serve","0",",".join(reversed(c.addr[:3])),c.root/"0")
    refuse("init","0",",".join([c.addr[0]]*3),c.root/"duplicate")
    refuse("init","0",c.group,c.root/"0")
    for i in range(3):
        c.start(i)
    leader=c.leader()
    other=(leader+1)%3
    assert c.call(other,"submit",42,1)=="NO_QUORUM"
    assert c.call(other,"get",42)=="NO_QUORUM"
    # Mismatched peer membership and truncated headers must not raise the promise.
    before=c.call(leader,"status").split()[1]
    host,port=c.addr[leader].split(":")
    for bad in (b"\x01", b"\x01"+b"\xff"*8+b"?"*256):
        with socket.create_connection((host,int(port)),timeout=2) as conn:
            conn.sendall(bad)
            conn.shutdown(socket.SHUT_WR)
            try:
                assert not conn.recv(1)
            except ConnectionResetError:
                pass
    assert c.call(leader,"status").split()[1]==before
    assert c.call(leader,"get",42)=="ABSENT"

def failover(c):
    for i in range(3):
        c.start(i)
    old=c.leader()
    assert c.call(old,"submit",7,42)=="OK 7 42 0 false"
    others=[i for i in range(3) if i!=old]
    os.kill(c.procs[old].pid,signal.SIGSTOP)
    try:
        new=c.leader(others)
        assert c.call(new,"get",7)=="OK 7 42 0 false"
        assert c.call(new,"submit",7,99)=="OK 7 42 0 false"
        assert c.call(new,"submit",8,11)=="OK 8 11 0 false"
    finally:
        os.kill(c.procs[old].pid,signal.SIGCONT)
    elected=c.leader()
    assert c.call(elected,"get",8)=="OK 8 11 0 false"
    for i in range(3):
        if i!=elected:
            c.kill(i)
    assert c.call(elected,"get",7)=="NO_QUORUM"
    assert c.call(elected,"submit",9,100)=="NO_QUORUM"
    c.kill(elected)
    for i in range(3):
        c.start(i)
    new=c.leader()
    assert c.call(new,"get",7)=="OK 7 42 0 false"
    assert c.call(new,"get",8)=="OK 8 11 0 false"
    assert c.call(new,"get",9)=="ABSENT"

def crash(c,stage):
    c.start(0,stage)
    c.start(1)
    assert c.leader([0,1])==0
    assert c.call(0,"submit",1,13) is None
    assert c.procs[0].wait(timeout=4)==86
    c.start(2)
    new=c.leader([1,2])
    expected="ABSENT" if stage=="local" else "OK 1 13 0 false"
    assert c.call(new,"get",1)==expected
    assert c.call(new,"submit",1,88)==("OK 1 88 0 false" if stage=="local" else expected)
    c.start(0)
    new=c.leader()
    assert c.call(new,"get",1)==("OK 1 88 0 false" if stage=="local" else expected)

def worker(c):
    for i in range(3):
        c.start(i)
    old=c.leader()
    assert c.call(old,"submit",5,77)=="OK 5 77 0 false"
    wait(lambda: c.call(old,"get",5)=="OK 5 77 1 false")
    c.kill(old)
    c.worker=subprocess.Popen([BIN,"worker",c.addr[3],c.group])
    new=c.leader([i for i in range(3) if i!=old])
    def done():
        line=c.call(new,"get",5) or ""
        if line.startswith("OK 5 77 ") and line.endswith(" true"):
            assert int(line.split()[3])>=2
            return line
    final=wait(done)
    c.start(old)
    # A completion chosen by the surviving pair must outlive their leader.
    c.kill(new)
    last=c.leader([i for i in range(3) if i!=new])
    assert c.call(last,"get",5)==final
    assert c.call(last,"submit",5,999)==final

for case in ("invalid","failover","local","chosen","worker"):
    with tempfile.TemporaryDirectory() as root:
        c=Cluster(root,case=="worker")
        try:
            if case=="invalid": invalid(c)
            elif case=="failover": failover(c)
            elif case=="worker": worker(c)
            else: crash(c,case)
            print("passed",case)
        finally:
            c.close()
