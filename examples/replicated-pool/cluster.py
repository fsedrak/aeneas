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


def legal(history, initial, expected):
    """Try all serializations that respect response-before-invocation."""
    if not history:
        return initial == expected
    for i, (start, end, value, result) in enumerate(history):
        if any(other[1] < start for other in history):
            continue
        after = initial if initial is not None else value
        if result == after and legal(history[:i]+history[i+1:], after, expected):
            return True
    return False


def concurrent(c):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier
    # Negative controls for stale reads, fabricated values and overwrites.
    assert not legal([(1,2,10,10),(3,4,None,None)], None, 10)
    assert not legal([(1,4,None,20),(2,3,10,10)], None, 10)
    assert not legal([(1,3,20,20)], 10, 20)
    assert legal([(1,5,None,None),(2,3,10,10)], None, 10)

    for i in range(3):
        c.start(i)
    leader = c.leader()

    def wave(node, key, initial):
        args = [None, 11, None, 22, 33, None]
        gate = Barrier(len(args), timeout=5)
        def call(value):
            gate.wait()
            start = time.monotonic_ns()
            line = (c.call(node, "get", key) if value is None else
                    c.call(node, "submit", key, value))
            end = time.monotonic_ns()
            if line == "ABSENT":
                assert value is None
                result = None
            else:
                assert line and line.startswith(f"OK {key} ") and line.endswith(" 0 false"), line
                result = int(line.split()[2])
            return start, end, value, result
        with ThreadPoolExecutor(max_workers=len(args)) as pool:
            history = list(pool.map(call, args))
        result = c.call(node, "get", key)
        final = int(result.split()[2])
        assert legal(history, initial, final), history
        return final

    winners = [wave(leader, key, None) for key in range(3)]
    c.kill(leader)
    new = c.leader([i for i in range(3) if i != leader])
    for key, prior in enumerate(winners):
        assert wave(new, key, prior) == prior
    c.start(leader)
    c.kill(new)
    # The rejoining replica has to learn the surviving voter's higher ballot.
    last = c.leader([i for i in range(3) if i != new])
    for key, prior in enumerate(winners):
        assert c.call(last, "get", key) == f"OK {key} {prior} 0 false"


def peer_rpc(c):
    import struct
    c.start(0)
    wait(lambda: c.call(0,"status"))
    host,port=c.addr[0].split(":")
    group=("v2|["+", ".join(c.addr[:3])+"]|").encode()+bytes([0])

    def send(op,ballot,body=b"",size=None):
        packet=(struct.pack(">BQ",op,ballot)+group+
                struct.pack(">I",len(body) if size is None else size)+body)
        with socket.create_connection((host,int(port)),timeout=2) as s:
            # A write boundary may land inside the ballot.
            s.sendall(packet[:5])
            s.sendall(packet[5:])
            s.shutdown(socket.SHUT_WR)
            reply=b""
            while True:
                try:
                    data=s.recv(4096)
                except ConnectionResetError:
                    break
                if not data:
                    break
                reply+=data
            if reply:
                assert reply.startswith(packet)
            return reply[len(packet):]

    def response(ok,h,l,log=b""):
        return struct.pack(">BQQI",ok,h,l,len(log))+log

    log=struct.pack(">IBIIQQ",7,0,42,0,0,0)
    # A complete prefix without EOF must time out before it can raise the promise.
    with socket.create_connection((host,int(port)),timeout=2) as conn:
        conn.sendall(struct.pack(">BQ",1,9000)+group+bytes(4))
        assert conn.recv(1)==b""
    assert send(1,300)==response(1,300,0)
    for op,b,body,size in [(1,0,b"",0),(4,400,b"",0),(1,400,log,29),
                          (2,300,b"",2**32-1),(2,300,b"X",1),
                          (2,300,log+b"x",29),(2,300,log+log,29),(2,300,log[:-1],29),(2,300,b"X"*29,29)]:
        assert send(op,b,body,size)==b""
    assert send(2,300,log)==response(1,300,300)
    assert send(2,300,b"")==response(0,300,300)
    assert send(3,300)==response(1,300,300)
    assert send(1,299)==response(0,300,300)
    assert send(1,600)==response(1,600,300,log)
    assert send(3,300)==response(0,600,300)
    c.kill(0)
    c.start(0)
    wait(lambda: c.call(0,"status"))
    assert send(1,900)==response(1,900,300,log)
    large=log*600
    assert send(2,900,large)==response(1,900,900)
    assert send(1,1200)==response(1,1200,900,large)


def peer_race(c):
    """Eight live callbacks compete for the same ballot on one voter."""
    import struct
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier
    c.start(0)
    wait(lambda: c.call(0,"status"))
    host,port=c.addr[0].split(":")
    group=("v2|["+", ".join(c.addr[:3])+"]|").encode()+bytes([0])

    def rpc(op,b,body=b"",barrier=None):
        request=struct.pack(">BQ",op,b)+group+struct.pack(">I",len(body))+body
        with socket.create_connection((host,int(port)),timeout=4) as conn:
            conn.sendall(request)
            if barrier is not None:
                barrier.wait(timeout=3)
            conn.shutdown(socket.SHUT_WR)
            with conn.makefile("rb") as stream:
                response=stream.read()
        assert response.startswith(request)
        header=response[len(request):len(request)+21]
        yes,h,l,n=struct.unpack(">BQQI",header)
        payload=response[len(request)+21:]
        assert len(payload)==n
        return yes,h,l,payload

    # Reserve ballots well above this isolated voter's election attempts.
    ballot=3000000
    assert rpc(1,ballot)==(1,ballot,0,b"")
    logs=[struct.pack(">IBIIQQ",7,0,v,0,0,0) for v in range(42,50)]
    gate=Barrier(len(logs))
    with ThreadPoolExecutor(max_workers=len(logs)) as pool:
        pending=[pool.submit(rpc,2,ballot,log,gate) for log in logs]
        answers=[f.result() for f in pending]
    assert sorted(answers)==[(0,ballot,ballot,b"")]*(len(logs)-1)+[(1,ballot,ballot,b"")],answers
    winner=logs[answers.index((1,ballot,ballot,b""))]
    c.kill(0)
    c.start(0)
    wait(lambda: c.call(0,"status"))
    assert rpc(1,2*ballot)==(1,2*ballot,ballot,winner)


def malformed_reply(c, mismatch=False):
    """A peer supplying an illegal accept payload cannot complete a round."""
    import struct
    host, port = c.addr[1].split(":")
    with socket.socket() as server:
        server.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        server.bind((host, int(port)))
        server.listen()
        server.settimeout(5)
        c.start(0)
        group = ("v2|[" + ", ".join(c.addr[:3]) + "]|").encode()+bytes([1])
        for phase in (1, 2):
            conn, _ = server.accept()
            with conn:
                conn.settimeout(2)
                with conn.makefile("rb") as stream:
                    op, ballot = struct.unpack(">BQ", stream.read(9))
                    assert op == phase and stream.read(len(group)) == group
                    assert stream.read(4) == bytes(4)
                    assert stream.read() == b""
                    echo = struct.pack(">BQ", op, ballot) + group + bytes(4)
                    if phase == 1:
                        reply = echo + struct.pack(">BQQI", 1, ballot, 0, 0)
                    elif mismatch:
                        # A valid-looking accept acknowledgment for a different voter.
                        wrong = echo[:-5] + bytes([2]) + echo[-4:]
                        reply = wrong + struct.pack(">BQQI", 1, ballot, ballot, 0)
                    else:
                        reply = echo + struct.pack(">BQQI", 1, ballot, ballot, 29) + bytes(29)
                    conn.sendall(reply[:3])
                    conn.sendall(reply[3:])
        assert c.call(0, "status").startswith("follower ")
        assert c.call(0, "get", 1) == "NO_QUORUM"
    c.start(2)
    leader = c.leader([0,2])
    assert c.call(leader, "submit", 1, 17) == "OK 1 17 0 false"

def retry_process(c, key, value=None):
    args = [BIN, "retry-get" if value is None else "retry-submit", c.group, str(key)]
    if value is not None:
        args.append(str(value))
    return subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def retry_result(p):
    line, err = p.communicate(timeout=16)
    assert p.returncode == 0 and line.count("\n") == 1, (p.returncode, line, err)
    return line.strip()


def retry_outage(c):
    c.start(0)
    wait(lambda: c.call(0,"status"))
    pending = [retry_process(c,17,42),retry_process(c,18)]
    try:
        time.sleep(1)
        assert all(p.poll() is None for p in pending), "minority returned a result"
        c.start(2)
        assert retry_result(pending[0]) == "STORED 17 42"
        assert retry_result(pending[1]) == "ABSENT"
    finally:
        for p in pending:
            stop(p)
    c.kill(0)
    c.kill(2)
    p = retry_process(c,17)
    try:
        time.sleep(.3)
        assert p.poll() is None
        c.start(1)
        c.start(2)
        assert retry_result(p) == "OK 17 42 0 false"
    finally:
        stop(p)


def retry_crash(c, stage):
    # Force an unanswered submit, then overlap its retries with reads and
    # competing proposals. Record one interval per logical client process.
    c.start(0, stage)
    c.start(1)
    assert c.leader([0,1]) == 0
    calls = []
    def launch(value):
        started = time.monotonic_ns()
        calls.append((started,value,retry_process(c,31,value)))
    def finish(item):
        started,value,p = item
        line = retry_result(p)
        end = time.monotonic_ns()
        if line == "ABSENT":
            assert value is None
            result = None
        else:
            fields = line.split()
            if value is None:
                assert fields[:2] == ["OK","31"] and fields[3:] == ["0","false"]
            else:
                assert fields[:2] == ["STORED","31"] and len(fields)==3
            result = int(fields[2])
        return started,end,value,result
    try:
        launch(11)
        assert c.procs[0].wait(timeout=6) == 86
        for v in [None,22,33,None]:
            launch(v)
        time.sleep(.25)
        assert all(p.poll() is None for _,_,p in calls)
        c.start(2)
        history = [finish(item) for item in calls]
        c.kill(1)
        c.start(0)
        launch(None)
        last = finish(calls[-1])
        history.append(last)
        assert legal(history,None,last[3]), history
        if stage=="chosen":
            assert last[3]==11
        assert not legal(history+[(last[1]+1,last[1]+2,None,None)],None,last[3])
    finally:
        for _,_,p in calls:
            stop(p)


def retry_bad_peer(c):
    # A clean EOF alone cannot authenticate a response for a different key.
    import struct
    host,port=c.addr[0].split(":")
    with socket.socket() as server:
        server.setsockopt(socket.SOL_SOCKET,socket.SO_REUSEADDR,1)
        server.bind((host,int(port)))
        server.listen()
        server.settimeout(4)
        p=retry_process(c,31,77)
        try:
            for bad in [b"",b"OK 31 77",b"ABSENT\n",b"OK 32 77 0 false\n",
                        b"OK 31 77 0 false\nEXTRA\n",b"NO_QUORUM\n",b"x"*257]:
                conn,_=server.accept()
                with conn:
                    conn.settimeout(3)
                    with conn.makefile("rb") as f:
                        assert f.read()==struct.pack(">BII",11,31,77)
                    conn.sendall(bad)
            assert p.poll() is None
            server.close()
            c.start(1)
            c.start(2)
            assert retry_result(p)=="STORED 31 77"
        finally:
            stop(p)


def server_connections(c):
    import struct
    from contextlib import ExitStack
    for i in range(3):
        c.start(i)
    leader = c.leader()
    host, port = c.addr[leader].split(":")
    endpoint = (host,int(port))
    packet = struct.pack(">BII",11,901,37)
    # Even a complete submit must wait for EOF. Other sockets progress
    # while a handler is waiting on its read timeout.
    with ExitStack() as stack:
        stalled = []
        for length in (0,1,8,9):
            conn = stack.enter_context(socket.create_connection(endpoint,timeout=3))
            conn.sendall(packet[:length])
            stalled.append(conn)
        start = time.monotonic()
        assert c.call(leader,"status").startswith("leader ")
        for conn in stalled:
            assert conn.recv(128) == b""
        assert time.monotonic()-start >= .15
    assert c.call(leader,"get",901) == "ABSENT"
    for data in (packet[:-1],packet+b"x",packet+packet,bytes([13])+packet[1:]):
        with socket.create_connection(endpoint,timeout=3) as conn:
            conn.sendall(data)
            conn.shutdown(socket.SHUT_WR)
            assert conn.recv(128) == b""
    assert c.call(leader,"get",901) == "ABSENT"
    with socket.create_connection(endpoint,timeout=3) as conn:
        for b in packet:
            conn.sendall(bytes([b]))
        conn.shutdown(socket.SHUT_WR)
        with conn.makefile("rb") as f:
            assert f.read() == b"OK 901 37 0 false\n"
    assert c.call(leader,"get",901) == "OK 901 37 0 false"


for case in ("peer_race","server_connections","retry_outage","retry_local","retry_chosen","retry_bad_peer","crossed_reply","malformed_reply","peer_rpc","concurrent","invalid","failover","local","chosen","worker"):
    with tempfile.TemporaryDirectory() as root:
        c=Cluster(root,case=="worker")
        try:
            if case=="peer_race": peer_race(c)
            elif case=="server_connections": server_connections(c)
            elif case=="retry_outage": retry_outage(c)
            elif case=="retry_bad_peer": retry_bad_peer(c)
            elif case in ("retry_local","retry_chosen"): retry_crash(c,case[6:])
            elif case=="crossed_reply": malformed_reply(c, True)
            elif case=="malformed_reply": malformed_reply(c)
            elif case=="peer_rpc": peer_rpc(c)
            elif case=="concurrent": concurrent(c)
            elif case=="invalid": invalid(c)
            elif case=="failover": failover(c)
            elif case=="worker": worker(c)
            else: crash(c,case)
            print("passed",case)
        finally:
            c.close()

def cli_cases():
    import struct
    with socket.socket() as server:
        server.bind(("127.0.0.1",0))
        endpoint = "%s:%s" % server.getsockname()
        server.listen()
        server.settimeout(5)
        for args, fields, line, code in [
            (["status"],(10,0,0),b"leader 2 1 0\n",0),
            (["submit","+0001","4294967295"],(11,1,2**32-1),b"OK 1 7 9 true\n",0),
            (["get","1"],(12,1,0),b"ABSENT\n",0),
            (["submit","1","2"],(11,1,2),b"NO_QUORUM\n",3),
            (["submit","1","2"],(11,1,2),b"ABSENT\n",1),
            (["get","1"],(12,1,0),b"OK 2 7 9 true\n",1),
            (["get","1"],(12,1,0),b"OK 1 7 9 true\nmore\n",1),
            (["status"],(10,0,0),b"leader 2 3 0\n",1),
            (["get","1"],(12,1,0),b"\xff\n",1),
        ]:
            with subprocess.Popen([BIN,args[0],endpoint,*args[1:]],
                                  stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
                with server.accept()[0] as conn:
                    conn.settimeout(3)
                    assert conn.makefile("rb").read(9)==struct.pack(">BII",*fields)
                    conn.sendall(line)
                out,err=p.communicate(timeout=6)
                assert (p.returncode,out)==(code,line if code!=1 else b""),(args,out,err)
        for args in [[],[b"\xff"],["status"],["submit",endpoint,"1"],["get",endpoint,"4294967296"],
                     ["get","bad","0"],["retry-get",",".join([endpoint]*3),"2"]]:
            p=subprocess.run([BIN,*args],capture_output=True,timeout=3)
            assert p.returncode==1 and not p.stdout and b"InvalidInput" in p.stderr
    print("passed cli_cases")

cli_cases()

def tcp_deadlines():
    from contextlib import ExitStack
    import struct
    with ExitStack() as stack:
        servers = []
        for _ in range(3):
            s = stack.enter_context(socket.socket())
            s.bind(("127.0.0.1", 0))
            s.listen()
            s.settimeout(8)
            servers.append(s)
        endpoints = ["%s:%s" % s.getsockname() for s in servers]
        packet = struct.pack(">BII", 12, 1, 0)
        with subprocess.Popen([BIN,"get",endpoints[0],"1"],
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
            with servers[0].accept()[0] as conn:
                conn.settimeout(3)
                with conn.makefile("rb") as f:
                    assert f.read() == packet
                start = time.monotonic()
                conn.sendall(b"ABSENT\n")
                out,err = p.communicate(timeout=10)
                assert time.monotonic()-start >= 4.5
                assert (p.returncode,out) == (1,b""),err
        with subprocess.Popen([BIN,"retry-get",",".join(endpoints),"1"],
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
            try:
                for i,server in enumerate(servers):
                    with server.accept()[0] as conn:
                        if i == 2:
                            assert time.monotonic()-start >= .05
                        conn.settimeout(3)
                        with conn.makefile("rb") as f:
                            assert f.read() == packet
                        conn.sendall(b"ABSENT\n" if i == 2 else b"NO_QUORUM\n")
                        start = time.monotonic()
                out,err = p.communicate(timeout=5)
                assert (p.returncode,out) == (0,b"ABSENT\n"),err
            finally:
                if p.poll() is None:
                    p.kill()
    print("passed tcp_deadlines")

tcp_deadlines()
