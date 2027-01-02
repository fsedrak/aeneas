"""Exercise real CLI processes over ephemeral IPv4 loopback sockets."""
import socket
import struct
import subprocess
import sys
import tempfile

NODE = sys.argv[1]
HOST = "127.0.0.1"


def udp():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind((HOST, 0))
    s.settimeout(4)
    return s


def addr(s):
    return "%s:%s" % s.getsockname()


def run(*args):
    return subprocess.check_output([NODE, *args], text=True, timeout=6)


def start(*args):
    return subprocess.Popen([NODE, *args])


def stop(p):
    if p.poll() is None:
        p.kill()
    p.wait(timeout=5)


def coordinator(store, bind, *peers, lease=300):
    return start("coordinator", store, bind, str(lease), *peers)


def request(peer):
    b, source = peer.recvfrom(256)
    magic, job, value, token = struct.unpack("!4sIII", b)
    assert magic == b"AQ01" and token > 0
    return source, job, value, token


def reply(s, dest, job, value, token):
    s.sendto(struct.pack("!4sIII", b"AR01", job, value, token), dest)


def restart_case(store):
    run("submit", store, "7", "42")
    run("submit", store, "7", "999")
    with udp() as reserve:
        bind = addr(reserve)
    with udp() as peer, udp() as stranger:
        p = coordinator(store, bind, addr(peer))
        try:
            src, job, value, old = request(peer)
            assert (job, value, old) == (7, 42, 1)
        finally:
            stop(p)  # Lease durable, no reply.
        assert run("status", store) == "7 42 1 false\n"
        p = coordinator(store, bind, addr(peer))
        try:
            src, job, value, token = request(peer)
            assert token == 2
            reply(peer, src, job, value, old)
            reply(stranger, src, job, value, token)
            reply(peer, src, job, value+1, token)
            peer.sendto(b"AR01", src)
            peer.sendto(struct.pack("!4sIII",b"AR01",job,value,token) + b"x", src)
            # All of the above must leave the job pending. Drop the next
            # request as well to simulate a longer partition.
            assert request(peer)[3] == 3
            src, job, value, token = request(peer)
            assert token == 4
            for _ in range(3):
                reply(peer, src, job, value, token)
            assert p.wait(timeout=4) == 0
        finally:
            stop(p)
        assert run("status", store) == "7 42 4 true\n"
        run("coordinator", store, bind, "300", addr(peer))
        peer.settimeout(0.1)
        try:
            peer.recvfrom(256)
            raise AssertionError("completed job was sent again")
        except socket.timeout:
            pass


def reorder_case(store):
    with udp() as peer:
        for i in range(10):
            run("submit",store,str(i),str(i%2))
        p = coordinator(store, HOST+":0", addr(peer), lease=5000)
        try:
            pending = [request(peer) for _ in range(10)]
            assert {r[1] for r in pending} == set(range(10))
            for r in reversed(pending):
                reply(peer,*r)
                reply(peer,*r)
            assert p.wait(timeout=5) == 0
        finally:
            stop(p)
        assert run("status",store).splitlines() == [f"{i} {i%2} 1 true" for i in range(10)]


def workers_case(store):
    for i in range(16):
        run("submit",store,str(i),str(i+10))
    with udp() as a, udp() as b, udp() as c:
        workers = [addr(a),addr(b)]
        bind = addr(c)
    ps = [start("worker",w,bind) for w in workers]
    try:
        run("coordinator",store,bind,"500",*workers)
        assert all(p.poll() is None for p in ps)
        lines = run("status",store).splitlines()
        assert len(lines)==16
        for i,line in enumerate(lines):
            job,value,generation,done=line.split()
            assert (int(job),int(value),done)==(i,i+10,"true") and int(generation)>0
    finally:
        for p in ps:
            stop(p)


def failover_case(store):
    run("submit",store,"0","55")
    with udp() as silent:
        with udp() as a, udp() as b:
            live, bind = addr(a), addr(b)
        w = start("worker",live,bind)
        p = coordinator(store,bind,addr(silent),live,lease=500)
        try:
            assert request(silent)[1:] == (0,55,1)
            assert p.wait(timeout=5)==0
            assert run("status",store)=="0 55 2 true\n"
        finally:
            stop(p)
            stop(w)


for case in (restart_case, reorder_case, workers_case, failover_case):
    with tempfile.TemporaryDirectory() as store:
        case(store)
        print("passed",case.__name__)
