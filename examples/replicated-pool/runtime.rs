use super::*;
use std::{fs, panic::catch_unwind, path::PathBuf};

#[test]
fn all_majorities() {
    for mask in 0u32..8 {
        assert_eq!(
            quorum(mask & 1 != 0, mask & 2 != 0, mask & 4 != 0),
            mask.count_ones() >= 2
        );
    }
}

#[test]
fn term_matrix() {
    for h in [0, 1, 2, 99, u64::MAX] {
        for l in [0, h / 2, h] {
            for b in [0, 1, l, h, h.saturating_add(1), u64::MAX] {
                assert_eq!(advance(true, b, h, l), (h.max(b), l, b > h));
                let ok = b == h && b != l;
                assert_eq!(advance(false, b, h, l), (h, if ok { b } else { l }, ok));
                assert_eq!(prefer(b, l), b > l);
            }
        }
    }
}

fn dir(name: &str) -> PathBuf {
    let p = PathBuf::from(std::env::var_os("TEST_ROOT").unwrap()).join(name);
    fs::create_dir(&p).unwrap();
    p
}

#[test]
fn restart_fences_and_preserves_snapshot() {
    let root = dir("restart");
    let open = || Store::open(root.clone(), vec![1]);
    let mut s = open();
    assert!(!vote(&mut s, false, 1, &[]));
    assert!(vote(&mut s, true, 3, &[]));
    assert!(!vote(&mut s, true, 3, &[]));
    let log = [1; storage::ENTRY];
    assert!(vote(&mut s, false, 3, &log));
    assert!(!vote(&mut s, false, 3, &[]));
    assert!(vote(&mut s, true, 7, &[]));
    drop(s);
    fs::write(root.join("pending"), b"torn").unwrap();
    let mut s = open();
    assert_eq!(read_terms(&s), (7, 3));
    assert!(!vote(&mut s, false, 3, &[]));
    assert!(!vote(&mut s, true, 6, &[]));
    assert!(!vote(&mut s, false, 8, &[]));
    assert_eq!(s.log(), log);
    assert!(vote(&mut s, false, 7, &[2; storage::ENTRY]));
    drop(s);
    assert_eq!(open().log(), [2; storage::ENTRY]);
}

#[test]
fn exclusive_and_fail_closed() {
    let root = dir("bad");
    let open = || Store::open(root.clone(), vec![1]);
    let s = open();
    assert!(catch_unwind(open).is_err());
    drop(s);
    assert!(catch_unwind(|| Store::open(root.clone(), vec![2])).is_err());
    let file = root.join("vote");
    let mut bytes = fs::read(&file).unwrap();
    bytes[1] ^= 1;
    fs::write(&file, bytes).unwrap();
    assert!(catch_unwind(open).is_err());
    fs::write(&file, b"short").unwrap();
    assert!(catch_unwind(open).is_err());
}

#[test]
fn crash_boundaries() {
    if let Ok(dir) = std::env::var("VOTE_CHILD") {
        let mut s = Store::open(dir.into(), vec![8]);
        vote(&mut s, false, 7, &[2; storage::ENTRY]);
        panic!("missed crash cut");
    }
    for stage in ["written", "synced", "renamed", "durable"] {
        let root = dir(stage);
        let mut s = Store::open(root.clone(), vec![8]);
        assert!(vote(&mut s, true, 3, &[]));
        assert!(vote(&mut s, false, 3, &[1; storage::ENTRY]));
        assert!(vote(&mut s, true, 7, &[]));
        drop(s);
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "runtime::crash_boundaries"])
            .env("VOTE_CRASH", stage)
            .env("VOTE_CHILD", &root)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(86));
        let s = Store::open(root, vec![8]);
        // A process exit after rename leaves the live filesystem on the new image.
        let new = matches!(stage, "renamed" | "durable");
        assert_eq!(read_terms(&s), (7, if new { 7 } else { 3 }));
        assert_eq!(s.log(), [if new { 2 } else { 1 }; storage::ENTRY]);
    }
}

#[test]
fn byte_vectors() {
    let n = 0x0102030405060708;
    assert_eq!(wire::request(2, n), [2, 1, 2, 3, 4, 5, 6, 7, 8]);
    assert_eq!(
        wire::client(11, 0x01020304, 0x05060708),
        [11, 1, 2, 3, 4, 5, 6, 7, 8]
    );
    assert_eq!(&wire::snapshot(0x51503031, n, 7)[..4], b"QP01");
    assert_eq!(&wire::packet(0x41523031, 1, 2, 3)[..4], b"AR01");
    for b in [0, 1, n, u64::MAX] {
        for v in [0, 1, 0xabcdef01, u32::MAX] {
            assert_eq!(wire::unrequest(wire::request(1, b)), (1, b));
            assert_eq!(wire::unresponse(wire::response(1, b, !b, v)), (1, b, !b, v));
            assert_eq!(wire::unjob(wire::job(v, 2, !v, 1)), (v, 2, !v, 1));
            assert_eq!(wire::untimes(wire::times(b, !b)), (b, !b));
            assert_eq!(wire::unpacket(wire::packet(v, 2, 3, !v)), (v, 2, 3, !v));
            assert_eq!(wire::unsnapshot(wire::snapshot(v, b, !b)), (v, b, !b));
            assert_eq!(wire::unlength(wire::length(v)), (v,));
        }
    }
}
#[test]
fn validation_matrix() {
    for n in [0, 29, storage::MAX as u32] {
        assert!(wire::size_ok(n));
    }
    for n in [1, 28, 30, storage::MAX as u32 + 29, u32::MAX] {
        assert!(!wire::size_ok(n));
    }
    for op in 0..=255 {
        assert_eq!(wire::route(op, 5, true, true), (1..=3).contains(&op));
        assert_eq!(wire::route(op, 5, true, false), op == 2);
        assert!(!wire::route(op, 0, true, true));
        assert!(!wire::route(op, 5, false, true));
        assert_eq!(wire::valid_reply(2, 5, op, 5, 5, true), op <= 1);
    }
    assert!(!wire::valid_reply(1, 5, 1, 5, 5, true));
    assert!(!wire::valid_reply(1, 5, 1, 5, 0, false));
    assert!(!wire::valid_reply(2, 5, 1, 5, 4, true));
    assert!(!wire::valid_reply(3, 5, 1, 5, 5, false));
    assert!(!wire::valid_reply(3, 5, 1, 6, 5, true));
    assert!(!wire::valid_worker(true, 0x41513031, 7));
    assert!(!wire::valid_worker(false, 0x41513031, 0));
    assert!(wire::valid_worker(true, 0x41523031, 1));
}

#[test]
fn corrupt_but_mirrored() {
    let root = dir("corrupt");
    let open = || Store::open(root.clone(), vec![8]);
    drop(open());
    for (h, l, body) in [
        (1, 2, vec![]),
        (1, 0, vec![1; 29]),
        (2, 1, vec![3; 29]),
        (1, 1, vec![0; 28]),
    ] {
        let mut data = wire::snapshot(0x51503031, h, l).to_vec();
        data.push(8);
        data.extend(body);
        data.extend(data.iter().copied().map(wire::mirror).collect::<Vec<_>>());
        fs::write(root.join("vote"), data).unwrap();
        assert!(catch_unwind(open).is_err());
    }
}

#[test]
fn every_stream_split() {
    let group = b"test-voter-1";
    let payload = wire::job(5, 0, 77, 0);
    let mut log = payload.to_vec();
    log.extend(wire::times(0, 0));
    let head = wire::request(2, 91);
    let size = wire::length(29);
    let sent = framing::encode_request(&head, group, &size, &log);
    let answer = wire::response(1, 91, 91, 0);
    let reply = framing::encode_reply(&sent, &answer, &[]);
    for frame in [&sent, &reply] {
        for i in 0..=frame.len() {
            for j in i..=frame.len() {
                let mut got = Vec::new();
                for chunk in [&frame[..i], &frame[i..j], &frame[j..]] {
                    assert!(framing::feed(&mut got, chunk, frame.len()));
                }
                assert_eq!(&got, frame);
                assert!(!framing::feed(&mut got, &[1], frame.len()));
                assert_eq!(&got, frame);
            }
        }
    }
    let (h, n, p) = framing::request(&sent, group).unwrap();
    assert_eq!((h, n, p), (&head[..], &size[..], &log[..]));
    assert!(framing::request(&sent, b"test-voter-2").is_none());
    assert_eq!(framing::reply(&reply, &sent), Some((&answer[..], &[][..])));
    for i in 0..sent.len() {
        let mut altered = sent.clone();
        altered[i] ^= 1;
        assert!(framing::reply(&reply, &altered).is_none());
    }
}

#[test]
fn truncated_or_concatenated() {
    let log = vec![0; 29 * 600];
    let n = log.len() as u32;
    let sent = framing::encode_request(&wire::request(2, 99), b"group", &wire::length(n), &log);
    let parse = |x: &[u8]| {
        framing::request(x, b"group").is_some_and(|(_, len, p)| {
            framing::payload(p, wire::unlength(len.try_into().unwrap()).0)
        })
    };
    assert!(parse(&sent));
    for i in 0..sent.len() {
        assert!(!parse(&sent[..i]));
    }
    assert!(!parse(&[sent.as_slice(), &sent].concat()));
    let prep = framing::encode_request(&wire::request(1, 100), b"group", &wire::length(0), &[]);
    let reply = framing::encode_reply(&prep, &wire::response(1, 100, 99, n), &log);
    let valid = |x: &[u8]| {
        framing::reply(x, &prep)
            .is_some_and(|(h, p)| framing::payload(p, wire::unresponse(h.try_into().unwrap()).3))
    };
    assert!(valid(&reply));
    for i in 0..reply.len() {
        assert!(!valid(&reply[..i]));
    }
    assert!(!valid(&[reply.as_slice(), &reply].concat()));
    assert!(!framing::client(&[0; 10]));
    assert!(framing::client(&[0; 9]));
}

#[test]
fn publication_failures() {
    for stage in [
        "create_pending",
        "write_pending",
        "sync_pending",
        "replace_vote",
        "sync_parent",
    ] {
        let root = dir(stage);
        let mut s = Store::open(root.clone(), vec![8]);
        assert!(vote(&mut s, true, 7, &[]));
        storage::FAULT.set(stage);
        let failed = catch_unwind(std::panic::AssertUnwindSafe(|| {
            vote(&mut s, false, 7, &[1; storage::ENTRY])
        }));
        storage::FAULT.set("");
        assert!(failed.is_err(), "{stage} acknowledged");
        drop(s);
        if stage == "write_pending" {
            assert_eq!(fs::metadata(root.join("pending")).unwrap().len(), 7);
        }
        let s = Store::open(root, vec![8]);
        // A failed directory sync may leave the renamed image visible on a live OS.
        if stage == "sync_parent" {
            assert_eq!(read_terms(&s), (7, 7));
            assert_eq!(s.log(), [1; storage::ENTRY]);
        } else {
            assert_eq!(read_terms(&s), (7, 0));
            assert!(s.log().is_empty());
        }
    }
}

#[test]
fn pending_create_os_error() {
    let root = dir("blocked");
    let mut s = Store::open(root.clone(), vec![2]);
    fs::create_dir(root.join("pending")).unwrap();
    assert!(catch_unwind(std::panic::AssertUnwindSafe(|| vote(&mut s, true, 9, &[]))).is_err());
    drop(s);
    assert_eq!(read_terms(&Store::open(root, vec![2])), (0, 0));
}

mod io_cases {
    use super::*;
    use std::io::{self, ErrorKind, Read, Write};
    struct Device {
        data: Vec<u8>,
        at: usize,
        step: usize,
        interrupt: bool,
        fail: Option<usize>,
    }
    impl Device {
        fn new(data: Vec<u8>, step: usize, fail: Option<usize>) -> Self {
            Self {
                data,
                at: 0,
                step,
                interrupt: false,
                fail,
            }
        }
        fn permit(&mut self, len: usize) -> io::Result<usize> {
            self.interrupt = !self.interrupt;
            if self.interrupt {
                return Err(ErrorKind::Interrupted.into());
            }
            if self.fail == Some(self.at) {
                return Err(ErrorKind::TimedOut.into());
            }
            Ok(len
                .min(self.step)
                .min(self.fail.unwrap_or(usize::MAX) - self.at))
        }
    }
    impl Write for Device {
        fn write(&mut self, x: &[u8]) -> io::Result<usize> {
            let n = self.permit(x.len())?;
            self.data.extend_from_slice(&x[..n]);
            self.at += n;
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    impl Read for Device {
        fn read(&mut self, x: &mut [u8]) -> io::Result<usize> {
            let n = self.permit(x.len().min(self.data.len() - self.at))?;
            x[..n].copy_from_slice(&self.data[self.at..self.at + n]);
            self.at += n;
            Ok(n)
        }
    }
    #[test]
    fn partial_and_interrupted() {
        let data: Vec<u8> = (0..=100).collect();
        for step in 1..=data.len() + 1 {
            let mut w = Device::new(vec![], step, None);
            assert!(adapters::write_all(&mut port::Port::new(&mut w), &data));
            assert_eq!(w.data, data);
            let mut r = Device::new(w.data, step, None);
            assert_eq!(port::receive(&mut r, data.len()).unwrap(), data);
            let mut r = Device::new(data.clone(), step, None);
            assert!(port::receive(&mut r, data.len() - 1).is_err());
        }
        let mut zero = Device::new(vec![], 0, None);
        assert!(!adapters::write_all(&mut port::Port::new(&mut zero), &data));
        assert!(adapters::write_all(&mut port::Port::new(&mut zero), &[]));
    }
    #[test]
    fn every_fault_offset() {
        let data: Vec<u8> = (0..=100).collect();
        for i in 0..=data.len() {
            let mut r = Device::new(data.clone(), 7, Some(i));
            assert_eq!(
                port::receive(&mut r, data.len()).unwrap_err().kind(),
                ErrorKind::TimedOut
            );
            let mut w = Device::new(vec![], 11, Some(i));
            let ok = adapters::write_all(&mut port::Port::new(&mut w), &data);
            assert_eq!(ok, i == data.len());
            assert_eq!(w.data, data[..i]);
        }
    }
    struct Socket {
        n: usize,
        closed: usize,
        ok: bool,
    }
    impl adapters::Sink for Socket {
        fn put(&mut self, _: &[u8]) -> adapters::Count {
            adapters::Count::Wrote(self.n)
        }
    }
    impl adapters::Socket for Socket {
        fn close_write(&mut self) -> bool {
            self.closed += 1;
            self.ok
        }
    }
    #[test]
    fn shutdown_gate() {
        for n in [0, 1, 5, 6, usize::MAX] {
            for ok in [false, true] {
                let mut s = Socket { n, closed: 0, ok };
                let complete = n == 1 || n == 5;
                assert_eq!(adapters::transmit(&mut s, b"hello"), complete && ok);
                assert_eq!(s.closed, usize::from(complete));
            }
        }
    }
    #[test]
    fn datagram_gate() {
        for n in 0..=17 {
            assert_eq!(adapters::datagram(n, true), n == 16);
            assert!(!adapters::datagram(n, false));
        }
    }
}

mod retry_cases {
    use super::retry::{self, Exchange, Output, Reply};
    struct Script {
        attempts: usize,
        losses: usize,
        leader: u8,
        cmd: Option<u32>,
    }
    impl Exchange for Script {
        fn attempt(&mut self, peer: u8, key: u32, submit: Option<u32>) -> Reply {
            assert_eq!(key, 37);
            assert_eq!(submit, self.cmd);
            assert_eq!(peer as usize, self.attempts % 3);
            assert!(self.attempts < self.losses + 3);
            self.attempts += 1;
            if self.attempts <= self.losses || peer != self.leader {
                match self.attempts % 3 {
                    0 => Reply::Found(38, 999, 0, true),
                    1 if submit.is_some() => Reply::Absent,
                    _ => Reply::Pending,
                }
            } else {
                Reply::Found(key, 81, 7, true)
            }
        }
    }
    #[test]
    fn all_leaders_after_loss() {
        for losses in 0..=128 {
            for leader in 0..=2 {
                for cmd in [None, Some(99)] {
                    let mut script = Script {
                        attempts: 0,
                        losses,
                        leader,
                        cmd,
                    };
                    match (cmd, retry::run(&mut script, 37, cmd)) {
                        (None, Output::Row(37, 81, 7, true))
                        | (Some(99), Output::Stored(37, 81)) => (),
                        _ => panic!("lost winning value or exposed stale metadata"),
                    }
                    assert!(script.attempts > losses && script.attempts <= losses + 3);
                }
            }
        }
    }
    #[test]
    fn reject_crossed_or_incomplete() {
        for cmd in [None, Some(0), Some(u32::MAX)] {
            assert!(retry::observe(0, cmd, Reply::Pending).is_none());
            assert!(retry::observe(0, cmd, Reply::Found(1, 0, 0, false)).is_none());
            assert_eq!(
                retry::observe(0, cmd, Reply::Absent).is_some(),
                cmd.is_none()
            );
        }
        assert!(matches!(
            retry::observe(0, None, Reply::Absent),
            Some(Output::Absent)
        ));
        for token in [0, 1, u32::MAX] {
            for done in [true, false] {
                assert!(matches!(
                    retry::observe(0, Some(0), Reply::Found(0, 1, token, done)),
                    Some(Output::Stored(0, 1))
                ));
            }
        }
    }
}

#[test]
fn client_arguments() {
    use cli::{request, Request::*};
    assert!(matches!(request(b"status", 3, b"", b""), Some(Status)));
    for (word, r) in [("get", false), ("retry-get", true)] {
        for k in [0, 1, 42, u32::MAX] {
            let id = format!("+000{k}");
            assert!(
                matches!(request(word.as_bytes(),4,id.as_bytes(),b""),Some(Get(a,x)) if (a,x)==(r,k))
            );
            let write = if r { "retry-submit" } else { "submit" };
            assert!(
                matches!(request(write.as_bytes(),5,id.as_bytes(),b"4294967295"),Some(Submit(a,x,u32::MAX)) if (a,x)==(r,k))
            );
        }
    }
    for word in [
        "get",
        "retry-get",
        "submit",
        "retry-submit",
        "status",
        "GET",
        "get ",
        "",
        "submitx",
    ] {
        for n in 0..8 {
            let expected = match word {
                "get" | "retry-get" => 4,
                "submit" | "retry-submit" => 5,
                "status" => 3,
                _ => 99,
            };
            assert_eq!(
                request(word.as_bytes(), n, b"1", b"2").is_some(),
                n == expected
            );
        }
    }
    for bad in [
        "",
        "+",
        "++1",
        "-1",
        "1 ",
        " 1",
        "0x1",
        "1_2",
        "1\0",
        "2\n",
        "９",
        "4294967296",
        "18446744073709551616",
    ] {
        assert!(request(b"get", 4, bad.as_bytes(), b"").is_none());
        assert!(request(b"retry-submit", 5, b"1", bad.as_bytes()).is_none());
    }
}

#[test]
fn client_rows() {
    use cli::{response, Response::*};
    for op in [11, 12] {
        for k in [0, 1, 256, u32::MAX] {
            for v in [0, 42, u32::MAX] {
                for d in [true, false] {
                    let line = format!("OK {k} {v} 4294967295 {d}\n");
                    let s = line.as_bytes();
                    assert!(
                        matches!(response(s,op,k),Some(Found(x,y,u32::MAX,z)) if (x,y,z)==(k,v,d))
                    );
                    assert!(response(s, op, !k).is_none());
                    for i in 0..s.len() {
                        assert!(response(&s[..i], op, k).is_none());
                    }
                }
            }
        }
        assert!(matches!(response(b"NO_QUORUM\n", op, 1), Some(NoQuorum)));
        for bad in [
            "OK 1 2 3 true\r\n",
            "OK 1 2 3 true\n\n",
            "OK 1 2 3 true\nABSENT\n",
            "OK 1 2 3 True\n",
            "OK 1 2 3 0\n",
            "OK 1 2 3 true \n",
            "OK 1  2 3 false\n",
            "OK 1 +2 3 false\n",
            "OK 1 4294967296 0 true\n",
            "OK 1 2 4294967296 true\n",
            "OK 1 2 3\ttrue\n",
            "NO_QUORUM!\n",
        ] {
            assert!(response(bad.as_bytes(), op, 1).is_none(), "{bad:?}");
        }
    }
    for op in 0..=255 {
        assert_eq!(
            matches!(response(b"ABSENT\n", op, 1), Some(Absent)),
            op == 12
        );
        assert_eq!(
            response(b"OK 1 2 3 true\n", op, 1).is_some(),
            op == 11 || op == 12
        );
    }
    for n in [256, 257] {
        let line = format!("OK {}1 2 3 true\n", "0".repeat(n - 14));
        assert_eq!(line.len(), n);
        assert_eq!(response(line.as_bytes(), 12, 1).is_some(), n == 256);
    }
}

#[test]
fn client_status() {
    use cli::{response, Response::Status};
    assert!(matches!(
        response(b"leader 18446744073709551615 1 65536\n", 10, 0),
        Some(Status(true, u64::MAX, 1, 65536))
    ));
    assert!(matches!(
        response(b"follower 0 0 0\n", 10, 0),
        Some(Status(false, 0, 0, 0))
    ));
    for bad in [
        "leader 1 2 0\n",
        "follower 1 1 65537\n",
        "leader 18446744073709551616 0 0\n",
        "leader 0 0 0\n!",
        "leader 0 0 0",
        "candidate 1 0 0\n",
        "NO_QUORUM\n",
        "ABSENT\n",
    ] {
        assert!(response(bad.as_bytes(), 10, 0).is_none());
    }
}

fn parsed_address(s: &str) -> Option<std::net::SocketAddr> {
    match cli::dispatch(b"status", 3, s.as_bytes(), b"", b"")? {
        cli::Plan::Once(a, 10, 0, 0) => Some(bridge::socket(a)),
        _ => panic!("status routed as a data command"),
    }
}

#[test]
fn endpoint_agreement() {
    for host in [
        "0.0.0.0",
        "1.2.3.4",
        "255.255.255.255",
        "[::]",
        "[::1]",
        "[fAbC::1234]",
        "[1:2:3:4:5:6:7:8]",
        "[1:2:3:4:5:6:7::]",
        "[::ffff:192.0.2.1]",
        "[fe80::1%4294967295]",
        "[::127.0.0.1%23]",
        "[1:2:3:4:5:6:255.255.255.255]",
    ] {
        for port in ["0", "1", "00042", "65535"] {
            let addr = format!("{host}:{port}");
            assert_eq!(parsed_address(&addr), Some(addr.parse().unwrap()), "{addr}");
        }
    }
    for n in 0..=255 {
        let s = format!("{n}.0.1.255:42");
        assert_eq!(parsed_address(&s), Some(s.parse().unwrap()));
    }
    for left in 0..=8 {
        for right in 0..=8 {
            let s = format!(
                "[{}::{}]:42",
                vec!["abc"; left].join(":"),
                vec!["1"; right].join(":")
            );
            assert_eq!(parsed_address(&s), s.parse().ok(), "{s}");
        }
    }
}

#[test]
fn reject_bad_endpoints() {
    for s in [
        "",
        "127.0.0.1",
        "127.0.0:1",
        "1.2.3.4.5:6",
        "01.2.3.4:1",
        "256.1.2.3:4",
        "1.2.3.4:65536",
        "1.2.3.4:+1",
        "1.2.3.4:1\0",
        "1.2.3.4:1,",
        "localhost:1",
        "[:::1]:2",
        "[::1::]:1",
        "[1:2:3]:1",
        "[::gg]:1",
        "[::12345]:2",
        "[::1%]:1",
        "[::1%4294967296]:1",
        "[::1%en0]:1",
        "[::1]1",
        "::1:1",
        "[::1]:",
        "[::1]:1 ",
        "[::1.2.3.4:1]:2",
        "[1:2:3:4:5:6:7:1.2.3.4]:2",
        "[1:2:3:4:5:6::1.2.3.4]:2",
    ] {
        assert!(parsed_address(s).is_none(), "{s:?}");
    }
}

#[test]
fn dispatch_routes() {
    for s in [
        "1.2.3.4:1",
        "1.2.3.4:1,1.2.3.4:2",
        "[::1]:1,[0:0:0:0:0:0:0:1]:01,[::2]:1",
        "[::1]:2,[::2]:2,[::1]:2",
        "[::1]:1,[::2]:1,[::2]:1",
        "[::1]:1,[::2]:1,[::3]:0",
        "[::]:1,[::2]:1,[::3]:1",
        "[::1]:1,[::2]:1,[::3]:1,[::4]:1",
    ] {
        assert!(cli::peers(s.as_bytes()).is_none(), "{s}");
    }
    let group = b"127.0.0.1:1,[fe80::1%23]:2,[fe80::1%24]:3";
    assert!(cli::dispatch(b"get", 4, group, b"7", b"").is_none());
    for (word, n, v) in [("retry-get", 4, None), ("retry-submit", 5, Some(9))] {
        let Some(cli::Plan::Retry(g, 7, cmd)) =
            cli::dispatch(word.as_bytes(), n, group, b"7", b"9")
        else {
            panic!()
        };
        assert_eq!(cmd, v);
        for i in 0..=255 {
            assert_eq!(
                cli::route(g, i).map(|a| (a.port, a.scope)),
                match i {
                    0 => Some((1, 0)),
                    1 => Some((2, 23)),
                    2 => Some((3, 24)),
                    _ => None,
                }
            );
        }
    }
}

struct Capture(Vec<u8>);
impl cli::Sink for Capture {
    fn byte(&mut self, b: u8) {
        self.0.push(b)
    }
}
#[test]
fn output_bytes() {
    use cli::Response::*;
    for n in [0, 1, 9, 10, 99, 100, 1000, u32::MAX as u64, u64::MAX] {
        for d in [false, true] {
            let k = n as u32;
            let role = if d { "leader" } else { "follower" };
            for (r, code, msg) in [
                (Status(d, n, n, 1), 0, format!("{role} {n} {n} 1\n")),
                (Found(k, 2, 3, d), 0, format!("OK {k} 2 3 {d}\n")),
                (NoQuorum, 3, "NO_QUORUM\n".into()),
                (Absent, 0, "ABSENT\n".into()),
            ] {
                let mut out = Capture(vec![]);
                assert_eq!(cli::display(&mut out, r), code);
                assert_eq!(out.0, msg.as_bytes());
                cli::stored(&mut out, k, 7);
                assert_eq!(out.0, format!("{msg}STORED {k} 7\n").as_bytes());
            }
        }
    }
}

#[derive(Default)]
struct Scripted {
    replies: std::collections::VecDeque<Option<Vec<u8>>>,
    calls: Vec<(std::net::SocketAddr, [u8; 9])>,
    pauses: Vec<usize>,
}
impl bridge::Channel for Scripted {
    fn exchange(&mut self, a: std::net::SocketAddr, p: [u8; 9]) -> Option<Vec<u8>> {
        self.calls.push((a, p));
        self.replies.pop_front().expect("unexpected extra RPC")
    }
    fn pause(&mut self) {
        self.pauses.push(self.calls.len())
    }
}

#[test]
fn concrete_retry() {
    let group = "1.2.3.4:123,[fe80::1%17]:65535,[::ffff:10.20.30.40]:3";
    for n in 0..=18 {
        for (word, argc, op, v, stdout) in [
            ("retry-get", 4, 12, 0, "OK 42 999 8 true\n"),
            ("retry-submit", 5, 11, 257, "STORED 42 999\n"),
        ] {
            let mut io = Scripted::default();
            for i in 0..n {
                io.replies.push_back(match i % 5 {
                    0 => None,
                    1 => Some(b"NO_QUORUM\n".to_vec()),
                    2 => Some(b"OK 43 999 8 true\n".to_vec()),
                    3 => Some(vec![0xff; 257]),
                    _ => Some(if op == 11 {
                        b"ABSENT\n".to_vec()
                    } else {
                        b"OK 42".to_vec()
                    }),
                });
            }
            io.replies.push_back(Some(b"OK 42 999 8 true\n".to_vec()));
            let p = cli::dispatch(word.as_bytes(), argc, group.as_bytes(), b"42", b"257");
            let (code, line, io) = bridge::run(io, p);
            assert_eq!(code, 0);
            assert_eq!(line, stdout.as_bytes());
            assert_eq!(io.calls.len(), n + 1);
            assert_eq!(io.pauses, (2..=n).step_by(3).collect::<Vec<_>>());
            for (i, (a, b)) in io.calls.iter().enumerate() {
                assert_eq!(*a, group.split(',').nth(i % 3).unwrap().parse().unwrap());
                assert_eq!(wire::unclient(*b), (op, 42, v));
            }
        }
    }
}

#[test]
fn concrete_driver_errors() {
    use retry::Exchange;
    let (code, line, io) = bridge::run(Scripted::default(), None);
    assert_eq!((code, line), (1, vec![]));
    let mut c = bridge::Client { io, group: None };
    assert!(matches!(c.attempt(0, 1, None), retry::Reply::Pending));
    c.group = cli::peers(b"1.2.3.4:1,[::1]:2,[fe80::1%5]:3");
    assert!(c.group.is_some());
    for i in 3..=255 {
        assert!(matches!(c.attempt(i, 1, None), retry::Reply::Pending));
    }
    assert!(c.io.calls.is_empty() && c.io.pauses.is_empty());
    for (reply, code, expected) in [
        (None, 1, ""),
        (Some(""), 1, ""),
        (Some("OK 2 3 4 true\n"), 1, ""),
        (Some("ABSENT\n"), 0, "ABSENT\n"),
        (Some("NO_QUORUM\n"), 3, "NO_QUORUM\n"),
    ] {
        let mut io = Scripted::default();
        io.replies.push_back(reply.map(|s| s.as_bytes().to_vec()));
        let (exit, out, io) = bridge::run(io, cli::dispatch(b"get", 4, b"[::1]:2", b"1", b""));
        assert_eq!(exit, code);
        assert_eq!(out, expected.as_bytes());
        assert_eq!(
            io.calls,
            vec![("[::1]:2".parse().unwrap(), wire::client(12, 1, 0))]
        );
    }
}

#[test]
fn vec_sink_preserves_prefix() {
    let mut out = vec![1, 2, 3];
    for i in 0..=255 {
        cli::Sink::byte(&mut out, i)
    }
    assert_eq!(&out[..3], &[1, 2, 3]);
    assert_eq!(out[3..], (0..=255).collect::<Vec<_>>());
    let status = cli::Response::Status(false, u64::MAX, u64::MAX, 65536);
    assert_eq!(cli::display(&mut out, status), 0);
    assert_eq!(
        &out[259..],
        b"follower 18446744073709551615 18446744073709551615 65536\n"
    );
}

mod tcp_tests {
    use super::*;
    use adapters::{Count, Input};
    use bridge::Channel;
    use std::{collections::VecDeque, net::SocketAddr};

    enum Call {
        Connect(u16, bool),
        ReadTimeout(bool),
        WriteTimeout(bool),
        Nodelay(bool),
        Put(usize, Count),
        Close(bool),
        Read(Input),
        Release,
        Pause,
    }
    use Call::*;
    struct Script(VecDeque<Call>);
    impl Script {
        fn next(&mut self) -> Call {
            self.0.pop_front().expect("unexpected TCP operation")
        }
    }
    impl tcp::System for Script {
        fn connect(&mut self, a: SocketAddr, ms: u64) -> bool {
            let Connect(port, ok) = self.next() else {
                panic!()
            };
            assert_eq!(a, SocketAddr::from(([127, 0, 0, 1], port)));
            assert_eq!(ms, 2000);
            ok
        }
        fn read_timeout(&mut self, ms: u64) -> bool {
            assert_eq!(ms, 5000);
            let ReadTimeout(ok) = self.next() else {
                panic!()
            };
            ok
        }
        fn write_timeout(&mut self, ms: u64) -> bool {
            assert_eq!(ms, 5000);
            let WriteTimeout(ok) = self.next() else {
                panic!()
            };
            ok
        }
        fn nodelay(&mut self, b: bool) -> bool {
            assert!(b);
            let Nodelay(ok) = self.next() else { panic!() };
            ok
        }
        fn release(&mut self) {
            assert!(matches!(self.next(), Release))
        }
        fn sleep(&mut self, ms: u64) {
            assert_eq!(ms, 60);
            assert!(matches!(self.next(), Pause))
        }
    }
    const REQUEST: [u8; 9] = [12, 0, 0, 0, 1, 0, 0, 0, 0];
    impl adapters::Sink for Script {
        fn put(&mut self, bytes: &[u8]) -> Count {
            let Put(offset, result) = self.next() else {
                panic!()
            };
            assert_eq!(bytes, &REQUEST[offset..]);
            result
        }
    }
    impl adapters::Socket for Script {
        fn close_write(&mut self) -> bool {
            let Close(ok) = self.next() else { panic!() };
            ok
        }
    }
    impl adapters::Source for Script {
        fn get(&mut self) -> Input {
            let Read(result) = self.next() else { panic!() };
            result
        }
    }
    fn setup(port: u16) -> Vec<Call> {
        vec![
            Connect(port, true),
            ReadTimeout(true),
            WriteTimeout(true),
            Nodelay(true),
        ]
    }
    fn check(calls: Vec<Call>, expected: Option<Vec<u8>>) {
        let mut io = tcp::Tcp(Script(calls.into()));
        assert_eq!(
            io.exchange("127.0.0.1:1".parse().unwrap(), REQUEST),
            expected
        );
        assert!(io.0 .0.is_empty());
    }
    #[test]
    fn setup_failures() {
        for (i, fail) in [
            Connect(1, false),
            ReadTimeout(false),
            WriteTimeout(false),
            Nodelay(false),
        ]
        .into_iter()
        .enumerate()
        {
            let mut calls = setup(1);
            calls.truncate(i);
            calls.push(fail);
            if i != 0 {
                calls.push(Release)
            }
            check(calls, None);
        }
    }
    #[test]
    fn split_and_interrupt() {
        for n in 1..9 {
            for k in 1..7 {
                let mut calls = setup(1);
                let b = b"ABSENT\n";
                calls.extend([
                    Put(0, Count::Wrote(n)),
                    Put(n, Count::Interrupted),
                    Put(n, Count::Wrote(9 - n)),
                    Close(true),
                    Read(Input::Chunk(b[..k].to_vec())),
                    Read(Input::Interrupted),
                    Read(Input::Chunk(b[k..].to_vec())),
                    Read(Input::Eof),
                    Release,
                ]);
                check(calls, Some(b.to_vec()));
            }
        }
    }
    #[test]
    fn send_failures() {
        for n in 0..9 {
            for c in [Count::Wrote(0), Count::Wrote(10 - n), Count::Failed] {
                let mut calls = setup(1);
                if n > 0 {
                    calls.push(Put(0, Count::Wrote(n)))
                }
                calls.extend([Put(n, c), Release]);
                check(calls, None);
            }
        }
        let mut calls = setup(1);
        calls.extend([Put(0, Count::Wrote(9)), Close(false), Release]);
        check(calls, None);
    }
    #[test]
    fn reply_limit() {
        for n in 255..=257 {
            let mut calls = setup(1);
            calls.extend([
                Put(0, Count::Wrote(9)),
                Close(true),
                Read(Input::Chunk(vec![1; 254])),
                Read(Input::Chunk(vec![1; n - 254])),
            ]);
            if n <= 256 {
                calls.push(Read(Input::Eof))
            }
            calls.push(Release);
            check(calls, (n <= 256).then(|| vec![1; n]));
        }
    }
    #[test]
    fn retry_after_timeout() {
        let group = b"127.0.0.1:1,127.0.0.1:2,127.0.0.1:3";
        for n in 0..=12 {
            let mut calls = vec![];
            for i in 0..=n {
                if i % 3 == 2 {
                    calls.push(Pause)
                }
                calls.extend(setup(i % 3 + 1));
                let line = if i == n {
                    b"ABSENT\n".to_vec()
                } else {
                    b"OK 1 7 9 true\n".to_vec()
                };
                calls.extend([
                    Put(0, Count::Wrote(9)),
                    Close(true),
                    Read(Input::Chunk(line)),
                    Read(if i == n { Input::Eof } else { Input::Failed }),
                    Release,
                ]);
            }
            let (code, out, tcp::Tcp(Script(left))) = bridge::run(
                tcp::Tcp(Script(calls.into())),
                cli::dispatch(b"retry-get", 4, group, b"1", b""),
            );
            assert_eq!((code, out), (0, b"ABSENT\n".to_vec()));
            assert!(left.is_empty());
        }
    }
}

mod server_tests {
    use super::*;
    use adapters::Input;
    use std::collections::VecDeque;

    struct Listener {
        accepts: VecDeque<Option<u32>>,
        spawned: Vec<u32>,
    }
    impl server::Acceptor<u32> for Listener {
        fn accept(&mut self) -> Option<u32> {
            self.accepts.pop_front().unwrap()
        }
        fn spawn(&mut self, s: u32) {
            self.spawned.push(s)
        }
    }
    #[test]
    fn accept_sequences() {
        for mask in 0..256 {
            let events: VecDeque<_> = (0..8)
                .map(|i| (mask & (1 << i) != 0).then_some(i))
                .collect();
            let mut l = server::Listener {
                io: Listener {
                    accepts: events.clone(),
                    spawned: vec![],
                },
                pending: None,
            };
            for event in &events {
                let ready = server::receive_tcp(&mut l);
                assert_eq!(ready, event.is_some());
                assert_eq!(l.pending, *event);
                if ready {
                    server::dispatch(&mut l);
                }
                assert!(l.pending.is_none());
            }
            assert_eq!(
                l.io.spawned,
                events.into_iter().flatten().collect::<Vec<_>>()
            );
        }
    }

    #[derive(Default)]
    struct Socket {
        setup: u8,
        fail: u8,
        inputs: VecDeque<Input>,
        client: Option<(u8, u32, u32)>,
        peer: Option<Vec<u8>>,
    }
    impl adapters::Source for Socket {
        fn get(&mut self) -> Input {
            assert_eq!(self.setup, 3);
            self.inputs.pop_front().expect("read after terminal event")
        }
    }
    impl server::Connection for Socket {
        fn read_timeout(&mut self, ms: u64) -> bool {
            assert_eq!((self.setup, ms), (0, 200));
            self.setup = 1;
            self.fail != 1
        }
        fn write_timeout(&mut self, ms: u64) -> bool {
            assert_eq!((self.setup, ms), (1, 200));
            self.setup = 2;
            self.fail != 2
        }
        fn nodelay(&mut self, b: bool) -> bool {
            assert!(b && self.setup == 2);
            self.setup = 3;
            self.fail != 3
        }
        fn client(&mut self, op: u8, k: u32, v: u32) -> bool {
            assert!(self.inputs.is_empty() && self.client.is_none() && self.peer.is_none());
            self.client = Some((op, k, v));
            self.fail != 4
        }
        fn peer(&mut self, all: &[u8], h: &[u8], n: &[u8], body: &[u8]) -> bool {
            assert!(self.inputs.is_empty() && self.client.is_none() && self.peer.is_none());
            assert_eq!(h.len(), 9);
            assert_eq!(n.len(), 4);
            assert_eq!(all, [h, b"group", n, body].concat());
            self.peer = Some(all.to_vec());
            self.fail != 4
        }
    }
    fn serve(input: Vec<Input>, fail: u8, ok: bool) -> Socket {
        let mut s = Socket {
            inputs: input.into(),
            fail,
            ..Socket::default()
        };
        assert_eq!(server::serve(&mut s, b"group"), ok);
        assert!(s.inputs.is_empty());
        assert_eq!(s.setup, if (1..=3).contains(&fail) { fail } else { 3 });
        s
    }
    fn rejected(input: Vec<Input>, fail: u8) {
        let s = serve(input, fail, false);
        assert!(s.client.is_none() && s.peer.is_none());
    }
    #[test]
    fn setup_and_read_failures() {
        for i in 1..=3 {
            rejected(vec![], i)
        }
        let pkt = wire::client(11, 7, 42);
        for n in 0..=9 {
            let mut chunks = vec![Input::Interrupted];
            if n != 0 {
                chunks.push(Input::Chunk(pkt[..n].to_vec()))
            }
            chunks.push(Input::Failed);
            rejected(chunks, 0);
            if n < 9 {
                rejected(vec![Input::Chunk(pkt[..n].to_vec()), Input::Eof], 0);
            }
        }
    }
    #[test]
    fn all_client_opcodes() {
        for op in 0..=255 {
            let p = wire::client(op, u32::MAX, 0x01020304);
            for i in 1..9 {
                let inputs = vec![
                    Input::Chunk(p[..i].to_vec()),
                    Input::Interrupted,
                    Input::Chunk(p[i..].to_vec()),
                    Input::Eof,
                ];
                if (10..=12).contains(&op) {
                    for fail in [0, 4] {
                        let s = serve(vec![Input::Chunk(p.to_vec()), Input::Eof], fail, fail == 0);
                        assert_eq!(s.client, Some((op, u32::MAX, 0x01020304)));
                    }
                    assert_eq!(
                        serve(inputs, 0, true).client,
                        Some((op, u32::MAX, 0x01020304))
                    );
                } else {
                    rejected(inputs, 0)
                }
            }
        }
    }
    #[test]
    fn peer_routing() {
        let p =
            framing::encode_request(&wire::request(2, 99), b"group", &wire::length(29), &[7; 29]);
        for i in 1..p.len() {
            for fail in [0, 4] {
                let s = serve(
                    vec![
                        Input::Chunk(p[..i].to_vec()),
                        Input::Chunk(p[i..].to_vec()),
                        Input::Eof,
                    ],
                    fail,
                    fail == 0,
                );
                assert_eq!(s.peer.as_ref(), Some(&p));
            }
        }
        for i in 9..14 {
            let mut bad = p.clone();
            bad[i] ^= 1;
            rejected(vec![Input::Chunk(bad), Input::Eof], 0);
        }
        for n in 10..18 {
            rejected(vec![Input::Chunk(p[..n].to_vec()), Input::Eof], 0)
        }
    }
    #[test]
    fn exact_limit_and_excess() {
        let p = framing::encode_request(
            &wire::request(2, 99),
            b"group",
            &wire::length(1900544),
            &vec![0; 1900544],
        );
        rejected(vec![Input::Chunk(p.clone()), Input::Chunk(vec![0])], 0);
        let len = p.len();
        assert_eq!(
            serve(vec![Input::Chunk(p), Input::Eof], 0, true)
                .peer
                .unwrap()
                .len(),
            len
        );
    }
}

mod peer_tests {
    use super::*;
    use adapters::{Count, Input};
    use server::Connection;
    use std::collections::VecDeque;

    // Use the real Store, with scripted socket results and a lock-order oracle.
    struct Voter {
        disk: Store,
        held: bool,
        events: Vec<&'static str>,
        writes: VecDeque<Count>,
        sent: Vec<u8>,
        close: bool,
    }
    impl adapters::Source for Voter {
        fn get(&mut self) -> Input {
            panic!("callback read past EOF")
        }
    }
    impl adapters::Sink for Voter {
        fn put(&mut self, buf: &[u8]) -> Count {
            assert!(!self.held);
            self.events.push("write");
            let result = self.writes.pop_front().unwrap_or(Count::Wrote(buf.len()));
            if let Count::Wrote(n) = result {
                if n <= buf.len() {
                    self.sent.extend_from_slice(&buf[..n]);
                }
            }
            result
        }
    }
    impl adapters::Socket for Voter {
        fn close_write(&mut self) -> bool {
            assert!(!self.held);
            self.events.push("close");
            self.close
        }
    }
    impl peer::Device for Voter {
        fn read_timeout(&mut self, _: u64) -> bool {
            unreachable!()
        }
        fn write_timeout(&mut self, _: u64) -> bool {
            unreachable!()
        }
        fn nodelay(&mut self, _: bool) -> bool {
            unreachable!()
        }
        fn client(&mut self, _: u8, _: u32, _: u32) -> bool {
            unreachable!()
        }
        fn lock_terms(&mut self) -> (u64, u64) {
            assert!(!self.held);
            self.held = true;
            self.events.push("lock");
            read_terms(&self.disk)
        }
        fn persist(&mut self, h: u64, l: u64, log: &[u8]) {
            assert!(self.held);
            self.events.push("save");
            save(&mut self.disk, h, l, log);
        }
        fn contact(&mut self) {
            assert!(self.held);
            self.events.push("contact");
        }
        fn snapshot(&mut self) -> Vec<u8> {
            assert!(self.held);
            self.events.push("snapshot");
            self.disk.log().to_vec()
        }
        fn unlock(&mut self) {
            assert!(self.held);
            self.held = false;
            self.events.push("unlock");
        }
    }
    fn open(root: &std::path::Path) -> peer::Session<Voter> {
        peer::Session(Voter {
            disk: Store::open(root.into(), vec![3]),
            held: false,
            events: vec![],
            writes: VecDeque::new(),
            sent: vec![],
            close: true,
        })
    }
    fn call(v: &mut peer::Session<Voter>, op: u8, b: u64, body: &[u8], ok: bool) -> Vec<u8> {
        v.0.events.clear();
        v.0.sent.clear();
        let h = wire::request(op, b);
        let n = wire::length(body.len() as u32);
        let request = framing::encode_request(&h, b"group", &n, body);
        assert_eq!(v.peer(&request, &h, &n, body), ok);
        assert!(!v.0.held);
        request
    }
    #[test]
    fn round_and_rejections() {
        let mut v = open(&dir("peer-round"));
        let log = [1; 29];
        for (op, b, body, ack, h, l) in [
            (1, 7, &[][..], true, 7, 0),
            (2, 8, &log, false, 7, 0),
            (2, 7, &log, true, 7, 7),
            (2, 7, &[2; 29], false, 7, 7),
            (1, 6, &[], false, 7, 7),
            (3, 7, &[], true, 7, 7),
            (1, u64::MAX, &[], true, u64::MAX, 7),
            (3, 7, &[], false, u64::MAX, 7),
        ] {
            let request = call(&mut v, op, b, body, true);
            let mut order = vec!["lock"];
            if op != 3 {
                order.push("save");
            }
            if ack {
                order.push("contact");
            }
            if ack && op == 1 {
                order.push("snapshot");
            }
            order.extend(["unlock", "write", "close"]);
            assert_eq!(v.0.events, order);
            let payload = if ack && op == 1 && l != 0 {
                &log[..]
            } else {
                &[]
            };
            assert_eq!(
                v.0.sent,
                framing::encode_reply(
                    &request,
                    &wire::response(ack as u8, h, l, payload.len() as u32),
                    payload
                )
            );
            assert_eq!(read_terms(&v.0.disk), (h, l));
        }
        assert_eq!(v.0.disk.log(), log);
    }
    #[test]
    fn reject_before_lock() {
        let mut v = open(&dir("peer-reject"));
        for op in 0..=255 {
            if !(1..=3).contains(&op) {
                call(&mut v, op, 1, &[], false);
                assert!(v.0.events.is_empty());
            }
        }
        for op in 1..=3 {
            call(&mut v, op, 0, &[], false);
            assert!(v.0.events.is_empty());
        }
        for op in [1, 3] {
            call(&mut v, op, 1, &[0; 29], false);
            assert!(v.0.events.is_empty());
        }
        for n in 1..=58 {
            if n % 29 != 0 {
                call(&mut v, 2, 1, &vec![0; n], false);
                assert!(v.0.events.is_empty());
            }
        }
        for i in 0..4 {
            for tag in 3..=255 {
                let mut log = [0; 116];
                log[29 * i + 4] = tag;
                call(&mut v, 2, 1, &log, false);
                assert!(v.0.events.is_empty());
            }
        }
        call(&mut v, 2, 1, &vec![0; storage::MAX + 29], false);
        let head = wire::request(2, 1);
        let len = wire::length(29);
        for i in 0..9 {
            assert!(!v.peer(&[], &head[..i], &len, &[0; 29]));
        }
        for i in 0..4 {
            assert!(!v.peer(&[], &head, &len[..i], &[0; 29]));
        }
        assert!(!v.peer(&[], &head, &len, &[]));
        assert!(v.0.events.is_empty());
    }
    #[test]
    fn lost_ack_survives_restart() {
        let root = dir("peer-restart");
        for b in 1..=5 {
            let mut v = open(&root);
            call(&mut v, 1, b, &[], true);
            let mut log = [0; 29];
            log[0] = b as u8;
            v.0.writes = match b {
                1 => [Count::Failed].into(),
                2 => [Count::Wrote(0)].into(),
                3 => [Count::Wrote(1), Count::Interrupted, Count::Failed].into(),
                4 => [Count::Wrote(999)].into(),
                _ => {
                    v.0.close = false;
                    VecDeque::new()
                }
            };
            let req = call(&mut v, 2, b, &log, false);
            let expected = framing::encode_reply(&req, &wire::response(1, b, b, 0), &[]);
            assert_eq!(
                v.0.sent,
                &expected[..match b {
                    3 => 1,
                    5 => expected.len(),
                    _ => 0,
                }]
            );
            assert_eq!(v.0.events.contains(&"close"), b == 5);
            drop(v);
            let mut reopened = open(&root);
            assert_eq!(read_terms(&reopened.0.disk), (b, b));
            assert_eq!(reopened.0.disk.log(), log);
            call(&mut reopened, 2, b, &[2; 29], true);
            assert_eq!(reopened.0.disk.log(), log);
            assert!(!reopened.0.events.contains(&"contact"));
        }
    }
    #[test]
    fn split_every_reply_byte() {
        let mut v = open(&dir("peer-split"));
        call(&mut v, 1, 7, &[], true);
        call(&mut v, 2, 7, &[], true);
        for n in 1..39 {
            v.0.writes = [Count::Interrupted, Count::Wrote(n), Count::Interrupted].into();
            let req = call(&mut v, 3, 7, &[], true);
            assert_eq!(
                v.0.sent,
                framing::encode_reply(&req, &wire::response(1, 7, 7, 0), &[])
            );
            assert!(v.0.writes.is_empty());
        }
    }
}

mod concurrent_peer_tests {
    use super::*;
    use adapters::{Count, Input};
    use server::Connection;
    use std::sync::{Barrier, Mutex, MutexGuard};
    use std::thread;

    struct Shared {
        disk: Store,
        order: Vec<usize>,
        contacts: Vec<usize>,
    }
    struct Handler<'a> {
        id: usize,
        shared: &'a Mutex<Shared>,
        guard: Option<MutexGuard<'a, Shared>>,
        output: Vec<u8>,
        pause: Option<&'a Barrier>,
        fail: bool,
    }
    impl adapters::Source for Handler<'_> {
        fn get(&mut self) -> Input {
            unreachable!()
        }
    }
    impl adapters::Sink for Handler<'_> {
        fn put(&mut self, bytes: &[u8]) -> Count {
            assert!(self.guard.is_none());
            if self.output.is_empty() {
                self.output.push(bytes[0]);
                return Count::Wrote(1);
            }
            if let Some(gate) = self.pause.take() {
                gate.wait();
                gate.wait();
                return Count::Interrupted;
            }
            if self.fail {
                return Count::Failed;
            }
            thread::yield_now();
            let n = bytes.len().min(7);
            self.output.extend_from_slice(&bytes[..n]);
            Count::Wrote(n)
        }
    }
    impl adapters::Socket for Handler<'_> {
        fn close_write(&mut self) -> bool {
            assert!(self.guard.is_none());
            true
        }
    }
    impl peer::Device for Handler<'_> {
        fn read_timeout(&mut self, _: u64) -> bool {
            unreachable!()
        }
        fn write_timeout(&mut self, _: u64) -> bool {
            unreachable!()
        }
        fn nodelay(&mut self, _: bool) -> bool {
            unreachable!()
        }
        fn client(&mut self, _: u8, _: u32, _: u32) -> bool {
            unreachable!()
        }
        fn lock_terms(&mut self) -> (u64, u64) {
            assert!(self.guard.is_none());
            let mut g = self.shared.lock().unwrap();
            g.order.push(self.id);
            let terms = read_terms(&g.disk);
            self.guard = Some(g);
            thread::yield_now();
            terms
        }
        fn persist(&mut self, h: u64, l: u64, log: &[u8]) {
            save(&mut self.guard.as_mut().unwrap().disk, h, l, log);
            thread::yield_now();
        }
        fn contact(&mut self) {
            self.guard.as_mut().unwrap().contacts.push(self.id);
        }
        fn snapshot(&mut self) -> Vec<u8> {
            thread::yield_now();
            self.guard.as_ref().unwrap().disk.log().to_vec()
        }
        fn unlock(&mut self) {
            drop(self.guard.take().unwrap());
        }
    }
    type Request = (u8, u64, Vec<u8>);
    fn invoke(
        shared: &Mutex<Shared>,
        id: usize,
        q: &Request,
        pause: Option<&Barrier>,
        fail: bool,
    ) -> (Vec<u8>, Vec<u8>) {
        let h = wire::request(q.0, q.1);
        let n = wire::length(q.2.len() as u32);
        let req = framing::encode_request(&h, b"group", &n, &q.2);
        let mut handler = peer::Session(Handler {
            id,
            shared,
            guard: None,
            output: vec![],
            pause,
            fail,
        });
        assert_eq!(handler.peer(&req, &h, &n, &q.2), !fail);
        assert!(handler.0.guard.is_none());
        (req, handler.0.output)
    }
    fn shared(root: &std::path::Path) -> Mutex<Shared> {
        Mutex::new(Shared {
            disk: Store::open(root.into(), vec![3]),
            order: vec![],
            contacts: vec![],
        })
    }
    fn log(id: u8) -> Vec<u8> {
        let mut data = vec![0; 29];
        data[3] = id;
        data
    }
    #[test]
    fn mixed_callbacks_match_lock_order() {
        let root = dir("mixed-peer");
        let state = shared(&root);
        let mut calls = vec![(1, 7, vec![]), (2, 7, log(1))];
        for b in [7, 8, 9, 10] {
            calls.extend([
                (1, b, vec![]),
                (2, b, log(b as u8)),
                (2, b, log(b as u8 + 10)),
                (3, b, vec![]),
            ]);
        }
        let mut replies = vec![
            invoke(&state, 0, &calls[0], None, false),
            invoke(&state, 1, &calls[1], None, false),
        ];
        let gate = Barrier::new(calls.len() - 2);
        thread::scope(|scope| {
            let jobs: Vec<_> = (2..calls.len())
                .map(|i| {
                    let (state, calls, gate) = (&state, &calls, &gate);
                    scope.spawn(move || {
                        gate.wait();
                        invoke(state, i, &calls[i], None, false)
                    })
                })
                .collect();
            for job in jobs {
                replies.push(job.join().unwrap());
            }
        });
        let g = state.into_inner().unwrap();
        let mut ids = g.order.clone();
        ids.sort_unstable();
        assert_eq!(ids, (0..calls.len()).collect::<Vec<_>>());
        let (mut high, mut last, mut installed) = (0, 0, vec![]);
        let mut contacts = vec![];
        for &id in &g.order {
            let (op, b, body) = &calls[id];
            let yes = match op {
                1 => *b > high,
                2 => *b == high && last < *b,
                3 => *b != 0 && *b == high && *b == last,
                _ => unreachable!(),
            };
            if yes {
                contacts.push(id);
                if *op == 1 {
                    high = *b;
                }
                if *op == 2 {
                    last = *b;
                    installed = body.clone();
                }
            }
            let payload = if yes && *op == 1 {
                installed.as_slice()
            } else {
                &[]
            };
            let (req, bytes) = &replies[id];
            assert_eq!(
                *bytes,
                framing::encode_reply(
                    req,
                    &wire::response(yes as u8, high, last, payload.len() as u32),
                    payload
                )
            );
        }
        assert_eq!(g.contacts, contacts);
        assert_eq!(read_terms(&g.disk), (high, last));
        assert_eq!(g.disk.log(), installed);
        drop(g);
        let reopened = Store::open(root, vec![3]);
        assert_eq!(read_terms(&reopened), (high, last));
        assert_eq!(reopened.log(), installed);
    }

    #[test]
    fn delayed_snapshot_and_failed_old_reply() {
        for fail in [false, true] {
            let state = shared(&dir(&format!("delayed-peer-{fail}")));
            invoke(&state, 0, &(1, 1, vec![]), None, false);
            invoke(&state, 1, &(2, 1, log(1)), None, false);
            let gate = Barrier::new(2);
            thread::scope(|scope| {
                let first = scope.spawn(|| invoke(&state, 2, &(1, 2, vec![]), Some(&gate), fail));
                gate.wait();
                invoke(&state, 3, &(2, 2, log(2)), None, false);
                let (req, bytes) = invoke(&state, 4, &(2, 2, log(3)), None, false);
                gate.wait();
                assert_eq!(
                    bytes,
                    framing::encode_reply(&req, &wire::response(0, 2, 2, 0), &[])
                );
                let (req, bytes) = first.join().unwrap();
                let expected = framing::encode_reply(&req, &wire::response(1, 2, 1, 29), &log(1));
                assert_eq!(bytes, if fail { &expected[..1] } else { &expected[..] });
            });
            let g = state.into_inner().unwrap();
            assert_eq!(g.disk.log(), log(2));
            assert_eq!(g.contacts, [0, 1, 2, 3]);
        }
    }
}
