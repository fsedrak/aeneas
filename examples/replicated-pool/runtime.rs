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
