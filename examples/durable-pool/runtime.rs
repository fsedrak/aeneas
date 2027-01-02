use super::*;
use std::net::UdpSocket;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;
use transport::{decode, packet};

fn socket() -> UdpSocket {
    UdpSocket::bind("127.0.0.1:0").unwrap()
}
fn open(root: PathBuf, peer: &UdpSocket) -> Port {
    Port::open(root, socket(), vec![peer.local_addr().unwrap()]).unwrap()
}
fn dir() -> PathBuf {
    let d = PathBuf::from(std::env::var_os("TEST_ROOT").unwrap())
        .join(std::thread::current().name().unwrap());
    std::fs::create_dir(&d).unwrap();
    d
}
fn read(s: &UdpSocket) -> Option<(u32, u32, u32)> {
    s.set_read_timeout(Some(Duration::from_millis(200)))
        .unwrap();
    let mut buf = [0; 17];
    s.recv(&mut buf).ok().and_then(|n| decode(&buf[..n], false))
}
const NEW: Event = (0, 42, 0, 0, 0);
const LEASE: Event = (1, 0, 1, 100, 200);
const ACK: Event = (2, 42, 1, 199, 0);

#[test]
fn decisions() {
    let pending = (true, 42, 4, 10, false);
    for value in [0, 42, u32::MAX] {
        for token in [0, 3, 4, 5, u32::MAX] {
            for time in [0, 9, 10, 11, u64::MAX] {
                for expiry in [0, 10, 11, u64::MAX] {
                    let ((_, v, g, d, done), send) =
                        transition(pending, (1, value, token, time, expiry));
                    let grant = token > 4 && time >= 10 && expiry > time;
                    assert_eq!(
                        (send, v, g, d, done),
                        (
                            grant,
                            42,
                            if grant { token } else { 4 },
                            if grant { expiry } else { 10 },
                            false
                        )
                    );
                    let (r, tx) = transition(pending, (2, value, token, time, expiry));
                    assert!(!tx);
                    assert_eq!(r.4, value == 42 && token == 4 && time < 10);
                }
            }
        }
    }
}
#[test]
fn immutable_done_and_empty_rejects_unsolicited() {
    for r in [(true, 1, u32::MAX, u64::MAX, true), (false, 0, 0, 0, false)] {
        for op in [1, 2, 3, 255] {
            assert_eq!(transition(r, (op, 1, u32::MAX, 1, 10)), (r, false));
        }
    }
    let r = (true, 1, u32::MAX, 1, false);
    assert_eq!(transition(r, (1, 0, 0, 2, 10)), (r, false));
    assert_eq!(transition(r, (0, 77, 0, 0, 0)), (r, false));
}
#[test]
fn strict_frames() {
    for reply in [false, true] {
        let b = packet(reply, 0, u32::MAX, 1);
        assert_eq!(decode(&b, reply), Some((0, u32::MAX, 1)));
        assert_eq!(decode(&b, !reply), None);
        for n in 0..16 {
            assert_eq!(decode(&b[..n], reply), None);
        }
        assert_eq!(decode(&[&b[..], &[1]].concat(), reply), None);
        assert_eq!(decode(&packet(reply, 4, 5, 0), reply), None);
    }
}
#[test]
fn competing_writer() {
    let root = dir();
    let _first = open(root.clone(), &socket());
    assert!(Port::open(root, socket(), vec![]).is_err());
}
#[test]
fn corrupted_state_fails_closed() {
    let root = dir();
    let p = open(root.clone(), &socket());
    handle(&p, 7, NEW);
    let b = std::fs::read(root.join("7.job")).unwrap();
    let mut bad = b.clone();
    bad[11] ^= 1;
    for bytes in [bad, b[..49].to_vec(), vec![]] {
        std::fs::write(root.join("7.job"), bytes).unwrap();
        assert!(std::panic::catch_unwind(|| load(&p, 7)).is_err());
    }
    std::fs::write(root.join("8.job"), b).unwrap();
    assert!(std::panic::catch_unwind(|| load(&p, 8)).is_err());
}
#[test]
#[ignore]
fn child() {
    let p = Port::open(
        std::env::var("STORE").unwrap().into(),
        socket(),
        vec![std::env::var("PEER").unwrap().parse().unwrap()],
    )
    .unwrap();
    let op = match std::env::var("OP").unwrap().as_str() {
        "submit" => NEW,
        "lease" => LEASE,
        "reply" => ACK,
        _ => unreachable!(),
    };
    handle(&p, 7, op);
    panic!("cut missed");
}
#[test]
fn crash_matrix() {
    let root = dir();
    for op in ["submit", "lease", "reply"] {
        for cut in ["before_rename", "after_rename", "after_commit"] {
            let store = root.join(format!("{op}-{cut}"));
            std::fs::create_dir(&store).unwrap();
            let peer = socket();
            let p = open(store.clone(), &peer);
            if op != "submit" {
                handle(&p, 7, NEW);
            }
            if op == "reply" {
                handle(&p, 7, LEASE);
                assert_eq!(read(&peer), Some((7, 42, 1)));
            }
            let old = load(&p, 7);
            drop(p);
            let status = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "tests::child", "--ignored"])
                .env("AENEAS_CRASH", cut)
                .env("STORE", &store)
                .env("PEER", peer.local_addr().unwrap().to_string())
                .env("OP", op)
                .status()
                .unwrap();
            assert_eq!(status.code(), Some(86));
            let p = open(store, &peer);
            let action = match op {
                "submit" => NEW,
                "lease" => LEASE,
                _ => ACK,
            };
            let expected = if cut == "before_rename" {
                old
            } else {
                transition(old, action).0
            };
            assert_eq!(load(&p, 7), expected);
            if op == "lease" {
                assert_eq!(read(&peer), None);
                handle(&p, 7, (1, 0, 2, 200, 300));
                assert_eq!(read(&peer), Some((7, 42, 2)));
                handle(&p, 7, (2, 42, 1, 210, 0));
                assert!(!load(&p, 7).4);
                handle(&p, 7, (2, 42, 2, 220, 0));
                assert!(load(&p, 7).4);
            }
        }
    }
}
#[test]
fn lost_duplicate_reordered_and_reboot() {
    let root = dir();
    let peer = socket();
    let p = open(root.clone(), &peer);
    for id in [4, 5] {
        handle(&p, id, NEW);
        handle(&p, id, LEASE);
        assert_eq!(read(&peer), Some((id, 42, 1)));
    }
    handle(&p, 5, ACK);
    handle(&p, 5, ACK);
    handle(&p, 4, (2, 42, 1, 200, 0));
    drop(p);
    let p = open(root, &peer);
    assert_eq!(p.ids(), vec![4, 5]);
    assert!(!load(&p, 4).4);
    assert!(load(&p, 5).4);
    handle(&p, 5, (0, 99, 0, 0, 0));
    handle(&p, 5, (1, 0, 2, 201, 400));
    assert_eq!(load(&p, 5), (true, 42, 1, 200, true));
    assert_eq!(read(&peer), None);
}
