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
    let log = [42; storage::ENTRY];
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
    assert!(vote(&mut s, false, 7, &[5; storage::ENTRY]));
    drop(s);
    assert_eq!(open().log(), [5; storage::ENTRY]);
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
