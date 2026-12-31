mod increments;
use std::{
    sync::{Arc, Mutex},
    thread,
};
fn main() {
    assert!(!increments::fits(u64::MAX, 1));
    assert!(!increments::ordered(1, 0));
    assert!(!increments::ordered(1, 1));
    let a = Arc::new(Mutex::new(5u64));
    let b = Arc::new(Mutex::new(11u64));
    let mut handles = Vec::new();
    for _ in 0..3 {
        for (lock, k) in [(a.clone(), 4), (b.clone(), 7)] {
            handles.push(thread::spawn(move || {
                let mut guard = lock.lock().unwrap();
                assert!(increments::fits(*guard, k));
                *guard = increments::repeat(*guard, k);
            }));
        }
    }
    for h in handles {
        h.join().unwrap();
    }
    assert!(increments::ordered(0, 1));
    let _first = a.lock().unwrap();
    let _second = b.lock().unwrap();
    assert_eq!(*_first, 17);
    assert_eq!(*_second, 32);
}
#[test]
fn unwind_poison_and_failed_join() {
    let mutex = Arc::new(Mutex::new(0u64));
    let child = mutex.clone();
    let failed = thread::spawn(move || {
        let _held = child.lock().unwrap();
        panic!("unwind before store");
    });
    assert!(failed.join().is_err());
    assert!(mutex.lock().is_err());
}
