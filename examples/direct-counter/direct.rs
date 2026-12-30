use std::sync::{Arc, Mutex};
use std::thread;

pub fn counter() -> u64 {
    let cell = Arc::new(Mutex::new(0u64));
    let a = Arc::clone(&cell);
    let first = thread::spawn(move || {
        let mut guard = a.lock().unwrap();
        *guard += 1;
    });
    let b = Arc::clone(&cell);
    let second = thread::spawn(move || {
        let mut guard = b.lock().unwrap();
        *guard += 1;
    });
    first.join().unwrap();
    second.join().unwrap();
    let result = *cell.lock().unwrap();
    result
}

#[test]
fn returns_two() {
    for _ in 0..100 {
        assert_eq!(counter(), 2);
    }
}
