//! Native interpreter for the small instruction set in counter.rs.
mod counter;
use counter::{Op, Parent};
use std::sync::{Arc, Mutex};
use std::thread;

fn run_worker(cell: Arc<Mutex<u64>>) {
    let mut guard = None;
    let mut snapshot = None;
    for op in counter::worker() {
        match op {
            Op::Acquire => {
                assert!(guard.is_none());
                guard = Some(cell.lock().unwrap());
            }
            Op::Read => snapshot = Some(**guard.as_ref().unwrap()),
            Op::WriteNext => {
                **guard.as_mut().unwrap() = counter::increment(snapshot.take().unwrap());
            }
            Op::Release => drop(guard.take().unwrap()),
        }
    }
    assert!(guard.is_none() && snapshot.is_none());
}

fn run() -> u64 {
    let cell = Arc::new(Mutex::new(counter::initial()));
    let mut handles = [None, None];
    for op in counter::parent() {
        match op {
            Parent::Spawn(id) => {
                let slot = &mut handles[usize::from(id)];
                assert!(slot.is_none());
                let shared = Arc::clone(&cell);
                *slot = Some(thread::spawn(move || run_worker(shared)));
            }
            Parent::Join(id) => handles[usize::from(id)].take().unwrap().join().unwrap(),
        }
    }
    assert!(handles.iter().all(Option::is_none));
    Arc::try_unwrap(cell).unwrap().into_inner().unwrap()
}

fn main() {
    assert_eq!(run(), 2);
}

#[test]
fn repeated_native_runs() {
    for _ in 0..100 {
        main();
    }
}
