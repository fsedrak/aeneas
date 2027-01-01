use std::collections::VecDeque;
use std::sync::{Arc, Barrier, Mutex};
use std::thread;

pub fn route(job: Option<u32>, cancel: u32, lose: bool) -> (Option<u32>, Option<u32>) {
    match job {
        Some(x) if x == cancel => (None, Some(x)),
        Some(x) if !lose => (Some(x), None),
        _ => (None, None),
    }
}

pub fn run_pool(
    workers: usize,
    capacity: usize,
    jobs: VecDeque<u32>,
    cancel: u32,
    lose: bool,
) -> (
    VecDeque<u32>,
    Vec<(Option<u32>, Option<u32>)>,
    VecDeque<u32>,
) {
    let mut queue = jobs;
    let rejected = queue.split_off(capacity.min(queue.len()));
    let shared = Arc::new(Mutex::new(queue));
    let barrier = Arc::new(Barrier::new(workers));
    let mut handles = Vec::new();
    for _ in 0..workers {
        let cell = shared.clone();
        let gate = barrier.clone();
        handles.push(thread::spawn(move || {
            let ticket = cell.lock().unwrap().pop_front();
            gate.wait();
            route(ticket, cancel, lose)
        }));
    }
    let replies = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let remaining = Arc::try_unwrap(shared).unwrap().into_inner().unwrap();
    (rejected, replies, remaining)
}
