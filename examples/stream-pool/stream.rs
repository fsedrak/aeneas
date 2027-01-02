use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

type State = (VecDeque<u32>, bool, Vec<u32>);
type Shared = (Mutex<State>, Condvar);

fn send(pool: &Shared, capacity: usize, job: u32) {
    let guard = pool.0.lock().unwrap();
    let mut ready = pool.1.wait_while(guard, |s| s.0.len() == capacity).unwrap();
    ready.0.push_back(job);
    pool.1.notify_all();
}

fn receive(pool: &Shared) -> Option<u32> {
    let guard = pool.0.lock().unwrap();
    let mut ready = pool
        .1
        .wait_while(guard, |s| s.0.is_empty() && !s.1)
        .unwrap();
    let job = ready.0.pop_front();
    pool.1.notify_all();
    job
}

fn close(pool: &Shared) {
    let mut guard = pool.0.lock().unwrap();
    guard.1 = true;
    pool.1.notify_all();
}

pub fn process(job: u32) -> u32 {
    job
}

fn worker(pool: Arc<Shared>) {
    while let Some(job) = receive(&pool) {
        let result = process(job);
        pool.0.lock().unwrap().2.push(result);
    }
}

pub fn run_stream(workers: usize, capacity: usize, jobs: VecDeque<u32>) -> Vec<u32> {
    assert!(workers > 0);
    assert!(capacity > 0);
    let pool = Arc::new((
        Mutex::new((VecDeque::new(), false, Vec::new())),
        Condvar::new(),
    ));
    let mut handles = Vec::new();
    for _ in 0..workers {
        let local = pool.clone();
        handles.push(thread::spawn(move || worker(local)));
    }
    for job in jobs {
        send(&pool, capacity, job);
    }
    close(&pool);
    for handle in handles {
        handle.join().unwrap();
    }
    Arc::try_unwrap(pool).unwrap().0.into_inner().unwrap().2
}
