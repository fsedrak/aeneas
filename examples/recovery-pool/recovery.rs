use std::collections::{HashSet, VecDeque};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

/// (stable ID, payload, injected failures, maximum retries)
pub type Job = (u32, u32, u32, u32);
/// (original job, successful value or exhaustion, retries used)
pub type Report = (Job, Option<u32>, u32);
type State = (VecDeque<Job>, bool, Vec<Report>);
type Shared = (Mutex<State>, Condvar);

fn send(pool: &Shared, capacity: usize, job: Job) {
    let guard = pool.0.lock().unwrap();
    let mut ready = pool.1.wait_while(guard, |s| s.0.len() == capacity).unwrap();
    ready.0.push_back(job);
    pool.1.notify_all();
}

fn receive(pool: &Shared) -> Option<Job> {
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

pub fn process(job: Job, attempt: u32) -> (bool, u32) {
    (attempt >= job.2, job.1)
}

fn recover(job: Job) -> Report {
    for attempt in 0..=job.3 {
        let handle = thread::spawn(move || {
            let (ok, value) = process(job, attempt);
            assert!(ok);
            value
        });
        if let Ok(value) = handle.join() {
            return (job, Some(value), attempt);
        }
    }
    (job, None, job.3)
}

fn distinct(jobs: VecDeque<Job>) -> VecDeque<Job> {
    let mut seen = HashSet::new();
    let mut unique = VecDeque::new();
    for job in jobs {
        if seen.insert(job.0) {
            unique.push_back(job);
        }
    }
    unique
}

fn worker(pool: Arc<Shared>) {
    while let Some(job) = receive(&pool) {
        let result = recover(job);
        pool.0.lock().unwrap().2.push(result);
    }
}

pub fn run_recovery(workers: usize, capacity: usize, jobs: VecDeque<Job>) -> Vec<Report> {
    assert!(workers > 0);
    assert!(capacity > 0);
    let jobs = distinct(jobs);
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
