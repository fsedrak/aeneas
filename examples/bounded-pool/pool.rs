//! One producer, two receivers. A successful take transfers a non-Copy job.
mod core_queue;
use core_queue::{deliver, disconnect, finish, send, take, Queue};
use std::{
    sync::{Arc, Barrier, Mutex},
    thread,
};

#[derive(Debug, PartialEq)]
struct Job(u32);

struct Pool {
    queue: Queue<Job>,
    closed: bool,
}
impl Pool {
    fn send(&mut self, job: Job) -> Option<Job> {
        let (q, rejected) = send(
            std::mem::replace(&mut self.queue, Queue::Empty),
            self.closed,
            job,
        );
        self.queue = q;
        rejected
    }
    fn take(&mut self) -> Option<Job> {
        let (q, slot) = take(std::mem::replace(&mut self.queue, Queue::Empty), None);
        self.queue = q;
        slot
    }
    fn disconnect(&mut self) -> Queue<Job> {
        self.closed = true;
        let (q, abandoned) = disconnect(std::mem::replace(&mut self.queue, Queue::Empty));
        self.queue = q;
        abandoned
    }
}

type Reply = (Option<Job>, Option<Job>);

struct Report {
    admissions: [Option<Job>; 4],
    replies: Vec<Reply>,
    drained: Option<Job>,
    overflow: Option<Job>,
    abandoned: Queue<Job>,
    lost: Reply,
}

fn run_pool() -> Report {
    let mut q = Pool {
        queue: Queue::Empty,
        closed: false,
    };
    let a = q.send(Job(41));
    let b = q.send(Job(42));
    let full = q.send(Job(43));
    q.closed = true;
    let closed = q.send(Job(44));
    let pool = Arc::new(Mutex::new(q));
    let both = Arc::new(Barrier::new(2));
    let mut handles = Vec::new();
    for _ in 0..2 {
        let shared = pool.clone();
        let sync = both.clone();
        handles.push(thread::spawn(move || {
            let job = shared.lock().unwrap().take().unwrap();
            sync.wait();
            let cancel = job.0 == 41;
            let (out, abandoned) = finish(Some(job), cancel);
            (deliver(out, false), abandoned)
        }));
    }
    let replies: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let drained = pool.lock().unwrap().take();
    let mut lost = Pool {
        queue: Queue::Empty,
        closed: false,
    };
    let overflow = lost.send(Job(55));
    let abandoned = thread::spawn(move || lost.disconnect()).join().unwrap();
    let (completed, discarded) = finish(Some(Job(77)), false);
    Report {
        admissions: [a, b, full, closed],
        replies,
        drained,
        overflow,
        abandoned,
        lost: (deliver(completed, true), discarded),
    }
}

fn main() {
    let r = run_pool();
    assert_eq!(r.admissions, [None, None, Some(Job(43)), Some(Job(44))]);
    assert!(r.replies.contains(&(Some(Job(42)), None)));
    assert!(r.replies.contains(&(None, Some(Job(41)))));
    assert_eq!(r.drained, None);
    assert_eq!(r.overflow, None);
    assert!(matches!(r.abandoned, Queue::One(Job(55))));
    assert_eq!(r.lost, (None, None));
}

#[cfg(test)]
mod tests;
