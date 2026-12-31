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

fn main() {
    let mut q = Pool {
        queue: Queue::Empty,
        closed: false,
    };
    assert_eq!(q.send(Job(41)), None);
    assert_eq!(q.send(Job(42)), None);
    assert_eq!(q.send(Job(43)), Some(Job(43)));
    q.closed = true;
    assert_eq!(q.send(Job(44)), Some(Job(44)));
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
    assert!(replies.contains(&(Some(Job(42)), None)));
    assert!(replies.contains(&(None, Some(Job(41)))));
    assert_eq!(pool.lock().unwrap().take(), None);
    let mut lost = Pool {
        queue: Queue::Empty,
        closed: false,
    };
    assert_eq!(lost.send(Job(55)), None);
    let abandoned = thread::spawn(move || lost.disconnect()).join().unwrap();
    assert!(matches!(abandoned, Queue::One(Job(55))));
    let (completed, abandoned) = finish(Some(Job(77)), false);
    assert_eq!(abandoned, None);
    assert_eq!(deliver(completed, true), None);
}
