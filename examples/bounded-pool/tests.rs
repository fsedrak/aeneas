use super::*;

fn empty() -> Pool {
    Pool {
        queue: Queue::Empty,
        closed: false,
    }
}

#[test]
fn returns_only_join_ordered_reports() {
    let r = run_pool();
    let cancel = (None, Some(Job(41)));
    let done = (Some(Job(42)), None);
    let [left, right] = r.replies.as_slice() else {
        panic!("two joins required")
    };
    assert!((left == &cancel && right == &done) || (left == &done && right == &cancel));
    assert_eq!(r.admissions, [None, None, Some(Job(43)), Some(Job(44))]);
    assert_eq!(r.drained, None);
    assert_eq!(r.overflow, None);
    assert!(matches!(r.abandoned, Queue::One(Job(55))));
    assert_eq!(r.lost, (None, None));
}

#[test]
fn full_returns_ownership_and_close_permits_draining() {
    let mut p = empty();
    assert_eq!(p.take(), None);
    assert_eq!(p.send(Job(1)), None);
    assert_eq!(p.send(Job(2)), None);
    let rejected = p.send(Job(3)).unwrap();
    assert_eq!(p.take(), Some(Job(1)));
    assert_eq!(p.send(rejected), None);
    p.closed = true;
    assert_eq!(p.take(), Some(Job(2)));
    assert_eq!(p.send(Job(4)), Some(Job(4)));
    assert_eq!(p.take(), Some(Job(3)));
    assert_eq!(p.take(), None);
}

#[test]
fn disconnect_preserves_a_taken_job() {
    let mut p = empty();
    assert_eq!(p.send(Job(5)), None);
    assert_eq!(p.send(Job(6)), None);
    let active = p.take();
    assert!(matches!(p.disconnect(), Queue::One(Job(6))));
    assert_eq!(finish(active, true), (None, Some(Job(5))));
    assert_eq!(p.send(Job(7)), Some(Job(7)));
    assert!(matches!(p.disconnect(), Queue::Empty));
}

#[test]
fn lost_reply_is_distinct_from_cancelled_work() {
    let (out, cancelled) = finish(Some(Job(9)), false);
    assert_eq!(cancelled, None);
    assert_eq!(deliver(out, true), None);
    assert_eq!(finish(Some(Job(10)), true), (None, Some(Job(10))));
}

#[test]
fn unwrap_propagates_poison_and_failed_join() {
    let pool = Arc::new(Mutex::new(empty()));
    let shared = pool.clone();
    let child = thread::spawn(move || {
        let _guard = shared.lock().unwrap();
        panic!("simulated failure under the mutex");
    });
    assert!(child.join().is_err());
    assert!(pool.lock().is_err());
    let receiver = thread::spawn(move || pool.lock().unwrap().take());
    assert!(receiver.join().is_err());
}

#[test]
fn empty_worker_returns_no_fabricated_ticket() {
    let worker = thread::spawn(|| empty().take().unwrap());
    assert!(worker.join().is_err());
}
