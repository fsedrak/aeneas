include!("stream.rs");

fn check(n: usize, k: usize, mut jobs: Vec<u32>) {
    let mut out = run_stream(n, k, jobs.clone().into());
    if n == 1 {
        assert_eq!(out, jobs, "one worker must preserve FIFO order");
    }
    jobs.sort_unstable();
    out.sort_unstable();
    assert_eq!(out, jobs, "workers={n}, capacity={k}");
}

#[test]
fn matrix() {
    for n in [1, 2, 3, 5, 8, 13] {
        for k in [1, 2, 3, 5, 16, 128, usize::MAX] {
            for len in [0, 1, 2, 3, 5, 8, 16, 33, 64, 101] {
                check(n, k, (0..len).map(|i| i % 7).collect());
            }
        }
    }
}

#[test]
fn empty_input_wakes_every_reader() {
    check(64, 1, vec![]);
}

#[test]
fn capacity_one_repeated_backpressure() {
    check(8, 1, (0..4096).collect());
}

#[test]
fn long_stream_with_duplicates() {
    check(
        6,
        64,
        (0..10000)
            .map(|i| if i % 2 == 0 { u32::MAX } else { i })
            .collect(),
    );
}

#[test]
fn last_ticket_drains_after_close() {
    let pool = (
        Mutex::new((VecDeque::new(), false, Vec::new())),
        Condvar::new(),
    );
    send(&pool, 1, 17);
    close(&pool);
    assert_eq!(receive(&pool), Some(17));
    assert_eq!(receive(&pool), None);
}

#[test]
fn ordered_single_worker() {
    check(1, 1, vec![u32::MAX, 7, 0, 7, 7, 3, 41, 0]);
}

#[test]
#[should_panic(expected = "workers > 0")]
fn no_workers() {
    run_stream(0, 1, [1].into());
}

#[test]
#[should_panic(expected = "capacity > 0")]
fn no_capacity() {
    run_stream(1, 0, [1].into());
}
