mod batch;
use batch::run_pool;
use std::collections::VecDeque;

fn check(n: usize, k: usize, jobs: &[u32], cancel: u32, lost: bool) {
    let queue = VecDeque::from(jobs.to_vec());
    let (rejected, mut replies, remaining) = run_pool(n, k, queue, cancel, lost);
    let admitted = jobs.len().min(k);
    let taken = n.min(admitted);
    assert_eq!(Vec::from(rejected), jobs[admitted..]);
    assert_eq!(Vec::from(remaining), jobs[taken..admitted]);
    assert_eq!(replies.len(), n);
    let mut expected: Vec<_> = jobs[..taken]
        .iter()
        .map(|&x| {
            if x == cancel {
                (None, Some(x))
            } else if lost {
                (None, None)
            } else {
                (Some(x), None)
            }
        })
        .collect();
    expected.resize(n, (None, None));
    // Acquisition order varies. Keep multiplicities, including empty slots.
    expected.sort();
    replies.sort();
    assert_eq!(
        replies, expected,
        "workers={n}, capacity={k}, jobs={jobs:?}, lost={lost}"
    );
}

#[test]
fn matrix() {
    for n in [0, 1, 2, 3, 5, 8, 13] {
        for k in [0, 1, 2, 3, 4, 7, 16, usize::MAX] {
            for jobs in [
                &[][..],
                &[7],
                &[7, 7, 3, 1, 7, 4, 3],
                &[u32::MAX, 1, 0, 2, 5, 0, 7, 8, 9, 10],
            ] {
                for lost in [false, true] {
                    check(n, k, jobs, 7, lost);
                }
            }
        }
    }
}

#[test]
fn one_worker_preserves_fifo_suffix() {
    let (rejected, replies, left) = run_pool(1, 3, VecDeque::from([41, 42, 43, 44]), 42, false);
    assert_eq!(replies, [(Some(41), None)]);
    assert_eq!(left, [42, 43]);
    assert_eq!(rejected, [44]);
}

#[test]
fn many_receivers_few_jobs() {
    check(64, 5, &[0, 1, 2, 3, 4, 5, 6], 2, false);
}

#[test]
fn large_batch() {
    let jobs: Vec<u32> = (0..10000).collect();
    check(17, 8192, &jobs, 12, false);
}

#[test]
fn loss_does_not_cancel() {
    check(6, 4, &[7, 7, 1, 2, 7], 7, true);
}
