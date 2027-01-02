include!("recovery.rs");

fn check(n: usize, k: usize, jobs: &[Job]) {
    let mut expected = Vec::new();
    for &j in jobs {
        if expected.iter().any(|(prev, _, _): &Report| prev.0 == j.0) {
            continue;
        }
        expected.push((j, (j.2 <= j.3).then_some(j.1), j.2.min(j.3)));
    }
    let mut actual = run_recovery(n, k, jobs.iter().copied().collect());
    if n == 1 {
        assert_eq!(actual, expected);
    }
    actual.sort_unstable();
    expected.sort_unstable();
    assert_eq!(actual, expected, "n={n}, k={k}, jobs={jobs:?}");
}

#[test]
fn matrix() {
    for n in [1, 2, 3, 6] {
        for k in [1, 2, 5, usize::MAX] {
            for failures in 0..=3 {
                for retries in 0..=3 {
                    check(
                        n,
                        k,
                        &[(1, 42, failures, retries), (2, 42, 0, 0), (1, 9, 0, 0)],
                    );
                }
            }
        }
    }
}

#[test]
fn panic_then_success_at_last_attempt() {
    let job = (7, 99, 2, 2);
    assert_eq!(recover(job), (job, Some(99), 2));
}

#[test]
fn no_retry_dead_letter() {
    let job = (0, 0, 1, 0);
    assert_eq!(recover(job), (job, None, 0));
}

#[test]
fn exhausted_first_wins_over_later_success() {
    check(8, 1, &[(5, 17, 4, 1), (5, 7, 0, 5), (1, 17, 0, 0)]);
}

#[test]
fn full_queue_does_not_block_recovery() {
    let jobs: Vec<Job> = (0..64).map(|i| (i, i, i % 4, 2)).collect();
    check(4, 1, &jobs);
}

#[test]
fn repeated_crashes_single_supervisor() {
    check(1, 1, &[(9, 2, 5, 5), (3, 1, 6, 5), (11, 1, 1, 2)]);
}

#[test]
fn duplicate_storm() {
    let jobs: Vec<Job> = (0..10000).map(|i| (i % 32, i, i % 2, 1)).collect();
    check(12, 2, &jobs);
}

#[test]
fn maximum_retry_budget_does_not_overflow() {
    check(
        2,
        2,
        &[(u32::MAX, u32::MAX, 1, u32::MAX), (0, 1, u32::MAX, 2)],
    );
}

#[test]
fn empty_input() {
    check(16, 1, &[]);
}

#[test]
#[should_panic(expected = "workers > 0")]
fn zero_workers() {
    run_recovery(0, 1, VecDeque::new());
}

#[test]
#[should_panic(expected = "capacity > 0")]
fn zero_capacity() {
    run_recovery(1, 0, VecDeque::new());
}
