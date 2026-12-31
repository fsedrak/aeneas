pub enum Queue<T> {
    Empty,
    One(T),
    Two(T, T),
}
pub fn send<T>(q: Queue<T>, closed: bool, x: T) -> (Queue<T>, Option<T>) {
    if closed {
        return (q, Some(x));
    }
    match q {
        Queue::Empty => (Queue::One(x), None),
        Queue::One(y) => (Queue::Two(y, x), None),
        Queue::Two(y, z) => (Queue::Two(y, z), Some(x)),
    }
}
pub fn take<T>(q: Queue<T>, slot: Option<T>) -> (Queue<T>, Option<T>) {
    match slot {
        Some(x) => (q, Some(x)),
        None => match q {
            Queue::Empty => (Queue::Empty, None),
            Queue::One(y) => (Queue::Empty, Some(y)),
            Queue::Two(y, z) => (Queue::One(z), Some(y)),
        },
    }
}
pub fn finish<T>(slot: Option<T>, cancel: bool) -> (Option<T>, Option<T>) {
    if cancel {
        (None, slot)
    } else {
        (slot, None)
    }
}
pub fn disconnect<T>(q: Queue<T>) -> (Queue<T>, Queue<T>) {
    (Queue::Empty, q)
}
pub fn deliver<T>(out: Option<T>, lost: bool) -> Option<T> {
    if lost {
        None
    } else {
        out
    }
}
