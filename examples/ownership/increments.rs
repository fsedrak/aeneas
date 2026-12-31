pub fn bump(x: u64) -> u64 {
    x + 1
}
pub fn repeat(mut x: u64, mut k: u64) -> u64 {
    while k > 0 {
        x = bump(x);
        k -= 1;
    }
    x
}

pub fn fits(x: u64, k: u64) -> bool {
    k <= u64::MAX - x
}

pub fn ordered(held: u64, requested: u64) -> bool {
    held < requested
}
