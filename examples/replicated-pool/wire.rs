//! Fixed-width big-endian formats shared by the binary and Aeneas.
pub fn request(v0: u8, v1: u64) -> [u8; 9] {
    let b1 = v1.to_be_bytes();
    [v0, b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7]]
}
pub fn unrequest(x: [u8; 9]) -> (u8, u64) {
    (
        x[0],
        u64::from_be_bytes([x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]]),
    )
}
pub fn client(v0: u8, v1: u32, v2: u32) -> [u8; 9] {
    let b1 = v1.to_be_bytes();
    let b2 = v2.to_be_bytes();
    [v0, b1[0], b1[1], b1[2], b1[3], b2[0], b2[1], b2[2], b2[3]]
}
pub fn unclient(x: [u8; 9]) -> (u8, u32, u32) {
    (
        x[0],
        u32::from_be_bytes([x[1], x[2], x[3], x[4]]),
        u32::from_be_bytes([x[5], x[6], x[7], x[8]]),
    )
}
pub fn response(v0: u8, v1: u64, v2: u64, v3: u32) -> [u8; 21] {
    let b1 = v1.to_be_bytes();
    let b2 = v2.to_be_bytes();
    let b3 = v3.to_be_bytes();
    [
        v0, b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b2[0], b2[1], b2[2], b2[3],
        b2[4], b2[5], b2[6], b2[7], b3[0], b3[1], b3[2], b3[3],
    ]
}
pub fn unresponse(x: [u8; 21]) -> (u8, u64, u64, u32) {
    (
        x[0],
        u64::from_be_bytes([x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8]]),
        u64::from_be_bytes([x[9], x[10], x[11], x[12], x[13], x[14], x[15], x[16]]),
        u32::from_be_bytes([x[17], x[18], x[19], x[20]]),
    )
}
pub fn job(v0: u32, v1: u8, v2: u32, v3: u32) -> [u8; 13] {
    let b0 = v0.to_be_bytes();
    let b2 = v2.to_be_bytes();
    let b3 = v3.to_be_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], v1, b2[0], b2[1], b2[2], b2[3], b3[0], b3[1], b3[2], b3[3],
    ]
}
pub fn unjob(x: [u8; 13]) -> (u32, u8, u32, u32) {
    (
        u32::from_be_bytes([x[0], x[1], x[2], x[3]]),
        x[4],
        u32::from_be_bytes([x[5], x[6], x[7], x[8]]),
        u32::from_be_bytes([x[9], x[10], x[11], x[12]]),
    )
}
pub fn times(v0: u64, v1: u64) -> [u8; 16] {
    let b0 = v0.to_be_bytes();
    let b1 = v1.to_be_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7], b1[0], b1[1], b1[2], b1[3], b1[4],
        b1[5], b1[6], b1[7],
    ]
}
pub fn untimes(x: [u8; 16]) -> (u64, u64) {
    (
        u64::from_be_bytes([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]]),
        u64::from_be_bytes([x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15]]),
    )
}
pub fn packet(v0: u32, v1: u32, v2: u32, v3: u32) -> [u8; 16] {
    let b0 = v0.to_be_bytes();
    let b1 = v1.to_be_bytes();
    let b2 = v2.to_be_bytes();
    let b3 = v3.to_be_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], b1[0], b1[1], b1[2], b1[3], b2[0], b2[1], b2[2], b2[3], b3[0],
        b3[1], b3[2], b3[3],
    ]
}
pub fn unpacket(x: [u8; 16]) -> (u32, u32, u32, u32) {
    (
        u32::from_be_bytes([x[0], x[1], x[2], x[3]]),
        u32::from_be_bytes([x[4], x[5], x[6], x[7]]),
        u32::from_be_bytes([x[8], x[9], x[10], x[11]]),
        u32::from_be_bytes([x[12], x[13], x[14], x[15]]),
    )
}
pub fn snapshot(v0: u32, v1: u64, v2: u64) -> [u8; 20] {
    let b0 = v0.to_be_bytes();
    let b1 = v1.to_be_bytes();
    let b2 = v2.to_be_bytes();
    [
        b0[0], b0[1], b0[2], b0[3], b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b2[0],
        b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7],
    ]
}
pub fn unsnapshot(x: [u8; 20]) -> (u32, u64, u64) {
    (
        u32::from_be_bytes([x[0], x[1], x[2], x[3]]),
        u64::from_be_bytes([x[4], x[5], x[6], x[7], x[8], x[9], x[10], x[11]]),
        u64::from_be_bytes([x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19]]),
    )
}
pub fn length(v0: u32) -> [u8; 4] {
    let b0 = v0.to_be_bytes();
    [b0[0], b0[1], b0[2], b0[3]]
}
pub fn unlength(x: [u8; 4]) -> (u32,) {
    (u32::from_be_bytes([x[0], x[1], x[2], x[3]]),)
}

// Length is validated before allocation. 29 * 65536 bytes is the log limit.
pub fn size_ok(n: u32) -> bool {
    (n <= 1900544) & (n % 29 == 0)
}
pub fn route(op: u8, b: u64, member: bool, empty: bool) -> bool {
    member & (b != 0) & ((op == 2) | (empty & ((op == 1) | (op == 3))))
}
pub fn action(op: u8, b: u64, h: u64, l: u64) -> (bool, bool, bool) {
    (
        (op == 1) | (op == 2),
        op == 1,
        (op == 3) & (b != 0) & (b == h) & (b == l),
    )
}
pub fn valid_reply(op: u8, b: u64, ack: u8, h: u64, l: u64, empty: bool) -> bool {
    let bare = empty & (ack == 0);
    let prep = (op == 1) & (l < b) & ((l != 0) | empty);
    let other = ((op == 2) | (op == 3)) & (l == b) & empty;
    (l <= h) & (bare | ((ack == 1) & (h == b) & (prep | other)))
}
pub fn valid_worker(reply: bool, magic: u32, epoch: u32) -> bool {
    (epoch != 0) & (magic == if reply { 0x41523031 } else { 0x41513031 })
}
pub fn recovery(magic: u32, h: u64, l: u64, empty: bool, identity: bool, mirror: bool) -> bool {
    (magic == 0x51503031) & (l <= h) & ((l != 0) | empty) & identity & mirror
}
pub fn changes(h: u64, l: u64, next: u64, last: u64) -> (bool, bool) {
    ((h != next) | (l != last), l != last)
}
pub fn mirror(x: u8) -> u8 {
    !x
}
