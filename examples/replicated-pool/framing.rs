//! One exchange per connection. EOF closes the request or reply.
pub fn cut(bytes: &[u8], width: usize) -> Option<(&[u8], &[u8])> {
    if bytes.len() < width {
        return None;
    }
    Some(bytes.split_at(width))
}
pub fn payload(bytes: &[u8], declared: u32) -> bool {
    bytes.len() == declared as usize
}
pub fn associated(a: &[u8], b: &[u8]) -> bool {
    a == b
}
pub fn request<'a>(bytes: &'a [u8], identity: &[u8]) -> Option<(&'a [u8], &'a [u8], &'a [u8])> {
    let Some((head, tail)) = cut(bytes, 9) else {
        return None;
    };
    let Some((group, tail)) = cut(tail, identity.len()) else {
        return None;
    };
    if !associated(group, identity) {
        return None;
    }
    let Some((len, body)) = cut(tail, 4) else {
        return None;
    };
    Some((head, len, body))
}
pub fn reply<'a>(bytes: &'a [u8], sent: &[u8]) -> Option<(&'a [u8], &'a [u8])> {
    let Some((echo, tail)) = cut(bytes, sent.len()) else {
        return None;
    };
    if !associated(echo, sent) {
        return None;
    }
    cut(tail, 21)
}
pub fn append(bytes: &mut Vec<u8>, chunk: &[u8]) {
    bytes.extend_from_slice(chunk);
}

pub fn encode_request(head: &[u8], identity: &[u8], length: &[u8], body: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::new();
    append(&mut bytes, head);
    append(&mut bytes, identity);
    append(&mut bytes, length);
    append(&mut bytes, body);
    bytes
}
pub fn encode_reply(sent: &[u8], head: &[u8], body: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::new();
    append(&mut bytes, sent);
    append(&mut bytes, head);
    append(&mut bytes, body);
    bytes
}
pub fn feed(bytes: &mut Vec<u8>, chunk: &[u8], limit: usize) -> bool {
    if bytes.len() > limit {
        return false;
    }
    if chunk.len() > limit - bytes.len() {
        return false;
    }
    append(bytes, chunk);
    true
}
pub fn client(bytes: &[u8]) -> bool {
    bytes.len() == 9
}
