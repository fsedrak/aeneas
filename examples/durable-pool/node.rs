use durable::handle;
use durable::transport::{decode, load, packet, Port};
use std::env;
use std::io::{self, ErrorKind};
use std::net::{SocketAddr, UdpSocket};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis()
        .try_into()
        .unwrap()
}

fn worker(bind: &str, coordinator: SocketAddr) -> io::Result<()> {
    let socket = UdpSocket::bind(bind)?;
    let mut buf = [0; 17];
    loop {
        let (n, src) = socket.recv_from(&mut buf)?;
        if src == coordinator {
            if let Some(request) = decode(&buf[..n], false) {
                let (id, value, epoch) = durable::respond(request);
                let _ = socket.send_to(&packet(true, id, value, epoch), src);
            }
        }
    }
}

fn coordinate(p: &Port, lease: u64) -> io::Result<()> {
    assert!(lease > 0 && !p.peers.is_empty());
    p.socket.set_read_timeout(Some(Duration::from_millis(10)))?;
    let mut ids = p.ids();
    let mut buf = [0; 17];
    loop {
        ids.retain(|&id| {
            let r = load(p, id);
            assert!(r.0, "missing durable job");
            if r.4 {
                return false;
            }
            let time = now();
            if r.3 <= time {
                let epoch = r.2.checked_add(1).expect("generation exhausted");
                let expiry = time.checked_add(lease).expect("expiry overflow");
                handle(p, id, (1, 0, epoch, time, expiry));
            }
            true
        });
        if ids.is_empty() {
            return Ok(());
        }
        match p.socket.recv_from(&mut buf) {
            Ok((len, addr)) if p.peers.contains(&addr) => {
                if let Some((id, value, epoch)) = decode(&buf[..len], true) {
                    handle(p, id, (2, value, epoch, now(), 0));
                }
            }
            Ok(_) => (),
            Err(e)
                if matches!(
                    e.kind(),
                    ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::Interrupted
                ) =>
            {
                ()
            }
            Err(e) => return Err(e),
        }
    }
}

fn main() -> io::Result<()> {
    let a: Vec<_> = env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("worker") if a.len()==4 => worker(&a[2],a[3].parse().unwrap()),
        Some("coordinator") if a.len()>=6 => {
            let p=Port::open(a[2].clone().into(),UdpSocket::bind(&a[3])?,
               a[5..].iter().map(|s|s.parse().unwrap()).collect())?;
            coordinate(&p,a[4].parse().unwrap())
        }
        Some("submit") if a.len()==5 => {
            let p=Port::open(a[2].clone().into(),UdpSocket::bind("127.0.0.1:0")?,vec![])?;
            handle(&p,a[3].parse().unwrap(),(0,a[4].parse().unwrap(),0,0,0));
            Ok(())
        }
        Some("status") if a.len()==3 => {
            let p=Port::open(a[2].clone().into(),UdpSocket::bind("127.0.0.1:0")?,vec![])?;
            for id in p.ids() {
                let (_,value,epoch,_,done)=load(&p,id);
                println!("{id} {value} {epoch} {done}");
            }
            Ok(())
        }
        _ => Err(io::Error::new(ErrorKind::InvalidInput,"expected submit DIR ID VALUE | status DIR | coordinator DIR BIND LEASE_MS PEER... | worker BIND COORDINATOR")),
    }
}
