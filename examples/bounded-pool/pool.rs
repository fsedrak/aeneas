//! One producer and two consumers. Output a Lean witness in mutex order.
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex},
    thread,
};

#[derive(Default)]
struct Queue {
    work: VecDeque<u32>,
    active: Vec<u32>,
    steps: Vec<String>,
    closed: bool,
}

impl Queue {
    fn send(&mut self, ticket: u32) -> bool {
        if self.closed || self.work.len() >= 2 {
            self.steps.push(".wait _".into());
            return false;
        }
        self.work.push_back(ticket);
        self.steps.push(format!(".send _ {ticket} rfl (by decide)"));
        true
    }

    fn take(&mut self) -> Option<u32> {
        let ticket = self.work.pop_front()?;
        self.active.insert(0, ticket);
        self.steps
            .push(format!(".take _ {ticket} {:?} rfl", self.work));
        Some(ticket)
    }

    fn stop(&mut self, ticket: u32, cancelled: bool) {
        let i = self.active.iter().position(|&v| v == ticket).unwrap();
        let action = if cancelled { "cancel" } else { "finish" };
        self.steps.push(format!(
            ".{action} _ {ticket} {:?} {:?} rfl",
            &self.active[..i],
            &self.active[i + 1..]
        ));
        self.active.remove(i);
    }
}

fn main() {
    let mut q = Queue::default();
    assert!(q.send(41) && q.send(42) && !q.send(43));
    q.closed = true;
    q.steps.push(".close _".into());
    assert!(!q.send(44));
    let shared = Arc::new(Mutex::new(q));
    let mut handles = Vec::new();
    let barrier = Arc::new(std::sync::Barrier::new(2));
    for _ in 0..2 {
        let q = shared.clone();
        let both = barrier.clone();
        handles.push(thread::spawn(move || {
            let ticket = q.lock().unwrap().take().unwrap();
            both.wait();
            q.lock().unwrap().stop(ticket, ticket == 41);
        }));
    }
    for child in handles {
        child.join().unwrap();
    }
    let q = shared.lock().unwrap();
    assert!(q.active.is_empty() && q.work.is_empty());
    println!("import Aeneas.Concurrent.Channel\nopen Aeneas.Concurrent Pool\nexample : (42 : Nat) ∈ ([41,42] : List Nat) := by");
    println!("  have h0 : Reach 2 ({{}} : Pool Nat) := .init");
    for (i, step) in q.steps.iter().enumerate() {
        println!("  have h{} := Reach.next h{i} ({step})", i + 1);
    }
    println!("  exact no_invented_reply h{} (by decide)", q.steps.len());
    // Producer loss with queued work. Disconnect explicitly abandons queued tickets.
    let mut lost = Queue::default();
    assert!(lost.send(55));
    drop(lost);
    println!(
        "example : (55 : Nat) ∈ ([55] : List Nat) := by
  have h : Reach 2 ({{}} : Pool Nat) := .init
  have s := Reach.next h (.send _ 55 rfl (by decide))
  have d := Reach.next s (.disconnect _)
  have eq := conserved d 55
  change ([55] : List Nat).count 55 = _ at eq
  apply List.count_pos_iff.mp
  rw [eq]
  decide"
    );
}
