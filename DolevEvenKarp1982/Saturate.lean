/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.Collapse
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring

/-!
# Computing the collapsing relation

`saturate` is the algorithm of Section III (p. 65). It computes the collapsing relation of an
automaton with states `0, …, n - 1`. Each pair of the relation enters the queue once. When a pair
leaves it, the algorithm looks for the pairs that follow from it together with the pairs found so
far. New pairs are put at the front of the queue. The order does not matter for the proofs.

* `mem_saturate` (Theorem 1) : the result is the collapsing relation.
* `ticks_saturate_le` (Theorem 2) : with `e` transitions, the algorithm examines at most
  `2 n³ + 2 n² e + e²` entries.
-/

@[expose] public section

namespace DolevEvenKarp1982

variable {α : Type*}

/-! ### The algorithm -/

/-- Is the pair `x` in the set of pairs with bitmap `m`? -/
def mem (m : ℕ) (x : ℕ × ℕ) : Bool := m.testBit (Nat.pair x.1 x.2)

/-- The state of the algorithm. -/
structure State where
  /-- The bitmap of the pairs found so far. -/
  seen : ℕ
  /-- The pairs found but not yet processed. -/
  queue : List (ℕ × ℕ)
  /-- The number of entries examined so far, as counted by `cost`. -/
  ticks : ℕ

/-- Record a pair, unless it was found before. -/
def push (s : State) (x : ℕ × ℕ) : State :=
  if mem s.seen x then s
  else { s with seen := s.seen ||| 2 ^ Nat.pair x.1 x.2, queue := x :: s.queue }

/-- The transitions into `p`. -/
def into (E : List (ℕ × α × ℕ)) (p : ℕ) : List (ℕ × α × ℕ) := E.filter fun e => e.2.2 = p

/-- The transitions out of `p`. -/
def outOf (E : List (ℕ × α × ℕ)) (p : ℕ) : List (ℕ × α × ℕ) := E.filter fun e => e.1 = p

/-- The pairs that follow from the pair `x` and the pairs in `seen`, by transitivity on the left, by
transitivity on the right, and by a cancellation around `x`. -/
def candidates (c : α → α → Prop) [DecidableRel c] (n : ℕ) (E : List (ℕ × α × ℕ)) (seen : ℕ)
    (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range n).filter fun r => mem seen (r, x.1)).map (fun r => (r, x.2)) ++
  ((List.range n).filter fun r => mem seen (x.2, r)).map (fun r => (x.1, r)) ++
  (into E x.1).flatMap fun e =>
    ((outOf E x.2).filter fun e' => c e.2.1 e'.2.1).map fun e' => (e.1, e'.2.2)

/-- The number of entries that `candidates` examines: a column and a row of the relation, the list
of transitions twice, and every transition into `x.1` against every transition out of `x.2`. -/
def cost (n : ℕ) (E : List (ℕ × α × ℕ)) (x : ℕ × ℕ) : ℕ :=
  2 * n + 2 * E.length + (into E x.1).length * (outOf E x.2).length

/-- Process the pairs in the queue, at most `fuel` of them. -/
def loop (c : α → α → Prop) [DecidableRel c] (n : ℕ) (E : List (ℕ × α × ℕ)) : ℕ → State → State
  | 0, s => s
  | fuel + 1, s =>
    match s.queue with
    | [] => s
    | x :: rest =>
      loop c n E fuel <| (candidates c n E s.seen x).foldl push
        { seen := s.seen, queue := rest, ticks := s.ticks + cost n E x }

/-- The collapsing relation of the automaton with states `0, …, n - 1` and transitions `E`. -/
def saturate (c : α → α → Prop) [DecidableRel c] (n : ℕ) (E : List (ℕ × α × ℕ)) : State :=
  loop c n E (n * n) <| ((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩

/-! ### Recording pairs -/

theorem mem_push {s : State} {x y : ℕ × ℕ} :
    mem (push s x).seen y ↔ mem s.seen y ∨ y = x := by
  unfold push
  split
  · next h => exact ⟨Or.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · simp only [mem, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Nat.pair_eq_pair]
    exact or_congr_right ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => h ▸ ⟨rfl, rfl⟩⟩

section pushAll

variable {s : State} {l : List (ℕ × ℕ)} {x : ℕ × ℕ}

theorem mem_pushAll : mem (l.foldl push s).seen x ↔ mem s.seen x ∨ x ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih => rw [List.foldl_cons, ih, mem_push, List.mem_cons, or_assoc]

theorem queue_push_subset (h : x ∈ s.queue) (y : ℕ × ℕ) : x ∈ (push s y).queue := by
  unfold push
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem queue_pushAll_subset (h : x ∈ s.queue) : x ∈ (l.foldl push s).queue := by
  induction l generalizing s with
  | nil => exact h
  | cons y l ih => exact ih (queue_push_subset h y)

theorem mem_seen_or_queue (h : mem (l.foldl push s).seen x) :
    mem s.seen x ∨ x ∈ (l.foldl push s).queue := by
  induction l generalizing s with
  | nil => exact .inl h
  | cons y l ih =>
    refine (ih h).elim (fun h' => ?_) .inr
    by_cases hx : mem s.seen x
    · exact .inl hx
    · obtain rfl := (mem_push.1 h').resolve_left hx
      refine .inr (queue_pushAll_subset (s := push s x) ?_)
      simp [push, hx]

theorem mem_queue_pushAll (h : x ∈ (l.foldl push s).queue) : x ∈ s.queue ∨ x ∈ l := by
  induction l generalizing s with
  | nil => exact .inl h
  | cons y l ih =>
    rcases ih h with h | h
    · unfold push at h
      split at h
      · exact .inl h
      · exact (List.mem_cons.1 h).elim (fun e => .inr (e ▸ List.mem_cons_self)) .inl
    · exact .inr (List.mem_cons_of_mem _ h)

theorem ticks_pushAll : (l.foldl push s).ticks = s.ticks := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons, ih]
    unfold push
    split <;> rfl

end pushAll

/-! ### Work that is left

Give each pair a weight. `left w n s` is the weight of the pairs that are in the queue or not found
yet. Recording a pair leaves it unchanged, and processing a pair takes its weight away. With weight
1 this bounds the number of rounds, and with weight `cost` the number of entries examined. -/

/-- The total weight of the pairs in the queue or not found yet. -/
def left (w : ℕ × ℕ → ℕ) (n : ℕ) (s : State) : ℕ :=
  (s.queue.map w).sum +
    ∑ x ∈ Finset.range n ×ˢ Finset.range n, if mem s.seen x then 0 else w x

theorem left_push (w : ℕ × ℕ → ℕ) {n : ℕ} (s : State) {x : ℕ × ℕ} (hx : x.1 < n ∧ x.2 < n) :
    left w n (push s x) = left w n s := by
  by_cases h : mem s.seen x
  · simp [push, h]
  · have hx' : x ∈ Finset.range n ×ˢ Finset.range n := by simpa using hx
    have hself : mem (push s x).seen x := mem_push.2 (.inr rfl)
    have hrest : ∀ y ∈ (Finset.range n ×ˢ Finset.range n).erase x,
        (if mem (push s x).seen y then 0 else w y) = if mem s.seen y then 0 else w y := by
      intro y hy
      have : mem (push s x).seen y ↔ mem s.seen y := by
        rw [mem_push, or_iff_left (Finset.ne_of_mem_erase hy)]
      simp only [this]
    have hq : (push s x).queue = x :: s.queue := by simp [push, h]
    unfold left
    rw [← Finset.add_sum_erase _ _ hx', ← Finset.add_sum_erase _ _ hx', Finset.sum_congr rfl hrest,
      hq, ite_eq_left hself, ite_eq_right h, List.map_cons, List.sum_cons]
    ring

theorem left_pushAll (w : ℕ × ℕ → ℕ) {n : ℕ} {l : List (ℕ × ℕ)} (s : State)
    (hl : ∀ x ∈ l, x.1 < n ∧ x.2 < n) : left w n (l.foldl push s) = left w n s := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons, ih _ fun x hx => hl x (List.mem_cons_of_mem _ hx),
      left_push w s (hl y List.mem_cons_self)]

/-! ### Correctness -/

variable {c : α → α → Prop} [DecidableRel c] {n : ℕ} {E : List (ℕ × α × ℕ)}

theorem mem_candidates {seen : ℕ} {x y : ℕ × ℕ} :
    y ∈ candidates c n E seen x ↔
      (y.1 < n ∧ mem seen (y.1, x.1) ∧ y.2 = x.2) ∨ (y.2 < n ∧ mem seen (x.2, y.2) ∧ y.1 = x.1) ∨
      ∃ a b, (y.1, a, x.1) ∈ E ∧ (x.2, b, y.2) ∈ E ∧ c a b := by
  obtain ⟨p, q⟩ := x
  obtain ⟨p', q'⟩ := y
  simp only [candidates, into, outOf, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_flatMap, Prod.mk.injEq, decide_eq_true_eq, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨p', ⟨h1, h2⟩, rfl, rfl⟩
  · constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨q', ⟨h1, h2⟩, rfl, rfl⟩
  · constructor
    · rintro ⟨⟨r, a, s⟩, ⟨h1, rfl⟩, ⟨t, b, u⟩, ⟨⟨h2, rfl⟩, h3⟩, rfl, rfl⟩
      exact ⟨a, b, h1, h2, h3⟩
    · rintro ⟨a, b, h1, h2, h3⟩
      exact ⟨(p', a, p), ⟨h1, rfl⟩, (q, b, q'), ⟨⟨h2, rfl⟩, h3⟩, rfl, rfl⟩

/-- What holds before and after each round: the pairs found are correct, and whatever follows from
the processed ones has been found. -/
structure Inv (c : α → α → Prop) (n : ℕ) (E : List (ℕ × α × ℕ)) (s : State) : Prop where
  lt : ∀ x, mem s.seen x → x.1 < n ∧ x.2 < n
  queued : ∀ x ∈ s.queue, mem s.seen x
  sound : ∀ x, mem s.seen x → Collapse c E x.1 x.2
  refl : ∀ p < n, mem s.seen (p, p)
  trans : ∀ p q r, mem s.seen (p, q) → mem s.seen (q, r) →
    mem s.seen (p, r) ∨ (p, q) ∈ s.queue ∨ (q, r) ∈ s.queue
  wrap : ∀ p p' q' q a b, mem s.seen (p', q') → (p, a, p') ∈ E → (q', b, q) ∈ E → c a b →
    mem s.seen (p, q) ∨ (p', q') ∈ s.queue

theorem candidates_lt (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) {seen : ℕ} {x : ℕ × ℕ}
    (hx : x.1 < n ∧ x.2 < n) : ∀ y ∈ candidates c n E seen x, y.1 < n ∧ y.2 < n := by
  intro y hy
  rcases mem_candidates.1 hy with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨a, b, h1, h2, -⟩
  · exact ⟨h, e ▸ hx.2⟩
  · exact ⟨e ▸ hx.1, h⟩
  · exact ⟨(hE _ h1).1, (hE _ h2).2⟩

omit [DecidableRel c] in
theorem Inv.init : Inv c n E (((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩) := by
  have h0 : ∀ x, ¬ mem 0 x := by simp [mem]
  have h1 : ∀ x, mem (((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩).seen x ↔
      x.1 < n ∧ x.2 = x.1 := by
    rintro ⟨p, q⟩
    rw [mem_pushAll, or_iff_right (h0 _)]
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨r, hr, e1, e2⟩ => ⟨e1 ▸ hr, e2.symm.trans e1⟩, fun ⟨hr, e⟩ => ⟨p, hr, rfl, e.symm⟩⟩
  have h2 : ∀ x, mem (((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩).seen x →
      x ∈ (((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩).queue :=
    fun x hx => (mem_seen_or_queue hx).resolve_left (h0 x)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun p hp => (h1 _).2 ⟨hp, rfl⟩,
    fun p q r hpq _ => .inr (.inl (h2 _ hpq)), fun p p' q' q a b h _ _ _ => .inr (h2 _ h)⟩
  · obtain ⟨h, e⟩ := (h1 x).1 hx
    exact ⟨h, e ▸ h⟩
  · exact mem_pushAll.2 (.inr ((mem_queue_pushAll hx).resolve_left (by simp)))
  · rw [((h1 x).1 hx).2]
    exact .refl _

theorem Inv.round (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) {s : State} (hs : Inv c n E s) {x : ℕ × ℕ}
    {rest : List (ℕ × ℕ)} (hq : s.queue = x :: rest) (t : ℕ) :
    Inv c n E ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩) := by
  have hx : mem s.seen x := hs.queued x (hq ▸ List.mem_cons_self)
  -- a pair found before is processed, is `x`, or stays in the queue
  have hrest : ∀ y, y ∈ s.queue → y = x ∨
      y ∈ ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩).queue := by
    intro y hy
    rw [hq] at hy
    exact (List.mem_cons.1 hy).imp_right fun h => queue_pushAll_subset h
  have hmem : ∀ y, mem ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩).seen y ↔
      mem s.seen y ∨ y ∈ candidates c n E s.seen x := fun y => mem_pushAll
  have hnew : ∀ y, mem ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩).seen y →
      mem s.seen y ∨ y ∈ ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩).queue :=
    fun y => mem_seen_or_queue
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun p hp => (hmem _).2 (.inl (hs.refl p hp)), fun p q r h1 h2 => ?_,
    fun p p' q' q a b h e1 e2 hab => ?_⟩
  · exact ((hmem y).1 hy).elim (hs.lt y) (candidates_lt hE (hs.lt x hx) y)
  · refine (hmem y).2 ((mem_queue_pushAll hy).imp_left fun h => ?_)
    exact hs.queued y (hq ▸ List.mem_cons_of_mem _ h)
  · rcases (hmem y).1 hy with h | h
    · exact hs.sound y h
    · rcases mem_candidates.1 h with ⟨-, h, e⟩ | ⟨-, h, e⟩ | ⟨a, b, h1, h2, h3⟩
      · exact e ▸ (hs.sound _ h).trans (hs.sound x hx)
      · exact e ▸ (hs.sound x hx).trans (hs.sound _ h)
      · exact .wrap h1 (hs.sound x hx) h2 h3
  · rcases hnew _ h1 with h1' | h1'
    swap
    · exact .inr (.inl h1')
    rcases hnew _ h2 with h2' | h2'
    swap
    · exact .inr (.inr h2')
    rcases hs.trans p q r h1' h2' with h | h | h
    · exact .inl ((hmem _).2 (.inl h))
    · rcases hrest _ h with rfl | h
      · exact .inl ((hmem _).2 (.inr (mem_candidates.2 (.inr (.inl ⟨(hs.lt _ h2').2, h2', rfl⟩)))))
      · exact .inr (.inl h)
    · rcases hrest _ h with rfl | h
      · exact .inl ((hmem _).2 (.inr (mem_candidates.2 (.inl ⟨(hs.lt _ h1').1, h1', rfl⟩))))
      · exact .inr (.inr h)
  · rcases hnew _ h with h' | h'
    swap
    · exact .inr h'
    rcases hs.wrap p p' q' q a b h' e1 e2 hab with h | h
    · exact .inl ((hmem _).2 (.inl h))
    · rcases hrest _ h with rfl | h
      · exact .inl ((hmem _).2 (.inr (mem_candidates.2 (.inr (.inr ⟨a, b, e1, e2, hab⟩)))))
      · exact .inr h

theorem Inv.loop (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) (fuel : ℕ) {s : State} (hs : Inv c n E s) :
    Inv c n E (loop c n E fuel s) := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    unfold DolevEvenKarp1982.loop
    split
    · exact hs
    · next x rest hq => exact ih (hs.round hE hq _)

/-- One round takes away the weight of the pair it processes. -/
theorem left_round (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) (w : ℕ × ℕ → ℕ) {s : State}
    (hs : Inv c n E s) {x : ℕ × ℕ} {rest : List (ℕ × ℕ)} (hq : s.queue = x :: rest) (t : ℕ) :
    w x + left w n ((candidates c n E s.seen x).foldl push ⟨s.seen, rest, t⟩) = left w n s := by
  rw [left_pushAll w _ (candidates_lt hE (hs.lt x (hs.queued x (hq ▸ List.mem_cons_self))))]
  simp only [left, hq, List.map_cons, List.sum_cons]
  ring

theorem queue_loop (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) (fuel : ℕ) {s : State} (hs : Inv c n E s)
    (h : left (fun _ => 1) n s ≤ fuel) : (loop c n E fuel s).queue = [] := by
  induction fuel generalizing s with
  | zero =>
    have : (s.queue.map fun _ => 1).sum = 0 := by unfold left at h; omega
    simpa [DolevEvenKarp1982.loop] using this
  | succ fuel ih =>
    unfold DolevEvenKarp1982.loop
    split
    · next hq => exact hq
    · next x rest hq =>
      refine ih (hs.round hE hq _) ?_
      have := left_round hE (fun _ => 1) hs hq (s.ticks + cost n E x)
      omega

theorem ticks_loop (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) (fuel : ℕ) {s : State} (hs : Inv c n E s) :
    (loop c n E fuel s).ticks + left (cost n E) n (loop c n E fuel s) =
      s.ticks + left (cost n E) n s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold DolevEvenKarp1982.loop
    split
    · rfl
    · next x rest hq =>
      rw [ih (hs.round hE hq _), ticks_pushAll, ← left_round hE (cost n E) hs hq
        (s.ticks + cost n E x)]
      ring

theorem left_init (w : ℕ × ℕ → ℕ) :
    left w n (((List.range n).map fun p => (p, p)).foldl push ⟨0, [], 0⟩) =
      ∑ x ∈ Finset.range n ×ˢ Finset.range n, w x := by
  rw [left_pushAll w _ (by simp)]
  simp [left, mem]

/-- Theorem 1: `saturate` computes the collapsing relation. -/
theorem mem_saturate (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) {p q : ℕ} (hp : p < n) :
    mem (saturate c n E).seen (p, q) ↔ Collapse c E p q := by
  have hs : Inv c n E (saturate c n E) := Inv.init.loop hE _
  have hq : (saturate c n E).queue = [] :=
    queue_loop hE _ .init (by rw [left_init]; simp)
  refine ⟨hs.sound (p, q), fun h => ?_⟩
  induction h with
  | refl p => exact hs.refl p hp
  | trans _ _ ih1 ih2 =>
    have h1 := ih1 hp
    simpa [hq] using hs.trans _ _ _ h1 (ih2 (hs.lt _ h1).2)
  | wrap e1 _ e2 hab ih =>
    simpa [hq] using hs.wrap _ _ _ _ _ _ (ih (hE _ e1).2) e1 e2 hab

theorem sum_length_filter_le {β : Type*} (f : β → ℕ) (l : List β) :
    ∑ p ∈ Finset.range n, (l.filter fun e => f e = p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have : ∀ p, ((e :: l).filter fun e => f e = p).length =
        (if f e = p then 1 else 0) + (l.filter fun e => f e = p).length := by
      intro p
      by_cases h : f e = p <;> simp [h, add_comm]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, List.length_cons]
    split <;> omega

/-- Theorem 2: with `n` states and `e` transitions, `saturate` examines at most
`2 n³ + 2 n² e + e²` entries,
so it takes cubic time where an entry of a bitmap or of a list is examined in constant time. -/
theorem ticks_saturate_le (hE : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) :
    (saturate c n E).ticks ≤ 2 * n ^ 3 + 2 * n ^ 2 * E.length + E.length ^ 2 := by
  have h := ticks_loop (c := c) hE (n * n) .init
  rw [left_init, ticks_pushAll] at h
  change _ = 0 + _ at h
  have h1 : ∑ x ∈ Finset.range n ×ˢ Finset.range n,
      (into E x.1).length * (outOf E x.2).length ≤ E.length * E.length := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact Nat.mul_le_mul (sum_length_filter_le (fun e => e.2.2) E)
      (sum_length_filter_le (fun e => e.1) E)
  have h2 : ∑ x ∈ Finset.range n ×ˢ Finset.range n, cost n E x =
      n * n * (2 * n + 2 * E.length) + ∑ x ∈ Finset.range n ×ˢ Finset.range n,
        (into E x.1).length * (outOf E x.2).length := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_product,
      Finset.card_range, smul_eq_mul]
    ring
  have h3 : (saturate c n E).ticks ≤ ∑ x ∈ Finset.range n ×ˢ Finset.range n, cost n E x := by
    unfold saturate
    omega
  calc _ ≤ _ := h3
    _ = _ := h2
    _ ≤ n * n * (2 * n + 2 * E.length) + E.length * E.length := by omega
    _ = _ := by ring

end DolevEvenKarp1982
