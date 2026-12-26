/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.ThreeUsers
public import DolevEvenKarp1982.Saturate
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The security checker

`Protocol.check` decides the security of a protocol. As in Section III of the
paper, it builds an automaton that spells the words `γ α₁[0, 1]`, for the words `γ` that
saboteur `2` can effect in the network of users `0, 1, 2`, and computes its collapsing relation.
The protocol is
insecure if the start state collapses to the final state.

* `secure_iff_check` : the answer is right, for any number of users and saboteurs.
* `ticks_le` : the work is cubic in the length of the protocol.
-/

@[expose] public section

namespace DolevEvenKarp1982

variable {α : Type*}

/-! ### The automaton

A state is a flag and the rest of a word that is being spelled. The flag is `false` inside `γ` and
`true` inside the last word. The start state is `(false, [])`, the state between two words of `γ`,
and the final state is `(true, [])`. -/

/-- The words of a list, as a language. -/
def wordsOf (G : List (List α)) : Language α := {v | v ∈ G}

/-- The states of the automaton. -/
abbrev Pos (α : Type*) := Bool × List α

/-- The transitions that spell a word whose first letter has been spelled already. -/
def restEdges (b : Bool) : List α → List (Pos α × α × Pos α)
  | [] => []
  | a :: r => ((b, a :: r), a, (b, r)) :: restEdges b r

/-- The transitions that spell a word from the start state. -/
def wordEdges (b : Bool) : List α → List (Pos α × α × Pos α)
  | [] => []
  | a :: r => ((false, []), a, (b, r)) :: restEdges b r

/-- The automaton that spells the words `γ w`, for `γ` a sequence of words of `G`. -/
def edges [DecidableEq α] (G : List (List α)) (w : List α) : List (Pos α × α × Pos α) :=
  (G.flatMap (wordEdges false) ++ wordEdges true w).dedup

theorem mem_restEdges {b : Bool} {w : List α} {e : Pos α × α × Pos α} (h : e ∈ restEdges b w) :
    ∃ r, e = ((b, e.2.1 :: r), e.2.1, (b, r)) := by
  induction w with
  | nil => simp [restEdges] at h
  | cons a w ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨w, rfl⟩
    · exact ih h

theorem path_restEdges {E : List (Pos α × α × Pos α)} (b : Bool) {w : List α}
    (hE : ∀ e ∈ restEdges b w, e ∈ E) : Path E (b, w) w (b, []) := by
  induction w with
  | nil => exact .nil _
  | cons a w ih =>
    exact .cons (hE _ List.mem_cons_self) (ih fun e he => hE e (List.mem_cons_of_mem _ he))

theorem path_wordEdges {E : List (Pos α × α × Pos α)} (b : Bool) {w : List α} (hw : w ≠ [])
    (hE : ∀ e ∈ wordEdges b w, e ∈ E) : Path E (false, []) w (b, []) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    exact .cons (hE _ List.mem_cons_self)
      (path_restEdges b fun e he => hE e (List.mem_cons_of_mem _ he))

section edges

variable [DecidableEq α] {G : List (List α)} {w : List α}

theorem mem_edges {s t : Pos α} {a : α} (h : (s, a, t) ∈ edges G w) :
    (∃ b r, s = (b, a :: r) ∧ t = (b, r)) ∨
      ∃ b r, s = (false, []) ∧ t = (b, r) ∧ if b then a :: r = w else a :: r ∈ G := by
  have key : ∀ (b : Bool) (v : List α), (s, a, t) ∈ wordEdges b v →
      (∃ b r, s = (b, a :: r) ∧ t = (b, r)) ∨ ∃ r, s = (false, []) ∧ t = (b, r) ∧ a :: r = v := by
    intro b v hv
    cases v with
    | nil => simp [wordEdges] at hv
    | cons c v =>
      rcases List.mem_cons.1 hv with hv | hv
      · obtain ⟨rfl, rfl, rfl⟩ : s = (false, []) ∧ a = c ∧ t = (b, v) := by simpa using hv
        exact .inr ⟨v, rfl, rfl, rfl⟩
      · obtain ⟨r, hr⟩ := mem_restEdges hv
        simp only [Prod.mk.injEq] at hr
        exact .inl ⟨b, r, hr.1, hr.2.2⟩
  rw [edges, List.mem_dedup, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨v, hv, h⟩ | h
  · exact (key _ _ h).imp_right fun ⟨r, h1, h2, h3⟩ => ⟨false, r, h1, h2, by simpa [h3] using hv⟩
  · exact (key _ _ h).imp_right fun ⟨r, h1, h2, h3⟩ => ⟨true, r, h1, h2, by simpa using h3⟩

theorem path_of_kstar (hw : w ≠ []) {γ : List α} (hγ : γ ∈ KStar.kstar (wordsOf G)) :
    Path (edges G w) (false, []) (γ ++ w) (true, []) := by
  have hE : ∀ e ∈ wordEdges true w, e ∈ edges G w := fun e he =>
    List.mem_dedup.2 (List.mem_append_right _ he)
  refine Path.append ?_ (path_wordEdges true hw hE)
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hγ
  clear hγ
  induction L with
  | nil => exact .nil _
  | cons v L ih =>
    have ih := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    by_cases hv : v = []
    · simpa [hv] using ih
    · refine Path.append (path_wordEdges false hv fun e he => ?_) ih
      exact List.mem_dedup.2 (List.mem_append_left _
        (List.mem_flatMap.2 ⟨v, hL v List.mem_cons_self, he⟩))

theorem kstar_of_path {s : Pos α} {u : List α} (h : Path (edges G w) s u (true, [])) :
    if s.1 then u = s.2 else ∃ γ ∈ KStar.kstar (wordsOf G), u = s.2 ++ (γ ++ w) := by
  induction u generalizing s with
  | nil => cases h; simp
  | cons a u ih =>
    cases h with
    | cons e h =>
      have ih := ih h
      rcases mem_edges e with ⟨b, r, rfl, rfl⟩ | ⟨b, r, rfl, rfl, hr⟩
      · cases b
        · obtain ⟨γ, hγ, rfl⟩ : ∃ γ ∈ KStar.kstar (wordsOf G), u = r ++ (γ ++ w) := by
            simpa using ih
          exact ⟨γ, hγ, rfl⟩
        · obtain rfl : u = r := by simpa using ih
          simp
      · cases b
        · obtain ⟨γ, hγ, rfl⟩ : ∃ γ ∈ KStar.kstar (wordsOf G), u = r ++ (γ ++ w) := by
            simpa using ih
          obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hγ
          have hr : a :: r ∈ G := by simpa using hr
          have : ((a :: r) :: L).flatten ∈ KStar.kstar (wordsOf G) :=
            Language.mem_kstar.2 ⟨_, rfl, fun y hy =>
              (List.mem_cons.1 hy).elim (fun e => e ▸ hr) (hL y)⟩
          exact ⟨_, this, by simp⟩
        · obtain rfl : u = r := by simpa using ih
          have hr : a :: u = w := by simpa using hr
          exact ⟨[], Language.nil_mem_kstar _, by simpa using hr⟩

/-! ### Numbering the states -/

/-- The states of the automaton, without repetitions. -/
def states (G : List (List α)) (w : List α) : List (Pos α) :=
  ((false, []) :: (true, []) :: (edges G w).flatMap fun e => [e.1, e.2.2]).dedup

/-- The transitions between the numbers of the states. -/
def numbered (G : List (List α)) (w : List α) : List (ℕ × α × ℕ) :=
  (edges G w).map fun e => ((states G w).idxOf e.1, e.2.1, (states G w).idxOf e.2.2)

/-- The collapsing relation of the automaton. -/
def collapses (c : α → α → Prop) [DecidableRel c] (G : List (List α)) (w : List α) : State :=
  saturate c (states G w).length (numbered G w)

/-- Does no sequence of words of `G`, followed by `w`, reduce to the empty word? -/
def safe (c : α → α → Prop) [DecidableRel c] (G : List (List α)) (w : List α) : Bool :=
  !w.isEmpty && !mem (collapses c G w).seen
    ((states G w).idxOf (false, []), (states G w).idxOf (true, []))

theorem mem_states {e : Pos α × α × Pos α} (h : e ∈ edges G w) :
    e.1 ∈ states G w ∧ e.2.2 ∈ states G w := by
  simp only [states, List.mem_dedup, List.mem_cons, List.mem_flatMap]
  exact ⟨.inr (.inr ⟨e, h, by simp⟩), .inr (.inr ⟨e, h, by simp⟩)⟩

theorem numbered_lt : ∀ e ∈ numbered G w,
    e.1 < (states G w).length ∧ e.2.2 < (states G w).length := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  exact ⟨List.idxOf_lt_length_iff.2 (mem_states he).1, List.idxOf_lt_length_iff.2 (mem_states he).2⟩

theorem safe_iff {c : α → α → Prop} [DecidableRel c] :
    safe c G w ↔ ¬ ∃ γ ∈ KStar.kstar (wordsOf G), Red c (γ ++ w) [] := by
  by_cases hw : w = []
  · subst hw
    simpa [safe] using ⟨[], Language.nil_mem_kstar _, .refl⟩
  have hs : (false, []) ∈ states G w := by simp [states]
  have ht : (true, []) ∈ states G w := by simp [states]
  have h := mem_saturate (c := c) numbered_lt (q := (states G w).idxOf (true, []))
    (List.idxOf_lt_length_iff.2 hs)
  have hw' : w.isEmpty = false := by simpa using hw
  rw [safe, hw', Bool.not_false, Bool.true_and, Bool.not_eq_true', ← Bool.not_eq_true, collapses, h,
    collapse_iff]
  refine not_congr ⟨fun ⟨u, hu, hr⟩ => ?_, fun ⟨γ, hγ, hr⟩ => ?_⟩
  · have hu := kstar_of_path (Path.of_map _ (fun e he => mem_states he)
      (fun s hs t _ e => (List.idxOf_inj hs).1 e) hs ht hu)
    obtain ⟨γ, hγ, rfl⟩ : ∃ γ ∈ KStar.kstar (wordsOf G), u = γ ++ w := by
      simpa using hu
    exact ⟨γ, hγ, hr⟩
  · exact ⟨_, (path_of_kstar hw hγ).map (states G w).idxOf, hr⟩

end edges

/-! ### The checker -/

variable {V : Vocabulary}

namespace Protocol

/-- The operators of saboteur `2` among the users `0, 1, 2`: the paper's `Σ_Z`. -/
def ownList (V : Vocabulary) : List (Op V (Fin 3)) :=
  (V.indexed.flatMap fun a =>
    if V.isPrivate a then [.idx a 2] else [.idx a 0, .idx a 1, .idx a 2]) ++ V.plain.map .plain

/-- The pairs of distinct users among `0, 1, 2`. -/
def pairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- The words that saboteur `2` can apply in one go. -/
def moves (T : Protocol V) (k : ℕ) : List (List (Op V (Fin 3))) :=
  (ownList V).map (fun o => [o]) ++
    (T.steps.drop k).flatMap fun w => pairs.map fun p => word w p.1 p.2

/-- The security checker. -/
def check (T : Protocol V) (k : ℕ) : Bool := safe Op.Cancels (T.moves k) (word T.first 0 1)

/-- The number of entries that `check` examines while it computes the collapsing relation. -/
def ticks (T : Protocol V) (k : ℕ) : ℕ :=
  (collapses Op.Cancels (T.moves k) (word T.first 0 1)).ticks

theorem mem_ownList {o : Op V (Fin 3)} : o ∈ ownList V ↔ o.UsableBy {2} := by
  rcases o with ⟨a, u⟩ | a
  · simp only [ownList, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false,
      exists_false, or_false, Op.UsableBy, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, -, h⟩ ha
      split at h
      · simp_all
      · next hb =>
        obtain rfl : a = b := by
          simp only [List.mem_cons, Op.idx.injEq, List.not_mem_nil, or_false] at h
          rcases h with h | h | h <;> exact h.1
        exact absurd ha hb
    · intro h
      refine ⟨a, V.mem_indexed a, ?_⟩
      split
      · next ha => simp [h ha]
      · fin_cases u <;> simp
  · exact iff_of_true (List.mem_append_right _ (List.mem_map_of_mem (V.mem_plain a))) trivial

theorem mem_pairs {a b : Fin 3} : (a, b) ∈ pairs ↔ a ≠ b := by
  revert a b
  decide

theorem moves_eq (T : Protocol V) (k : ℕ) :
    wordsOf (T.moves k) = ownWords V {2} + answers (Fin 3) T k := by
  ext w
  change w ∈ T.moves k ↔ w ∈ ownWords V ({2} : Set (Fin 3)) ∨ w ∈ answers (Fin 3) T k
  rw [moves, List.mem_append]
  refine or_congr ?_ ?_
  · simp only [List.mem_map, mem_ownList]
    exact ⟨fun ⟨o, ho, h⟩ => ⟨o, ho, h.symm⟩, fun ⟨o, ho, h⟩ => ⟨o, ho, h.symm⟩⟩
  simp only [List.mem_flatMap, List.mem_map, Prod.exists, mem_pairs, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, a, b, hab, rfl⟩
    exact ⟨k + i, by omega, by omega, a, b, hab, rfl⟩
  · rintro ⟨i, hi, hk, a, b, hab, rfl⟩
    exact ⟨_, ⟨i - k, by omega, rfl⟩, a, b, hab, by simp [Nat.add_sub_cancel' hk]⟩

/-- **The checker is right.** In any network, a ping-pong protocol is secure for two honest users
`x` and `y` against any nonempty set `C` of saboteurs if and only if `check` answers `true`. -/
theorem secure_iff_check {U : Type*} (T : Protocol V) (k : ℕ) {x y : U} {C : Set U} (hxy : x ≠ y)
    (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    T.Secure k x y C ↔ T.check k = true := by
  rw [secure_iff_three_users T k hxy hx hy hC, check, safe_iff, moves_eq]
  rfl

/-! ### The cost -/

/-- The total length of the words of a protocol. -/
def length (T : Protocol V) : ℕ := (T.steps.map List.length).sum

/-- The number of operators on three users, `3` for each indexed operator. -/
def _root_.DolevEvenKarp1982.Vocabulary.size (V : Vocabulary) : ℕ :=
  3 * V.indexed.length + V.plain.length

theorem length_ownList_le : (ownList V).length ≤ V.size := by
  have : ∀ l : List V.Indexed, (l.flatMap fun a => if V.isPrivate a then [Op.idx a (2 : Fin 3)]
      else [.idx a 0, .idx a 1, .idx a 2]).length ≤ 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have := this V.indexed
  rw [ownList, List.length_append, List.length_map, Vocabulary.size]
  omega

theorem length_restEdges (b : Bool) (w : List α) : (restEdges b w).length = w.length := by
  induction w <;> simp_all [restEdges]

theorem length_wordEdges (b : Bool) (w : List α) : (wordEdges b w).length = w.length := by
  cases w <;> simp [wordEdges, length_restEdges]

theorem length_edges_le (T : Protocol V) (k : ℕ) :
    (edges (T.moves k) (word T.first 0 1)).length ≤ 7 * T.length + V.size := by
  have h1 : ∀ L : List (List (Op V Role)),
      ((L.flatMap fun w => pairs.map fun p => word w p.1 p.2).map
        fun w => w.length).sum = 6 * (L.map List.length).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp only [pairs, word, List.map_cons, List.map_nil, List.length_map, List.sum_cons,
        List.sum_nil]
      ring
  have h2 : ((T.steps.drop k).map List.length).sum ≤ T.length := by
    rw [length]
    conv_rhs => rw [← List.take_append_drop k T.steps, List.map_append, List.sum_append]
    exact Nat.le_add_left _ _
  have h3 : T.first.length ≤ T.length := by
    have : ∀ (L : List (List (Op V Role))) (h : 0 < L.length),
        L[0].length ≤ (L.map List.length).sum := by
      intro L h
      cases L with
      | nil => simp at h
      | cons w L => simp
    exact this T.steps T.steps_pos
  have h4 : (((ownList V).map fun o => [o]).map fun w => w.length).sum ≤ V.size := by
    refine le_trans (le_of_eq ?_) length_ownList_le
    simp [Function.comp_def]
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_append, List.length_flatMap, length_wordEdges]
  simp only [length_wordEdges, moves, List.map_append, List.sum_append]
  have h5 : (word T.first (0 : Fin 3) 1).length = T.first.length := by simp [word]
  have := h1 (T.steps.drop k)
  omega

/-- **The checker takes cubic time**: on a protocol whose words have total length `L`, the
algorithm examines at most `25 (7 L + |V| + 1)³` entries. The size of the vocabulary is part of the
bound, as in Corollary 2 of the paper. -/
theorem ticks_le (T : Protocol V) (k : ℕ) : T.ticks k ≤ 25 * (7 * T.length + V.size + 1) ^ 3 := by
  have hn : (states (T.moves k) (word T.first 0 1)).length ≤
      2 * (edges (T.moves k) (word T.first 0 1)).length + 2 := by
    refine (List.dedup_sublist _).length_le.trans ?_
    simp [List.length_flatMap]
    omega
  have he := length_edges_le T k
  have h := ticks_saturate_le (c := Op.Cancels) (numbered_lt (G := T.moves k)
    (w := word T.first 0 1))
  rw [numbered, List.length_map] at h
  change T.ticks k ≤ _ at h
  generalize (edges (T.moves k) (word T.first 0 1)).length = e at *
  generalize (states (T.moves k) (word T.first 0 1)).length = n at *
  generalize 7 * T.length + V.size = L at *
  have h1 : n ≤ 2 * (L + 1) := by omega
  have h2 : e ≤ L + 1 := by omega
  calc _ ≤ _ := h
    _ ≤ 2 * (2 * (L + 1)) ^ 3 + 2 * (2 * (L + 1)) ^ 2 * (L + 1) + (L + 1) ^ 2 := by gcongr
    _ ≤ 2 * (2 * (L + 1)) ^ 3 + 2 * (2 * (L + 1)) ^ 2 * (L + 1) + (L + 1) ^ 3 := by
      gcongr
      · omega
    _ = _ := by ring

end Protocol

end DolevEvenKarp1982
