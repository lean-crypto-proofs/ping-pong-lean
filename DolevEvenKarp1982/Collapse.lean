/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.Model
public import Mathlib.Logic.Relation

/-!
# The collapsing relation of an automaton

An automaton is a list of transitions `(p, a, q)`. Two states `p` and `q` *collapse* if some path
from `p` to `q` spells a word that reduces to the empty word. `collapse_iff` shows that this
relation is the least one that is reflexive, transitive, and relates `p` to `q` whenever there are
transitions `(p, a, p')` and `(q', b, q)` such that `a b` cancels and `p'` collapses to `q'`.
-/

@[expose] public section

namespace DolevEvenKarp1982

variable {α σ τ : Type*} {c : α → α → Prop}

theorem Red.lift {c' : τ → τ → Prop} (f : List α → List τ)
    (hf : ∀ v w, Step c v w → Step c' (f v) (f w)) {v w : List α} (h : Red c v w) :
    Red c' (f v) (f w) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hf _ _ h)

/-! ### The reduced form is unique

The paper's argument (p. 60): if `a b = 1` and `b c = 1` are rules then `a = c`, so two
cancellations that overlap give the same word. -/

theorem Step.diamond (hc : ∀ a b d, c a b → c b d → a = d) {u v w : List α} (hv : Step c u v)
    (hw : Step c u w) : v = w ∨ ∃ t, Step c v t ∧ Step c w t := by
  -- the case where the first cancellation is not to the right of the second
  have key : ∀ (l t r r' : List α) (a b a' b' : α), c a b → c a' b' →
      a :: b :: r = t ++ a' :: b' :: r' →
      l ++ r = l ++ t ++ r' ∨ ∃ z, Step c (l ++ r) z ∧ Step c (l ++ t ++ r') z := by
    intro l t r r' a b a' b' hab hab' h
    rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      simp [h.2.2]
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain rfl := hc _ _ _ hab hab'
      simp
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine .inr ⟨l ++ t ++ r', ?_, ?_⟩
      · simpa using Step.cancel (l ++ t) r' hab'
      · simpa using Step.cancel l (t ++ r') hab
  generalize hu : u = u' at hw
  obtain ⟨l, r, hab⟩ := hv
  obtain ⟨l', r', hab'⟩ := hw
  rcases List.append_eq_append_iff.1 hu with ⟨t, rfl, h⟩ | ⟨t, rfl, h⟩
  · exact key l t r r' _ _ _ _ hab hab' h
  · rcases key l' t r' r _ _ _ _ hab' hab h with h | ⟨z, h1, h2⟩
    · exact .inl h.symm
    · exact .inr ⟨z, h2, h1⟩

/-- The Church-Rosser property (p. 61): if a word reduces to `v` and to `w`, and no rule applies to
either, then `v = w`. -/
theorem reduced_form_unique (hc : ∀ a b d, c a b → c b d → a = d) {u v w : List α}
    (hv : Red c u v) (hw : Red c u w) (hv' : ∀ t, ¬ Step c v t) (hw' : ∀ t, ¬ Step c w t) :
    v = w := by
  obtain ⟨t, h1, h2⟩ := Relation.church_rosser (fun x y z hy hz => by
    rcases hy.diamond hc hz with rfl | ⟨t, h1, h2⟩
    · exact ⟨y, .refl, .refl⟩
    · exact ⟨t, .single h1, .single h2⟩) hv hw
  have key : ∀ v : List α, (∀ t, ¬ Step c v t) → Red c v t → v = t := fun v hv h =>
    (Relation.ReflTransGen.cases_head h).elim id fun ⟨s, hs, _⟩ => absurd hs (hv s)
  exact (key v hv' h1).trans (key w hw' h2).symm

/-- The public-key vocabulary satisfies the condition of `reduced_form_unique`. -/
theorem publicKey_cancels_unique {U : Type*} (a b d : Op publicKey U) (h : a.Cancels b)
    (h' : b.Cancels d) : a = d := by
  rcases a with ⟨_ | _ | _ | _, u⟩ | _ <;> rcases b with ⟨_ | _ | _ | _, v⟩ | _ <;>
    rcases d with ⟨_ | _ | _ | _, w⟩ | _ <;>
    simp_all [Op.Cancels, publicKey]

/-! ### Collapsing words -/

/-- The words that cancel completely, generated from the inside out. -/
inductive Null (c : α → α → Prop) : List α → Prop
  | nil : Null c []
  | wrap {a b : α} {w : List α} (h : c a b) : Null c w → Null c (a :: (w ++ [b]))
  | append {v w : List α} : Null c v → Null c w → Null c (v ++ w)

theorem Null.insert {a b : α} (hab : c a b) {w : List α} (hw : Null c w) :
    ∀ l r, w = l ++ r → Null c (l ++ a :: b :: r) := by
  have pair : Null c [a, b] := .wrap hab .nil
  induction hw with
  | nil =>
    intro l r h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact pair
  | @wrap d e w hde hw ih =>
    intro l r h
    rcases l with _ | ⟨d', l⟩
    · subst h
      exact pair.append (.wrap hde hw)
    · obtain rfl : d = d' := (List.cons.inj h).1
      rcases List.eq_nil_or_concat r with rfl | ⟨r, e', rfl⟩
      · have := (Null.wrap hde hw).append pair
        rw [h] at this
        simpa using this
      · rw [List.concat_eq_append, ← List.append_assoc] at h
        obtain ⟨h', he⟩ := List.append_inj' (s₁ := d :: w) h rfl
        obtain rfl : e = e' := by simpa using he
        simpa using Null.wrap hde (ih l r (List.cons.inj h').2)
  | @append v w hv hw ihv ihw =>
    intro l r h
    rcases List.append_eq_append_iff.1 h with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · simpa using hv.append (ihw t r rfl)
    · simpa using (ihv l t rfl).append hw

theorem Null.red {w : List α} (h : Null c w) : Red c w [] := by
  induction h with
  | nil => exact .refl
  | @wrap a b w hab _ ih =>
    have : Red c (a :: (w ++ [b])) (a :: ([] ++ [b])) := by
      refine Red.lift (fun w => a :: (w ++ [b])) ?_ ih
      rintro _ _ ⟨l, r, h⟩
      simpa using Step.cancel (a :: l) (r ++ [b]) h
    exact this.tail (Step.cancel [] [] hab)
  | @append v w _ _ ihv ihw =>
    have : Red c (v ++ w) ([] ++ w) := by
      refine Red.lift (fun v => v ++ w) ?_ ihv
      rintro _ _ ⟨l, r, h⟩
      simpa using Step.cancel l (r ++ w) h
    exact this.trans ihw

theorem red_nil_iff_null {w : List α} : Red c w [] ↔ Null c w := by
  refine ⟨fun h => ?_, Null.red⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .nil
  | head h _ ih =>
    obtain ⟨l, r, hab⟩ := h
    exact ih.insert hab l r rfl

/-- `Path E p w q`: a path from `p` to `q` along transitions of `E` spells `w`. -/
inductive Path (E : List (σ × α × σ)) : σ → List α → σ → Prop
  | nil (p : σ) : Path E p [] p
  | cons {p q r : σ} {a : α} {w : List α} : (p, a, q) ∈ E → Path E q w r → Path E p (a :: w) r

namespace Path

variable {E : List (σ × α × σ)} {p q r : σ} {v w : List α}

theorem append (h : Path E p v q) (h' : Path E q w r) : Path E p (v ++ w) r := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e (ih h')

theorem split (h : Path E p (v ++ w) r) : ∃ q, Path E p v q ∧ Path E q w r := by
  induction v generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons a v ih =>
    cases h with
    | cons e h =>
      obtain ⟨q, h1, h2⟩ := ih h
      exact ⟨q, .cons e h1, h2⟩

theorem map (f : σ → τ) (h : Path E p w q) :
    Path (E.map fun e => (f e.1, e.2.1, f e.2.2)) (f p) w (f q) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (List.mem_map.2 ⟨_, e, rfl⟩) ih

/-- Renaming the states does not add paths if it is injective on the states in use. -/
theorem of_map (f : σ → τ) {S : List σ} (hS : ∀ e ∈ E, e.1 ∈ S ∧ e.2.2 ∈ S)
    (hf : ∀ s ∈ S, ∀ t ∈ S, f s = f t → s = t) (hp : p ∈ S) (hq : q ∈ S)
    (h : Path (E.map fun e => (f e.1, e.2.1, f e.2.2)) (f p) w (f q)) : Path E p w q := by
  induction w generalizing p with
  | nil =>
    generalize hs : f p = s at h
    generalize ht : f q = t at h
    cases h
    exact hf p hp q hq (hs.trans ht.symm) ▸ .nil p
  | cons a w ih =>
    generalize hs : f p = s at h
    cases h with
    | cons e h =>
      obtain ⟨⟨p', a', r⟩, he, heq⟩ := List.mem_map.1 e
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, rfl, rfl⟩ := heq
      obtain rfl := hf p' (hS _ he).1 p hp (h1.trans hs.symm)
      exact .cons he (ih (hS _ he).2 h)

end Path

/-- The collapsing relation. -/
inductive Collapse (c : α → α → Prop) (E : List (σ × α × σ)) : σ → σ → Prop
  | refl (p : σ) : Collapse c E p p
  | trans {p q r : σ} : Collapse c E p q → Collapse c E q r → Collapse c E p r
  | wrap {p p' q' q : σ} {a b : α} : (p, a, p') ∈ E → Collapse c E p' q' → (q', b, q) ∈ E →
      c a b → Collapse c E p q

/-- `p` collapses to `q` if and only if some path from `p` to `q` spells a word that reduces to the
empty word. -/
theorem collapse_iff {E : List (σ × α × σ)} {p q : σ} :
    Collapse c E p q ↔ ∃ w, Path E p w q ∧ Red c w [] := by
  simp only [red_nil_iff_null]
  constructor
  · intro h
    induction h with
    | refl p => exact ⟨[], .nil p, .nil⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨v, hv, nv⟩ := ih1
      obtain ⟨w, hw, nw⟩ := ih2
      exact ⟨v ++ w, hv.append hw, nv.append nw⟩
    | wrap e1 _ e2 hab ih =>
      obtain ⟨w, hw, nw⟩ := ih
      exact ⟨_, .cons e1 (hw.append (.cons e2 (.nil _))), .wrap hab nw⟩
  · rintro ⟨w, hw, nw⟩
    induction nw generalizing p q with
    | nil => cases hw; exact .refl _
    | wrap hab _ ih =>
      cases hw with
      | cons e1 h =>
        obtain ⟨r, h1, h2⟩ := h.split
        cases h2 with
        | cons e2 h3 => cases h3; exact .wrap e1 (ih h1) e2 hab
    | append _ _ ih1 ih2 =>
      obtain ⟨r, h1, h2⟩ := hw.split
      exact (ih1 h1).trans (ih2 h2)

end DolevEvenKarp1982
