/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.Collapse
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Three users are enough

Whatever the number of users and of saboteurs, a protocol is secure if and only if it is secure in a
network of three users: the two who run it and one saboteur.
-/

@[expose] public section

namespace DolevEvenKarp1982

variable {V : Vocabulary} {U W : Type*}

theorem Op.Cancels.map (f : U → W) {a b : Op V U} (h : a.Cancels b) :
    (a.map f).Cancels (b.map f) := by
  rcases a with ⟨a, u⟩ | a <;> rcases b with ⟨b, v⟩ | b
  · exact ⟨congrArg f h.1, h.2⟩
  all_goals exact h

theorem Red.map (f : U → W) {v w : List (Op V U)} (h : Red Op.Cancels v w) :
    Red Op.Cancels (v.map (Op.map f)) (w.map (Op.map f)) := by
  refine Red.lift _ ?_ h
  rintro _ _ ⟨l, r, hab⟩
  simpa using Step.cancel (l.map (Op.map f)) (r.map (Op.map f)) (hab.map f)

theorem map_word (f : U → W) (w : List (Op V Role)) (x y : U) :
    (word w x y).map (Op.map f) = word w (f x) (f y) := by
  simp only [word, List.map_map]
  refine List.map_congr_left fun o _ => ?_
  rcases o with ⟨a, r⟩ | a
  · cases r <;> rfl
  · rfl

namespace Protocol

variable {T : Protocol V} {k : ℕ}

theorem effectable_append {C : Set U} {v w : List (Op V U)} (hv : v ∈ T.effectable k C)
    (hw : w ∈ T.effectable k C) : v ++ w ∈ T.effectable k C := by
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hv
  obtain ⟨M, rfl, hM⟩ := Language.mem_kstar.1 hw
  exact Language.mem_kstar.2 ⟨L ++ M, by simp, fun y hy =>
    (List.mem_append.1 hy).elim (hL y) (hM y)⟩

theorem effectable_of_usable {C : Set U} {w : List (Op V U)} (h : ∀ o ∈ w, o.UsableBy C) :
    w ∈ T.effectable k C := by
  refine Language.mem_kstar.2 ⟨w.map fun o => [o], by simp [← List.flatMap_def], fun y hy => ?_⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
  exact Or.inl ⟨o, h o ho, rfl⟩

theorem effectable_of_answer {C : Set U} {w : List (Op V U)} (h : w ∈ answers U T k) :
    w ∈ T.effectable k C :=
  Language.mem_kstar.2 ⟨[w], by simp, fun _ hy => List.mem_singleton.1 hy ▸ Or.inr h⟩

/-- A renaming of users maps words that saboteurs can effect to words that they can effect if
it sends saboteurs to saboteurs and only ever identifies two users by sending both to a saboteur. -/
theorem effectable_map {C : Set U} {C' : Set W} (f : U → W) (hC : ∀ c ∈ C, f c ∈ C')
    (hf : ∀ a b, a ≠ b → f a = f b → f a ∈ C') {γ : List (Op V U)} (hγ : γ ∈ T.effectable k C) :
    γ.map (Op.map f) ∈ T.effectable k C' := by
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hγ
  clear hγ
  induction L with
  | nil => exact effectable_of_usable (by simp)
  | cons w L ih =>
    rw [List.flatten_cons, List.map_append]
    refine effectable_append ?_ (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rcases hL w List.mem_cons_self with ⟨o, ho, rfl⟩ | ⟨i, hi, hk, a, b, hab, rfl⟩
    · refine effectable_of_usable ?_
      intro _ ho'
      obtain rfl : _ = o.map f := by simpa using ho'
      rcases o with ⟨a, u⟩ | a
      · exact fun ha => hC u (ho ha)
      · trivial
    · rw [map_word]
      by_cases h : f a = f b
      · refine effectable_of_usable ?_
        intro o ho
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 ho
        have := hf a b hab h
        rcases s with ⟨a', r⟩ | a'
        · intro _
          cases r
          exacts [this, h ▸ this]
        · trivial
      · exact effectable_of_answer ⟨i, hi, hk, _, _, h, rfl⟩

/-- Three users are enough: in any network, `T` is secure for two honest users `x` and `y` against
any nonempty set of saboteurs if and only if it is secure for users `0` and `1` against `2` in the
network of users `0, 1, 2`. -/
theorem secure_iff_three_users (T : Protocol V) (k : ℕ) {x y : U} {C : Set U} (hxy : x ≠ y)
    (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    T.Secure k x y C ↔ T.Secure k (0 : Fin 3) 1 {2} := by
  classical
  obtain ⟨z, hz⟩ := hC
  have hzx : z ≠ x := fun h => hx (h ▸ hz)
  have hzy : z ≠ y := fun h => hy (h ▸ hz)
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, h⟩
    let f : U → Fin 3 := fun u => if u = x then 0 else if u = y then 1 else 2
    refine ⟨γ.map (Op.map f), effectable_map f ?_ ?_ hγ, ?_⟩
    · intro c hc
      have h1 : c ≠ x := fun h => hx (h ▸ hc)
      have h2 : c ≠ y := fun h => hy (h ▸ hc)
      simp [f, h1, h2]
    · intro a b hab h
      by_cases h1 : a = x <;> by_cases h2 : a = y <;> by_cases h3 : b = x <;>
        by_cases h4 : b = y <;> simp_all [f]
    · simpa [map_word, f, hxy.symm] using h.map f
  · rintro ⟨γ, hγ, h⟩
    let f : Fin 3 → U := ![x, y, z]
    refine ⟨γ.map (Op.map f), effectable_map f ?_ ?_ hγ, ?_⟩
    · rintro _ rfl
      exact hz
    · intro a b hab h
      fin_cases a <;> fin_cases b <;> simp_all [f]
    · simpa [map_word, f] using h.map f

/-- With `k ≤ 1`, a protocol is secure if and only if no message between `x` and `y`, first or
later, can be reduced to the plaintext. -/
theorem secure_iff_messages (T : Protocol V) {k : ℕ} (hk : k ≤ 1) {x y : U} (hxy : x ≠ y)
    (C : Set U) :
    T.Secure k x y C ↔ ¬ ∃ γ ∈ T.effectable k C, ∃ (m : ℕ) (hm : m < T.steps.length),
      Red Op.Cancels (γ ++ T.message x y m hm) [] := by
  refine not_congr ⟨fun ⟨γ, hγ, h⟩ => ⟨γ, hγ, 0, T.steps_pos, h⟩, ?_⟩
  rintro ⟨γ, hγ, m, hm, h⟩
  induction m generalizing γ with
  | zero => exact ⟨γ, hγ, h⟩
  | succ m ih =>
    refine ih (γ ++ word T.steps[m + 1] x y) (effectable_append hγ (effectable_of_answer
      ⟨m + 1, hm, by omega, x, y, hxy, rfl⟩)) (by omega) ?_
    simpa [message] using h

end Protocol

end DolevEvenKarp1982
