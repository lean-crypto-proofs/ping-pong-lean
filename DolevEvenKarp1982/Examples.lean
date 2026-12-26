/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.Checker
import Mathlib.Tactic.FinCases

/-!
# Examples

The three examples of the paper (pp. 58-59), decided by running the checker inside Lean's kernel,
and the matrix that the paper computes for the second one (p. 66).
-/

@[expose] public section

namespace DolevEvenKarp1982.Examples

open Role

variable {U : Type*} {x y : U} {C : Set U}

/-- Example 1: `S` sends `E_R(M)` and `R` answers `E_S(M)`. -/
def example1 : Protocol publicKey where
  steps := [[enc R], [enc S, dec R]]

/-- Example 2: `S` sends `E_R(M S)` and `R`, after checking the name, answers `E_S(M)`. -/
def example2 : Protocol publicKey where
  steps := [[enc R, ins S], [enc S, del S, dec R]]

/-- Example 3: `S` sends `E_R(E_R(M) S)` and `R`, after checking the name, answers `E_S(M)`. -/
def example3 : Protocol publicKey where
  steps := [[enc R, ins S, enc R], [enc S, dec R, del S, dec R]]

theorem example1_insecure (hxy : x ≠ y) (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    ¬ example1.Secure 0 x y C := by
  rw [Protocol.secure_iff_check _ _ hxy hx hy hC]
  decide +kernel

theorem example2_secure (hxy : x ≠ y) (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    example2.Secure 0 x y C := by
  rw [Protocol.secure_iff_check _ _ hxy hx hy hC]
  decide +kernel

theorem example3_insecure (hxy : x ≠ y) (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    ¬ example3.Secure 0 x y C := by
  rw [Protocol.secure_iff_check _ _ hxy hx hy hC]
  decide +kernel

/-! ### The matrix of Example 2 -/

/-- The automaton of Figure 2, with users `S = 0`, `R = 1` and `Z = 2`. -/
def figure2 : List (ℕ × Op publicKey (Fin 3) × ℕ) :=
  (Protocol.ownList publicKey).map (fun o => (0, o, 0)) ++
  [(0, enc 1, 2), (2, ins 0, 1),
    (0, enc 1, 3), (3, del 1, 4), (4, dec 0, 0),
    (0, enc 2, 5), (5, del 2, 6), (6, dec 0, 0),
    (0, enc 0, 7), (7, del 0, 8), (8, dec 1, 0),
    (0, enc 2, 9), (9, del 2, 10), (10, dec 1, 0)]

/-- The rows of the matrix on p. 66: row `i` lists the states that `i` collapses to. -/
def matrix : List (List ℕ) :=
  [[0, 5, 9], [1], [2], [0, 3, 5, 9], [0, 1, 4, 5, 7, 9], [0, 5, 9], [0, 1, 5, 6, 7, 9],
    [0, 1, 5, 7, 9], [0, 2, 3, 5, 8, 9], [0, 5, 9], [0, 2, 3, 5, 9, 10]]

/-- The algorithm computes the paper's matrix. -/
theorem saturate_figure2 :
    ((List.range 11).map fun i => (List.range 11).filter fun j =>
      mem (saturate Op.Cancels 11 figure2).seen (i, j)) = matrix := by
  decide +kernel

/-! ### The first word -/

/-- `S` sends `E_R(D_S(M))`. -/
def signed : Protocol publicKey where
  steps := [[enc R, dec S]]

/-- `signed` is insecure in the paper's model, where saboteurs can have `α₁` applied to any
message. -/
theorem signed_insecure (hxy : x ≠ y) (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    ¬ signed.Secure 0 x y C := by
  rw [Protocol.secure_iff_check _ _ hxy hx hy hC]
  decide +kernel

/-- `signed` is secure if users apply `α₁` only to plaintexts of their own. -/
theorem signed_secure (hxy : x ≠ y) (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    signed.Secure 1 x y C := by
  rw [Protocol.secure_iff_check _ _ hxy hx hy hC]
  decide +kernel

/-! ### The later messages

The paper defines security by the first message only, because a saboteur who holds a later message
could have obtained it from the first one, with the words `α₂[S, R], …, αᵢ[S, R]` (p. 62, and
`Protocol.secure_iff_messages`). This needs a saboteur who can effect those words. The paper also
mentions a weaker saboteur, who can effect `αᵢ[X, Y]` only if he is `X` (p. 61). For him the first
message is not enough: security has to be defined by all the messages. -/

/-- `S` sends `E_R(M S)` and `R`, after checking the name, answers `M`. -/
def reveal : Protocol publicKey where
  steps := [[enc R, ins S], [del S, dec R]]

/-- The words `αᵢ[z, b]` of the conversations that `z` starts. -/
def started {V : Vocabulary} (T : Protocol V) (z : U) : Language (Op V U) :=
  {w | ∃ (i : ℕ) (hi : i < T.steps.length) (b : U), b ≠ z ∧ w = word T.steps[i] z b}

/-- A saboteur who can effect only the words of the conversations he starts cannot recover the
plaintext from the first message of `reveal`. -/
theorem reveal_first_message :
    ¬ ∃ γ ∈ KStar.kstar (Protocol.ownWords publicKey {2} + started reveal (2 : Fin 3)),
      Red Op.Cancels (γ ++ reveal.message 0 1 0 (by decide)) [] := by
  have h : wordsOf ((Protocol.ownList publicKey).map (fun o => [o]) ++
      reveal.steps.flatMap fun w => [word w 2 0, word w 2 1]) =
      Protocol.ownWords publicKey {2} + started reveal (2 : Fin 3) := by
    ext w
    refine List.mem_append.trans (or_congr ?_ ?_)
    · simp only [List.mem_map, Protocol.mem_ownList]
      exact ⟨fun ⟨o, ho, h⟩ => ⟨o, ho, h.symm⟩, fun ⟨o, ho, h⟩ => ⟨o, ho, h.symm⟩⟩
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, hw, h⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        rcases h with h | h
        exacts [⟨i, hi, 0, by decide, h⟩, ⟨i, hi, 1, by decide, h⟩]
      · rintro ⟨i, hi, b, hb, rfl⟩
        refine ⟨_, List.getElem_mem hi, ?_⟩
        fin_cases b
        exacts [.inl rfl, .inr rfl, absurd rfl hb]
  rw [← h]
  refine safe_iff.1 ?_
  decide +kernel

/-- The second message of `reveal` is the plaintext. -/
theorem reveal_second_message (x y : U) :
    Red Op.Cancels (reveal.message x y 1 (by decide)) [] :=
  .head (.cancel [del x] [ins x] (a := dec y) (b := enc y) ⟨rfl, rfl⟩)
    (.single (.cancel [] [] (a := del x) (b := ins x) ⟨rfl, rfl⟩))

end DolevEvenKarp1982.Examples
