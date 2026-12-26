/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevEvenKarp1982.Checker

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

end DolevEvenKarp1982.Examples
