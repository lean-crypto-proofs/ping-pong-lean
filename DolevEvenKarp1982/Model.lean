/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.Computability.Language
public import Mathlib.Algebra.Ring.Parity

/-!
# Two-party ping-pong protocols

Sections I and II of

* D. Dolev, S. Even and R. M. Karp, *On the security of ping-pong protocols*, Information and
  Control 55, 1982, pp. 57-68.

A message is the result of applying a word of operators to a plaintext. The leftmost operator is
the last one applied. The set of operators and their cancellation rules are parameters, as in the
paper. `publicKey` is the paper's example: encryption, decryption, appending and deleting names.
-/

@[expose] public section

namespace DolevEvenKarp1982

/-! ### Operators and cancellation -/

/-- A finite set of operators with their cancellation rules (p. 60). Some operators have a user name
as an index, such as `E_X`, and the others do not, such as `d`. The rules are the same for every
user: a rule is a pair of operators without their indices. -/
structure Vocabulary where
  /-- The operators that have an index. -/
  Indexed : Type
  /-- The operators that have no index. -/
  Plain : Type
  [decIndexed : DecidableEq Indexed]
  [decPlain : DecidableEq Plain]
  /-- All the operators that have an index. -/
  indexed : List Indexed
  /-- All the operators that have no index. -/
  plain : List Plain
  mem_indexed : ∀ a, a ∈ indexed
  mem_plain : ∀ a, a ∈ plain
  /-- User `X` can perform a private operator, such as `D`, only with the index `X`. Everyone can
  perform the other operators, with any index. -/
  isPrivate : Indexed → Bool
  /-- `cancels a b` is the rule `a b = 1`. If both operators have an index, the rule is for equal
  indices. -/
  cancels : Indexed ⊕ Plain → Indexed ⊕ Plain → Bool

attribute [instance] Vocabulary.decIndexed Vocabulary.decPlain

variable {V : Vocabulary} {U W : Type*}

/-- The operators on the messages of a network with users `U`: the paper's set `Σ`. -/
inductive Op (V : Vocabulary) (U : Type*)
  /-- The operator `a` with index `u`. -/
  | idx (a : V.Indexed) (u : U)
  /-- The operator `a`, which has no index. -/
  | plain (a : V.Plain)
  deriving DecidableEq

/-- `a.Cancels b` if `a b = 1` is a cancellation rule. -/
def Op.Cancels : Op V U → Op V U → Prop
  | .idx a u, .idx b v => u = v ∧ V.cancels (.inl a) (.inl b)
  | .idx a _, .plain b => V.cancels (.inl a) (.inr b)
  | .plain a, .idx b _ => V.cancels (.inr a) (.inl b)
  | .plain a, .plain b => V.cancels (.inr a) (.inr b)

instance [DecidableEq U] : DecidableRel (Op.Cancels : Op V U → Op V U → Prop)
  | .idx _ _, .idx _ _ | .idx _ _, .plain _ | .plain _, .idx _ _ | .plain _, .plain _ => by
    unfold Op.Cancels
    infer_instance

/-- The operators that the users in `C` can perform, together: the union of the paper's `Σ_X` for
`X` in `C`. -/
def Op.UsableBy (C : Set U) : Op V U → Prop
  | .idx a u => V.isPrivate a → u ∈ C
  | .plain _ => True

instance {C : Set U} [DecidablePred (· ∈ C)] (o : Op V U) : Decidable (o.UsableBy C) :=
  match o with
  | .idx a u => inferInstanceAs (Decidable (V.isPrivate a → u ∈ C))
  | .plain _ => isTrue trivial

/-- One cancellation: `l a b r` becomes `l r`, where `a b = 1` is a rule. -/
inductive Step {α : Type*} (c : α → α → Prop) : List α → List α → Prop
  | cancel (l r : List α) {a b : α} (h : c a b) : Step c (l ++ a :: b :: r) (l ++ r)

/-- Any number of cancellations. `Red c w []` is the paper's `w̄ = λ`: see `reduced_form_unique`. -/
abbrev Red {α : Type*} (c : α → α → Prop) : List α → List α → Prop :=
  Relation.ReflTransGen (Step c)

/-! ### Protocols -/

/-- The two roles in a protocol: the sender `S` and the receiver `R`. -/
inductive Role
  | S
  | R
  deriving DecidableEq, Repr

/-- The user who plays a role, when `x` plays `S` and `y` plays `R`. -/
def Role.user (x y : U) : Role → U
  | .S => x
  | .R => y

/-- Rename the users of an operator. -/
def Op.map (f : U → W) : Op V U → Op V W
  | .idx a u => .idx a (f u)
  | .plain a => .plain a

/-- `w[x, y]`: the word `w` when `x` plays `S` and `y` plays `R`. -/
def word (w : List (Op V Role)) (x y : U) : List (Op V U) := w.map (Op.map (Role.user x y))

/-- The role that applies the word at index `i` (from 0): the sender starts. -/
def performer (i : ℕ) : Role := if Even i then .S else .R

/-- A ping-pong protocol (p. 61): a sequence of words `α₁, α₂, …, αₗ` with `αᵢ ∈ Σ_S*` for odd `i`
and `αᵢ ∈ Σ_R*` for even `i`. The list is indexed from 0: `steps[i]` is the paper's `αᵢ₊₁`. -/
structure Protocol (V : Vocabulary) where
  steps : List (List (Op V Role))
  steps_pos : 0 < steps.length := by decide
  usable : ∀ (i : ℕ) (hi : i < steps.length), ∀ o ∈ steps[i], o.UsableBy {performer i} := by decide

namespace Protocol

/-- `α₁`, the word that the sender applies to the plaintext. -/
def first (T : Protocol V) : List (Op V Role) := T.steps[0]'T.steps_pos

/-- The operators that saboteurs `C` can perform, as words of one operator. -/
def ownWords (V : Vocabulary) (C : Set U) : Language (Op V U) := {w | ∃ o, o.UsableBy C ∧ w = [o]}

/-- The protocol words that saboteurs can have applied to a message of their choice: `αᵢ[a, b]`, for
any two different users `a` and `b` and any index `i ≥ k` (from 0).

The paper's choice is `k = 0`: all the words. It also mentions the restriction `k = 1`, where the
sender of a conversation applies `α₁` only to plaintexts of its own, which is the choice of Dolev
and Yao (1983). -/
def answers (U : Type*) (T : Protocol V) (k : ℕ) : Language (Op V U) :=
  {w | ∃ (i : ℕ) (hi : i < T.steps.length), k ≤ i ∧ ∃ a b : U, a ≠ b ∧ w = word T.steps[i] a b}

/-- The words that saboteurs `C` can effect (the paper's `Δ`): any sequence of their own operators
and of protocol words. -/
def effectable (T : Protocol V) (k : ℕ) (C : Set U) : Language (Op V U) :=
  KStar.kstar (ownWords V C + answers U T k)

/-- `T` is secure for the users `x` and `y` against the saboteurs `C` if no `γ` that they can effect
recovers the plaintext from the first message: `γ α₁[x, y]` never reduces to the empty word (p. 62).
See `secure_iff_messages` for the later messages. -/
def Secure (T : Protocol V) (k : ℕ) (x y : U) (C : Set U) : Prop :=
  ¬ ∃ γ ∈ T.effectable k C, Red Op.Cancels (γ ++ word T.first x y) []

/-- Message `m` (from 0) between `x` and `y`: `αₘ₊₁[x, y] ⋯ α₁[x, y]`. -/
def message (T : Protocol V) (x y : U) : (m : ℕ) → m < T.steps.length → List (Op V U)
  | 0, _ => word T.first x y
  | m + 1, hm => word T.steps[m + 1] x y ++ T.message x y m (by omega)

end Protocol

/-! ### Public keys and names -/

/-- The indexed operators of the paper's examples. -/
inductive PublicKey
  /-- `E_u`: encrypt with the public key of `u`. -/
  | enc
  /-- `D_u`: decrypt with the private key of `u`. -/
  | dec
  /-- `i_u`: append the name `u`. -/
  | ins
  /-- `d_u`: delete the name `u`, if it is the last one appended. -/
  | del
  deriving DecidableEq

/-- The vocabulary of the paper's examples (p. 60): `E_u`, `D_u`, `i_u`, `d_u` and `d`, which
deletes the last name appended, whatever it is. The rules are `E_u D_u = 1`, `D_u E_u = 1`,
`d_u i_u = 1` and `d i_u = 1`. -/
def publicKey : Vocabulary where
  Indexed := PublicKey
  Plain := Unit
  indexed := [.enc, .dec, .ins, .del]
  plain := [()]
  mem_indexed a := by cases a <;> decide
  mem_plain _ := List.mem_singleton.2 rfl
  isPrivate a := a = .dec
  cancels
    | .inl .enc, .inl .dec | .inl .dec, .inl .enc => true
    | .inl .del, .inl .ins | .inr (), .inl .ins => true
    | _, _ => false

/-- `E_u`. -/
def enc (u : U) : Op publicKey U := .idx PublicKey.enc u
/-- `D_u`. -/
def dec (u : U) : Op publicKey U := .idx PublicKey.dec u
/-- `i_u`. -/
def ins (u : U) : Op publicKey U := .idx PublicKey.ins u
/-- `d_u`. -/
def del (u : U) : Op publicKey U := .idx PublicKey.del u
/-- `d`. -/
def delAny : Op publicKey U := .plain ()

end DolevEvenKarp1982
