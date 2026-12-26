# A verified checker for ping-pong protocols

A program that decides whether a two-party ping-pong protocol is secure, with a Lean 4 proof that its
answer is always right. The result is due to

> D. Dolev, S. Even and R. M. Karp, *On the security of ping-pong protocols*, Information and Control
> 55, 1982, pp. 57-68.
> [doi:10.1016/S0019-9958(82)90401-6](https://doi.org/10.1016/S0019-9958(82)90401-6)

In a ping-pong protocol, a sender `S` and a receiver `R` pass a secret back and forth, each applying a
fixed word of operators to what it receives, such as public-key encryption `E_u`, decryption `D_u`,
appending a name `i_u` and deleting it `d_u`. Saboteurs see every message, can apply every operator
except the private ones of honest users, and can have other users apply protocol words to messages of
their choice. The protocol is secure if they can never recover the secret.

As in the paper, the operators and their cancellation rules, such as `D_u E_u = 1`, are parameters:
any finite `Vocabulary` will do.

## Gaps in the paper

The paper's results are correct as stated. Formalizing them exposed these gaps in the text:

1. **An empty first word is not handled** (p. 63). The definition of a protocol allows `α₁` to be empty,
   which means that the plaintext is sent in the clear. The automaton then needs a path from state 0 to
   state 1 with no edges, which does not exist, so the algorithm would call the protocol secure. `safe`
   in [`Checker.lean`](DolevEvenKarp1982/Checker.lean) treats this case apart.
2. **How a word cancels is taken for granted** (p. 65). The proof of Theorem 1 assumes that a word that
   cancels completely, starting with `σ`, has the form `σ w₁ τ w₂`, where `σ` cancels `τ` and both `w₁`
   and `w₂` cancel completely. This is true, but the paper gives no argument. It is proved in
   [`Collapse.lean`](DolevEvenKarp1982/Collapse.lean) (`red_nil_iff_null`).
3. **The definition of security does not carry over to weaker saboteurs** (pp. 61-62). The paper mentions
   weaker saboteurs, and defines security by the first message only. For one of them, that definition
   misses an attack: see
   [below](#why-the-first-message-is-enough-and-when-it-is-not). For the saboteur that the paper
   studies, the definition is right.

## Results

**The checker is right**, for any number of users and saboteurs.

```lean
theorem secure_iff_check {U : Type*} (T : Protocol V) (k : ℕ) {x y : U} {C : Set U} (hxy : x ≠ y)
    (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    T.Secure k x y C ↔ T.check k = true
```

**Three users are enough.** A protocol is secure in every network if and only if it is secure in the
network of `S`, `R` and one saboteur (Section II of the paper).

```lean
theorem secure_iff_three_users (T : Protocol V) (k : ℕ) {x y : U} {C : Set U} (hxy : x ≠ y)
    (hx : x ∉ C) (hy : y ∉ C) (hC : C.Nonempty) :
    T.Secure k x y C ↔ T.Secure k (0 : Fin 3) 1 {2}
```

**The work is cubic** in the total length of the protocol's words plus the size of the vocabulary
(Theorem 2 and its corollaries).

```lean
theorem ticks_le (T : Protocol V) (k : ℕ) : T.ticks k ≤ 25 * (7 * T.length + V.size + 1) ^ 3
```

`ticks` counts the table and list entries that the main loop examines (`cost` in `Saturate.lean`). It
does not count the construction of the automaton, and it is not a statement about machine
instructions.

## Example

`S` sends `E_R(M S)` and `R`, after checking the name, answers `E_S(M)`. The word is written with the
last operator first. This is Example 2 of the paper.

```lean
def example2 : Protocol publicKey where
  steps := [[enc R, ins S], [enc S, del S, dec R]]

#eval example2.check 0  -- true
```

[`Examples.lean`](DolevEvenKarp1982/Examples.lean) decides the paper's three examples and checks that
the algorithm computes the matrix printed on page 66. The proofs run the checker inside Lean's kernel.

## The parameter `k`

`Secure k` lets saboteurs have users apply the words from index `k` on. `k = 0` is the paper's
definition: they can use every word. The paper mentions that the first word could be excluded, which is
`k = 1` and the choice of Dolev and Yao (1983). The theorems hold for every `k`. The two definitions
differ: `signed_insecure` and `signed_secure` give a protocol that is insecure for `k = 0` and secure
for `k = 1`.

## Why the first message is enough, and when it is not

The paper defines security by the first message only. This loses nothing, because the saboteur can turn
the first message into any later one with the protocol's own words (p. 62). `secure_iff_messages` proves
it for `k ≤ 1`.

The paper also mentions a weaker saboteur, who can effect `αᵢ[X, Y]` only if he is `X` (p. 61). For him
the argument does not apply, and security has to be defined by all the messages. In the protocol
`reveal`, `S` sends `E_R(M S)` and `R` answers `M`. This saboteur cannot recover `M` from the first
message (`reveal_first_message`), but the second message is `M` itself (`reveal_second_message`).

## Contents

| File | Contents |
|---|---|
| [`Model.lean`](DolevEvenKarp1982/Model.lean) | The definitions of Sections I and II: operators, cancellation, protocols, saboteurs, security. To trust the results, read this file and the statements above. |
| [`Collapse.lean`](DolevEvenKarp1982/Collapse.lean) | Reduced forms are unique (`reduced_form_unique`); the collapsing relation of an automaton |
| [`ThreeUsers.lean`](DolevEvenKarp1982/ThreeUsers.lean) | Three users are enough; later messages add nothing (`secure_iff_messages`) |
| [`Saturate.lean`](DolevEvenKarp1982/Saturate.lean) | The algorithm of Section III, its correctness (Theorem 1) and its cost (Theorem 2) |
| [`Checker.lean`](DolevEvenKarp1982/Checker.lean) | The automaton of a protocol, the checker and the main theorems |
| [`Examples.lean`](DolevEvenKarp1982/Examples.lean) | The paper's examples, and the protocols of the two sections above |

## The proof

1. Rename every user other than `S` and `R` to one saboteur. Cancellations survive the renaming, and
   the saboteur can still effect every word, so an attack in any network gives one among three users.
2. With three users, the words that saboteurs can apply to the first message are the paths of a finite
   automaton from its start to its final state.
3. Two states *collapse* if a path between them spells a word that cancels completely. This is the
   least relation that is reflexive, transitive, and closed under adding a cancelling pair of
   transitions around a collapsed pair.
4. A queue algorithm computes that relation. Each pair of states is processed once, which gives both
   termination and the cubic bound.

Two details differ from the paper. For Theorem 1, the paper uses induction on the length of a shortest
collapsing path. Here the words that cancel completely are generated by an inductive definition, and
the proof is by induction on it. For Theorem 2, each pair gets a weight, the number of entries examined
when it is processed, and the total weight of the pairs still to be processed pays for the work.

The paper's remarks on protocols with more than two users are not formalized.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The last command fails if any declaration uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

## License

[Apache 2.0](LICENSE)
