/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
import DolevEvenKarp1982
import Lean

/-! Fails if a declaration of the library depends on an axiom other than Lean's three standard
ones, for example through `sorry` or `native_decide`. -/

open Lean

#print axioms DolevEvenKarp1982.Protocol.secure_iff_three_users
#print axioms DolevEvenKarp1982.Protocol.secure_iff_check
#print axioms DolevEvenKarp1982.Protocol.ticks_le
#print axioms DolevEvenKarp1982.Examples.example2_secure
#print axioms DolevEvenKarp1982.Examples.saturate_figure2
#print axioms DolevEvenKarp1982.Examples.reveal_first_message
#print axioms DolevEvenKarp1982.Examples.reveal_second_message

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`DolevEvenKarp1982).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let axs ← Elab.Command.liftCoreM (collectAxioms c)
        if axs.any (!allowed.contains ·) then bad := bad.push (c, axs)
  if n == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"{n} declarations checked"
