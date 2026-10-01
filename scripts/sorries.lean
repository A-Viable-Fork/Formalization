/-
Sorry inventory. Run: `lake build Blueprint Formalization && lake env lean scripts/sorries.lean`.
Prints one JSON object per line for every declaration in the Formalization or Blueprint modules
that depends, directly or transitively, on an axiom outside propext, Quot.sound and
Classical.choice. A sorry in the closed library is a defect; one in the blueprint is a liability.
`direct` is true when the declaration's own type or value mentions `sorryAx`: those are the floors.
The rest inherit the axiom from a floor they use.
-/
import Lean
import Formalization
import Blueprint
open Lean

def standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]

#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut d := 0
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let lib := mod.getRoot
    unless lib == `Formalization || lib == `Blueprint do continue
    if c.isInternal then continue
    let axs ← Lean.collectAxioms c
    let extra := axs.filter (fun a => !standard.contains a)
    unless extra.isEmpty do
      n := n + 1
      let some ci := env.find? c | continue
      let mentions (e : Expr) := (e.find? fun x => x.isConstOf ``sorryAx).isSome
      let direct := mentions ci.type || ((ci.value? (allowOpaque := true)).map mentions).getD false
      if direct then d := d + 1
      IO.println s!"\{\"decl\": \"{c}\", \"module\": \"{mod}\", \"library\": \"{lib}\", \"direct\": {direct}, \"axioms\": {extra.toList.map (fun a => s!"\"{a}\"")}}"
  IO.println s!"\{\"summary\": true, \"nonstandard\": {n}, \"direct\": {d}}"
