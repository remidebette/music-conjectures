import MusicConjectures
import KnownResults
import KnownResultsPaperLib
import CFSG.Permutation.BurnsideSchur.Main

/-!
# Axiom check for the whole library

Run by CI (`lake env lean scripts/CheckAxioms.lean`): for every declaration of a module under
`MusicConjectures`, `KnownResults`, `KnownResultsPaperLib` or the vendored `CFSG` slice, collect the axioms it depends on, and fail if any is outside `propext`,
`Classical.choice` and `Quot.sound`. This catches `sorry` (`sorryAx`) and `native_decide`
(`Lean.ofReduceBool`) as well. `TwelveHex`, `BackbiteHex` and `TwelveNotes` are not imported (too heavy for
CI), nor the cross-checks of `CrossChecks` (`#print axioms` on them by hand); check them on a machine with enough memory (18 GB and 21 GB for the first two) with
`#print axioms count_twelve_hex`, `#print axioms backbiteLinked_hex` and
`#print axioms TwelveNotes.count_twelve`.
-/

open Lean Elab Command

elab "#check_all_axioms" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.map₁.toList do
    if name.isInternal then continue
    let some mod := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[mod.toNat]!
    unless (`MusicConjectures).isPrefixOf modName || (`KnownResults).isPrefixOf modName ||
        (`KnownResultsPaperLib).isPrefixOf modName || (`CFSG).isPrefixOf modName do continue
    count := count + 1
    for a in ← liftCoreM (collectAxioms name) do
      unless allowed.contains a do bad := bad.push (name, a)
  if bad.isEmpty then
    logInfo m!"{count} declarations checked: only propext, Classical.choice, Quot.sound"
  else
    throwError m!"{bad.size} uses of other axioms: {bad.toList}"

#check_all_axioms
