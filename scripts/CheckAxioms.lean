import MusicConjectures
import KnownResults
import KnownResultsPaperLib
import KnownResultsCslib
import CFSG.Permutation.BurnsideSchur.Main
import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
import Maroti.Alternating.Bochert
import Cui
import PaperLibDropped

/-!
# Axiom check for the whole library

Run by CI (`lake env lean scripts/CheckAxioms.lean`): for every declaration of a module under
`MusicConjectures`, `KnownResults`, `KnownResultsPaperLib`, `KnownResultsCslib`, the vendored `CFSG`, `Maroti` and `Cui` files or
the copies of `PaperLibDropped`, collect the axioms it depends on, and fail if any is outside `propext`,
`Classical.choice` and `Quot.sound`. This catches `sorry` (`sorryAx`) and `native_decide`
(`Lean.ofReduceBool`) as well. `TwelveHex`, `BackbiteHex` and `TwelveNotes` are not imported (too heavy for
CI), nor the cross-checks of `CrossChecks` (`#print axioms` on them by hand); check them on a machine with enough memory (18 GB and 21 GB for the first two) with
`#print axioms count_twelve_hex`, `#print axioms backbiteLinked_hex` and
`#print axioms TwelveNotes.count_twelve`. `PaperLibDropped` imports only the copies we use; the
others (`PaperLibDroppedUnused`, out of the default target) are checked by adding
`import PaperLibDroppedUnused` here on a machine, after `lake build PaperLibDroppedUnused`.
-/

open Lean Elab Command

elab "#check_all_axioms" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`MusicConjectures).isPrefixOf modName || (`KnownResults).isPrefixOf modName ||
        (`KnownResultsPaperLib).isPrefixOf modName || (`KnownResultsCslib).isPrefixOf modName ||
        (`CFSG).isPrefixOf modName || (`Maroti).isPrefixOf modName || (`Cui).isPrefixOf modName ||
        (`PaperLibDropped).isPrefixOf modName do continue
    for name in data.constNames do
      if name.isInternal then continue
      count := count + 1
      for a in ← liftCoreM (collectAxioms name) do
        unless allowed.contains a do bad := bad.push (name, a)
  if bad.isEmpty then
    logInfo m!"{count} declarations checked: only propext, Classical.choice, Quot.sound"
  else
    throwError m!"{bad.size} uses of other axioms: {bad.toList}"

#check_all_axioms
