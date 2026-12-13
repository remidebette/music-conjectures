import MusicConjectures.Grammar.Rohrmeier2011To2020
import MusicConjectures.Grammar.RohrmeierParse

/-!
Run with `lake env lean scripts/Rohrmeier2011To2020Demo.lean`: translates Rohrmeier's 2011 trees
(`Rohrmeier2011.Examples`, and the 2011-style analysis of his 2020 Fig. 9) into trees of his 2020
grammar on 12 notes, prints both, says whether the translation is a valid 2020 tree, and which
2011 steps do not translate. What is printed here is evidence; the theorems are in
`MusicConjectures/Grammar/Rohrmeier2011To2020.lean` (`okSteps_figures`, `translate_fig9`).
-/

open RohrmeierParse Rohrmeier2011To2020

def g : ZMod 12 := 7

/-- The 2011 steps of a tree that do not become 2020 rules. -/
partial def badSteps : Rohrmeier2011.PTree 12 → List String
  | .term _ => []
  | .node X ts =>
    let here := if isRep X || okStep g X (ts.map GrammarTree.PTree.sym) then [] else
      [sym2011Name X ++ " → " ++ " ".intercalate (ts.map fun t => match t with
        | .term c => chordName c
        | .node Y _ => sym2011Name Y)]
    here ++ ts.flatMap badSteps

def run (name : String) (t : Rohrmeier2011.PTree 12) : IO Unit := do
  let u := translate g t
  IO.println s!"## {name}: {t.yield.map chordName}"
  IO.println s!"2011  {showTreeWith sym2011Name t}"
  IO.println s!"2020  {showTree u}"
  IO.println s!"same chords: {decide (u.yield = t.yield)}; valid 2020 tree: {u.valid (RohrmeierGrammar.rhs g)}"
  let bad := badSteps t
  if !bad.isEmpty then IO.println s!"steps with no 2020 counterpart: {bad}"
  IO.println ""

#eval run "2011 Fig. 2" (Rohrmeier2011.Examples.fig2 g)
#eval run "2011 Fig. 4, first analysis" (Rohrmeier2011.Examples.fig4a g)
#eval run "2011 Fig. 4, second analysis" (Rohrmeier2011.Examples.fig4b g)
#eval run "2011 Fig. 5" (Rohrmeier2011.Examples.fig5 g)
#eval run "2020 Fig. 9, 2011-style analysis" (Examples.fig9 g)
#eval do
  IO.println s!"2020 Fig. 9 as Rohrmeier draws it: {showTree (RohrmeierGrammar.Examples.fig9 g)}"
  IO.println s!"translation equal to it: {decide (translate g (Examples.fig9 g) = RohrmeierGrammar.Examples.fig9 g)}"
#eval run "half cadence" (Examples.halfCadence g)
#eval run "deceptive ending" (Examples.deceptive2011 g)
#eval IO.println s!"deceptive ending, a 2020 tree: {showTree (Examples.deceptive2020 g)}"
