import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.GrammarViterbi

/-!
Run with `lake env lean scripts/RohrmeierWeightDemo.lean`: finds the cheapest tree of the chords of
each of Rohrmeier's 2020 figures on 12 notes with the Viterbi chart (`GrammarViterbi.lean`), under
three costs: one per rule (the smallest tree, `PTree.cost_one_add_leaves`), the uniform grammar,
and schema costs fitted on his other figures (the figure itself left out). It prints whether the
cheapest tree is the one he draws, and the cost of his. The trees come from `bestCertified`, so each
is proved the cheapest (`RohrmeierWeight.cheapest2020`).
-/

open RohrmeierParse RohrmeierGrammar RohrmeierGrammar.Examples RohrmeierWeight GrammarTree

def g : ZMod 12 := 7
def idx20 := index2020 g

def figs : List (String × PTree 12 × Key 12) :=
  [("Fig. 4 right", fig4b g, K g 0 false), ("Fig. 6", fig6 g, K g 2 true),
   ("Fig. 8", fig8 g, K g 2 false), ("Fig. 9 top", fig9 g, K g 0 false),
   ("Fig. 15", fig15 g, K g 2 true)]

def rank (name : String) (cost : Sym 12 → List (GSym 12) → ℕ) (t : PTree 12) (k : Key 12) :
    IO Unit := do
  match bestCertified (rhs g) idx20 (syms2020 12) cost (.deg 0 k) t.yield with
  | some (c, b) =>
    if b = t then IO.println s!"  {name}: his tree is the cheapest (cost {c})"
    else
      IO.println s!"  {name}: cheapest costs {c}, his {t.cost cost}: {showTree b}"
  | none => IO.println s!"  {name}: no certified tree"

#eval do
  for (name, t, k) in figs do
    IO.println s!"## {name} {t.yield.map chordName}"
    IO.println s!"  schemas in his tree: {repr (schemaCounts g t)}"
    rank "one per rule" (fun _ _ => 1) t k
    rank "uniform grammar" (uniformCost g) t k
    let others := (figs.filter (fun (p : String × PTree 12 × Key 12) => p.1 ≠ name)).map
      (fun (p : String × PTree 12 × Key 12) => p.2.1)
    rank "schema costs from his other figures" (schemaCost g (fitCosts g others)) t k

#eval IO.println s!"Schema costs from all five figures (millibits): {repr (allSchemas.map fun s =>
  (s, fitCosts g (figs.map (·.2.1)) s))}"
