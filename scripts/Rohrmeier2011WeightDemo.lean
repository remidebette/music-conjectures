import MusicConjectures.Grammar.Rohrmeier2011Weight
import MusicConjectures.Grammar.GrammarViterbi

/-!
Run with `lake env lean scripts/Rohrmeier2011WeightDemo.lean`: finds the cheapest tree of the
chords of each of Rohrmeier's 2011 figures on 12 notes (Figs. 2, 4 in both analyses, 5), as a piece
in the key of the figure, with the Viterbi chart (`GrammarViterbi.lean`), under three costs: one
per rule (the smallest tree), the uniform grammar, and schema costs fitted on his other figures
(the figure itself left out; for Fig. 4, both of its analyses left out). It prints whether the
cheapest tree is the one he draws, and the cost of his. The trees come from `bestCertified`, so
each is proved the cheapest (`Rohrmeier2011Weight.cheapest2011`).

The costs are read from tables computed once (the interpreter would otherwise recompute
`rhs` or the fit at each step of the chart).
-/

open Rohrmeier2011 Rohrmeier2011.Examples Rohrmeier2011Weight RohrmeierParse GrammarTree

def g : ZMod 12 := 7
def idx11 := index2011 g

/-- Name, tree, key, and the group of the figure (the two analyses of Fig. 4 share one). -/
abbrev Fig := String × Rohrmeier2011.PTree 12 × RohrmeierGrammar.Key 12 × ℕ

def figs : List Fig :=
  [("Fig. 2", fig2 g, RohrmeierGrammar.Examples.K g 0 false, 2),
   ("Fig. 4, analysis 1", fig4a g, RohrmeierGrammar.Examples.K g 1 true, 4),
   ("Fig. 4, analysis 2", fig4b g, RohrmeierGrammar.Examples.K g 1 true, 4),
   ("Fig. 5", fig5 g, RohrmeierGrammar.Examples.K g 0 false, 5)]

/-- The uniform grammar as a table on the codes of the symbols. -/
def uniformTab : Array ℕ :=
  (syms2011 12).foldl (init := Array.replicate (51 * 12) 0) fun a X =>
    a.set! (code2011 X) (RohrmeierWeight.milliBits (rhs g X).length)

def tabCost (tab : Array ℕ) (X : Sym 12) (_ : List (GSym 12)) : ℕ := tab.getD (code2011 X) 0

def schemaIdx (s : Schema) : ℕ := allSchemas.idxOf s

/-- Schema costs as a table on the schemas. -/
def schemaTab (ts : List (Rohrmeier2011.PTree 12)) : Array ℕ :=
  (allSchemas.map (fitCosts g ts)).toArray

def schemaTabCost (tab : Array ℕ) (X : Sym 12) (o : List (GSym 12)) : ℕ :=
  tab.getD (schemaIdx (schemaOf g X o)) 0

def rank (name : String) (cost : Sym 12 → List (GSym 12) → ℕ) (t : Rohrmeier2011.PTree 12)
    (k : RohrmeierGrammar.Key 12) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := bestCertified (rhs g) idx11 (syms2011 12) cost (.piece k) t.yield
  match r with
  | some (c, b) =>
    let t1 ← IO.monoMsNow
    if b = t then IO.println s!"  {name}: his tree is the cheapest (cost {c}) [{t1 - t0} ms]"
    else
      IO.println s!"  {name}: cheapest costs {c}, his {t.cost cost} [{t1 - t0} ms]: {showTreeWith sym2011Name b}"
  | none => IO.println s!"  {name}: no certified tree"

#eval do
  for (name, t, k, grp) in figs do
    IO.println s!"## {name} {t.yield.map chordName}"
    IO.println s!"  schemas in his tree: {repr (schemaCounts g t)}"
    IO.println s!"  a step of his tree classified `other`: {(schemas g t).contains .other}"
    rank "one per rule" (fun _ _ => 1) t k
    rank "uniform grammar" (tabCost uniformTab) t k
    let others := (figs.filter (fun (p : Fig) => p.2.2.2 ≠ grp)).map (fun (p : Fig) => p.2.1)
    let tab := schemaTab others
    rank "schema costs from his other figures" (schemaTabCost tab) t k

#eval IO.println s!"Schema costs from all four trees (millibits): {repr (allSchemas.zip
  (schemaTab (figs.map (fun (p : Fig) => p.2.1))).toList)}"
