import MusicConjectures.RohrmeierWeight

/-!
Run with `lake env lean scripts/RohrmeierWeightDemo.lean`: parses the chords of Rohrmeier's 2020
figures on 12 notes, ranking trees three ways (by size, by the uniform grammar, by schema costs
fitted on his other figures, leaving the figure itself out), and prints where the tree he draws
comes in each ranking. Fig. 8 (twelve chords) is not parsed, only used to fit costs: it did not finish in 90 minutes.
-/

open RohrmeierParse RohrmeierGrammar RohrmeierGrammar.Examples RohrmeierWeight GrammarTree

def g : ZMod 12 := 7
def idx20 := index2020 g

def figs : List (String × PTree 12 × Key 12) :=
  [("Fig. 4 right", fig4b g, K g 0 false), ("Fig. 6", fig6 g, K g 2 true),
   ("Fig. 8", fig8 g, K g 2 false), ("Fig. 9 top", fig9 g, K g 0 false),
   ("Fig. 15", fig15 g, K g 2 true)]

def place (ts : List (PTree 12)) (t : PTree 12) : String :=
  match ts.idxOf? t with
  | some i => s!"{i + 1} of {ts.length}"
  | none => s!"not among the {ts.length} kept"

def rank (name : String) (key : PTree 12 → ℕ) (t : PTree 12) (k : Key 12) : IO Unit := do
  let ts := parse (rhs g) idx20 3 (.deg 0 k) t.yield key
  IO.println s!"  {name}: Rohrmeier's tree {place ts t}"
  match ts with
  | best :: _ => if best ≠ t then IO.println s!"    first instead: {showTree best}" else pure ()
  | [] => pure ()

def study (i : ℕ) : IO Unit := do
  let some (name, t, k) := figs[i]? | pure ()
  IO.println s!"## {name} {t.yield.map chordName}"
  IO.println s!"  schemas in his tree: {repr (schemaCounts g t)}"
  rank "by size" PTree.size t k
  rank "uniform grammar" (PTree.cost (uniformCost g)) t k
  let others := (figs.filter (fun (p : String × PTree 12 × Key 12) => p.1 ≠ name)).map
    (fun (p : String × PTree 12 × Key 12) => p.2.1)
  rank "schema costs from his other figures" (PTree.cost (schemaCost g (fitCosts g others))) t k

-- Fig. 8 (`study 2`) is used for fitting only.
#eval study 0
#eval study 1
#eval study 3
#eval study 4

#eval IO.println s!"Schema costs from all five figures (millibits): {repr (allSchemas.map fun s =>
  (s, fitCosts g (figs.map (·.2.1)) s))}"
