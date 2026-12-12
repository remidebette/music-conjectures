import MusicConjectures.RohrmeierParse

/-!
Run with `lake env lean scripts/RohrmeierParseDemo.lean`: parses the chords of Rohrmeier's
figures with both grammars on 12 notes and prints the smallest trees found, as brackets and JSON.
-/

open RohrmeierParse RohrmeierGrammar.Examples

def g : ZMod 12 := 7
def idx20 := index2020 g
def idx11 := index2011 g

def run20 (name : String) (t : RohrmeierGrammar.PTree 12) (k : RohrmeierGrammar.Key 12) :
    IO Unit := do
  let ts := GrammarTree.parse (RohrmeierGrammar.rhs g) idx20 3 (.deg 0 k) t.yield
  IO.println s!"## 2020 {name} {t.yield.map chordName}: {ts.length} trees"
  for x in ts do IO.println (showTree x)
  for x in ts.take 1 do IO.println ("JSON " ++ treeJsonWith symName x)

def run11 (name : String) (t : Rohrmeier2011.PTree 12) (k : RohrmeierGrammar.Key 12) :
    IO Unit := do
  let ts := GrammarTree.parse (Rohrmeier2011.rhs g) idx11 2 (.piece k) t.yield
  IO.println s!"## 2011 {name} {t.yield.map chordName}: {ts.length} trees"
  for x in ts do IO.println (showTreeWith sym2011Name x)
  for x in ts.take 1 do IO.println ("JSON " ++ treeJsonWith sym2011Name x)

#eval run20 "Fig. 4 right" (fig4b g) (K g 0 false)
#eval run20 "Fig. 6" (fig6 g) (K g 2 true)
#eval run20 "Fig. 8" (fig8 g) (K g 2 false)
#eval run20 "Fig. 9 top" (fig9 g) (K g 0 false)
#eval run20 "Fig. 15" (fig15 g) (K g 2 true)
#eval run11 "Fig. 2" (Rohrmeier2011.Examples.fig2 g) (K g 0 false)
#eval run11 "Fig. 4" (Rohrmeier2011.Examples.fig4a g) (K g 1 true)
#eval run11 "Fig. 5" (Rohrmeier2011.Examples.fig5 g) (K g 0 false)
