import MusicConjectures.Steedman1984
import MusicConjectures.RohrmeierParse
import MusicConjectures.GrammarViterbi

/-!
Run with `lake env lean scripts/SteedmanHarmTraceDemo.lean`: on 12 notes, the smallest tree of
the context-free core of Steedman's 1984 grammar for his examples (1) and (2), and the recogniser
of the core on his examples (the ones that use rules 3–6 are not in the core).
-/

open Steedman1984 Steedman1984.Examples RohrmeierParse ProgressionClock

def g : ZMod 12 := 7
def idxS := Steedman1984.index g

def sName : CSym 12 → String
  | .start k m => "S12" ++ (if m then "m" else "") ++ "[" ++ noteName k ++ "]"
  | .line i _ _ => "L" ++ toString (i.val + 1)
  | .chord c l => noteName c.root ++ (if c.dim then "°7" else (if c.minor then "m" else "") ++
      (if c.sev then "7" else "")) ++ "/" ++ toString (2 ^ l.val) ++ "b"

def runS (name : String) (e : Ex) : IO Unit := do
  let w := e.chords g
  match GrammarTree.best (coreRhs g) idxS (fun _ _ => 1) (.start (iv g 0) false) w with
  | some (k, t) => IO.println s!"Steedman {name} {w.map chordName}: {k} rules\n  {showTreeWith sName t}"
  | none => IO.println s!"Steedman {name} {w.map chordName}: no tree of the core"

#eval runS "(1)" ex1
#eval runS "(2)" ex2

#eval do
  for (name, e) in [("(1)", ex1), ("(2)", ex2), ("(8)", ex8), ("(15)", ex15), ("(24)", ex24),
      ("Fig. 1 (b)", figB)] do
    IO.println s!"Steedman core recognises {name}: {GrammarTree.recognise (coreRhs g) (syms 12)
      (.start (iv g 0) false) (e.chords g)}"
