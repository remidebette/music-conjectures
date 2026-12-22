import MusicConjectures.Grammar.Steedman1984
import MusicConjectures.Grammar.HarmTrace
import MusicConjectures.Grammar.HarmTraceWeight
import MusicConjectures.Grammar.RohrmeierParse
import MusicConjectures.Grammar.GrammarViterbi

/-!
Run with `lake env lean scripts/SteedmanHarmTraceDemo.lean`: on 12 notes, the smallest tree of
the context-free core of Steedman's 1984 grammar for his examples (1) and (2), and the recogniser
of the core on his examples (the ones that use rules 3–6 are not in the core); then the smallest
tree of HarmTrace's grammar for the chords of the papers' figures, and its recogniser on them.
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

/-! ## HarmTrace -/

def idxH := HarmTrace.index g

def clsName : HarmTrace.Cls → String
  | .maj => "" | .min => "m" | .dom => "7" | .dim => "0"

def catName : HarmTrace.Cat → String
  | .piece => "Piece" | .func => "Func" | .ton => "Ton" | .dom => "Dom" | .sub => "Sub"

def hName : HarmTrace.Sym 12 → String
  | .cat X _ m => catName X ++ (if m then "Min" else "Maj")
  | .deg _ r c => noteName r ++ clsName c
  | .rep _ _ => "rep"

def runH (name : String) (t : HarmTrace.PTree 12) (m : Bool) : IO Unit := do
  let w := t.yield
  match GrammarTree.best (HarmTrace.rhs g) idxH (fun _ _ => 1) (.cat .piece (iv g 0) m) w with
  | some (k, t') =>
    IO.println s!"HarmTrace {name} {w.map chordName}: {k} rules (the figure's tree: {t.size - w.length}), same tree: {decide (t = t')}\n  {showTreeWith hName t'}"
  | none => IO.println s!"HarmTrace {name}: no tree"

#eval runH "report Fig. 1" (HarmTrace.Examples.report1 g) false
#eval runH "report Fig. 2" (HarmTrace.Examples.report2 g) false
#eval runH "ISMIR Fig. 2" (HarmTrace.Examples.ismir2 g) true

/-- The same with HarmTrace's preference as a cost (`HarmTraceWeight.prefer`): a thousand for each
use of Spec. 16 or 17, and one per rule to choose among the trees that use them equally often. -/
def runHP (name : String) (t : HarmTrace.PTree 12) (m : Bool) : IO Unit := do
  let w := t.yield
  let cost := fun X o => 1000 * HarmTraceWeight.preferCost g X o + 1
  match GrammarTree.best (HarmTrace.rhs g) idxH cost (.cat .piece (iv g 0) m) w with
  | some (k, t') =>
    IO.println s!"HarmTrace with its preference, {name}: cost {k} (the figure's tree: {t.cost cost}), same tree: {decide (t = t')}\n  {showTreeWith hName t'}"
  | none => IO.println s!"HarmTrace {name}: no tree"

#eval runHP "report Fig. 1" (HarmTrace.Examples.report1 g) false
#eval runHP "report Fig. 2" (HarmTrace.Examples.report2 g) false
#eval runHP "ISMIR Fig. 2" (HarmTrace.Examples.ismir2 g) true

def recH (name : String) (t : HarmTrace.PTree 12) (m : Bool) : IO Unit := do
  let ws : List (String × List (ProgressionClock.Chord 12)) :=
    [("", t.yield), (" without its last chord", t.yield.dropLast), (" reversed", t.yield.reverse)]
  for (v, w) in ws do
    IO.println s!"HarmTrace recognises {name}{v}: {GrammarTree.recognise (HarmTrace.rhs g)
      (HarmTrace.syms 12) (.cat .piece (iv g 0) m) w}"

#eval recH "report Fig. 1" (HarmTrace.Examples.report1 g) false
#eval recH "report Fig. 2" (HarmTrace.Examples.report2 g) false
