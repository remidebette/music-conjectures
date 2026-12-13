import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.GrammarViterbi
import MusicConjectures.Grammar.RohrmeierExtension

/-!
# Coverage of the expert analyses by extensions of Rohrmeier's 2020 grammar

Reads the lines of `scripts/jht_convert.py` (file named by `JHT_LINES`) and counts, for each set of
switches of `RohrmeierExtension.Ext`, the tunes that have a tree of the extended grammar with
exactly the experts' brackets. Totals only; `JHT_PART` of `JHT_PARTS` splits the work.
-/

open RohrmeierExtension RohrmeierParse RohrmeierGrammar RohrmeierWeight GrammarTree Progression

def g : ZMod 12 := 7
def idx20 := index2020 g

def qualityOf : String → Option Quality
  | "maj" => some .maj | "min" => some .min | "dom7" => some .dom7 | "min7" => some .min7
  | "maj7" => some .maj7 | "dim" => some .dim | "hdim" => some .hdim | "dim7" => some .dim7
  | "sus4" => some .sus4 | "sus2" => some .sus2 | "six" => some .six | "add9" => some .add9
  | "dom7sus4" => some .dom7sus4 | _ => none

structure Tune where
  id : ℕ
  key : Key 12
  chords : List (ProgressionClock.Chord 12)
  spans : List (ℕ × ℕ)

def parseLine (l : String) : Option Tune := do
  let l := l.trimAscii.toString
  let [i, k, cs, sp] := l.splitOn "|" | none
  let [t, m] := k.splitOn " " | none
  let chords ← (cs.splitOn " ").mapM fun c => do
    let [p, q] := c.splitOn ":" | none
    pure ⟨(p.toNat! : ZMod 12), ← qualityOf q⟩
  let spans := ((sp.splitOn " ").filter (· ≠ "")).filterMap fun s =>
    match s.splitOn "," with
    | [a, b] => some (a.toNat!, b.toNat!)
    | _ => none
  pure ⟨i.toNat!, ⟨(t.toNat! : ZMod 12), m = "1"⟩, chords, spans⟩

def one (_ : Sym 12) (_ : List (GSym 12)) : ℕ := 1

def variants : List (String × Ext) :=
  [("2020", {}), ("blues", {blues := true}), ("dimAfter", {dimAfter := true}),
   ("dimHead", {dimHead := true}), ("dimAfter+dimHead", {dimAfter := true, dimHead := true}),
   ("three", Ext.three), ("four", Ext.four)]

def covered (e : Ext) (ix : Index (ProgressionClock.Chord 12) (Sym 12)) (t : Tune) : Bool :=
  (best (rhsExt g e) ix one (.deg 0 t.key) t.chords (fun i j => t.spans.contains (i, j))).isSome

def main : IO Unit := do
  let some path ← IO.getEnv "JHT_LINES" | IO.println "set JHT_LINES"
  let part := ((← IO.getEnv "JHT_PART").bind (·.toNat?)).getD 0
  let parts := ((← IO.getEnv "JHT_PARTS").bind (·.toNat?)).getD 1
  let tunes := (((← IO.FS.readFile path).splitOn "\n").filterMap parseLine).filter
    (·.id % parts = part)
  for (name, e) in variants do
    let ix := indexExt g e
    let ok := tunes.filter (covered e ix)
    IO.println s!"{name}: {ok.length} of {tunes.length}"
