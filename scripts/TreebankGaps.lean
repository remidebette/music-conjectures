import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.GrammarViterbi
import MusicConjectures.Grammar.RohrmeierExtension

/-!
# Where the experts' trees leave Rohrmeier's 2020 grammar

Reads the lines of `scripts/jht_convert.py` (file named by `JHT_LINES`; the treebank stays outside
this repository). For each tune it fills the Viterbi chart restricted to the experts' spans and
prints, with the tune's number only, the **smallest spans the grammar cannot make**: spans of the
experts' tree that no symbol derives although the parts they are made of are derivable. When every
span is derivable but the whole is not a tonic of the tune's key, it prints `root`. `JHT_EXT=1`
uses the extended grammar of `RohrmeierExtension` (`1`: the first three switches; `2`: all four).

`scripts/jht_gaps.py` reads this output with the treebank and names the steps.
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

def main : IO Unit := do
  let some path ← IO.getEnv "JHT_LINES" | IO.println "set JHT_LINES"
  let part := ((← IO.getEnv "JHT_PART").bind (·.toNat?)).getD 0
  let parts := ((← IO.getEnv "JHT_PARTS").bind (·.toNat?)).getD 1
  let e : Ext := match ← IO.getEnv "JHT_EXT" with
    | some "1" => Ext.three
    | some "2" => Ext.four
    | _ => {}
  let ix := indexExt g e
  let tunes := ((← IO.FS.readFile path).splitOn "\n").filterMap parseLine
  for t in tunes do
    if t.id % parts ≠ part then continue
    let cells := viterbi (rhsExt g e) ix one t.chords (fun i j => t.spans.contains (i, j))
    let filled (i j : ℕ) : Bool := ((cells.getD i #[]).getD j #[]).any (·.isSome)
    let n := t.chords.length
    let mut out : List String := []
    for (i, j) in t.spans do
      if filled i j then continue
      -- the experts' cut of this span: the one cut whose two sides are leaves or their spans
      let cut := (List.range (j - i)).find? fun d =>
        d ≥ 1 ∧ (d = 1 ∨ t.spans.contains (i, i + d)) ∧ (j - i - d = 1 ∨ t.spans.contains (i + d, j))
      match cut with
      | some d => if filled i (i + d) ∧ filled (i + d) j then out := s!"{i},{i + d},{j}" :: out
      | none => out := s!"{i},?,{j}" :: out
    let top := ((cells.getD 0 #[]).getD n #[]).getD (ix.code (.deg 0 t.key)) none
    if top.isNone ∧ out.isEmpty then
      let have_ := (((cells.getD 0 #[]).getD n #[]).toList.filterMap id).map
        fun ((X : Sym 12), _, _) => symName X
      out := [s!"root:{" ".intercalate have_}"]
    if !out.isEmpty then IO.println s!"{t.id}|{"|".intercalate out.reverse}"
  IO.println s!"part {part} done"
