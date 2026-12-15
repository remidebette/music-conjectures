import MusicConjectures.Grammar.HarmTraceWeight
import MusicConjectures.Grammar.GrammarOptimal
import MusicConjectures.Grammar.GrammarViterbi
import Std.Data.HashMap

/-!
# HarmTrace's grammar against the Jazz Harmony Treebank

Reads the lines written by `scripts/jht_convert.py` (the treebank itself stays outside this
repository) from the file named by the environment variable `JHT_LINES`, and prints totals only:
no tune is named. `JHT_LIMIT` keeps the tunes of at most that many chords.

For each tune, on 12 notes with HarmTrace's grammar (`HarmTrace.rhs`) and the tune's key: is the
tune a piece of the grammar, and the **span precision** of its cheapest tree (the share of the
spans of the inner nodes of the tree found that are spans of the experts' tree; Harasim,
Rohrmeier and O'Donnell, ISMIR 2018, §6.2), each tree proved the cheapest
(`HarmTraceWeight.cheapestHarmTrace`), under three costs, none of them fitted: one per rule, the
uniform grammar, and HarmTrace's preference (`HarmTraceWeight.preferCost`).

HarmTrace's trees are not made like the experts': a piece is a row of categories
(`Piece → Func Piece`), which the tree here nests to the right, and those nested spans count
among the spans found.
-/

open HarmTrace HarmTraceWeight GrammarTree Progression

def g : ZMod 12 := 7
def ix := HarmTrace.index g

def qualityOf : String → Option Quality
  | "maj" => some .maj | "min" => some .min | "dom7" => some .dom7 | "min7" => some .min7
  | "maj7" => some .maj7 | "dim" => some .dim | "hdim" => some .hdim | "dim7" => some .dim7
  | "sus4" => some .sus4 | "sus2" => some .sus2 | "six" => some .six | "add9" => some .add9
  | "dom7sus4" => some .dom7sus4 | _ => none

structure Tune where
  id : ℕ
  tonic : ZMod 12
  minor : Bool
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
  pure ⟨i.toNat!, (t.toNat! : ZMod 12), m = "1", chords, spans⟩

/-- The spans of length two or more of the nodes of a tree, from position `i`. -/
partial def treeSpans : ℕ → HarmTrace.PTree 12 → List (ℕ × ℕ)
  | _, .term _ => []
  | i, t@(.node _ ts) =>
    let n := t.yield.length
    let (_, inner) := ts.foldl (init := (i, ([] : List (ℕ × ℕ)))) fun (p, acc) c =>
      (p + c.yield.length, acc ++ treeSpans p c)
    (if n ≥ 2 then [(i, i + n)] else []) ++ inner

def precision (t : HarmTrace.PTree 12) (gold : List (ℕ × ℕ)) : ℕ × ℕ :=
  let s := (treeSpans 0 t).eraseDups
  ((s.filter (gold.contains ·)).length, s.length)

def uniTab : Array ℕ :=
  (Array.range (22 * 12)).map fun c =>
    match (syms 12).find? (HarmTrace.code · = c) with
    | some X => RohrmeierWeight.milliBits (rhs g X).length
    | none => 0

def uniCost (tab : Array ℕ) (X : Sym 12) (_ : List (GSym 12)) : ℕ := tab.getD (HarmTrace.code X) 0

def qName : Quality → String
  | .maj => "maj" | .min => "min" | .dom7 => "dom7" | .min7 => "min7" | .maj7 => "maj7"
  | .dim => "dim" | .hdim => "hdim" | .dim7 => "dim7" | .sus4 => "sus4" | .sus2 => "sus2"
  | .six => "six" | .add9 => "add9" | .dom7sus4 => "dom7sus4"

/-- With `JHT_GAPS=1`: for each tune, the chords that lie in no stretch the grammar reads as one
functional category of the tune's key, tallied over all tunes as (half steps above the tonic,
quality, mode of the key). -/
def gaps (tunes : List Tune) : IO Unit := do
  let mut tally : Std.HashMap String ℕ := {}
  let mut clean := 0
  let mut withGap := 0
  for t in tunes do
    let cells := viterbi (rhs g) ix (fun _ _ => 1) t.chords
    let c := HarmTrace.code (Sym.cat .func t.tonic t.minor)
    let n := t.chords.length
    let mut cov : Array Bool := Array.replicate n false
    for i in List.range n do
      for j in List.range (n + 1) do
        if i < j ∧ (((cells.getD i #[]).getD j #[]).getD c none).isSome then
          for p in List.range (j - i) do
            cov := cov.set! (i + p) true
    let bad := (t.chords.zipIdx.filter fun (_, i) => !cov[i]!).map (·.1)
    if bad.isEmpty then clean := clean + 1 else withGap := withGap + 1
    for ch in bad.eraseDups do
      let key := s!"{(ch.root - t.tonic).val} {qName ch.q} in {if t.minor then "minor" else "major"}"
      tally := tally.insert key (tally.getD key 0 + 1)
  IO.println s!"{withGap} of {tunes.length} tunes have a chord in no functional category; {clean} have none"
  for (k, v) in (tally.toList.mergeSort fun a b => a.2 ≥ b.2).take 25 do
    IO.println s!"  {v} tunes: {k}"

def main : IO Unit := do
  let path ← IO.getEnv "JHT_LINES"
  let some path := path | IO.println "set JHT_LINES"
  let limit := ((← IO.getEnv "JHT_LIMIT").bind (·.toNat?)).getD 1000
  let uni := uniTab
  let tunes := (((← IO.FS.readFile path).splitOn "\n").filterMap parseLine).filter
    (·.chords.length ≤ limit)
  if (← IO.getEnv "JHT_GAPS") = some "1" then
    gaps tunes
    return
  let costs : List (String × (Sym 12 → List (GSym 12) → ℕ)) :=
    [("one per rule", fun _ _ => 1), ("uniform", uniCost uni), ("preference", preferCost g)]
  let mut parsed := 0
  let mut goldTotal := 0
  let mut hits : Array ℕ := Array.replicate costs.length 0
  let mut total : Array ℕ := Array.replicate costs.length 0
  for t in tunes do
    let t0 ← IO.monoMsNow
    let mut ok := false
    for (i, (_, c)) in costs.zipIdx.map (fun (p, i) => (i, p)) do
      match bestCertified (rhs g) ix (syms 12) c (.cat .piece t.tonic t.minor) t.chords with
      | some (_, b) =>
        ok := true
        let (h, n) := precision b t.spans
        hits := hits.modify i (· + h)
        total := total.modify i (· + n)
      | none => pure ()
    if ok then
      parsed := parsed + 1
      goldTotal := goldTotal + t.spans.length
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  tune of {t.chords.length} chords: {t1 - t0} ms, {if ok then "in" else "out"}"
  IO.println s!"{parsed} of {tunes.length} tunes are pieces of HarmTrace's grammar; their experts' trees have {goldTotal} spans"
  for ((name, _), i) in costs.zipIdx do
    IO.println s!"{name}: {hits[i]!} of {total[i]!} spans right"
