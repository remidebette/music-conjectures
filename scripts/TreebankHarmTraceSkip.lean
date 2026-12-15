import MusicConjectures.Grammar.HarmTraceWeight
import MusicConjectures.Grammar.GrammarOptimal
import MusicConjectures.Grammar.GrammarSkip
import MusicConjectures.Grammar.GrammarViterbi
import Std.Data.HashMap

/-!
# HarmTrace's grammar with skipped chords against the Jazz Harmony Treebank

As `scripts/TreebankHarmTrace.lean`, with the grammar that may leave chords out
(`GrammarTree.rhsSkip`): every tune then has a tree. The cost is HarmTrace's preference (a
thousand for each use of Spec. 16 or 17, one per rule; with `JHT_BASE=one`, one per rule only) and
`JHT_DEL` (default 3000) for each chord skipped. Each tree is proved the cheapest of the grammar with skips (`bestCertified`,
`GrammarTree.bestCertified_optimal`). Prints totals only: the tunes parsed, the chords skipped,
and the span precision against the experts' trees (Harasim, Rohrmeier and O'Donnell, ISMIR 2018,
§6.2), once over all the spans of the tree found and once without the spans that only hang a
skipped chord on a symbol.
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

abbrev SSym := Option (Sym 12)
abbrev STree := GrammarTree.PTree (ProgressionClock.Chord 12) SSym

def allQ : List Quality :=
  [.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4]

def terms : List (ProgressionClock.Chord 12) :=
  (List.range 12).flatMap fun (i : ℕ) => allQ.map fun q => ⟨(i : ZMod 12), q⟩

def R := rhsSkip terms (rhs g)
def sx := skipIndex terms (rhs g) (syms 12) HarmTrace.code (22 * 12)

/-- Is the node a symbol with a skip hung on it? -/
def hangs (ts : List STree) : Bool := ts.any fun t => t.sym == .nonterminal none

/-- The spans of length two or more of the nodes of a tree, from position `i`; with `strict`,
without the nodes that only hang a skipped chord on a symbol. -/
partial def treeSpans (strict : Bool) : ℕ → STree → List (ℕ × ℕ)
  | _, .term _ => []
  | i, t@(.node _ ts) =>
    let n := t.yield.length
    let (_, inner) := ts.foldl (init := (i, ([] : List (ℕ × ℕ)))) fun (p, acc) c =>
      (p + c.yield.length, acc ++ treeSpans strict p c)
    (if n ≥ 2 ∧ !(strict && hangs ts) then [(i, i + n)] else []) ++ inner

def precision (strict : Bool) (t : STree) (gold : List (ℕ × ℕ)) : ℕ × ℕ :=
  let s := (treeSpans strict 0 t).eraseDups
  ((s.filter (gold.contains ·)).length, s.length)

/-- The chords skipped in a tree. -/
partial def skipped : STree → ℕ
  | .term _ => 0
  | .node none _ => 1
  | .node (some _) ts => (ts.map skipped).sum

def main : IO Unit := do
  let path ← IO.getEnv "JHT_LINES"
  let some path := path | IO.println "set JHT_LINES"
  let limit := ((← IO.getEnv "JHT_LIMIT").bind (·.toNat?)).getD 1000
  let del := ((← IO.getEnv "JHT_DEL").bind (·.toNat?)).getD 3000
  let tunes := (((← IO.FS.readFile path).splitOn "\n").filterMap parseLine).filter
    (·.chords.length ≤ limit)
  let one := (← IO.getEnv "JHT_BASE") = some "one"
  let cost := if one then costSkip (fun _ _ => 1) del
    else costSkip (fun X o => 1000 * preferCost g X o + 1) del
  let mut parsed := 0
  let mut chords := 0
  let mut skips := 0
  let mut whole := 0
  let mut h1 := 0
  let mut n1 := 0
  let mut h2 := 0
  let mut n2 := 0
  for t in tunes do
    let t0 ← IO.monoMsNow
    match bestCertified R sx (skipSyms (syms 12)) cost (some (.cat .piece t.tonic t.minor))
        t.chords with
    | some (_, b) =>
      parsed := parsed + 1
      chords := chords + t.chords.length
      let k := skipped b
      skips := skips + k
      if k = 0 then whole := whole + 1
      let (h, n) := precision false b t.spans
      h1 := h1 + h; n1 := n1 + n
      let (h, n) := precision true b t.spans
      h2 := h2 + h; n2 := n2 + n
    | none => pure ()
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  tune of {t.chords.length} chords: {t1 - t0} ms"
  IO.println s!"{if one then "one per rule" else "preference"}, skip cost {del}: {parsed} of {tunes.length} tunes parsed, {whole} with no chord skipped; {skips} of {chords} chords skipped"
  IO.println s!"{if one then "one per rule" else "preference"}, skip cost {del}: {h1} of {n1} spans right; without the spans that hang a skip, {h2} of {n2}"
