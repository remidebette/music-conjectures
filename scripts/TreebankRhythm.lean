import MusicConjectures.Grammar.RohrmeierCut

/-!
# Costs that see the rhythm, against the Jazz Harmony Treebank, certified

As `scripts/TreebankContext.lean` (same input, folds, switches and rule costs), with a cost for the
place where each span is cut (`MusicConjectures/Grammar/RohrmeierCut.lean`). `JHT_METRE` is the
file of `scripts/jht_metre.py`: the strength of the beat on which each chord starts. A cut of the
span `(i, j)` before the chord `k` is described by how far the strength of `k` is below the
strongest place where the span could be cut (`JHT_WAY=gap`, the default), or by this and whether
`k` is stronger or weaker than the chord `i` (`JHT_WAY=start`). It costs `-log₂` of how often the
experts of the training tunes cut at such a chord when they could (one added to the count, two to
the total), in thousandths of a bit, times `JHT_LAM` thousandths (1000 unless given; 0 for no
rhythm). Spans of two chords have one cut and pay nothing.

Each tree scored is the tree `bestCut` returns, contexts erased: by `RohrmeierContext.cheapestCut`
no tree of the grammar costs less, rules and cuts together.
-/

open RohrmeierContext RohrmeierExtension RohrmeierParse RohrmeierGrammar RohrmeierWeight GrammarTree Progression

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

/-- The spans of length two or more of the nodes of a tree, from position `i`. -/
partial def treeSpans : ℕ → PTree 12 → List (ℕ × ℕ)
  | _, .term _ => []
  | i, t@(.node _ ts) =>
    let n := t.yield.length
    let (_, inner) := ts.foldl (init := (i, ([] : List (ℕ × ℕ)))) fun (p, acc) c =>
      (p + c.yield.length, acc ++ treeSpans p c)
    (if n ≥ 2 then [(i, i + n)] else []) ++ inner

/-- The share of the distinct spans of `t` that are among `gold`, as (hits, total). -/
def precision (t : PTree 12) (gold : List (ℕ × ℕ)) : ℕ × ℕ :=
  let s := (treeSpans 0 t).eraseDups
  ((s.filter (gold.contains ·)).length, s.length)

/-- The class of a symbol: a degree in a mode, or a kind of keyless chord. -/
def cls : Sym 12 → ℕ
  | .deg d k => d.val * 2 + (if k.minor then 1 else 0)
  | .chrom _ κ => 14 + kindIdx κ

/-- The uniform grammar's cost, from a table by symbol code. -/
def uniTab (R : Sym 12 → List (List (GSym 12))) : Array ℕ :=
  (Array.range (19 * 12)).map fun c =>
    match (syms2020 12).find? (code2020 · = c) with
    | some X => milliBits (R X).length
    | none => 0

def uniCost (tab : Array ℕ) (X : Sym 12) (_ : List (GSym 12)) : ℕ := tab.getD (code2020 X) 0

def goldTree (R : Sym 12 → List (List (GSym 12))) (ix : Index (ProgressionClock.Chord 12) (Sym 12))
    (uni : Array ℕ) (t : Tune) : Option (PTree 12) :=
  (best R ix (uniCost uni) (.deg 0 t.key) t.chords
    (fun i j => t.spans.contains (i, j))).map (·.2)

/-- The kind of a rule: its schema, the added diminished rules apart (18: the diminished chord
after its chord; 19: a diminished chord with a chord before it). -/
def label (X : Sym 12) (o : List (GSym 12)) : ℕ :=
  let s := allSchemas.idxOf (schemaOf g X o)
  if s ≠ 17 then s else
    match o with
    | [.nonterminal Y, .nonterminal Z] => if Y = X then 18 else if Z = X then 19 else 17
    | _ => 17

def nLabels : ℕ := 20
def nCls : ℕ := 19

/-- The steps of a tree as (context, class, rule kind), its top in context `c`. -/
partial def ctxSteps (c : Ctx) : PTree 12 → List (ℕ × ℕ × ℕ)
  | .term _ => []
  | .node X ts =>
    let o := ts.map PTree.sym
    (ctxIdx c, cls X, label X o) ::
      (ts.zipIdx.flatMap fun (t, i) => ctxSteps (childCtx g X o i) t)

/-- Costs `tab[context][class][rule kind]`, in thousandths of a bit, at least 1. -/
def fitTable (alpha : Float) (ts : List (PTree 12)) : Array (Array (Array ℕ)) :=
  let zero : Array (Array ℕ) := Array.replicate nCls (Array.replicate nLabels 0)
  let cnt := (ts.flatMap (ctxSteps .root)).foldl (init := Array.replicate 7 zero)
    fun a (c, k, l) => a.modify c (·.modify k (·.modify l (· + 1)))
  let all : Array (Array ℕ) := cnt.foldl (init := zero) fun acc m =>
    acc.zipWith (fun r r' => r.zipWith (· + ·) r') m
  let tot := all.foldl (fun s r => r.foldl (· + ·) s) 0
  cnt.map fun m =>
    let ctot := m.foldl (fun s r => r.foldl (· + ·) s) 0
    (Array.range nCls).map fun k => (Array.range nLabels).map fun l =>
      let q := ((all[k]!)[l]!.toFloat + 1) / (tot.toFloat + (nCls * nLabels).toFloat)
      let p := (((m[k]!)[l]!).toFloat + alpha * q) / (ctot.toFloat + alpha)
      max 1 (-(Float.log2 p) * 1000).round.toUInt64.toNat

def tabCost (tab : Array (Array (Array ℕ))) (c : Ctx) (X : Sym 12) (o : List (GSym 12)) : ℕ :=
  (((tab.getD (ctxIdx c) #[]).getD (cls X) #[]).getD (label X o) 0)

/-- The strength of each chord's beat, by tune number. -/
def parseMetre (l : String) : Option (ℕ × Array ℕ) :=
  match l.trimAscii.toString.splitOn "|" with
  | [i, s] => some (i.toNat!, ((s.splitOn " ").map (·.toNat!)).toArray)
  | _ => none

/-- The strongest place where the span `(i, j)` could be cut. -/
def strongest (s : Array ℕ) (i j : ℕ) : ℕ :=
  (List.range (j - i - 1)).foldl (fun m a => max m (s.getD (i + 1 + a) 0)) 0

/-- The description of a cut before `k`, `M` being the strongest place: below 18. -/
def describe (start : Bool) (s : Array ℕ) (i k M : ℕ) : ℕ :=
  let x := s.getD k 0
  (M - x) * 3 + (if start then (if x < s.getD i 0 then 1 else if s.getD i 0 < x then 2 else 0)
    else 0)

/-- What a cut costs, by its description, from the experts' trees. -/
def fitCuts (start : Bool) (lam : ℕ) (ts : List (Tune × Array ℕ)) : Array ℕ :=
  let z : Array (ℕ × ℕ) := Array.replicate 18 (0, 0)
  let cnt := ts.foldl (init := z) fun acc (t, s) => t.spans.foldl (init := acc) fun acc (i, j) =>
    if j < i + 3 then acc else
      let M := strongest s i j
      (List.range (j - i - 1)).foldl (init := acc) fun acc a =>
        let k := i + 1 + a
        let cut := (k = i + 1 || t.spans.contains (i, k)) && (k + 1 = j || t.spans.contains (k, j))
        acc.modify (describe start s i k M) fun (y, n) => (if cut then y + 1 else y, n + 1)
  cnt.map fun (y, n) =>
    (-(Float.log2 ((y.toFloat + 1) / (n.toFloat + 2))) * lam.toFloat).round.toUInt64.toNat

/-- The cost of every cut of a tune, as a table. -/
def cutTable (start : Bool) (f : Array ℕ) (s : Array ℕ) : Array (Array (Array ℕ)) :=
  let n := s.size + 1
  (Array.range n).map fun i => (Array.range n).map fun j =>
    if j < i + 3 then #[] else
      let M := strongest s i j
      (Array.range j).map fun k => if i < k then f.getD (describe start s i k M) 0 else 0

def main : IO Unit := do
  let path ← IO.getEnv "JHT_LINES"
  let some path := path | IO.println "set JHT_LINES"
  let fold := ((← IO.getEnv "JHT_FOLD").bind (·.toNat?)).getD 0
  let limit := ((← IO.getEnv "JHT_LIMIT").bind (·.toNat?)).getD 1000
  let alpha := ((← IO.getEnv "JHT_ALPHA").bind (·.toNat?)).getD 5
  let e : Ext := match ← IO.getEnv "JHT_EXT" with
    | some "1" => Ext.three
    | some "2" => Ext.four
    | _ => {}
  let some mpath ← IO.getEnv "JHT_METRE" | IO.println "set JHT_METRE"
  let lam := ((← IO.getEnv "JHT_LAM").bind (·.toNat?)).getD 1000
  let start := (← IO.getEnv "JHT_WAY") = some "start"
  let metre := ((← IO.FS.readFile mpath).splitOn "\n").filterMap parseMetre
  let strength := fun (t : Tune) => ((metre.find? (·.1 = t.id)).map (·.2)).getD #[]
  let R := rhsExt g e
  let ix := indexExt g e
  let RC := rhsCtx g e
  let ixC := indexCtx g e
  let gC := groupsCtx g e
  let uni := uniTab R
  let tunes := ((← IO.FS.readFile path).splitOn "\n").filterMap parseLine
  let train := tunes.filter (·.id % 5 ≠ fold)
  let test := (tunes.filter (·.id % 5 = fold)).take limit
  let trainTrees := train.filterMap (goldTree R ix uni)
  let tab := fitTable alpha.toFloat trainTrees
  let cuts := fitCuts start lam (train.map fun t => (t, strength t))
  IO.println s!"fold {fold}: cut costs {cuts}"
  IO.println s!"fold {fold}: {test.length} test tunes; {trainTrees.length} of {train.length} training tunes have a tree with the experts' brackets"
  let mut parsed := 0
  let mut hits := 0
  let mut total := 0
  for t in test do
    let t0 ← IO.monoMsNow
    let s := strength t
    if s.size ≠ t.chords.length then IO.println s!"no metre for tune {t.id}"
    let pt := cutTable start cuts s
    let pen := fun i j k => ((pt.getD i #[]).getD j #[]).getD k 0
    match bestCut pen RC ixC gC (costC (tabCost tab)) (.deg 0 t.key, .root) t.chords with
    | some (_, b) =>
      parsed := parsed + 1
      let (h, n) := precision b.erase t.spans
      hits := hits + h
      total := total + n
    | none => pure ()
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  tune of {t.chords.length} chords: {t1 - t0} ms"
  IO.println s!"fold {fold}: {parsed} of {test.length} test tunes are in the language"
  IO.println s!"fold {fold} rule, class, context and rhythm ({if start then "start" else "gap"}, {lam}): {hits} of {total} spans right"
