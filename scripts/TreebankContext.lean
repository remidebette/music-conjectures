import MusicConjectures.Grammar.RohrmeierContext
import MusicConjectures.Grammar.GrammarViterbi

/-!
# Costs that depend on the rule above, against the Jazz Harmony Treebank

As `scripts/TreebankEval.lean` (same input `JHT_LINES`, same folds `JHT_FOLD`, same extension
switch `JHT_EXT`, totals only), for one more kind of cost: the cost of a step depends on its rule
(by schema, the two shapes of our added diminished rules counted apart), on the class of the symbol
expanded, and on the symbol's context (`RohrmeierContext.Ctx`: the top of the tree, or left part,
right part or only symbol of the rule above, which is a prolongation or not).

Costs are fitted on the training tunes: for a context, `-log₂` of the share of each (class, rule
kind) among the steps in that context, smoothed towards the share over all contexts
(`JHT_ALPHA` steps' worth, 5 unless given). Each tree scored is the tree `bestCertified` returns
for the grammar with contexts, contexts erased: by `RohrmeierContext.cheapestContext` no tree of
the grammar has a smaller context-dependent cost. `JHT_LIMIT` keeps only the first tunes tested
(to time a run).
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
  let R := rhsExt g e
  let ix := indexExt g e
  let RC := rhsCtx g e
  let ixC := indexCtx g e
  let sC := symsCtx 12
  let uni := uniTab R
  let tunes := ((← IO.FS.readFile path).splitOn "\n").filterMap parseLine
  let train := tunes.filter (·.id % 5 ≠ fold)
  let test := (tunes.filter (·.id % 5 = fold)).take limit
  let trainTrees := train.filterMap (goldTree R ix uni)
  let tab := fitTable alpha.toFloat trainTrees
  IO.println s!"fold {fold}: {test.length} test tunes; {trainTrees.length} of {train.length} training tunes have a tree with the experts' brackets"
  let mut parsed := 0
  let mut hits := 0
  let mut total := 0
  for t in test do
    let t0 ← IO.monoMsNow
    match bestCertified RC ixC sC (costC (tabCost tab)) (.deg 0 t.key, .root) t.chords with
    | some (_, b) =>
      parsed := parsed + 1
      let (h, n) := precision b.erase t.spans
      hits := hits + h
      total := total + n
    | none => pure ()
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  tune of {t.chords.length} chords: {t1 - t0} ms"
  IO.println s!"fold {fold}: {parsed} of {test.length} test tunes are in the language"
  IO.println s!"fold {fold} rule, class and context: {hits} of {total} spans right"
