import MusicConjectures.Grammar.RohrmeierWeight
import MusicConjectures.Grammar.GrammarViterbi
import MusicConjectures.Grammar.GrammarOptimal
import MusicConjectures.Grammar.RohrmeierExtension

/-!
# Rohrmeier's 2020 grammar against the Jazz Harmony Treebank

Reads the lines written by `scripts/jht_convert.py` (the treebank itself stays outside this
repository) from the file named by the environment variable `JHT_LINES`, and prints totals only:
no tune is named. `JHT_FOLD` (0–4) picks the tunes tested, those whose number is `JHT_FOLD` mod 5;
the others train. `JHT_EXT=1` uses the extended grammar of `RohrmeierExtension` (`1`: the first three switches; `2`: all four)
instead of the 2020 grammar.

For each tune, on 12 notes with Rohrmeier's 2020 grammar and the tune's key:

* **coverage**: is there a tree of the grammar with exactly the experts' brackets? The Viterbi chart
  restricted to their spans (`best … allowed`) says so, and gives such a tree, the cheapest under the
  uniform grammar; its schemas are what the training tunes contribute;
* **span precision**, of trees that are each proved the cheapest (`bestCertified`,
  `RohrmeierWeight.cheapest2020`: a tune whose chart fails the certificate check counts as not
  parsed) (Harasim, Rohrmeier and O'Donnell, ISMIR 2018, §6.2: the share of the spans of
  the inner nodes of the tree found that are spans of the experts' tree) of the cheapest tree under
  four costs: one per rule, the uniform grammar, schema costs over all symbols, and
  schema costs per class of symbol (a degree and mode, or a kind of keyless chord), the analogue of
  their key-independent model, both fitted on the training tunes' trees.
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

def schemaIdx (s : Schema) : ℕ := (allSchemas.idxOf s)

mutual
/-- The steps of a tree as (class, schema) pairs. -/
def steps : PTree 12 → List (ℕ × ℕ)
  | .term _ => []
  | .node X ts => (cls X, schemaIdx (schemaOf g X (ts.map PTree.sym))) :: stepsAll ts
def stepsAll : List (PTree 12) → List (ℕ × ℕ)
  | [] => []
  | t :: ts => steps t ++ stepsAll ts
end

/-- Schema counts per class of symbol in trees: `counts[class][schema]`. -/
def classCounts (ts : List (PTree 12)) : Array (Array ℕ) :=
  (ts.flatMap steps).foldl (init := Array.replicate 19 (Array.replicate allSchemas.length 0))
    fun a (c, s) => a.modify c (·.modify s (· + 1))

/-- A cost read from a table `tab[class][schema]`. -/
def tabCost (tab : Array (Array ℕ)) (X : Sym 12) (o : List (GSym 12)) : ℕ :=
  (tab.getD (cls X) #[]).getD (schemaIdx (schemaOf g X o)) 0

/-- Costs per class of symbol from counts: `-log₂` of the share of each schema among the steps of
the class, one step of each schema added. -/
def classTable (counts : Array (Array ℕ)) : Array (Array ℕ) :=
  counts.map fun row =>
    let tot := row.foldl (· + ·) 0
    row.map fun c => milliBits (tot + allSchemas.length) - milliBits (c + 1)

/-- The same cost for every class: schema costs over all symbols. -/
def globalTable (row : Array ℕ) : Array (Array ℕ) := Array.replicate 19 row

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

def main : IO Unit := do
  let path ← IO.getEnv "JHT_LINES"
  let some path := path | IO.println "set JHT_LINES"
  let fold := ((← IO.getEnv "JHT_FOLD").bind (·.toNat?)).getD 0
  let e : Ext := match ← IO.getEnv "JHT_EXT" with
    | some "1" => Ext.three
    | some "2" => Ext.four
    | _ => {}
  let R := rhsExt g e
  let ix := indexExt g e
  let uni := uniTab R
  let tunes := ((← IO.FS.readFile path).splitOn "\n").filterMap parseLine
  let train := tunes.filter (·.id % 5 ≠ fold)
  let test := tunes.filter (·.id % 5 = fold)
  let trainTrees := train.filterMap (goldTree R ix uni)
  IO.println s!"fold {fold}: {test.length} test tunes; {trainTrees.length} of {train.length} training tunes have a tree with the experts' brackets"
  -- the tables are computed here once and passed to top-level cost functions, so that no
  -- cost lookup recounts the training trees
  let counts := classCounts trainTrees
  let perClass := classTable counts
  let total0 := counts.foldl (init := Array.replicate allSchemas.length 0) fun acc row =>
    acc.zipWith (· + ·) row
  let global := globalTable (classTable #[total0])[0]!
  IO.println s!"fold {fold}: {total0.foldl (· + ·) 0} training steps, {uni.size} uniform costs"
  let costs : List (String × (Sym 12 → List (GSym 12) → ℕ)) :=
    [("one per rule", fun _ _ => 1), ("uniform", uniCost uni),
     ("schemas", tabCost global), ("schemas per class", tabCost perClass)]
  let mut covered := 0
  let mut parsed := 0
  let mut hits : Array ℕ := Array.replicate costs.length 0
  let mut total : Array ℕ := Array.replicate costs.length 0
  for t in test do
    if (goldTree R ix uni t).isSome then covered := covered + 1
    let t0 ← IO.monoMsNow
    let mut ok := false
    for (i, (_, c)) in costs.zipIdx.map (fun (p, i) => (i, p)) do
      match bestCertified R ix (syms2020 12) c (.deg 0 t.key) t.chords with
      | some (_, b) =>
        ok := true
        let (h, n) := precision b t.spans
        hits := hits.modify i (· + h)
        total := total.modify i (· + n)
      | none => pure ()
    if ok then parsed := parsed + 1
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  tune of {t.chords.length} chords: {t1 - t0} ms"
  IO.println s!"fold {fold}: {covered} of {test.length} test tunes have a tree with the experts' brackets; {parsed} are in the language"
  for ((name, _), i) in costs.zipIdx do
    IO.println s!"fold {fold} {name}: {hits[i]!} of {total[i]!} spans right"
