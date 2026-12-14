module

public import MusicConjectures.Grammar.RohrmeierParse
public import MusicConjectures.Grammar.GrammarWeight
public import MusicConjectures.Grammar.GrammarOptimal
public import MusicConjectures.Grammar.RohrmeierRecognise

/-!
# Costs for Rohrmeier's 2020 grammar

Two ways to give the rules of `RohrmeierGrammar.rhs` a cost, for the cost-ranked parser of
`GrammarParse.lean` and the weighted grammars of `GrammarWeight.lean`.

* **The uniform grammar** (`uniformCost`): every right side of a symbol equally likely, so a rule of
  `X` costs `log₂` of the number of right sides of `X` (in thousandths of a bit). This is the
  uniform prior from which Harasim, Rohrmeier and O'Donnell start ("A generalized parsing framework
  for generative models of harmonic syntax", ISMIR 2018, §6.2, p. 157).
* **Costs by rule schema** (`schemaCost`): a cost for each of Rohrmeier's schemas (`Schema`, read
  off a rule by `schemaOf`), the same in every key. This is their abstract grammar (PACFG, §3.1,
  pp. 153–154), whose rule probabilities do not depend on the key and so can be learnt from pieces
  in any key. `schemaCounts` counts the schemas a tree uses, the data such a model learns from.
-/

@[expose] public section

namespace RohrmeierWeight

open RohrmeierGrammar GrammarTree

variable {n : ℕ} (g : ZMod n)

/-- Rohrmeier's 2020 rule schemas (pp. 16–23), by his numbers. -/
inductive Schema
  | prolong          -- (1) `X → X X`
  | fifth            -- (5) diatonic fifth
  | subdominant      -- (6) `V → IV V`
  | flatSix          -- (7) `V → ♭VI V`
  | leadingTone      -- (8)
  | applied          -- (9) applied dominant
  | auxiliary        -- (10)
  | flatTwo          -- (11) `♭ii°`
  | halfDim          -- (12) `iiø`
  | plagal           -- (13)
  | relative         -- (14) relative major of a minor tonic
  | modulation       -- (15)
  | modeChange       -- (16) change of mode of a tonic
  | borrowing        -- (20) borrowing from the other mode
  | tritone          -- (18) tritone substitution
  | backdoor         -- (19) backdoor dominant
  | surface          -- a degree written as a chord
  | other
  deriving DecidableEq, Repr

/-- All the schemas. -/
def allSchemas : List Schema :=
  [.prolong, .fifth, .subdominant, .flatSix, .leadingTone, .applied, .auxiliary, .flatTwo,
    .halfDim, .plagal, .relative, .modulation, .modeChange, .borrowing, .tritone, .backdoor,
    .surface, .other]

/-- The schema of a rule `X → o`: the first of Rohrmeier's schemas, in his order, that gives it
(some rules are given by two, such as a diatonic fifth that is also an applied dominant). -/
def schemaOf (X : Sym n) (o : List (GSym n)) : Schema :=
  match X, o with
  | _, [.terminal _] => .surface
  | .deg d k, [.nonterminal Y, .nonterminal Z] =>
    let r := (Sym.deg d k).root g
    if Z ≠ .deg d k then .other
    else if Y = .deg d k then .prolong
    else if Y = .deg (d + 4) k then .fifth
    else if d = 4 ∧ Y = .deg 3 k then .subdominant
    else if d = 4 ∧ Y = .deg 5 ⟨k.tonic, true⟩ then .flatSix
    else if Y = .chrom (r + ProgressionClock.iv g 5) .dim then .leadingTone
    else if some Y = (keyOn g (.deg d k)).map (Sym.deg 4) then .applied
    else if Y = .chrom r .dim then .auxiliary
    else if Y = .chrom (r + ProgressionClock.iv g (-5)) .dim then .flatTwo
    else if Y = .chrom (r + ProgressionClock.iv g 2) .hdim then .halfDim
    else if some Y = (keyOn g (.deg d k)).map (Sym.deg 3) then .plagal
    else .other
  | .chrom r κ, [.nonterminal Y, .nonterminal Z] =>
    if Y = .chrom r κ ∧ Z = .chrom r κ then .prolong else .other
  | .deg d k, [.nonterminal Y] =>
    if k.minor ∧ d = 0 ∧ Y = .deg 2 k then .relative
    else if d ≠ 0 ∧ some Y = (keyOn g (.deg d k)).map (Sym.deg 0) then .modulation
    else if Y = .deg d k.inv then (if d = 0 then .modeChange else .borrowing)
    else if d = 4 ∧ Y = .deg 4 ⟨k.tonic + ProgressionClock.iv g (-6), k.minor⟩ then .tritone
    else if d = 4 ∧ Y = .deg 4 ⟨k.tonic + ProgressionClock.iv g (-3), false⟩ then .backdoor
    else .other
  | _, _ => .other

/-- `log₂ m`, in thousandths of a bit, rounded. -/
def milliBits (m : ℕ) : ℕ := (Float.log2 m.toFloat * 1000).round.toUInt64.toNat

/-! ### For any grammar and any labelling of its rules

The uniform grammar and the counts and fit below are the same for every grammar; the 2011 grammar
(`Rohrmeier2011Weight.lean`) uses them too. -/

section General
variable {T S α : Type} [DecidableEq α]

/-- **The uniform grammar** of a list of right sides: a rule of `X` costs `log₂` of the number of
right sides of `X`. -/
def uniformOf (rhs : S → List (List (Symbol T S))) (X : S) (_ : List (Symbol T S)) : ℕ :=
  milliBits (rhs X).length

mutual
/-- The labels `lab X o` of the steps `X → o` of a tree, with repeats. -/
def stepLabels (lab : S → List (Symbol T S) → α) : PTree T S → List α
  | .term _ => []
  | .node X ts => lab X (ts.map PTree.sym) :: stepLabelsAll lab ts
/-- The labels of the steps of a list of trees. -/
def stepLabelsAll (lab : S → List (Symbol T S) → α) : List (PTree T S) → List α
  | [] => []
  | t :: ts => stepLabels lab t ++ stepLabelsAll lab ts
end

/-- How often a tree uses each label of `all` (the labels it does not use left out). -/
def labelCounts (all : List α) (lab : S → List (Symbol T S) → α) (t : PTree T S) :
    List (α × ℕ) :=
  all.filterMap fun s =>
    let c := (stepLabels lab t).count s
    if c = 0 then none else some (s, c)

/-- Costs by label estimated from trees: the share of each label among all the steps, with one
step of each of the labels `all` added (Laplace's rule), as `-log₂` in thousandths of a bit. -/
def fitLabelCosts (all : List α) (lab : S → List (Symbol T S) → α) (ts : List (PTree T S))
    (s : α) : ℕ :=
  let steps := ts.flatMap (stepLabels lab)
  milliBits (steps.length + all.length) - milliBits (steps.count s + 1)

end General

/-- **The uniform grammar**: a rule of `X` costs `log₂` of the number of right sides of `X`. -/
def uniformCost (X : Sym n) (o : List (GSym n)) : ℕ := uniformOf (rhs g) X o

/-- **Costs by schema**, the same in every key. -/
def schemaCost (w : Schema → ℕ) (X : Sym n) (o : List (GSym n)) : ℕ := w (schemaOf g X o)

/-- The schemas of the steps of a tree, with repeats. -/
def schemas (t : PTree n) : List Schema := stepLabels (schemaOf g) t

/-- How often a tree uses each schema. -/
def schemaCounts (t : PTree n) : List (Schema × ℕ) := labelCounts allSchemas (schemaOf g) t

/-- Costs by schema estimated from trees: the share of each schema among all the steps, with one
step of each schema added (Laplace's rule), as `-log₂` in thousandths of a bit. It counts schemas
over all symbols together, a simplification of the per-symbol distributions of Harasim et al. -/
def fitCosts (ts : List (PTree n)) (s : Schema) : ℕ := fitLabelCosts allSchemas (schemaOf g) ts s

/-- The schema cost is the cost of a weighted grammar, in the sense of `GrammarWeight.lean`. -/
theorem cost_schemaCost [NeZero n] (w : Schema → ℕ) (k : Key n) (t : PTree n)
    (h : t.valid (rhs g)) :
    ContextFreeGrammar.ParseTree.weight (weighted (rhs g) (.deg 0 k) (schemaCost g w))
        (PTree.toParseTree (rhs g) (.deg 0 k) t h) =
      MinTropical.trop ((t.cost (schemaCost g w) : ℕ) : ℕ∞) :=
  weight_toParseTree (rhs g) (.deg 0 k) (schemaCost g w) t h

/-- **The cheapest reading in Rohrmeier's 2020 grammar, certified**: for any costs, a tree that
`bestCertified` returns for a chord sequence in the key `k` is a tree of the grammar for it, and no
tree of the grammar for that sequence costs less. -/
theorem cheapest2020 [NeZero n] (cost : Sym n → List (GSym n) → ℕ) (k : Key n)
    (w : List (ProgressionClock.Chord n)) {c : ℕ} {t : PTree n}
    (h : bestCertified (rhs g) (RohrmeierParse.index2020 g) (RohrmeierParse.syms2020 n) cost
      (.deg 0 k) w = some (c, t)) :
    (t.sym = .nonterminal (.deg 0 k) ∧ t.yield = w ∧ t.valid (rhs g) = true ∧ t.cost cost = c) ∧
      ∀ t' : PTree n, t'.valid (rhs g) = true → t'.sym = .nonterminal (.deg 0 k) → t'.yield = w →
        t.cost cost ≤ t'.cost cost :=
  bestCertified_optimal RohrmeierParse.mem_syms2020 h

end RohrmeierWeight
