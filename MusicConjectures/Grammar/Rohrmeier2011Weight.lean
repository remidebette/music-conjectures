module

public import MusicConjectures.Grammar.RohrmeierWeight

/-!
# Costs for Rohrmeier's 2011 grammar

What `RohrmeierWeight.lean` gives the 2020 grammar, for the 2011 grammar of `Rohrmeier2011.lean`:
its rule schemas (`Schema`), read off a rule by `schemaOf`, costs by schema (`schemaCost`), the
uniform grammar (`uniformCost`), the schema counts of a tree and a fit of schema costs from trees
(`schemaCounts`, `fitCosts`), and the certificate that the tree `bestCertified` returns is the
cheapest tree of the grammar for a chord sequence (`cheapest2011`).

* A **rule schema** is one of Rohrmeier's numbered rules, such as (17) `X → D(X) X`, which stands
  for many rules of the grammar, one for each key and degree. `schemaOf` gives each rule of
  `Rohrmeier2011.rhs` its schema, and never the catch-all `other` (`schemaOf_ne_other`, on every
  note clock).
* The **uniform grammar** and the **fit** are those of Harasim, Rohrmeier and O'Donnell ("A
  generalized parsing framework for generative models of harmonic syntax", ISMIR 2018, §3.1 and
  §6.2, pp. 153–154 and 157), made for the 2020 grammar and applied here, unchanged, to the 2011
  one (`RohrmeierWeight.uniformOf`, `RohrmeierWeight.fitLabelCosts`).

`scripts/Rohrmeier2011WeightDemo.lean` finds the cheapest trees of the chords of his 2011 figures
on 12 notes.

## Sources

* M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011)
  35–53: the rules (1)–(28), §3–4, pp. 39–44 (the phrase level p. 39, the functional level
  pp. 40–41, the scale-degree level pp. 42–43, the surface p. 44).
* M. Harasim, M. Rohrmeier, T. J. O'Donnell, ISMIR 2018, as above.
-/

@[expose] public section

namespace Rohrmeier2011Weight

open Rohrmeier2011 GrammarTree RohrmeierWeight

variable {n : ℕ} (g : ZMod n)

/-- A symbol or chord of the 2011 grammar, as it stands in a right side. -/
abbrev GSym (n : ℕ) := Symbol (ProgressionClock.Chord n) (Sym n)

/-- Rohrmeier's 2011 rule schemas (§3–4, pp. 39–44), by his numbers. The names are ours. -/
inductive Schema
  | phrases             -- (1) `piece → P⁺`
  | phrase              -- (2) `P → TR`
  | wholePiece          -- (3) `piece → TR`
  | dominantPrep        -- (4) `TR → DR t`
  | subdominantPrep     -- (5) `DR → SR d`
  | halfClose           -- (6) `TR → TR DR`
  | prolong             -- (7) `XR → XR XR`
  | tonicRegion         -- (8) `TR → t`
  | dominantRegion      -- (9) `DR → d`
  | subdominantRegion   -- (10) `SR → s`
  | tonicParallel       -- (11) `t → tp`
  | tonicCounterParallel -- (12) `t → tcp`
  | subdominantParallel -- (13) `s → sp`
  | dominantParallel    -- (14) `d → dp`
  | modulation          -- (15) `X → TR` in the key `ψ(X)`
  | modeChange          -- (16) a function changes mode
  | secondaryDominant   -- (17) `X → D(X) X`
  | diatonicFifth       -- (18) `X → Δ(X) X`
  | tonicDegree         -- (20) `t → I`
  | plagalTonic         -- (21) `t → I IV I`
  | subdominantDegree   -- (22) `s → IV`
  | dominantDegree      -- (23) `d → V | VII`
  | tpDegree            -- (24)
  | dpDegree            -- (25)
  | spDegree            -- (26), with the `♭II` of a minor key
  | tcpDegree           -- (27)
  | surface             -- a degree written as a chord (§4)
  | repetition          -- (28) a surface chord repeated
  | other
  deriving DecidableEq, Repr, Inhabited

/-- All the schemas. -/
def allSchemas : List Schema :=
  [.phrases, .phrase, .wholePiece, .dominantPrep, .subdominantPrep, .halfClose, .prolong,
    .tonicRegion, .dominantRegion, .subdominantRegion, .tonicParallel, .tonicCounterParallel,
    .subdominantParallel, .dominantParallel, .modulation, .modeChange, .secondaryDominant,
    .diatonicFifth, .tonicDegree, .plagalTonic, .subdominantDegree, .dominantDegree, .tpDegree,
    .dpDegree, .spDegree, .tcpDegree, .surface, .repetition, .other]

/-- The schema of the rules that write the function `f` as a degree, (20) and (22)–(27). -/
def degreeSchema : Fn → Schema
  | .t => .tonicDegree | .s => .subdominantDegree | .d => .dominantDegree | .tp => .tpDegree
  | .dp => .dpDegree | .sp => .spDegree | .tcp => .tcpDegree

/-- The schema of a rule `X → o`. On the regions and functions it reads the shape of the rule
(the key passes down unchanged except in (15), (16) and the `♭II` of (26)); on the degrees it
tells (17) from (18) by `dominants`, (17) first when a rule is both (the `V` of a major key). -/
def schemaOf : Sym n → List (GSym n) → Schema
  | .piece k, [.nonterminal (.phrase k')] => if k' = k then .phrases else .other
  | .piece k, [.nonterminal (.phrase k'), .nonterminal (.piece k'')] =>
    if k' = k ∧ k'' = k then .phrases else .other
  | .piece k, [.nonterminal (.region .tr k')] => if k' = k then .wholePiece else .other
  | .phrase k, [.nonterminal (.region .tr k')] => if k' = k then .phrase else .other
  | .region R k, [.nonterminal (.region R₁ k₁), .nonterminal (.region R₂ k₂)] =>
    if k₁ ≠ k ∨ k₂ ≠ k then .other
    else if R₁ = R ∧ R₂ = R then .prolong
    else if R = .tr ∧ R₁ = .tr ∧ R₂ = .dr then .halfClose
    else .other
  | .region R k, [.nonterminal (.region R₁ k₁), .nonterminal (.fn f k₂)] =>
    if k₁ ≠ k ∨ k₂ ≠ k then .other
    else if R = .tr ∧ R₁ = .dr ∧ f = .t then .dominantPrep
    else if R = .dr ∧ R₁ = .sr ∧ f = .d then .subdominantPrep
    else .other
  | .region R k, [.nonterminal (.fn f k')] =>
    if k' ≠ k then .other
    else match R, f with
      | .tr, .t => .tonicRegion
      | .dr, .d => .dominantRegion
      | .sr, .s => .subdominantRegion
      | _, _ => .other
  | .fn f k, [.nonterminal (.fn f' k')] =>
    if f' = f then (if k' = k.inv then .modeChange else .other)
    else if k' ≠ k then .other
    else match f, f' with
      | .t, .tp => .tonicParallel
      | .t, .tcp => .tonicCounterParallel
      | .s, .sp => .subdominantParallel
      | .d, .dp => .dominantParallel
      | _, _ => .other
  | .fn _ _, [.nonterminal (.region .tr _)] => .modulation
  | .fn f _, [.nonterminal (.deg _ _)] => degreeSchema f
  | .fn .t k, [.nonterminal (.deg 0 k₁), .nonterminal (.deg 3 k₂), .nonterminal (.deg 0 k₃)] =>
    if k₁ = k ∧ k₂ = k ∧ k₃ = k then .plagalTonic else .other
  | .deg d k, [.nonterminal Y, .nonterminal Z] =>
    if Z ≠ .deg d k then .other
    else if Y ∈ dominants g d k then .secondaryDominant
    else if Y = .deg (d + 4) k then .diatonicFifth
    else .other
  | .deg _ _, [.terminal _] => .surface
  | .deg _ _, [.nonterminal (.rep _)] => .repetition
  | .rep c, [.terminal c₁, .terminal c₂] => if c₁ = c ∧ c₂ = c then .repetition else .other
  | .rep c, [.terminal c₁, .nonterminal (.rep c₂)] =>
    if c₁ = c ∧ c₂ = c then .repetition else .other
  | _, _ => .other

/-- **Every rule of the 2011 grammar has one of Rohrmeier's schemas**, on every note clock: none is
classified `other`. -/
theorem schemaOf_ne_other (X : Sym n) (o : List (GSym n)) (h : o ∈ rhs g X) :
    schemaOf g X o ≠ .other := by
  cases X with
  | piece k =>
    simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [schemaOf]
  | phrase k =>
    simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp [schemaOf]
  | region R k =>
    cases R <;> simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl | rfl | rfl <;> simp [schemaOf]
  | fn f k =>
    obtain ⟨r, m⟩ := k
    cases f <;> cases m <;> simp [rhs, fnDegs, psi] at h
    all_goals
      rcases h with h | h | h | h | h | h <;> (try obtain ⟨_, -, h⟩ := h) <;> (try subst h)
    all_goals simp [schemaOf, degreeSchema, RohrmeierGrammar.Key.inv]
  | deg d k =>
    simp only [rhs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_filter] at h
    rcases h with (⟨Y, hY, rfl⟩ | rfl) | ⟨q, -, rfl | rfl⟩
    · simp [schemaOf, hY]
    · simp only [schemaOf]
      split_ifs <;> simp_all
    · simp [schemaOf]
    · simp [schemaOf]
  | rep c =>
    simp only [rhs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [schemaOf]

/-- **The uniform grammar**: a rule of `X` costs `log₂` of the number of right sides of `X`. -/
def uniformCost (X : Sym n) (o : List (GSym n)) : ℕ := uniformOf (rhs g) X o

/-- **Costs by schema**, the same in every key. -/
def schemaCost (w : Schema → ℕ) (X : Sym n) (o : List (GSym n)) : ℕ := w (schemaOf g X o)

/-- The schemas of the steps of a tree, with repeats. -/
def schemas (t : Rohrmeier2011.PTree n) : List Schema := stepLabels (schemaOf g) t

/-- How often a tree uses each schema. -/
def schemaCounts (t : Rohrmeier2011.PTree n) : List (Schema × ℕ) :=
  labelCounts allSchemas (schemaOf g) t

/-- Costs by schema estimated from trees, as `RohrmeierWeight.fitCosts` (Laplace's rule, all
symbols together), in thousandths of a bit. -/
def fitCosts (ts : List (Rohrmeier2011.PTree n)) (s : Schema) : ℕ :=
  fitLabelCosts allSchemas (schemaOf g) ts s

/-- The schema cost is the cost of a weighted grammar, in the sense of `GrammarWeight.lean`. -/
theorem cost_schemaCost [NeZero n] (w : Schema → ℕ) (k : RohrmeierGrammar.Key n)
    (t : Rohrmeier2011.PTree n) (h : t.valid (rhs g)) :
    ContextFreeGrammar.ParseTree.weight (weighted (rhs g) (.piece k) (schemaCost g w))
        (PTree.toParseTree (rhs g) (.piece k) t h) =
      MinTropical.trop ((t.cost (schemaCost g w) : ℕ) : ℕ∞) :=
  weight_toParseTree (rhs g) (.piece k) (schemaCost g w) t h

/-- **The cheapest reading in Rohrmeier's 2011 grammar, certified**: for any costs, a tree that
`bestCertified` returns for a chord sequence as a piece in the key `k` is a tree of the grammar for
it, and no tree of the grammar for that sequence costs less. -/
theorem cheapest2011 [NeZero n] (cost : Sym n → List (GSym n) → ℕ) (k : RohrmeierGrammar.Key n)
    (w : List (ProgressionClock.Chord n)) {c : ℕ} {t : Rohrmeier2011.PTree n}
    (h : bestCertified (rhs g) (RohrmeierParse.index2011 g) (RohrmeierParse.syms2011 n) cost
      (.piece k) w = some (c, t)) :
    (t.sym = .nonterminal (.piece k) ∧ t.yield = w ∧ t.valid (rhs g) = true ∧ t.cost cost = c) ∧
      ∀ t' : Rohrmeier2011.PTree n, t'.valid (rhs g) = true →
        t'.sym = .nonterminal (.piece k) → t'.yield = w → t.cost cost ≤ t'.cost cost :=
  bestCertified_optimal RohrmeierParse.mem_syms2011 h

end Rohrmeier2011Weight
