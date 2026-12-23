module

public import MusicConjectures.Harmony.HarmonyBase
public import MusicConjectures.Harmony.ReturnTimes
public import MusicConjectures.Paths.ChangeDrills
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Analysis.Real.Sqrt

/-!
# Seventh chords joined by moving one note a half step

A *seventh chord* here is one of five kinds of four-note chord on 12 notes: major `{0, 4, 7, 11}`
(Cmaj⁷), dominant `{0, 4, 7, 10}` (C⁷), minor `{0, 3, 7, 10}` (Cm⁷), half-diminished
`{0, 3, 6, 10}` (Cø⁷) and diminished `{0, 3, 6, 9}` (C°⁷), with their transpositions. As sets of
notes there are `12 + 12 + 12 + 12 + 3 = 51`: a diminished seventh chord is the same set from any of
its four notes (`notes`, `notes_injective`). Two chords are joined when one note of one moves a
half step, up or down, to give the other (`HalfStep`, `graph`); `nbrs` lists the neighbours and
`halfStep_iff` checks the list against the note sets.

* **Neighbours** (`degree_eq`, `card_neighbors_quality`): a major seventh has 2 (one dominant, one
  half-diminished), a dominant seventh 4 (one major, two minor, one diminished), a minor seventh 4
  (two dominant, two half-diminished), a half-diminished seventh 4 (one major, two minor, one
  diminished), a diminished seventh 8 (four dominant, four half-diminished). That makes 96
  changes (`card_edgeFinset`). The graph is connected (`connected`) and bipartite, the dominant
  and half-diminished sevenths on one side (`coloring`), so every loop has an even number of
  changes (`even_length`).
* **Drills.** Every chord has an even number of neighbours, so a closed progression can play each
  of the 96 changes exactly once in one direction (`isEulerian_oneWayDrill`, an explicit one from
  C⁷: `C⁷ Cmaj⁷ C♯ø⁷ C♯m⁷ C♯⁷ C♯maj⁷ …` climbs the twelve roots before picking up the rest). For
  P, L, R on triads this is impossible, every triad having three neighbours
  (`ChangeDrills.not_isEulerian_triad`). Each change once in each direction: 192 changes
  (`exists_drill`).
* **Mean return time** of the random progression, each neighbour equally likely: 96 changes for a
  major seventh, 48 for a dominant, minor or half-diminished seventh, 24 for a diminished seventh
  (`returnTime_eq`), twice the number of changes over the number of neighbours.
* **Growth.** The vector `2/λ` (major), `1` (dominant, half-diminished), `4/λ` (minor), `8/λ`
  (diminished) is an eigenvector for `λ = 3√2`, the constant on each kind reflecting that the
  neighbours by kind are the same for every chord of a kind (an equitable partition). So the Perron
  eigenvalue is `3√2 ≈ 4.24` (`ruelleEigenvalue_eq`) and the freedom `log (3√2)`
  (`coverEntropy_eq`), against `log 3` for P, L, R. The general step is
  `Dynamics.ruelleEigenvalue_eq_of_mulVec` (`LoopCounts`).
* **Without the major sevenths** (`graph39`, 39 chords, 72 changes, `card_edgeFinset39`): a
  dominant or half-diminished seventh has 3 neighbours, a minor 4, a diminished 8
  (`degree39_eq`). The 24 chords of odd degree rule out a drill in one direction
  (`not_isEulerian39`); in both directions there is one of 144 changes (`exists_drill39`). The
  vector `1, 1, 1, 2` (dominant, minor, half-diminished, diminished) gives the Perron eigenvalue
  exactly 4 (`ruelleEigenvalue39`) and the freedom `log 4` (`coverEntropy39`).
* **Half or whole steps** (`graphWide`, 132 changes, `card_edgeFinsetWide`): a major seventh has 4
  neighbours, a dominant or half-diminished 5, a minor 6, a diminished 8 (`degreeWide_eq`); the
  24 of odd degree rule out a drill in one direction (`not_isEulerianWide`).

Computed (`scripts/seventh_drills.py`, independent of the Lean): closed walks with a marked start,
of length 2, 4, 6, 8, number 192, 1824, 23808, 356928 on the 51 chords (4, 38, 496, 7436 from
C⁷), and 144, 1344, 16128, 218112 on the 39 (3, 28, 336, 4544 from C⁷); none of odd length. The
spanning trees number 34213459341040680960000 and 82170781731127296. The script also finds the
drill of `oneWayDrill`.

**Sources.** The 39-chord graph is the "Power Towers" of J. Douthett and P. Steinbach,
"Parsimonious graphs: a study in parsimony, contextual transformations, and modes of limited
transposition", *J. Music Theory* 42/2 (1998) 241–263, definition p. 255, Figure 10 p. 256 (the
name was used before for another graph, with French sixths). S. Cannas and M. Andreatta, Bridges
2018, 301–308, p. 306, take the 51 chords with 132 edges, also joining chords when one note moves
a whole step: `graph` is its subgraph of the 96 half-step edges, and their other 36 edges are 24
between minor and major sevenths and 12 between dominant and half-diminished sevenths
(`graphWide`). The moves by kind: S. Cannas, S. Antonini, L. Pernazza, MCM 2017, 13–25,
pp. 18–21. A drill in one direction for triads: J. Wixey, R. Sturman, arXiv:1602.04137,
Definition 11, p. 9, and p. 10. A positive eigenvector gives the Perron eigenvalue: A. E.
Brouwer, W. H. Haemers, *Spectra of Graphs* (author draft, 2011), Theorem 2.2.1 (iv), p. 22;
equitable partitions, §2.3 and Lemma 2.3.1, p. 24.
-/

@[expose] public section

open Finset Matrix Dynamics TauCeti ChangeDrills

namespace SeventhChords

/-! ### The chords and the graph -/

/-- The four kinds of seventh chord with twelve transpositions each. -/
inductive Kind
  | major | dominant | minor | halfDim
  deriving DecidableEq, Fintype, Repr

/-- The 51 seventh chords: a kind and a root, or one of the three diminished seventh chords. -/
abbrev Seventh := (Kind × ZMod 12) ⊕ ZMod 3

/-- The notes of each kind on the root 0. -/
def Kind.shape : Kind → Finset (ZMod 12)
  | .major => {0, 4, 7, 11}
  | .dominant => {0, 4, 7, 10}
  | .minor => {0, 3, 7, 10}
  | .halfDim => {0, 3, 6, 10}

/-- The notes of a seventh chord. The diminished seventh chord `j` is `{j, j+3, j+6, j+9}`. -/
def notes : Seventh → Finset (ZMod 12)
  | .inl (k, r) => k.shape.image (· + r)
  | .inr j => ({0, 3, 6, 9} : Finset (ZMod 12)).image (· + (j.val : ZMod 12))

/-- The major seventh chord on `r`. -/
abbrev maj7 (r : ZMod 12) : Seventh := .inl (.major, r)
/-- The dominant seventh chord on `r`. -/
abbrev dom7 (r : ZMod 12) : Seventh := .inl (.dominant, r)
/-- The minor seventh chord on `r`. -/
abbrev min7 (r : ZMod 12) : Seventh := .inl (.minor, r)
/-- The half-diminished seventh chord on `r`. -/
abbrev hdim7 (r : ZMod 12) : Seventh := .inl (.halfDim, r)
/-- The diminished seventh chord holding the note `j` (taken mod 3). -/
abbrev dim7 (j : ZMod 3) : Seventh := .inr j

/-- The quality of a seventh chord, in the names of `Progression.Quality` (`HarmonyBase`). -/
def quality : Seventh → Progression.Quality
  | .inl (.major, _) => .maj7
  | .inl (.dominant, _) => .dom7
  | .inl (.minor, _) => .min7
  | .inl (.halfDim, _) => .hdim
  | .inr _ => .dim7

/-- **One note moves a half step**: `t` is `s` with one note `x` replaced by `x + 1` or `x - 1`,
a note that `s` does not hold. -/
def HalfStep (s t : Finset (ZMod 12)) : Prop :=
  ∃ x ∈ s, ∃ y ∈ ({x + 1, x - 1} : Finset (ZMod 12)), y ∉ s ∧ t = insert y (s.erase x)

instance (s t : Finset (ZMod 12)) : Decidable (HalfStep s t) := by
  unfold HalfStep; infer_instance

/-- The neighbours of each chord, as a list. -/
def nbrs : Seventh → List Seventh
  | .inl (.major, r) => [dom7 r, hdim7 (r + 1)]
  | .inl (.dominant, r) => [maj7 r, min7 r, min7 (r + 9), dim7 ((r.val + 1 : ℕ) : ZMod 3)]
  | .inl (.minor, r) => [dom7 r, dom7 (r + 3), hdim7 r, hdim7 (r + 9)]
  | .inl (.halfDim, r) => [maj7 (r + 11), min7 r, min7 (r + 3), dim7 (r.val : ZMod 3)]
  | .inr j => let r : ZMod 12 := j.val
      [dom7 (r + 2), dom7 (r + 5), dom7 (r + 8), dom7 (r + 11),
        hdim7 r, hdim7 (r + 3), hdim7 (r + 6), hdim7 (r + 9)]

/-- Different chords have different notes. -/
theorem notes_injective : Function.Injective notes := by
  intro a b h
  revert a b
  decide +kernel

/-- The list of neighbours is right: one note of `a` moves a half step to give `b` exactly when
`b` is in `nbrs a`. -/
theorem halfStep_iff : ∀ a b, HalfStep (notes a) (notes b) ↔ b ∈ nbrs a := by
  decide +kernel

/-- **The half-step graph of the seventh chords**: two chords are joined when one note of one
moves a half step to give the other. -/
def graph : SimpleGraph Seventh where
  Adj a b := HalfStep (notes a) (notes b)
  symm := ⟨fun a b h => by
    rw [halfStep_iff] at h ⊢
    revert a b
    decide⟩
  loopless := ⟨fun a h => by
    rw [halfStep_iff] at h
    revert a
    decide⟩

theorem graph_adj_iff {a b : Seventh} : graph.Adj a b ↔ b ∈ nbrs a := halfStep_iff a b

instance : DecidableRel graph.Adj := fun _ _ => decidable_of_iff _ graph_adj_iff.symm

theorem nodup_nbrs : ∀ a, (nbrs a).Nodup := by decide

theorem neighborFinset_eq (a : Seventh) : graph.neighborFinset a = (nbrs a).toFinset := by
  ext b
  simp [graph_adj_iff]

/-- The number of neighbours of a chord of each quality. -/
def degreeOf : Progression.Quality → ℕ
  | .maj7 => 2
  | .dim7 => 8
  | _ => 4

/-- **Neighbours**: a major seventh chord has 2, a dominant, minor or half-diminished seventh 4,
a diminished seventh 8. -/
theorem degree_eq : ∀ a, graph.degree a = degreeOf (quality a) := by decide

/-- How many neighbours of quality `q'` a chord of quality `q` has. -/
def nbCount : Progression.Quality → Progression.Quality → ℕ
  | .maj7, .dom7 => 1 | .maj7, .hdim => 1
  | .dom7, .maj7 => 1 | .dom7, .min7 => 2 | .dom7, .dim7 => 1
  | .min7, .dom7 => 2 | .min7, .hdim => 2
  | .hdim, .maj7 => 1 | .hdim, .min7 => 2 | .hdim, .dim7 => 1
  | .dim7, .dom7 => 4 | .dim7, .hdim => 4
  | _, _ => 0

/-- **Neighbours by quality**: a major seventh has one dominant and one half-diminished neighbour;
a dominant seventh one major, two minor and one diminished; a minor seventh two dominant and two
half-diminished; a half-diminished seventh one major, two minor and one diminished; a diminished
seventh four dominant and four half-diminished. -/
theorem card_neighbors_quality : ∀ a q,
    #{b ∈ graph.neighborFinset a | quality b = q} = nbCount (quality a) q := by
  decide

/-- **96 changes**, each counted once. -/
theorem card_edgeFinset : #graph.edgeFinset = 96 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  have : ∑ a, graph.degree a = 192 := by decide
  omega

/-! ### Connected and bipartite -/

/-- A graph in which every vertex but `b` has a neighbour of smaller rank is connected to `b`. -/
theorem _root_.SimpleGraph.reachable_of_forall_exists_adj_lt {V : Type*} {G : SimpleGraph V}
    (f : V → ℕ) (b : V) (h : ∀ v, v ≠ b → ∃ w, G.Adj v w ∧ f w < f v) (v : V) :
    G.Reachable v b := by
  induction hv : f v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hb : v = b
    · exact hb ▸ .refl _
    · obtain ⟨w, hw, hlt⟩ := h v hb
      exact hw.reachable.trans (ih _ (hv ▸ hlt) w rfl)

/-- The number of half steps from a chord to the diminished seventh chord on C (it depends only on
the quality and the root mod 3). -/
def rank : Seventh → ℕ
  | .inl (.major, r) => [4, 4, 2].getD (r.val % 3) 0
  | .inl (.dominant, r) => [3, 5, 1].getD (r.val % 3) 0
  | .inl (.minor, r) => [2, 6, 2].getD (r.val % 3) 0
  | .inl (.halfDim, r) => [1, 5, 3].getD (r.val % 3) 0
  | .inr j => [0, 4, 4].getD j.val 0

/-- **Connected**: every seventh chord leads to every other by half steps. -/
theorem connected : graph.Connected := by
  have h := SimpleGraph.reachable_of_forall_exists_adj_lt (G := graph) rank (dim7 0) (by decide)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

/-- The two sides: dominant and half-diminished sevenths against the others. -/
def side (a : Seventh) : Bool := quality a = .dom7 ∨ quality a = .hdim

/-- Each change crosses from one side to the other. -/
def coloring : graph.Coloring Bool := SimpleGraph.Coloring.mk side (by decide)

/-- **Bipartite**: every loop of half steps has an even number of changes. -/
theorem even_length {a : Seventh} (p : graph.Walk a a) : Even p.length :=
  (coloring.even_length_iff_congr p).2 Iff.rfl

/-! ### Drills -/

/-- One half step, to `v`. -/
abbrev step {u w : Seventh} (v : Seventh) (p : graph.Walk v w)
    (h : graph.Adj u v := by decide) : graph.Walk u w := .cons h p

/-- A drill that plays each of the 96 changes once, in one direction, from C⁷ back to C⁷. It
climbs the twelve roots by `C⁷ Cmaj⁷ C♯ø⁷ C♯m⁷ C♯⁷ …` and then picks up the remaining changes. -/
def oneWayDrill : graph.Walk (dom7 0) (dom7 0) :=
    step (maj7 0) <| step (hdim7 1) <| step (min7 1) <| step (dom7 1) <| step (maj7 1) <|
    step (hdim7 2) <| step (min7 2) <| step (dom7 2) <| step (maj7 2) <| step (hdim7 3) <|
    step (min7 3) <| step (dom7 3) <| step (maj7 3) <| step (hdim7 4) <| step (min7 4) <|
    step (dom7 4) <| step (maj7 4) <| step (hdim7 5) <| step (min7 5) <| step (dom7 5) <|
    step (maj7 5) <| step (hdim7 6) <| step (min7 6) <| step (dom7 6) <| step (maj7 6) <|
    step (hdim7 7) <| step (min7 7) <| step (dom7 7) <| step (maj7 7) <| step (hdim7 8) <|
    step (min7 8) <| step (dom7 8) <| step (maj7 8) <| step (hdim7 9) <| step (min7 0) <|
    step (dom7 0) <| step (min7 9) <| step (dom7 9) <| step (maj7 9) <| step (hdim7 10) <|
    step (min7 1) <| step (dom7 4) <| step (dim7 2) <| step (dom7 1) <| step (min7 10) <|
    step (dom7 10) <| step (maj7 10) <| step (hdim7 11) <| step (min7 2) <| step (dom7 5) <|
    step (dim7 0) <| step (dom7 2) <| step (min7 11) <| step (dom7 11) <| step (maj7 11) <|
    step (hdim7 0) <| step (min7 0) <| step (dom7 3) <| step (dim7 1) <| step (dom7 6) <|
    step (min7 3) <| step (hdim7 0) <| step (dim7 0) <| step (dom7 8) <| step (min7 5) <|
    step (hdim7 2) <| step (dim7 2) <| step (dom7 7) <| step (min7 4) <| step (hdim7 1) <|
    step (dim7 1) <| step (dom7 9) <| step (min7 6) <| step (hdim7 3) <| step (dim7 0) <|
    step (hdim7 6) <| step (min7 9) <| step (hdim7 9) <| step (dim7 0) <| step (dom7 11) <|
    step (min7 8) <| step (hdim7 5) <| step (dim7 2) <| step (hdim7 8) <| step (min7 11) <|
    step (hdim7 11) <| step (dim7 2) <| step (dom7 10) <| step (min7 7) <| step (hdim7 4) <|
    step (dim7 1) <| step (hdim7 7) <| step (min7 10) <| step (hdim7 10) <| step (dim7 1) <|
    step (dom7 0) <| .nil

/-- **A drill in one direction**: a closed progression that plays each of the 96 changes exactly
once, in one direction. This is possible because every chord has an even number of neighbours;
it is not for P, L, R, where every triad has three (`ChangeDrills.not_isEulerian_triad`). -/
theorem isEulerian_oneWayDrill : oneWayDrill.IsEulerian := by
  rw [SimpleGraph.Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet,
    ← SimpleGraph.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, card_edgeFinset]
  exact ⟨⟨by decide +kernel⟩, by decide +kernel⟩

/-- **A drill in both directions**: 192 changes, each change played once each way. -/
theorem exists_drill : ∃ (s : Seventh) (c : ArrowWalk (Change graph.Adj) s s),
    c.IsEulerianCircuit ∧ c.length = 192 := by
  obtain ⟨s, c, hc, hl⟩ := exists_drill_of_connected connected
  exact ⟨s, c, hc, by rw [hl, card_edgeFinset]⟩

/-! ### Return times -/

open Cslib.Probability Cslib.Probability.MarkovChain in
/-- **Mean return times**: the random progression, each neighbour with the same probability,
comes back to a chord after `192 / d` changes on average, `d` its number of neighbours: 96 for a
major seventh, 48 for a dominant, minor or half-diminished seventh, 24 for a diminished seventh. -/
theorem returnTime_eq (a : Seventh) :
    returnTime (randomWalk graph) a = ((192 / degreeOf (quality a) : ℕ) : ENNReal) := by
  have h := degree_mul_returnTime_randomWalk connected a
  rw [degree_eq, card_edgeFinset] at h
  have hd : degreeOf (quality a) ≠ 0 := by unfold degreeOf; split <;> simp
  have hm : degreeOf (quality a) * (192 / degreeOf (quality a)) = 192 := by
    unfold degreeOf; split <;> simp
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 hd) (ENNReal.natCast_ne_top _)).1 ?_
  rw [h, ← Nat.cast_mul, hm]
  norm_num

/-! ### Growth -/

/-- The matrix of the graph acts on a vector by summing it over the neighbours. -/
theorem markovAdjMatrix_mulVec_apply (v : Seventh → ℝ) (a : Seventh) :
    (markovAdjMatrix graph.Adj *ᵥ v) a = ((nbrs a).map v).sum := by
  rw [mulVec, dotProduct, ← List.sum_toFinset _ (nodup_nbrs a),
    ← Finset.sum_filter_add_sum_filter_not univ (· ∈ (nbrs a).toFinset)]
  rw [Finset.sum_eq_zero (s := univ.filter (· ∉ (nbrs a).toFinset)) fun b hb => by
    simp only [Finset.mem_filter, List.mem_toFinset] at hb
    rw [markovAdjMatrix_apply_of_not_rel (by rw [graph_adj_iff]; exact hb.2), zero_mul], add_zero]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [markovAdjMatrix_apply_of_rel (graph_adj_iff.2 (List.mem_toFinset.1 hb)), one_mul]

/-- The Perron eigenvalue `3 √2`, with `(3 √2)² = 18`. -/
noncomputable abbrev perronRoot : ℝ := 3 * √2

/-- A positive eigenvector: `2/λ` on the major sevenths, `1` on the dominant and half-diminished,
`4/λ` on the minor and `8/λ` on the diminished sevenths, `λ = 3 √2`. -/
noncomputable def perronVec : Seventh → ℝ
  | .inl (.major, _) => 2 / perronRoot
  | .inl (.dominant, _) => 1
  | .inl (.minor, _) => 4 / perronRoot
  | .inl (.halfDim, _) => 1
  | .inr _ => 8 / perronRoot

theorem mulVec_perronVec : markovAdjMatrix graph.Adj *ᵥ perronVec = perronRoot • perronVec := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : (0 : ℝ) < √2 := by positivity
  ext a
  rw [markovAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  rcases a with ⟨k, r⟩ | j
  · cases k <;> simp [nbrs, perronVec] <;> field_simp <;> nlinarith
  · simp [nbrs, perronVec]
    field_simp
    nlinarith

theorem perronVec_nonneg : 0 ≤ perronVec := by
  intro a
  rcases a with ⟨k, r⟩ | j
  · cases k <;> simp [perronVec] <;> positivity
  · simp [perronVec]; positivity

theorem perronVec_ne_zero : perronVec ≠ 0 := fun h => by
  simpa [perronVec] using congrFun h (dom7 0)

theorem isIrreducible : (markovAdjMatrix graph.Adj).IsIrreducible :=
  (isIrreducible_markovAdjMatrix_iff _).2
    (LoopCounts.transGen_of_connected connected (by decide))

/-- **The Perron eigenvalue is `3 √2`**, about `4.24`: the number of progressions of `p` changes
grows like `(3 √2) ^ p`. -/
theorem ruelleEigenvalue_eq : ruelleEigenvalue isIrreducible 0 = 3 * √2 :=
  ruelleEigenvalue_eq_of_mulVec _ isIrreducible perronVec_nonneg perronVec_ne_zero mulVec_perronVec

/-- The seventh chords as a discrete space, for the entropy. -/
local instance : UniformSpace Seventh := ⊥

local instance : DiscreteUniformity Seventh := ⟨rfl⟩

/-- **The freedom is `log (3 √2)`**, against `log 3` for P, L, R on triads
(`LoopCounts.ruelleEigenvalue_plr`). -/
theorem coverEntropy_eq :
    coverEntropy oneSidedShift (markovSubshift graph.Adj) = ENNReal.log (ENNReal.ofReal (3 * √2)) :=
  coverEntropy_markovSubshift_of_mulVec _ isIrreducible perronVec_nonneg perronVec_ne_zero
    mulVec_perronVec

/-! ### Without the major sevenths: 39 chords -/

/-- The seventh chords other than the major sevenths. -/
abbrev noMajor : Set Seventh := {a | quality a ≠ .maj7}

/-- **The 39-chord graph**: the dominant, minor, half-diminished and diminished sevenths, joined
when one note moves a half step. -/
abbrev graph39 : SimpleGraph noMajor := graph.induce noMajor

instance : Nonempty noMajor := ⟨⟨dom7 0, by decide⟩⟩

instance : DecidableRel graph39.Adj := fun a b => inferInstanceAs (Decidable (graph.Adj a.1 b.1))

/-- The number of neighbours in the 39-chord graph. -/
def degreeOf39 : Progression.Quality → ℕ
  | .dom7 => 3
  | .hdim => 3
  | .dim7 => 8
  | _ => 4

/-- **Neighbours without major sevenths**: a dominant or half-diminished seventh has 3, a minor
seventh 4, a diminished seventh 8. -/
theorem degree39_eq : ∀ a, graph39.degree a = degreeOf39 (quality a.1) := by decide

/-- **72 changes**, each counted once. -/
theorem card_edgeFinset39 : #graph39.edgeFinset = 72 := by
  have h := graph39.sum_degrees_eq_twice_card_edges
  have : ∑ a, graph39.degree a = 144 := by decide
  omega

/-- **No drill in one direction**: the 24 dominant and half-diminished sevenths have an odd number
of neighbours, and a walk using every change once has none or two chords of odd degree. -/
theorem not_isEulerian39 {u v : noMajor} (p : graph39.Walk u v) : ¬ p.IsEulerian := by
  intro hp
  have : Fintype.card {x | Odd (graph39.degree x)} = 24 := by decide
  have := hp.card_odd_degree
  omega

theorem connected39 : graph39.Connected := by
  have h := SimpleGraph.reachable_of_forall_exists_adj_lt (G := graph39) (fun a => rank a.1)
    ⟨dim7 0, by decide⟩ (by decide)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

/-- **A drill in both directions**: 144 changes. -/
theorem exists_drill39 : ∃ (s : noMajor) (c : ArrowWalk (Change graph39.Adj) s s),
    c.IsEulerianCircuit ∧ c.length = 144 := by
  obtain ⟨s, c, hc, hl⟩ := exists_drill_of_connected connected39
  exact ⟨s, c, hc, by rw [hl, card_edgeFinset39]⟩

/-- A positive eigenvector of the 39-chord graph: `1` on the dominant, minor and half-diminished
sevenths, `2` on the diminished sevenths (and `0` on the major sevenths, outside the graph). -/
def perronVec39 : Seventh → ℝ
  | .inl (.major, _) => 0
  | .inr _ => 2
  | _ => 1

theorem mulVec_perronVec39 :
    markovAdjMatrix graph39.Adj *ᵥ (fun a => perronVec39 a.1) =
      (4 : ℝ) • fun a => perronVec39 a.1 := by
  ext ⟨a, ha⟩
  rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have hM : ∀ b : noMajor, markovAdjMatrix graph39.Adj ⟨a, ha⟩ b * perronVec39 b.1 =
      markovAdjMatrix graph.Adj a b.1 * perronVec39 b.1 := fun b => by
    by_cases h : graph.Adj a b.1
    · rw [markovAdjMatrix_apply_of_rel (show graph39.Adj ⟨a, ha⟩ b from h),
        markovAdjMatrix_apply_of_rel h]
    · rw [markovAdjMatrix_apply_of_not_rel (show ¬ graph39.Adj ⟨a, ha⟩ b from h),
        markovAdjMatrix_apply_of_not_rel h]
  rw [Finset.sum_congr rfl fun b _ => hM b,
    ← Finset.sum_subtype (univ.filter (· ∈ noMajor)) (by simp)
      (fun b => markovAdjMatrix graph.Adj a b * perronVec39 b),
    Finset.sum_filter_of_ne fun b _ hb => ?_]
  · rw [← dotProduct, ← mulVec, markovAdjMatrix_mulVec_apply]
    simp only [noMajor, Set.mem_ofPred_eq] at ha
    rcases a with ⟨k, r⟩ | j
    · cases k <;> simp [nbrs, perronVec39, quality] at ha ⊢ <;> norm_num
    · simp [nbrs, perronVec39]; norm_num
  · rcases b with ⟨k, r⟩ | j
    · cases k <;> simp_all [perronVec39, quality]
    · simp [quality]

/-- **The Perron eigenvalue of the 39-chord graph is exactly 4**. -/
theorem ruelleEigenvalue39 (hM : (markovAdjMatrix graph39.Adj).IsIrreducible) :
    ruelleEigenvalue hM 0 = 4 :=
  ruelleEigenvalue_eq_of_mulVec _ hM (fun a => by unfold perronVec39; split <;> norm_num)
    (fun h => by simpa [perronVec39] using congrFun h ⟨dom7 0, by decide⟩) mulVec_perronVec39

theorem isIrreducible39 : (markovAdjMatrix graph39.Adj).IsIrreducible :=
  (isIrreducible_markovAdjMatrix_iff _).2
    (LoopCounts.transGen_of_connected connected39 (by decide))

/-- The 39 chords as a discrete space, for the entropy. -/
local instance : UniformSpace noMajor := ⊥

local instance : DiscreteUniformity noMajor := ⟨rfl⟩

/-- **The freedom of the 39-chord graph is `log 4`**: between `log 3` (P, L, R on triads) and
`log (3 √2)` (all 51 seventh chords). -/
theorem coverEntropy39 :
    coverEntropy oneSidedShift (markovSubshift graph39.Adj) = ENNReal.log 4 := by
  rw [coverEntropy_markovSubshift_of_mulVec _ isIrreducible39
    (fun a => by unfold perronVec39; split <;> norm_num)
    (fun h => by simpa [perronVec39] using congrFun h ⟨dom7 0, by decide⟩) mulVec_perronVec39]
  norm_num

/-! ### Half or whole steps: 132 changes -/

/-- **One note moves a half or a whole step.** -/
def OneStep (s t : Finset (ZMod 12)) : Prop :=
  ∃ x ∈ s, ∃ y ∈ ({x + 1, x - 1, x + 2, x - 2} : Finset (ZMod 12)), y ∉ s ∧
    t = insert y (s.erase x)

instance (s t : Finset (ZMod 12)) : Decidable (OneStep s t) := by
  unfold OneStep; infer_instance

/-- **The 132-change graph**: one note of the chord moves by a half or a whole step. -/
def graphWide : SimpleGraph Seventh := SimpleGraph.fromRel fun a b => OneStep (notes a) (notes b)

instance : DecidableRel graphWide.Adj := by
  unfold graphWide; infer_instance

/-- The number of neighbours with whole steps too. -/
def degreeOfWide : Progression.Quality → ℕ
  | .maj7 => 4
  | .min7 => 6
  | .dim7 => 8
  | _ => 5

/-- With whole steps too: a major seventh has 4 neighbours, a dominant or half-diminished seventh
5, a minor seventh 6, a diminished seventh 8; 132 changes. -/
theorem degreeWide_eq : ∀ a, graphWide.degree a = degreeOfWide (quality a) := by
  decide +kernel

theorem card_edgeFinsetWide : #graphWide.edgeFinset = 132 := by
  have h := graphWide.sum_degrees_eq_twice_card_edges
  have : ∑ a, graphWide.degree a = 264 := by simp only [degreeWide_eq]; decide
  omega

/-- **No drill in one direction with whole steps**: the 24 dominant and half-diminished sevenths
have 5 neighbours. -/
theorem not_isEulerianWide {u v : Seventh} (p : graphWide.Walk u v) : ¬ p.IsEulerian := by
  intro hp
  have : Fintype.card {x | Odd (graphWide.degree x)} = 24 := by
    simp only [degreeWide_eq]; decide
  have := hp.card_odd_degree
  omega

end SeventhChords
