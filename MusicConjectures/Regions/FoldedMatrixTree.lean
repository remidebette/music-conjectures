module

public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MusicConjectures.Regions.FoldedGraph
public import MusicConjectures.Regions.FundamentalDomains
public import MusicConjectures.Regions.MultigraphBridge
public import MusicConjectures.Regions.PeriodicGraphs
public import MusicConjectures.Regions.WeightedCount
public import MusicConjectures.Regions.NoteGrid
public import PaperLib.Combinatorics.MatrixTree.Multigraph
import all PaperLib.Combinatorics.Graph.Tree

/-!
# Kirchhoff's matrix-tree theorem for the folded multigraph

`MusicConjectures.WeightedCount` counts the spanning trees of the folded multigraph of a grid in
two ways: `card_foldedTrees_grid` says they number `m · W`, where `m` is the index of the lattice
and `W` the sum, over the regions (connected fundamental domains up to translation), of the
spanning trees inside each. Here the other side is computed: the spanning trees of a finite
multigraph are a determinant (Kirchhoff, 1847), so `W` is a determinant divided by `m`.

**The bridge** (`natCard_isSTree`, `det_lap_eq`). Our multigraphs are maps `ends : E → Sym2 W`
with spanning trees `IsSTree` (`MusicConjectures.LeafExchange`): edge sets that connect all
vertices, with one edge less than there are vertices. `toGraph ends` is the same multigraph as a
Mathlib `Graph W E` (`MusicConjectures.MultigraphBridge`); the `IsSTree` sets are in bijection with its spanning trees in PaperLib's
sense (`Graph.spanningTreeFinset`, a spanning subgraph that is connected and has no cycle),
through `Graph.restrict` and PaperLib's `Graph.isTree_iff_connected_and_ncard_vertexSet_eq`.
Then PaperLib's matrix-tree theorem for multigraphs,
`Graph.det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum` with unit weights, gives
`det_lap_eq`: deleting one row and column of the Laplacian `lap ends` leaves a matrix whose
determinant is the number of `IsSTree` sets.

PaperLib (google-deepmind/formal-papers, release v4.36.0, file
`PaperLib/Combinatorics/MatrixTree/Multigraph.lean`, with the trees of
`PaperLib/Combinatorics/Graph/Tree.lean`) is written by AI agents and reviewed only by agents;
the statements used here were read, and what they say is what is stated above. Its proof goes
through the Cauchy–Binet formula for an oriented incidence matrix.

**On the grid** (`index_mul_sum_treeCount_eq_det`): `m · W` is the determinant of the reduced
Laplacian of the folded multigraph (`qends`).

**Twelve notes on the square pads** (`sum_treeCount_twelve`): with steps 4 and 3 (the lattice
`noteLattice 12 4 3` of `MusicConjectures.TwelveNotes`), the folded multigraph is the circulant
graph on the twelve notes with steps 4 and 3 (`orbEquiv`, `qEquiv`), its reduced Laplacian has
determinant 367500 (`det_lap12`, checked by the kernel from an integer triangular certificate
found by elimination outside Lean: `aCert * lap12` is upper triangular), and so `W = 30625`.
The 747 regions of `TwelveNotes.count_twelve` hold 30625 spanning trees in all, 41 on average.
`scripts/weighted_count.py` finds the same by enumeration, and the closed form for circulant
graphs (Y. Zhang, X. Yong, M. Golin, *The number of spanning trees in circulant graphs*,
Discrete Math. 223 (2000), Lemma 1, p. 339) gives the same 367500.

The hexagonal pads are not covered: `card_foldedTrees_grid` is stated for the square grid
`grid n` only.
-/

@[expose] public section

namespace MusicConjectures.MatrixTree

open MusicConjectures.LeafExchange
open scoped Graph

universe u v

variable {W : Type u} {E : Type v} {ends : E → Sym2 W}

/-- **The bridge.** The spanning trees of `ends` (`IsSTree`) are as many as PaperLib's spanning
trees of the Mathlib multigraph `toGraph ends`. -/
theorem natCard_isSTree [Fintype W] [Finite E] [Nonempty W] :
    Nat.card {T : Finset E // IsSTree ends T} = (toGraph ends).spanningTreeFinset.card := by
  classical
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun T _ => (toGraph ends).restrict (T : Set E)) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT
    exact (Graph.mem_spanningTreeFinset _).mpr
      ⟨Graph.restrict_isSpanningSubgraph _ _, (isSTree_iff_isTree T).mp hT.2⟩
  · intro T₁ _ T₂ _ h
    have h' := congrArg Graph.edgeSet h
    simp only [Graph.edgeSet_restrict, edgeSet_toGraph, Set.univ_inter] at h'
    exact Finset.coe_injective h'
  · intro S hS
    have hS := (Graph.mem_spanningTreeFinset _).mp hS
    have hres : (toGraph ends).restrict
        ((Finset.univ.filter (· ∈ E(S)) : Finset E) : Set E) = S := by
      simpa using restrict_edgeSet_eq hS.isSpanningSubgraph
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hres⟩
    rw [isSTree_iff_isTree, hres]
    exact hS.isTree

/-! ### The Laplacian -/

section Laplacian

variable [DecidableEq W] [Fintype E]

variable (ends) in
/-- The Laplacian of `ends` with unit weights: on the diagonal, the number of edges at `u` that
are not loops; off it, minus the number of edges joining `u` and `v`. -/
def lap : Matrix W W ℤ := fun u v =>
  if u = v then ((Finset.univ.filter fun e => u ∈ ends e ∧ ¬ (ends e).IsDiag).card : ℤ)
  else -((Finset.univ.filter fun e => ends e = s(u, v)).card : ℤ)

instance [Fintype W] : Fintype V(toGraph ends) :=
  inferInstanceAs (Fintype (Set.univ : Set W))

noncomputable instance : Fintype E(toGraph ends) :=
  Fintype.ofFinite _

omit [DecidableEq W] [Fintype E] in
theorem isNonloopAt_toGraph {e : E} {u : W} :
    (toGraph ends).IsNonloopAt e u ↔ u ∈ ends e ∧ ¬ (ends e).IsDiag := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [toGraph_isLink] at h
    rw [h]
    exact ⟨Sym2.mem_mk_left u y, fun hd => hy (Sym2.mk_isDiag_iff.mp hd).symm⟩
  · rintro ⟨hu, hd⟩
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hu
    refine ⟨y, fun hyu => hd ?_, hy⟩
    rw [hy, hyu]
    exact Sym2.mk_isDiag_iff.mpr rfl

omit [DecidableEq W] in
theorem sum_ite_one (q p : E → Prop) [DecidablePred p] (hq : ∀ e, q e ↔ p e) :
    ∑ e : E(toGraph ends), @ite ℤ (q e.1) (Classical.propDecidable _) 1 0 =
      ((Finset.univ.filter p).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun e => edgeSet_toGraph ▸ Set.mem_univ e)
    _ _ fun e => by by_cases hp : p e.1 <;> simp [hp, hq]

/-- PaperLib's weighted Laplacian of `toGraph ends`, unit weights, is `lap ends`. -/
theorem weightedLapMatrix_toGraph [Fintype W] :
    (toGraph ends).weightedLapMatrix (fun _ => (1 : ℤ)) =
      (lap ends).submatrix Subtype.val Subtype.val := by
  ext u v
  rw [Matrix.submatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [Graph.weightedLapMatrix_apply_same, lap, ite_eq_left (c := u.1 = u.1) rfl]
    exact sum_ite_one (fun e => (toGraph ends).IsNonloopAt e u.1)
      (fun e => u.1 ∈ ends e ∧ ¬ (ends e).IsDiag) fun e => isNonloopAt_toGraph
  · rw [Graph.weightedLapMatrix_apply_of_ne _ _ huv, lap,
      ite_eq_right (c := u.1 = v.1) (Subtype.coe_ne_coe.mpr huv)]
    exact congrArg Neg.neg (sum_ite_one (fun e => (toGraph ends).IsLink e u.1 v.1)
      (fun e => ends e = s(u.1, v.1)) fun e => Iff.rfl)

/-- **Kirchhoff's theorem for `ends`.** Deleting the row and column of any vertex `v₀` from the
Laplacian leaves a matrix whose determinant is the number of spanning trees (`IsSTree`). From
PaperLib's multigraph matrix-tree theorem through `natCard_isSTree`. -/
theorem det_lap_eq [Fintype W] [Nonempty W] (v₀ : W) :
    ((lap ends).submatrix (Subtype.val : {v // v ≠ v₀} → W) Subtype.val).det =
      Nat.card {T : Finset E // IsSTree ends T} := by
  have h := (toGraph ends).det_submatrix_ne_weightedLapMatrix_eq_spanningTreeSum
    (fun _ => (1 : ℤ)) ⟨v₀, Set.mem_univ _⟩
  rw [Graph.spanningTreeSum_one, ← natCard_isSTree, weightedLapMatrix_toGraph,
    Matrix.submatrix_submatrix] at h
  rw [← h]
  let σ : {v : V(toGraph ends) // v ≠ ⟨v₀, Set.mem_univ _⟩} ≃ {v : W // v ≠ v₀} :=
    { toFun := fun v => ⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩
      invFun := fun v => ⟨⟨v.1, Set.mem_univ _⟩, fun h => v.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Matrix.det_submatrix_equiv_self σ _).symm

/-- The Laplacian does not see how vertices and edges are named. -/
theorem lap_congr {W' : Type*} {E' : Type*} [DecidableEq W'] [Fintype E']
    {ends' : E' → Sym2 W'} (σ : W ≃ W') (τ : E ≃ E') (h : ∀ e, ends' (τ e) = (ends e).map σ) :
    (lap ends').submatrix σ σ = lap ends := by
  ext u v
  simp only [Matrix.submatrix_apply, lap, σ.injective.eq_iff]
  have hc : ∀ (p : E → Prop) (p' : E' → Prop) [DecidablePred p] [DecidablePred p'],
      (∀ e, p' (τ e) ↔ p e) → (Finset.univ.filter p').card = (Finset.univ.filter p).card := by
    intro p p' _ _ hp
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (τ.subtypeEquiv fun e => (hp e).symm).symm
  split_ifs
  · congr 2
    refine hc _ _ fun e => ?_
    rw [h]
    generalize ends e = z
    induction z using Sym2.ind
    simp [Sym2.mk_isDiag_iff, σ.injective.eq_iff]
  · congr 2
    refine hc _ _ fun e => ?_
    rw [h]
    generalize ends e = z
    induction z using Sym2.ind
    simp [σ.injective.eq_iff]

end Laplacian

/-! ### The folded multigraph of the grid -/

section Folded

open MusicConjectures.Periodic

/-- **"Spanning trees of the folded graph = m · W", as a determinant.** On the square grid
folded by a lattice `L` of index `m`, `m` times the sum `W`, over the connected domains up to
translation, of their spanning-tree counts is the determinant of the folded Laplacian with one
row and column deleted. `card_foldedTrees_grid` and `det_lap_eq`. -/
theorem index_mul_sum_treeCount_eq_det {n : ℕ} {L : AddSubgroup (Fin n → ℤ)} (hL : L.FiniteIndex)
    [Fintype (Orb (Fin n → ℤ) (Multiplicative L))]
    [DecidableEq (Orb (Fin n → ℤ) (Multiplicative L))] [Fintype (GDomClass L)]
    [Fintype (QEdge (grid n) (Multiplicative L))] (v₀ : Orb (Fin n → ℤ) (Multiplicative L)) :
    ((L.index * ∑ x : GDomClass L, treeCount L x : ℕ) : ℤ) =
      ((lap (qends (G := grid n) (Γ := Multiplicative L))).submatrix
        (Subtype.val : {v // v ≠ v₀} → _) Subtype.val).det := by
  have : Nonempty (Orb (Fin n → ℤ) (Multiplicative L)) := ⟨v₀⟩
  rw [det_lap_eq v₀, ← card_foldedTrees_grid hL]

end Folded

/-! ### Twelve notes on the square pads -/

section Twelve

/-- The steps of the two directions of the square pads, in semitones: a major third (4) along
the first, a minor third (3) along the second. -/
def step12 : Fin 2 → ZMod 12 := ![4, 3]

/-- The folded multigraph of the square pads with twelve notes, named concretely: the edge
`(x, i)` joins note `x` to note `x + step12 i`. -/
def ends12 (y : ZMod 12 × Fin 2) : Sym2 (ZMod 12) := s(y.1, y.1 + step12 y.2)

/-- The reduced Laplacian on `Fin 11`: notes 1 to 11. -/
def lap12 : Matrix (Fin 11) (Fin 11) ℤ :=
  (lap ends12).submatrix (fun i => ((i.val + 1 : ℕ) : ZMod 12)) (fun i => ((i.val + 1 : ℕ) : ZMod 12))

def aTab : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0;
    16, 15, 0, 4, 60, 0, 0, 0, 0, 0, 0;
    16, 224, 209, 4, 60, 836, 0, 0, 0, 0, 0;
    3, 1, 11, 11, 1, 3, 41, 0, 0, 0, 0;
    11, 6, 2, 22, 22, 2, 6, 71, 0, 0, 0;
    1349, 642, 326, 514, 1474, 1094, 210, 497, 3408, 0, 0;
    1898, 1815, 849, 981, 1407, 1967, 1429, 597, 1318, 3886, 0;
    107, 154, 129, 92, 115, 126, 149, 112, 87, 134, 241]

def uTab : Matrix (Fin 11) (Fin 11) ℤ :=
  !![4, 0, 0, -1, -1, 0, 0, 0, -1, -1, 0;
    0, 4, 0, 0, -1, -1, 0, 0, 0, -1, -1;
    0, 0, 4, 0, 0, -1, -1, 0, 0, 0, -1;
    0, 0, 0, 15, -1, 0, -4, -4, -1, -1, 0;
    0, 0, 0, 0, 209, -15, -4, -64, -76, -31, -15;
    0, 0, 0, 0, 0, 2911, -213, -64, -912, -1076, -433;
    0, 0, 0, 0, 0, 0, 142, -12, -7, -48, -53;
    0, 0, 0, 0, 0, 0, 0, 240, -35, -25, -85;
    0, 0, 0, 0, 0, 0, 0, 0, 9715, -3295, -1675;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 8435, -4690;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 420]

/-- A lower triangular integer matrix `A` with `A * lap12` upper triangular: the
certificate of the determinant, found by Gaussian elimination outside Lean. -/
def aCert : Matrix (Fin 11) (Fin 11) ℤ := fun i j => if j ≤ i then aTab i j else 0

/-- `aCert * lap12`. -/
def uCert : Matrix (Fin 11) (Fin 11) ℤ := fun i j => if i ≤ j then uTab i j else 0

theorem aCert_mul : aCert * lap12 = uCert := by
  decide +kernel

theorem det_lap12 : lap12.det = 367500 := by
  have hA : aCert.det = 1864142678617528320 := by
    rw [Matrix.det_of_isLowerTriangular aCert fun i j h =>
      ite_eq_right (not_le.mpr (OrderDual.toDual_lt_toDual.mp h))]
    decide +kernel
  have hU : uCert.det = 685072434391941657600000 := by
    rw [Matrix.det_of_isUpperTriangular (M := uCert) fun i j h => ite_eq_right (not_le.mpr h)]
    decide +kernel
  have h := congrArg Matrix.det aCert_mul
  rw [Matrix.det_mul, hA, hU] at h
  exact mul_left_cancel₀ (by decide) (h.trans (by decide))

end Twelve

/-! ### The folded square pads are `ends12` -/

section TwelveFold

open MusicConjectures.Periodic MusicConjectures.NoteGrid

local notation "Γ12" => Multiplicative (noteLattice 12 4 3)

theorem noteHom_smul (γ : Γ12) (x : Fin 2 → ℤ) :
    noteHom 12 4 3 (γ • x) = noteHom 12 4 3 x := by
  have h : noteHom 12 4 3 (Multiplicative.toAdd γ : noteLattice 12 4 3) = 0 :=
    AddMonoidHom.mem_ker.mp (Multiplicative.toAdd γ).2
  rw [smul_eq, map_add, h, zero_add]

theorem orb_eq_iff_noteHom {x y : Fin 2 → ℤ} :
    orb Γ12 x = orb Γ12 y ↔ noteHom 12 4 3 x = noteHom 12 4 3 y := by
  rw [orb_eq_iff', exists_smul_eq_iff]
  show x - y ∈ (noteHom 12 4 3).ker ↔ _
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

/-- A cell carrying the note `x`. -/
def rep (x : ZMod 12) : Fin 2 → ℤ := ![(x.val : ℤ), -(x.val : ℤ)]

theorem noteHom_rep (x : ZMod 12) : noteHom 12 4 3 (rep x) = x := by
  revert x; decide

theorem noteHom_add_single (a : Fin 2 → ℤ) (i : Fin 2) :
    noteHom 12 4 3 (a + Pi.single i 1) = noteHom 12 4 3 a + step12 i := by
  rw [map_add]
  congr 1
  fin_cases i <;> decide

/-- The orbits of the cells are the twelve notes. -/
noncomputable def orbEquiv : Orb (Fin 2 → ℤ) Γ12 ≃ ZMod 12 :=
  Equiv.ofBijective
    (Quotient.lift (noteHom 12 4 3) fun _ _ h => orb_eq_iff_noteHom.mp (Quotient.sound h))
    ⟨fun p q => Quotient.inductionOn₂ p q fun _ _ h => orb_eq_iff_noteHom.mpr h,
      fun z => ⟨orb Γ12 (rep z), noteHom_rep z⟩⟩

theorem orbEquiv_orb (x : Fin 2 → ℤ) : orbEquiv (orb Γ12 x) = noteHom 12 4 3 x :=
  rfl

theorem step12_ne : ∀ (x : ZMod 12) (i : Fin 2), x ≠ x + step12 i := by
  decide

theorem grid_adj_single (a : Fin 2 → ℤ) (i : Fin 2) : (grid 2).Adj a (a + Pi.single i 1) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => ?_, Or.inl ⟨i, rfl⟩⟩
  have := congrFun h i
  simp at this

/-- The edge of the grid from the cell `rep x` in direction `i`. -/
def gEdge (y : ZMod 12 × Fin 2) : FEdge (grid 2) Γ12 :=
  ⟨s(rep y.1, rep y.1 + Pi.single y.2 1), grid_adj_single _ _, by
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff, orb_eq_iff_noteHom, noteHom_add_single, noteHom_rep]
    exact step12_ne _ _⟩

/-- The folded edge `(x, i)`. -/
def gq (y : ZMod 12 × Fin 2) : QEdge (grid 2) Γ12 :=
  qmk (gEdge y)

theorem qends_gq (y : ZMod 12 × Fin 2) : (qends (gq y)).map orbEquiv = ends12 y := by
  rw [gq, qends_qmk, fends, gEdge, Sym2.map_mk, Sym2.map_mk, orbEquiv_orb, orbEquiv_orb,
    noteHom_add_single, noteHom_rep, ends12]

theorem ends12_injective : Function.Injective ends12 := by
  decide

theorem gq_injective : Function.Injective gq := fun y y' h =>
  ends12_injective (by rw [← qends_gq, ← qends_gq, h])

theorem exists_gq (a : Fin 2 → ℤ) (i : Fin 2) (f : FEdge (grid 2) Γ12)
    (hf : f.1 = s(a, a + Pi.single i 1)) : ∃ y, gq y = qmk f := by
  have hm : a - rep (noteHom 12 4 3 a) ∈ noteLattice 12 4 3 := by
    show _ ∈ (noteHom 12 4 3).ker
    rw [AddMonoidHom.mem_ker, map_sub, noteHom_rep, sub_self]
  refine ⟨(noteHom 12 4 3 a, i), qmk_eq_iff.mpr ⟨Multiplicative.ofAdd ⟨_, hm⟩, ?_⟩⟩
  rw [hf, gEdge, Sym2.map_mk, smul_eq, smul_eq]
  simp only [toAdd_ofAdd]
  congr 1 <;> abel

theorem gq_surjective : Function.Surjective gq := by
  intro q
  obtain ⟨f, rfl⟩ := qmk_surjective q
  obtain ⟨z, hz, hnd⟩ := f
  induction z using Sym2.ind with
  | h a b =>
    obtain ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).mp
      (show (SimpleGraph.fromRel fun x y : Fin 2 → ℤ => ∃ i, y = x + Pi.single i 1).Adj a b from hz)
    · exact exists_gq a i _ rfl
    · exact exists_gq b i _ Sym2.eq_swap

/-- The folded edges of the square pads are the pairs (note, direction). -/
noncomputable def qEquiv : QEdge (grid 2) Γ12 ≃ ZMod 12 × Fin 2 :=
  (Equiv.ofBijective gq ⟨gq_injective, gq_surjective⟩).symm

theorem index_noteLattice_12 : (noteLattice 12 4 3).index = 12 := by
  show (noteHom 12 4 3).ker.index = 12
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr fun z => ⟨rep z, noteHom_rep z⟩]
  simp

instance : (noteLattice 12 4 3).FiniteIndex :=
  ⟨by rw [index_noteLattice_12]; decide⟩

theorem natCast_succ_ne_zero : ∀ i : Fin 11, ((i.val + 1 : ℕ) : ZMod 12) ≠ 0 := by
  decide

theorem natCast_succ_injective : Function.Injective fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 12) := by
  decide

theorem exists_natCast_succ : ∀ z : ZMod 12, z ≠ 0 → ∃ i : Fin 11, ((i.val + 1 : ℕ) : ZMod 12) = z := by
  decide

/-- **Twelve notes on the square pads (steps 4 and 3).** The sum, over the connected regions up
to translation holding each of the twelve notes once, of the number of spanning trees of each,
is 30625: twelve times it is the determinant 367500 of the reduced Laplacian of the folded
multigraph, the circulant graph on the twelve notes with steps 4 and 3. -/
noncomputable instance : Fintype (GDomClass (noteLattice 12 4 3)) :=
  have := finite_gDomClass (inferInstance : (noteLattice 12 4 3).FiniteIndex)
  Fintype.ofFinite _

theorem sum_treeCount_twelve :
    ∑ x : GDomClass (noteLattice 12 4 3), treeCount (noteLattice 12 4 3) x = 30625 := by
  classical
  have : Fintype (Orb (Fin 2 → ℤ) Γ12) := Fintype.ofEquiv _ orbEquiv.symm
  have : Fintype (QEdge (grid 2) Γ12) := Fintype.ofEquiv _ qEquiv.symm
  have h := index_mul_sum_treeCount_eq_det (inferInstance : (noteLattice 12 4 3).FiniteIndex)
    (orbEquiv.symm 0)
  have hl : (lap ends12).submatrix orbEquiv orbEquiv = lap (qends (G := grid 2) (Γ := Γ12)) := by
    refine lap_congr orbEquiv qEquiv fun e => ?_
    obtain ⟨y, rfl⟩ := gq_surjective e
    rw [qends_gq]
    exact congrArg ends12 ((Equiv.ofBijective gq _).symm_apply_apply y)
  rw [← hl, Matrix.submatrix_submatrix, index_noteLattice_12] at h
  let e2 : Fin 11 ≃ {v : Orb (Fin 2 → ℤ) Γ12 // v ≠ orbEquiv.symm 0} :=
    Equiv.ofBijective
      (fun i => ⟨orbEquiv.symm ((i.val + 1 : ℕ) : ZMod 12), fun h =>
        natCast_succ_ne_zero i (orbEquiv.symm.injective h)⟩)
      ⟨fun i j h => natCast_succ_injective (orbEquiv.symm.injective (congrArg Subtype.val h)),
        fun v => by
          obtain ⟨i, hi⟩ := exists_natCast_succ (orbEquiv v.1) fun h0 =>
            v.2 (orbEquiv.eq_symm_apply.mpr h0)
          exact ⟨i, Subtype.ext (by simp only [hi, Equiv.symm_apply_apply])⟩⟩
  rw [← Matrix.det_submatrix_equiv_self e2] at h
  have hm : ((lap ends12).submatrix (⇑orbEquiv ∘ Subtype.val) (⇑orbEquiv ∘ Subtype.val)).submatrix
      e2 e2 = lap12 := by
    ext i j
    simp [e2, lap12]
  rw [hm, det_lap12] at h
  omega

end TwelveFold

end MusicConjectures.MatrixTree
