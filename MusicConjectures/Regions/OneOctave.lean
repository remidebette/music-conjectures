module

public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import MusicConjectures.Regions.NoteGrid

/-!
# One octave of a layout: recognising the patches, and growing them pad by pad

On an isomorphic keyboard, the steps that come back to the same note form a subgroup `L` of the
grid, and a patch of pads is one octave of the layout when it holds every note once: it is a
fundamental domain of `L` (`FundamentalDomains.IsFundamentalDomain`). Two questions of
MathOverflow, both answered in Lean on Left to Solve, are stated here on our definitions, for any
subgroup of finite index in any dimension.

**Recognising one** (MathOverflow 233632). It is enough to count the pads and to see that no note
comes twice: `isFundamentalDomain_iff_card_eq_index`; for a lattice given by a square matrix, the
number of pads is the absolute value of the determinant (`isFundamentalDomain_range_iff_det`);
on a keyboard, `isFundamentalDomain_noteLattice_iff`.

**Listing the connected ones** (MathOverflow 92966). `grow` starts from one cell and adds, in every
possible way, a neighbour whose note is new. On any graph with finitely many neighbours at each
cell, and for any naming of the cells, it lists exactly the connected sets that hold the first cell
and have no name twice (`mem_grow_iff`). So for every `n` and every subgroup of finite index it
lists the connected fundamental domains that hold the origin (`isConnectedDomain_iff_mem_grow`).
`NoteGrid.level` does this for the note grids of the plane, up to translation, in a form the kernel
can run; `grow` is the general statement and is not meant to be run. The `key` of a set, the set of
its translates that hold the origin, tells the translates of a set from the other sets
(`key_eq_key_iff`).

## Sources

* https://mathoverflow.net/questions/233632 and https://mathoverflow.net/questions/92966
  (D. Feldman, 2012, with an answer by R. Bacher).
* The Lean files of Left to Solve problems `mo-233632` and `mo-92966`
  (https://github.com/lefttosolve2/open-math-agents, Apache-2.0; the statement of
  `mo-233632` is credited there to yhay81): the two criteria, the growth from
  the origin and the key come from there, where the grid is `ℤⁿ` with its square steps. The version
  on any graph is ours.
-/

@[expose] public section

open Finset Pointwise

namespace FundamentalDomains

/-! ### Recognising one octave -/

variable {n : ℕ}

/-- **As many points as classes, and no class twice**: this is enough for a fundamental domain. -/
theorem isFundamentalDomain_iff_card_eq_index {L : AddSubgroup (Fin n → ℤ)} [L.FiniteIndex]
    {D : Finset (Fin n → ℤ)} :
    IsFundamentalDomain L D ↔
      D.card = L.index ∧ ∀ u ∈ D, ∀ v ∈ D, u ≠ v → u - v ∉ L := by
  classical
  have := L.fintypeQuotientOfFiniteIndex
  have h := NoteGrid.isFundamentalDomain_ker_iff (QuotientAddGroup.mk' L)
    (QuotientAddGroup.mk'_surjective L) D
  rw [QuotientAddGroup.ker_mk'] at h
  rw [h, and_comm, AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  refine and_congr_right fun _ => ⟨fun hi u hu v hv hne hL => hne (hi hu hv ?_),
    fun hd u hu v hv he => by_contra fun hne => hd u hu v hv hne ?_⟩
  · exact QuotientAddGroup.eq_iff_sub_mem.mpr hL
  · exact QuotientAddGroup.eq_iff_sub_mem.mp he

/-- The index of the lattice spanned by the columns of a matrix. -/
theorem index_range_mulVecLin (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    (LinearMap.range A.mulVecLin).toAddSubgroup.index = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hA hv
  have h := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) (LinearMap.range A.mulVecLin)
    ((Pi.basisFun ℤ (Fin n)).map (LinearEquiv.ofInjective A.mulVecLin hinj))
  rw [Module.Basis.det_apply] at h
  rw [AddSubgroup.index_eq_card]
  refine h.symm.trans (congrArg (fun M : Matrix _ _ ℤ => M.det.natAbs) ?_)
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- **The criterion with a determinant** (MathOverflow 233632): for the lattice `A ℤⁿ`, `A` of
nonzero determinant, a finite set is a fundamental domain exactly when it has `|det A|` points and
no difference of two of them is in the lattice. -/
theorem isFundamentalDomain_range_iff_det (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0)
    (D : Finset (Fin n → ℤ)) :
    IsFundamentalDomain (LinearMap.range A.mulVecLin).toAddSubgroup D ↔
      D.card = A.det.natAbs ∧
        ∀ u ∈ D, ∀ v ∈ D, u ≠ v → u - v ∉ LinearMap.range A.mulVecLin := by
  have hi := index_range_mulVecLin A hA
  have : (LinearMap.range A.mulVecLin).toAddSubgroup.FiniteIndex :=
    ⟨by rw [hi]; exact Int.natAbs_ne_zero.mpr hA⟩
  rw [isFundamentalDomain_iff_card_eq_index, hi]
  rfl

/-- **One octave of a keyboard**: when the layout reaches the `m` notes of the note clock, a patch
of pads holds every note once exactly when it has `m` pads and no note twice. -/
theorem isFundamentalDomain_noteLattice_iff {m : ℕ} [NeZero m] {sa sb : ℤ}
    (hsurj : Function.Surjective (NoteGrid.noteHom m sa sb)) (D : Finset (Fin 2 → ℤ)) :
    IsFundamentalDomain (NoteGrid.noteLattice m sa sb) D ↔
      D.card = m ∧ Set.InjOn (NoteGrid.noteHom m sa sb) D := by
  rw [NoteGrid.noteLattice, NoteGrid.isFundamentalDomain_ker_iff _ hsurj, ZMod.card, and_comm]

/-! ### Growing the regions from one cell -/

section Grow

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q] (G : SimpleGraph V) [G.LocallyFinite]
  (q : V → Q) (r : V)

/-- The sets grown from `r` in `k` steps: each step adds a neighbour whose name `q` is new. -/
def grow : ℕ → Finset (Finset V)
  | 0 => {{r}}
  | k + 1 => (grow k).biUnion fun A => A.biUnion fun x =>
      {y ∈ G.neighborFinset x | q y ∉ A.image q}.image fun y => insert y A

theorem mem_grow_succ {k : ℕ} {S : Finset V} :
    S ∈ grow G q r (k + 1) ↔
      ∃ A ∈ grow G q r k, ∃ x ∈ A, ∃ y, (G.Adj x y ∧ q y ∉ A.image q) ∧ insert y A = S := by
  simp only [grow, mem_biUnion, mem_image (s := filter _ _), mem_filter,
    SimpleGraph.mem_neighborFinset]

variable {G q r}

/-- What is grown is connected, holds `r`, has `k + 1` cells and no name twice. -/
theorem grow_sound {k : ℕ} {S : Finset V} (hS : S ∈ grow G q r k) :
    r ∈ S ∧ S.card = k + 1 ∧ (G.induce (S : Set V)).Connected ∧ Set.InjOn q S := by
  induction k generalizing S with
  | zero =>
    obtain rfl : S = {r} := by simpa [grow] using hS
    refine ⟨by simp, by simp, ?_, by simp⟩
    rw [coe_singleton]
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  | succ k ih =>
    obtain ⟨A, hA, x, hx, y, ⟨hxy, hy⟩, rfl⟩ := (mem_grow_succ G q r).mp hS
    obtain ⟨h0, hcard, hconn, hinj⟩ := ih hA
    have hyA : y ∉ A := fun h => hy (mem_image_of_mem q h)
    refine ⟨mem_insert_of_mem h0, by rw [card_insert_of_notMem hyA, hcard], ?_, ?_⟩
    · have hp : (G.induce ({y} : Set V)).Preconnected := fun u v => by
        rw [Subsingleton.elim u v]
      have := SimpleGraph.connected_induce_union hconn.preconnected hp (mem_coe.mpr hx) rfl hxy
      rwa [Set.union_singleton, ← coe_insert] at this
    · rw [coe_insert, Set.injOn_insert (by simpa using hyA)]
      exact ⟨hinj, by simpa using hy⟩

omit [DecidableEq V] [G.LocallyFinite] in
/-- A connected set that is not used up has a cell next to the part already grown. -/
theorem exists_adj_of_ssubset {S A : Finset V} (hS : (G.induce (S : Set V)).Connected)
    (hne : A.Nonempty) (hA : A ⊂ S) : ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.Adj x y := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hbA⟩ := exists_of_ssubset hA
  obtain ⟨p⟩ := hS ⟨a, hA.1 ha⟩ ⟨b, hb⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {v | v.1 ∈ A} ha hbA
  exact ⟨d.fst, h1, d.snd, d.snd.2, h2, d.adj⟩

/-- **Growing lists exactly the connected sets that hold `r` and have no name twice.** -/
theorem mem_grow_iff {k : ℕ} {S : Finset V} :
    S ∈ grow G q r k ↔
      r ∈ S ∧ S.card = k + 1 ∧ (G.induce (S : Set V)).Connected ∧ Set.InjOn q S := by
  refine ⟨grow_sound, fun ⟨hr, hcard, hconn, hinj⟩ => ?_⟩
  have key (j : ℕ) (hj : j ≤ k) : ∃ A ∈ grow G q r j, A ⊆ S := by
    induction j with
    | zero => exact ⟨{r}, by simp [grow], by simpa using hr⟩
    | succ j ih =>
      obtain ⟨A, hA, hAS⟩ := ih (by omega)
      obtain ⟨h0, hc, -, -⟩ := grow_sound hA
      obtain ⟨x, hx, y, hy, hyA, hxy⟩ := exists_adj_of_ssubset hconn ⟨r, h0⟩
        (hAS.ssubset_of_ne fun h => by rw [h] at hc; omega)
      refine ⟨insert y A, (mem_grow_succ G q r).mpr ⟨A, hA, x, hx, y, ⟨hxy, ?_⟩, rfl⟩,
        insert_subset hy hAS⟩
      rw [mem_image]
      rintro ⟨z, hz, he⟩
      exact hyA (hinj (hAS hz) hy he ▸ hz)
  obtain ⟨A, hA, hAS⟩ := key k le_rfl
  rwa [← eq_of_subset_of_card_le hAS (by rw [hcard, (grow_sound hA).2.1])]

end Grow

open scoped Classical in
/-- **Every connected fundamental domain that holds the origin, by growth**, for every `n` and every
subgroup of finite index: the name of a cell is its class. -/
theorem isConnectedDomain_iff_mem_grow (L : AddSubgroup (Fin n → ℤ)) [L.FiniteIndex]
    [(grid n).LocallyFinite] (D : Finset (Fin n → ℤ)) :
    0 ∈ D ∧ IsConnectedDomain L D ↔
      D ∈ grow (grid n) (QuotientAddGroup.mk' L) 0 (L.index - 1) := by
  have := L.fintypeQuotientOfFiniteIndex
  have h := NoteGrid.isFundamentalDomain_ker_iff (QuotientAddGroup.mk' L)
    (QuotientAddGroup.mk'_surjective L) D
  rw [QuotientAddGroup.ker_mk'] at h
  have hi : L.index - 1 + 1 = Fintype.card ((Fin n → ℤ) ⧸ L) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr AddSubgroup.FiniteIndex.index_ne_zero),
      AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [mem_grow_iff, hi, IsConnectedDomain, h]
  tauto

/-! ### Telling translates apart -/

/-- The translates of `S` that hold the origin. -/
def key {M : Type*} [AddGroup M] [DecidableEq M] (S : Finset M) : Finset (Finset M) :=
  S.image fun a : M => -a +ᵥ S

/-- **Two sets have the same key exactly when they are translates of each other.** -/
theorem key_eq_key_iff {M : Type*} [AddCommGroup M] [DecidableEq M] {S T : Finset M}
    (hS : S.Nonempty) : key S = key T ↔ ∃ a : M, T = a +ᵥ S := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hS
    have hk : -a +ᵥ S ∈ key T := h ▸ mem_image_of_mem (fun a : M => -a +ᵥ S) ha
    obtain ⟨b, -, hb⟩ := mem_image.mp hk
    exact ⟨b - a, by rw [sub_eq_add_neg, add_vadd, ← hb, vadd_neg_vadd]⟩
  · rintro ⟨a, rfl⟩
    ext U
    simp only [key, mem_image, mem_vadd_finset, exists_exists_and_eq_and, vadd_vadd]
    simp [neg_add_rev, add_assoc]

end FundamentalDomains
