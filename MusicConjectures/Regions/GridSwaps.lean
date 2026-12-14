module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Abel
public import MusicConjectures.Regions.FundamentalDomains
public import MusicConjectures.Regions.PeriodicGraphs
public import MusicConjectures.Regions.FoldedGraph
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.Ring.RingNF

/-!
# MathOverflow 92966: swaps link all connected fundamental domains of the grid of ℤⁿ

The square grid of `ℤⁿ` with a subgroup `L` of finite index acting by translation meets the
hypotheses of `allLinked_of_noCutOrbit` (`MusicConjectures.FoldedGraph`): translations are
automorphisms, the action is free, and the orbits (the classes modulo `L`) are finitely many.
What is left is that the folded graph has no cut vertex. The proof of `mo92966_main` is then the
three steps mapped at the top of `MusicConjectures.FoldedGraph`: (i) a connected domain is a tree
of representatives over a spanning tree of the folded grid (Serre's lifting), (ii) a swap is a
leaf exchange of that tree, (iii) leaf exchanges link all spanning trees of a multigraph with no
cut vertex (Lovász's lemma, `MusicConjectures.LeafExchange`), here `noCut_grid`.

On paper (`notes/problems/mo-92966.md`): the folded graph is a Cayley graph of the finite group
`ℤⁿ / L`, all its vertices are alike, and a finite connected graph has a vertex that is not a
cut vertex. Here the vertex is found directly. For a point `p`, `dmin p` is the least ℓ¹ size
of a point of its class. Take a class `o` where `dmin` is largest. From any point of another
class, the point of least size in its class goes down to the origin one coordinate step at a
time (`exists_walk_zero`); every point met is smaller than `dmin o`, so none is in `o`. Two such
walks, joined at the origin and moved back by a translation, avoid `o`; moving everything by a
translation (which commutes with `L`) does the same for any other class (`noCut_grid`).

**Main results**: `allLinked_grid` (the general claim for the square grid and every subgroup
of finite index), and `mo92966_main`, the statement kept for MathOverflow 92966
(`notes/drafts/mo-92966.lean`: any two connected fundamental domains are linked by swaps,
`MusicConjectures.Swap`, for every `n` and every subgroup of finite index), through the bridge
`mo92966_of_allLinked` of `MusicConjectures.PeriodicGraphs`.
-/

@[expose] public section

namespace MusicConjectures.Periodic

variable {n : ℕ}

/-- The ℓ¹ size of a point of `ℤⁿ`. -/
def norm1 (p : Fin n → ℤ) : ℕ :=
  ∑ i, (p i).natAbs

theorem eq_zero_of_norm1 {p : Fin n → ℤ} (h : norm1 p = 0) : p = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  simpa using this

/-- A grid walk from any point to the origin, along which every point but the first is
smaller. -/
theorem exists_walk_zero : ∀ (k : ℕ) (p : Fin n → ℤ), norm1 p = k →
    ∃ q : (grid n).Walk p 0, ∀ v ∈ q.support, v = p ∨ norm1 v < norm1 p
  | 0, p, h => by
    obtain rfl := eq_zero_of_norm1 h
    exact ⟨.nil, fun v hv => Or.inl (by simpa using hv)⟩
  | k + 1, p, h => by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra hne
      push Not at hne
      have : p = 0 := funext hne
      subst this
      simp [norm1] at h
    let s : ℤ := Int.sign (p i)
    let p' : Fin n → ℤ := p - Pi.single i s
    have hs : s = 1 ∨ s = -1 := by
      rcases lt_or_gt_of_ne hi with h' | h'
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h')
      · exact Or.inl (Int.sign_eq_one_of_pos h')
    have hnorm : norm1 p' + 1 = norm1 p := by
      have hrest : ∑ j ∈ Finset.univ.erase i, (p' j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (p j).natAbs := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [p', hji]
      have hpi : (p' i).natAbs + 1 = (p i).natAbs := by
        simp only [p', Pi.sub_apply, Pi.single_eq_same]
        rcases lt_or_gt_of_ne hi with h' | h'
        · rw [show s = -1 from Int.sign_eq_neg_one_of_neg h']
          omega
        · rw [show s = 1 from Int.sign_eq_one_of_pos h']
          omega
      rw [norm1, norm1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest, ← hpi]
      ring
    have hadj : (grid n).Adj p p' := by
      simp only [grid, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, ?_⟩
      · have := congrFun e i
        simp only [p', Pi.sub_apply, Pi.single_eq_same] at this
        rcases hs with hs | hs <;> rw [hs] at this <;> omega
      · rcases hs with hs | hs
        · exact Or.inr ⟨i, by simp [p', hs]⟩
        · exact Or.inl ⟨i, by
            funext j
            simp only [p', hs, Pi.sub_apply, Pi.add_apply]
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]⟩
    obtain ⟨q', hq'⟩ := exists_walk_zero k p' (by omega)
    refine ⟨.cons hadj q', fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · rcases hq' v hv with rfl | h'
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)

variable (L : AddSubgroup (Fin n → ℤ))

theorem mem_orbit_iff_sub {w x : Fin n → ℤ} :
    w ∈ MulAction.orbit (Multiplicative L) x ↔ w - x ∈ L := by
  rw [MulAction.mem_orbit_iff]
  exact exists_smul_eq_iff L x w

/-- The translations by `L` act freely. -/
instance isCancelSMul_grid : IsCancelSMul (Multiplicative L) (Fin n → ℤ) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ v h => by
    rw [smul_eq] at h
    rw [← ofAdd_toAdd γ, show Multiplicative.toAdd γ = 0 from Subtype.ext (by simpa using h),
      ofAdd_zero]

/-- With `L` of finite index, the orbits are finitely many: they are the classes modulo `L`. -/
theorem finite_orbits_grid [L.FiniteIndex] :
    Finite (MulAction.orbitRel.Quotient (Multiplicative L) (Fin n → ℤ)) := by
  have := AddSubgroup.finite_quotient_of_finiteIndex (H := L)
  let g : MulAction.orbitRel.Quotient (Multiplicative L) (Fin n → ℤ) → (Fin n → ℤ) ⧸ L :=
    Quotient.lift (fun x => (x : (Fin n → ℤ) ⧸ L)) (fun a b h => by
      have : a - b ∈ L := (mem_orbit_iff_sub L).mp (MulAction.orbitRel_apply.mp h)
      refine QuotientAddGroup.eq.mpr ?_
      rw [show -a + b = -(a - b) by abel]
      exact L.neg_mem this)
  refine Finite.of_injective g fun q q' h => ?_
  induction q using Quotient.inductionOn with
  | h a =>
    induction q' using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      show MulAction.orbitRel _ _ a b
      rw [MulAction.orbitRel_apply, mem_orbit_iff_sub]
      have : -a + b ∈ L := QuotientAddGroup.eq.mp h
      rw [show a - b = -(-a + b) by abel]
      exact L.neg_mem this

/-- The least ℓ¹ size of a point in the class of `p`. -/
noncomputable def dmin (p : Fin n → ℤ) : ℕ :=
  sInf {k | ∃ l ∈ L, norm1 (l + p) = k}

theorem dmin_spec (p : Fin n → ℤ) : ∃ l ∈ L, norm1 (l + p) = dmin L p :=
  Nat.sInf_mem (s := {k | ∃ l ∈ L, norm1 (l + p) = k}) ⟨norm1 (0 + p), 0, L.zero_mem, rfl⟩

theorem dmin_le {p l : Fin n → ℤ} (hl : l ∈ L) : dmin L p ≤ norm1 (l + p) :=
  Nat.sInf_le ⟨l, hl, rfl⟩

theorem dmin_eq {p p' : Fin n → ℤ} (h : p' - p ∈ L) : dmin L p' = dmin L p := by
  refine congrArg sInf (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l + (p' - p), L.add_mem hl h, by congr 1; abel⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l - (p' - p), L.sub_mem hl h, by congr 1; abel⟩

/-- **The folded grid has no cut vertex**, said in the grid: outside the class of `x`, a point
reaches the class of any other by a walk avoiding the class of `x`. -/
theorem noCut_grid [L.FiniteIndex] (x y z : Fin n → ℤ)
    (hy : y ∉ MulAction.orbit (Multiplicative L) x) (hz : z ∉ MulAction.orbit (Multiplicative L) x) :
    ∃ γ : Multiplicative L, ∃ p : (grid n).Walk y (γ • z),
      ∀ v ∈ p.support, v ∉ MulAction.orbit (Multiplicative L) x := by
  have := finite_orbits_grid L
  -- a class where `dmin` is largest, and a point `v0` of it
  have : Nonempty (MulAction.orbitRel.Quotient (Multiplicative L) (Fin n → ℤ)) :=
    ⟨Quotient.mk _ 0⟩
  obtain ⟨o0, ho0⟩ := Finite.exists_max
    (fun o : MulAction.orbitRel.Quotient (Multiplicative L) (Fin n → ℤ) => dmin L o.out)
  set v0 := o0.out
  have hmax : ∀ p, dmin L p ≤ dmin L v0 := by
    intro p
    have hp : (Quotient.mk (MulAction.orbitRel (Multiplicative L) (Fin n → ℤ)) p).out - p ∈ L :=
      (mem_orbit_iff_sub L).mp (MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _)))
    rw [← dmin_eq L hp]
    exact ho0 _
  have hbig : ∀ w, w - v0 ∈ L → dmin L v0 ≤ norm1 w := by
    intro w hw
    have := dmin_le L (p := v0) hw
    rwa [sub_add_cancel] at this
  set t := v0 - x
  -- from a point outside the class of `x`, moved by `t`, a walk to the origin avoiding the
  -- class of `v0`
  have half : ∀ y, y - x ∉ L → ∃ l ∈ L, ∃ q : (grid n).Walk (l + (y + t)) 0,
      ∀ v ∈ q.support, v - v0 ∉ L := by
    intro y hy
    obtain ⟨l, hl, hln⟩ := dmin_spec L (y + t)
    obtain ⟨q, hq⟩ := exists_walk_zero _ (l + (y + t)) rfl
    refine ⟨l, hl, q, fun v hv hvL => ?_⟩
    rcases hq v hv with rfl | hlt
    · apply hy
      have : l + (y + t) - v0 - l = y - x := by simp only [t]; abel
      rw [← this]
      exact L.sub_mem hvL hl
    · have := hbig v hvL
      have := hmax (y + t)
      omega
  obtain ⟨l1, hl1, q1, hq1⟩ := half y (fun h => hy ((mem_orbit_iff_sub L).mpr h))
  obtain ⟨l2, hl2, q2, hq2⟩ := half z (fun h => hz ((mem_orbit_iff_sub L).mpr h))
  -- join the two walks and move them back by `-(l1 + t)`
  let c : Fin n → ℤ := -(l1 + t)
  let f : grid n →g grid n := ⟨fun v => v + c, fun h => grid_adj_add h c⟩
  let γ : Multiplicative L := Multiplicative.ofAdd ⟨l2 - l1, L.sub_mem hl2 hl1⟩
  have h1 : l1 + (y + t) + c = y := by simp only [c]; abel
  have h2 : l2 + (z + t) + c = γ • z := by rw [smul_eq]; simp only [c, γ, toAdd_ofAdd]; abel
  refine ⟨γ, ((q1.append q2.reverse).map f).copy h1 h2, fun v hv hvx => ?_⟩
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hwL : w - v0 ∉ L := by
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact hq1 w hw
    · exact hq2 w hw
  apply hwL
  have hvx' : w + c - x ∈ L := (mem_orbit_iff_sub L).mp hvx
  have : w - v0 = (w + c - x) + l1 := by simp only [c, t]; abel
  rw [this]
  exact L.add_mem hvx' hl1

/-- **The square grid of `ℤⁿ` with a subgroup of finite index**: steps link all connected
fundamental domains. -/
theorem allLinked_grid [L.FiniteIndex] : AllLinked (grid n) (Multiplicative L) :=
  allLinked_of_noCutOrbit (actsByAutomorphisms_grid L) (finite_orbits_grid L) (noCut_grid L)

/-- **The statement kept for MathOverflow 92966** (`main` of `notes/drafts/mo-92966.lean`, with
the definitions of `MusicConjectures.FundamentalDomains`, which are the draft's): for every `n`
and every subgroup `L` of `ℤⁿ` of finite index, any two connected fundamental domains are
linked by swaps (one cell replaced, up to translation) through connected fundamental domains. -/
theorem mo92966_main : ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)), L.FiniteIndex →
    ∀ D E : {D : Finset (Fin n → ℤ) // MusicConjectures.IsConnectedDomain L D},
      Relation.ReflTransGen
        (fun A B : {D : Finset (Fin n → ℤ) // MusicConjectures.IsConnectedDomain L D} =>
          Swap A.1 B.1) D E :=
  mo92966_of_allLinked fun _ L _ => allLinked_grid L

end MusicConjectures.Periodic
