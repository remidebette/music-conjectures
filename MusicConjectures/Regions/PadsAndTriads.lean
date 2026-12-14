module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Tactic.Abel
public import MusicConjectures.Regions.FoldedGraph
public import MusicConjectures.Regions.PeriodicGraphs
public import MusicConjectures.Regions.GridSwaps
public import MusicConjectures.Regions.NoteGrid

/-!
# Hexagonal pads and the triads of the Tonnetz: swaps link all one-octave regions

Two corollaries of the general theorem of `MusicConjectures.FoldedGraph`, for the patterns of
`notes/problems/mo-92966.md` that were only computed or argued on paper so far.

- **Hexagonal pads** (`allLinked_hex`): the grid of `ℤ²` with the extra steps `±(1, 1)` (six
  neighbours, the pads of an isomorphic keyboard; on the note grid `4a + 3b` of twelve notes the
  third direction is the fifth). For every subgroup `L` of finite index, any two connected
  fundamental domains are linked by steps. It follows from the square grid
  (`allLinked_of_grid_le`): a graph on `ℤⁿ` that contains the grid and is invariant under
  translation has the same orbits, and the walks of `noCut_grid` that avoid an orbit are walks
  of the larger graph.
- **Triads** (`allLinked_triads`, and `allLinked_tonnetz_triads` for twelve notes with steps 4
  and 3): the triangles of the Tonnetz joined by a side. A triangle is `⟨p, false⟩`, the major
  triad on the cells `p`, `p + (1, 0)`, `p + (1, 1)`, or `⟨p, true⟩`, the minor triad on `p`,
  `p + (0, 1)`, `p + (1, 1)`; the major triangle at `p` touches the minor ones at `p` (P, same
  root and fifth), `p + (1, 0)` (L) and `p - (0, 1)` (R), as in `scripts/region_count.cpp`.
  On twelve notes the orbits are the 24 major and minor triads (`card_orbits_tonnetz`). The
  folded graph has no cut vertex by symmetry (`allLinked_of_orbTransitive`): translations and
  the half turn `⟨p, t⟩ ↦ ⟨-p, !t⟩` keep the sides and the orbits, and move any triangle to any
  orbit.

The count of regions (1 402 584 for the triads on twelve notes) is enumeration only; the
statements here say only that swaps link them all.
-/

@[expose] public section

namespace MusicConjectures.Periodic

open MusicConjectures MusicConjectures.NoteGrid

section GridLe

variable {n : ℕ} (L : AddSubgroup (Fin n → ℤ))

/-- **Any translation-invariant graph on `ℤⁿ` containing the square grid**: steps link all
connected fundamental domains, for every subgroup of finite index. -/
theorem allLinked_of_grid_le [L.FiniteIndex] (H : SimpleGraph (Fin n → ℤ)) (hle : grid n ≤ H)
    (hinv : ∀ a x y : Fin n → ℤ, H.Adj x y → H.Adj (x + a) (y + a)) :
    AllLinked H (Multiplicative L) := by
  refine allLinked_of_noCutOrbit (fun γ x y h => ?_) (finite_orbits_grid L)
    (fun x y z hy hz => ?_)
  · simpa [smul_eq, add_comm] using hinv ((Multiplicative.toAdd γ : L) : Fin n → ℤ) x y h
  · obtain ⟨γ, p, hp⟩ := noCut_grid L x y z hy hz
    exact ⟨γ, p.mapLe hle, by rwa [SimpleGraph.Walk.support_mapLe_eq_support]⟩

end GridLe

section Hex

/-- **Hexagonal pads, every subgroup of finite index**: any two connected fundamental domains
of the six-neighbour grid are linked by steps. -/
theorem allLinked_hex (L : AddSubgroup (Fin 2 → ℤ)) [L.FiniteIndex] :
    AllLinked hexGrid (Multiplicative L) :=
  allLinked_of_grid_le L hexGrid le_sup_left fun a _ _ h => hexGrid_adj_add h a

end Hex

section Triads

/-- A triangle of the Tonnetz: the major (`minor = false`) or minor triad at the cell `pos`. -/
structure Triad where
  pos : Fin 2 → ℤ
  minor : Bool
  deriving DecidableEq

/-- Translations move the triangles. -/
instance : AddAction (Fin 2 → ℤ) Triad where
  vadd v x := ⟨v + x.pos, x.minor⟩
  zero_vadd x := by cases x; simp [HVAdd.hVAdd]
  add_vadd a b x := by cases x; simp [HVAdd.hVAdd, add_assoc]

variable (L : AddSubgroup (Fin 2 → ℤ))

theorem triad_smul (γ : Multiplicative L) (x : Triad) :
    γ • x = ⟨((Multiplicative.toAdd γ : L) : Fin 2 → ℤ) + x.pos, x.minor⟩ :=
  rfl

/-- The sides, one way round: a major triangle and a minor one sharing a side (P, R, L). -/
def triadRel (x y : Triad) : Prop :=
  x.minor = false ∧ y.minor = true ∧
    (y.pos = x.pos ∨ y.pos = x.pos - Pi.single 1 1 ∨ y.pos = x.pos + Pi.single 0 1)

/-- The triangles of the Tonnetz, joined when they share a side. -/
def triads : SimpleGraph Triad :=
  SimpleGraph.fromRel triadRel

/-- A translation of the triangles. -/
def tr (v : Fin 2 → ℤ) (x : Triad) : Triad :=
  ⟨v + x.pos, x.minor⟩

/-- The half turn: a major triangle becomes a minor one and back. -/
def halfTurn (x : Triad) : Triad :=
  ⟨-x.pos, !x.minor⟩

theorem triads_adj_of {φ : Triad → Triad} (hφ : Function.Injective φ)
    (h : ∀ x y, triadRel x y → triadRel (φ x) (φ y) ∨ triadRel (φ y) (φ x)) {x y : Triad}
    (hxy : triads.Adj x y) : triads.Adj (φ x) (φ y) := by
  rw [triads, SimpleGraph.fromRel_adj] at hxy ⊢
  refine ⟨fun e => hxy.1 (hφ e), ?_⟩
  rcases hxy.2 with h' | h'
  · exact h x y h'
  · exact (h y x h').symm

theorem tr_injective (v : Fin 2 → ℤ) : Function.Injective (tr v) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  simp only [tr, Triad.mk.injEq, add_right_inj] at h
  rw [h.1, h.2]

theorem halfTurn_injective : Function.Injective halfTurn := by
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  simp only [halfTurn, Triad.mk.injEq, neg_inj, Bool.not_inj_iff] at h
  rw [h.1, h.2]

theorem triads_adj_tr (v : Fin 2 → ℤ) {x y : Triad} (h : triads.Adj x y) :
    triads.Adj (tr v x) (tr v y) := by
  refine triads_adj_of (tr_injective v) (fun x y hr => Or.inl ?_) h
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨h1, h2, ?_⟩
  simp only [tr]
  rcases h3 with h3 | h3 | h3
  · exact Or.inl (by rw [h3])
  · exact Or.inr (Or.inl (by rw [h3]; abel))
  · exact Or.inr (Or.inr (by rw [h3]; abel))

theorem triads_adj_halfTurn {x y : Triad} (h : triads.Adj x y) :
    triads.Adj (halfTurn x) (halfTurn y) := by
  refine triads_adj_of halfTurn_injective (fun x y hr => Or.inr ?_) h
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨by simp [halfTurn, h2], by simp [halfTurn, h1], ?_⟩
  simp only [halfTurn]
  rcases h3 with h3 | h3 | h3
  · exact Or.inl (by rw [h3])
  · exact Or.inr (Or.inl (by rw [h3]; abel))
  · exact Or.inr (Or.inr (by rw [h3]; abel))

/-- Two triangles are in one orbit when they have the same kind and their cells differ by
`L`. -/
theorem orb_triad_iff {a b : Triad} :
    orb (Multiplicative L) a = orb (Multiplicative L) b ↔ a.pos - b.pos ∈ L ∧ a.minor = b.minor := by
  rw [orb_eq_iff']
  constructor
  · rintro ⟨γ, hγ⟩
    rw [triad_smul] at hγ
    rw [← hγ]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨Multiplicative.ofAdd ⟨a.pos - b.pos, h1⟩, ?_⟩
    rw [triad_smul]
    obtain ⟨p, s⟩ := a
    obtain ⟨q, t⟩ := b
    simp only [toAdd_ofAdd, sub_add_cancel, Triad.mk.injEq, true_and]
    exact h2.symm

theorem actsByAutomorphisms_triads : ActsByAutomorphisms triads (Multiplicative L) :=
  fun _ _ _ h => triads_adj_tr _ h

instance isCancelSMul_triads : IsCancelSMul (Multiplicative L) Triad :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ v h => by
    have h' : ((Multiplicative.toAdd γ : L) : Fin 2 → ℤ) + v.pos = v.pos :=
      congrArg Triad.pos h
    rw [← ofAdd_toAdd γ, show Multiplicative.toAdd γ = 0 from Subtype.ext (by simpa using h'),
      ofAdd_zero]

/-- With `L` of finite index the triangles fall into finitely many orbits (twice the index). -/
theorem finite_orbits_triads [L.FiniteIndex] :
    Finite (MulAction.orbitRel.Quotient (Multiplicative L) Triad) := by
  have := AddSubgroup.finite_quotient_of_finiteIndex (H := L)
  let g : MulAction.orbitRel.Quotient (Multiplicative L) Triad → ((Fin 2 → ℤ) ⧸ L) × Bool :=
    Quotient.lift (fun x => ((x.pos : (Fin 2 → ℤ) ⧸ L), x.minor)) (fun a b h => by
      obtain ⟨h1, h2⟩ := (orb_triad_iff L).mp (Quotient.sound h)
      refine Prod.ext (QuotientAddGroup.eq.mpr ?_) h2
      rw [show -a.pos + b.pos = -(a.pos - b.pos) by abel]
      exact L.neg_mem h1)
  refine Finite.of_injective g fun q q' h => ?_
  induction q using Quotient.inductionOn with
  | h a =>
    induction q' using Quotient.inductionOn with
    | h b =>
      have h1 := QuotientAddGroup.eq.mp (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      refine (orb_triad_iff L).mpr ⟨?_, h2⟩
      rw [show a.pos - b.pos = -(-a.pos + b.pos) by abel]
      exact L.neg_mem h1

/-- **Triads, every subgroup of finite index**: any two connected regions of triangles holding
one triangle of each orbit are linked by steps. -/
theorem allLinked_triads [L.FiniteIndex] : AllLinked triads (Multiplicative L) := by
  refine allLinked_of_orbTransitive (actsByAutomorphisms_triads L) (finite_orbits_triads L) ?_
  intro x y
  by_cases hk : x.minor = y.minor
  · refine ⟨tr (y.pos - x.pos), fun a b h => triads_adj_tr _ h, fun a b => ?_, ?_⟩
    · rw [orb_triad_iff, orb_triad_iff]
      simp only [tr]
      rw [show y.pos - x.pos + a.pos - (y.pos - x.pos + b.pos) = a.pos - b.pos by abel]
    · rw [orb_triad_iff]
      simp only [tr]
      refine ⟨by rw [show y.pos - x.pos + x.pos - y.pos = 0 by abel]; exact L.zero_mem, hk⟩
  · refine ⟨fun z => tr (y.pos + x.pos) (halfTurn z),
      fun a b h => triads_adj_tr _ (triads_adj_halfTurn h), fun a b => ?_, ?_⟩
    · rw [orb_triad_iff, orb_triad_iff]
      simp only [tr, halfTurn]
      rw [show y.pos + x.pos + -a.pos - (y.pos + x.pos + -b.pos) = -(a.pos - b.pos) by abel,
        L.neg_mem_iff, Bool.not_inj_iff]
    · rw [orb_triad_iff]
      simp only [tr, halfTurn]
      refine ⟨by rw [show y.pos + x.pos + -x.pos - y.pos = 0 by abel]; exact L.zero_mem, ?_⟩
      revert hk
      cases x.minor <;> cases y.minor <;> simp

end Triads

section Tonnetz

instance finiteIndex_noteLattice_12 : (noteLattice 12 4 3).FiniteIndex :=
  inferInstanceAs (noteHom 12 4 3).ker.FiniteIndex

/-- **The 24 triads of the Tonnetz** (twelve notes, steps 4 and 3, triangles joined by P, L and
R): any two connected regions holding each major and minor triad once are linked by steps. -/
theorem allLinked_tonnetz_triads : AllLinked triads (Multiplicative (noteLattice 12 4 3)) :=
  allLinked_triads _

/-- **The pads of the Tonnetz** (twelve notes, steps 4 and 3, six neighbours: the third
direction is the fifth): any two one-octave regions are linked by steps. -/
theorem allLinked_tonnetz_hex : AllLinked hexGrid (Multiplicative (noteLattice 12 4 3)) :=
  allLinked_hex _

/-- On twelve notes with steps 4 and 3 the orbits of triangles are the 24 triads: the root of
the triangle at `p` is the note of `p`, its kind major or minor. -/
theorem card_orbits_tonnetz :
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (noteLattice 12 4 3)) Triad) = 24 := by
  let L := noteLattice 12 4 3
  let g : MulAction.orbitRel.Quotient (Multiplicative L) Triad → ZMod 12 × Bool :=
    Quotient.lift (fun x => (noteHom 12 4 3 x.pos, x.minor)) (fun a b h => by
      obtain ⟨h1, h2⟩ := (orb_triad_iff L).mp (Quotient.sound h)
      refine Prod.ext ?_ h2
      have : noteHom 12 4 3 (a.pos - b.pos) = 0 := h1
      rw [map_sub, sub_eq_zero] at this
      exact this)
  have hg : Function.Bijective g := by
    refine ⟨fun q q' h => ?_, fun ⟨z, t⟩ => ?_⟩
    · induction q using Quotient.inductionOn with
      | h a =>
        induction q' using Quotient.inductionOn with
        | h b =>
          refine (orb_triad_iff L).mpr ⟨?_, congrArg Prod.snd h⟩
          show noteHom 12 4 3 (a.pos - b.pos) = 0
          rw [map_sub, sub_eq_zero]
          exact congrArg Prod.fst h
    · refine ⟨Quotient.mk _ ⟨![(z.val : ℤ), -(z.val : ℤ)], t⟩, ?_⟩
      show (noteHom 12 4 3 ![(z.val : ℤ), -(z.val : ℤ)], t) = (z, t)
      refine Prod.ext ?_ rfl
      simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      rw [show (4 : ZMod 12) * z.val + 3 * -(z.val : ZMod 12) = z.val by ring, ZMod.natCast_zmod_val]
  rw [Nat.card_eq_of_bijective g hg, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_bool]

end Tonnetz

end MusicConjectures.Periodic
