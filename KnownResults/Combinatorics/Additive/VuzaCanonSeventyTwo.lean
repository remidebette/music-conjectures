module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement

/-!
# A Vuza canon on 72 pulses: `ℤ/72` has a factorisation with no periodic factor

In music: a *rhythmic tiling canon* on a cycle of `n` pulses is a rhythm `A` played by several
voices entering at the times `B`, so that every pulse is struck by exactly one voice, that is
`A ⊕ B = ℤ/n` (Mathlib: `AddSubgroup.IsComplement (A : Set (ZMod n)) B`). A *Vuza canon* is one
where neither `A` nor `B` is kept by a nonzero transposition. A cyclic group where every
factorisation has a periodic factor is *good* (has the Hajós property); `ℤ/72` is the smallest
cyclic group that is not.

## Statement here

* `AddSubgroup.isComplement_of_card_mul_of_forall_exists_add`: in a finite additive group, two
  finite sets whose sizes multiply to the order of the group and whose sums reach every element
  are complements. A test that `decide` can run.
* `ZMod.exists_isComplement_aperiodic_seventyTwo`: there are `A, B ⊆ ℤ/72` with `A ⊕ B = ℤ/72`
  and no nonzero `t` with `t + A = A` or `t + B = B`. The sets are
  `A = {0, 8, 10, 18, 26, 64}` and `B = {0, 3, 6, 12, 23, 27, 36, 42, 47, 48, 51, 71}`, checked by
  the kernel (`decide +kernel`).

The other half of "72 is the smallest" (every `ℤ/n` with `n < 72` is good) is not here; it
follows from the classification of good cyclic groups (Hajós, Rédei, de Bruijn, Sands; found
again by Vuza, see the sources), not formalised.

## Sources

* E. Amiot, *Music Through Fourier Space* (Springer, 2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Def 3.29 p. 68
  (Vuza canons), Thm 3.30 pp. 68–69 (the good cyclic groups; the smallest bad one has order 72),
  p. 70 (the two Vuza canons of `ℤ/72` up to affine maps; ours is the first); the sets were checked
  by computer in `scripts/canons.py`.
* E. Amiot, *Gazette des mathématiciens* 106 (2005), pp. 10–11 (the same pair; `ℤ/72` the
  smallest bad cyclic group).
* D. T. Vuza, *Supplementary sets and regular complementary unending canons*, Perspectives of New
  Music, part 1: 29(2) (1991) 22–49, doi:[10.2307/833429](https://doi.org/10.2307/833429), Thm 2.2
  p. 33 (which cyclic groups have a factorisation with no periodic factor) and Prop 2.2 p. 34 (the
  construction, proof pp. 34–37); part 3: 30(2) (1992) 102–124,
  doi:[10.2307/3090628](https://doi.org/10.2307/3090628), Example 7.11 pp. 120–122, a canon on 72
  pulses built by that construction; multiplying both its voices by 7 and translating each gives
  ours (our computation). Parts 2 and 4: 30(1) (1992),
  doi:[10.2307/833290](https://doi.org/10.2307/833290); 31(1) (1993),
  doi:[10.2307/833054](https://doi.org/10.2307/833054).

Ours: the Lean statements and proofs. A first version over PaperLib's `ZMod.IsTiling` is
`KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean` (`isVuzaCanon_seventytwo`).
-/

@[expose] public section

open scoped Pointwise

namespace AddSubgroup

variable {G : Type*} [AddGroup G] [Fintype G]

/-- Two finite sets whose sizes multiply to `|G|` and whose sums cover `G` are complements. -/
theorem isComplement_of_card_mul_of_forall_exists_add (A B : Finset G)
    (hcard : A.card * B.card = Fintype.card G)
    (hcover : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a + b = g) :
    IsComplement (A : Set G) (B : Set G) := by
  rw [IsComplement, Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun g => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hcover g
    exact ⟨(⟨a, Finset.mem_coe.mpr ha⟩, ⟨b, Finset.mem_coe.mpr hb⟩), hab⟩
  · simpa [Fintype.card_prod] using hcard

end AddSubgroup

namespace ZMod

/-- `ℤ/72` has a factorisation `A ⊕ B` in which neither factor is periodic: a Vuza canon. -/
theorem exists_isComplement_aperiodic_seventyTwo :
    ∃ A B : Finset (ZMod 72), AddSubgroup.IsComplement (A : Set (ZMod 72)) (B : Set (ZMod 72)) ∧
      (∀ t : ZMod 72, t +ᵥ A = A → t = 0) ∧ (∀ t : ZMod 72, t +ᵥ B = B → t = 0) := by
  refine ⟨{0, 8, 10, 18, 26, 64}, {0, 3, 6, 12, 23, 27, 36, 42, 47, 48, 51, 71}, ?_, ?_, ?_⟩
  · refine AddSubgroup.isComplement_of_card_mul_of_forall_exists_add _ _ ?_ ?_
    · rw [ZMod.card]
      decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

end ZMod
