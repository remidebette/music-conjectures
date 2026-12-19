module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A subgroup of prime index `p` moves one box of the Young diagram

The **type** of a finite abelian `p`-group is the partition `λ = (λ₁ ≥ λ₂ ≥ ...)` with
`G ≅ ⊕ Z/p^λᵢ`, drawn as a Young diagram (row `i` has `λᵢ` boxes); `|λ| = Σ λᵢ`, and `p^|λ|` is
the order of the group. The number of elements killed by `p^j` is `p^(Σ min(λᵢ, j))`, so these
counts, for all `j`, determine `λ`.

`AddCommGroup.exists_box_of_injective`: if `H` embeds in a finite abelian group `G` with a
quotient of prime order `p`, there is a `b` such that, for every `j`,
`|G[p^j]| · p^min(b, j) = |H[p^j]| · p^min(b + 1, j)` (`G[n]` the elements killed by `n`): the
diagram of the `p`-part of `G` is that of `H` with one box added to a row of length `b`.

## Source

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
(1995), chapter II, (3.1), p. 186: a subgroup of type `ν` and cotype `μ` (the type of the
quotient) in a group of type `λ` has `ν ⊂ λ`; and p. 181, just after (1.4): `|λ|` is the length
of the module, so `p^|λ|` is the order here. Finite abelian `p`-groups are Macdonald's case
`o = ℤ_p`. The lemma follows from these: index `p` means cotype `(1)`, so `|ν| = |λ| − 1` with
`ν ⊂ λ`, and the skew diagram `λ/ν` is one box. The Lean statement is for any finite abelian `G`
(only its `p`-part matters) and says the one box through the counts `|G[p^j]|`.

The proof here does not go through Hall polynomials: it compares `G[p^j]` with `G[p^j] ∩ H`,
whose index is `1` or `p`, and takes `b + 1` to be the first `j` at which it is `p`.
-/

@[expose] public section

namespace AddCommGroup

/-- **A subgroup of index `p` moves one box**: if `H` embeds in the finite abelian group `G`
with a quotient of prime order `p`, there is a `b` such that for every `j`, `G` has as many
elements killed by `p^j`, times `p^min(b, j)`, as `H` times `p^min(b + 1, j)`: the Young
diagram of the `p`-part of `G` is that of `H` with one box added to a row of length `b`
(Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., 1995, II (3.1) p. 186). -/
theorem exists_box_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G]
    {p : ℕ} (hp : p.Prime) (f : H →+ G) (hf : Function.Injective f)
    (hidx : Nat.card (G ⧸ f.range) = p) :
    ∃ b, ∀ j, Nat.card (AddSubgroup.torsionBy G ((p ^ j : ℕ) : ℤ)) * p ^ min b j =
      Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) * p ^ min (b + 1) j := by
  classical
  set L := f.range
  let K : ℕ → AddSubgroup G := fun j => AddSubgroup.torsionBy G ((p ^ j : ℕ) : ℤ)
  have hL : L.index = p := hidx
  -- `H[p^j]` is `G[p^j] ∩ H`
  have hcardH (j : ℕ) : Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) =
      Nat.card (L ⊓ K j : AddSubgroup G) := by
    have : (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)).map f = L ⊓ K j := by
      ext y
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range, K, L,
        AddSubgroup.torsionBy.nsmul_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, by rw [← map_nsmul, hx, map_zero]⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hf (by rw [map_nsmul, hx, map_zero]), rfl⟩
    rw [← this, AddSubgroup.card_map_of_injective hf]
  -- the relative index is `1` or `p`
  have hrel (j : ℕ) : L.relIndex (K j) = if K j ≤ L then 1 else p := by
    split_ifs with h
    · exact AddSubgroup.relIndex_eq_one.mpr h
    · have hd : L.relIndex (K j) ∣ p := hL ▸ AddSubgroup.relIndex_dvd_index_of_normal L (K j)
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · exact absurd (AddSubgroup.relIndex_eq_one.mp h1) h
      · exact h1
  have hcard (j : ℕ) : Nat.card (K j) = (if K j ≤ L then 1 else p) *
      Nat.card (AddSubgroup.torsionBy H ((p ^ j : ℕ) : ℤ)) := by
    rw [hcardH, ← hrel, AddSubgroup.relIndex_mul_card]
  -- some element of `p`-power order lies outside `H`
  have hex : ∃ j, ¬ K j ≤ L := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
      by_contra h
      push Not at h
      have : L = ⊤ := eq_top_iff.mpr fun x _ => h x
      rw [this, AddSubgroup.index_top] at hL
      exact hp.one_lt.ne hL
    obtain ⟨k, m', hm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.card_pos (α := G)).ne' p hp.ne_one
    refine ⟨k, fun hK => ?_⟩
    have hmem : m' • x ∈ K k := by
      simp only [K, AddSubgroup.torsionBy.nsmul_iff, smul_smul]
      rw [← hm, card_nsmul_eq_zero']
    have hq : m' • (QuotientAddGroup.mk x : G ⧸ L) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hK hmem
    have hx0 : (QuotientAddGroup.mk x : G ⧸ L) ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    have hord := addOrderOf_dvd_of_nsmul_eq_zero hq
    have : Fact p.Prime := ⟨hp⟩
    have := (Nat.dvd_prime hp).mp (hidx ▸ addOrderOf_dvd_natCard (QuotientAddGroup.mk x : G ⧸ L))
    rcases this with h1 | h1
    · exact hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact hm' (h1 ▸ hord)
  -- the first `j` where an element of `G[p^j]` leaves `H`
  let j₀ := Nat.find hex
  have hmono {i j : ℕ} (hij : i ≤ j) : K i ≤ K j := by
    intro x hx
    simp only [K, AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, mul_nsmul, hx, nsmul_zero]
  have hK0 : K 0 ≤ L := by
    intro x hx
    simp only [K, pow_zero, AddSubgroup.torsionBy.nsmul_iff, one_nsmul] at hx
    rw [hx]
    exact L.zero_mem
  have hj₀ : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr fun h0 => (Nat.find_eq_zero hex).mp h0 hK0
  refine ⟨j₀ - 1, fun j => ?_⟩
  rw [hcard]
  by_cases hj : j < j₀
  · have hk : K j ≤ L := by simpa using Nat.find_min hex hj
    simp only [hk, ↓reduceIte, one_mul]
    rw [show min (j₀ - 1) j = j by omega, show min (j₀ - 1 + 1) j = j by omega]
  · have hk : ¬ K j ≤ L := fun h => Nat.find_spec hex (le_trans (hmono (by omega)) h)
    simp only [hk, ↓reduceIte]
    rw [show min (j₀ - 1) j = j₀ - 1 by omega, show min (j₀ - 1 + 1) j = j₀ - 1 + 1 by omega,
      pow_succ]
    ring

end AddCommGroup
