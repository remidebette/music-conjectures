module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicTrivialSubgroup
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicWedge

/-!
# Schur rings over a cyclic group: basic sets and a subgroup of prime order

Let a Schur ring over a finite cyclic group have a subgroup `Q` of prime order `q` that is a union
of basic sets. Then periodicity at `q` is constant on basic sets (`IsPeriodicAt.of_mem`), the
`q`-th powers of a non-periodic basic set form a union of basic sets
(`isASet_pow_of_not_isPeriodicAt`), and if the basic set of `x` is not periodic at `q` while that
of `x ^ q` is, then `q = 2` and `orderOf x` is 8 times an odd number (`eq_two_of_isPeriodicAt_pow`).

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups", Israel J. Math. 106
(1998) 251–267, §2, pp. 255–257. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

/-- If the subgroup of order `q` is a union of basic sets and the basic set of `x` is periodic at
`q`, so is that of each of its elements. -/
theorem IsPeriodicAt.of_mem {A : SchurRing F G} {Q : Subgroup G} {q : ℕ} (hQA : A.IsASubgroup Q)
    (hQ : Nat.card Q = q) {x y : G} (hper : A.IsPeriodicAt q x) (hy : y ∈ A.basicSet x) :
    A.IsPeriodicAt q y := by
  classical
  have := Fintype.ofFinite G
  have hmem : ∀ z : G, z ∈ Q ↔ z ^ q = 1 := fun z =>
    ⟨fun h => orderOf_dvd_iff_pow_eq_one.mp (hQ ▸ Q.orderOf_dvd_natCard h), fun h =>
      IsCyclic.mem_of_orderOf_dvd_card (hQ ▸ orderOf_dvd_of_pow_eq_one h)⟩
  let S : Finset G := {z | z ∈ Q}
  have hS : A.IsASet (S : Set G) := by
    have h : (S : Set G) = Q := by ext z; simp [S]
    rw [h]; exact hQA
  have hprod : simpleQuantity F (A.basicSet x) * simpleQuantity F S ∈ A :=
    A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem x))
      ((A.isASet_finset_iff_simpleQuantity_mem S).mp hS)
  have h1 := A.mem_iff_coeff_eq_basicSet.mp hprod x y hy
  rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff] at h1
  have h1 := Nat.cast_injective (R := F) h1
  have h2 : #S ≤ #{r ∈ A.basicSet x ×ˢ S | r.1 * r.2 = x} := by
    refine card_le_card_of_injOn (fun z => (z⁻¹ * x, z)) (fun z hz => ?_)
      fun z _ z' _ h => (Prod.ext_iff.mp h).2
    have hzQ : z ∈ Q := (mem_filter.mp (mem_coe.mp hz)).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨hper _ ((hmem _).mp (Q.inv_mem hzQ)), hz⟩, by simp [mul_comm]⟩)
  rw [← h1] at h2
  have h3 : ({r ∈ A.basicSet x ×ˢ S | r.1 * r.2 = y} : Finset (G × G)).image Prod.snd = S := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      exact (mem_product.mp (mem_filter.mp hr).1).2
    · rw [card_image_of_injOn]
      · exact h2
      · intro r hr r' hr' e
        have h4 := (mem_filter.mp (mem_coe.mp hr)).2.trans (mem_filter.mp (mem_coe.mp hr')).2.symm
        rw [show r.2 = r'.2 from e] at h4
        exact Prod.ext (mul_right_cancel h4) e
  intro z hz
  have h4 : z⁻¹ ∈ S := by simp [S, hmem, hz]
  rw [← h3] at h4
  obtain ⟨r, hr, hrz⟩ := mem_image.mp h4
  obtain ⟨hr, hry⟩ := mem_filter.mp hr
  rw [A.basicSet_eq_of_mem (A.basicSet_mem x) hy, ← hry, hrz, mul_comm z, inv_mul_cancel_right]
  exact (mem_product.mp hr).1

/-- If the subgroup of order `q` is a union of basic sets and the basic set of `x` is not periodic
at `q`, the `q`-th powers of its elements form a union of basic sets. -/
theorem isASet_pow_of_not_isPeriodicAt {A : SchurRing F G} {Q : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) {x : G} (hper : ¬ A.IsPeriodicAt q x) :
    A.IsASet {g | ∃ v ∈ A.basicSet x, v ^ q = g} := by
  classical
  convert A.isASet_card_pow_ne_zero hq (A.isASet_basicSet x) using 1
  ext g
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : ¬ A.IsPeriodicAt q v := fun h => hper (h.of_mem hQA hQ (A.mem_basicSet_comm.mp hv))
    rw [IsPeriodicAt, A.basicSet_eq_of_mem (A.basicSet_mem x) hv] at h1
    push Not at h1
    obtain ⟨z, hz, hzv⟩ := h1
    exact IsCyclic.not_dvd_card_filter_pow_eq hq hv hz hzv
  · intro hg
    obtain ⟨v, hv⟩ := card_ne_zero.mp fun h0 => hg (h0 ▸ dvd_zero q)
    exact ⟨v, mem_filter.mp hv⟩

omit [CharZero F] [IsCyclic G] in
/-- The `q`-th powers of the elements of a subgroup whose order is a multiple of `q` do not contain
this subgroup. -/
theorem not_le_map_pow {L : Subgroup G} {q : ℕ} (hq : q.Prime) (hL : q ∣ Nat.card L) :
    ¬ L ≤ L.map (powMonoidHom q) := by
  intro hle
  have := Fact.mk hq
  have hsurj : Function.Surjective fun v : L => v ^ q := fun v => by
    obtain ⟨w, hw, hwv⟩ := hle v.2
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hL
  have h1 := Finite.injective_iff_surjective.mpr hsurj (a₁ := z) (a₂ := 1) (by
    simpa using hz ▸ pow_orderOf_eq_one z)
  rw [h1, orderOf_one] at hz
  exact hq.one_lt.ne hz

omit [Finite G] [IsCyclic G] in
/-- The subgroup generated by the `q`-th powers of a set. -/
theorem closure_pow_eq_map {S : Set G} (q : ℕ) :
    Subgroup.closure {g | ∃ v ∈ S, v ^ q = g} = (Subgroup.closure S).map (powMonoidHom q) := by
  rw [MonoidHom.map_closure]
  rfl

/-- **A basic set that is not periodic at `q` and generates a subgroup of order divisible by `q` has
no element among the `q`-th powers of this subgroup.** -/
theorem not_mem_map_pow {A : SchurRing F G} {Q : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) {x v : G} (hper : ¬ A.IsPeriodicAt q x)
    (hdvd : q ∣ Nat.card (Subgroup.closure (A.basicSet x : Set G))) (hv : v ∈ A.basicSet x) :
    v ∉ (Subgroup.closure (A.basicSet x : Set G)).map (powMonoidHom q) := by
  intro h
  have hset := A.isASubgroup_closure_of_isASet (isASet_pow_of_not_isPeriodicAt hq hQA hQ hper)
  rw [show {g | ∃ v ∈ A.basicSet x, v ^ q = g} = {g | ∃ v ∈ (A.basicSet x : Set G), v ^ q = g}
    from rfl, closure_pow_eq_map] at hset
  refine not_le_map_pow hq hdvd ((Subgroup.closure_le _).mpr fun g hg => hset v h ?_)
  rw [A.basicSet_eq_of_mem (A.basicSet_mem x) hv]
  exact hg

/-- If the basic set of `x` is not periodic at `q` and `q` does not divide the order of `x`, then
`q` does not divide the order of the subgroup generated by this basic set. -/
theorem not_dvd_card_closure {A : SchurRing F G} {Q : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) {x : G} (hper : ¬ A.IsPeriodicAt q x)
    (hx : ¬ q ∣ orderOf x) : ¬ q ∣ Nat.card (Subgroup.closure (A.basicSet x : Set G)) := by
  intro hdvd
  refine not_mem_map_pow hq hQA hQ hper hdvd (A.mem_basicSet_self x) ?_
  have h1 : x ∈ Subgroup.zpowers (x ^ q) := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd,
      Nat.Coprime.orderOf_pow ((hq.coprime_iff_not_dvd.mpr hx).symm)]
  have h2 : x ^ q ∈ (Subgroup.closure (A.basicSet x : Set G)).map (powMonoidHom q) :=
    ⟨x, Subgroup.subset_closure (A.mem_basicSet_self x), rfl⟩
  exact Subgroup.zpowers_le.mpr h2 h1

/-- **If the basic set of `x` is not periodic at `q` but that of `x ^ q` is, then `q = 2` and the
order of `x` is 8 times an odd number.** -/
theorem eq_two_of_isPeriodicAt_pow {A : SchurRing F G} {Q : Subgroup G} {q : ℕ} (hq : q.Prime)
    (hQA : A.IsASubgroup Q) (hQ : Nat.card Q = q) {x : G} (hper : ¬ A.IsPeriodicAt q x)
    (hpow : A.IsPeriodicAt q (x ^ q)) : q = 2 ∧ 8 ∣ orderOf x ∧ ¬ 16 ∣ orderOf x := by
  have := Fact.mk hq
  obtain ⟨z, hz⟩ : ∃ z : G, orderOf z = q :=
    exists_prime_orderOf_dvd_card' q (hQ ▸ Subgroup.card_subgroup_dvd_card Q)
  have hzq : z ^ q = 1 := hz ▸ pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := fun h => hq.one_lt.ne (by rw [← hz, h, orderOf_one])
  have hset := isASet_pow_of_not_isPeriodicAt hq hQA hQ hper
  have hxE : x ^ q ∈ {g | ∃ v ∈ A.basicSet x, v ^ q = g} := ⟨x, A.mem_basicSet_self x, rfl⟩
  set L := Subgroup.closure (A.basicSet x : Set G) with hL
  have hroot : ∀ g ∈ A.basicSet (x ^ q), ∃ v ∈ A.basicSet x, v ^ q = g := fun g hg =>
    hset _ hxE hg
  have hML : ∀ g ∈ A.basicSet (x ^ q), g ∈ L.map (powMonoidHom q) := fun g hg => by
    obtain ⟨v, hv, rfl⟩ := hroot g hg
    exact ⟨v, Subgroup.subset_closure hv, rfl⟩
  have hLL : L.map (powMonoidHom q) ≤ L := by
    rintro _ ⟨v, hv, rfl⟩
    exact L.pow_mem hv q
  have hcoset : ∀ z : G, z ^ q = 1 → z * x ^ q ∈ L.map (powMonoidHom q) := fun z hz =>
    hML _ (hpow z hz)
  have hxq : x ^ q ∈ L.map (powMonoidHom q) := hML _ (A.mem_basicSet_self _)
  have hzM : z ∈ L.map (powMonoidHom q) :=
    (Subgroup.mul_mem_cancel_right _ hxq).mp (hcoset z hzq)
  have hdvd : q ∣ Nat.card L := hz ▸ Subgroup.orderOf_dvd_natCard L (hLL hzM)
  have hnot : ∀ v ∈ A.basicSet x, ∀ g ∈ L.map (powMonoidHom q), ¬ orderOf v ∣ orderOf g :=
    fun v hv g hg h => not_mem_map_pow hq hQA hQ hper hdvd hv
      (Subgroup.zpowers_le.mpr hg (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr h))
  -- for an element `g` of order prime to `q`, the order of `z * g` is `q` times that of `g`
  have hzg : ∀ g : G, ¬ q ∣ orderOf g → orderOf (z * g) = q * orderOf g := fun g hg => by
    rw [(Commute.all z g).orderOf_mul_eq_mul_orderOf_of_coprime
      (hz ▸ hq.coprime_iff_not_dvd.mpr hg), hz]
  have hself := A.mem_basicSet_self x
  by_cases h1 : q ∣ orderOf (x ^ q)
  swap
  · refine absurd ?_ (hnot x hself _ (hcoset z hzq))
    rw [hzg _ h1, orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]
  have hqx : q ∣ orderOf x := h1.trans (orderOf_pow_dvd q)
  have ho : orderOf (x ^ q) = orderOf x / q := orderOf_pow_of_dvd hq.ne_zero hqx
  by_cases h3 : q * (q * q) ∣ orderOf x
  · by_contra hne
    obtain ⟨y, hy, hyz⟩ := hroot _ (hpow z hzq)
    refine hper (isPeriodicAt_of_pow_eq hq hy hyz hzq hz1 h3 fun h2 => ?_)
    by_contra h16
    exact hne ⟨h2, by subst h2; exact h3, h16⟩
  · -- some `g = z' * x ^ q` has order prime to `q`, and is a `q`-th power in the basic set
    obtain ⟨c, hc⟩ := h1
    have hqc : ¬ q ∣ c := fun ⟨d, hd⟩ => h3 ⟨d, by
      rw [← Nat.mul_div_cancel' hqx, ← ho, hc, hd]; ring⟩
    obtain ⟨b, a, hb, ha, hab⟩ := exists_mul_of_orderOf_eq_mul hc (hq.coprime_iff_not_dvd.mpr hqc)
    have hbq : b⁻¹ ^ q = 1 := by rw [inv_pow, ← hb, pow_orderOf_eq_one, inv_one]
    have hag : b⁻¹ * x ^ q = a := by rw [← hab, inv_mul_cancel_left]
    obtain ⟨v, hv, hva⟩ := hroot _ (hpow _ hbq)
    refine absurd ?_ (hnot v hv _ hxq)
    rw [hc, orderOf_dvd_iff_pow_eq_one, pow_mul, hva, hag, ← ha, pow_orderOf_eq_one]

end Algebra.SchurRing
