module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicFree
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import PaperLib.Algebra.SchurRing.Stabilizer

/-!
# Schur rings over a cyclic group with a trivial subgroup of composite order

A Schur ring is trivial on a subgroup `H` when the elements of `H` other than `1` form one basic set
(`Algebra.SchurRing.IsTrivialOn`). **Let the order of `H` be composite, and let `K` be a subgroup
that is a union of basic sets and meets `H` in `1`. Then the basic set of `k * h`, for `k` in `K`
and `h ≠ 1` in `H`, is the product of that of `k` and of `H` without `1`**
(`Algebra.SchurRing.IsTrivialOn.mul_mem_basicSet`).

Take a prime `p` that divides the order of `H`. Outside `K * P`, for `P` the subgroup of order `p`,
the basic sets in question are unions of cosets of `P`. If there were `t ≥ 2` of them, counting the
quotients of their elements in `H`, then in `P`, would give `H` and `P` the same order.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups", Israel J. Math. 106
(1998) 251–267, Proposition 3.3 and Theorem 3.5, pp. 260–262. The Lean rests on PaperLib's Schur
rings (`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- The subgroup `H` is a union of basic sets, and its elements other than `1` form one basic
set. -/
def IsTrivialOn (A : SchurRing F G) (H : Subgroup G) : Prop :=
  A.IsASubgroup H ∧ ∀ h ∈ H, h ≠ 1 → ∀ h' ∈ H, h' ≠ 1 → h' ∈ A.basicSet h

/-- A subgroup that is a union of basic sets contains `H` or meets it in `1`, when the Schur ring is
trivial on `H`. -/
theorem IsTrivialOn.inf_eq_bot_or_le {A : SchurRing F G} {H K : Subgroup G} (hH : A.IsTrivialOn H)
    (hK : A.IsASubgroup K) : K ⊓ H = ⊥ ∨ H ≤ K := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨z, hz, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h |>.elim
    fun z hz => (⟨z, z.2, fun h => hz (Subtype.ext h)⟩ : ∃ z ∈ K ⊓ H, z ≠ 1)
  intro y hy
  by_cases hy1 : y = 1
  · exact hy1 ▸ K.one_mem
  · exact hK z hz.1 (hH.2 z hz.2 hz1 y hy hy1)

variable [Finite G] [IsCyclic G]

/-- In a finite cyclic group, an element whose order divides that of a subgroup is in it. -/
theorem mem_of_orderOf_dvd_card {H : Subgroup G} {z : G} (h : orderOf z ∣ Nat.card H) : z ∈ H := by
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers]
  exact h

/-- In a finite cyclic group, two subgroups that meet in `1` have coprime orders. -/
theorem coprime_card_of_inf_eq_bot {H K : Subgroup G} (h : K ⊓ H = ⊥) :
    (Nat.card K).Coprime (Nat.card H) := by
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq hqH hqK => ?_)
  have := Fact.mk hq
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q (hqH.trans (Subgroup.card_subgroup_dvd_card H))
  have h1 : z ∈ K ⊓ H :=
    ⟨mem_of_orderOf_dvd_card (hz ▸ hqK), mem_of_orderOf_dvd_card (hz ▸ hqH)⟩
  rw [h, Subgroup.mem_bot] at h1
  rw [h1, orderOf_one] at hz
  exact hq.one_lt.ne hz

/-- If a finite set has `u` but not `z * u`, with `z ^ p = 1`, the number of its elements with the
same `p`-th power as `u` is not a multiple of `p`. -/
theorem not_dvd_card_pow_eq [DecidableEq G] {p : ℕ} (hp : p.Prime) {S : Finset G} {u z : G}
    (hu : u ∈ S) (hz : z ^ p = 1) (hzu : z * u ∉ S) : ¬ p ∣ #{v ∈ S | v ^ p = u ^ p} := by
  have := Fintype.ofFinite G
  have hle : #{v : G | v ^ p = u ^ p} ≤ p := by
    refine le_trans (card_le_card_of_injOn (fun v => v / u) (fun v hv => ?_)
      fun v _ w _ h => div_left_injective h) (IsCyclic.card_pow_eq_one_le (α := G) hp.pos)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    rw [div_pow, hv, div_self']
  have hlt : #{v ∈ S | v ^ p = u ^ p} < #{v : G | v ^ p = u ^ p} := by
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (subset_univ _))).mpr
      ⟨z * u, by simp [mul_pow, hz], fun h => hzu (mem_filter.mp h).1⟩)
  exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩) (hlt.trans_le hle)

/-- Two elements with orders dividing coprime numbers: an automorphism fixes the first and moves the
second to any element of the same order. -/
theorem exists_mulAut_fix {K : Subgroup G} {z z' : G} (h : (Nat.card K).Coprime (orderOf z))
    (hz : orderOf z = orderOf z') : ∃ σ : MulAut G, (∀ k ∈ K, σ k = k) ∧ σ z = z' := by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp inferInstance
  have hgo : orderOf g = Nat.card K := by rw [← Nat.card_zpowers, hg]
  have hc : (orderOf g).Coprime (orderOf z) := hgo ▸ h
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_mulAut_apply_eq (x := g * z) (y := g * z') (by
    rw [(Commute.all g z).orderOf_mul_eq_mul_orderOf_of_coprime hc,
      (Commute.all g z').orderOf_mul_eq_mul_orderOf_of_coprime (hz ▸ hc), hz])
  have hzz : z' ∈ Subgroup.zpowers z := by rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hz]
  have h1 : σ g = g := eq_of_mul_eq_mul_of_coprime hc (IsCyclic.mulAut_mem_zpowers σ g)
    (Subgroup.mem_zpowers g) (IsCyclic.mulAut_mem_zpowers σ z) hzz (by rw [← map_mul, hσ])
  refine ⟨σ, fun k hk => ?_, ?_⟩
  · rw [← hg] at hk
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    rw [map_zpow, h1]
  · rw [map_mul, h1] at hσ
    exact mul_left_cancel hσ

/-- An automorphism that is the `p`-th power on a subgroup of order prime to `p`. -/
theorem exists_mulAut_pow {K : Subgroup G} {p : ℕ} (h : (Nat.card K).Coprime p) :
    ∃ σ : MulAut G, ∀ k ∈ K, σ k = k ^ p := by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp inferInstance
  have hgo : orderOf g = Nat.card K := by rw [← Nat.card_zpowers, hg]
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_mulAut_apply_eq (x := g) (y := g ^ p)
    (Nat.Coprime.orderOf_pow (hgo ▸ h)).symm
  refine ⟨σ, fun k hk => ?_⟩
  rw [← hg] at hk
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  rw [map_zpow, hσ, ← zpow_natCast, ← zpow_natCast, zpow_comm]

variable [CharZero F]

/-- **A subgroup `K` next to a trivial subgroup `H` of composite order**: if `K` and `H` meet in
`1`, the basic set of `k * h`, for `k` in `K` and `h ≠ 1` in `H`, is the product of that of `k` and
of the elements of `H` other than `1`. -/
theorem IsTrivialOn.mul_mem_basicSet {A : SchurRing F G} {H K : Subgroup G}
    (hH : A.IsTrivialOn H) (hcomp : ¬ (Nat.card H).Prime) (hK : A.IsASubgroup K)
    (hKH : K ⊓ H = ⊥) {k k' h h' : G} (hk : k ∈ K) (hk' : k' ∈ A.basicSet k) (hh : h ∈ H)
    (hh1 : h ≠ 1) (hh' : h' ∈ H) (hh1' : h' ≠ 1) : k' * h' ∈ A.basicSet (k * h) := by
  classical
  have := Fintype.ofFinite G
  have hcop := coprime_card_of_inf_eq_bot hKH
  have hone : ∀ g ∈ K, g ∈ H → g = 1 := fun g h1 h2 => by
    have h3 : g ∈ K ⊓ H := ⟨h1, h2⟩
    rwa [hKH, Subgroup.mem_bot] at h3
  have hkK : ∀ g ∈ A.basicSet k, g ∈ K := fun g hg => hK k hk hg
  -- the products form a union `C` of basic sets, which misses `K`
  let C : Set G := {g | ∃ a ∈ A.basicSet k, ∃ b ∈ H, b ≠ 1 ∧ a * b = g}
  have hC : A.IsASet C := by
    have h1 := A.isASet_mul_set (A.isASet_basicSet k) (A.isASet_basicSet h)
    convert h1 using 1
    ext g
    simp only [C, Set.mem_ofPred_eq, Set.mem_mul, mem_coe]
    refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b => ?_
    rw [← and_assoc]
    refine and_congr_left fun _ => ⟨fun hb => hH.2 h hh hh1 b hb.1 hb.2, fun hb => ?_⟩
    refine ⟨hH.1 h hh hb, ?_⟩
    rintro rfl
    rw [A.mem_basicSet_comm, basicSet_one, mem_singleton] at hb
    exact hh1 hb
  have hCK : ∀ g ∈ C, g ∉ K := by
    rintro _ ⟨a, ha, b, hb, hb1, rfl⟩ hg
    exact hb1 (hone b ((K.mul_mem_cancel_left (hkK a ha)).mp hg) hb)
  -- a prime `p` that divides the order of `H`
  have hcard1 : Nat.card H ≠ 1 := fun h0 => hh1 (by
    rw [Subgroup.card_eq_one] at h0
    rwa [h0, Subgroup.mem_bot] at hh)
  obtain ⟨p, hp, hpH⟩ := Nat.exists_prime_and_dvd hcard1
  have := Fact.mk hp
  have hpmem : ∀ z : G, z ^ p = 1 → z ∈ H := fun z hz =>
    mem_of_orderOf_dvd_card ((orderOf_dvd_of_pow_eq_one hz).trans hpH)
  have hpK : (Nat.card K).Coprime p := hcop.coprime_dvd_right hpH
  obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' p
    (hpH.trans (Subgroup.card_subgroup_dvd_card H))
  have hz₀p : z₀ ^ p = 1 := hz₀ ▸ pow_orderOf_eq_one z₀
  have hz₀1 : z₀ ≠ 1 := fun h0 => hp.one_lt.ne (by rw [← hz₀, h0, orderOf_one])
  -- where a basic set in `C` is not a union of cosets of the subgroup of order `p`
  have hE : ∀ w ∈ C, ∀ a ∈ A.basicSet k, ∀ b ∈ H, a * b ∈ A.basicSet w → ∀ z : G, z ^ p = 1 →
      z * (a * b) ∉ A.basicSet w →
      b ^ p = 1 ∧ ¬ p ∣ #{v ∈ A.basicSet w | v ^ p = a ^ p} := by
    intro w hw a ha b hb hab z hz hzab
    have h1 := not_dvd_card_pow_eq hp hab hz hzab
    let E : Set G := {g | ¬ p ∣ #{v ∈ A.basicSet w | v ^ p = g}}
    have hEset : A.IsASet E := A.isASet_card_pow_ne_zero hp (A.isASet_basicSet w)
    have hEle : ∀ g ∈ Subgroup.closure E, ∃ c ∈ K, ∃ d ∈ H, c ^ p * d ^ p = g := by
      have h2 : Subgroup.closure E ≤ (K ⊔ H).map (powMonoidHom p) := by
        rw [Subgroup.closure_le]
        intro g hg
        obtain ⟨v, hv⟩ := card_ne_zero.mp fun h0 => hg (h0 ▸ dvd_zero p)
        obtain ⟨hvw, rfl⟩ := mem_filter.mp hv
        obtain ⟨c, hc, d, hd, -, rfl⟩ := hC w hw hvw
        exact ⟨c * d, Subgroup.mul_mem_sup (hkK c hc) hd, rfl⟩
      intro g hg
      obtain ⟨v, hv, rfl⟩ := h2 hg
      obtain ⟨c, hc, d, hd, rfl⟩ := Subgroup.mem_sup.mp hv
      exact ⟨c, hc, d, hd, (mul_pow c d p).symm⟩
    have hEH : Subgroup.closure E ⊓ H = ⊥ := by
      refine (hH.inf_eq_bot_or_le (A.isASubgroup_closure_of_isASet hEset)).resolve_right
        fun hle => ?_
      have hsurj : Function.Surjective fun x : H => x ^ p := fun x => by
        obtain ⟨c, hc, d, hd, hcd⟩ := hEle x (hle x.2)
        have h3 : c ^ p = 1 := hone _ (K.pow_mem hc p) (by
          rw [← mul_inv_eq_iff_eq_mul.mpr hcd.symm]
          exact H.mul_mem x.2 (H.inv_mem (H.pow_mem hd p)))
        exact ⟨⟨d, hd⟩, Subtype.ext (by simpa [h3] using hcd)⟩
      have h4 := Finite.injective_iff_surjective.mpr hsurj
        (a₁ := ⟨z₀, hpmem z₀ hz₀p⟩) (a₂ := 1) (Subtype.ext (by simpa using hz₀p))
      exact hz₀1 (congrArg Subtype.val h4)
    have hbp : b ^ p = 1 := by
      have h2 : (a * b) ^ p ∈ Subgroup.closure E := Subgroup.subset_closure h1
      have h3 : b ^ (p * Nat.card K) ∈ Subgroup.closure E ⊓ H := by
        refine ⟨?_, H.pow_mem hb _⟩
        have h4 := Subgroup.pow_mem _ h2 (Nat.card K)
        have h5 : a ^ Nat.card K = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard K (hkK a ha))
        rwa [← pow_mul, mul_pow, mul_comm p, pow_mul a, h5, one_pow, one_mul, mul_comm] at h4
      rw [hEH, Subgroup.mem_bot, pow_mul] at h3
      have h6 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3)
        (Subgroup.orderOf_dvd_natCard H (H.pow_mem hb p))
      rw [hcop.gcd_eq_one, Nat.dvd_one] at h6
      exact orderOf_eq_one_iff.mp h6
    refine ⟨hbp, ?_⟩
    rwa [mul_pow, hbp, mul_one] at h1
  -- every basic set in `C` has an element `a * z` with `z` of order `p`, for every `a`
  have hmeet : ∀ w ∈ C, ∀ a ∈ A.basicSet k, ∃ z, z ^ p = 1 ∧ z ≠ 1 ∧ a * z ∈ A.basicSet w := by
    intro w hw a ha
    obtain ⟨u, hu, z, hz, hzu⟩ : ∃ u ∈ A.basicSet w, ∃ z : G, z ^ p = 1 ∧
        z * u ∉ A.basicSet w := by
      by_contra! h0
      have h1 : z₀ ∈ finsetLeftStabilizer (A.basicSet w) ⊓ H :=
        ⟨fun u hu => h0 u hu z₀ hz₀p, hpmem z₀ hz₀p⟩
      have h2 := (hH.inf_eq_bot_or_le (A.isASubgroup_finsetLeftStabilizer (A.basicSet_nonempty w)
        (A.isASet_basicSet w))).resolve_left fun h3 => hz₀1 (by
          rwa [h3, Subgroup.mem_bot] at h1)
      have hw0 := hw
      obtain ⟨c, hc, d, hd, -, hcd⟩ := hw0
      have h3 := h2 (H.inv_mem hd) w (A.mem_basicSet_self w)
      rw [show d⁻¹ * w = c by rw [← hcd, mul_comm c d, inv_mul_cancel_left]] at h3
      exact hCK c (hC w hw h3) (hkK c hc)
    obtain ⟨c, hc, d, hd, -, rfl⟩ := hC w hw hu
    obtain ⟨-, h1⟩ := hE w hw c hc d hd hu z hz hzu
    obtain ⟨σ, hσ⟩ := exists_mulAut_pow hpK
    have h2 : a ^ p ∈ A.basicSet (c ^ p) := by
      rw [← hσ a (hkK a ha), ← hσ c (hkK c hc), A.mulAut_mem_basicSet_iff,
        A.basicSet_eq_of_mem (A.basicSet_mem k) hc]
      exact ha
    have h3 := A.isASet_card_pow_ne_zero hp (A.isASet_basicSet w) _ h1 h2
    obtain ⟨v, hv⟩ := card_ne_zero.mp fun h0 => h3 (h0 ▸ dvd_zero p)
    obtain ⟨hv, hvp⟩ := mem_filter.mp hv
    refine ⟨a⁻¹ * v, by rw [mul_pow, hvp, inv_pow, inv_mul_cancel], fun h0 => ?_, by
      rwa [mul_inv_cancel_left]⟩
    rw [inv_mul_eq_one] at h0
    exact hCK v (hC w hw hv) (h0 ▸ hkK a ha)
  suffices hall : ∀ x ∈ C, ∀ y ∈ C, y ∈ A.basicSet x from
    hall _ ⟨k, A.mem_basicSet_self k, h, hh, hh1, rfl⟩ _ ⟨k', hk', h', hh', hh1', rfl⟩
  intro x hx y hy
  by_contra hxy
  have hdisj : ∀ g ∈ A.basicSet x, g ∉ A.basicSet y := fun g h1 h2 => hxy (by
    rw [← A.basicSet_eq_of_mem (A.basicSet_mem x) h1, A.basicSet_eq_of_mem (A.basicSet_mem y) h2]
    exact A.mem_basicSet_self y)
  let T : Finset (Finset G) := ({g | g ∈ C} : Finset G).image A.basicSet
  let N : G → ℕ := fun g => #{q ∈ A.basicSet k ×ˢ ({b | b ∈ H ∧ b ≠ 1} : Finset G) |
    q.1 * q.2 ∈ A.basicSet y ∧ g * (q.1 * q.2) ∈ A.basicSet x}
  have huniq : ∀ a ∈ K, ∀ b ∈ H, ∀ a' ∈ K, ∀ b' ∈ H, a * b = a' * b' → a = a' ∧ b = b' := by
    intro a ha b hb a' ha' b' hb' e
    have h1 : a'⁻¹ * a = b' * b⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have h2 := hone _ (K.mul_mem (K.inv_mem ha') ha) (h1 ▸ H.mul_mem hb' (H.inv_mem hb))
    have h3 : a = a' := (inv_mul_eq_one.mp h2).symm
    exact ⟨h3, mul_left_cancel (h3 ▸ e)⟩
  have hNconst : ∀ b ∈ H, b ≠ 1 → N b = N z₀ := by
    have hN : ∀ g, N g = #{q ∈ A.basicSet x ×ˢ dual (A.basicSet y) | q.1 * q.2 = g} := by
      intro g
      refine card_bij (fun q _ => (g * (q.1 * q.2), (q.1 * q.2)⁻¹)) ?_ ?_ ?_
      · intro q hq
        obtain ⟨-, h1, h2⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨mem_product.mpr ⟨h2, by simpa using h1⟩, ?_⟩
        exact mul_inv_cancel_right _ _
      · intro q hq q' hq' e
        have h1 := mem_product.mp (mem_filter.mp hq).1
        have h2 := mem_product.mp (mem_filter.mp hq').1
        have h3 := huniq _ (hkK _ h1.1) _ (mem_filter.mp h1.2).2.1 _ (hkK _ h2.1) _
          (mem_filter.mp h2.2).2.1 (inv_injective (Prod.ext_iff.mp e).2)
        exact Prod.ext h3.1 h3.2
      · intro q hq
        obtain ⟨h1, h2⟩ := mem_filter.mp hq
        obtain ⟨h3, h4⟩ := mem_product.mp h1
        have h5 : q.2⁻¹ ∈ A.basicSet y := by simpa using h4
        obtain ⟨a, ha, b, hb, hb1, hab⟩ := hC y hy (mem_coe.mpr h5)
        have h6 : g * (a * b) = q.1 := by rw [hab, ← h2, mul_inv_cancel_right]
        refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, by simp [hb, hb1]⟩, ?_, ?_⟩, ?_⟩
        · exact hab ▸ h5
        · exact h6 ▸ h3
        · exact Prod.ext h6 (by rw [hab, inv_inv])
    intro b hb hb1
    have hm : simpleQuantity F (A.basicSet x) * simpleQuantity F (dual (A.basicSet y)) ∈ A :=
      A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem x))
        (A.simpleQuantity_mem_of_mem_basicSets (A.dual_mem_basicSets _ (A.basicSet_mem y)))
    have h1 := A.mem_iff_coeff_eq_basicSet.mp hm z₀ b (hH.2 z₀ (hpmem z₀ hz₀p) hz₀1 b hb hb1)
    rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff] at h1
    rw [hN, hN]
    exact Nat.cast_injective h1
  have hT : 0 < #T := card_pos.mpr ⟨A.basicSet x, mem_image_of_mem _ (by simpa using hx)⟩
  have key : ∀ J : Subgroup G, J ≤ H → z₀ ∈ J → (∀ a ∈ A.basicSet k, ∀ b ∈ H, b ≠ 1 → b ∉ J →
      ∀ g ∈ J, g * (a * b) ∈ A.basicSet (a * b)) →
      N z₀ * #T * #T = #(A.basicSet k) * #{b | b ∈ J ∧ b ≠ 1} := by
    intro J hJH hzJ hJ
    set Q : Finset G := {b | b ∈ J ∧ b ≠ 1} with hQ
    have hQC : ∀ a ∈ A.basicSet k, ∀ b ∈ Q, a * b ∈ C := fun a ha b hb =>
      ⟨a, ha, b, hJH (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2, rfl⟩
    -- the basic sets in `C` have the same number of elements `a * b` with `b` in `J`
    have hle : ∀ a ∈ A.basicSet k, ∀ w ∈ C, ∀ w' ∈ C,
        #{b ∈ Q | a * b ∈ A.basicSet w} ≤ #{b ∈ Q | a * b ∈ A.basicSet w'} := by
      intro a ha w hw w' hw'
      obtain ⟨z, hz, hz1, hzw⟩ := hmeet w hw a ha
      obtain ⟨z', hz', hz1', hzw'⟩ := hmeet w' hw' a ha
      have ho := orderOf_eq_prime hz hz1
      obtain ⟨σ, hσ, hσz⟩ := exists_mulAut_fix (K := K) (z := z) (z' := z') (ho ▸ hpK)
        (ho.trans (orderOf_eq_prime hz' hz1').symm)
      refine card_le_card_of_injOn σ (fun b hb => ?_) σ.injective.injOn
      obtain ⟨hb, hbw⟩ := mem_filter.mp (mem_coe.mp hb)
      obtain ⟨-, hbJ, hb1⟩ := mem_filter.mp hb
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩)
      · exact Subgroup.zpowers_le.mpr hbJ (IsCyclic.mulAut_mem_zpowers σ b)
      · exact fun h0 => hb1 (σ.injective (h0.trans (map_one σ).symm))
      · rw [← A.basicSet_eq_of_mem (A.basicSet_mem w') hzw', ← hσz]
        nth_rw 1 [← hσ a (hkK a ha)]
        nth_rw 2 [← hσ a (hkK a ha)]
        rw [← map_mul, ← map_mul, A.mulAut_mem_basicSet_iff,
          A.basicSet_eq_of_mem (A.basicSet_mem w) hzw]
        exact hbw
    have hcount : ∀ a ∈ A.basicSet k, ∀ w ∈ C, #{b ∈ Q | a * b ∈ A.basicSet w} * #T = #Q := by
      intro a ha w hw
      rw [card_eq_sum_card_fiberwise (s := Q) (t := T) (f := fun b => A.basicSet (a * b))
        fun b hb => mem_coe.mpr (mem_image_of_mem _ (by simpa using hQC a ha b hb)),
        sum_const_nat (m := #{b ∈ Q | a * b ∈ A.basicSet w}), mul_comm]
      intro B hB
      obtain ⟨w', hw', rfl⟩ := mem_image.mp hB
      have hw' : w' ∈ C := by simpa using hw'
      have h1 : ({b ∈ Q | A.basicSet (a * b) = A.basicSet w'} : Finset G) =
          {b ∈ Q | a * b ∈ A.basicSet w'} := filter_congr fun b _ =>
        ⟨fun h0 => h0 ▸ A.mem_basicSet_self _, fun h0 =>
          A.basicSet_eq_of_mem (A.basicSet_mem w') h0⟩
      rw [h1]
      exact le_antisymm (hle a ha w' hw' w hw) (hle a ha w hw w' hw')
    set c := #{b ∈ Q | k * b ∈ A.basicSet x} with hc
    have hcT : c * #T = #Q := hcount k (A.mem_basicSet_self k) x hx
    have hceq : ∀ a ∈ A.basicSet k, ∀ w ∈ C, #{b ∈ Q | a * b ∈ A.basicSet w} = c :=
      fun a ha w hw => Nat.eq_of_mul_eq_mul_right hT ((hcount a ha w hw).trans hcT.symm)
    have hc0 : 0 < c := by
      obtain ⟨z, hz, hz1, hzx⟩ := hmeet x hx k (A.mem_basicSet_self k)
      refine card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, hz1⟩, hzx⟩⟩
      refine Subgroup.zpowers_le.mpr hzJ (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr ?_)
      exact hz₀ ▸ orderOf_dvd_of_pow_eq_one hz
    -- count the pairs of elements of the basic sets of `x` and `y` with quotient in `J`
    let R : Finset (G × G) := {q ∈ A.basicSet k ×ˢ ({b | b ∈ H ∧ b ≠ 1} : Finset G) |
      q.1 * q.2 ∈ A.basicSet y}
    have h1 : ∑ g ∈ Q, N g = #Q * N z₀ := sum_const_nat fun g hg =>
      hNconst g (hJH (mem_filter.mp hg).2.1) (mem_filter.mp hg).2.2
    have h2 : ∑ g ∈ Q, N g = ∑ q ∈ R, #{g ∈ Q | g * (q.1 * q.2) ∈ A.basicSet x} := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := R)
        fun g q => g * (q.1 * q.2) ∈ A.basicSet x
      simp only [bipartiteAbove, bipartiteBelow] at this
      rw [← this]
      exact sum_congr rfl fun g _ => by rw [filter_filter]
    have h3 : ∀ q ∈ R, #{g ∈ Q | g * (q.1 * q.2) ∈ A.basicSet x} =
        if q.2 ∈ J then c else 0 := by
      rintro ⟨a, b⟩ hq
      obtain ⟨hq, hqy⟩ := mem_filter.mp hq
      obtain ⟨ha, hb⟩ := mem_product.mp hq
      obtain ⟨-, hbH, hb1⟩ := mem_filter.mp hb
      dsimp only at ha hqy hbH hb1 ⊢
      split_ifs with hbJ
      · rw [← hceq a ha x hx]
        refine card_bij (fun g _ => g * b) ?_ (fun g _ g' _ e => mul_right_cancel e) ?_
        · intro g hg
          obtain ⟨hg, hgx⟩ := mem_filter.mp hg
          rw [mul_left_comm] at hgx
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            J.mul_mem (mem_filter.mp hg).2.1 hbJ, fun h0 => ?_⟩, hgx⟩
          rw [h0, mul_one] at hgx
          exact hCK a (hC x hx hgx) (hkK a ha)
        · intro b' hb'
          obtain ⟨hb', hbx⟩ := mem_filter.mp hb'
          refine ⟨b' * b⁻¹, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            J.mul_mem (mem_filter.mp hb').2.1 (J.inv_mem hbJ), fun h0 => ?_⟩, ?_⟩,
            inv_mul_cancel_right _ _⟩
          · rw [mul_inv_eq_one.mp h0] at hbx
            exact hdisj _ hbx hqy
          · rwa [mul_left_comm, inv_mul_cancel_right]
      · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun g hg hgx => ?_)
        have h4 := hJ a ha b hbH hb1 hbJ g (mem_filter.mp hg).2.1
        rw [A.basicSet_eq_of_mem (A.basicSet_mem y) hqy] at h4
        exact hdisj _ hgx h4
    have h4 : #{q ∈ R | q.2 ∈ J} = #(A.basicSet k) * c := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A.basicSet k) fun q hq =>
        (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hq)).1).1).1]
      refine sum_const_nat fun a ha => ?_
      rw [← hceq a ha y hy]
      refine card_bij (fun q _ => q.2) ?_ ?_ ?_
      · rintro ⟨a', b⟩ hq
        obtain ⟨hq₁, rfl⟩ := mem_filter.mp hq
        obtain ⟨hq₂, hbJ⟩ := mem_filter.mp hq₁
        obtain ⟨hq₃, hqy⟩ := mem_filter.mp hq₂
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbJ,
          (mem_filter.mp (mem_product.mp hq₃).2).2.2⟩, hqy⟩
      · rintro ⟨a₁, b₁⟩ hq₁ ⟨a₂, b₂⟩ hq₂ e
        exact Prod.ext ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm) e
      · intro b hb
        obtain ⟨hb, hby⟩ := mem_filter.mp hb
        obtain ⟨-, hbJ, hb1⟩ := mem_filter.mp hb
        exact ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨ha, mem_filter.mpr ⟨mem_univ _, hJH hbJ, hb1⟩⟩, hby⟩, hbJ⟩, rfl⟩, rfl⟩
    rw [h2, sum_congr rfl h3, ← sum_filter, sum_const, h4, smul_eq_mul, ← hcT] at h1
    have h5 : #(A.basicSet k) * c = N z₀ * #T := Nat.eq_of_mul_eq_mul_right hc0 (by
      rw [h1]; ring)
    rw [← h5, ← hcT, mul_assoc]
  have hzH : Subgroup.zpowers z₀ ≤ H := Subgroup.zpowers_le.mpr (hpmem z₀ hz₀p)
  have h1 := key H le_rfl (hpmem z₀ hz₀p) fun a _ b hb _ hb' => absurd hb hb'
  have h2 := key (Subgroup.zpowers z₀) hzH (Subgroup.mem_zpowers z₀) (by
    intro a ha b hb hb1 hbz g hg
    by_contra h0
    refine hbz (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (hz₀ ▸ orderOf_dvd_of_pow_eq_one ?_))
    exact (hE _ ⟨a, ha, b, hb, hb1, rfl⟩ a ha b hb (A.mem_basicSet_self _) g
      (orderOf_dvd_iff_pow_eq_one.mp (hz₀ ▸ orderOf_dvd_of_mem_zpowers hg)) h0).1)
  have hcard : ∀ J : Subgroup G, #{b | b ∈ J ∧ b ≠ 1} + 1 = Nat.card J := by
    intro J
    have h3 : ({b | b ∈ J ∧ b ≠ 1} : Finset G) = ({b | b ∈ J} : Finset G).erase 1 := by
      ext b; simp [and_comm]
    rw [h3, card_erase_add_one (by simp [J.one_mem]), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have h3 := Nat.eq_of_mul_eq_mul_left (card_pos.mpr (A.basicSet_nonempty k)) (h1.symm.trans h2)
  apply hcomp
  rw [← hcard H, h3, hcard, Nat.card_zpowers, hz₀]
  exact hp

end Algebra.SchurRing
