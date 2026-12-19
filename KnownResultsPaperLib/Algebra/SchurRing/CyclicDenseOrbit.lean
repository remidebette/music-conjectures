module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicWedge

/-!
# Dense Schur rings over a cyclic group: the classification

**A Schur ring over a finite cyclic group for which every subgroup is a union of basic sets is the
orbit ring of a group of automorphisms, or a wedge product**
(`Algebra.SchurRing.isOrbit_or_isWedgeProduct_of_isDense`). It is an orbit ring when the basic set
of a generator is free (`Algebra.SchurRing.isOrbit_of_isFreeAt`).

The proof shows that every basic set is an orbit of the automorphisms that keep the basic set of the
generator (`Algebra.SchurRing.Governs`), by going from an element `x` to `x ^ p`.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Lemma 3.5 and Theorem 3.6, pp. 283–284. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- The basic set of `x` *governs* that of `y`: the latter is the orbit of `y` under the
automorphisms that keep the former. -/
def Governs (A : SchurRing F G) (x y : G) : Prop :=
  (∀ σ : MulAut G, σ x ∈ A.basicSet x → σ y ∈ A.basicSet y) ∧
    ∀ w ∈ A.basicSet y, ∃ σ : MulAut G, σ x ∈ A.basicSet x ∧ σ y = w

variable [CharZero F] [Finite G] [IsCyclic G]

omit [CharZero F] [Finite G] [IsCyclic G] in
theorem Governs.trans {A : SchurRing F G} {x x' y : G} (h : A.Governs x x') (h' : A.Governs x' y)
    (hy : y ∈ Subgroup.zpowers x') : A.Governs x y := by
  refine ⟨fun σ hσ => h'.1 σ (h.1 σ hσ), fun w hw => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := h'.2 w hw
  obtain ⟨σ, hσ, e⟩ := h.2 _ hτ
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact ⟨σ, hσ, by rw [map_zpow, map_zpow, e]⟩

/-- The basic set of `x * y` governs that of `x`, for coprime orders. -/
theorem governs_of_coprime {A : SchurRing F G} (hA : A.IsDense) {x y : G}
    (h : (orderOf x).Coprime (orderOf y)) : A.Governs (x * y) x := by
  refine ⟨fun σ hσ => A.mulAut_mem_basicSet_of_coprime hA h hσ, fun w hw => ?_⟩
  have h1 : A.IsASet ((A.basicSet (x * y) : Set G) * (Subgroup.zpowers y : Set G)) :=
    A.isASet_mul_set (A.isASet_basicSet _) (hA (Subgroup.zpowers y))
  obtain ⟨a, ha, c, hc, hac⟩ := h1 x ⟨x * y, A.mem_basicSet_self _, y⁻¹,
    Subgroup.inv_mem _ (Subgroup.mem_zpowers y), mul_inv_cancel_right x y⟩ hw
  obtain ⟨σ, rfl, -⟩ := A.exists_mulAut_of_mem_basicSet ha (A.orderOf_eq_of_mem_basicSet hA ha).symm
  refine ⟨σ, ha, ?_⟩
  refine Subgroup.eq_of_mul_eq_mul_of_coprime (c := σ y) (c' := c⁻¹) h
    (IsCyclic.mulAut_mem_zpowers σ x)
    (hA (Subgroup.zpowers x) x (Subgroup.mem_zpowers x) hw) (IsCyclic.mulAut_mem_zpowers σ y)
    (Subgroup.inv_mem _ hc) ?_
  rw [← map_mul, eq_mul_inv_iff_mul_eq]
  exact hac

/-- The basic set of `x` governs that of `y` when the order of `y` has no common prime factor with
its quotient in the order of `x`. -/
theorem governs_of_not_dvd {A : SchurRing F G} (hA : A.IsDense) {x y : G}
    (hy : orderOf y ∣ orderOf x)
    (h : ∀ q : ℕ, q.Prime → q ∣ orderOf y → ¬ q ∣ orderOf x / orderOf y) : A.Governs x y := by
  obtain ⟨k, τ, hk, hτ⟩ := exists_mul_eq_mulAut hy h
  have h1 := governs_of_coprime hA hk
  rw [hτ] at h1
  have h2 : ∀ σ : MulAut G, σ (τ x) ∈ A.basicSet (τ x) ↔ σ x ∈ A.basicSet x := fun σ => by
    rw [mulAut_comm_apply, A.mulAut_mem_basicSet_iff]
  refine ⟨fun σ hσ => h1.1 σ ((h2 σ).mpr hσ), fun w hw => ?_⟩
  obtain ⟨σ, hσ, e⟩ := h1.2 w hw
  exact ⟨σ, (h2 σ).mp hσ, e⟩

/-- A factor of `x` has a free basic set if that of `x` is free and the cofactor has only smaller
prime factors. -/
theorem IsFreeAt.of_mul {A : SchurRing F G} (hA : A.IsDense) {a b : G}
    (hcop : (orderOf a).Coprime (orderOf b)) (hfree : A.IsFreeAt (a * b))
    (hlt : ∀ q : ℕ, q.Prime → q ∣ orderOf a → ∀ s : ℕ, s.Prime → s ∣ orderOf b → s < q) :
    A.IsFreeAt a := by
  intro q hq hqa hper
  refine hfree q hq ?_ (hper.mul_coprime hA hq hcop (hper.sq_dvd hA hq (orderOf_pos a).ne' hqa)
    (ZMod.coprime_totient_of_lt hq (orderOf_pos b).ne' (hlt q hq hqa)))
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime hcop]
  exact hqa.mul_right _

/-- If `σ` keeps the basic sets of `u` and of the products of elements of the basic sets of `u` and
`z`, and that of `u` is free, then `σ` keeps the character sum of `z`. -/
theorem charSum_mulAut_eq {A : SchurRing F G} (hA : A.IsDense) {χ : G →* ℂ}
    (hχ : Function.Injective χ) {u z : G} (hu : A.IsFreeAt u) {σ : MulAut G}
    (hσu : σ u ∈ A.basicSet u)
    (h : ∀ a ∈ A.basicSet u, ∀ b ∈ A.basicSet z, σ (a * b) ∈ A.basicSet (a * b)) :
    A.charSum χ (σ z) = A.charSum χ z := by
  have key : ∀ g : G, σ g ∈ A.basicSet g → A.charSum χ (σ g) = A.charSum χ g := fun g hg => by
    rw [charSum, charSum, A.basicSet_eq_of_mem (A.basicSet_mem g) hg]
  have h1 := A.charSum_mul_eq (χ := χ) (ψ := χ.comp (σ : G →* G)) (x := u) (y := z)
    fun a ha b hb => by rw [← charSum_mulAut, key _ (h a ha b hb)]
  rw [← charSum_mulAut, ← charSum_mulAut, key u hσu] at h1
  exact (mul_left_cancel₀ (hu.charSum_ne_zero hA hχ) h1).symm

/-- An automorphism fixes the elements of order 2. -/
theorem mulAut_apply_of_orderOf_eq_two (σ : MulAut G) {g : G} (hg : orderOf g = 2) : σ g = g := by
  have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (IsCyclic.mulAut_mem_zpowers σ g)
  rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [zpow_mul, zpow_ofNat, hg2, one_zpow] at hi
    have h1 : g = 1 := σ.injective (by rw [← hi, map_one])
    rw [h1, orderOf_one] at hg
    exact absurd hg (by decide)
  · rw [zpow_add, zpow_mul, zpow_ofNat, hg2, one_zpow, one_mul, zpow_one] at hi
    exact hi.symm

/-- **An automorphism that keeps a free basic set keeps that of the `p`-th power**, when `p ^ 2`
divides the order. -/
theorem IsFreeAt.mulAut_pow_mem {A : SchurRing F G} (hA : A.IsDense) {p : ℕ} (hp : p.Prime) {x : G}
    (hp2 : p * p ∣ orderOf x) (hfree : A.IsFreeAt x) {σ : MulAut G} (hσ : σ x ∈ A.basicSet x) :
    σ (x ^ p) ∈ A.basicSet (x ^ p) := by
  classical
  obtain ⟨χ, hχ⟩ := IsCyclic.exists_injective_complex G
  have hn := (orderOf_pos x).ne'
  have hpx : p ∣ orderOf x := (dvd_mul_right p p).trans hp2
  obtain ⟨m, r, l, ho, hm, hl⟩ := exists_split_at_prime p hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [ho, zero_mul, zero_mul])
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => hn (by rw [ho, h, mul_zero])
  have hpm : ¬ p ∣ m := fun h => (hm p hp h).false
  have hpl : ¬ p ∣ l := fun h => (hl p hp h).false
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hmp : m.Coprime (p ^ r) := ((hp.coprime_iff_not_dvd.mpr hpm).pow_left r).symm
  have hr : r ≠ 0 := by
    rintro rfl
    rw [ho, pow_zero, mul_one] at hpx
    exact (hp.dvd_mul.mp hpx).elim hpm hpl
  have hqpr : ∀ q : ℕ, q.Prime → q ∣ p ^ r → q = p := fun q hq h =>
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  have hmpl : (m * p ^ r).Coprime l := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    rcases hq.dvd_mul.mp h1 with h | h
    · exact ((hm q hq h).trans (hl q hq h2)).false
    · exact hpl (hqpr q hq h ▸ h2)
  obtain ⟨x₁, x₂, hx₁, hx₂, hx⟩ := exists_mul_of_orderOf_eq_mul ho hmpl
  obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_orderOf_eq_mul hx₁ hmp
  have hcop₁ : (orderOf x₁).Coprime (orderOf x₂) := by rwa [hx₁, hx₂]
  have hcopu : (orderOf u).Coprime (orderOf v) := by rwa [hu, hv]
  have hfree₁ : A.IsFreeAt x₁ := by
    refine IsFreeAt.of_mul hA hcop₁ (hx ▸ hfree) fun q hq hq1 s hs hs2 => ?_
    rw [hx₁] at hq1
    rw [hx₂] at hs2
    rcases hq.dvd_mul.mp hq1 with h | h
    · exact (hl s hs hs2).trans (hm q hq h)
    · exact hqpr q hq h ▸ hl s hs hs2
  have hfreeu : A.IsFreeAt u := by
    refine IsFreeAt.of_mul hA hcopu (huv ▸ hfree₁) fun q hq hq1 s hs hs2 => ?_
    rw [hqpr s hs (hv ▸ hs2)]
    exact hm q hq (hu ▸ hq1)
  have hσ₁ : σ x₁ ∈ A.basicSet x₁ := (governs_of_coprime hA hcop₁).1 σ (hx ▸ hσ)
  have hσu : σ u ∈ A.basicSet u := (governs_of_coprime hA hcopu).1 σ (huv ▸ hσ₁)
  -- `z` is `x₁` to the product of the primes larger than `p` whose square divides the order
  let s : Finset ℕ := {q ∈ m.primeFactors | q * q ∣ m}
  let e := ∏ q ∈ s, q
  have hs : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hee : e * e ∣ m := prod_primes_mul_self_dvd fun q hq => ⟨hs q hq, (mem_filter.mp hq).2⟩
  have he0 : e ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
  have hem : e ∣ m := (dvd_mul_right e e).trans hee
  have hpe : ¬ p ∣ e := fun h => hpm (h.trans hem)
  have hqe : ∀ q : ℕ, q.Prime → q * q ∣ m → q ∣ e := fun q hq h =>
    (prime_dvd_prod_primes hs hq).mpr (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_right q q).trans h, hm0⟩, h⟩)
  have he₁ : e ∣ orderOf x₁ := hx₁ ▸ hem.mul_right _
  have hz : A.IsFreeAt (x₁ ^ e) := hfree₁.pow_of_dvd hA e he₁ fun q hq h =>
    ⟨(hp.two_le.trans_lt (hm q hq (h.trans hem))).ne',
      h.trans (Nat.dvd_div_of_mul_dvd (hx₁ ▸ hee.mul_right _))⟩
  have hoz : orderOf (x₁ ^ e) * e = m * p ^ r := by
    rw [orderOf_pow_of_dvd he0 he₁, hx₁, Nat.div_mul_cancel (hx₁ ▸ he₁)]
  have hoz0 := orderOf_pos (x₁ ^ e)
  -- step 1: `σ` keeps the basic set of `z`
  have hσz : σ (x₁ ^ e) ∈ A.basicSet (x₁ ^ e) := by
    refine hz.mem_of_charSum_eq hA hχ (charSum_mulAut_eq hA hχ hfreeu hσu fun a ha b hb => ?_)
    have hoa := A.orderOf_eq_of_mem_basicSet hA ha
    have hob := A.orderOf_eq_of_mem_basicSet hA hb
    have ha1 : orderOf a ∣ orderOf x₁ := by rw [hoa, hu, hx₁]; exact dvd_mul_right _ _
    have hb1 : orderOf b ∣ orderOf x₁ := hob ▸ orderOf_pow_dvd e
    refine (governs_of_not_dvd hA ((Commute.all a b).orderOf_mul_dvd_lcm.trans
      (Nat.lcm_dvd ha1 hb1)) fun q hq hqo => not_dvd_div_orderOf_mul ha1 hb1
        (fun q hq hq2 => ?_) hq hqo).1 σ hσ₁
    rw [hoa, hob, hu, hx₁, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0), ← hoz,
      Nat.mul_div_cancel_left _ hoz0]
    by_cases hqp : q = p
    · exact Or.inl ⟨hqp ▸ dvd_pow_self p hr, hqp ▸ hpe⟩
    · have h1 : q.Coprime (p ^ r) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right r
      exact Or.inr (Or.inl ⟨fun h => hqp (hqpr q hq h),
        hqe q hq ((h1.mul_left h1).dvd_of_dvd_mul_right (hx₁ ▸ hq2))⟩)
  -- step 2: `σ` keeps the character sum of `x ^ p`
  have hsum : A.charSum χ (σ (x ^ p)) = A.charSum χ (x ^ p) := by
    refine charSum_mulAut_eq hA hχ hz hσz fun a ha b hb => ?_
    have hoa := A.orderOf_eq_of_mem_basicSet hA ha
    have hob := A.orderOf_eq_of_mem_basicSet hA hb
    have hzx : orderOf (x₁ ^ e) ∣ orderOf x :=
      (orderOf_pow_dvd e).trans (by rw [hx₁, ho]; exact dvd_mul_right _ _)
    have ha1 : orderOf a ∣ orderOf x := hoa ▸ hzx
    have hb1 : orderOf b ∣ orderOf x := hob ▸ orderOf_pow_dvd p
    refine (governs_of_not_dvd hA ((Commute.all a b).orderOf_mul_dvd_lcm.trans
      (Nat.lcm_dvd ha1 hb1)) fun q hq hqo => not_dvd_div_orderOf_mul ha1 hb1
        (fun q hq hq2 => ?_) hq hqo).1 σ hσ
    have h1 : orderOf x / orderOf (x₁ ^ e) = e * l := by
      rw [ho, ← hoz, mul_assoc, Nat.mul_div_cancel_left _ hoz0]
    have h2 : orderOf x / orderOf (x ^ p) = p := by
      rw [orderOf_pow_of_dvd hp.ne_zero hpx, Nat.div_div_self hpx hn]
    rw [hoa, hob, h1, h2]
    by_cases hqp : q = p
    · exact Or.inr (Or.inl ⟨fun h => (hp.dvd_mul.mp (hqp ▸ h)).elim hpe hpl, hqp ▸ dvd_rfl⟩)
    · refine Or.inl ⟨?_, fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)⟩
      by_cases hql : q ∣ l
      · exact hql.mul_left e
      · have h3 : q.Coprime (p ^ r) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right r
        have h4 := hq.coprime_iff_not_dvd.mpr hql
        exact (hqe q hq ((h3.mul_left h3).dvd_of_dvd_mul_right
          ((h4.mul_left h4).dvd_of_dvd_mul_right (ho ▸ hq2)))).mul_right l
  by_cases hfp : A.IsFreeAt (x ^ p)
  · exact hfp.mem_of_charSum_eq hA hχ hsum
  -- the exception: `p = 2` and the order of `x` is `8 * k` with `k` odd
  simp only [IsFreeAt, not_forall, not_not] at hfp
  obtain ⟨q, hq, hqo, hper⟩ := hfp
  have hexc : ¬ (q = p → p = 2 → 8 ∣ orderOf x → 16 ∣ orderOf x) := fun h =>
    hfree.not_isPeriodicAt_pow hA hp hp2 hq hqo h hper
  simp only [Classical.not_imp] at hexc
  obtain ⟨rfl, rfl, ⟨k, hk⟩, h16⟩ := hexc
  have hk2 : ¬ 2 ∣ k := fun ⟨c, hc⟩ => h16 ⟨c, by rw [hk, hc]; ring⟩
  have ho2 : orderOf (x ^ 2) = 4 * k := by
    rw [orderOf_pow_of_dvd two_ne_zero hpx, hk]
    omega
  have h4k : Nat.Coprime 4 k :=
    Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).mpr hk2)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_of_orderOf_eq_mul ho2 h4k
  have hbx : A.Governs x b := by
    refine governs_of_not_dvd hA (by rw [hb, hk]; exact dvd_mul_left _ _) fun q hq h1 h2 => ?_
    have hk0 : 0 < k := hb ▸ orderOf_pos b
    rw [hb, hk, Nat.mul_div_cancel _ hk0] at h2
    exact hk2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h2)) ▸ hb ▸ h1)
  have hbw : A.Governs (x ^ 2) b := by
    have h := governs_of_coprime hA (x := b) (y := a) (by rw [ha, hb]; exact h4k.symm)
    rwa [mul_comm, hab] at h
  obtain ⟨τ, hτ, hτb⟩ := hbw.2 _ (hbx.1 σ hσ)
  have ha2 : orderOf (a ^ 2) = 2 := by rw [orderOf_pow_of_dvd two_ne_zero (by rw [ha]; decide), ha]
  have hone : (σ a * (τ a)⁻¹) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, ← map_pow, ← map_pow, mulAut_apply_of_orderOf_eq_two σ ha2,
      mulAut_apply_of_orderOf_eq_two τ ha2, mul_inv_cancel]
  have h1 := hper.mul_mem hA hτ hone
  rwa [← hab, map_mul, ← mul_assoc, inv_mul_cancel_right, hτb, ← map_mul, hab] at h1

/-- A free basic set governs that of the `p`-th power, when `p ^ 2` divides the order. -/
theorem IsFreeAt.governs_pow {A : SchurRing F G} (hA : A.IsDense) {p : ℕ} (hp : p.Prime) {x : G}
    (hp2 : p * p ∣ orderOf x) (hfree : A.IsFreeAt x) : A.Governs x (x ^ p) := by
  refine ⟨fun σ hσ => hfree.mulAut_pow_mem hA hp hp2 hσ, fun w hw => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_pow_eq_of_mem_basicSet_pow hp hp2
    (hfree p hp ((dvd_mul_right p p).trans hp2)) hw
  obtain ⟨σ, rfl, -⟩ := A.exists_mulAut_of_mem_basicSet hy (A.orderOf_eq_of_mem_basicSet hA hy).symm
  exact ⟨σ, hy, map_pow σ x p⟩

/-- Multiplying by an element of order 2 keeps the relation of governing. -/
theorem Governs.mul_of_orderOf_eq_two {A : SchurRing F G} (hA : A.IsDense) {x g b : G}
    (hg : orderOf g = 2) (h : A.Governs x b) : A.Governs x (g * b) := by
  have hg1 : A.basicSet g = {g} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨A.mem_basicSet_self g, fun y hy => ?_⟩
    obtain ⟨σ, rfl, -⟩ := A.exists_mulAut_of_mem_basicSet hy
      (A.orderOf_eq_of_mem_basicSet hA hy).symm
    exact mulAut_apply_of_orderOf_eq_two σ hg
  have hmem : ∀ w, g * w ∈ A.basicSet (g * b) ↔ w ∈ A.basicSet b := fun w => by
    rw [A.basicSet_mul_left_of_singleton (hg1 ▸ A.basicSet_mem g) b]
    exact mem_map' (Equiv.mulLeft g).toEmbedding
  refine ⟨fun σ hσ => ?_, fun w hw => ?_⟩
  · rw [map_mul, mulAut_apply_of_orderOf_eq_two σ hg, hmem]
    exact h.1 σ hσ
  · obtain ⟨σ, hσ, e⟩ := h.2 (g⁻¹ * w) ((hmem _).mp (by rwa [mul_inv_cancel_left]))
    exact ⟨σ, hσ, by rw [map_mul, mulAut_apply_of_orderOf_eq_two σ hg, e, mul_inv_cancel_left]⟩

/-- **A free basic set governs those of the powers of its elements.** -/
theorem IsFreeAt.governs {A : SchurRing F G} (hA : A.IsDense) (n : ℕ) : ∀ {x : G},
    orderOf x = n → A.IsFreeAt x → ∀ {y : G}, orderOf y ∣ orderOf x → A.Governs x y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxn hfree y hy
    have hn := (orderOf_pos x).ne'
    -- a prime that divides both the order of `y` and its quotient allows a step to `x ^ p`
    have step : ∀ p : ℕ, p.Prime → p ∣ orderOf y → p ∣ orderOf x / orderOf y →
        p * p ∣ orderOf x ∧ orderOf y ∣ orderOf (x ^ p) ∧ (A.IsFreeAt (x ^ p) → A.Governs x y) := by
      intro p hp h1 h2
      have hp2 : p * p ∣ orderOf x := by
        rw [← Nat.div_mul_cancel hy]
        exact mul_dvd_mul h2 h1
      have hpx := (dvd_mul_right p p).trans hp2
      have ho : orderOf (x ^ p) = orderOf x / p := orderOf_pow_of_dvd hp.ne_zero hpx
      have hyp : orderOf y ∣ orderOf (x ^ p) := by
        rw [ho, Nat.dvd_div_iff_mul_dvd hpx, mul_comm, ← Nat.dvd_div_iff_mul_dvd hy]
        exact h2
      refine ⟨hp2, hyp, fun hf => (hfree.governs_pow hA hp hp2).trans
        (ih (orderOf (x ^ p)) ?_ rfl hf hyp) (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr hyp)⟩
      rw [ho, ← hxn]
      exact Nat.div_lt_self (orderOf_pos x) hp.one_lt
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ orderOf y ∧ p ∣ orderOf x / orderOf y
    · obtain ⟨p, hp, hp2, h1, h2⟩ := hodd
      obtain ⟨hpp, -, h3⟩ := step p hp h1 h2
      exact h3 (hfree.pow_prime hA hp hpp fun h => absurd h hp2)
    by_cases h2 : 2 ∣ orderOf y ∧ 2 ∣ orderOf x / orderOf y
    swap
    · refine governs_of_not_dvd hA hy fun q hq h3 h4 => ?_
      by_cases hq2 : q = 2
      · exact h2 ⟨hq2 ▸ h3, hq2 ▸ h4⟩
      · exact hodd ⟨q, hq, hq2, h3, h4⟩
    obtain ⟨hpp, hyp, h3⟩ := step 2 Nat.prime_two h2.1 h2.2
    by_cases hexc : 8 ∣ orderOf x → 16 ∣ orderOf x
    · exact h3 (hfree.pow_prime hA Nat.prime_two hpp fun _ => hexc)
    -- the order of `x` is `8 * k` with `k` odd
    simp only [Classical.not_imp] at hexc
    obtain ⟨⟨k, hk⟩, h16⟩ := hexc
    have hk2 : ¬ 2 ∣ k := fun ⟨c, hc⟩ => h16 ⟨c, by rw [hk, hc]; ring⟩
    have hpx : 2 ∣ orderOf x := (dvd_mul_right 2 2).trans hpp
    have ho2 : orderOf (x ^ 2) = 4 * k := by
      rw [orderOf_pow_of_dvd two_ne_zero hpx, hk]
      omega
    obtain ⟨c, hc⟩ := hyp
    have hy0 := orderOf_pos y
    have hxy : orderOf x / orderOf y = 2 * c := by
      have h4 : orderOf x = orderOf y * (2 * c) := by
        rw [hk, show 8 * k = 2 * (4 * k) by ring, ← ho2, hc]
        ring
      rw [h4, Nat.mul_div_cancel_left _ hy0]
    by_cases hc2 : 2 ∣ c
    · -- the order of `y` is twice an odd number
      obtain ⟨d, hd⟩ := h2.1
      obtain ⟨c', rfl⟩ := hc2
      have hd2 : ¬ 2 ∣ d := by
        rintro ⟨d', rfl⟩
        refine hk2 ⟨d' * c', ?_⟩
        rw [ho2, hd] at hc
        linarith
      obtain ⟨g, b, hg, hb, rfl⟩ := exists_mul_of_orderOf_eq_mul hd
        (Nat.prime_two.coprime_iff_not_dvd.mpr hd2)
      refine Governs.mul_of_orderOf_eq_two hA hg ?_
      have hbx : orderOf b ∣ orderOf x := (hb ▸ hd ▸ dvd_mul_left d 2 : orderOf b ∣ _).trans hy
      refine governs_of_not_dvd hA hbx fun q hq h4 h5 => ?_
      have hq2 : q ≠ 2 := fun h => hd2 (h ▸ hb ▸ h4)
      refine hodd ⟨q, hq, hq2, h4.trans (hb ▸ hd ▸ dvd_mul_left d 2), ?_⟩
      have h6 : orderOf x / orderOf b = 2 * (orderOf x / orderOf (g * b)) := by
        refine Nat.div_eq_of_eq_mul_left (orderOf_pos b) ?_
        rw [hb, mul_right_comm, ← hd, Nat.mul_div_cancel' hy]
      rw [h6] at h5
      exact (hq.dvd_mul.mp h5).resolve_left fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · -- the order of `y` is 4 times an odd number
      refine (hfree.governs_pow hA Nat.prime_two hpp).trans (governs_of_not_dvd hA
        (Dvd.intro c hc.symm) fun q hq h4 h5 => ?_)
        (IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (Dvd.intro c hc.symm))
      rw [hc, Nat.mul_div_cancel_left _ hy0] at h5
      by_cases hq2 : q = 2
      · exact hc2 (hq2 ▸ h5)
      · exact hodd ⟨q, hq, hq2, h4, hxy ▸ h5.mul_left 2⟩

/-- **A dense Schur ring over a finite cyclic group is an orbit ring if the basic set of a generator
is free.** -/
theorem isOrbit_of_isFreeAt {A : SchurRing F G} (hA : A.IsDense) {x : G}
    (hx : ∀ y : G, y ∈ Subgroup.zpowers x) (hfree : A.IsFreeAt x) : A.IsOrbit := by
  have : Finite (MulAut G) := Finite.of_injective (fun σ : MulAut G => (σ : G → G))
    DFunLike.coe_injective
  have h : ∀ y, A.Governs x y := fun y =>
    hfree.governs hA _ rfl (orderOf_dvd_of_mem_zpowers (hx y))
  refine ⟨A.stabilizer, inferInstance, ext_basicSet fun g => Finset.ext fun w => ?_⟩
  rw [mem_orbit_basicSet_iff]
  refine ⟨fun hw => ?_, fun ⟨σ, hσ, e⟩ => e ▸ hσ g⟩
  obtain ⟨σ, hσ, e⟩ := (h g).2 w hw
  exact ⟨σ, fun y => (h y).1 σ hσ, e⟩

/-- **Leung and Man's theorem on dense Schur rings**: a Schur ring over a finite cyclic group for
which every subgroup is a union of basic sets is the orbit ring of a group of automorphisms, or a
wedge product. -/
theorem isOrbit_or_isWedgeProduct_of_isDense {A : SchurRing F G} (hA : A.IsDense) :
    A.IsOrbit ∨ A.IsWedgeProduct := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  by_cases h : A.IsFreeAt x
  · exact Or.inl (isOrbit_of_isFreeAt hA hx h)
  · exact Or.inr (isWedgeProduct_of_not_isFreeAt hA hx h)

end Algebra.SchurRing
