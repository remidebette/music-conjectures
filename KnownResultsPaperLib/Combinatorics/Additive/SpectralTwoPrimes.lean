module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowerMulPrime
public import KnownResults.Combinatorics.Additive.TwoPrimeWeightGood
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower

/-!
# Fuglede's conjecture on the pulse cycles whose length has at most two prime factors

For a number `n` with at most two different prime factors, a nonempty rhythm of a cycle of `n`
pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_of_card_primeFactors_le_two`).

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1: Corollary 1.4 p. 3, from Theorem 1.2 p. 2, with proofs in sections 2 to 7.
Their theorem is on tilings by a positive-definite weight; here it is used, and proved, for the
weights that a spectrum gives.

**The proof.** The files `KnownResults/Combinatorics/Additive/TwoPrimeWeight*.lean` prove the
theorem on tables of numbers (`TwoPrime.IsWeight.good`). This file goes from the cycle to the tables and back.

1. The sum of the characters of order `p^i q^j` at a difference is a product of two kernels
   (`sum_gcdStratum_eq_ker_mul_ker`). So `Φ_{p^i q^j}` divides the mask of `A` exactly when `Div`
   holds for the points of `A` (`div_points_iff`).
2. For `B` a spectrum of `A`, let `f i j` be the number of ordered pairs of `B` with a difference
   of order `p^i q^j`, divided by `|B| φ(p^i q^j)`. This is a weight for `A`
   (`isWeight_of_isSpectralPair`): its transform is a sum of squares, as the kernels are symmetric
   in the order and the point (`ram_mul_ram_self`).
3. Then `A` satisfies the conditions (T1) and (T2) of Coven and Meyerowitz
   (`satisfiesT1_and_satisfiesT2_of_isSpectralPair`), so it tiles: E. M. Coven, A. Meyerowitz,
   *Tiling the integers with translates of one finite set*, J. Algebra 212 (1999), Thm A p. 2 of
   arXiv:math/9802122, through PaperLib (AI-written, agent-reviewed).

Tiling gives spectral as for every cycle whose length has at most two prime factors
(`SpectralCanons.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial TwoPrime

namespace TwoPrime

/-! ### The kernels -/

theorem ram_self_pos {p : ℕ} (hp : 1 < p) (i : ℕ) : 0 < ram p i i := by
  cases i with
  | zero => simp
  | succ i =>
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    simpa [ram_succ] using pow_lt_pow_right₀ hp' (Nat.lt_succ_self i)

/-- The mean of the characters of one order at a point is symmetric in the order and the point. -/
theorem ram_mul_ram_self {p n a c : ℕ} (ha : a ≤ n) :
    ram p (n - c) a * ram p (n - a) (n - a) = ram p (n - a) c * ram p (n - c) (n - c) := by
  rcases lt_trichotomy (a + c + 1) n with h | h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n - c ≠ 0 by lia)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (show n - a ≠ 0 by lia)
    rw [hm, hm', Nat.succ_eq_add_one, Nat.succ_eq_add_one, ram_succ p m a, ram_succ p m' c,
      ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]
    ring
  · rw [show n - c = a + 1 by lia, show n - a = c + 1 by lia]
    simp only [ram_succ, le_refl, Nat.le_succ, ite_true, Nat.not_succ_le_self, ite_false]
    ring
  · rw [ram_of_le (a := a) (d := n - c) (by lia) le_rfl,
      ram_of_le (a := c) (d := n - a) (by lia) le_rfl]
    ring

end TwoPrime

section Transport

variable {p q K H : ℕ} [NeZero (p ^ K * q ^ H)]

omit [NeZero (p ^ K * q ^ H)] in
theorem ramanujanSum_eq_int (m r : ℕ) :
    PaperLib.Nat.ramanujanSum m r = intRamanujanSum m (r : ℤ) := by
  rw [PaperLib.Nat.ramanujanSum_def, intRamanujanSum_def, Int.gcd_natCast_natCast, Nat.gcd_comm]

theorem ramanujanSum_eq_ker (hp : p.Prime) {n i : ℕ} [NeZero n] (hi : p ^ i ∣ n) (z a : ZMod n) :
    (PaperLib.Nat.ramanujanSum (p ^ i) (z - a).val : ℝ) = ker p i z.val a.val := by
  cases i with
  | zero => simp
  | succ i =>
    have h1 : p ^ (i + 1) ∣ (z - a).val ↔ z.val ≡ a.val [MOD p ^ (i + 1)] := dvd_val_sub_iff hi z a
    have h2 : p ^ i ∣ (z - a).val ↔ z.val ≡ a.val [MOD p ^ i] :=
      dvd_val_sub_iff ((pow_dvd_pow p (Nat.le_succ i)).trans hi) z a
    rw [ramanujanSum_eq_int, intRamanujanSum_prime_pow_ite_dvd hp (Nat.le_add_left 1 i),
      Nat.add_sub_cancel, ker_succ, Nat.totient_prime_pow_succ hp]
    simp only [← Nat.cast_pow, Int.natCast_dvd_natCast, h1, h2]
    by_cases h3 : z.val ≡ a.val [MOD p ^ (i + 1)]
    · simp only [h3, h3.of_dvd (pow_dvd_pow p (Nat.le_succ i)), ite_true]
      push_cast [Nat.cast_sub hp.one_le]
      ring
    · by_cases h4 : z.val ≡ a.val [MOD p ^ i] <;> simp [h3, h4]

omit [NeZero (p ^ K * q ^ H)] in
theorem order_eq (hp : 0 < p) (hq : 0 < q) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ H) :
    p ^ K * q ^ H / (p ^ (K - i) * q ^ (H - j)) = p ^ i * q ^ j := by
  refine Nat.div_eq_of_eq_mul_left (Nat.mul_pos (pow_pos hp _) (pow_pos hq _)) ?_
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj]

omit [NeZero (p ^ K * q ^ H)] in
theorem cofactor_dvd (i j : ℕ) : p ^ (K - i) * q ^ (H - j) ∣ p ^ K * q ^ H :=
  Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le K i)) (pow_dvd_pow q (Nat.sub_le H j))

/-- The sum of the characters of order `p ^ i * q ^ j` at a difference. -/
theorem sum_gcdStratum_eq_ker_mul_ker (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i j : ℕ}
    (hi : i ≤ K) (hj : j ≤ H) (z a : ZMod (p ^ K * q ^ H)) :
    ∑ ξ ∈ gcdStratum (p ^ K * q ^ H) (p ^ (K - i) * q ^ (H - j)), stdAddChar (ξ * (z - a)) =
      ((ker p i z.val a.val * ker q j z.val a.val : ℝ) : ℂ) := by
  have hcop : (p ^ i).Coprime (q ^ j) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hmul : ∀ r, PaperLib.Nat.ramanujanSum (p ^ i * q ^ j) r =
      PaperLib.Nat.ramanujanSum (p ^ i) r * PaperLib.Nat.ramanujanSum (q ^ j) r := fun r => by
    simp only [ramanujanSum_eq_int, intRamanujanSum_mul_of_coprime hcop]
  rw [sum_gcdStratum_stdAddChar (cofactor_dvd i j), order_eq hp.pos hq.pos hi hj, hmul,
    ← ramanujanSum_eq_ker hp ((pow_dvd_pow p hi).trans (dvd_mul_right _ _)),
    ← ramanujanSum_eq_ker hq ((pow_dvd_pow q hj).trans (dvd_mul_left _ _))]
  push_cast
  rfl

/-- The points of a set of the cycle, as pairs. -/
def points {n : ℕ} (A : Finset (ZMod n)) : Finset (ℕ × ℕ) := A.image fun a => (a.val, a.val)

theorem sum_points {n : ℕ} [NeZero n] {R : Type*} [AddCommMonoid R] (A : Finset (ZMod n))
    (g : ℕ × ℕ → R) : ∑ s ∈ points A, g s = ∑ a ∈ A, g (a.val, a.val) :=
  Finset.sum_image fun _ _ _ _ h => ZMod.val_injective n (congrArg Prod.fst h)

theorem card_points {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : (points A).card = A.card :=
  Finset.card_image_of_injective _ fun _ _ h => ZMod.val_injective n (congrArg Prod.fst h)

/-- The sum of a set against the kernels, over the characters of one order. -/
theorem sum_ker_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i j : ℕ}
    (hi : i ≤ K) (hj : j ≤ H) (A : Finset (ZMod (p ^ K * q ^ H))) (z : ZMod (p ^ K * q ^ H)) :
    ((∑ a ∈ A, ker p i z.val a.val * ker q j z.val a.val : ℝ) : ℂ) =
      ∑ ξ ∈ gcdStratum (p ^ K * q ^ H) (p ^ (K - i) * q ^ (H - j)),
        stdAddChar (z * ξ) * ∑ a ∈ A, stdAddChar (-(a * ξ)) := by
  rw [Complex.ofReal_sum]
  simp only [← sum_gcdStratum_eq_ker_mul_ker hp hq hpq hi hj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The sum of the kernels over the ordered pairs of a set is a sum of squares. -/
theorem sum_pairs_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i j : ℕ}
    (hi : i ≤ K) (hj : j ≤ H) (A : Finset (ZMod (p ^ K * q ^ H))) :
    ∑ x ∈ A ×ˢ A, ker p i x.1.val x.2.val * ker q j x.1.val x.2.val =
      ∑ ξ ∈ gcdStratum (p ^ K * q ^ H) (p ^ (K - i) * q ^ (H - j)),
        Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) := by
  rw [Finset.sum_product, ← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun z _ => sum_ker_eq hp hq hpq hi hj A z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.sum_mul, ← Complex.mul_conj, mul_comm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← AddChar.map_neg_eq_conj, neg_neg]

/-- **Divisors of the mask, on the tables.** -/
theorem div_points_iff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i j : ℕ}
    (hi : i ≤ K) (hj : j ≤ H) (A : Finset (ZMod (p ^ K * q ^ H))) :
    Div p q (points A) i j ↔ cyclotomic (p ^ i * q ^ j) ℤ ∣ setMaskPoly A := by
  have hξ : ∀ ξ ∈ gcdStratum (p ^ K * q ^ H) (p ^ (K - i) * q ^ (H - j)),
      ∑ a ∈ A, stdAddChar (-(a * ξ)) = 0 ↔ cyclotomic (p ^ i * q ^ j) ℤ ∣ setMaskPoly A :=
    fun ξ h => by
      rw [sum_stdAddChar_neg_eq_zero_iff, mem_gcdStratum_iff.1 h, order_eq hp.pos hq.pos hi hj]
  constructor
  · intro h
    have h1 : ∑ x ∈ A ×ˢ A, ker p i x.1.val x.2.val * ker q j x.1.val x.2.val = 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_eq_zero fun z _ => ?_
      have h2 := h z.val z.val
      rwa [sum_points] at h2
    rw [sum_pairs_eq hp hq hpq hi hj,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at h1
    have h2 : ((p ^ (K - i) * q ^ (H - j) : ℕ) : ZMod (p ^ K * q ^ H)) ∈
        gcdStratum (p ^ K * q ^ H) (p ^ (K - i) * q ^ (H - j)) := by
      rw [mem_gcdStratum_iff, ZMod.val_natCast, ← Nat.gcd_rec,
        Nat.gcd_eq_right (cofactor_dvd i j)]
    exact (hξ _ h2).1 (Complex.normSq_eq_zero.1 (h1 _ h2))
  · intro h x y
    have hcop : (p ^ K).Coprime (q ^ H) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
    obtain ⟨k, hkx, hky⟩ := Nat.chineseRemainder hcop x y
    have hz : (k : ZMod (p ^ K * q ^ H)).val ≡ k [MOD p ^ K * q ^ H] := by
      rw [ZMod.val_natCast]
      exact Nat.mod_modEq _ _
    have hzx := ((hz.of_dvd (dvd_mul_right _ _)).trans hkx).of_dvd (pow_dvd_pow p hi)
    have hzy := ((hz.of_dvd (dvd_mul_left _ _)).trans hky).of_dvd (pow_dvd_pow q hj)
    rw [sum_points]
    simp only [ker_congr hzx.symm (Nat.ModEq.refl _), ker_congr hzy.symm (Nat.ModEq.refl _)]
    rw [← Complex.ofReal_eq_zero, sum_ker_eq hp hq hpq hi hj]
    exact Finset.sum_eq_zero fun ξ h1 => by rw [(hξ ξ h1).2 h, mul_zero]

/-! ### The weight of a spectrum -/

/-- The number of ordered pairs of `B` with a difference of order `p ^ i * q ^ j`, divided by
`|B|` and by the number of characters of that order. -/
noncomputable def spectrumWeight (p q K H : ℕ) (B : Finset (ZMod (p ^ K * q ^ H))) (i j : ℕ) : ℝ :=
  ∑ x ∈ B ×ˢ B, if i = K - agree p K x.1.val x.2.val ∧ j = H - agree q H x.1.val x.2.val then
    (B.card * (ram p i i * ram q j j) : ℝ)⁻¹ else 0

omit [NeZero (p ^ K * q ^ H)] in
theorem tr_spectrumWeight (hp : p.Prime) (hq : q.Prime) (B : Finset (ZMod (p ^ K * q ^ H)))
    {a b : ℕ} (ha : a ≤ K) (hb : b ≤ H) : tr p q K H (spectrumWeight p q K H B) a b =
      (B.card * (ram p (K - a) (K - a) * ram q (H - b) (H - b)) : ℝ)⁻¹ *
        ∑ x ∈ B ×ˢ B, ker p (K - a) x.1.val x.2.val * ker q (H - b) x.1.val x.2.val := by
  rw [tr_eq_sum, Finset.mul_sum]
  simp only [spectrumWeight, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  set c := agree p K x.1.val x.2.val with hc
  set d := agree q H x.1.val x.2.val with hd
  rw [Finset.sum_eq_single_of_mem (K - c) (Finset.mem_range.2 (by lia)) fun i _ hne =>
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right fun h => hne h.1, zero_mul],
    Finset.sum_eq_single_of_mem (H - d) (Finset.mem_range.2 (by lia)) fun j _ hne => by
      rw [ite_eq_right fun h => hne h.2, zero_mul], ite_eq_left ⟨rfl, rfl⟩,
    ← ram_agree (Nat.sub_le K a), ← ram_agree (Nat.sub_le H b), ← hc, ← hd]
  have h1 := ram_mul_ram_self (p := p) (c := agree p K x.1.val x.2.val) ha
  have h2 := ram_mul_ram_self (p := q) (c := agree q H x.1.val x.2.val) hb
  rw [← hc] at h1
  rw [← hd] at h2
  have hpc := (ram_self_pos hp.one_lt (K - c)).ne'
  have hpa := (ram_self_pos hp.one_lt (K - a)).ne'
  have hqd := (ram_self_pos hq.one_lt (H - d)).ne'
  have hqb := (ram_self_pos hq.one_lt (H - b)).ne'
  have h3 : ram p (K - c) a / ram p (K - c) (K - c) =
      ram p (K - a) c / ram p (K - a) (K - a) := (div_eq_div_iff hpc hpa).2 h1
  have h4 : ram q (H - d) b / ram q (H - d) (H - d) =
      ram q (H - b) d / ram q (H - b) (H - b) := (div_eq_div_iff hqd hqb).2 h2
  calc _ = (B.card : ℝ)⁻¹ * ((ram p (K - c) a / ram p (K - c) (K - c)) *
        (ram q (H - d) b / ram q (H - d) (H - d))) := by
        rw [mul_inv, mul_inv]
        ring
    _ = _ := by
        rw [h3, h4, mul_inv, mul_inv]
        ring

/-- The part of a prime power in the order of a difference. -/
theorem gcd_val_sub_eq (hp : p.Prime) {n : ℕ} [NeZero n] (hn : p ^ K ∣ n) (b b' : ZMod n) :
    Nat.gcd (b - b').val (p ^ K) = p ^ agree p K b.val b'.val := by
  have h : ∀ i ≤ K, p ^ i ∣ (b - b').val ↔ i ≤ agree p K b.val b'.val := fun i hi =>
    (dvd_val_sub_iff ((pow_dvd_pow p hi).trans hn) b b').trans (le_agree_iff hi).symm
  obtain ⟨e, he, h1⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right (b - b').val (p ^ K))
  rw [h1]
  refine congrArg (p ^ ·) (le_antisymm ((h e he).1 (h1 ▸ Nat.gcd_dvd_left _ _)) ?_)
  have h2 := Nat.dvd_gcd ((h _ (agree_le p K b.val b'.val)).2 le_rfl)
    (pow_dvd_pow p (agree_le p K b.val b'.val))
  rw [h1] at h2
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2

/-- **A spectrum gives a weight.** -/
theorem isWeight_of_isSpectralPair (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ K * q ^ H))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B) :
    IsWeight p q K H (points A) (spectrumWeight p q K H B) := by
  classical
  have hcop : (p ^ K).Coprime (q ^ H) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hB : (B.card : ℝ) ≠ 0 := by
    rw [← h.card_eq]
    exact_mod_cast hA.card_pos.ne'
  have hpos : ∀ i j, (0 : ℝ) ≤ (B.card * (ram p i i * ram q j j) : ℝ)⁻¹ := fun i j =>
    inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _)
      (mul_pos (ram_self_pos hp.one_lt i) (ram_self_pos hq.one_lt j)).le)
  constructor
  · have h1 : ∀ x ∈ B ×ˢ B, (if 0 = K - agree p K x.1.val x.2.val ∧
        0 = H - agree q H x.1.val x.2.val then
          (B.card * (ram p 0 0 * ram q 0 0) : ℝ)⁻¹ else 0) =
        if x.1 = x.2 then (B.card : ℝ)⁻¹ else 0 := by
      intro x _
      have h2 : (0 = K - agree p K x.1.val x.2.val ∧ 0 = H - agree q H x.1.val x.2.val) ↔
          x.1 = x.2 := by
        constructor
        · rintro ⟨h3, h4⟩
          have h5 := (le_agree_iff (p := p) (K := K) le_rfl).1
            (show K ≤ agree p K x.1.val x.2.val by lia)
          have h6 := (le_agree_iff (p := q) (K := H) le_rfl).1
            (show H ≤ agree q H x.1.val x.2.val by lia)
          exact ZMod.val_injective _ (((Nat.modEq_and_modEq_iff_modEq_mul hcop).1
            ⟨h5, h6⟩).eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _))
        · intro h3
          simp [h3]
      simp only [h2, ram_zero, mul_one]
    rw [spectrumWeight, Finset.sum_congr rfl h1, Finset.sum_product]
    simp [hB]
  · exact fun i j => Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact hpos i j
      · exact le_rfl
  · intro i hi j hj hij hf
    obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨hi', hj'⟩ : i = K - agree p K x.1.val x.2.val ∧ j = H - agree q H x.1.val x.2.val := by
      by_contra h2
      exact h1 (ite_eq_right h2)
    obtain ⟨hb, hb'⟩ := Finset.mem_product.1 hx
    have hne : x.1 ≠ x.2 := fun h2 => by
      rw [h2, agree_self] at hi' hj'
      lia
    have h2 := cyclotomic_dvd_of_isSpectralPair h hb hb' hne
    rw [hcop.gcd_mul, gcd_val_sub_eq hp (dvd_mul_right _ _), gcd_val_sub_eq hq (dvd_mul_left _ _),
      show agree p K x.1.val x.2.val = K - i by
        have := agree_le p K x.1.val x.2.val
        lia,
      show agree q H x.1.val x.2.val = H - j by
        have := agree_le q H x.1.val x.2.val
        lia, order_eq hp.pos hq.pos hi hj] at h2
    exact (div_points_iff hp hq hpq hi hj A).2 h2
  · intro a ha b hb
    rw [tr_spectrumWeight hp hq B ha hb, sum_pairs_eq hp hq hpq (Nat.sub_le K a) (Nat.sub_le H b)]
    exact mul_nonneg (hpos _ _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  · rw [tr_spectrumWeight hp hq B le_rfl le_rfl, card_points, h.card_eq]
    simp only [Nat.sub_self, ram_zero, ker_zero, mul_one, Finset.sum_const, Finset.card_product,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp

/-! ### Back to the cycle -/

/-- **A spectral set satisfies (T1) and (T2)** on a cycle of `p ^ K * q ^ H` pulses. -/
theorem satisfiesT1_and_satisfiesT2_of_isSpectralPair (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {A B : Finset (ZMod (p ^ K * q ^ H))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B) :
    SatisfiesT1 A ∧ SatisfiesT2 A := by
  classical
  have hgood := (isWeight_of_isSpectralPair hp hq hpq.ne hA h).good hp hq hpq
  have hdiv := fun i j hi hj => div_points_iff (i := i) (j := j) hp hq hpq.ne hi hj A
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  set I := levL p q K (points A)
  set J := levR p q H (points A)
  have hI : ∀ i ∈ I, p ^ i ∈ primePowCyclotomicDivisors A := fun i hi => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levL.1 hi
    refine mem_primePowCyclotomicDivisors_iff.2 ⟨(pow_dvd_pow p h2).trans (dvd_mul_right _ _),
      hp.isPrimePow.pow (by lia), ?_⟩
    simpa using (hdiv i 0 h2 (Nat.zero_le H)).1 h3
  have hJ : ∀ j ∈ J, q ^ j ∈ primePowCyclotomicDivisors A := fun j hj => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levR.1 hj
    refine mem_primePowCyclotomicDivisors_iff.2 ⟨(pow_dvd_pow q h2).trans (dvd_mul_left _ _),
      hq.isPrimePow.pow (by lia), ?_⟩
    simpa using (hdiv 0 j (Nat.zero_le K) h2).1 h3
  have hpq_pow : ∀ i j, 1 ≤ i → p ^ i ≠ q ^ j := fun i j hi he =>
    hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1
      (hp.dvd_of_dvd_pow (he ▸ dvd_pow_self p (by lia))))
  have hdisj : Disjoint (I.image (p ^ ·)) (J.image (q ^ ·)) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hs'
    exact hpq_pow i j (mem_levL.1 hi).1.1 hj.symm
  -- every prime power dividing the order is a power of `p` or of `q`
  have hsplit : ∀ s ∈ primePowCyclotomicDivisors A,
      (∃ i ∈ I, s = p ^ i) ∨ ∃ j ∈ J, s = q ^ j := by
    intro s hs
    obtain ⟨hsn, hspp, hdvd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    have h1 : ∀ {t : ℕ}, t = 0 → ∀ c : ℕ, s ≠ c ^ t := by
      rintro t rfl c rfl
      exact not_isPrimePow_one (by simpa using hspp)
    rcases ((hcop.pow K H).isPrimePow_dvd_mul hspp).1 hsn with hs | hs
    · obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 hs
      exact Or.inl ⟨i, mem_levL.2 ⟨⟨Nat.pos_of_ne_zero fun h0 => h1 h0 p rfl, hik⟩,
        (hdiv i 0 hik (Nat.zero_le H)).2 (by simpa using hdvd)⟩, rfl⟩
    · obtain ⟨j, hje, rfl⟩ := (Nat.dvd_prime_pow hq).1 hs
      exact Or.inr ⟨j, mem_levR.2 ⟨⟨Nat.pos_of_ne_zero fun h0 => h1 h0 q rfl, hje⟩,
        (hdiv 0 j (Nat.zero_le K) hje).2 (by simpa using hdvd)⟩, rfl⟩
  refine ⟨satisfiesT1_iff_nat.2 (Nat.dvd_antisymm ?_ (prod_minFac_dvd_card A)),
    satisfiesT2_iff.2 ?_⟩
  · have hprod : ∀ {c : ℕ} (_ : c.Prime) {T : Finset ℕ} (_ : ∀ i ∈ T, 1 ≤ i),
        ∏ s ∈ T.image (c ^ ·), s.minFac = c ^ T.card := by
      intro c hc T hT
      rw [Finset.prod_image (Nat.pow_right_injective hc.two_le).injOn, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => hc.pow_minFac (by have := hT i hi; lia)
    have he : A.card = ∏ s ∈ I.image (p ^ ·) ∪ J.image (q ^ ·), s.minFac := by
      rw [Finset.prod_union hdisj, hprod hp fun i hi => (mem_levL.1 hi).1.1,
        hprod hq fun j hj => (mem_levR.1 hj).1.1, ← hgood.t1, card_points]
    rw [he]
    refine Finset.prod_dvd_prod_of_subset _ _ _ (Finset.union_subset ?_ ?_)
    · exact Finset.image_subset_iff.2 hI
    · exact Finset.image_subset_iff.2 hJ
  · intro S hS hScop hne
    -- two members of `S` divisible by the same prime are equal
    have huniq : ∀ {c s t : ℕ}, 1 < c → s ∈ S → t ∈ S → c ∣ s → c ∣ t → s = t := by
      intro c s t hc hs ht hcs hct
      by_contra hst
      exact hc.ne' (Nat.dvd_one.1 (hScop hs ht hst ▸ Nat.dvd_gcd hcs hct))
    have hself : ∀ {c i : ℕ}, 1 ≤ i → c ∣ c ^ i := fun hi => dvd_pow_self _ (by lia)
    by_cases hP : ∃ i ∈ I, p ^ i ∈ S
    · obtain ⟨i, hi, hiS⟩ := hP
      have hi1 := (mem_levL.1 hi).1
      by_cases hQ : ∃ j ∈ J, q ^ j ∈ S
      · obtain ⟨j, hj, hjS⟩ := hQ
        have hj1 := (mem_levR.1 hj).1
        have hS2 : S = {p ^ i, q ^ j} := by
          ext s
          rw [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hs => ?_, by rintro (rfl | rfl) <;> assumption⟩
          rcases hsplit s (hS hs) with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
          · exact Or.inl (huniq hp.one_lt hs hiS (hself (mem_levL.1 hi').1.1) (hself hi1.1))
          · exact Or.inr (huniq hq.one_lt hs hjS (hself (mem_levR.1 hj').1.1) (hself hj1.1))
        rw [hS2, Finset.prod_pair (hpq_pow i j hi1.1)]
        exact (hdiv i j hi1.2 hj1.2).1 (hgood.t2 i hi j hj)
      · have hS1 : S = {p ^ i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hiS, fun s hs => by
          rcases hsplit s (hS hs) with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
          · exact huniq hp.one_lt hs hiS (hself (mem_levL.1 hi').1.1) (hself hi1.1)
          · exact absurd ⟨j', hj', hs⟩ hQ⟩
        rw [hS1, Finset.prod_singleton]
        exact (mem_primePowCyclotomicDivisors_iff.1 (hS hiS)).2.2
    · obtain ⟨s, hs⟩ := hne
      have hq' : ∀ t ∈ S, q ∣ t := fun t ht => by
        rcases hsplit t (hS ht) with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩
        · exact absurd ⟨i', hi', ht⟩ hP
        · exact hself (mem_levR.1 hj').1.1
      have hS1 : S = {s} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hs, fun t ht => huniq hq.one_lt ht hs (hq' t ht) (hq' s hs)⟩
      rw [hS1, Finset.prod_singleton]
      exact (mem_primePowCyclotomicDivisors_iff.1 (hS hs)).2.2

end Transport

/-- **Fuglede's conjecture on a pulse cycle of `p ^ a * q ^ b` pulses** (Fan, Kiss,
Corollary 1.4). -/
theorem fugledeOnClock_prime_pow_mul_prime_pow {p q a b : ℕ} [NeZero (p ^ a * q ^ b)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : FugledeOnClock (p ^ a * q ^ b) := by
  have key : ∀ {p q a b : ℕ} [NeZero (p ^ a * q ^ b)], p.Prime → q.Prime → p < q →
      FugledeOnClock (p ^ a * q ^ b) := by
    intro p q a b _ hp hq hpq
    refine fugledeOnClock_of_spectral ?_ fun A B hA hAB => ?_
    · refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_le_two (a := p) (b := q))
      have hrp := Nat.prime_of_mem_primeFactors hr
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hrp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hr)).imp
        (fun h => (Nat.prime_dvd_prime_iff_eq hrp hp).1 (hrp.dvd_of_dvd_pow h))
        fun h => (Nat.prime_dvd_prime_iff_eq hrp hq).1 (hrp.dvd_of_dvd_pow h)
    · obtain ⟨h1, h2⟩ := satisfiesT1_and_satisfiesT2_of_isSpectralPair hp hq hpq hA hAB
      exact ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h1 h2⟩
  rcases hpq.lt_or_gt with h | h
  · exact key hp hq h
  · have : NeZero (q ^ b * p ^ a) := ⟨by rw [mul_comm]; exact NeZero.ne _⟩
    exact (key (a := b) (b := a) hq hp h).of_eq (mul_comm _ _)

/-- **Fuglede's conjecture on the pulse cycles whose length has at most two prime factors.** -/
theorem fugledeOnClock_of_card_primeFactors_le_two {n : ℕ} [NeZero n]
    (hn : n.primeFactors.card ≤ 2) : FugledeOnClock n := by
  obtain ⟨p, q, hp, hq, hpq, hsub⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      n.primeFactors ⊆ {p, q} := by
    have hprime : ∀ r ∈ n.primeFactors, r.Prime := fun r => Nat.prime_of_mem_primeFactors
    rcases (by lia : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2) with h | h | h
    · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by lia, by
        rw [Finset.card_eq_zero.1 h]
        exact Finset.empty_subset _⟩
    · obtain ⟨p, h⟩ := Finset.card_eq_one.1 h
      obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (p + 1)
      exact ⟨p, q, hprime p (by simp [h]), hq', by lia, by simp [h]⟩
    · obtain ⟨p, q, hpq, h⟩ := Finset.card_eq_two.1 h
      exact ⟨p, q, hprime p (by simp [h]), hprime q (by simp [h]), hpq, h.le⟩
  have h1 : p ^ n.factorization p * q ^ n.factorization q = n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (NeZero.ne n)]
    rw [Finsupp.prod_of_support_subset (s := {p, q}) _ hsub _ fun _ _ => pow_zero _,
      Finset.prod_pair hpq]
  have : NeZero (p ^ n.factorization p * q ^ n.factorization q) := ⟨by rw [h1]; exact NeZero.ne n⟩
  exact (fugledeOnClock_prime_pow_mul_prime_pow hp hq hpq).of_eq h1

/-- The 216-pulse cycle. -/
theorem fugledeOnClock_twoHundredSixteen : FugledeOnClock 216 := by
  have : NeZero (2 ^ 3 * 3 ^ 3) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_pow (p := 2) (q := 3) (a := 3) (b := 3) Nat.prime_two
    Nat.prime_three (by norm_num)).of_eq (by norm_num)

end TilingCanons
