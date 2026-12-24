module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowerMulPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Field.GeomSum

/-!
# An odd prime that does not divide the size of a spectral set can be removed

Let `p` be an odd prime and `b` a number prime to `p`. If a nonempty spectral set `A` of `ℤ/p b`
has a size prime to `p`, then reduction modulo `b` is one to one on `A`, and its image is spectral
in `ℤ/b` (`TilingCanons.UnusedPrime.isSpectral_image_modB`). So `A` tiles when Fuglede's
conjecture holds on `ℤ/b` (`TilingCanons.exists_isTiling_of_not_dvd_card`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, Lemma 1 p. 4, for any power `p ^ n`; it starts from the
elimination of an unused odd prime by H. Tan and Y. Zhang, arXiv:2610.02218. Here only the
case `n = 1` is proved, with the argument of Lemma 1 written as sums over the sets.

**The proof.** Let `B` be a spectrum of `A`, `k` their size, and `χ` the standard character. Split
a difference `x` of `ℤ/p b` into its parts modulo `p` and modulo `b`, and keep the second one:
`T(x) = ∑_{β ∈ B} χ(β x e)`, where `e` is `0` modulo `p` and `1` modulo `b` (`colSum`). Let `Q_t(x)`
be the same sum over the frequencies of `B` that are `t` modulo `p` (`classSum`). For `a, a'` in
`A`, write `T(a, a')` for `T(a - a')`.

1. If `a ≡ a'` modulo `p`, then `T(a, a')` is `k` or `0`, as `a = a'` or not: it is the
   orthogonality of the rows (`colSum_of_modP_eq`).
2. If not, `p Q_t(a, a') = T(a, a')` for every `t`: the sum over `B` at `u (a - a')` vanishes for
   every unit `u`, and averaging over the units that are `1` modulo `b` picks one class of `B`
   modulo `p` (`mul_classSum_eq_colSum`).
3. Within one class modulo `p` the frequencies of `B` are orthogonal, so `Q_t² = k Q_t` as a
   matrix on `A` (`sum_classSum_mul_classSum`). Summing over `t`, and with step 2,
   `∑_{a''} T(a, a'') T(a'', a') = p k T(a, a')` when `a ≢ a'` (`sum_colSum_mul_colSum`).
4. With step 1, `k (p - 2) T(a, a') = ∑ T(a, a'') T(a'', a')` over the `a''` in neither class
   (`card_mul_colSum_eq_sum`).
5. The `T(a, a')` with `a ≢ a'` are `p` times sums of roots of unity. By step 4, if they are all
   `p ^ l` times such sums, so is `k (p - 2) T(a, a')` with `p ^ (2 l)`; as `k (p - 2)` is prime to
   `p`, so is `T(a, a')`. Hence `T(a, a')` is divisible by every power of `p` among the integer
   combinations of roots of unity, and is `0` (`eq_zero_of_forall_isPMul`, through the cyclotomic
   polynomial, the minimal polynomial of a primitive root).
6. So `T(a, a') = 0` for all `a ≠ a'`. With `e = p v`, `χ(x e)` is the character of `ℤ/b` at
   `x v`: the image of `B`, multiplied by `v`, is a spectrum of the image of `A`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace UnusedPrime

/-! ### Roots of unity and powers of a number -/

section Integral

variable {N : ℕ} [NeZero N]

/-- The primitive root `χ(1)` of order `N`. -/
noncomputable def zeta (N : ℕ) [NeZero N] : ℂ := stdAddChar (1 : ZMod N)

theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta N) N := by
  have h := stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zeta, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem stdAddChar_eq_zeta_pow (x : ZMod N) : stdAddChar x = zeta N ^ x.val := by
  rw [zeta, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- `z` is `c ^ l` times an integer combination of powers of `ζ_N`. -/
def IsPMul (N : ℕ) [NeZero N] (c l : ℕ) (z : ℂ) : Prop :=
  ∃ f : ℤ[X], z = (c : ℂ) ^ l * aeval (zeta N) f

variable {c : ℕ}

theorem isPMul_zero_stdAddChar (x : ZMod N) : IsPMul N c 0 (stdAddChar x) :=
  ⟨X ^ x.val, by simp [stdAddChar_eq_zeta_pow]⟩

theorem IsPMul.add {l : ℕ} {z w : ℂ} (hz : IsPMul N c l z) (hw : IsPMul N c l w) :
    IsPMul N c l (z + w) := by
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨g, rfl⟩ := hw
  exact ⟨f + g, by rw [map_add, mul_add]⟩

theorem isPMul_zero_val (l : ℕ) : IsPMul N c l 0 := ⟨0, by simp⟩

theorem isPMul_sum {ι : Type*} (s : Finset ι) {l : ℕ} {g : ι → ℂ}
    (h : ∀ i ∈ s, IsPMul N c l (g i)) : IsPMul N c l (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ => IsPMul.add) (isPMul_zero_val l) h

theorem IsPMul.mul {l l' : ℕ} {z w : ℂ} (hz : IsPMul N c l z) (hw : IsPMul N c l' w) :
    IsPMul N c (l + l') (z * w) := by
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨g, rfl⟩ := hw
  exact ⟨f * g, by rw [map_mul, pow_add]; ring⟩

theorem IsPMul.intCast_mul {l : ℕ} {z : ℂ} (hz : IsPMul N c l z) (m : ℤ) :
    IsPMul N c l ((m : ℂ) * z) := by
  obtain ⟨f, rfl⟩ := hz
  exact ⟨C m * f, by rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast]; ring⟩

theorem IsPMul.natCast_mul {l : ℕ} {z : ℂ} (hz : IsPMul N c l z) (m : ℕ) :
    IsPMul N c l ((m : ℂ) * z) := by
  simpa using hz.intCast_mul m

theorem IsPMul.pow_mul {l : ℕ} {z : ℂ} (hz : IsPMul N c 0 z) :
    IsPMul N c l ((c : ℂ) ^ l * z) := by
  obtain ⟨f, rfl⟩ := hz
  exact ⟨f, by ring⟩

theorem IsPMul.mono {l l' : ℕ} {z : ℂ} (hz : IsPMul N c l z) (h : l' ≤ l) : IsPMul N c l' z := by
  obtain ⟨f, rfl⟩ := hz
  refine ⟨C ((c : ℤ) ^ (l - l')) * f, ?_⟩
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, ← mul_assoc]
  push_cast
  rw [← pow_add, Nat.add_sub_cancel' h]

/-- **Bézout.** If `m z` is a multiple of `c ^ l` and `m` is prime to `c`, so is `z`. -/
theorem IsPMul.of_intCast_mul {l : ℕ} {z : ℂ} {m : ℤ} (hm : IsCoprime m ((c : ℤ) ^ l))
    (h0 : IsPMul N c 0 z) (h : IsPMul N c l ((m : ℂ) * z)) : IsPMul N c l z := by
  obtain ⟨x, y, hxy⟩ := hm
  have h1 : z = (x : ℂ) * ((m : ℂ) * z) + (c : ℂ) ^ l * ((y : ℂ) * z) := by
    have := congrArg (fun t : ℤ => (t : ℂ) * z) hxy
    push_cast at this
    linear_combination -this
  rw [h1]
  refine (h.intCast_mul x).add ?_
  exact (h0.intCast_mul y).pow_mul

/-- A combination of powers of `ζ_N` that is a multiple of every power of `c ≥ 2` is zero. -/
theorem eq_zero_of_forall_isPMul (hc : 2 ≤ c) {z : ℂ} (h : ∀ l, IsPMul N c l z) : z = 0 := by
  have hprim := isPrimitiveRoot_zeta (N := N)
  have hpos : 0 < N := NeZero.pos N
  have hint := hprim.isIntegral hpos
  set Φ := cyclotomic N ℤ
  have hmon : Φ.Monic := cyclotomic.monic N ℤ
  have hΦm : Φ = minpoly ℤ (zeta N) := cyclotomic_eq_minpoly hprim hpos
  have hΦ : aeval (zeta N) Φ = 0 := by
    rw [hΦm]
    exact minpoly.aeval ℤ _
  have hmod : ∀ f : ℤ[X], aeval (zeta N) (f %ₘ Φ) = aeval (zeta N) f := fun f => by
    conv_rhs => rw [← modByMonic_add_div f Φ]
    rw [map_add, map_mul, hΦ, zero_mul, add_zero]
  choose f hf using h
  set g := f 0 %ₘ Φ
  have hcoeff : ∀ l i, (c : ℤ) ^ l ∣ g.coeff i := by
    intro l i
    have hz0 : aeval (zeta N) (C ((c : ℤ) ^ l) * (f l %ₘ Φ) - g) = 0 := by
      have h0 := hf 0
      rw [pow_zero, one_mul] at h0
      rw [map_sub, map_mul, aeval_C, algebraMap_int_eq, eq_intCast, hmod, hmod]
      push_cast
      rw [← hf l, ← h0, sub_self]
    have hdiff : C ((c : ℤ) ^ l) * (f l %ₘ Φ) - g = 0 := by
      refine eq_zero_of_dvd_of_degree_lt (p := Φ) ?_ ?_
      · have hdvdm := minpoly.isIntegrallyClosed_dvd hint hz0
        rwa [← hΦm] at hdvdm
      · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (degree_modByMonic_lt _ hmon))
        rw [← smul_eq_C_mul]
        exact lt_of_le_of_lt (degree_smul_le _ _) (degree_modByMonic_lt _ hmon)
    have := congrArg (fun q => q.coeff i) hdiff
    simp only [coeff_sub, coeff_C_mul, coeff_zero, sub_eq_zero] at this
    exact ⟨_, this.symm⟩
  have hg : g = 0 := by
    ext i
    rw [coeff_zero]
    have h1 := hcoeff (g.coeff i).natAbs i
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc (g.coeff i).natAbs < 2 ^ (g.coeff i).natAbs := Nat.lt_two_pow_self
      _ ≤ c ^ (g.coeff i).natAbs := Nat.pow_le_pow_left hc _
  have hg0 : aeval (zeta N) g = 0 := by rw [hg, map_zero]
  rw [hf 0, pow_zero, one_mul, ← hmod]
  exact hg0

end Integral

/-! ### Characters -/

section Characters

variable {N : ℕ} [NeZero N]

/-- A geometric sum of the character. -/
theorem sum_range_stdAddChar_nsmul {w : ZMod N} (m : ℕ) (hw : m • w = 0) :
    ∑ j ∈ Finset.range m, stdAddChar (j • w) = if w = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have h1 : stdAddChar w ≠ 1 := fun h1 =>
      h (injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
    simp only [AddChar.map_nsmul_eq_pow]
    rw [geom_sum_eq h1, ← AddChar.map_nsmul_eq_pow, hw, AddChar.map_zero_eq_one, sub_self,
      zero_div]

omit [NeZero N] in
theorem gcd_val_natCast_mul {u : ℕ} (hu : u.Coprime N) (ξ : ZMod N) :
    Nat.gcd ((u : ZMod N) * ξ).val N = Nat.gcd ξ.val N := by
  have hu' : (u % N).Coprime N := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hu
  rw [ZMod.val_mul, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel _ hu'

/-- The sum over a set at a frequency vanishes also at its multiples by a unit. -/
theorem sum_stdAddChar_mul_natCast_mul {u : ℕ} (hu : u.Coprime N) {B : Finset (ZMod N)}
    {ξ : ZMod N} (h : ∑ β ∈ B, stdAddChar (β * ξ) = 0) :
    ∑ β ∈ B, stdAddChar (β * ((u : ZMod N) * ξ)) = 0 := by
  have h1 : ∑ β ∈ B, stdAddChar (-(β * -ξ)) = 0 := by simpa using h
  rw [sum_stdAddChar_neg_eq_zero_iff] at h1
  have h2 := (sum_stdAddChar_neg_eq_zero_iff B ((u : ZMod N) * -ξ)).2
    (by rwa [gcd_val_natCast_mul hu])
  simpa [mul_neg] using h2

end Characters

/-! ### The two reductions -/

variable {p b : ℕ} [NeZero (p * b)]

/-- Reduction modulo `p`. -/
noncomputable abbrev modP (p b : ℕ) : ZMod (p * b) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p b) (ZMod p)

/-- Reduction modulo `b`. -/
noncomputable abbrev modB (p b : ℕ) : ZMod (p * b) →+* ZMod b :=
  ZMod.castHom (dvd_mul_left b p) (ZMod b)

theorem eq_iff_modP_modB (hpb : p.Coprime b) {x y : ZMod (p * b)} :
    x = y ↔ modP p b x = modP p b y ∧ modB p b x = modB p b y := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [← sub_eq_zero, ← ZMod.val_eq_zero]
  have hp : p ∣ (x - y).val := (dvd_val_iff (dvd_mul_right p b) _).2 (by rw [map_sub, h1, sub_self])
  have hb : b ∣ (x - y).val := (dvd_val_iff (dvd_mul_left b p) _).2 (by rw [map_sub, h2, sub_self])
  exact Nat.eq_zero_of_dvd_of_lt (hpb.mul_dvd_of_dvd_of_dvd hp hb) (ZMod.val_lt _)

/-- An inverse of `p` modulo `b`, as a number. -/
noncomputable def invP (p b : ℕ) : ℕ := ((p : ZMod b)⁻¹).val

/-- The idempotent that is `0` modulo `p` and `1` modulo `b`. -/
noncomputable def eB (p b : ℕ) : ZMod (p * b) := ((p * invP p b : ℕ) : ZMod (p * b))

omit [NeZero (p * b)] in
theorem modP_eB : modP p b (eB p b) = 0 := by
  simp [eB]

omit [NeZero (p * b)] in
theorem modB_eB [NeZero b] (hpb : p.Coprime b) : modB p b (eB p b) = 1 := by
  rw [eB, map_natCast, Nat.cast_mul, invP, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one p hpb

theorem mul_eB_of_modP_eq_zero [NeZero b] (hpb : p.Coprime b) {x : ZMod (p * b)}
    (hx : modP p b x = 0) : x * eB p b = x := by
  rw [eq_iff_modP_modB hpb, map_mul, map_mul, modP_eB, modB_eB hpb, hx]
  simp

/-- A nonzero `ξ` that is `0` modulo `b`: if the sum of `X` at `ξ` vanishes, `p ∣ |X|`. -/
theorem dvd_card_of_modB_eq_zero [NeZero b] (hp : p.Prime) {X : Finset (ZMod (p * b))}
    {ξ : ZMod (p * b)} (hξ : ξ ≠ 0) (hb : modB p b ξ = 0)
    (h : ∑ y ∈ X, stdAddChar (y * ξ) = 0) : p ∣ X.card := by
  have h1 : ∑ y ∈ X, stdAddChar (-(y * -ξ)) = 0 := by simpa using h
  rw [sum_stdAddChar_neg_eq_zero_iff] at h1
  have hbv : b ∣ (-ξ).val := (dvd_val_iff (dvd_mul_left b p) _).2 (by rw [map_neg, hb, neg_zero])
  obtain ⟨c, hc⟩ : b ∣ Nat.gcd (-ξ).val (p * b) := Nat.dvd_gcd hbv (dvd_mul_left _ _)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hcp : c ∣ p := by
    have := Nat.gcd_dvd_right (-ξ).val (p * b)
    rw [hc, mul_comm p b] at this
    exact Nat.dvd_of_mul_dvd_mul_left hb0 this
  have hc1 : c = 1 := by
    rcases hp.eq_one_or_self_of_dvd c hcp with h | h
    · exact h
    · rw [h] at hc
      have : p * b ∣ (-ξ).val := by
        have h2 := Nat.gcd_dvd_left (-ξ).val (p * b)
        rwa [hc, mul_comm b p] at h2
      exact absurd (neg_eq_zero.1 ((ZMod.val_eq_zero _).1
        (Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt _)))) hξ
  rw [hc, hc1, mul_one, Nat.mul_div_cancel _ hb0] at h1
  have hev := Polynomial.eval_dvd (x := (1 : ℤ)) h1
  have := Fact.mk hp
  rw [eval_one_cyclotomic_prime, eval_one_setMaskPoly] at hev
  exact_mod_cast hev

/-! ### The sums over the spectrum -/

/-- The part modulo `b` of the sum of `B` at `x`. -/
noncomputable def colSum (B : Finset (ZMod (p * b))) (x : ZMod (p * b)) : ℂ :=
  ∑ β ∈ B, stdAddChar (β * x * eB p b)

/-- The same over the frequencies of `B` that are `t` modulo `p`. -/
noncomputable def classSum (B : Finset (ZMod (p * b))) (t : ZMod p) (x : ZMod (p * b)) : ℂ :=
  ∑ β ∈ B.filter (fun β => modP p b β = t), stdAddChar (β * x * eB p b)

variable [NeZero p] [NeZero b] {A B : Finset (ZMod (p * b))}

omit [NeZero b] in
theorem sum_classSum (B : Finset (ZMod (p * b))) (x : ZMod (p * b)) :
    ∑ t : ZMod p, classSum B t x = colSum B x := by
  unfold classSum colSum
  exact Finset.sum_fiberwise B (modP p b) _

omit [NeZero p] [NeZero b] in
theorem isPMul_classSum (c : ℕ) (t : ZMod p) (x : ZMod (p * b)) :
    IsPMul (p * b) c 0 (classSum B t x) :=
  isPMul_sum _ fun _ _ => isPMul_zero_stdAddChar _

omit [NeZero p] [NeZero b] in
theorem isPMul_colSum (c : ℕ) (x : ZMod (p * b)) : IsPMul (p * b) c 0 (colSum B x) :=
  isPMul_sum _ fun _ _ => isPMul_zero_stdAddChar _

omit [NeZero p] in
/-- **Step 1.** Two points of `A` in one class modulo `p`. -/
theorem colSum_of_modP_eq (hpb : p.Coprime b) (h : ZMod.IsSpectralPair A B) {a a' : ZMod (p * b)}
    (ha : a ∈ A) (ha' : a' ∈ A) (heq : modP p b a = modP p b a') :
    colSum B (a - a') = if a = a' then (B.card : ℂ) else 0 := by
  have hx : (a - a') * eB p b = a - a' :=
    mul_eB_of_modP_eq_zero hpb (by rw [map_sub, heq, sub_self])
  unfold colSum
  simp_rw [mul_assoc, hx]
  split_ifs with hne
  · subst hne
    simp
  · exact h.symm.sum_stdAddChar_sub_eq_zero ha ha' hne

/-- **Step 2.** Two points of `A` in different classes modulo `p`. -/
theorem mul_classSum_eq_colSum (hp : p.Prime) (hpb : p.Coprime b) (h : ZMod.IsSpectralPair A B)
    {a a' : ZMod (p * b)} (ha : a ∈ A) (ha' : a' ∈ A) (hne : modP p b a ≠ modP p b a')
    (t : ZMod p) : (p : ℂ) * classSum B t (a - a') = colSum B (a - a') := by
  classical
  have := Fact.mk hp
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = a - a' := ⟨_, rfl⟩
  rw [← hΔ]
  have hΔp : modP p b Δ ≠ 0 := by rwa [hΔ, map_sub, sub_ne_zero]
  obtain ⟨z, hz⟩ : ∃ z, z = Δ * (1 - eB p b) := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ZMod (p * b), t' = ((t.val : ℕ) : ZMod (p * b)) := ⟨_, rfl⟩
  have hmodt : modP p b t' = t := by simp [ht']
  have hF1 : ∀ β : ZMod (p * b), p • ((β - t') * z) = 0 := fun β => by
    rw [eq_iff_modP_modB hpb, nsmul_eq_mul, hz]
    simp only [map_mul, map_sub, map_one, map_natCast, ZMod.natCast_self, modB_eB hpb, map_zero]
    simp
  have hF2 : ∀ β : ZMod (p * b), (β - t') * z = 0 ↔ modP p b β = t := fun β => by
    rw [eq_iff_modP_modB hpb, hz]
    simp only [map_mul, map_sub, map_one, modP_eB, modB_eB hpb, hmodt, map_zero, sub_zero,
      mul_one, sub_self, mul_zero, and_true, mul_eq_zero, hΔp, or_false, sub_eq_zero]
  have hrow : ∑ β ∈ B, stdAddChar (β * Δ) = 0 := by
    rw [hΔ]
    exact h.symm.sum_stdAddChar_sub_eq_zero ha ha' (fun h' => hne (by rw [h']))
  -- the units that are `m` modulo `p` and `1` modulo `b`
  have hunit : ∀ m ∈ Finset.range (p - 1), ∑ β ∈ B,
      stdAddChar ((m + 1) • ((β - t') * z)) * stdAddChar (β * Δ * eB p b) = 0 := by
    intro m hm
    have hm' : m + 1 < p := by have := Finset.mem_range.1 hm; lia
    obtain ⟨u, hup, hub⟩ : ∃ u, u ≡ m + 1 [MOD p] ∧ u ≡ 1 [MOD b] :=
      ⟨_, (Nat.chineseRemainder hpb (m + 1) 1).2⟩
    have hcop : u.Coprime (p * b) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, hup.gcd_eq]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
          (Nat.not_dvd_of_pos_of_lt (by lia) hm'))
      · rw [Nat.Coprime, hub.gcd_eq, Nat.gcd_one_left]
    have hu1 : modP p b (u : ZMod (p * b)) = ((m + 1 : ℕ) : ZMod p) := by
      rw [map_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hup
    have hu2 : modB p b (u : ZMod (p * b)) = 1 := by
      rw [map_natCast, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hub
    have hid : ∀ β : ZMod (p * b), (m + 1) • ((β - t') * z) + β * Δ * eB p b =
        β * ((u : ZMod (p * b)) * Δ) + (-((m + 1) • (t' * z))) := fun β => by
      rw [eq_iff_modP_modB hpb]
      simp only [nsmul_eq_mul, map_add, map_mul, map_neg, map_sub, map_one, map_natCast, hu1, hu2,
        modP_eB, modB_eB hpb, hz]
      push_cast
      constructor <;> ring
    simp_rw [← AddChar.map_add_eq_mul, hid, AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul, sum_stdAddChar_mul_natCast_mul hcop hrow, zero_mul]
  calc (p : ℂ) * classSum B t Δ
      = ∑ β ∈ B, (if modP p b β = t then (p : ℂ) else 0) * stdAddChar (β * Δ * eB p b) := by
        rw [classSum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ => ?_
        split_ifs <;> simp
    _ = ∑ β ∈ B, (∑ j ∈ Finset.range p, stdAddChar (j • ((β - t') * z))) *
          stdAddChar (β * Δ * eB p b) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [sum_range_stdAddChar_nsmul p (hF1 β)]
        congr 1
        simp only [hF2 β]
    _ = ∑ j ∈ Finset.range p, ∑ β ∈ B, stdAddChar (j • ((β - t') * z)) *
          stdAddChar (β * Δ * eB p b) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ = colSum B Δ := by
        have hp1 : Finset.range p = Finset.range (p - 1 + 1) := by
          rw [Nat.sub_add_cancel hp.one_le]
        rw [hp1, Finset.sum_range_succ', Finset.sum_eq_zero hunit, zero_add]
        simp [colSum]

omit [NeZero p] in
/-- **Step 3, one class.** Within one class modulo `p` the frequencies are orthogonal. -/
theorem sum_classSum_mul_classSum (hpb : p.Coprime b) (h : ZMod.IsSpectralPair A B) (t : ZMod p)
    (a a' : ZMod (p * b)) :
    ∑ a'' ∈ A, classSum B t (a - a'') * classSum B t (a'' - a') =
      A.card * classSum B t (a - a') := by
  classical
  set Bt := B.filter fun β => modP p b β = t
  set e := eB p b
  have key : ∀ β ∈ Bt, ∀ β' ∈ Bt, ∑ a'' ∈ A, stdAddChar (β * (a - a'') * e) *
      stdAddChar (β' * (a'' - a') * e) =
        if β = β' then (A.card : ℂ) * stdAddChar (β * (a - a') * e) else 0 := by
    intro β hβ β' hβ'
    obtain ⟨hβB, hβt⟩ := Finset.mem_filter.1 hβ
    obtain ⟨hβ'B, hβ't⟩ := Finset.mem_filter.1 hβ'
    have hcl : (β' - β) * e = β' - β :=
      mul_eB_of_modP_eq_zero hpb (by rw [map_sub, hβt, hβ't, sub_self])
    have h1 : ∀ a'' : ZMod (p * b), stdAddChar (β * (a - a'') * e) *
        stdAddChar (β' * (a'' - a') * e) =
          stdAddChar (β * a * e - β' * a' * e) * stdAddChar (a'' * (β' - β)) := fun a'' => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← hcl]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun a'' _ => h1 a'', ← Finset.mul_sum]
    split_ifs with hbb
    · subst hbb
      simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      rw [mul_comm]
      congr 2
      ring
    · rw [h.sum_stdAddChar_sub_eq_zero hβ'B hβB (Ne.symm hbb), mul_zero]
  calc ∑ a'' ∈ A, classSum B t (a - a'') * classSum B t (a'' - a')
      = ∑ β ∈ Bt, ∑ β' ∈ Bt, ∑ a'' ∈ A, stdAddChar (β * (a - a'') * e) *
          stdAddChar (β' * (a'' - a') * e) := by
        simp only [classSum, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ β ∈ Bt, (A.card : ℂ) * stdAddChar (β * (a - a') * e) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [Finset.sum_congr rfl (key β hβ), Finset.sum_ite_eq, ite_eq_left hβ]
    _ = A.card * classSum B t (a - a') := by rw [classSum, Finset.mul_sum]

/-- **Step 3.** The square of the matrix of the `T(a, a')`, at two classes. -/
theorem sum_colSum_mul_colSum (hp : p.Prime) (hpb : p.Coprime b) (h : ZMod.IsSpectralPair A B)
    {a a' : ZMod (p * b)} (ha : a ∈ A) (ha' : a' ∈ A) (hne : modP p b a ≠ modP p b a') :
    ∑ a'' ∈ A, colSum B (a - a'') * colSum B (a'' - a') = p * A.card * colSum B (a - a') := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hone : ∀ a'' ∈ A, (p : ℂ) * ∑ t : ZMod p, classSum B t (a - a'') * classSum B t (a'' - a') =
      colSum B (a - a'') * colSum B (a'' - a') := by
    intro a'' ha''
    by_cases h2 : modP p b a'' = modP p b a'
    · have h3 : modP p b a ≠ modP p b a'' := by rwa [h2]
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, mul_classSum_eq_colSum hp hpb h ha ha'' h3]
      rw [← Finset.mul_sum, sum_classSum]
    · rw [Finset.mul_sum]
      simp_rw [mul_left_comm (p : ℂ), mul_classSum_eq_colSum hp hpb h ha'' ha' h2]
      rw [← Finset.sum_mul, sum_classSum]
  calc ∑ a'' ∈ A, colSum B (a - a'') * colSum B (a'' - a')
      = (p : ℂ) * ∑ t : ZMod p, ∑ a'' ∈ A, classSum B t (a - a'') * classSum B t (a'' - a') := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact (Finset.sum_congr rfl hone).symm
    _ = p * A.card * colSum B (a - a') := by
        simp_rw [sum_classSum_mul_classSum hpb h]
        rw [← Finset.mul_sum, sum_classSum, mul_assoc]

/-- **Step 4.** -/
theorem card_mul_colSum_eq_sum (hp : p.Prime) (hpb : p.Coprime b) (h : ZMod.IsSpectralPair A B)
    {a a' : ZMod (p * b)} (ha : a ∈ A) (ha' : a' ∈ A) (hne : modP p b a ≠ modP p b a') :
    (A.card : ℂ) * (p - 2) * colSum B (a - a') =
      ∑ a'' ∈ (A.filter fun a'' => ¬ modP p b a'' = modP p b a).filter
        (fun a'' => ¬ modP p b a'' = modP p b a'),
        colSum B (a - a'') * colSum B (a'' - a') := by
  classical
  have hM := sum_colSum_mul_colSum hp hpb h ha ha' hne
  have hk : (B.card : ℂ) = A.card := by rw [h.card_eq]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a'' => modP p b a'' = modP p b a),
    ← Finset.sum_filter_add_sum_filter_not (A.filter fun a'' => ¬ modP p b a'' = modP p b a)
      (fun a'' => modP p b a'' = modP p b a')] at hM
  have h1 : ∑ a'' ∈ A.filter (fun a'' => modP p b a'' = modP p b a),
      colSum B (a - a'') * colSum B (a'' - a') = A.card * colSum B (a - a') := by
    rw [Finset.sum_eq_single_of_mem a (show a ∈ A.filter (fun a'' => modP p b a'' = modP p b a)
      from Finset.mem_filter.2 ⟨ha, rfl⟩) fun a'' ha'' hne' => by
      rw [colSum_of_modP_eq hpb h ha (Finset.mem_filter.1 ha'').1 (Finset.mem_filter.1 ha'').2.symm,
        ite_eq_right (Ne.symm hne'), zero_mul]]
    rw [colSum_of_modP_eq hpb h ha ha rfl, ite_eq_left rfl, hk]
  have h2 : ∑ a'' ∈ (A.filter fun a'' => ¬ modP p b a'' = modP p b a).filter
      (fun a'' => modP p b a'' = modP p b a'),
      colSum B (a - a'') * colSum B (a'' - a') = A.card * colSum B (a - a') := by
    have hmem : a' ∈ (A.filter fun a'' => ¬ modP p b a'' = modP p b a).filter
        (fun a'' => modP p b a'' = modP p b a') :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ha', fun h' => hne h'.symm⟩, rfl⟩
    rw [Finset.sum_eq_single_of_mem a' hmem fun a'' ha'' hne' => by
      rw [colSum_of_modP_eq hpb h (Finset.mem_filter.1 (Finset.mem_filter.1 ha'').1).1 ha'
        (Finset.mem_filter.1 ha'').2, ite_eq_right hne', mul_zero]]
    rw [colSum_of_modP_eq hpb h ha' ha' rfl, ite_eq_left rfl, hk, mul_comm]
  rw [h1, h2] at hM
  linear_combination -hM

/-- **Step 5.** The sums `T(a, a')` at two classes vanish. -/
theorem colSum_eq_zero_of_modP_ne (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) {a a' : ZMod (p * b)} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : modP p b a ≠ modP p b a') : colSum B (a - a') = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hcop : ∀ l, IsCoprime ((A.card * (p - 2) : ℕ) : ℤ) ((p : ℤ) ^ l) := fun l => by
    rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.2 ⟨?_, ?_⟩)
    · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hk).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by lia) (by lia))).symm
  have hall : ∀ l, ∀ a ∈ A, ∀ a' ∈ A, modP p b a ≠ modP p b a' →
      IsPMul (p * b) p (l + 1) (colSum B (a - a')) := by
    intro l
    induction l with
    | zero =>
      intro a ha a' ha' hne
      rw [← mul_classSum_eq_colSum hp hpb h ha ha' hne 0]
      simpa using (isPMul_classSum (B := B) p 0 (a - a')).pow_mul (l := 1)
    | succ l ih =>
      intro a ha a' ha' hne
      have hsum := isPMul_sum ((A.filter fun a'' => ¬ modP p b a'' = modP p b a).filter
          (fun a'' => ¬ modP p b a'' = modP p b a')) (N := p * b) (c := p) (l := (l + 1) + (l + 1))
        (g := fun a'' => colSum B (a - a'') * colSum B (a'' - a')) fun a'' ha'' => by
          obtain ⟨⟨ha''A, h1⟩, h2⟩ := Finset.mem_filter.1 ha'' |>.imp_left Finset.mem_filter.1
          exact (ih a ha a'' ha''A (Ne.symm h1)).mul (ih a'' ha''A a' ha' h2)
      rw [← card_mul_colSum_eq_sum hp hpb h ha ha' hne] at hsum
      have h3 : (A.card : ℂ) * (p - 2) = ((A.card * (p - 2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by lia : 2 ≤ p)]
        ring
      rw [h3] at hsum
      exact (IsPMul.of_intCast_mul (hcop _) (isPMul_colSum p _) hsum).mono (by lia)
  exact eq_zero_of_forall_isPMul hp.two_le fun l =>
    (hall l a ha a' ha' hne).mono (Nat.le_succ l)

/-- **Step 6.** All the `T(a, a')` with `a ≠ a'` vanish. -/
theorem colSum_eq_zero (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) {a a' : ZMod (p * b)} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : a ≠ a') : colSum B (a - a') = 0 := by
  by_cases heq : modP p b a = modP p b a'
  · rw [colSum_of_modP_eq hpb h ha ha' heq, ite_eq_right hne]
  · exact colSum_eq_zero_of_modP_ne hp hp2 hpb h hk ha ha' heq

omit [NeZero p] in
/-- The character at `x e` is the character of `ℤ/b` at `x v`, `v` the inverse of `p`. -/
theorem stdAddChar_mul_eB (x : ZMod (p * b)) :
    stdAddChar (x * eB p b) = stdAddChar (modB p b x * (invP p b : ZMod b)) := by
  have := stdAddChar_mul_mul (N := p * b) (M := b) (l := p) rfl (dvd_mul_left b p) x
    (invP p b : ℤ)
  rw [eB]
  push_cast at this ⊢
  exact this

omit [NeZero p] in
theorem injOn_modB_of_not_dvd (hp : p.Prime) {X Y : Finset (ZMod (p * b))}
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∑ x ∈ X, stdAddChar (x * (y - y')) = 0)
    (hk : ¬ p ∣ X.card) : Set.InjOn (modB p b) Y := by
  intro y hy y' hy' hyy
  by_contra hne
  exact hk (dvd_card_of_modB_eq_zero hp (sub_ne_zero.2 hne) (by rw [map_sub, hyy, sub_self])
    (h y hy y' hy' hne))

/-- **The image modulo `b` of a spectral set is spectral**, if `p` is odd and does not divide its
size. -/
theorem isSpectral_image_modB (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) :
    Set.InjOn (modB p b) A ∧ TilingCanons.IsSpectral (A.image (modB p b)) := by
  classical
  have hkB : ¬ p ∣ B.card := h.card_eq ▸ hk
  have hinjA := injOn_modB_of_not_dvd hp (fun y hy y' hy' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hy hy' hne) hkB
  have hinjB := injOn_modB_of_not_dvd hp (fun y hy y' hy' hne =>
    h.sum_stdAddChar_sub_eq_zero hy hy' hne) hk
  set w : ZMod b := (invP p b : ZMod b)
  have hw : IsUnit w := by
    rw [show w = (p : ZMod b)⁻¹ by simp [w, invP]]
    exact IsUnit.of_mul_eq_one (p : ZMod b) (by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one p hpb)
  set Λ := B.image fun β => modB p b β * w
  have hinjΛ : Set.InjOn (fun β => modB p b β * w) B := fun β hβ β' hβ' hbb =>
    hinjB hβ hβ' (hw.mul_left_injective hbb)
  refine ⟨hinjA, (isSpectral_iff_zmod_isSpectral _).2 (ZMod.isSpectral_iff.2 ⟨Λ, ?_⟩)⟩
  refine ZMod.IsSpectralPair.symm (ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩)
  · rw [Finset.card_image_of_injOn hinjΛ, Finset.card_image_of_injOn hinjA, h.card_eq]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hl₂
    have hne' : a ≠ a' := fun h' => hne (by rw [h'])
    rw [Finset.sum_image hinjΛ, ← colSum_eq_zero hp hp2 hpb h hk ha ha' hne', colSum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [stdAddChar_mul_eB]
    congr 1
    simp only [map_mul, map_sub]
    ring

end UnusedPrime

open UnusedPrime in
/-- **An odd prime that does not divide the size can be removed.** On a pulse cycle of `N = p b`
pulses, `p` an odd prime prime to `b`, a nonempty spectral rhythm whose number of onsets is prime
to `p` tiles, if Fuglede's conjecture holds on `b` pulses. -/
theorem exists_isTiling_of_not_dvd_card {N p b : ℕ} [NeZero N] [NeZero b] (hN : N = p * b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b) (hF : FugledeOnClock b)
    {A B : Finset (ZMod N)} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : ∃ C, IsTiling A C := by
  subst hN
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hinj, hspec⟩ := isSpectral_image_modB hp hp2 hpb h hk
  obtain ⟨T, hT⟩ := (hF _ (hA.image _)).2 hspec
  exact ⟨_, isTiling_of_image_castHom (dvd_mul_left b p) hinj hT⟩

end TilingCanons
