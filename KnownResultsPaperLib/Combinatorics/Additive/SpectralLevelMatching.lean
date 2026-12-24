module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrimePower
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Matching the levels of a spectral pair: the tools

Tools for Uyar's matching of the two lists of levels:

* the norm bound on a part of the Fourier matrix of `ℤ/b`, with rows and columns repeated: for
  `M_A` and `M_B` bounds on how often a value repeats among the rows and the columns,
  `∑_a |∑_β χ(x_a y_β) u_β|² ≤ b M_A M_B ∑_β |u_β|²` (`sum_norm_sq_le`);
* the weighted child test at every level: for two rows whose difference has order `p ^ j`, the
  sums over the classes of columns modulo `p ^ j` are equal within a class modulo `p ^ (j - 1)`
  (`mul_Qj_eq`), and the sum with the phase over a class modulo `p ^ (j - 1)` vanishes
  (`sum_phase_eq_zero`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, proof of Lemma 3 p. 5 (the full Fourier matrix on `C_b`
has squared norm `b`, and a selection with repetitions has squared norm its largest
multiplicity); the weighted child test, §2.1 p. 3. Here they are written with sums, Parseval's
identity, and an average over the twists by units for the child test.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace LevelMatching

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- **Parseval** on `ℤ/b`. -/
theorem sum_norm_sq_fourier (U : ZMod b → ℂ) :
    ∑ t : ZMod b, ‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ ^ 2 = b * ∑ s : ZMod b, ‖U s‖ ^ 2 := by
  classical
  have h1 : ∀ t : ZMod b, ((‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ : ℝ) : ℂ) ^ 2 =
      ∑ s : ZMod b, ∑ s' : ZMod b, U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) := by
    intro t
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj,
      show t * (s - s') = t * s + -(t * s') by ring,
      AddChar.map_add_eq_mul]
    ring
  have h2 : ∀ s s' : ZMod b, ∑ t : ZMod b, stdAddChar (t * (s - s')) =
      if s = s' then (b : ℂ) else 0 := by
    intro s s'
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar b), ZMod.card]
    simp [sub_eq_zero]
  apply Complex.ofReal_injective
  push_cast
  calc ∑ t : ZMod b, ((‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ : ℝ) : ℂ) ^ 2
      = ∑ t : ZMod b, ∑ s : ZMod b, ∑ s' : ZMod b,
          U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) :=
        Finset.sum_congr rfl fun t _ => h1 t
    _ = ∑ s : ZMod b, ∑ s' : ZMod b, ∑ t : ZMod b,
          U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : ZMod b, ∑ s' : ZMod b,
          U s * starRingEnd ℂ (U s') * (if s = s' then (b : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.mul_sum, h2]
    _ = ∑ s : ZMod b, U s * starRingEnd ℂ (U s) * b := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s (fun s' _ h => by rw [ite_eq_right (Ne.symm h), mul_zero])
          (by simp), ite_eq_left rfl]
    _ = (b : ℂ) * ∑ s : ZMod b, ((‖U s‖ : ℝ) : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Complex.mul_conj']
        ring

/-- **The Fourier bound.** A part of the Fourier matrix of `ℤ/b`, with rows repeated at most
`M_A` times and columns at most `M_B` times, has squared norm at most `b M_A M_B`. -/
theorem sum_norm_sq_le (A : Finset ι) (Bs : Finset κ) (x : ι → ZMod b) (y : κ → ZMod b)
    {MA MB : ℕ} (hA : ∀ t, (A.filter fun a => x a = t).card ≤ MA)
    (hB : ∀ s, (Bs.filter fun β => y β = s).card ≤ MB) (u : κ → ℂ) :
    ∑ a ∈ A, ‖∑ β ∈ Bs, stdAddChar (x a * y β) * u β‖ ^ 2 ≤
      b * MA * MB * ∑ β ∈ Bs, ‖u β‖ ^ 2 := by
  classical
  set U : ZMod b → ℂ := fun s => ∑ β ∈ Bs.filter (fun β => y β = s), u β
  set F : ZMod b → ℂ := fun t => ∑ s : ZMod b, stdAddChar (t * s) * U s
  have h1 : ∀ a, ∑ β ∈ Bs, stdAddChar (x a * y β) * u β = F (x a) := by
    intro a
    rw [← Finset.sum_fiberwise Bs y]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2]
  have h2 : ∑ a ∈ A, ‖F (x a)‖ ^ 2 ≤ MA * ∑ t : ZMod b, ‖F t‖ ^ 2 := by
    rw [← Finset.sum_fiberwise A x, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA t) (sq_nonneg _)
  have h3 : ∀ s, ‖U s‖ ^ 2 ≤ MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 := by
    intro s
    calc ‖U s‖ ^ 2 ≤ (∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Bs.filter (fun β => y β = s)).card *
            ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB s)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ a ∈ A, ‖∑ β ∈ Bs, stdAddChar (x a * y β) * u β‖ ^ 2
      = ∑ a ∈ A, ‖F (x a)‖ ^ 2 := Finset.sum_congr rfl fun a _ => by rw [h1]
    _ ≤ MA * ∑ t : ZMod b, ‖F t‖ ^ 2 := h2
    _ = MA * (b * ∑ s : ZMod b, ‖U s‖ ^ 2) := by rw [sum_norm_sq_fourier]
    _ ≤ MA * (b * ∑ s : ZMod b, MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2) := by
        gcongr with s
        exact h3 s
    _ = b * MA * MB * ∑ β ∈ Bs, ‖u β‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise Bs y]
        ring

/-! ### The weighted child test at any level -/

section Child

open UnusedPrimePow UnusedPrime

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))}
  {w : κ → ZMod (p ^ (n + 1))}

/-- A difference of exact valuation `n + 1 - j` kills exactly the multiples of `p ^ j`. -/
theorem mul_eq_zero_iff_of_val {j d : ℕ} (hjn : j ≤ n + 1) {δ : ZMod (p ^ (n + 1))}
    (hδ : δ.val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (t : ZMod (p ^ (n + 1))) :
    δ * t = 0 ↔ p ^ j ∣ t.val := by
  have hcop : (p ^ j).Coprime d := Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdp)
  have key : δ * t = ((δ.val * t.val : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [key, ZMod.natCast_eq_zero_iff, hδ]
  generalize t.val = v
  rw [show p ^ (n + 1) = p ^ (n + 1 - j) * p ^ j by
      rw [← pow_add, Nat.sub_add_cancel hjn], mul_assoc,
    Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
  exact hcop.dvd_mul_left

theorem natCast_mul_mul_eq_zero_iff_of_val {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    {δ : ZMod (p ^ (n + 1))} (hδ : δ.val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d)
    (t : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * δ * t = 0 ↔ p ^ (j - 1) ∣ t.val := by
  have hcop : (p ^ (j - 1)).Coprime d :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdp)
  have key : (p : ZMod (p ^ (n + 1))) * δ * t =
      ((p * δ.val * t.val : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [key, ZMod.natCast_eq_zero_iff, hδ]
  generalize t.val = v
  rw [show p ^ (n + 1) = p * p ^ (n + 1 - j) * p ^ (j - 1) by
      rw [← pow_succ', ← pow_add]; congr 1; lia,
    show p * (p ^ (n + 1 - j) * d) * v = p * p ^ (n + 1 - j) * (d * v) by ring,
    Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.out.pos (pow_pos hp.out.pos _))]
  exact hcop.dvd_mul_left

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w ≡ w₀` modulo `p ^ j`. -/
noncomputable def Qj (j : ℕ) (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => (w β).val % p ^ j = w₀.val % p ^ j), cc x y a a' β

/-- **The child test at level `j`.** For two rows whose difference has order `p ^ j`, the
sums over the classes modulo `p ^ j` of the columns are equal within a class modulo
`p ^ (j - 1)`. -/
theorem mul_Qj_eq (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (haa : a ≠ a') {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hd : (z a - z a').val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qj B x y w j w₀ a a' = Qj B x y w (j - 1) w₀ a a' := by
  classical
  have h0 : ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => ¬ p ∣ u), ∑ β ∈ B,
      stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) * cc x y a a' β =
        0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hr := hrow u (Finset.mem_filter.1 hu).2 a ha a' ha' haa
    have h1 : ∀ β, stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) *
        cc x y a a' β = stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀)) *
          (stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β) :=
      fun β => by
        rw [show stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀)) *
            (stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β) =
            stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀) +
              (u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β by
          rw [AddChar.map_add_eq_mul]; ring]
        congr 2
        ring
    rw [Finset.sum_congr rfl fun β _ => h1 β, ← Finset.mul_sum, hr, mul_zero]
  rw [Finset.sum_comm] at h0
  have h2 : ∀ β ∈ B, ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => ¬ p ∣ u),
      stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) * cc x y a a' β =
        ((if (w β).val % p ^ j = w₀.val % p ^ j then ((p ^ (n + 1) : ℕ) : ℂ) else 0) -
          (if (w β).val % p ^ (j - 1) = w₀.val % p ^ (j - 1) then ((p ^ n : ℕ) : ℂ) else 0)) *
            cc x y a a' β := by
    intro β _
    rw [← Finset.sum_mul, sum_units_stdAddChar]
    congr 2
    · refine if_congr ?_ rfl rfl
      rw [mul_eq_zero_iff_of_val hjn hd hdp, dvd_val_sub_iff (pow_dvd_pow p hjn)]
    · refine if_congr ?_ rfl rfl
      rw [← mul_assoc, natCast_mul_mul_eq_zero_iff_of_val hj1 hjn hd hdp,
        dvd_val_sub_iff (pow_dvd_pow p (by lia))]
  rw [Finset.sum_congr rfl h2] at h0
  have h4 : ((p ^ (n + 1) : ℕ) : ℂ) * Qj B x y w j w₀ a a' -
      ((p ^ n : ℕ) : ℂ) * Qj B x y w (j - 1) w₀ a a' = 0 := by
    rw [← h0, Qj, Qj, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> ring
  have hpn : ((p ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos n).ne'
  have h5 : ((p ^ n : ℕ) : ℂ) * ((p : ℂ) * Qj B x y w j w₀ a a' -
      Qj B x y w (j - 1) w₀ a a') = 0 := by
    rw [← h4]
    push_cast
    ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hpn)

omit hp in
theorem Qj_congr {j : ℕ} {w₀ w₁ : ZMod (p ^ (n + 1))} (h : w₀.val % p ^ j = w₁.val % p ^ j)
    (a a' : ι) : Qj B x y w j w₀ a a' = Qj B x y w j w₁ a a' := by
  unfold Qj
  rw [h]

/-- **The weighted child test, with the phase.** For two rows whose difference has order
`p ^ j`, the sum over a class of columns modulo `p ^ (j - 1)` vanishes. -/
theorem sum_phase_eq_zero (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a ≠ a') {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hd : (z a - z a').val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ β ∈ B.filter (fun β => (w β).val % p ^ (j - 1) = w₀.val % p ^ (j - 1)),
      stdAddChar ((z a - z a') * w β) * cc x y a a' β = 0 := by
  classical
  set g := w₀.val % p ^ (j - 1)
  have hpj : p ^ j = p ^ (j - 1) * p := by rw [← pow_succ]; congr 1; lia
  have hjpos : 0 < p ^ (j - 1) := pow_pos hp.out.pos _
  have hlt : ∀ t < p, g + p ^ (j - 1) * t < p ^ j := fun t ht => by
    rw [hpj]
    have : g < p ^ (j - 1) := Nat.mod_lt _ hjpos
    nlinarith
  have hltN : ∀ t < p, g + p ^ (j - 1) * t < p ^ (n + 1) := fun t ht =>
    lt_of_lt_of_le (hlt t ht) (Nat.pow_le_pow_right hp.out.pos hjn)
  set wt : ℕ → ZMod (p ^ (n + 1)) := fun t => ((g + p ^ (j - 1) * t : ℕ) : ZMod (p ^ (n + 1)))
  have hwt : ∀ t < p, (wt t).val = g + p ^ (j - 1) * t := fun t ht => by
    simp only [wt, ZMod.val_natCast, Nat.mod_eq_of_lt (hltN t ht)]
  -- the digit of index `j - 1`
  set dig : κ → ℕ := fun β => (w β).val / p ^ (j - 1) % p
  have hsplit : ∀ β, (w β).val % p ^ j = (w β).val % p ^ (j - 1) + p ^ (j - 1) * dig β :=
    fun β => by rw [hpj, Nat.mod_mul]
  have hclass : ∀ t < p, (B.filter fun β => (w β).val % p ^ (j - 1) = g).filter
      (fun β => dig β = t) = B.filter fun β => (w β).val % p ^ j = (wt t).val % p ^ j := by
    intro t ht
    ext β
    simp only [Finset.mem_filter]
    rw [hwt t ht, Nat.mod_eq_of_lt (hlt t ht), hsplit β]
    constructor
    · rintro ⟨⟨hβ, h1⟩, h2⟩
      exact ⟨hβ, by rw [h1, h2]⟩
    · rintro ⟨hβ, h1⟩
      have h3 : (w β).val % p ^ (j - 1) = g := by
        have := congrArg (· % p ^ (j - 1)) h1
        simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at this
        rw [this]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ hjpos)
      refine ⟨⟨hβ, h3⟩, ?_⟩
      rw [h3] at h1
      exact Nat.eq_of_mul_eq_mul_left hjpos (Nat.add_left_cancel h1)
  have hphase : ∀ t < p, ∀ β, (w β).val % p ^ j = (wt t).val % p ^ j →
      stdAddChar ((z a - z a') * w β) = stdAddChar ((z a - z a') * wt t) := by
    intro t _ β hβ
    have : (z a - z a') * (w β - wt t) = 0 :=
      (mul_eq_zero_iff_of_val hjn hd hdp _).2 ((dvd_val_sub_iff (pow_dvd_pow p hjn) _ _).2 hβ)
    rw [show (z a - z a') * w β = (z a - z a') * wt t by linear_combination this]
  have hQ : ∀ t < p, (p : ℂ) * Qj B x y w j (wt t) a a' = Qj B x y w (j - 1) w₀ a a' := by
    intro t ht
    rw [mul_Qj_eq hrow ha ha' haa hj1 hjn hd hdp]
    refine Qj_congr ?_ a a'
    rw [hwt t ht, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hsum : (p : ℂ) * ∑ β ∈ B.filter (fun β => (w β).val % p ^ (j - 1) = g),
      stdAddChar ((z a - z a') * w β) * cc x y a a' β =
        Qj B x y w (j - 1) w₀ a a' * ∑ t ∈ Finset.range p, stdAddChar ((z a - z a') * wt t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := B.filter fun β => (w β).val % p ^ (j - 1) = g)
      (t := Finset.range p) (g := dig) (fun β _ => Finset.mem_range.2 (Nat.mod_lt _ hp.out.pos)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    rw [hclass t ht', Finset.sum_congr rfl fun β hβ => by
      rw [hphase t ht' β (Finset.mem_filter.1 hβ).2], ← Finset.mul_sum, ← hQ t ht', Qj]
    ring
  have hzero : ∑ t ∈ Finset.range p, stdAddChar ((z a - z a') * wt t) = 0 := by
    have h1 : ∀ t, stdAddChar ((z a - z a') * wt t) = stdAddChar ((z a - z a') * (g : ZMod _)) *
        stdAddChar (t • ((z a - z a') * ((p ^ (j - 1) : ℕ) : ZMod (p ^ (n + 1))))) := by
      intro t
      rw [← AddChar.map_add_eq_mul, nsmul_eq_mul]
      congr 1
      simp only [wt]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.mul_sum, sum_range_stdAddChar_nsmul]
    · rw [ite_eq_right]
      · ring
      · intro h3
        have := (mul_eq_zero_iff_of_val hjn hd hdp _).1 h3
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le
          (Nat.pow_lt_pow_right hp.out.one_lt (by lia)) (Nat.pow_le_pow_right hp.out.pos hjn))]
          at this
        exact absurd (Nat.le_of_dvd hjpos this) (not_le.2 (Nat.pow_lt_pow_right hp.out.one_lt
          (by lia)))
    · rw [nsmul_eq_mul, show (p : ZMod (p ^ (n + 1))) * ((z a - z a') *
          ((p ^ (j - 1) : ℕ) : ZMod (p ^ (n + 1)))) =
          (z a - z a') * ((p ^ j : ℕ) : ZMod (p ^ (n + 1))) by rw [hpj]; push_cast; ring,
        mul_eq_zero_iff_of_val hjn hd hdp, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow p hjn)).2 dvd_rfl
  rw [hzero, mul_zero] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left hp0

end Child

end LevelMatching

end TilingCanons
