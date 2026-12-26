module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSizeSq

/-!
# Fuglede's conjecture on `2^a · p · q²` pulses (`p < q` odd primes, `2^(a-1) < q`)

Generalizes `SpectralOddSizeSq.lean` (`2³ · 3 · q²`) to the three-parameter family
`2^a · p · q²` whenever `p < q` are odd primes and `2 ^ (a - 1) < q` (in particular, all
`2³ · p · q²` with `p < q` odd primes, all `2⁴ · p · q²` with `q ≥ 11`, etc.), with **no case
trees and no Farkas certificates**:

1. `TilingCanons.complement_pow_two_mul_odd`: for any `a : ℕ`, odd `r`, `j ≤ a`, and
   `Y₀ : Finset (ZMod (2^a * r))`, there is a common complement `D` of size `2^(a - j)` for all
   sets `X` of size `r * 2^j` with spectrum `Y₀`. Built explicitly as the binary-digit standard set
   on any `a - j` missing 2-power levels of `Y₀`.
2. `TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq`: for all `a : ℕ` and odd primes
   `p < q` with `2^a < 2 * q`, Fuglede's conjecture holds on `2^a * p * q²` pulses.
   - `k = p * q` via `exists_isTiling_of_card_eq_mul_prime_sq` (already proved for all `a, r < q`).
   - `k = p * q * 2^j` (`1 ≤ j < a`) via two-digit erasure + `complement_pow_two_mul_odd`.
   - `k = p * q * m` with `m ≥ 2` not a power of `2` ruled out by `card_dvd_of_twoDigits`
     (since `p * m ∤ 2^a * p` and `2^a * p < q * (p * m)` from `2^a < 2 * q`).
   - All other sizes via `SpectralUnusedPrimePower`, `SpectralCofactorClasses`, and
     `SpectralTwoPrimes`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **Common complement in `ℤ/(2^a · r)`** (`r` odd) for all sets of size `r · 2^j` (`j ≤ a`)
sharing a given spectrum `Y₀`, of size `2^(a - j)`. -/
theorem complement_pow_two_mul_odd {a r j : ℕ} [NeZero (2 ^ a * r)]
    (hr_odd : ¬ 2 ∣ r) (hr_pos : 0 < r) (hj : j ≤ a) (Y₀ : Finset (ZMod (2 ^ a * r))) :
    ∃ D : Finset (ZMod (2 ^ a * r)), D.card * (r * 2 ^ j) = 2 ^ a * r ∧
      ∀ X : Finset (ZMod (2 ^ a * r)), ZMod.IsSpectralPair X Y₀ → X.card = r * 2 ^ j →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  let L : Finset ℕ := (Finset.Icc 1 a).filter fun i => ¬ cyclotomic (2 ^ i) ℤ ∣ setMaskPoly Y₀
  -- Define the binary-digit embedding `s ↦ r * ∑ i ∈ s, 2^(a - i)`.
  let fNat : Finset ℕ → ℕ := fun s => r * ∑ i ∈ s, 2 ^ (a - i)
  let fZ : Finset ℕ → ZMod (2 ^ a * r) := fun s => (fNat s : ZMod (2 ^ a * r))
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ t iht => rw [Finset.sum_range_succ, pow_succ]; omega
  have hsum_lt : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 a → ∑ i ∈ s, 2 ^ (a - i) < 2 ^ a := by
    intro s hs
    have hsub : s.image (fun i => a - i) ⊆ Finset.range a := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      have hi' := Finset.mem_Icc.1 (hs hi)
      exact Finset.mem_range.2 (by omega)
    have hinj : Set.InjOn (fun i => a - i) (s : Set ℕ) := by
      intro i hi k hk heq
      dsimp only at heq
      have hi' := Finset.mem_Icc.1 (hs hi)
      have hk' := Finset.mem_Icc.1 (hs hk)
      omega
    calc ∑ i ∈ s, 2 ^ (a - i)
        = ∑ k ∈ s.image (fun i => a - i), 2 ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range a, 2 ^ k := Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ a := hgeom a
  have hf_lt : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 a → fNat s < 2 ^ a * r := fun s hs => by
    have := hsum_lt s hs
    dsimp [fNat]
    nlinarith
  -- Uniqueness of binary representations for subsets of `range a`.
  have hbin_inj : ∀ m : ℕ, ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ Finset.range m → s₂ ⊆ Finset.range m →
      ∑ k ∈ s₁, 2 ^ k = ∑ k ∈ s₂, 2 ^ k → s₁ = s₂ := by
    intro m
    induction m with
    | zero =>
      intro s₁ s₂ h₁ h₂ _
      have h1e : s₁ = ∅ := by simpa using h₁
      have h2e : s₂ = ∅ := by simpa using h₂
      rw [h1e, h2e]
    | succ m ih =>
      intro s₁ s₂ h₁ h₂ heq
      have hsum_lt_m : ∀ s : Finset ℕ, s ⊆ Finset.range m → ∑ k ∈ s, 2 ^ k < 2 ^ m := by
        intro s hs
        calc ∑ k ∈ s, 2 ^ k ≤ ∑ k ∈ Finset.range m, 2 ^ k := Finset.sum_le_sum_of_subset hs
          _ < 2 ^ m := hgeom m
      have hsub_erase : ∀ s : Finset ℕ, s ⊆ Finset.range (m + 1) → s.erase m ⊆ Finset.range m := by
        intro s hs x hx
        have hlt := Finset.mem_range.1 (hs (Finset.mem_of_mem_erase hx))
        have hne := (Finset.mem_erase.1 hx).1
        exact Finset.mem_range.2 (by omega)
      have hsplit_s : ∀ s : Finset ℕ, s ⊆ Finset.range (m + 1) →
          ∑ k ∈ s, 2 ^ k = (if m ∈ s then 2 ^ m else 0) + ∑ k ∈ s.erase m, 2 ^ k := by
        intro s _
        by_cases hm : m ∈ s
        · rw [ite_eq_left hm, Finset.add_sum_erase s _ hm]
        · rw [ite_eq_right hm, zero_add, Finset.erase_eq_of_notMem hm]
      have h1_lt := hsum_lt_m (s₁.erase m) (hsub_erase s₁ h₁)
      have h2_lt := hsum_lt_m (s₂.erase m) (hsub_erase s₂ h₂)
      have heq' := heq
      rw [hsplit_s s₁ h₁, hsplit_s s₂ h₂] at heq'
      have hm_iff : m ∈ s₁ ↔ m ∈ s₂ := by
        by_cases hm1 : m ∈ s₁ <;> by_cases hm2 : m ∈ s₂
        · simp [hm1, hm2]
        · simp only [hm1, hm2, ite_true, ite_false, zero_add] at heq'; omega
        · simp only [hm1, hm2, ite_true, ite_false, zero_add] at heq'; omega
        · simp [hm1, hm2]
      have heq_er : ∑ k ∈ s₁.erase m, 2 ^ k = ∑ k ∈ s₂.erase m, 2 ^ k := by
        by_cases hm1 : m ∈ s₁
        · have hm2 := hm_iff.1 hm1
          simp only [hm1, hm2, ite_true] at heq'; omega
        · have hm2 := mt hm_iff.2 hm1
          simp only [hm1, hm2, ite_false, zero_add] at heq'; exact heq'
      have her := ih _ _ (hsub_erase s₁ h₁) (hsub_erase s₂ h₂) heq_er
      ext x
      by_cases hxm : x = m
      · subst hxm; exact hm_iff
      · have := Finset.ext_iff.1 her x
        simpa [Finset.mem_erase, hxm] using this
  have hf_inj : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ Finset.Icc 1 a → s₂ ⊆ Finset.Icc 1 a →
      fZ s₁ = fZ s₂ → s₁ = s₂ := by
    intro s₁ s₂ h₁ h₂ heq
    have hv := congrArg ZMod.val heq
    simp only [fZ, ZMod.val_natCast, Nat.mod_eq_of_lt (hf_lt s₁ h₁),
      Nat.mod_eq_of_lt (hf_lt s₂ h₂)] at hv
    have hsum_eq : ∑ i ∈ s₁, 2 ^ (a - i) = ∑ i ∈ s₂, 2 ^ (a - i) :=
      Nat.eq_of_mul_eq_mul_left hr_pos hv
    have hinj1 : Set.InjOn (fun i => a - i) (s₁ : Set ℕ) := fun i hi k hk h => by
      dsimp only at h
      have := Finset.mem_Icc.1 (h₁ hi); have := Finset.mem_Icc.1 (h₁ hk); omega
    have hinj2 : Set.InjOn (fun i => a - i) (s₂ : Set ℕ) := fun i hi k hk h => by
      dsimp only at h
      have := Finset.mem_Icc.1 (h₂ hi); have := Finset.mem_Icc.1 (h₂ hk); omega
    have himg : s₁.image (fun i => a - i) = s₂.image (fun i => a - i) :=
      hbin_inj a _ _
        (fun k hk => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
          have := Finset.mem_Icc.1 (h₁ hi); exact Finset.mem_range.2 (by omega))
        (fun k hk => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
          have := Finset.mem_Icc.1 (h₂ hi); exact Finset.mem_range.2 (by omega))
        (by rw [Finset.sum_image hinj1, Finset.sum_image hinj2, hsum_eq])
    ext i
    constructor
    · intro hi
      have : a - i ∈ s₂.image (fun k => a - k) := himg ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨k, hk, hka⟩ := Finset.mem_image.1 this
      have := Finset.mem_Icc.1 (h₁ hi); have := Finset.mem_Icc.1 (h₂ hk)
      have : k = i := by omega
      rwa [← this]
    · intro hi
      have : a - i ∈ s₁.image (fun k => a - k) := himg.symm ▸ Finset.mem_image_of_mem _ hi
      obtain ⟨k, hk, hka⟩ := Finset.mem_image.1 this
      have := Finset.mem_Icc.1 (h₂ hi); have := Finset.mem_Icc.1 (h₁ hk)
      have : k = i := by omega
      rwa [← this]
  -- If `a - j ≤ L.card`, pick a subset `T ⊆ L` of size `a - j` and take `D = T.powerset.image fZ`.
  by_cases hL : a - j ≤ L.card
  · obtain ⟨T, hTL, hTcard⟩ := Finset.exists_subset_card_eq hL
    have hTsub : T ⊆ Finset.Icc 1 a := hTL.trans (Finset.filter_subset _ _)
    refine ⟨T.powerset.image fZ, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ h =>
          hf_inj s₁ s₂ ((Finset.mem_powerset.1 hs₁).trans hTsub)
            ((Finset.mem_powerset.1 hs₂).trans hTsub) h),
        Finset.card_powerset, hTcard]
      have hpow : 2 ^ (a - j) * 2 ^ j = 2 ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      calc 2 ^ (a - j) * (r * 2 ^ j) = (2 ^ (a - j) * 2 ^ j) * r := by ring
        _ = 2 ^ a * r := by rw [hpow]
    · intro X hXY _ x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ heq
      by_contra hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hd₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.1 hd₂
      have hs₁T : s₁ ⊆ T := Finset.mem_powerset.1 hs₁
      have hs₂T : s₂ ⊆ T := Finset.mem_powerset.1 hs₂
      have hss_ne : s₁ ≠ s₂ := fun hs => hne (sub_eq_zero.1 (by rw [heq, hs, sub_self]))
      -- Take the largest element `i₀` of `symmDiff s₁ s₂`.
      set sd : Finset ℕ := (s₁ \ s₂) ∪ (s₂ \ s₁)
      have hsd_ne : sd.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at he
        exact hss_ne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 he.1)
          (Finset.sdiff_eq_empty_iff_subset.1 he.2))
      set i₀ : ℕ := sd.max' hsd_ne
      have hi₀_mem : i₀ ∈ sd := Finset.max'_mem sd hsd_ne
      have hi₀_T : i₀ ∈ T := by
        rcases Finset.mem_union.1 hi₀_mem with h | h
        · exact hs₁T (Finset.mem_sdiff.1 h).1
        · exact hs₂T (Finset.mem_sdiff.1 h).1
      have hi₀_Icc := Finset.mem_Icc.1 (hTsub hi₀_T)
      have hi₀_L : ¬ cyclotomic (2 ^ i₀) ℤ ∣ setMaskPoly Y₀ := (Finset.mem_filter.1 (hTL hi₀_T)).2
      -- Compute the 2-adic order of `fNat s₁ - fNat s₂` as `k = a - i₀`.
      set k := a - i₀
      have hdiff_val : ∃ u : ℤ, ¬ (2 : ℤ) ∣ u ∧
          (fNat s₁ : ℤ) - (fNat s₂ : ℤ) = (2 ^ k : ℤ) * ((r : ℤ) * u) := by
        have hsum_diff : (∑ i ∈ s₁, (2 ^ (a - i) : ℤ)) - (∑ i ∈ s₂, (2 ^ (a - i) : ℤ)) =
            (∑ i ∈ s₁ \ s₂, (2 ^ (a - i) : ℤ)) - (∑ i ∈ s₂ \ s₁, (2 ^ (a - i) : ℤ)) := by
          have h1 := Finset.sum_sdiff (s₁ := s₁ ∩ s₂) (s₂ := s₁) Finset.inter_subset_left (f := fun i => (2 ^ (a - i) : ℤ))
          have h2 := Finset.sum_sdiff (s₁ := s₁ ∩ s₂) (s₂ := s₂) Finset.inter_subset_right (f := fun i => (2 ^ (a - i) : ℤ))
          have hs1 : s₁ \ (s₁ ∩ s₂) = s₁ \ s₂ := by ext x; simp
          have hs2 : s₂ \ (s₁ ∩ s₂) = s₂ \ s₁ := by ext x; simp
          rw [hs1] at h1; rw [hs2] at h2
          linarith
        have hsd_sub : ∀ i ∈ sd, i ≤ i₀ := fun i hi => Finset.le_max' sd i hi
        have hrest_dvd : ∀ s : Finset ℕ, s ⊆ sd → i₀ ∉ s →
            (2 ^ (k + 1) : ℤ) ∣ ∑ i ∈ s, (2 ^ (a - i) : ℤ) := by
          intro s hs hni
          refine Finset.dvd_sum fun i hi => ?_
          have hle := hsd_sub i (hs hi)
          have hne_i : i ≠ i₀ := fun h => hni (h ▸ hi)
          have hlt_i : i < i₀ := lt_of_le_of_ne hle hne_i
          have : k + 1 ≤ a - i := by omega
          exact pow_dvd_pow (2 : ℤ) this
        rcases Finset.mem_union.1 hi₀_mem with h12 | h21
        · have hnot21 : i₀ ∉ s₂ \ s₁ := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 h12).1
          obtain ⟨q₁, hq₁⟩ := hrest_dvd ((s₁ \ s₂).erase i₀)
            ((Finset.erase_subset _ _).trans Finset.subset_union_left) (Finset.notMem_erase _ _)
          obtain ⟨q₂, hq₂⟩ := hrest_dvd (s₂ \ s₁) Finset.subset_union_right hnot21
          refine ⟨1 + 2 * (q₁ - q₂), by omega, ?_⟩
          have hsplit := Finset.add_sum_erase (s₁ \ s₂) (fun i => (2 ^ (a - i) : ℤ)) h12
          dsimp [fNat]; push_cast
          rw [← mul_sub, hsum_diff, ← hsplit, hq₁, hq₂]
          ring
        · have hnot12 : i₀ ∉ s₁ \ s₂ := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 h21).1
          obtain ⟨q₁, hq₁⟩ := hrest_dvd (s₁ \ s₂) Finset.subset_union_left hnot12
          obtain ⟨q₂, hq₂⟩ := hrest_dvd ((s₂ \ s₁).erase i₀)
            ((Finset.erase_subset _ _).trans Finset.subset_union_right) (Finset.notMem_erase _ _)
          refine ⟨-1 + 2 * (q₁ - q₂), by omega, ?_⟩
          have hsplit := Finset.add_sum_erase (s₂ \ s₁) (fun i => (2 ^ (a - i) : ℤ)) h21
          dsimp [fNat]; push_cast
          rw [← mul_sub, hsum_diff, ← hsplit, hq₁, hq₂]
          ring
      obtain ⟨u, hu_odd, hdu⟩ := hdiff_val
      have hgcd_eq : Nat.gcd (fZ s₁ - fZ s₂).val (2 ^ a * r) = r * 2 ^ k := by
        have hM_eq : 2 ^ a * r = 2 ^ a * r := rfl
        have hval_dvd : ∀ d : ℕ, d ∣ 2 ^ a * r → (d ∣ (fZ s₁ - fZ s₂).val ↔ (d : ℤ) ∣ (fNat s₁ : ℤ) - (fNat s₂ : ℤ)) := by
          intro d hd
          have hcast : ((fZ s₁ - fZ s₂).val : ℤ) ≡ (fNat s₁ : ℤ) - (fNat s₂ : ℤ) [ZMOD ((2 ^ a * r : ℕ) : ℤ)] :=
            (ZMod.intCast_eq_intCast_iff _ _ (2 ^ a * r)).1 (by
              simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, fZ])
          have hsub : (d : ℤ) ∣ (fNat s₁ : ℤ) - (fNat s₂ : ℤ) - ((fZ s₁ - fZ s₂).val : ℤ) :=
            Int.modEq_iff_dvd.1 (hcast.of_dvd (Int.natCast_dvd_natCast.2 hd))
          constructor
          · intro h
            have h1 : (d : ℤ) ∣ ((fZ s₁ - fZ s₂).val : ℤ) := Int.natCast_dvd_natCast.2 h
            simpa using dvd_add hsub h1
          · intro h
            have h1 : (d : ℤ) ∣ ((fZ s₁ - fZ s₂).val : ℤ) := by
              have := dvd_sub h hsub; simpa using this
            exact Int.natCast_dvd_natCast.1 h1
        apply Nat.dvd_antisymm
        · -- Show `gcd ∣ r * 2^k` by showing `(2^(k+1) ∤ gcd)` and writing `gcd ∣ 2^a * r`.
          have hgM : Nat.gcd (fZ s₁ - fZ s₂).val (2 ^ a * r) ∣ 2 ^ a * r := Nat.gcd_dvd_right _ _
          have h2k1_dvd : 2 ^ (k + 1) ∣ 2 ^ a * r := (pow_dvd_pow 2 (by omega : k + 1 ≤ a)).trans ⟨r, rfl⟩
          have hnot : ¬ 2 ^ (k + 1) ∣ Nat.gcd (fZ s₁ - fZ s₂).val (2 ^ a * r) := by
            intro hd
            have h1 := (hval_dvd _ h2k1_dvd).1 (hd.trans (Nat.gcd_dvd_left _ _))
            rw [hdu, pow_succ] at h1
            have h2ru : (2 : ℤ) ∣ (r : ℤ) * u := by
              have hne : (2 ^ k : ℤ) ≠ 0 := by positivity
              exact (mul_dvd_mul_iff_left hne).1 h1
            rcases Int.prime_two.dvd_mul.1 h2ru with h2r | h2u
            · exact hr_odd (Int.natCast_dvd_natCast.1 h2r)
            · exact hu_odd h2u
          have hg_dvd_r2k : ∀ g, g ∣ 2 ^ a * r → ¬ 2 ^ (k + 1) ∣ g → g ∣ r * 2 ^ k := by
            intro g hg hn2
            have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg (by positivity)
            rw [← Nat.factorization_le_iff_dvd hg_pos.ne' (Nat.mul_ne_zero hr_pos.ne' (by positivity))]
            intro q
            by_cases hq : q.Prime
            · by_cases hq2 : q = 2
              · subst hq2
                rw [Nat.factorization_mul hr_pos.ne' (by positivity), add_apply,
                  Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
                have hlt : g.factorization 2 < k + 1 := by
                  by_contra hge; push Not at hge
                  exact hn2 ((Nat.prime_two.pow_dvd_iff_le_factorization hg_pos.ne').2 hge)
                omega
              · have hle := (Nat.factorization_le_iff_dvd hg_pos.ne' (Nat.mul_ne_zero (by positivity) hr_pos.ne')).2 hg q
                rw [Nat.factorization_mul (by positivity) hr_pos.ne', add_apply,
                  Nat.Prime.factorization_pow Nat.prime_two] at hle
                rw [Nat.factorization_mul hr_pos.ne' (by positivity), add_apply,
                  Nat.Prime.factorization_pow Nat.prime_two]
                simpa [hq2] using hle
            · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
          exact hg_dvd_r2k _ hgM hnot
        · refine Nat.dvd_gcd ?_ ?_
          · have hr2k : r * 2 ^ k ∣ 2 ^ a * r := by
              have : 2 ^ k ∣ 2 ^ a := pow_dvd_pow 2 (by omega)
              exact mul_dvd_mul_right this r |> fun h => by rwa [mul_comm]
            rw [hval_dvd _ hr2k, hdu]; push_cast
            exact ⟨u, by ring⟩
          · rw [mul_comm]; exact mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) r
      have hord : (2 ^ a * r) / Nat.gcd (fZ s₁ - fZ s₂).val (2 ^ a * r) = 2 ^ i₀ := by
        rw [hgcd_eq]
        have hM_eq : 2 ^ a * r = (r * 2 ^ k) * 2 ^ i₀ := by
          rw [mul_assoc, ← pow_add, show k + i₀ = a by omega, mul_comm]
        rw [hM_eq, Nat.mul_div_cancel_left _ (Nat.mul_pos hr_pos (by positivity))]
      have hdvd := cyclotomic_dvd_of_isSpectralPair hXY.symm hx₁ hx₂ hne
      rw [heq, hord] at hdvd
      exact hi₀_L hdvd
  · -- Contradiction: `|levels 2 a Y₀| ≤ j`, so `L.card ≥ a - j`.
    have hcard_Icc : a - j ≤ (Finset.Icc 1 a).card := by simp [Nat.card_Icc]
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_Icc
    refine ⟨T.powerset.image fZ, ?_, fun X hXY hX => ?_⟩
    · rw [Finset.card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ h =>
          hf_inj s₁ s₂ ((Finset.mem_powerset.1 hs₁).trans hTsub)
            ((Finset.mem_powerset.1 hs₂).trans hTsub) h),
        Finset.card_powerset, hTcard]
      have hpow : 2 ^ (a - j) * 2 ^ j = 2 ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      calc 2 ^ (a - j) * (r * 2 ^ j) = (2 ^ (a - j) * 2 ^ j) * r := by ring
        _ = 2 ^ a * r := by rw [hpow]
    · exfalso
      have hY : Y₀.card = r * 2 ^ j := hXY.card_eq.symm.trans hX
      have hdvd := pow_card_levels_dvd (n := 2 ^ a * r) (p := 2) (k := a) Nat.prime_two ⟨r, rfl⟩ Y₀
      rw [hY] at hdvd
      have hcop : Nat.Coprime (2 ^ (levels 2 a Y₀).card) r :=
        (Nat.prime_two.coprime_iff_not_dvd.2 hr_odd).pow_left _
      have hdvd' : 2 ^ (levels 2 a Y₀).card ∣ 2 ^ j := hcop.dvd_of_dvd_mul_left hdvd
      have hle_j : (levels 2 a Y₀).card ≤ j := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hdvd'
      have hsub : L = Finset.Icc 1 a \ levels 2 a Y₀ := by
        ext i; simp [L, levels]; tauto
      have hcard_L : L.card + (levels 2 a Y₀).card = a := by
        rw [hsub]
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cyclotomic (2 ^ i) ℤ ∣ setMaskPoly Y₀) (Finset.Icc 1 a))
        simpa [levels, Nat.card_Icc] using this
      omega

/-- **Fuglede's conjecture on `2^a · p · q²` pulses** for all `a : ℕ` and all odd primes
`p < q` with `2^a < 2 · q` (in particular, all `2³ · p · q²` for odd primes `p < q`, all
`2⁴ · p · q²` for `q ≥ 11`, etc.). Zero case trees, zero Farkas certificates. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 2 * q) :
    FugledeOnClock (2 ^ a * p * q ^ 2) := by
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hp_ne_q : p ≠ q := by omega
  have hp_odd : ¬ 2 ∣ p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  have hq_odd : ¬ 2 ∣ q := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd).symm
  have hq_ndp : ¬ q ∣ p := fun hd => hp_ne_q ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm
  have hp_ndq : ¬ p ∣ q := fun hd => hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have hcop_2a_p : Nat.Coprime (2 ^ a) p := (Nat.prime_two.coprime_iff_not_dvd.2 hp_odd).pow_left a
  have hcop_2a_q2 : Nat.Coprime (2 ^ a) (q ^ 2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.2 hq_odd).pow_left a).pow_right 2
  have hcop_p_q2 : Nat.Coprime p (q ^ 2) := (hp.coprime_iff_not_dvd.2 hp_ndq).pow_right 2
  have hcop_q_2ap : q.Coprime (2 ^ a * p) :=
    Nat.Coprime.mul_right
      ((hq.coprime_iff_not_dvd.2 (by intro hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))).pow_right a)
      (hq.coprime_iff_not_dvd.2 hq_ndp)
  have hcop_2a_pq2 : (2 ^ a).Coprime (p * q ^ 2) := Nat.Coprime.mul_right hcop_2a_p hcop_2a_q2
  have hcop_2_pq2 : Nat.Coprime 2 (p * q ^ 2) :=
    Nat.Coprime.mul_right (Nat.prime_two.coprime_iff_not_dvd.2 hp_odd)
      ((Nat.prime_two.coprime_iff_not_dvd.2 hq_odd).pow_right 2)
  have hcop_p_2aq2 : p.Coprime (2 ^ a * q ^ 2) :=
    Nat.Coprime.mul_right hcop_2a_p.symm hcop_p_q2
  have hpf_2ap : Nat.primeFactors (2 ^ a * p) ⊆ {2, p} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h1)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr' hp).1 h2
  have hpf_2aq2 : Nat.primeFactors (2 ^ a * q ^ 2) ⊆ {2, q} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h1)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr' hq).1 (hr'.dvd_of_dvd_pow h2)
  have hpf_n : Nat.primeFactors (2 ^ a * p * q ^ 2) ⊆ {2, p, q} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · rcases hr'.dvd_mul.1 h1 with h11 | h12
      · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h11)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hr' hp).1 h12
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hr' hq).1 (hr'.dvd_of_dvd_pow h2)
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two (by
      have hsub : (Nat.primeFactors (2 ^ a * p * q ^ 2)).filter (fun r => r ^ 2 ∣ 2 ^ a * p * q ^ 2) ⊆ {2, q} := by
        intro r hr
        obtain ⟨hrm, hrd⟩ := Finset.mem_filter.1 hr
        have hrm' := hpf_n hrm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrm' ⊢
        rcases hrm' with rfl | rfl | rfl
        · left; rfl
        · exfalso
          have hpsq : r ^ 2 ∣ r * (2 ^ a * q ^ 2) := by convert hrd using 1; ring
          have hp_2aq2 : r ∣ 2 ^ a * q ^ 2 := by
            obtain ⟨u, hu⟩ := hpsq
            exact ⟨u, by have := hp_pos; nlinarith⟩
          have hd1 : r ∣ Nat.gcd r (2 ^ a * q ^ 2) := Nat.dvd_gcd (dvd_refl r) hp_2aq2
          rw [hcop_p_2aq2] at hd1
          exact hp.not_dvd_one hd1
        · right; rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases hpd : p ∣ A.card
    swap
    · have : NeZero (2 ^ a * q ^ 2) := ⟨by positivity⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := p) (e := 1) (b := 2 ^ a * q ^ 2)
        (by ring) hp hp2 hcop_p_2aq2
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2aq2).trans Finset.card_le_two))
        hA h hpd
    by_cases hqd : q ∣ A.card
    swap
    · have : NeZero (2 ^ a * p) := ⟨by positivity⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 2) (b := 2 ^ a * p)
        (by ring) hq hq2 hcop_q_2ap
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2ap).trans Finset.card_le_two))
        hA h hqd
    by_cases h2ap : 2 ^ a * p ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := q) (k := 2) (r := 2 ^ a * p) (by ring)
        hq (by positivity) hcop_q_2ap hA h h2ap
    by_cases hpq2 : p * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := a) (r := p * q ^ 2) (by ring)
        Nat.prime_two (by positivity) hcop_2_pq2 hA h hpq2
    by_cases h2aq2 : 2 ^ a * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := p) (k := 1) (r := 2 ^ a * q ^ 2) (by ring)
        hp (by positivity) hcop_p_2aq2 hA h h2aq2
    have hpos := hA.card_pos
    have hpq_dvd : p * q ∣ A.card := (hp.coprime_iff_not_dvd.2 hp_ndq).mul_dvd_of_dvd_of_dvd hpd hqd
    obtain ⟨m, hm⟩ := hpq_dvd
    have hq2A : ¬ q ^ 2 ∣ A.card := fun hq2d => hpq2 (hcop_p_q2.mul_dvd_of_dvd_of_dvd hpd hq2d)
    have h2am : ¬ 2 ^ a ∣ m := fun ⟨u, hu⟩ => h2ap ⟨q * u, by rw [hm, hu]; ring⟩
    have hqm : ¬ q ∣ m := fun ⟨u, hu⟩ => hq2A ⟨p * u, by rw [hm, hu]; ring⟩
    have hle_2apq : A.card ≤ (2 ^ a * p) * q := by
      have heq_n : 2 ^ a * p * q ^ 2 = q ^ 2 * (2 ^ a * p) := by ring
      have : NeZero (q ^ 2 * (2 ^ a * p)) := ⟨by positivity⟩
      have hcard_le_q : ∀ y ∈ Finset.range (2 ^ a * p), (B.filter fun b => b.val % (2 ^ a * p) = y).card ≤ q := by
        intro y _
        have hcle : ∀ {M : ℕ} [NeZero M] (hM : M = q ^ 2 * (2 ^ a * p)) {X Y : Finset (ZMod M)},
            ZMod.IsSpectralPair X Y → (¬ q ^ 2 ∣ X.card) →
            (Y.filter fun b => b.val % (2 ^ a * p) = y).card ≤ q := by
          intro M _ hM X Y hXY hnd
          subst hM
          refine (card_class_le (p := q) (k := 2) (r := 2 ^ a * p) hq (by positivity) hcop_q_2ap hXY y).trans ?_
          have hqp := pow_card_levels_dvd (n := q ^ 2 * (2 ^ a * p)) (k := 2) hq ⟨2 ^ a * p, by ring⟩ X
          by_contra h8
          have h10 : 2 ≤ (levels q 2 X).card := by
            by_contra h11
            exact h8 ((Nat.pow_le_pow_right hq.pos (by lia : _ ≤ 1)).trans (by norm_num))
          exact hnd ((pow_dvd_pow q h10).trans hqp)
        exact hcle heq_n h hq2A
      have h4 := card_eq_sum_class_of_dvd (⟨q ^ 2, by ring⟩ : 2 ^ a * p ∣ 2 ^ a * p * q ^ 2) B
      rw [h.card_eq, h4]
      exact (Finset.sum_le_sum hcard_le_q).trans (by simp)
    have hm_le : m ≤ 2 ^ a := by nlinarith [hp_pos, hq_pos]
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      exact hpos.ne' hm
    have hm_lt : m < 2 ^ a := lt_of_le_of_ne hm_le (fun he => h2am ⟨1, by rw [he, mul_one]⟩)
    -- Case `m = 1`: `exists_isTiling_of_card_eq_mul_prime_sq`.
    by_cases hm1 : m = 1
    · exact exists_isTiling_of_card_eq_mul_prime_sq (n := 2 ^ a * p * q ^ 2) (a := a) (r := p) (q := q)
        hq hq2 hp_odd hq_ndp hpq hp.pos rfl h (by rw [hm, hm1, mul_one])
    -- Case `m ≥ 2`: `2^a * p < q * (p * m)` since `2^a < 2 * q ≤ q * m`.
    have hm_ge2 : 2 ≤ m := by omega
    have hnd_pm : ¬ q ∣ p * m := fun hd => (hq.dvd_mul.1 hd).elim hq_ndp hqm
    have hlt_b : 2 ^ a * p < q * (p * m) := by nlinarith [hp.pos, hq.pos]
    have : Fact q.Prime := ⟨hq⟩
    have : NeZero (2 ^ a * p) := ⟨by positivity⟩
    by_cases hpow2 : ∃ j, m = 2 ^ j
    · obtain ⟨j, rfl⟩ := hpow2
      have hj_le : j ≤ a := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hm_le
      exact exists_isTiling_of_twoDigits_of_eq (p := q) (b := 2 ^ a * p) (c := p * 2 ^ j) (by ring)
        hcop_q_2ap hq2 h (by rw [hm]; ring) hnd_pm hlt_b
        (complement_pow_two_mul_odd hp_odd hp.pos hj_le)
    · -- `m` is not a power of 2, so `p * m ∤ 2^a * p`, contradicting `card_dvd_of_twoDigits`.
      exfalso
      have hdvd := card_dvd_of_twoDigits (N := 2 ^ a * p * q ^ 2) (p := q) (b := 2 ^ a * p) (c := p * m)
        (by ring) hcop_q_2ap hq2 h (by rw [hm]; ring) hnd_pm hlt_b
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2ap).trans Finset.card_le_two))
      have hm_dvd_2a : m ∣ 2 ^ a := by
        obtain ⟨u, hu⟩ := hdvd
        exact ⟨u, by have := hp.pos; nlinarith⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm_dvd_2a
      exact hpow2 ⟨j, hj⟩

/-- **Fuglede's conjecture on 600 pulses**, as a corollary of `fugledeOnClock_pow_two_mul_prime_mul_prime_sq`. -/
theorem fugledeOnClock_sixHundred : FugledeOnClock 600 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 5)
    Nat.prime_three Nat.prime_five (by decide) (by norm_num) (by norm_num)

/-- **Fuglede's conjecture on 1176 pulses**, as a corollary of `fugledeOnClock_pow_two_mul_prime_mul_prime_sq`. -/
theorem fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 7)
    Nat.prime_three (by decide : Nat.Prime 7) (by decide) (by norm_num) (by norm_num)

end TilingCanons
