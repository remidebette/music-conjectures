module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixtyRows
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixtyBounds
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixty

/-!
# Soundness of the 418 row definitions for 360 pulses, 30 onsets

Maps every `r_{tag} : Farkas.Row` in `SpectralThreeHundredSixtyRows.lean` to its exact
pair-count statement over `vec A B : ℕ → ℝ` using `SpectralPairCounts.lean` and
`SpectralThreeHundredSixtyBounds.lean`.
-/

@[expose] public section

namespace TilingCanons.ThreeHundredSixtySound

open ZMod Polynomial TilingCanons TilingCanons.Farkas TilingCanons.ThreeHundredSixtyCert

/-- Pair-count vector for a spectral pair `(A, B)` in `ℤ/360`: indices `0..22` hold
`pairsGcd A (360 / d)` and indices `23..45` hold `pairsGcd B (360 / d)`. -/
noncomputable def vec (A B : Finset (ZMod 360)) : ℕ → ℝ
  | 0 => (pairsGcd A 180 : ℝ)
  | 1 => (pairsGcd A 120 : ℝ)
  | 2 => (pairsGcd A 90 : ℝ)
  | 3 => (pairsGcd A 72 : ℝ)
  | 4 => (pairsGcd A 60 : ℝ)
  | 5 => (pairsGcd A 45 : ℝ)
  | 6 => (pairsGcd A 40 : ℝ)
  | 7 => (pairsGcd A 36 : ℝ)
  | 8 => (pairsGcd A 30 : ℝ)
  | 9 => (pairsGcd A 24 : ℝ)
  | 10 => (pairsGcd A 20 : ℝ)
  | 11 => (pairsGcd A 18 : ℝ)
  | 12 => (pairsGcd A 15 : ℝ)
  | 13 => (pairsGcd A 12 : ℝ)
  | 14 => (pairsGcd A 10 : ℝ)
  | 15 => (pairsGcd A 9 : ℝ)
  | 16 => (pairsGcd A 8 : ℝ)
  | 17 => (pairsGcd A 6 : ℝ)
  | 18 => (pairsGcd A 5 : ℝ)
  | 19 => (pairsGcd A 4 : ℝ)
  | 20 => (pairsGcd A 3 : ℝ)
  | 21 => (pairsGcd A 2 : ℝ)
  | 22 => (pairsGcd A 1 : ℝ)
  | 23 => (pairsGcd B 180 : ℝ)
  | 24 => (pairsGcd B 120 : ℝ)
  | 25 => (pairsGcd B 90 : ℝ)
  | 26 => (pairsGcd B 72 : ℝ)
  | 27 => (pairsGcd B 60 : ℝ)
  | 28 => (pairsGcd B 45 : ℝ)
  | 29 => (pairsGcd B 40 : ℝ)
  | 30 => (pairsGcd B 36 : ℝ)
  | 31 => (pairsGcd B 30 : ℝ)
  | 32 => (pairsGcd B 24 : ℝ)
  | 33 => (pairsGcd B 20 : ℝ)
  | 34 => (pairsGcd B 18 : ℝ)
  | 35 => (pairsGcd B 15 : ℝ)
  | 36 => (pairsGcd B 12 : ℝ)
  | 37 => (pairsGcd B 10 : ℝ)
  | 38 => (pairsGcd B 9 : ℝ)
  | 39 => (pairsGcd B 8 : ℝ)
  | 40 => (pairsGcd B 6 : ℝ)
  | 41 => (pairsGcd B 5 : ℝ)
  | 42 => (pairsGcd B 4 : ℝ)
  | 43 => (pairsGcd B 3 : ℝ)
  | 44 => (pairsGcd B 2 : ℝ)
  | 45 => (pairsGcd B 1 : ℝ)
  | _ => 0

theorem vec_nonneg (A B : Finset (ZMod 360)) (j : ℕ) : 0 ≤ vec A B j := by
  unfold vec
  split <;> positivity

private lemma pairsDvd_360 (C : Finset (ZMod 360)) {e : ℕ} (he : e ∣ 360) :
    (pairsDvd C e : ℝ) = ∑ g ∈ Nat.divisors 360 with e ∣ g, (pairsGcd C g : ℝ) := by
  exact_mod_cast pairsDvd_eq_sum he C

private lemma pairsGcd_self_360 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast (pairsGcd_self C).trans hC

private lemma sum_pairs_360 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 9 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 5 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ) = 870 := by
  have h1 := pairsDvd_360 C (one_dvd 360)
  rw [pairsDvd_one, hC] at h1
  have hdiv : (Nat.divisors 360).filter (1 ∣ ·) = {360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} := by decide +kernel
  rw [hdiv] at h1
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h1
  have hs := pairsGcd_self_360 hC
  linarith only [h1, hs]

private lemma power_360_eq {C : Finset (ZMod 360)} {e : ℕ} (he : e ∣ 360) :
    ∑ d ∈ e.divisors, power C d = (e : ℝ) * (pairsDvd C e : ℝ) := sum_power he C

private lemma eq_e1 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 = 1 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 9 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 5 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 3 : ℝ) + (pairsGcd C 2 : ℝ) + (pairsGcd C 1 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 1 ∣ 360 by norm_num)
  rw [show Nat.divisors 1 = ({1} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e2 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 = 2 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 4 : ℝ) + (pairsGcd C 2 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 2 ∣ 360 by norm_num)
  rw [show Nat.divisors 2 = ({1, 2} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e3 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 3 = 3 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 9 : ℝ) + (pairsGcd C 6 : ℝ) + (pairsGcd C 3 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 3 ∣ 360 by norm_num)
  rw [show Nat.divisors 3 = ({1, 3} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e4 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 4 = 4 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 8 : ℝ) + (pairsGcd C 4 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 4 ∣ 360 by norm_num)
  rw [show Nat.divisors 4 = ({1, 2, 4} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e5 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 5 = 5 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 15 : ℝ) + (pairsGcd C 10 : ℝ) + (pairsGcd C 5 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 5 ∣ 360 by norm_num)
  rw [show Nat.divisors 5 = ({1, 5} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e6 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 6 = 6 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 12 : ℝ) + (pairsGcd C 6 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 6 ∣ 360 by norm_num)
  rw [show Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e8 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 4 + power C 8 = 8 * (30 + (pairsGcd C 120 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 8 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 8 ∣ 360 by norm_num)
  rw [show Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e9 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 3 + power C 9 = 9 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 18 : ℝ) + (pairsGcd C 9 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 9 ∣ 360 by norm_num)
  rw [show Nat.divisors 9 = ({1, 3, 9} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e10 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 5 + power C 10 = 10 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 20 : ℝ) + (pairsGcd C 10 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 10 ∣ 360 by norm_num)
  rw [show Nat.divisors 10 = ({1, 2, 5, 10} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e12 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 12 = 12 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 24 : ℝ) + (pairsGcd C 12 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 12 ∣ 360 by norm_num)
  rw [show Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e15 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 3 + power C 5 + power C 15 = 15 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 45 : ℝ) + (pairsGcd C 30 : ℝ) + (pairsGcd C 15 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 15 ∣ 360 by norm_num)
  rw [show Nat.divisors 15 = ({1, 3, 5, 15} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e18 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 6 + power C 9 + power C 18 = 18 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 36 : ℝ) + (pairsGcd C 18 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 18 ∣ 360 by norm_num)
  rw [show Nat.divisors 18 = ({1, 2, 3, 6, 9, 18} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e20 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 10 + power C 20 = 20 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 40 : ℝ) + (pairsGcd C 20 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 20 ∣ 360 by norm_num)
  rw [show Nat.divisors 20 = ({1, 2, 4, 5, 10, 20} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e24 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 8 + power C 12 + power C 24 = 24 * (30 + (pairsGcd C 120 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 24 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 24 ∣ 360 by norm_num)
  rw [show Nat.divisors 24 = ({1, 2, 3, 4, 6, 8, 12, 24} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e30 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 5 + power C 6 + power C 10 + power C 15 + power C 30 = 30 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 60 : ℝ) + (pairsGcd C 30 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 30 ∣ 360 by norm_num)
  rw [show Nat.divisors 30 = ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e36 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 9 + power C 12 + power C 18 + power C 36 = 36 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 72 : ℝ) + (pairsGcd C 36 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 36 ∣ 360 by norm_num)
  rw [show Nat.divisors 36 = ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e40 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 4 + power C 5 + power C 8 + power C 10 + power C 20 + power C 40 = 40 * (30 + (pairsGcd C 120 : ℝ) + (pairsGcd C 40 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 40 ∣ 360 by norm_num)
  rw [show Nat.divisors 40 = ({1, 2, 4, 5, 8, 10, 20, 40} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 40 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (40 ∣ ·) = ({360, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e45 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 3 + power C 5 + power C 9 + power C 15 + power C 45 = 45 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 90 : ℝ) + (pairsGcd C 45 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 45 ∣ 360 by norm_num)
  rw [show Nat.divisors 45 = ({1, 3, 5, 9, 15, 45} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 45 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (45 ∣ ·) = ({360, 180, 90, 45} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e60 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 10 + power C 12 + power C 15 + power C 20 + power C 30 + power C 60 = 60 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 120 : ℝ) + (pairsGcd C 60 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 60 ∣ 360 by norm_num)
  rw [show Nat.divisors 60 = ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 60 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (60 ∣ ·) = ({360, 180, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e72 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 6 + power C 8 + power C 9 + power C 12 + power C 18 + power C 24 + power C 36 + power C 72 = 72 * (30 + (pairsGcd C 72 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 72 ∣ 360 by norm_num)
  rw [show Nat.divisors 72 = ({1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 72 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (72 ∣ ·) = ({360, 72} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e90 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 5 + power C 6 + power C 9 + power C 10 + power C 15 + power C 18 + power C 30 + power C 45 + power C 90 = 90 * (30 + (pairsGcd C 180 : ℝ) + (pairsGcd C 90 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 90 ∣ 360 by norm_num)
  rw [show Nat.divisors 90 = ({1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 90 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (90 ∣ ·) = ({360, 180, 90} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e120 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 8 + power C 10 + power C 12 + power C 15 + power C 20 + power C 24 + power C 30 + power C 40 + power C 60 + power C 120 = 120 * (30 + (pairsGcd C 120 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 120 ∣ 360 by norm_num)
  rw [show Nat.divisors 120 = ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 120 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (120 ∣ ·) = ({360, 120} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e180 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 9 + power C 10 + power C 12 + power C 15 + power C 18 + power C 20 + power C 30 + power C 36 + power C 45 + power C 60 + power C 90 + power C 180 = 180 * (30 + (pairsGcd C 180 : ℝ)) := by
  have hp := power_360_eq (C := C) (show 180 ∣ 360 by norm_num)
  rw [show Nat.divisors 180 = ({1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 180 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (180 ∣ ·) = ({360, 180} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  push_cast [hs, hsR] at hd hp ⊢
  linarith only [hp, hd]
private lemma eq_e360 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 1 + power C 2 + power C 3 + power C 4 + power C 5 + power C 6 + power C 8 + power C 9 + power C 10 + power C 12 + power C 15 + power C 18 + power C 20 + power C 24 + power C 30 + power C 36 + power C 40 + power C 45 + power C 60 + power C 72 + power C 90 + power C 120 + power C 180 + power C 360 = 360 * (30) := by
  have hp := power_360_eq (C := C) (show 360 ∣ 360 by norm_num)
  rw [show Nat.divisors 360 = ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360} : Finset ℕ) by decide +kernel] at hp
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
  have hd := pairsDvd_360 C (show 360 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (360 ∣ ·) = ({360} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd C 360 = 30 := (pairsGcd_self C).trans hC
  have hsR : (pairsGcd C 360 : ℝ) = 30 := by exact_mod_cast hs
  rw [hs] at hd; have hdR : (pairsDvd C 360 : ℝ) = 30 := by exact_mod_cast hd
  linarith only [hp, hdR]

private lemma power_form_2 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 2 = 30 + (1 : ℝ) * (pairsGcd C 180 : ℝ) + (1 : ℝ) * (pairsGcd C 120 : ℝ) + (1 : ℝ) * (pairsGcd C 90 : ℝ) + (1 : ℝ) * (pairsGcd C 72 : ℝ) + (1 : ℝ) * (pairsGcd C 60 : ℝ) + (-1 : ℝ) * (pairsGcd C 45 : ℝ) + (1 : ℝ) * (pairsGcd C 40 : ℝ) + (1 : ℝ) * (pairsGcd C 36 : ℝ) + (1 : ℝ) * (pairsGcd C 30 : ℝ) + (1 : ℝ) * (pairsGcd C 24 : ℝ) + (1 : ℝ) * (pairsGcd C 20 : ℝ) + (1 : ℝ) * (pairsGcd C 18 : ℝ) + (-1 : ℝ) * (pairsGcd C 15 : ℝ) + (1 : ℝ) * (pairsGcd C 12 : ℝ) + (1 : ℝ) * (pairsGcd C 10 : ℝ) + (-1 : ℝ) * (pairsGcd C 9 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (1 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-1 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC)
private lemma power_form_3 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 3 = 60 + (2 : ℝ) * (pairsGcd C 180 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (2 : ℝ) * (pairsGcd C 90 : ℝ) + (2 : ℝ) * (pairsGcd C 72 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (2 : ℝ) * (pairsGcd C 45 : ℝ) + (-1 : ℝ) * (pairsGcd C 40 : ℝ) + (2 : ℝ) * (pairsGcd C 36 : ℝ) + (2 : ℝ) * (pairsGcd C 30 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-1 : ℝ) * (pairsGcd C 20 : ℝ) + (2 : ℝ) * (pairsGcd C 18 : ℝ) + (2 : ℝ) * (pairsGcd C 15 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 9 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-1 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e3 hC)
private lemma power_form_4 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 4 = 60 + (2 : ℝ) * (pairsGcd C 180 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (-2 : ℝ) * (pairsGcd C 90 : ℝ) + (2 : ℝ) * (pairsGcd C 72 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (2 : ℝ) * (pairsGcd C 40 : ℝ) + (2 : ℝ) * (pairsGcd C 36 : ℝ) + (-2 : ℝ) * (pairsGcd C 30 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (2 : ℝ) * (pairsGcd C 20 : ℝ) + (-2 : ℝ) * (pairsGcd C 18 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-2 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC)
private lemma power_form_5 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 5 = 120 + (4 : ℝ) * (pairsGcd C 180 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (4 : ℝ) * (pairsGcd C 90 : ℝ) + (-1 : ℝ) * (pairsGcd C 72 : ℝ) + (4 : ℝ) * (pairsGcd C 60 : ℝ) + (4 : ℝ) * (pairsGcd C 45 : ℝ) + (4 : ℝ) * (pairsGcd C 40 : ℝ) + (-1 : ℝ) * (pairsGcd C 36 : ℝ) + (4 : ℝ) * (pairsGcd C 30 : ℝ) + (-1 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 20 : ℝ) + (-1 : ℝ) * (pairsGcd C 18 : ℝ) + (4 : ℝ) * (pairsGcd C 15 : ℝ) + (-1 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 10 : ℝ) + (-1 : ℝ) * (pairsGcd C 9 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (-1 : ℝ) * (pairsGcd C 6 : ℝ) + (4 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (-1 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e5 hC)
private lemma power_form_6 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 6 = 60 + (2 : ℝ) * (pairsGcd C 180 : ℝ) + (2 : ℝ) * (pairsGcd C 120 : ℝ) + (2 : ℝ) * (pairsGcd C 90 : ℝ) + (2 : ℝ) * (pairsGcd C 72 : ℝ) + (2 : ℝ) * (pairsGcd C 60 : ℝ) + (-2 : ℝ) * (pairsGcd C 45 : ℝ) + (-1 : ℝ) * (pairsGcd C 40 : ℝ) + (2 : ℝ) * (pairsGcd C 36 : ℝ) + (2 : ℝ) * (pairsGcd C 30 : ℝ) + (2 : ℝ) * (pairsGcd C 24 : ℝ) + (-1 : ℝ) * (pairsGcd C 20 : ℝ) + (2 : ℝ) * (pairsGcd C 18 : ℝ) + (-2 : ℝ) * (pairsGcd C 15 : ℝ) + (2 : ℝ) * (pairsGcd C 12 : ℝ) + (-1 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 9 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (1 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e3 hC) + (eq_e6 hC)
private lemma power_form_8 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 8 = 120 + (-4 : ℝ) * (pairsGcd C 180 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (4 : ℝ) * (pairsGcd C 72 : ℝ) + (-4 : ℝ) * (pairsGcd C 60 : ℝ) + (4 : ℝ) * (pairsGcd C 40 : ℝ) + (-4 : ℝ) * (pairsGcd C 36 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC)
private lemma power_form_9 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 9 = 180 + (6 : ℝ) * (pairsGcd C 180 : ℝ) + (-3 : ℝ) * (pairsGcd C 120 : ℝ) + (6 : ℝ) * (pairsGcd C 90 : ℝ) + (6 : ℝ) * (pairsGcd C 72 : ℝ) + (-3 : ℝ) * (pairsGcd C 60 : ℝ) + (6 : ℝ) * (pairsGcd C 45 : ℝ) + (6 : ℝ) * (pairsGcd C 36 : ℝ) + (-3 : ℝ) * (pairsGcd C 30 : ℝ) + (-3 : ℝ) * (pairsGcd C 24 : ℝ) + (6 : ℝ) * (pairsGcd C 18 : ℝ) + (-3 : ℝ) * (pairsGcd C 15 : ℝ) + (-3 : ℝ) * (pairsGcd C 12 : ℝ) + (6 : ℝ) * (pairsGcd C 9 : ℝ) + (-3 : ℝ) * (pairsGcd C 6 : ℝ) + (-3 : ℝ) * (pairsGcd C 3 : ℝ) := by
  linear_combination - (eq_e3 hC) + (eq_e9 hC)
private lemma power_form_10 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 10 = 120 + (4 : ℝ) * (pairsGcd C 180 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (4 : ℝ) * (pairsGcd C 90 : ℝ) + (-1 : ℝ) * (pairsGcd C 72 : ℝ) + (4 : ℝ) * (pairsGcd C 60 : ℝ) + (-4 : ℝ) * (pairsGcd C 45 : ℝ) + (4 : ℝ) * (pairsGcd C 40 : ℝ) + (-1 : ℝ) * (pairsGcd C 36 : ℝ) + (4 : ℝ) * (pairsGcd C 30 : ℝ) + (-1 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 20 : ℝ) + (-1 : ℝ) * (pairsGcd C 18 : ℝ) + (-4 : ℝ) * (pairsGcd C 15 : ℝ) + (-1 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 10 : ℝ) + (1 : ℝ) * (pairsGcd C 9 : ℝ) + (-1 : ℝ) * (pairsGcd C 8 : ℝ) + (-1 : ℝ) * (pairsGcd C 6 : ℝ) + (-4 : ℝ) * (pairsGcd C 5 : ℝ) + (-1 : ℝ) * (pairsGcd C 4 : ℝ) + (1 : ℝ) * (pairsGcd C 3 : ℝ) + (-1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e2 hC) - (eq_e5 hC) + (eq_e10 hC)
private lemma power_form_12 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 12 = 120 + (4 : ℝ) * (pairsGcd C 180 : ℝ) + (4 : ℝ) * (pairsGcd C 120 : ℝ) + (-4 : ℝ) * (pairsGcd C 90 : ℝ) + (4 : ℝ) * (pairsGcd C 72 : ℝ) + (4 : ℝ) * (pairsGcd C 60 : ℝ) + (-2 : ℝ) * (pairsGcd C 40 : ℝ) + (4 : ℝ) * (pairsGcd C 36 : ℝ) + (-4 : ℝ) * (pairsGcd C 30 : ℝ) + (4 : ℝ) * (pairsGcd C 24 : ℝ) + (-2 : ℝ) * (pairsGcd C 20 : ℝ) + (-4 : ℝ) * (pairsGcd C 18 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (2 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e6 hC) + (eq_e12 hC)
private lemma power_form_15 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 15 = 240 + (8 : ℝ) * (pairsGcd C 180 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (8 : ℝ) * (pairsGcd C 90 : ℝ) + (-2 : ℝ) * (pairsGcd C 72 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (8 : ℝ) * (pairsGcd C 45 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (-2 : ℝ) * (pairsGcd C 36 : ℝ) + (8 : ℝ) * (pairsGcd C 30 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (-2 : ℝ) * (pairsGcd C 18 : ℝ) + (8 : ℝ) * (pairsGcd C 15 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 9 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (-4 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination (eq_e1 hC) - (eq_e3 hC) - (eq_e5 hC) + (eq_e15 hC)
private lemma power_form_18 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 18 = 180 + (6 : ℝ) * (pairsGcd C 180 : ℝ) + (-3 : ℝ) * (pairsGcd C 120 : ℝ) + (6 : ℝ) * (pairsGcd C 90 : ℝ) + (6 : ℝ) * (pairsGcd C 72 : ℝ) + (-3 : ℝ) * (pairsGcd C 60 : ℝ) + (-6 : ℝ) * (pairsGcd C 45 : ℝ) + (6 : ℝ) * (pairsGcd C 36 : ℝ) + (-3 : ℝ) * (pairsGcd C 30 : ℝ) + (-3 : ℝ) * (pairsGcd C 24 : ℝ) + (6 : ℝ) * (pairsGcd C 18 : ℝ) + (3 : ℝ) * (pairsGcd C 15 : ℝ) + (-3 : ℝ) * (pairsGcd C 12 : ℝ) + (-6 : ℝ) * (pairsGcd C 9 : ℝ) + (-3 : ℝ) * (pairsGcd C 6 : ℝ) + (3 : ℝ) * (pairsGcd C 3 : ℝ) := by
  linear_combination (eq_e3 hC) - (eq_e6 hC) - (eq_e9 hC) + (eq_e18 hC)
private lemma power_form_20 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 20 = 240 + (8 : ℝ) * (pairsGcd C 180 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (-8 : ℝ) * (pairsGcd C 90 : ℝ) + (-2 : ℝ) * (pairsGcd C 72 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (8 : ℝ) * (pairsGcd C 40 : ℝ) + (-2 : ℝ) * (pairsGcd C 36 : ℝ) + (-8 : ℝ) * (pairsGcd C 30 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (8 : ℝ) * (pairsGcd C 20 : ℝ) + (2 : ℝ) * (pairsGcd C 18 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-8 : ℝ) * (pairsGcd C 10 : ℝ) + (-2 : ℝ) * (pairsGcd C 8 : ℝ) + (2 : ℝ) * (pairsGcd C 6 : ℝ) + (-2 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination (eq_e2 hC) - (eq_e4 hC) - (eq_e10 hC) + (eq_e20 hC)
private lemma power_form_24 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 24 = 240 + (-8 : ℝ) * (pairsGcd C 180 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (8 : ℝ) * (pairsGcd C 72 : ℝ) + (-8 : ℝ) * (pairsGcd C 60 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (-8 : ℝ) * (pairsGcd C 36 : ℝ) + (8 : ℝ) * (pairsGcd C 24 : ℝ) + (4 : ℝ) * (pairsGcd C 20 : ℝ) + (-8 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e12 hC) + (eq_e24 hC)
private lemma power_form_30 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 30 = 240 + (8 : ℝ) * (pairsGcd C 180 : ℝ) + (8 : ℝ) * (pairsGcd C 120 : ℝ) + (8 : ℝ) * (pairsGcd C 90 : ℝ) + (-2 : ℝ) * (pairsGcd C 72 : ℝ) + (8 : ℝ) * (pairsGcd C 60 : ℝ) + (-8 : ℝ) * (pairsGcd C 45 : ℝ) + (-4 : ℝ) * (pairsGcd C 40 : ℝ) + (-2 : ℝ) * (pairsGcd C 36 : ℝ) + (8 : ℝ) * (pairsGcd C 30 : ℝ) + (-2 : ℝ) * (pairsGcd C 24 : ℝ) + (-4 : ℝ) * (pairsGcd C 20 : ℝ) + (-2 : ℝ) * (pairsGcd C 18 : ℝ) + (-8 : ℝ) * (pairsGcd C 15 : ℝ) + (-2 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 9 : ℝ) + (1 : ℝ) * (pairsGcd C 8 : ℝ) + (-2 : ℝ) * (pairsGcd C 6 : ℝ) + (4 : ℝ) * (pairsGcd C 5 : ℝ) + (1 : ℝ) * (pairsGcd C 4 : ℝ) + (2 : ℝ) * (pairsGcd C 3 : ℝ) + (1 : ℝ) * (pairsGcd C 2 : ℝ) + (-1 : ℝ) * (pairsGcd C 1 : ℝ) := by
  linear_combination - (eq_e1 hC) + (eq_e2 hC) + (eq_e3 hC) + (eq_e5 hC) - (eq_e6 hC) - (eq_e10 hC) - (eq_e15 hC) + (eq_e30 hC)
private lemma power_form_36 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 36 = 360 + (12 : ℝ) * (pairsGcd C 180 : ℝ) + (-6 : ℝ) * (pairsGcd C 120 : ℝ) + (-12 : ℝ) * (pairsGcd C 90 : ℝ) + (12 : ℝ) * (pairsGcd C 72 : ℝ) + (-6 : ℝ) * (pairsGcd C 60 : ℝ) + (12 : ℝ) * (pairsGcd C 36 : ℝ) + (6 : ℝ) * (pairsGcd C 30 : ℝ) + (-6 : ℝ) * (pairsGcd C 24 : ℝ) + (-12 : ℝ) * (pairsGcd C 18 : ℝ) + (-6 : ℝ) * (pairsGcd C 12 : ℝ) + (6 : ℝ) * (pairsGcd C 6 : ℝ) := by
  linear_combination (eq_e6 hC) - (eq_e12 hC) - (eq_e18 hC) + (eq_e36 hC)
private lemma power_form_40 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 40 = 480 + (-16 : ℝ) * (pairsGcd C 180 : ℝ) + (16 : ℝ) * (pairsGcd C 120 : ℝ) + (-4 : ℝ) * (pairsGcd C 72 : ℝ) + (-16 : ℝ) * (pairsGcd C 60 : ℝ) + (16 : ℝ) * (pairsGcd C 40 : ℝ) + (4 : ℝ) * (pairsGcd C 36 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (-16 : ℝ) * (pairsGcd C 20 : ℝ) + (4 : ℝ) * (pairsGcd C 12 : ℝ) + (-4 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination (eq_e4 hC) - (eq_e8 hC) - (eq_e20 hC) + (eq_e40 hC)
private lemma power_form_45 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 45 = 720 + (24 : ℝ) * (pairsGcd C 180 : ℝ) + (-12 : ℝ) * (pairsGcd C 120 : ℝ) + (24 : ℝ) * (pairsGcd C 90 : ℝ) + (-6 : ℝ) * (pairsGcd C 72 : ℝ) + (-12 : ℝ) * (pairsGcd C 60 : ℝ) + (24 : ℝ) * (pairsGcd C 45 : ℝ) + (-6 : ℝ) * (pairsGcd C 36 : ℝ) + (-12 : ℝ) * (pairsGcd C 30 : ℝ) + (3 : ℝ) * (pairsGcd C 24 : ℝ) + (-6 : ℝ) * (pairsGcd C 18 : ℝ) + (-12 : ℝ) * (pairsGcd C 15 : ℝ) + (3 : ℝ) * (pairsGcd C 12 : ℝ) + (-6 : ℝ) * (pairsGcd C 9 : ℝ) + (3 : ℝ) * (pairsGcd C 6 : ℝ) + (3 : ℝ) * (pairsGcd C 3 : ℝ) := by
  linear_combination (eq_e3 hC) - (eq_e9 hC) - (eq_e15 hC) + (eq_e45 hC)
private lemma power_form_60 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 60 = 480 + (16 : ℝ) * (pairsGcd C 180 : ℝ) + (16 : ℝ) * (pairsGcd C 120 : ℝ) + (-16 : ℝ) * (pairsGcd C 90 : ℝ) + (-4 : ℝ) * (pairsGcd C 72 : ℝ) + (16 : ℝ) * (pairsGcd C 60 : ℝ) + (-8 : ℝ) * (pairsGcd C 40 : ℝ) + (-4 : ℝ) * (pairsGcd C 36 : ℝ) + (-16 : ℝ) * (pairsGcd C 30 : ℝ) + (-4 : ℝ) * (pairsGcd C 24 : ℝ) + (-8 : ℝ) * (pairsGcd C 20 : ℝ) + (4 : ℝ) * (pairsGcd C 18 : ℝ) + (-4 : ℝ) * (pairsGcd C 12 : ℝ) + (8 : ℝ) * (pairsGcd C 10 : ℝ) + (2 : ℝ) * (pairsGcd C 8 : ℝ) + (4 : ℝ) * (pairsGcd C 6 : ℝ) + (2 : ℝ) * (pairsGcd C 4 : ℝ) + (-2 : ℝ) * (pairsGcd C 2 : ℝ) := by
  linear_combination - (eq_e2 hC) + (eq_e4 hC) + (eq_e6 hC) + (eq_e10 hC) - (eq_e12 hC) - (eq_e20 hC) - (eq_e30 hC) + (eq_e60 hC)
private lemma power_form_72 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 72 = 720 + (-24 : ℝ) * (pairsGcd C 180 : ℝ) + (-12 : ℝ) * (pairsGcd C 120 : ℝ) + (24 : ℝ) * (pairsGcd C 72 : ℝ) + (12 : ℝ) * (pairsGcd C 60 : ℝ) + (-24 : ℝ) * (pairsGcd C 36 : ℝ) + (-12 : ℝ) * (pairsGcd C 24 : ℝ) + (12 : ℝ) * (pairsGcd C 12 : ℝ) := by
  linear_combination (eq_e12 hC) - (eq_e24 hC) - (eq_e36 hC) + (eq_e72 hC)
private lemma power_form_90 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 90 = 720 + (24 : ℝ) * (pairsGcd C 180 : ℝ) + (-12 : ℝ) * (pairsGcd C 120 : ℝ) + (24 : ℝ) * (pairsGcd C 90 : ℝ) + (-6 : ℝ) * (pairsGcd C 72 : ℝ) + (-12 : ℝ) * (pairsGcd C 60 : ℝ) + (-24 : ℝ) * (pairsGcd C 45 : ℝ) + (-6 : ℝ) * (pairsGcd C 36 : ℝ) + (-12 : ℝ) * (pairsGcd C 30 : ℝ) + (3 : ℝ) * (pairsGcd C 24 : ℝ) + (-6 : ℝ) * (pairsGcd C 18 : ℝ) + (12 : ℝ) * (pairsGcd C 15 : ℝ) + (3 : ℝ) * (pairsGcd C 12 : ℝ) + (6 : ℝ) * (pairsGcd C 9 : ℝ) + (3 : ℝ) * (pairsGcd C 6 : ℝ) + (-3 : ℝ) * (pairsGcd C 3 : ℝ) := by
  linear_combination - (eq_e3 hC) + (eq_e6 hC) + (eq_e9 hC) + (eq_e15 hC) - (eq_e18 hC) - (eq_e30 hC) - (eq_e45 hC) + (eq_e90 hC)
private lemma power_form_120 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 120 = 960 + (-32 : ℝ) * (pairsGcd C 180 : ℝ) + (32 : ℝ) * (pairsGcd C 120 : ℝ) + (-8 : ℝ) * (pairsGcd C 72 : ℝ) + (-32 : ℝ) * (pairsGcd C 60 : ℝ) + (-16 : ℝ) * (pairsGcd C 40 : ℝ) + (8 : ℝ) * (pairsGcd C 36 : ℝ) + (-8 : ℝ) * (pairsGcd C 24 : ℝ) + (16 : ℝ) * (pairsGcd C 20 : ℝ) + (8 : ℝ) * (pairsGcd C 12 : ℝ) + (4 : ℝ) * (pairsGcd C 8 : ℝ) + (-4 : ℝ) * (pairsGcd C 4 : ℝ) := by
  linear_combination - (eq_e4 hC) + (eq_e8 hC) + (eq_e12 hC) + (eq_e20 hC) - (eq_e24 hC) - (eq_e40 hC) - (eq_e60 hC) + (eq_e120 hC)
private lemma power_form_180 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 180 = 1440 + (48 : ℝ) * (pairsGcd C 180 : ℝ) + (-24 : ℝ) * (pairsGcd C 120 : ℝ) + (-48 : ℝ) * (pairsGcd C 90 : ℝ) + (-12 : ℝ) * (pairsGcd C 72 : ℝ) + (-24 : ℝ) * (pairsGcd C 60 : ℝ) + (-12 : ℝ) * (pairsGcd C 36 : ℝ) + (24 : ℝ) * (pairsGcd C 30 : ℝ) + (6 : ℝ) * (pairsGcd C 24 : ℝ) + (12 : ℝ) * (pairsGcd C 18 : ℝ) + (6 : ℝ) * (pairsGcd C 12 : ℝ) + (-6 : ℝ) * (pairsGcd C 6 : ℝ) := by
  linear_combination - (eq_e6 hC) + (eq_e12 hC) + (eq_e18 hC) + (eq_e30 hC) - (eq_e36 hC) - (eq_e60 hC) - (eq_e90 hC) + (eq_e180 hC)
private lemma power_form_360 {C : Finset (ZMod 360)} (hC : C.card = 30) :
    power C 360 = 2880 + (-96 : ℝ) * (pairsGcd C 180 : ℝ) + (-48 : ℝ) * (pairsGcd C 120 : ℝ) + (-24 : ℝ) * (pairsGcd C 72 : ℝ) + (48 : ℝ) * (pairsGcd C 60 : ℝ) + (24 : ℝ) * (pairsGcd C 36 : ℝ) + (12 : ℝ) * (pairsGcd C 24 : ℝ) + (-12 : ℝ) * (pairsGcd C 12 : ℝ) := by
  linear_combination - (eq_e12 hC) + (eq_e24 hC) + (eq_e36 hC) + (eq_e60 hC) - (eq_e72 hC) - (eq_e120 hC) - (eq_e180 hC) + (eq_e360 hC)

theorem holds_eA12 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA12.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 12) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (78 : ℝ) ≤ (pairsDvd A 12 : ℝ) := by exact_mod_cast hge
  simp only [r_eA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA18 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA18.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 18) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (54 : ℝ) ≤ (pairsDvd A 18 : ℝ) := by exact_mod_cast hge
  simp only [r_eA18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA20 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA20.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 20) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (50 : ℝ) ≤ (pairsDvd A 20 : ℝ) := by exact_mod_cast hge
  simp only [r_eA20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA24 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA24.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 24) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (42 : ℝ) ≤ (pairsDvd A 24 : ℝ) := by exact_mod_cast hge
  simp only [r_eA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA4 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA4.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 4) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (226 : ℝ) ≤ (pairsDvd A 4 : ℝ) := by exact_mod_cast hge
  simp only [r_eA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA8 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA8.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 8) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (114 : ℝ) ≤ (pairsDvd A 8 : ℝ) := by exact_mod_cast hge
  simp only [r_eA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eA9 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_eA9.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 9) (by norm_num) A
  dsimp only at hge; rw [hA] at hge; norm_num at hge
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (102 : ℝ) ≤ (pairsDvd A 9 : ℝ) := by exact_mod_cast hge
  simp only [r_eA9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB12 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB12.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 12) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (78 : ℝ) ≤ (pairsDvd B 12 : ℝ) := by exact_mod_cast hge
  simp only [r_eB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB18 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB18.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 18) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (54 : ℝ) ≤ (pairsDvd B 18 : ℝ) := by exact_mod_cast hge
  simp only [r_eB18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB20 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB20.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 20) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (50 : ℝ) ≤ (pairsDvd B 20 : ℝ) := by exact_mod_cast hge
  simp only [r_eB20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB24 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB24.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 24) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (42 : ℝ) ≤ (pairsDvd B 24 : ℝ) := by exact_mod_cast hge
  simp only [r_eB24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB4 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB4.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 4) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (226 : ℝ) ≤ (pairsDvd B 4 : ℝ) := by exact_mod_cast hge
  simp only [r_eB4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB8 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB8.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 8) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (114 : ℝ) ≤ (pairsDvd B 8 : ℝ) := by exact_mod_cast hge
  simp only [r_eB8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_eB9 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_eB9.holds (vec A B) := by
  have hge := le_pairsDvd_even (n := 360) (s := 9) (by norm_num) B
  dsimp only at hge; rw [hB] at hge; norm_num at hge
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hgeR : (102 : ℝ) ≤ (pairsDvd B 9 : ℝ) := by exact_mod_cast hge
  simp only [r_eB9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hgeR ⊢; linarith only [hd, hgeR]
theorem holds_fA2_1 {A B : Finset (ZMod 360)} (_h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (_hB : B.card = 30) :
    r_fA2_1.holds (vec A B) := by
  have hle : pairsDvd A 180 ≤ 2 * 30 := by
    have h1 := pairsDvd_le_div (n := 360) (m := 2) (by norm_num) A
    rw [show 360 / 2 = 180 by norm_num, hA] at h1; exact h1
  have hd := pairsDvd_360 A (show 180 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (180 ∣ ·) = ({360, 180} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 180 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_fA2_1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fA2_2 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fA2_2.holds (vec A B) := by
  have hle : pairsDvd A 90 ≤ 2 * 30 := by
    have : NeZero (2 ^ 3 * 45) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 2) (k := 3) (r := 45) (by decide) (by norm_num) (by norm_num) h.symm (v := 1) (by rw [hB]; norm_num)
    have hsub : pairsDvd A 90 ≤ pairsDvd A 45 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 45 ∣ 90) (Finset.mem_filter.1 hx).2⟩
    rw [show B.card = 30 from hB] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 A (show 90 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (90 ∣ ·) = ({360, 180, 90} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 90 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_fA2_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fA2_3 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fA2_3.holds (vec A B) := by
  have hle : pairsDvd A 45 ≤ 2 * 30 := by
    have : NeZero (2 ^ 3 * 45) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 2) (k := 3) (r := 45) (by decide) (by norm_num) (by norm_num) h.symm (v := 1) (by rw [hB]; norm_num)
    have hsub : pairsDvd A 45 ≤ pairsDvd A 45 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 45 ∣ 45) (Finset.mem_filter.1 hx).2⟩
    rw [show B.card = 30 from hB] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 A (show 45 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (45 ∣ ·) = ({360, 180, 90, 45} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 45 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_fA2_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fA3_1 {A B : Finset (ZMod 360)} (_h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (_hB : B.card = 30) :
    r_fA3_1.holds (vec A B) := by
  have hle : pairsDvd A 120 ≤ 3 * 30 := by
    have h1 := pairsDvd_le_div (n := 360) (m := 3) (by norm_num) A
    rw [show 360 / 3 = 120 by norm_num, hA] at h1; exact h1
  have hd := pairsDvd_360 A (show 120 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (120 ∣ ·) = ({360, 120} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 120 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_fA3_1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fA3_2 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fA3_2.holds (vec A B) := by
  have hle : pairsDvd A 40 ≤ 3 * 30 := by
    have : NeZero (3 ^ 2 * 40) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 3) (k := 2) (r := 40) (by decide) (by norm_num) (by norm_num) h.symm (v := 1) (by rw [hB]; norm_num)
    have hsub : pairsDvd A 40 ≤ pairsDvd A 40 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 40 ∣ 40) (Finset.mem_filter.1 hx).2⟩
    rw [show B.card = 30 from hB] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 A (show 40 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (40 ∣ ·) = ({360, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 40 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_fA3_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fA5_1 {A B : Finset (ZMod 360)} (_h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (_hB : B.card = 30) :
    r_fA5_1.holds (vec A B) := by
  have hle : pairsDvd A 72 ≤ 5 * 30 := by
    have h1 := pairsDvd_le_div (n := 360) (m := 5) (by norm_num) A
    rw [show 360 / 5 = 72 by norm_num, hA] at h1; exact h1
  have hd := pairsDvd_360 A (show 72 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (72 ∣ ·) = ({360, 72} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 72 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_fA5_1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fB2_2 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fB2_2.holds (vec A B) := by
  have hle : pairsDvd B 90 ≤ 2 * 30 := by
    have : NeZero (2 ^ 3 * 45) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 2) (k := 3) (r := 45) (by decide) (by norm_num) (by norm_num) h (v := 1) (by rw [hA]; norm_num)
    have hsub : pairsDvd B 90 ≤ pairsDvd B 45 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 45 ∣ 90) (Finset.mem_filter.1 hx).2⟩
    rw [show A.card = 30 from hA] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 B (show 90 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (90 ∣ ·) = ({360, 180, 90} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 90 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_fB2_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fB2_3 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fB2_3.holds (vec A B) := by
  have hle : pairsDvd B 45 ≤ 2 * 30 := by
    have : NeZero (2 ^ 3 * 45) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 2) (k := 3) (r := 45) (by decide) (by norm_num) (by norm_num) h (v := 1) (by rw [hA]; norm_num)
    have hsub : pairsDvd B 45 ≤ pairsDvd B 45 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 45 ∣ 45) (Finset.mem_filter.1 hx).2⟩
    rw [show A.card = 30 from hA] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 B (show 45 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (45 ∣ ·) = ({360, 180, 90, 45} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 45 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_fB2_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fB3_1 {A B : Finset (ZMod 360)} (_h : ZMod.IsSpectralPair A B) (_hA : A.card = 30) (hB : B.card = 30) :
    r_fB3_1.holds (vec A B) := by
  have hle : pairsDvd B 120 ≤ 3 * 30 := by
    have h1 := pairsDvd_le_div (n := 360) (m := 3) (by norm_num) B
    rw [show 360 / 3 = 120 by norm_num, hB] at h1; exact h1
  have hd := pairsDvd_360 B (show 120 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (120 ∣ ·) = ({360, 120} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 120 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_fB3_1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fB3_2 {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) (hB : B.card = 30) :
    r_fB3_2.holds (vec A B) := by
  have hle : pairsDvd B 40 ≤ 3 * 30 := by
    have : NeZero (3 ^ 2 * 40) := ⟨by norm_num⟩
    have hc := pairsDvd_le (p := 3) (k := 2) (r := 40) (by decide) (by norm_num) (by norm_num) h (v := 1) (by rw [hA]; norm_num)
    have hsub : pairsDvd B 40 ≤ pairsDvd B 40 := by
      unfold pairsDvd; exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, dvd_trans (by norm_num : 40 ∣ 40) (Finset.mem_filter.1 hx).2⟩
    rw [show A.card = 30 from hA] at hc
    simpa using hsub.trans hc
  have hd := pairsDvd_360 B (show 40 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (40 ∣ ·) = ({360, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 40 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_fB3_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_fB5_1 {A B : Finset (ZMod 360)} (_h : ZMod.IsSpectralPair A B) (_hA : A.card = 30) (hB : B.card = 30) :
    r_fB5_1.holds (vec A B) := by
  have hle : pairsDvd B 72 ≤ 5 * 30 := by
    have h1 := pairsDvd_le_div (n := 360) (m := 5) (by norm_num) B
    rw [show 360 / 5 = 72 by norm_num, hB] at h1; exact h1
  have hd := pairsDvd_360 B (show 72 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (72 ∣ ·) = ({360, 72} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 72 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_fB5_1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_hC0 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({2, 3, 4, 6, 12} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC0.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC0, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 180), Nat.cast_nonneg (α := ℝ) (pairsGcd A 120), Nat.cast_nonneg (α := ℝ) (pairsGcd A 90), Nat.cast_nonneg (α := ℝ) (pairsGcd A 60), Nat.cast_nonneg (α := ℝ) (pairsGcd A 30)]
theorem holds_hC1 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({2, 4, 9, 18, 36} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC1.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC1, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 180), Nat.cast_nonneg (α := ℝ) (pairsGcd A 90), Nat.cast_nonneg (α := ℝ) (pairsGcd A 40), Nat.cast_nonneg (α := ℝ) (pairsGcd A 20), Nat.cast_nonneg (α := ℝ) (pairsGcd A 10)]
theorem holds_hC2 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({2, 3, 6, 8, 24} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC2.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 180), Nat.cast_nonneg (α := ℝ) (pairsGcd A 120), Nat.cast_nonneg (α := ℝ) (pairsGcd A 60), Nat.cast_nonneg (α := ℝ) (pairsGcd A 45), Nat.cast_nonneg (α := ℝ) (pairsGcd A 15)]
theorem holds_hC3 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({2, 8, 9, 18, 72} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC3.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 180), Nat.cast_nonneg (α := ℝ) (pairsGcd A 45), Nat.cast_nonneg (α := ℝ) (pairsGcd A 40), Nat.cast_nonneg (α := ℝ) (pairsGcd A 20), Nat.cast_nonneg (α := ℝ) (pairsGcd A 5)]
theorem holds_hC4 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({3, 4, 8, 12, 24} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC4.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 120), Nat.cast_nonneg (α := ℝ) (pairsGcd A 90), Nat.cast_nonneg (α := ℝ) (pairsGcd A 45), Nat.cast_nonneg (α := ℝ) (pairsGcd A 30), Nat.cast_nonneg (α := ℝ) (pairsGcd A 15)]
theorem holds_hC5 {A B : Finset (ZMod 360)} (hcl : ∃ d ∈ ({4, 8, 9, 36, 72} : Finset ℕ), 2 ≤ pairsGcd A (360 / d)) :
    r_hC5.holds (vec A B) := by
  obtain ⟨d, hd, h2⟩ := hcl
  have h2R : (2 : ℝ) ≤ (pairsGcd A (360 / d) : ℝ) := by exact_mod_cast h2
  simp only [r_hC5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [Nat.cast_nonneg (α := ℝ) (pairsGcd A 90), Nat.cast_nonneg (α := ℝ) (pairsGcd A 45), Nat.cast_nonneg (α := ℝ) (pairsGcd A 40), Nat.cast_nonneg (α := ℝ) (pairsGcd A 10), Nat.cast_nonneg (α := ℝ) (pairsGcd A 5)]
theorem holds_hTA {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_hTA.holds (vec A B) := by
  simp only [r_hTA, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  linarith only [sum_pairs_360 hA]
theorem holds_hTB {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_hTB.holds (vec A B) := by
  simp only [r_hTB, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  linarith only [sum_pairs_360 hB]
theorem holds_pA10 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA10.holds (vec A B) := by
  have h0 := power_nonneg A 10
  rw [power_form_10 hA] at h0
  simp only [r_pA10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA12 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA12.holds (vec A B) := by
  have h0 := power_nonneg A 12
  rw [power_form_12 hA] at h0
  simp only [r_pA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA120 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA120.holds (vec A B) := by
  have h0 := power_nonneg A 120
  rw [power_form_120 hA] at h0
  simp only [r_pA120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA15 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA15.holds (vec A B) := by
  have h0 := power_nonneg A 15
  rw [power_form_15 hA] at h0
  simp only [r_pA15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA18 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA18.holds (vec A B) := by
  have h0 := power_nonneg A 18
  rw [power_form_18 hA] at h0
  simp only [r_pA18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA180 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA180.holds (vec A B) := by
  have h0 := power_nonneg A 180
  rw [power_form_180 hA] at h0
  simp only [r_pA180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA2 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA2.holds (vec A B) := by
  have h0 := power_nonneg A 2
  rw [power_form_2 hA] at h0
  simp only [r_pA2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA20 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA20.holds (vec A B) := by
  have h0 := power_nonneg A 20
  rw [power_form_20 hA] at h0
  simp only [r_pA20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA24 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA24.holds (vec A B) := by
  have h0 := power_nonneg A 24
  rw [power_form_24 hA] at h0
  simp only [r_pA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA3 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA3.holds (vec A B) := by
  have h0 := power_nonneg A 3
  rw [power_form_3 hA] at h0
  simp only [r_pA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA30 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA30.holds (vec A B) := by
  have h0 := power_nonneg A 30
  rw [power_form_30 hA] at h0
  simp only [r_pA30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA36 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA36.holds (vec A B) := by
  have h0 := power_nonneg A 36
  rw [power_form_36 hA] at h0
  simp only [r_pA36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA360 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA360.holds (vec A B) := by
  have h0 := power_nonneg A 360
  rw [power_form_360 hA] at h0
  simp only [r_pA360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA4 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA4.holds (vec A B) := by
  have h0 := power_nonneg A 4
  rw [power_form_4 hA] at h0
  simp only [r_pA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA40 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA40.holds (vec A B) := by
  have h0 := power_nonneg A 40
  rw [power_form_40 hA] at h0
  simp only [r_pA40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA45 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA45.holds (vec A B) := by
  have h0 := power_nonneg A 45
  rw [power_form_45 hA] at h0
  simp only [r_pA45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA5 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA5.holds (vec A B) := by
  have h0 := power_nonneg A 5
  rw [power_form_5 hA] at h0
  simp only [r_pA5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA6 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA6.holds (vec A B) := by
  have h0 := power_nonneg A 6
  rw [power_form_6 hA] at h0
  simp only [r_pA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA60 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA60.holds (vec A B) := by
  have h0 := power_nonneg A 60
  rw [power_form_60 hA] at h0
  simp only [r_pA60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA72 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA72.holds (vec A B) := by
  have h0 := power_nonneg A 72
  rw [power_form_72 hA] at h0
  simp only [r_pA72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA8 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA8.holds (vec A B) := by
  have h0 := power_nonneg A 8
  rw [power_form_8 hA] at h0
  simp only [r_pA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA9 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA9.holds (vec A B) := by
  have h0 := power_nonneg A 9
  rw [power_form_9 hA] at h0
  simp only [r_pA9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pA90 {A B : Finset (ZMod 360)} (hA : A.card = 30) (_hB : B.card = 30) :
    r_pA90.holds (vec A B) := by
  have h0 := power_nonneg A 90
  rw [power_form_90 hA] at h0
  simp only [r_pA90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB10 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB10.holds (vec A B) := by
  have h0 := power_nonneg B 10
  rw [power_form_10 hB] at h0
  simp only [r_pB10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB12 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB12.holds (vec A B) := by
  have h0 := power_nonneg B 12
  rw [power_form_12 hB] at h0
  simp only [r_pB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB120 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB120.holds (vec A B) := by
  have h0 := power_nonneg B 120
  rw [power_form_120 hB] at h0
  simp only [r_pB120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB15 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB15.holds (vec A B) := by
  have h0 := power_nonneg B 15
  rw [power_form_15 hB] at h0
  simp only [r_pB15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB18 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB18.holds (vec A B) := by
  have h0 := power_nonneg B 18
  rw [power_form_18 hB] at h0
  simp only [r_pB18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB180 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB180.holds (vec A B) := by
  have h0 := power_nonneg B 180
  rw [power_form_180 hB] at h0
  simp only [r_pB180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB2 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB2.holds (vec A B) := by
  have h0 := power_nonneg B 2
  rw [power_form_2 hB] at h0
  simp only [r_pB2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB20 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB20.holds (vec A B) := by
  have h0 := power_nonneg B 20
  rw [power_form_20 hB] at h0
  simp only [r_pB20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB24 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB24.holds (vec A B) := by
  have h0 := power_nonneg B 24
  rw [power_form_24 hB] at h0
  simp only [r_pB24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB3 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB3.holds (vec A B) := by
  have h0 := power_nonneg B 3
  rw [power_form_3 hB] at h0
  simp only [r_pB3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB30 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB30.holds (vec A B) := by
  have h0 := power_nonneg B 30
  rw [power_form_30 hB] at h0
  simp only [r_pB30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB36 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB36.holds (vec A B) := by
  have h0 := power_nonneg B 36
  rw [power_form_36 hB] at h0
  simp only [r_pB36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB360 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB360.holds (vec A B) := by
  have h0 := power_nonneg B 360
  rw [power_form_360 hB] at h0
  simp only [r_pB360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB4 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB4.holds (vec A B) := by
  have h0 := power_nonneg B 4
  rw [power_form_4 hB] at h0
  simp only [r_pB4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB40 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB40.holds (vec A B) := by
  have h0 := power_nonneg B 40
  rw [power_form_40 hB] at h0
  simp only [r_pB40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB45 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB45.holds (vec A B) := by
  have h0 := power_nonneg B 45
  rw [power_form_45 hB] at h0
  simp only [r_pB45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB5 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB5.holds (vec A B) := by
  have h0 := power_nonneg B 5
  rw [power_form_5 hB] at h0
  simp only [r_pB5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB6 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB6.holds (vec A B) := by
  have h0 := power_nonneg B 6
  rw [power_form_6 hB] at h0
  simp only [r_pB6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB60 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB60.holds (vec A B) := by
  have h0 := power_nonneg B 60
  rw [power_form_60 hB] at h0
  simp only [r_pB60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB72 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB72.holds (vec A B) := by
  have h0 := power_nonneg B 72
  rw [power_form_72 hB] at h0
  simp only [r_pB72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB8 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB8.holds (vec A B) := by
  have h0 := power_nonneg B 8
  rw [power_form_8 hB] at h0
  simp only [r_pB8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB9 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB9.holds (vec A B) := by
  have h0 := power_nonneg B 9
  rw [power_form_9 hB] at h0
  simp only [r_pB9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_pB90 {A B : Finset (ZMod 360)} (_hA : A.card = 30) (hB : B.card = 30) :
    r_pB90.holds (vec A B) := by
  have h0 := power_nonneg B 90
  rw [power_form_90 hB] at h0
  simp only [r_pB90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 10 ℤ ∣ setMaskPoly A) : r_qA10.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_10 hA] at h0
  simp only [r_qA10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 12 ℤ ∣ setMaskPoly A) : r_qA12.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_12 hA] at h0
  simp only [r_qA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA120 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 120 ℤ ∣ setMaskPoly A) : r_qA120.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_120 hA] at h0
  simp only [r_qA120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA15 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 15 ℤ ∣ setMaskPoly A) : r_qA15.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_15 hA] at h0
  simp only [r_qA15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 18 ℤ ∣ setMaskPoly A) : r_qA18.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_18 hA] at h0
  simp only [r_qA18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA180 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 180 ℤ ∣ setMaskPoly A) : r_qA180.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_180 hA] at h0
  simp only [r_qA180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA2 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 2 ℤ ∣ setMaskPoly A) : r_qA2.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_2 hA] at h0
  simp only [r_qA2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 20 ℤ ∣ setMaskPoly A) : r_qA20.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_20 hA] at h0
  simp only [r_qA20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA24 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 24 ℤ ∣ setMaskPoly A) : r_qA24.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_24 hA] at h0
  simp only [r_qA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 3 ℤ ∣ setMaskPoly A) : r_qA3.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_3 hA] at h0
  simp only [r_qA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA30 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 30 ℤ ∣ setMaskPoly A) : r_qA30.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_30 hA] at h0
  simp only [r_qA30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 36 ℤ ∣ setMaskPoly A) : r_qA36.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_36 hA] at h0
  simp only [r_qA36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA360 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 360 ℤ ∣ setMaskPoly A) : r_qA360.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_360 hA] at h0
  simp only [r_qA360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 4 ℤ ∣ setMaskPoly A) : r_qA4.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_4 hA] at h0
  simp only [r_qA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA40 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 40 ℤ ∣ setMaskPoly A) : r_qA40.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_40 hA] at h0
  simp only [r_qA40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA45 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 45 ℤ ∣ setMaskPoly A) : r_qA45.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_45 hA] at h0
  simp only [r_qA45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 5 ℤ ∣ setMaskPoly A) : r_qA5.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_5 hA] at h0
  simp only [r_qA5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 6 ℤ ∣ setMaskPoly A) : r_qA6.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_6 hA] at h0
  simp only [r_qA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA60 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 60 ℤ ∣ setMaskPoly A) : r_qA60.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_60 hA] at h0
  simp only [r_qA60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA72 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 72 ℤ ∣ setMaskPoly A) : r_qA72.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_72 hA] at h0
  simp only [r_qA72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 8 ℤ ∣ setMaskPoly A) : r_qA8.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_8 hA] at h0
  simp only [r_qA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 9 ℤ ∣ setMaskPoly A) : r_qA9.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_9 hA] at h0
  simp only [r_qA9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qA90 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd : cyclotomic 90 ℤ ∣ setMaskPoly A) : r_qA90.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_90 hA] at h0
  simp only [r_qA90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 10 ℤ ∣ setMaskPoly B) : r_qB10.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_10 hB] at h0
  simp only [r_qB10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 12 ℤ ∣ setMaskPoly B) : r_qB12.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_12 hB] at h0
  simp only [r_qB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB120 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 120 ℤ ∣ setMaskPoly B) : r_qB120.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_120 hB] at h0
  simp only [r_qB120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB15 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 15 ℤ ∣ setMaskPoly B) : r_qB15.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_15 hB] at h0
  simp only [r_qB15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB18 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 18 ℤ ∣ setMaskPoly B) : r_qB18.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_18 hB] at h0
  simp only [r_qB18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB180 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 180 ℤ ∣ setMaskPoly B) : r_qB180.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_180 hB] at h0
  simp only [r_qB180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB2 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 2 ℤ ∣ setMaskPoly B) : r_qB2.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_2 hB] at h0
  simp only [r_qB2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 20 ℤ ∣ setMaskPoly B) : r_qB20.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_20 hB] at h0
  simp only [r_qB20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB24 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 24 ℤ ∣ setMaskPoly B) : r_qB24.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_24 hB] at h0
  simp only [r_qB24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 3 ℤ ∣ setMaskPoly B) : r_qB3.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_3 hB] at h0
  simp only [r_qB3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB30 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 30 ℤ ∣ setMaskPoly B) : r_qB30.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_30 hB] at h0
  simp only [r_qB30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 36 ℤ ∣ setMaskPoly B) : r_qB36.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_36 hB] at h0
  simp only [r_qB36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB360 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 360 ℤ ∣ setMaskPoly B) : r_qB360.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_360 hB] at h0
  simp only [r_qB360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 4 ℤ ∣ setMaskPoly B) : r_qB4.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_4 hB] at h0
  simp only [r_qB4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB40 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 40 ℤ ∣ setMaskPoly B) : r_qB40.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_40 hB] at h0
  simp only [r_qB40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB45 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 45 ℤ ∣ setMaskPoly B) : r_qB45.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_45 hB] at h0
  simp only [r_qB45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 5 ℤ ∣ setMaskPoly B) : r_qB5.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_5 hB] at h0
  simp only [r_qB5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB6 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 6 ℤ ∣ setMaskPoly B) : r_qB6.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_6 hB] at h0
  simp only [r_qB6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB60 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 60 ℤ ∣ setMaskPoly B) : r_qB60.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_60 hB] at h0
  simp only [r_qB60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB72 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 72 ℤ ∣ setMaskPoly B) : r_qB72.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_72 hB] at h0
  simp only [r_qB72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 8 ℤ ∣ setMaskPoly B) : r_qB8.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_8 hB] at h0
  simp only [r_qB8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 9 ℤ ∣ setMaskPoly B) : r_qB9.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_9 hB] at h0
  simp only [r_qB9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_qB90 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd : cyclotomic 90 ℤ ∣ setMaskPoly B) : r_qB90.holds (vec A B) := by
  have h0 := power_eq_zero hd
  rw [power_form_90 hB] at h0
  simp only [r_qB90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, add_zero]
  push_cast at h0 ⊢; linarith only [h0]
theorem holds_rA2_45 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd3 : ∃ i, cyclotomic (2 ^ i * 3) ℤ ∣ setMaskPoly A) (hd5 : ∃ i, cyclotomic (2 ^ i * 5) ℤ ∣ setMaskPoly A) (hd9 : ∃ i, cyclotomic (2 ^ i * 9) ℤ ∣ setMaskPoly A) (hd15 : ∃ i, cyclotomic (2 ^ i * 15) ℤ ∣ setMaskPoly A) (hd45 : ∃ i, cyclotomic (2 ^ i * 45) ℤ ∣ setMaskPoly A) : r_rA2_45.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 2) (s := 45) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 45).erase 1 = ({3, 5, 9, 15, 45} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd5, hd9, hd15, hd45⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 45 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (45 ∣ ·) = ({360, 180, 90, 45} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (60 : ℝ) ≤ (pairsDvd A 45 : ℝ) := by exact_mod_cast (by omega : 60 ≤ pairsDvd A 45)
  simp only [r_rA2_45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA2_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd3 : ∃ i, cyclotomic (2 ^ i * 3) ℤ ∣ setMaskPoly A) (hd9 : ∃ i, cyclotomic (2 ^ i * 9) ℤ ∣ setMaskPoly A) : r_rA2_9.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 2) (s := 9) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = ({3, 9} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd9⟩) (α := 2) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (108 : ℝ) ≤ (pairsDvd A 9 : ℝ) := by exact_mod_cast (by omega : 108 ≤ pairsDvd A 9)
  simp only [r_rA2_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA3_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly A) (hd5 : ∃ i, cyclotomic (3 ^ i * 5) ℤ ∣ setMaskPoly A) (hd10 : ∃ i, cyclotomic (3 ^ i * 10) ℤ ∣ setMaskPoly A) (hd20 : ∃ i, cyclotomic (3 ^ i * 20) ℤ ∣ setMaskPoly A) : r_rA3_20.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 20) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 20).erase 1 = ({2, 4, 5, 10, 20} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd5, hd10, hd20⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (90 : ℝ) ≤ (pairsDvd A 20 : ℝ) := by exact_mod_cast (by omega : 90 ≤ pairsDvd A 20)
  simp only [r_rA3_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA3_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly A) : r_rA3_4.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 4) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 4).erase 1 = ({2, 4} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4⟩) (α := 6) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (234 : ℝ) ≤ (pairsDvd A 4 : ℝ) := by exact_mod_cast (by omega : 234 ≤ pairsDvd A 4)
  simp only [r_rA3_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA3_40 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly A) (hd5 : ∃ i, cyclotomic (3 ^ i * 5) ℤ ∣ setMaskPoly A) (hd8 : ∃ i, cyclotomic (3 ^ i * 8) ℤ ∣ setMaskPoly A) (hd10 : ∃ i, cyclotomic (3 ^ i * 10) ℤ ∣ setMaskPoly A) (hd20 : ∃ i, cyclotomic (3 ^ i * 20) ℤ ∣ setMaskPoly A) (hd40 : ∃ i, cyclotomic (3 ^ i * 40) ℤ ∣ setMaskPoly A) : r_rA3_40.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 40) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 40).erase 1 = ({2, 4, 5, 8, 10, 20, 40} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd5, hd8, hd10, hd20, hd40⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 40 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (40 ∣ ·) = ({360, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (90 : ℝ) ≤ (pairsDvd A 40 : ℝ) := by exact_mod_cast (by omega : 90 ≤ pairsDvd A 40)
  simp only [r_rA3_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA3_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly A) (hd8 : ∃ i, cyclotomic (3 ^ i * 8) ℤ ∣ setMaskPoly A) : r_rA3_8.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 8) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 8).erase 1 = ({2, 4, 8} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd8⟩) (α := 3) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (126 : ℝ) ≤ (pairsDvd A 8 : ℝ) := by exact_mod_cast (by omega : 126 ≤ pairsDvd A 8)
  simp only [r_rA3_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly A) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly A) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly A) : r_rA5_12.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 12) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 12).erase 1 = ({2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd12⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 12 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 12)
  simp only [r_rA5_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly A) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly A) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly A) (hd18 : ∃ i, cyclotomic (5 ^ i * 18) ℤ ∣ setMaskPoly A) : r_rA5_18.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 18) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 18).erase 1 = ({2, 3, 6, 9, 18} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd6, hd9, hd18⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 18 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 18)
  simp only [r_rA5_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_24 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly A) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly A) (hd8 : ∃ i, cyclotomic (5 ^ i * 8) ℤ ∣ setMaskPoly A) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly A) (hd24 : ∃ i, cyclotomic (5 ^ i * 24) ℤ ∣ setMaskPoly A) : r_rA5_24.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 24) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 24).erase 1 = ({2, 3, 4, 6, 8, 12, 24} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd8, hd12, hd24⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 24 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 24)
  simp only [r_rA5_24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly A) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly A) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly A) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly A) (hd18 : ∃ i, cyclotomic (5 ^ i * 18) ℤ ∣ setMaskPoly A) (hd36 : ∃ i, cyclotomic (5 ^ i * 36) ℤ ∣ setMaskPoly A) : r_rA5_36.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 36) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 36).erase 1 = ({2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd9, hd12, hd18, hd36⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 36 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 36)
  simp only [r_rA5_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly A) : r_rA5_4.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 4) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 4).erase 1 = ({2, 4} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4⟩) (α := 5) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (250 : ℝ) ≤ (pairsDvd A 4 : ℝ) := by exact_mod_cast (by omega : 250 ≤ pairsDvd A 4)
  simp only [r_rA5_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly A) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly A) (hd8 : ∃ i, cyclotomic (5 ^ i * 8) ℤ ∣ setMaskPoly A) : r_rA5_8.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 8) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 8).erase 1 = ({2, 4, 8} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd8⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 8 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 8)
  simp only [r_rA5_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rA5_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly A) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly A) : r_rA5_9.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 9) (by decide) (by norm_num) (by norm_num)
    (by rw [hA]; norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = ({3, 9} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd9⟩) (α := 0) (by norm_num)
  rw [hA] at h1; norm_num at h1
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd A 9 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd A 9)
  simp only [r_rA5_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB2_45 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd3 : ∃ i, cyclotomic (2 ^ i * 3) ℤ ∣ setMaskPoly B) (hd5 : ∃ i, cyclotomic (2 ^ i * 5) ℤ ∣ setMaskPoly B) (hd9 : ∃ i, cyclotomic (2 ^ i * 9) ℤ ∣ setMaskPoly B) (hd15 : ∃ i, cyclotomic (2 ^ i * 15) ℤ ∣ setMaskPoly B) (hd45 : ∃ i, cyclotomic (2 ^ i * 45) ℤ ∣ setMaskPoly B) : r_rB2_45.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 2) (s := 45) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 45).erase 1 = ({3, 5, 9, 15, 45} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd5, hd9, hd15, hd45⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 45 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (45 ∣ ·) = ({360, 180, 90, 45} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (60 : ℝ) ≤ (pairsDvd B 45 : ℝ) := by exact_mod_cast (by omega : 60 ≤ pairsDvd B 45)
  simp only [r_rB2_45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB2_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd3 : ∃ i, cyclotomic (2 ^ i * 3) ℤ ∣ setMaskPoly B) (hd9 : ∃ i, cyclotomic (2 ^ i * 9) ℤ ∣ setMaskPoly B) : r_rB2_9.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 2) (s := 9) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = ({3, 9} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd9⟩) (α := 2) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (108 : ℝ) ≤ (pairsDvd B 9 : ℝ) := by exact_mod_cast (by omega : 108 ≤ pairsDvd B 9)
  simp only [r_rB2_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB3_20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly B) (hd5 : ∃ i, cyclotomic (3 ^ i * 5) ℤ ∣ setMaskPoly B) (hd10 : ∃ i, cyclotomic (3 ^ i * 10) ℤ ∣ setMaskPoly B) (hd20 : ∃ i, cyclotomic (3 ^ i * 20) ℤ ∣ setMaskPoly B) : r_rB3_20.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 20) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 20).erase 1 = ({2, 4, 5, 10, 20} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd5, hd10, hd20⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (90 : ℝ) ≤ (pairsDvd B 20 : ℝ) := by exact_mod_cast (by omega : 90 ≤ pairsDvd B 20)
  simp only [r_rB3_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB3_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly B) : r_rB3_4.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 4) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 4).erase 1 = ({2, 4} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4⟩) (α := 6) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (234 : ℝ) ≤ (pairsDvd B 4 : ℝ) := by exact_mod_cast (by omega : 234 ≤ pairsDvd B 4)
  simp only [r_rB3_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB3_40 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly B) (hd5 : ∃ i, cyclotomic (3 ^ i * 5) ℤ ∣ setMaskPoly B) (hd8 : ∃ i, cyclotomic (3 ^ i * 8) ℤ ∣ setMaskPoly B) (hd10 : ∃ i, cyclotomic (3 ^ i * 10) ℤ ∣ setMaskPoly B) (hd20 : ∃ i, cyclotomic (3 ^ i * 20) ℤ ∣ setMaskPoly B) (hd40 : ∃ i, cyclotomic (3 ^ i * 40) ℤ ∣ setMaskPoly B) : r_rB3_40.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 40) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 40).erase 1 = ({2, 4, 5, 8, 10, 20, 40} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd5, hd8, hd10, hd20, hd40⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 40 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (40 ∣ ·) = ({360, 120, 40} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (90 : ℝ) ≤ (pairsDvd B 40 : ℝ) := by exact_mod_cast (by omega : 90 ≤ pairsDvd B 40)
  simp only [r_rB3_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB3_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (3 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (3 ^ i * 4) ℤ ∣ setMaskPoly B) (hd8 : ∃ i, cyclotomic (3 ^ i * 8) ℤ ∣ setMaskPoly B) : r_rB3_8.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 3) (s := 8) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 8).erase 1 = ({2, 4, 8} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd8⟩) (α := 3) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (126 : ℝ) ≤ (pairsDvd B 8 : ℝ) := by exact_mod_cast (by omega : 126 ≤ pairsDvd B 8)
  simp only [r_rB3_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly B) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly B) : r_rB5_12.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 12) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 12).erase 1 = ({2, 3, 4, 6, 12} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd12⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 12 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 12)
  simp only [r_rB5_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_18 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly B) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly B) (hd18 : ∃ i, cyclotomic (5 ^ i * 18) ℤ ∣ setMaskPoly B) : r_rB5_18.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 18) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 18).erase 1 = ({2, 3, 6, 9, 18} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd6, hd9, hd18⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 18 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 18)
  simp only [r_rB5_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_24 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly B) (hd8 : ∃ i, cyclotomic (5 ^ i * 8) ℤ ∣ setMaskPoly B) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly B) (hd24 : ∃ i, cyclotomic (5 ^ i * 24) ℤ ∣ setMaskPoly B) : r_rB5_24.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 24) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 24).erase 1 = ({2, 3, 4, 6, 8, 12, 24} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd8, hd12, hd24⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 24 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 24)
  simp only [r_rB5_24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly B) (hd6 : ∃ i, cyclotomic (5 ^ i * 6) ℤ ∣ setMaskPoly B) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly B) (hd12 : ∃ i, cyclotomic (5 ^ i * 12) ℤ ∣ setMaskPoly B) (hd18 : ∃ i, cyclotomic (5 ^ i * 18) ℤ ∣ setMaskPoly B) (hd36 : ∃ i, cyclotomic (5 ^ i * 36) ℤ ∣ setMaskPoly B) : r_rB5_36.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 36) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 36).erase 1 = ({2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd3, hd4, hd6, hd9, hd12, hd18, hd36⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 36 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 36)
  simp only [r_rB5_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly B) : r_rB5_4.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 4) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 4).erase 1 = ({2, 4} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4⟩) (α := 5) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (250 : ℝ) ≤ (pairsDvd B 4 : ℝ) := by exact_mod_cast (by omega : 250 ≤ pairsDvd B 4)
  simp only [r_rB5_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd2 : ∃ i, cyclotomic (5 ^ i * 2) ℤ ∣ setMaskPoly B) (hd4 : ∃ i, cyclotomic (5 ^ i * 4) ℤ ∣ setMaskPoly B) (hd8 : ∃ i, cyclotomic (5 ^ i * 8) ℤ ∣ setMaskPoly B) : r_rB5_8.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 8) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 8).erase 1 = ({2, 4, 8} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd2, hd4, hd8⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 8 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 8)
  simp only [r_rB5_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_rB5_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hd3 : ∃ i, cyclotomic (5 ^ i * 3) ℤ ∣ setMaskPoly B) (hd9 : ∃ i, cyclotomic (5 ^ i * 9) ℤ ∣ setMaskPoly B) : r_rB5_9.holds (vec A B) := by
  have h1 := le_pairsDvd_add (n := 360) (p := 5) (s := 9) (by decide) (by norm_num) (by norm_num)
    (by rw [hB]; norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = ({3, 9} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hd3, hd9⟩) (α := 0) (by norm_num)
  rw [hB] at h1; norm_num at h1
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have h1R : (150 : ℝ) ≤ (pairsDvd B 9 : ℝ) := by exact_mod_cast (by omega : 150 ≤ pairsDvd B 9)
  simp only [r_rB5_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd h1R ⊢; linarith only [hd, h1R]
theorem holds_sA10_2 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) : r_sA10_2.holds (vec A B) := by
  have : NeZero 10 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 10) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 10).erase 10, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 10 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 10 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 10 = 36 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 36 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA10_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA10_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA10_5.holds (vec A B) := by
  have : NeZero 10 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 10) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 10).erase 10, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 10 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 10 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 10 = 36 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 36 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sA10_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_2_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA120_2_4_8.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 120 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_3_8_24 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz8 : pairsGcd A 45 = 0) (hz24 : pairsGcd A 15 = 0) : r_sA120_3_8_24.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 120 / g ∈ ({3, 8, 24} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_8 | h_24
    · rw [h_3]; exact hz3
    · rw [h_8]; exact hz8
    · rw [h_24]; exact hz24
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_3_8_24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA120_5.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 120 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA120_5_2_10.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {5, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({5, 8} : Finset ℕ)) → 120 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({5, 8} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_5_4_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) : r_sA120_5_4_20.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 120 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA120_5_8_40 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz8 : pairsGcd A 45 = 0) (hz40 : pairsGcd A 9 = 0) : r_sA120_5_8_40.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 120 / g ∈ ({5, 8, 40} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_8 | h_40
    · rw [h_5]; exact hz5
    · rw [h_8]; exact hz8
    · rw [h_40]; exact hz40
  )
  rw [show 360 / 120 = 3 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA120_5_8_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA12_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA12_2_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 12 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 12 = 30 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 30 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA12_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA12_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA12_3.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 12 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 12 = 30 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 30 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA12_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA12_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz4 : pairsGcd A 90 = 0) : r_sA12_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 12 / g ∈ ({4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz4
  )
  rw [show 360 / 12 = 30 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 30 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA12_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA15_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA15_3.holds (vec A B) := by
  have : NeZero 15 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 15) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 15).erase 15, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 15 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 15 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 15 = 24 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 24 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA15_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA15_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA15_5.holds (vec A B) := by
  have : NeZero 15 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 15) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 15).erase 15, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 15 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 15 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 15 = 24 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 24 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA15_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA180_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA180_3_9.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 180 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 180 = 2 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 2 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA180_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA180_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA180_5_2_10.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 180 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 180 = 2 by norm_num, hA, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 2 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA180_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA180_5_4_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) : r_sA180_5_4_20.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 180 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 180 = 2 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 2 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA180_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA180_9_2_18_4_36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz2 : pairsGcd A 180 = 0) (hz18 : pairsGcd A 20 = 0) (hz4 : pairsGcd A 90 = 0) (hz36 : pairsGcd A 10 = 0) : r_sA180_9_2_18_4_36.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {2, 3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({2, 3, 4} : Finset ℕ)) → 180 / g ∈ ({9, 2, 18, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 180 = 2 by norm_num, hA, show ∏ s ∈ ({2, 3, 4} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 2 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA180_9_2_18_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA18_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA18_3.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 18 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 18 = 20 by norm_num, hA, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 20 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA18_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA18_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA18_3_2_6.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {2, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({2, 9} : Finset ℕ)) → 18 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 18 = 20 by norm_num, hA, show ∏ s ∈ ({2, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 20 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA18_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA18_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA18_3_9.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 18 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 18 = 20 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 20 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sA18_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA18_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) : r_sA18_9.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 18 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 18 = 20 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 20 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA18_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA20_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA20_2_4.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 20 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 20 = 18 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 18 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA20_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA20_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz4 : pairsGcd A 90 = 0) : r_sA20_4.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 20 / g ∈ ({4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz4
  )
  rw [show 360 / 20 = 18 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 18 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA20_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA20_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA20_5.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 20 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 20 = 18 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 18 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA20_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA20_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA20_5_2_10.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 20 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 20 = 18 by norm_num, hA, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 18 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sA20_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA24_2_4.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({4, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_2_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA24_2_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_2_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA24_2_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 24 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA24_3.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 24 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA24_3_2_6.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3, 8} : Finset ℕ)) → 24 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({3, 8} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_3_4_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) : r_sA24_3_4_12.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 24 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA24_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA24_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 24 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA24_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA30_2 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) : r_sA30_2.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 30 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 30 = 12 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 12 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA30_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA30_3.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 30 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 30 = 12 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 12 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA30_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA30_3_2_6.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2, 3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 30 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 30 = 12 by norm_num, hA, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 12 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA30_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA30_5.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 30 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 30 = 12 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 12 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA30_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA30_5_2_10.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 30 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 30 = 12 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 12 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA30_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_3_9_2_6_18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) (hz18 : pairsGcd A 20 = 0) : r_sA360_3_9_2_6_18.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 8, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 8, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 2, 6, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_2 | h_6 | h_18
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({3, 8, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_3_9_2_6_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_3_9_4_12_36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) (hz36 : pairsGcd A 10 = 0) : r_sA360_3_9_4_12_36.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 4, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 4, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 4, 12, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_4 | h_12 | h_36
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({3, 4, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_3_9_4_12_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_3_9_8_24_72 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) (hz8 : pairsGcd A 45 = 0) (hz24 : pairsGcd A 15 = 0) (hz72 : pairsGcd A 5 = 0) : r_sA360_3_9_8_24_72.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 3, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 8, 24, 72} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_8 | h_24 | h_72
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_8]; exact hz8
    · rw [h_24]; exact hz24
    · rw [h_72]; exact hz72
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({2, 3, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_3_9_8_24_72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_5_2_10_4_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) : r_sA360_5_2_10_4_20.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {4, 5, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({4, 5, 8} : Finset ℕ)) → 360 / g ∈ ({5, 2, 10, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({4, 5, 8} : Finset ℕ), s.minFac = 20 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_5_2_10_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_5_2_10_8_40 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) (hz8 : pairsGcd A 45 = 0) (hz40 : pairsGcd A 9 = 0) : r_sA360_5_2_10_8_40.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 5, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 5, 8} : Finset ℕ)) → 360 / g ∈ ({5, 2, 10, 8, 40} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10 | h_8 | h_40
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
    · rw [h_8]; exact hz8
    · rw [h_40]; exact hz40
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({2, 5, 8} : Finset ℕ), s.minFac = 20 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_5_2_10_8_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_5_3_15 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz3 : pairsGcd A 120 = 0) (hz15 : pairsGcd A 24 = 0) : r_sA360_5_3_15.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {5, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({5, 9} : Finset ℕ)) → 360 / g ∈ ({5, 3, 15} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_3 | h_15
    · rw [h_5]; exact hz5
    · rw [h_3]; exact hz3
    · rw [h_15]; exact hz15
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({5, 9} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_5_3_15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_5_4_20_8_40 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) (hz8 : pairsGcd A 45 = 0) (hz40 : pairsGcd A 9 = 0) : r_sA360_5_4_20_8_40.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 4, 5} : Finset ℕ)) → 360 / g ∈ ({5, 4, 20, 8, 40} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20 | h_8 | h_40
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
    · rw [h_8]; exact hz8
    · rw [h_40]; exact hz40
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({2, 4, 5} : Finset ℕ), s.minFac = 20 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_5_4_20_8_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA360_5_9_45 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz9 : pairsGcd A 40 = 0) (hz45 : pairsGcd A 8 = 0) : r_sA360_5_9_45.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 5} : Finset ℕ)) → 360 / g ∈ ({5, 9, 45} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_9 | h_45
    · rw [h_5]; exact hz5
    · rw [h_9]; exact hz9
    · rw [h_45]; exact hz45
  )
  rw [show 360 / 360 = 1 by norm_num, hA, show ∏ s ∈ ({3, 5} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 1 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sA360_5_9_45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA36_2_4.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 36 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA36_3.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 36 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA36_3_2_6.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {4, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({4, 9} : Finset ℕ)) → 36 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({4, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_3_2_6_4_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) : r_sA36_3_2_6_4_12.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 4, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 4, 9} : Finset ℕ)) → 36 / g ∈ ({3, 2, 6, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({2, 4, 9} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_3_2_6_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_3_4_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) : r_sA36_3_4_12.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 9} : Finset ℕ)) → 36 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({2, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA36_3_9.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 36 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) : r_sA36_9.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 36 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_9_2_18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz2 : pairsGcd A 180 = 0) (hz18 : pairsGcd A 20 = 0) : r_sA36_9_2_18.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 36 / g ∈ ({9, 2, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_9_2_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA36_9_4_36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz4 : pairsGcd A 90 = 0) (hz36 : pairsGcd A 10 = 0) : r_sA36_9_4_36.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 36 / g ∈ ({9, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 36 = 10 by norm_num, hA, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA36_9_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_2_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA40_2_4_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 40 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_2_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA40_2_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 40 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA40_4_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 40 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA40_5.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 40 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA40_5_2_10.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {5, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({5, 8} : Finset ℕ)) → 40 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({5, 8} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA40_5_4_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) : r_sA40_5_4_20.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 40 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 40 = 9 by norm_num, hA, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 9 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA40_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA45_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA45_3.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 45 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 45 = 8 by norm_num, hA, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 8 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA45_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA45_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA45_3_9.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 45 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 45 = 8 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 8 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA45_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA45_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA45_5.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 45 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 45 = 8 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 8 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sA45_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA60_2_4.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 60 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA60_3.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 60 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA60_3_2_6.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 60 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_3_2_6_4_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) : r_sA60_3_2_6_4_12.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 3, 4} : Finset ℕ)) → 60 / g ∈ ({3, 2, 6, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({2, 3, 4} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_3_2_6_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_3_4_12 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz4 : pairsGcd A 90 = 0) (hz12 : pairsGcd A 30 = 0) : r_sA60_3_4_12.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 60 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA60_5.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 60 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA60_5_2_10.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {4, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 60 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_5_3_15 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz3 : pairsGcd A 120 = 0) (hz15 : pairsGcd A 24 = 0) : r_sA60_5_3_15.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {3, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({3, 5} : Finset ℕ)) → 60 / g ∈ ({5, 3, 15} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_3 | h_15
    · rw [h_5]; exact hz5
    · rw [h_3]; exact hz3
    · rw [h_15]; exact hz15
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({3, 5} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_5_3_15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA60_5_4_20 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz4 : pairsGcd A 90 = 0) (hz20 : pairsGcd A 18 = 0) : r_sA60_5_4_20.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 60 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 60 = 6 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 6 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sA60_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA6_2 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) : r_sA6_2.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 6) (by norm_num) (S := {2}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 6 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 6 = 60 by norm_num, hA, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 60 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (60 ∣ ·) = ({360, 180, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 60 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sA6_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA6_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA6_3.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 6) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 6 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 6 = 60 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 60 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (60 ∣ ·) = ({360, 180, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 60 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sA6_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_2_4 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) : r_sA72_2_4.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({4, 8} : Finset ℕ)) → 72 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({4, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_2_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA72_2_4_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 72 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_2_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz2 : pairsGcd A 180 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA72_2_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 72 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_3 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) : r_sA72_3.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 72 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA72_3_2_6.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {8, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({8, 9} : Finset ℕ)) → 72 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({8, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_3_8_24 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz8 : pairsGcd A 45 = 0) (hz24 : pairsGcd A 15 = 0) : r_sA72_3_8_24.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 9} : Finset ℕ)) → 72 / g ∈ ({3, 8, 24} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_8 | h_24
    · rw [h_3]; exact hz3
    · rw [h_8]; exact hz8
    · rw [h_24]; exact hz24
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({2, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_3_8_24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA72_3_9.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 72 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_4_8 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz4 : pairsGcd A 90 = 0) (hz8 : pairsGcd A 45 = 0) : r_sA72_4_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 72 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) : r_sA72_9.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 72 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_9_2_18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz2 : pairsGcd A 180 = 0) (hz18 : pairsGcd A 20 = 0) : r_sA72_9_2_18.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3, 8}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3, 8} : Finset ℕ)) → 72 / g ∈ ({9, 2, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({3, 8} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_9_2_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA72_9_4_36 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz4 : pairsGcd A 90 = 0) (hz36 : pairsGcd A 10 = 0) : r_sA72_9_4_36.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3, 4}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 72 / g ∈ ({9, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 72 = 5 by norm_num, hA, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sA72_9_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA90_3_2_6 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz2 : pairsGcd A 180 = 0) (hz6 : pairsGcd A 60 = 0) : r_sA90_3_2_6.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {2, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({2, 9} : Finset ℕ)) → 90 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 90 = 4 by norm_num, hA, show ∏ s ∈ ({2, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 4 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA90_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA90_3_9 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz3 : pairsGcd A 120 = 0) (hz9 : pairsGcd A 40 = 0) : r_sA90_3_9.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {3, 9}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 90 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 90 = 4 by norm_num, hA, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 4 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sA90_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA90_5 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) : r_sA90_5.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 90 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 90 = 4 by norm_num, hA, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 4 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sA90_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA90_5_2_10 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz5 : pairsGcd A 72 = 0) (hz2 : pairsGcd A 180 = 0) (hz10 : pairsGcd A 36 = 0) : r_sA90_5_2_10.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {2, 5}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 90 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 90 = 4 by norm_num, hA, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 4 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sA90_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sA90_9_2_18 {A B : Finset (ZMod 360)} (hA : A.card = 30)
    (hz9 : pairsGcd A 40 = 0) (hz2 : pairsGcd A 180 = 0) (hz18 : pairsGcd A 20 = 0) : r_sA90_9_2_18.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {2, 3}) (by decide +kernel) A (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 90 / g ∈ ({9, 2, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 90 = 4 by norm_num, hA, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 A (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd A 360 = 30 := (pairsGcd_self A).trans hA
  have hsR : (pairsGcd A 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd A 4 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sA90_9_2_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB10_2 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) : r_sB10_2.holds (vec A B) := by
  have : NeZero 10 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 10) (by norm_num) (S := {2}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 10).erase 10, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 10 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 10 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 10 = 36 by norm_num, hB, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 36 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB10_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB10_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB10_5.holds (vec A B) := by
  have : NeZero 10 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 10) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 10).erase 10, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 10 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 10 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 10 = 36 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 36 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (36 ∣ ·) = ({360, 180, 72, 36} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 36 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sB10_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_2_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB120_2_4_8.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 120 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_3_4_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) : r_sB120_3_4_12.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 120 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_3_8_24 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz8 : pairsGcd B 45 = 0) (hz24 : pairsGcd B 15 = 0) : r_sB120_3_8_24.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 120 / g ∈ ({3, 8, 24} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_8 | h_24
    · rw [h_3]; exact hz3
    · rw [h_8]; exact hz8
    · rw [h_24]; exact hz24
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_3_8_24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB120_5.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 120 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB120_5_2_10.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {5, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({5, 8} : Finset ℕ)) → 120 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({5, 8} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_5_4_20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz4 : pairsGcd B 90 = 0) (hz20 : pairsGcd B 18 = 0) : r_sB120_5_4_20.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {4, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 120 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB120_5_8_40 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz8 : pairsGcd B 45 = 0) (hz40 : pairsGcd B 9 = 0) : r_sB120_5_8_40.holds (vec A B) := by
  have : NeZero 120 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 120) (by norm_num) (S := {2, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 120).erase 120, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 120 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 120 / g ∈ ({5, 8, 40} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 120 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_8 | h_40
    · rw [h_5]; exact hz5
    · rw [h_8]; exact hz8
    · rw [h_40]; exact hz40
  )
  rw [show 360 / 120 = 3 by norm_num, hB, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 3 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (3 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 36, 30, 24, 18, 15, 12, 9, 6, 3} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 3 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB120_5_8_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB12_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB12_2_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 12 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 12 = 30 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 30 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sB12_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB12_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB12_3.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 12 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 12 = 30 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 30 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB12_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB12_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) : r_sB12_4.holds (vec A B) := by
  have : NeZero 12 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 12) (by norm_num) (S := {2}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 12).erase 12, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 12 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 12 / g ∈ ({4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz4
  )
  rw [show 360 / 12 = 30 by norm_num, hB, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 30 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (30 ∣ ·) = ({360, 180, 120, 90, 60, 30} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 30 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB12_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB15_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB15_3.holds (vec A B) := by
  have : NeZero 15 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 15) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 15).erase 15, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 15 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 15 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 15 = 24 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 24 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB15_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB15_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB15_5.holds (vec A B) := by
  have : NeZero 15 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 15) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 15).erase 15, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 15 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 15 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 15 = 24 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 24 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (24 ∣ ·) = ({360, 120, 72, 24} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 24 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sB15_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_3_2_6_4_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz2 : pairsGcd B 180 = 0) (hz6 : pairsGcd B 60 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) : r_sB180_3_2_6_4_12.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {2, 4, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({2, 4, 9} : Finset ℕ)) → 180 / g ∈ ({3, 2, 6, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({2, 4, 9} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_3_2_6_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB180_3_9.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 180 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB180_5_2_10.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {4, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 180 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_5_3_15 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz3 : pairsGcd B 120 = 0) (hz15 : pairsGcd B 24 = 0) : r_sB180_5_3_15.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {5, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({5, 9} : Finset ℕ)) → 180 / g ∈ ({5, 3, 15} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_3 | h_15
    · rw [h_5]; exact hz5
    · rw [h_3]; exact hz3
    · rw [h_15]; exact hz15
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({5, 9} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_5_3_15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_5_4_20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz4 : pairsGcd B 90 = 0) (hz20 : pairsGcd B 18 = 0) : r_sB180_5_4_20.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {2, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 180 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB180_9_2_18_4_36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz2 : pairsGcd B 180 = 0) (hz18 : pairsGcd B 20 = 0) (hz4 : pairsGcd B 90 = 0) (hz36 : pairsGcd B 10 = 0) : r_sB180_9_2_18_4_36.holds (vec A B) := by
  have : NeZero 180 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 180) (by norm_num) (S := {2, 3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 180).erase 180, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 180 → p ^ (v + 1) ∈ ({2, 3, 4} : Finset ℕ)) → 180 / g ∈ ({9, 2, 18, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 180 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 180 = 2 by norm_num, hB, show ∏ s ∈ ({2, 3, 4} : Finset ℕ), s.minFac = 12 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 2 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (2 ∣ ·) = ({360, 180, 120, 90, 72, 60, 40, 36, 30, 24, 20, 18, 12, 10, 8, 6, 4, 2} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 2 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB180_9_2_18_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB18_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB18_3.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 18 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 18 = 20 by norm_num, hB, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 20 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB18_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB18_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB18_3_9.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 18 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 18 = 20 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 20 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sB18_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB18_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) : r_sB18_9.holds (vec A B) := by
  have : NeZero 18 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 18) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 18).erase 18, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 18 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 18 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 18 = 20 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 20 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (20 ∣ ·) = ({360, 180, 120, 60, 40, 20} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 20 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB18_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB20_2 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) : r_sB20_2.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({4} : Finset ℕ)) → 20 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 20 = 18 by norm_num, hB, show ∏ s ∈ ({4} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 18 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB20_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB20_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB20_2_4.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 20 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 20 = 18 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 18 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB20_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB20_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) : r_sB20_4.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {2}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 20 / g ∈ ({4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz4
  )
  rw [show 360 / 20 = 18 by norm_num, hB, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 18 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB20_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB20_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB20_5.holds (vec A B) := by
  have : NeZero 20 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 20) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 20).erase 20, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 20 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 20 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 20 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 20 = 18 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 18 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (18 ∣ ·) = ({360, 180, 90, 72, 36, 18} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 18 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB20_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB24_2_4.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({4, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_2_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB24_2_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 24 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_2_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB24_2_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 24 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB24_3.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 24 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_3_2_6 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz2 : pairsGcd B 180 = 0) (hz6 : pairsGcd B 60 = 0) : r_sB24_3_2_6.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3, 8} : Finset ℕ)) → 24 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({3, 8} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_3_4_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) : r_sB24_3_4_12.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 24 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB24_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB24_4_8.holds (vec A B) := by
  have : NeZero 24 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 24) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 24).erase 24, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 24 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 24 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 24 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 24 = 15 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 15 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (15 ∣ ·) = ({360, 180, 120, 90, 60, 45, 30, 15} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 15 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB24_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB30_2 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) : r_sB30_2.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 30 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 30 = 12 by norm_num, hB, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 12 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB30_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB30_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB30_3.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 30 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 30 = 12 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 12 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB30_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB30_3_2_6 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz2 : pairsGcd B 180 = 0) (hz6 : pairsGcd B 60 = 0) : r_sB30_3_2_6.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 30 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 30 = 12 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 12 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB30_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB30_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB30_5.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 30 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 30 = 12 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 12 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB30_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB30_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB30_5_2_10.holds (vec A B) := by
  have : NeZero 30 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 30) (by norm_num) (S := {2, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 30).erase 30, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 30 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 30 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 30 = 12 by norm_num, hB, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 12 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (12 ∣ ·) = ({360, 180, 120, 72, 60, 36, 24, 12} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 12 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sB30_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_3_9_2_6_18 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) (hz2 : pairsGcd B 180 = 0) (hz6 : pairsGcd B 60 = 0) (hz18 : pairsGcd B 20 = 0) : r_sB360_3_9_2_6_18.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 8, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 8, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 2, 6, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_2 | h_6 | h_18
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({3, 8, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_3_9_2_6_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_3_9_4_12_36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) (hz36 : pairsGcd B 10 = 0) : r_sB360_3_9_4_12_36.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 4, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 4, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 4, 12, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_4 | h_12 | h_36
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({3, 4, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_3_9_4_12_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_3_9_8_24_72 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) (hz8 : pairsGcd B 45 = 0) (hz24 : pairsGcd B 15 = 0) (hz72 : pairsGcd B 5 = 0) : r_sB360_3_9_8_24_72.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 3, 9} : Finset ℕ)) → 360 / g ∈ ({3, 9, 8, 24, 72} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9 | h_8 | h_24 | h_72
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
    · rw [h_8]; exact hz8
    · rw [h_24]; exact hz24
    · rw [h_72]; exact hz72
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({2, 3, 9} : Finset ℕ), s.minFac = 18 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_3_9_8_24_72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_5_3_15 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz3 : pairsGcd B 120 = 0) (hz15 : pairsGcd B 24 = 0) : r_sB360_5_3_15.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {5, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({5, 9} : Finset ℕ)) → 360 / g ∈ ({5, 3, 15} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_3 | h_15
    · rw [h_5]; exact hz5
    · rw [h_3]; exact hz3
    · rw [h_15]; exact hz15
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({5, 9} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_5_3_15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_5_4_20_8_40 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz4 : pairsGcd B 90 = 0) (hz20 : pairsGcd B 18 = 0) (hz8 : pairsGcd B 45 = 0) (hz40 : pairsGcd B 9 = 0) : r_sB360_5_4_20_8_40.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 4, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 4, 5} : Finset ℕ)) → 360 / g ∈ ({5, 4, 20, 8, 40} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20 | h_8 | h_40
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
    · rw [h_8]; exact hz8
    · rw [h_40]; exact hz40
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({2, 4, 5} : Finset ℕ), s.minFac = 20 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_5_4_20_8_40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_5_9_45 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz9 : pairsGcd B 40 = 0) (hz45 : pairsGcd B 8 = 0) : r_sB360_5_9_45.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {3, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({3, 5} : Finset ℕ)) → 360 / g ∈ ({5, 9, 45} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_9 | h_45
    · rw [h_5]; exact hz5
    · rw [h_9]; exact hz9
    · rw [h_45]; exact hz45
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({3, 5} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_5_9_45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB360_9_2_18_4_36_8_72 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz2 : pairsGcd B 180 = 0) (hz18 : pairsGcd B 20 = 0) (hz4 : pairsGcd B 90 = 0) (hz36 : pairsGcd B 10 = 0) (hz8 : pairsGcd B 45 = 0) (hz72 : pairsGcd B 5 = 0) : r_sB360_9_2_18_4_36_8_72.holds (vec A B) := by
  have : NeZero 360 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 360) (by norm_num) (S := {2, 3, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 360).erase 360, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 360 → p ^ (v + 1) ∈ ({2, 3, 4, 8} : Finset ℕ)) → 360 / g ∈ ({9, 2, 18, 4, 36, 8, 72} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18 | h_4 | h_36 | h_8 | h_72
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
    · rw [h_8]; exact hz8
    · rw [h_72]; exact hz72
  )
  rw [show 360 / 360 = 1 by norm_num, hB, show ∏ s ∈ ({2, 3, 4, 8} : Finset ℕ), s.minFac = 24 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 1 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (1 ∣ ·) = ({360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 1 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB360_9_2_18_4_36_8_72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB36_2_4.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 36 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB36_3.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 36 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_3_4_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) : r_sB36_3_4_12.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 9} : Finset ℕ)) → 36 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({2, 9} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB36_3_9.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 36 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) : r_sB36_9.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 36 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_9_2_18 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz2 : pairsGcd B 180 = 0) (hz18 : pairsGcd B 20 = 0) : r_sB36_9_2_18.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 36 / g ∈ ({9, 2, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_9_2_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB36_9_4_36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz4 : pairsGcd B 90 = 0) (hz36 : pairsGcd B 10 = 0) : r_sB36_9_4_36.holds (vec A B) := by
  have : NeZero 36 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 36) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 36).erase 36, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 36 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 36 / g ∈ ({9, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 36 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 36 = 10 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 10 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (10 ∣ ·) = ({360, 180, 120, 90, 60, 40, 30, 20, 10} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 10 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB36_9_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_2_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB40_2_4_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 40 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_2_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB40_2_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 40 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) : r_sB40_4.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({4} : Finset ℕ)) → 40 / g ∈ ({4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz4
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({4} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (600 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB40_4_8.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 40 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB40_5.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 40 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB40_5_2_10.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {5, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({5, 8} : Finset ℕ)) → 40 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({5, 8} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB40_5_4_20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz4 : pairsGcd B 90 = 0) (hz20 : pairsGcd B 18 = 0) : r_sB40_5_4_20.holds (vec A B) := by
  have : NeZero 40 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 40) (by norm_num) (S := {4, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 40).erase 40, (∀ p ∈ ({2, 5} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 40 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 40 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 40 = {2, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 40 = 9 by norm_num, hB, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 9 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (9 ∣ ·) = ({360, 180, 90, 72, 45, 36, 18, 9} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 9 : ℝ) ≤ (120 : ℝ) := by exact_mod_cast hle
  simp only [r_sB40_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB45_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB45_3_9.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 45 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 45 = 8 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 8 : ℝ) ≤ (150 : ℝ) := by exact_mod_cast hle
  simp only [r_sB45_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB45_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB45_5.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 45 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 45 = 8 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 8 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sB45_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB45_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) : r_sB45_9.holds (vec A B) := by
  have : NeZero 45 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 45) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 45).erase 45, (∀ p ∈ ({3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 45 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 45 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 45 = {3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 45 = 8 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 8 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (8 ∣ ·) = ({360, 120, 72, 40, 24, 8} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 8 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB45_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB60_2_4.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 60 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_3_2_6 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz2 : pairsGcd B 180 = 0) (hz6 : pairsGcd B 60 = 0) : r_sB60_3_2_6.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 60 / g ∈ ({3, 2, 6} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_2 | h_6
    · rw [h_3]; exact hz3
    · rw [h_2]; exact hz2
    · rw [h_6]; exact hz6
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_3_2_6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_3_4_12 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz4 : pairsGcd B 90 = 0) (hz12 : pairsGcd B 30 = 0) : r_sB60_3_4_12.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 60 / g ∈ ({3, 4, 12} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_4 | h_12
    · rw [h_3]; exact hz3
    · rw [h_4]; exact hz4
    · rw [h_12]; exact hz12
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_3_4_12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB60_5.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 60 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB60_5_2_10.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {4, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({4, 5} : Finset ℕ)) → 60 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({4, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB60_5_4_20 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz4 : pairsGcd B 90 = 0) (hz20 : pairsGcd B 18 = 0) : r_sB60_5_4_20.holds (vec A B) := by
  have : NeZero 60 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 60) (by norm_num) (S := {2, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 60).erase 60, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 60 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 60 / g ∈ ({5, 4, 20} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_4 | h_20
    · rw [h_5]; exact hz5
    · rw [h_4]; exact hz4
    · rw [h_20]; exact hz20
  )
  rw [show 360 / 60 = 6 by norm_num, hB, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 6 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (6 ∣ ·) = ({360, 180, 120, 90, 72, 60, 36, 30, 24, 18, 12, 6} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 6 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB60_5_4_20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB6_2 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) : r_sB6_2.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 6) (by norm_num) (S := {2}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({2} : Finset ℕ)) → 6 / g ∈ ({2} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz2
  )
  rw [show 360 / 6 = 60 by norm_num, hB, show ∏ s ∈ ({2} : Finset ℕ), s.minFac = 2 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 60 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (60 ∣ ·) = ({360, 180, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 60 : ℝ) ≤ (90 : ℝ) := by exact_mod_cast hle
  simp only [r_sB6_2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB6_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB6_3.holds (vec A B) := by
  have : NeZero 6 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 6) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 6).erase 6, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 2, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 6 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 6 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 6 = 60 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 60 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (60 ∣ ·) = ({360, 180, 120, 60} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 60 : ℝ) ≤ (60 : ℝ) := by exact_mod_cast hle
  simp only [r_sB6_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_2_4 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) : r_sB72_2_4.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({4, 8} : Finset ℕ)) → 72 / g ∈ ({2, 4} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({4, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_2_4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_2_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB72_2_4_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 4, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 4, 8} : Finset ℕ)) → 72 / g ∈ ({2, 4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_4 | h_8
    · rw [h_2]; exact hz2
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({2, 4, 8} : Finset ℕ), s.minFac = 8 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_2_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_2_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz2 : pairsGcd B 180 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB72_2_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 8}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 8} : Finset ℕ)) → 72 / g ∈ ({2, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_2 | h_8
    · rw [h_2]; exact hz2
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({2, 8} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_2_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_3 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) : r_sB72_3.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({9} : Finset ℕ)) → 72 / g ∈ ({3} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz3
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({9} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB72_3_9.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 72 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (240 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_4_8 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz4 : pairsGcd B 90 = 0) (hz8 : pairsGcd B 45 = 0) : r_sB72_4_8.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 4} : Finset ℕ)) → 72 / g ∈ ({4, 8} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_4 | h_8
    · rw [h_4]; exact hz4
    · rw [h_8]; exact hz8
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({2, 4} : Finset ℕ), s.minFac = 4 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_4_8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) : r_sB72_9.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3} : Finset ℕ)) → 72 / g ∈ ({9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz9
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({3} : Finset ℕ), s.minFac = 3 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (720 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_9_4_36 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz4 : pairsGcd B 90 = 0) (hz36 : pairsGcd B 10 = 0) : r_sB72_9_4_36.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {3, 4}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({3, 4} : Finset ℕ)) → 72 / g ∈ ({9, 4, 36} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_4 | h_36
    · rw [h_9]; exact hz9
    · rw [h_4]; exact hz4
    · rw [h_36]; exact hz36
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({3, 4} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_9_4_36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB72_9_8_72 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz8 : pairsGcd B 45 = 0) (hz72 : pairsGcd B 5 = 0) : r_sB72_9_8_72.holds (vec A B) := by
  have : NeZero 72 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 72) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 72).erase 72, (∀ p ∈ ({2, 3} : Finset ℕ), ∀ v ∈ Finset.range 4, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 72 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 72 / g ∈ ({9, 8, 72} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 72 = {2, 3} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_8 | h_72
    · rw [h_9]; exact hz9
    · rw [h_8]; exact hz8
    · rw [h_72]; exact hz72
  )
  rw [show 360 / 72 = 5 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 5 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (5 ∣ ·) = ({360, 180, 120, 90, 60, 45, 40, 30, 20, 15, 10, 5} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 5 : ℝ) ≤ (360 : ℝ) := by exact_mod_cast hle
  simp only [r_sB72_9_8_72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB90_3_9 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz3 : pairsGcd B 120 = 0) (hz9 : pairsGcd B 40 = 0) : r_sB90_3_9.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {3, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({3, 9} : Finset ℕ)) → 90 / g ∈ ({3, 9} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_3 | h_9
    · rw [h_3]; exact hz3
    · rw [h_9]; exact hz9
  )
  rw [show 360 / 90 = 4 by norm_num, hB, show ∏ s ∈ ({3, 9} : Finset ℕ), s.minFac = 9 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (300 : ℝ) := by exact_mod_cast hle
  simp only [r_sB90_3_9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB90_5 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) : r_sB90_5.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({5} : Finset ℕ)) → 90 / g ∈ ({5} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]; exact hz5
  )
  rw [show 360 / 90 = 4 by norm_num, hB, show ∏ s ∈ ({5} : Finset ℕ), s.minFac = 5 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (540 : ℝ) := by exact_mod_cast hle
  simp only [r_sB90_5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB90_5_2_10 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz2 : pairsGcd B 180 = 0) (hz10 : pairsGcd B 36 = 0) : r_sB90_5_2_10.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {2, 5}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({2, 5} : Finset ℕ)) → 90 / g ∈ ({5, 2, 10} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_2 | h_10
    · rw [h_5]; exact hz5
    · rw [h_2]; exact hz2
    · rw [h_10]; exact hz10
  )
  rw [show 360 / 90 = 4 by norm_num, hB, show ∏ s ∈ ({2, 5} : Finset ℕ), s.minFac = 10 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (270 : ℝ) := by exact_mod_cast hle
  simp only [r_sB90_5_2_10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB90_5_3_15 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz5 : pairsGcd B 72 = 0) (hz3 : pairsGcd B 120 = 0) (hz15 : pairsGcd B 24 = 0) : r_sB90_5_3_15.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {5, 9}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({5, 9} : Finset ℕ)) → 90 / g ∈ ({5, 3, 15} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_5 | h_3 | h_15
    · rw [h_5]; exact hz5
    · rw [h_3]; exact hz3
    · rw [h_15]; exact hz15
  )
  rw [show 360 / 90 = 4 by norm_num, hB, show ∏ s ∈ ({5, 9} : Finset ℕ), s.minFac = 15 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (180 : ℝ) := by exact_mod_cast hle
  simp only [r_sB90_5_3_15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_sB90_9_2_18 {A B : Finset (ZMod 360)} (hB : B.card = 30)
    (hz9 : pairsGcd B 40 = 0) (hz2 : pairsGcd B 180 = 0) (hz18 : pairsGcd B 20 = 0) : r_sB90_9_2_18.holds (vec A B) := by
  have : NeZero 90 := ⟨by norm_num⟩
  have hle := pairsDvd_le_of_standard (n := 360) (m := 90) (by norm_num) (S := {2, 3}) (by decide +kernel) B (by
    intro g hg hall
    have hdec : ∀ g ∈ (Nat.divisors 90).erase 90, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 3, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 90 → p ^ (v + 1) ∈ ({2, 3} : Finset ℕ)) → 90 / g ∈ ({9, 2, 18} : Finset ℕ) := by decide +kernel
    have hm_pf : Nat.primeFactors 90 = {2, 3, 5} := by decide +kernel
    have hmem := hdec g hg fun p hp v _ => hall p (by rwa [hm_pf]) v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h_9 | h_2 | h_18
    · rw [h_9]; exact hz9
    · rw [h_2]; exact hz2
    · rw [h_18]; exact hz18
  )
  rw [show 360 / 90 = 4 by norm_num, hB, show ∏ s ∈ ({2, 3} : Finset ℕ), s.minFac = 6 by decide +kernel] at hle
  norm_num at hle
  have hd := pairsDvd_360 B (show 4 ∣ 360 by norm_num)
  rw [show (Nat.divisors 360).filter (4 ∣ ·) = ({360, 180, 120, 72, 60, 40, 36, 24, 20, 12, 8, 4} : Finset ℕ) by decide +kernel] at hd
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
  have hs : pairsGcd B 360 = 30 := (pairsGcd_self B).trans hB
  have hsR : (pairsGcd B 360 : ℝ) = 30 := by exact_mod_cast hs
  have hleR : (pairsDvd B 4 : ℝ) ≤ (450 : ℝ) := by exact_mod_cast hle
  simp only [r_sB90_9_2_18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, add_zero]
  push_cast [hs, hsR] at hd hleR ⊢; linarith only [hd, hleR]
theorem holds_uA10 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 36) :
    r_uA10.holds (vec A B) := by
  simp only [r_uA10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA12 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 30) :
    r_uA12.holds (vec A B) := by
  simp only [r_uA12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA120 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 3) :
    r_uA120.holds (vec A B) := by
  simp only [r_uA120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA15 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 24) :
    r_uA15.holds (vec A B) := by
  simp only [r_uA15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA18 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 20) :
    r_uA18.holds (vec A B) := by
  simp only [r_uA18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA180 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 2) :
    r_uA180.holds (vec A B) := by
  simp only [r_uA180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA2 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 180) :
    r_uA2.holds (vec A B) := by
  simp only [r_uA2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA20 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 18) :
    r_uA20.holds (vec A B) := by
  simp only [r_uA20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA24 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 15) :
    r_uA24.holds (vec A B) := by
  simp only [r_uA24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA3 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 120) :
    r_uA3.holds (vec A B) := by
  simp only [r_uA3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA30 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 12) :
    r_uA30.holds (vec A B) := by
  simp only [r_uA30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA36 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 10) :
    r_uA36.holds (vec A B) := by
  simp only [r_uA36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA360 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 1) :
    r_uA360.holds (vec A B) := by
  simp only [r_uA360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA4 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 90) :
    r_uA4.holds (vec A B) := by
  simp only [r_uA4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA40 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 9) :
    r_uA40.holds (vec A B) := by
  simp only [r_uA40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA45 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 8) :
    r_uA45.holds (vec A B) := by
  simp only [r_uA45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA5 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 72) :
    r_uA5.holds (vec A B) := by
  simp only [r_uA5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA6 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 60) :
    r_uA6.holds (vec A B) := by
  simp only [r_uA6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA60 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 6) :
    r_uA60.holds (vec A B) := by
  simp only [r_uA60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA72 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 5) :
    r_uA72.holds (vec A B) := by
  simp only [r_uA72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA8 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 45) :
    r_uA8.holds (vec A B) := by
  simp only [r_uA8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA9 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 40) :
    r_uA9.holds (vec A B) := by
  simp only [r_uA9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uA90 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd A 4) :
    r_uA90.holds (vec A B) := by
  simp only [r_uA90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB10 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 36) :
    r_uB10.holds (vec A B) := by
  simp only [r_uB10, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB12 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 30) :
    r_uB12.holds (vec A B) := by
  simp only [r_uB12, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB120 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 3) :
    r_uB120.holds (vec A B) := by
  simp only [r_uB120, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB15 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 24) :
    r_uB15.holds (vec A B) := by
  simp only [r_uB15, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB18 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 20) :
    r_uB18.holds (vec A B) := by
  simp only [r_uB18, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB180 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 2) :
    r_uB180.holds (vec A B) := by
  simp only [r_uB180, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB2 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 180) :
    r_uB2.holds (vec A B) := by
  simp only [r_uB2, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB20 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 18) :
    r_uB20.holds (vec A B) := by
  simp only [r_uB20, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB24 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 15) :
    r_uB24.holds (vec A B) := by
  simp only [r_uB24, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB3 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 120) :
    r_uB3.holds (vec A B) := by
  simp only [r_uB3, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB30 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 12) :
    r_uB30.holds (vec A B) := by
  simp only [r_uB30, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB36 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 10) :
    r_uB36.holds (vec A B) := by
  simp only [r_uB36, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB360 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 1) :
    r_uB360.holds (vec A B) := by
  simp only [r_uB360, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB4 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 90) :
    r_uB4.holds (vec A B) := by
  simp only [r_uB4, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB40 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 9) :
    r_uB40.holds (vec A B) := by
  simp only [r_uB40, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB45 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 8) :
    r_uB45.holds (vec A B) := by
  simp only [r_uB45, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB5 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 72) :
    r_uB5.holds (vec A B) := by
  simp only [r_uB5, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB6 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 60) :
    r_uB6.holds (vec A B) := by
  simp only [r_uB6, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB60 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 6) :
    r_uB60.holds (vec A B) := by
  simp only [r_uB60, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB72 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 5) :
    r_uB72.holds (vec A B) := by
  simp only [r_uB72, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB8 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 45) :
    r_uB8.holds (vec A B) := by
  simp only [r_uB8, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB9 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 40) :
    r_uB9.holds (vec A B) := by
  simp only [r_uB9, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_uB90 {A B : Finset (ZMod 360)} (hu : 2 ≤ pairsGcd B 4) :
    r_uB90.holds (vec A B) := by
  simp only [r_uB90, Row.holds, evalCoeffs, vec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one, one_mul, add_zero]
  exact_mod_cast hu
theorem holds_zA10 {A B : Finset (ZMod 360)} (hz : pairsGcd A 36 = 0) :
    r_zA10.holds (vec A B) := by
  simp [r_zA10, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA12 {A B : Finset (ZMod 360)} (hz : pairsGcd A 30 = 0) :
    r_zA12.holds (vec A B) := by
  simp [r_zA12, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA120 {A B : Finset (ZMod 360)} (hz : pairsGcd A 3 = 0) :
    r_zA120.holds (vec A B) := by
  simp [r_zA120, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA15 {A B : Finset (ZMod 360)} (hz : pairsGcd A 24 = 0) :
    r_zA15.holds (vec A B) := by
  simp [r_zA15, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA18 {A B : Finset (ZMod 360)} (hz : pairsGcd A 20 = 0) :
    r_zA18.holds (vec A B) := by
  simp [r_zA18, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA180 {A B : Finset (ZMod 360)} (hz : pairsGcd A 2 = 0) :
    r_zA180.holds (vec A B) := by
  simp [r_zA180, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA2 {A B : Finset (ZMod 360)} (hz : pairsGcd A 180 = 0) :
    r_zA2.holds (vec A B) := by
  simp [r_zA2, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA20 {A B : Finset (ZMod 360)} (hz : pairsGcd A 18 = 0) :
    r_zA20.holds (vec A B) := by
  simp [r_zA20, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA24 {A B : Finset (ZMod 360)} (hz : pairsGcd A 15 = 0) :
    r_zA24.holds (vec A B) := by
  simp [r_zA24, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA3 {A B : Finset (ZMod 360)} (hz : pairsGcd A 120 = 0) :
    r_zA3.holds (vec A B) := by
  simp [r_zA3, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA30 {A B : Finset (ZMod 360)} (hz : pairsGcd A 12 = 0) :
    r_zA30.holds (vec A B) := by
  simp [r_zA30, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA36 {A B : Finset (ZMod 360)} (hz : pairsGcd A 10 = 0) :
    r_zA36.holds (vec A B) := by
  simp [r_zA36, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA360 {A B : Finset (ZMod 360)} (hz : pairsGcd A 1 = 0) :
    r_zA360.holds (vec A B) := by
  simp [r_zA360, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA4 {A B : Finset (ZMod 360)} (hz : pairsGcd A 90 = 0) :
    r_zA4.holds (vec A B) := by
  simp [r_zA4, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA40 {A B : Finset (ZMod 360)} (hz : pairsGcd A 9 = 0) :
    r_zA40.holds (vec A B) := by
  simp [r_zA40, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA45 {A B : Finset (ZMod 360)} (hz : pairsGcd A 8 = 0) :
    r_zA45.holds (vec A B) := by
  simp [r_zA45, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA5 {A B : Finset (ZMod 360)} (hz : pairsGcd A 72 = 0) :
    r_zA5.holds (vec A B) := by
  simp [r_zA5, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA6 {A B : Finset (ZMod 360)} (hz : pairsGcd A 60 = 0) :
    r_zA6.holds (vec A B) := by
  simp [r_zA6, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA60 {A B : Finset (ZMod 360)} (hz : pairsGcd A 6 = 0) :
    r_zA60.holds (vec A B) := by
  simp [r_zA60, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA72 {A B : Finset (ZMod 360)} (hz : pairsGcd A 5 = 0) :
    r_zA72.holds (vec A B) := by
  simp [r_zA72, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA8 {A B : Finset (ZMod 360)} (hz : pairsGcd A 45 = 0) :
    r_zA8.holds (vec A B) := by
  simp [r_zA8, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA9 {A B : Finset (ZMod 360)} (hz : pairsGcd A 40 = 0) :
    r_zA9.holds (vec A B) := by
  simp [r_zA9, Row.holds, evalCoeffs, vec, hz]
theorem holds_zA90 {A B : Finset (ZMod 360)} (hz : pairsGcd A 4 = 0) :
    r_zA90.holds (vec A B) := by
  simp [r_zA90, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB10 {A B : Finset (ZMod 360)} (hz : pairsGcd B 36 = 0) :
    r_zB10.holds (vec A B) := by
  simp [r_zB10, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB12 {A B : Finset (ZMod 360)} (hz : pairsGcd B 30 = 0) :
    r_zB12.holds (vec A B) := by
  simp [r_zB12, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB120 {A B : Finset (ZMod 360)} (hz : pairsGcd B 3 = 0) :
    r_zB120.holds (vec A B) := by
  simp [r_zB120, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB15 {A B : Finset (ZMod 360)} (hz : pairsGcd B 24 = 0) :
    r_zB15.holds (vec A B) := by
  simp [r_zB15, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB18 {A B : Finset (ZMod 360)} (hz : pairsGcd B 20 = 0) :
    r_zB18.holds (vec A B) := by
  simp [r_zB18, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB180 {A B : Finset (ZMod 360)} (hz : pairsGcd B 2 = 0) :
    r_zB180.holds (vec A B) := by
  simp [r_zB180, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB2 {A B : Finset (ZMod 360)} (hz : pairsGcd B 180 = 0) :
    r_zB2.holds (vec A B) := by
  simp [r_zB2, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB20 {A B : Finset (ZMod 360)} (hz : pairsGcd B 18 = 0) :
    r_zB20.holds (vec A B) := by
  simp [r_zB20, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB24 {A B : Finset (ZMod 360)} (hz : pairsGcd B 15 = 0) :
    r_zB24.holds (vec A B) := by
  simp [r_zB24, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB3 {A B : Finset (ZMod 360)} (hz : pairsGcd B 120 = 0) :
    r_zB3.holds (vec A B) := by
  simp [r_zB3, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB30 {A B : Finset (ZMod 360)} (hz : pairsGcd B 12 = 0) :
    r_zB30.holds (vec A B) := by
  simp [r_zB30, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB36 {A B : Finset (ZMod 360)} (hz : pairsGcd B 10 = 0) :
    r_zB36.holds (vec A B) := by
  simp [r_zB36, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB360 {A B : Finset (ZMod 360)} (hz : pairsGcd B 1 = 0) :
    r_zB360.holds (vec A B) := by
  simp [r_zB360, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB4 {A B : Finset (ZMod 360)} (hz : pairsGcd B 90 = 0) :
    r_zB4.holds (vec A B) := by
  simp [r_zB4, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB40 {A B : Finset (ZMod 360)} (hz : pairsGcd B 9 = 0) :
    r_zB40.holds (vec A B) := by
  simp [r_zB40, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB45 {A B : Finset (ZMod 360)} (hz : pairsGcd B 8 = 0) :
    r_zB45.holds (vec A B) := by
  simp [r_zB45, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB5 {A B : Finset (ZMod 360)} (hz : pairsGcd B 72 = 0) :
    r_zB5.holds (vec A B) := by
  simp [r_zB5, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB6 {A B : Finset (ZMod 360)} (hz : pairsGcd B 60 = 0) :
    r_zB6.holds (vec A B) := by
  simp [r_zB6, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB60 {A B : Finset (ZMod 360)} (hz : pairsGcd B 6 = 0) :
    r_zB60.holds (vec A B) := by
  simp [r_zB60, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB72 {A B : Finset (ZMod 360)} (hz : pairsGcd B 5 = 0) :
    r_zB72.holds (vec A B) := by
  simp [r_zB72, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB8 {A B : Finset (ZMod 360)} (hz : pairsGcd B 45 = 0) :
    r_zB8.holds (vec A B) := by
  simp [r_zB8, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB9 {A B : Finset (ZMod 360)} (hz : pairsGcd B 40 = 0) :
    r_zB9.holds (vec A B) := by
  simp [r_zB9, Row.holds, evalCoeffs, vec, hz]
theorem holds_zB90 {A B : Finset (ZMod 360)} (hz : pairsGcd B 4 = 0) :
    r_zB90.holds (vec A B) := by
  simp [r_zB90, Row.holds, evalCoeffs, vec, hz]

end TilingCanons.ThreeHundredSixtySound
