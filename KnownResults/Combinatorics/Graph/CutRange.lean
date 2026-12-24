module

public import KnownResults.Combinatorics.Graph.CoprimeCount
public import KnownResults.Combinatorics.Graph.CutBlocks
public import KnownResults.Combinatorics.Graph.CutLarge

/-!
# A linear check for the number of cuts, for moduli between two squares

* `CyclicCut.factorCheck`: a table of `φ(k)` and of the discrepancy bound that doubles with each prime
  factor, checked row by row through the least prime factor of `k`.
* **`CyclicCut.enough_of_rangeCheck`**: one pass over `k`, which checks `7 (φ(1) + … + φ(k)) ≥ 2 k (k + 1)` and
  that the sum of the discrepancies stays small, gives enough cuts for every `m` between two squares.

**Source.** The bound is the one of `CutLarge.lean`; the check is ours.
-/

@[expose] public section

namespace CyclicCut

/-- The least factor of `k` from `d` on, or `k` when `d² > k`; `0` when the fuel runs out. -/
def leastFactor (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, d => bif Nat.blt k (d * d) then k else
      bif Nat.beq (Nat.mod k d) 0 then d else leastFactor k n (d + 1)

theorem leastFactor_spec {k : ℕ} (hk : 2 ≤ k) : ∀ {n d : ℕ}, 2 ≤ d →
    (∀ i, 2 ≤ i → i < d → ¬ i ∣ k) → leastFactor k n d ≠ 0 →
    (leastFactor k n d).Prime ∧ leastFactor k n d ∣ k
  | 0, _, _, _, h => absurd rfl h
  | n + 1, d, hd, hi, h => by
    rw [leastFactor] at h ⊢
    cases h1 : Nat.blt k (d * d)
    · rw [h1, Bool.cond_false] at h
      rw [Bool.cond_false]
      cases h2 : Nat.beq (Nat.mod k d) 0
      · rw [h2, Bool.cond_false] at h
        rw [Bool.cond_false]
        refine leastFactor_spec hk (by omega) (fun i h3 h4 => ?_) h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
        · exact hi i h3 h5
        · intro h5
          have h6 : Nat.mod k i = 0 := Nat.mod_eq_zero_of_dvd h5
          rw [h6] at h2
          exact absurd h2 (by decide)
      · rw [Bool.cond_true]
        have hdk : d ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)
        refine ⟨Nat.prime_def.2 ⟨hd, fun i hid => ?_⟩, hdk⟩
        rcases Nat.lt_or_ge i 2 with h3 | h3
        · have : i ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hid; omega
          exact .inl (by omega)
        · refine .inr (le_antisymm (Nat.le_of_dvd (by omega) hid) ?_)
          by_contra! h4
          exact hi i h3 h4 (hid.trans hdk)
    · rw [Bool.cond_true]
      have h3 : k < d * d := by simpa using h1
      refine ⟨Nat.prime_def_le_sqrt.2 ⟨hk, fun i h4 h5 => hi i h4 ?_⟩, dvd_rfl⟩
      have h6 := Nat.le_sqrt.1 h5
      by_contra! h7
      exact absurd (Nat.mul_le_mul h7 h7) (by omega)

/-- One row: `f k` and `u k` from those of `k / p`, with `p` the least prime factor of `k`. -/
def factorRow (f u : ℕ → ℕ) (k : ℕ) : Bool :=
  let p := leastFactor k 50 2
  let a := Nat.div k p
  Nat.ble 1 p && bif Nat.beq (Nat.mod a p) 0 then
    Nat.beq (f k) (p * f a) && Nat.beq (u k) (u a)
  else Nat.beq (f k) ((p - 1) * f a) && Nat.beq (u k) (2 * u a)

/-- The rows `1, …, n + 1`. -/
def factorCheck (f u : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.beq (f 1) 1 && Nat.beq (u 1) 1
  | n + 1 => factorRow f u (n + 2) && factorCheck f u n

theorem of_factorCheck {f u : ℕ → ℕ} : ∀ {n : ℕ}, factorCheck f u n = true →
    ∀ k, 0 < k → k ≤ n + 1 → f k = k.totient ∧ IsTwoSided k (u k)
  | 0, h, k, h0, hk => by
    obtain rfl : k = 1 := by omega
    simp only [factorCheck, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2]
    exact ⟨by simp, by simpa using isTwoSided_one⟩
  | n + 1, h, k, h0, hk => by
    rw [factorCheck, Bool.and_eq_true] at h
    have ih := of_factorCheck h.2
    rcases Nat.of_le_succ hk with hk | rfl
    · exact ih k h0 hk
    have h1 := h.1
    change f (n + 2) = (n + 2).totient ∧ IsTwoSided (n + 2) (u (n + 2))
    set k := n + 2 with hkn
    simp only [factorRow] at h1
    set p := leastFactor k 50 2 with hp
    rw [Bool.and_eq_true, Nat.ble_eq] at h1
    obtain ⟨hprime, a, ha⟩ := leastFactor_spec (k := k) (n := 50) (d := 2) (by omega) le_rfl
      (fun i h2 h3 => absurd h2 (by omega)) (by omega)
    rw [← hp] at hprime ha
    have hdiv : Nat.div k p = a := Nat.div_eq_of_eq_mul_right hprime.pos ha
    rw [hdiv] at h1
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h] at ha; omega
    have hak : a < k := by rw [ha]; exact lt_mul_of_one_lt_left ha0 hprime.one_lt
    obtain ⟨i1, i2⟩ := ih a ha0 (by omega)
    have h3 := i2.prime_mul ha0 hprime
    rw [← ha] at h3
    by_cases hd : p ∣ a
    · have h4 : Nat.beq (Nat.mod a p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [h4, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
      rw [ite_eq_left hd] at h3
      refine ⟨?_, by rw [h1.2.2]; exact h3⟩
      rw [h1.2.1, i1]
      conv_rhs => rw [ha, Nat.totient_mul_of_dvd hd]
    · have h4 : Nat.beq (Nat.mod a p) 0 = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
      rw [h4, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
      rw [ite_eq_right hd] at h3
      refine ⟨?_, by rw [h1.2.2]; push_cast; exact h3⟩
      rw [h1.2.1, i1]
      conv_rhs => rw [ha, Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hprime).2 hd),
        Nat.totient_prime hprime]

/-- One pass over `n` values from `k` on, with `P` the sum of `f` and `U` the sum of `u` from `N` on, both
below `k`. For odd `k ≥ K`, the condition for `r = (k + 1) / 2`. -/
def rangeLoop (W N K e : ℕ) (f u : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, k, P, U =>
    let P' := P + f k
    let U' := bif Nat.ble N k then U + u k else U
    Nat.ble (2 * (k * (k + 1))) (7 * P') && ((Nat.blt k K || (Nat.beq (Nat.mod k 2) 0 ||
      Nat.blt (28 * (e + W * U')) (W * ((k + 1) / 2 * ((k + 1) / 2) + 14)))) &&
        rangeLoop W N K e f u n (k + 1) P' U')

theorem rangeLoop_spec {W N K e : ℕ} {f u : ℕ → ℕ} : ∀ {n k P U : ℕ}, 0 < k →
    P = ∑ i ∈ Finset.Ico 1 k, f i → U = ∑ i ∈ Finset.Ico 1 k, (if N ≤ i then u i else 0) →
    rangeLoop W N K e f u n k P U = true → ∀ j, k ≤ j → j < k + n →
      2 * (j * (j + 1)) ≤ 7 * ∑ i ∈ Finset.Ico 1 (j + 1), f i ∧
      (K ≤ j → j % 2 = 1 → 28 * (e + W * ∑ i ∈ Finset.Ico 1 (j + 1), (if N ≤ i then u i else 0)) <
        W * ((j + 1) / 2 * ((j + 1) / 2) + 14))
  | 0, k, _, _, _, _, _, _, j, h1, h2 => absurd h1 (by omega)
  | n + 1, k, P, U, hk, hP, hU, h, j, h1, h2 => by
    have hP' : P + f k = ∑ i ∈ Finset.Ico 1 (k + 1), f i := by
      rw [Finset.sum_Ico_succ_top hk, hP]
    have hU' : (bif Nat.ble N k then U + u k else U) =
        ∑ i ∈ Finset.Ico 1 (k + 1), (if N ≤ i then u i else 0) := by
      rw [Finset.sum_Ico_succ_top hk, ← hU]
      by_cases hN : N ≤ k
      · rw [ite_eq_left hN, (by rw [Nat.ble_eq]; exact hN : Nat.ble N k = true), Bool.cond_true]
      · have : Nat.ble N k = false := by
          rw [Bool.eq_false_iff]; exact fun h => hN (Nat.le_of_ble_eq_true h)
        rw [ite_eq_right hN, this, Bool.cond_false, add_zero]
    simp only [rangeLoop, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      Nat.beq_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h6
    · rw [← hP', ← hU']
      refine ⟨h3, fun h7 h8 => ?_⟩
      rcases h4 with h4 | h4 | h4
      · omega
      · have h9 : k % 2 = 0 := h4
        omega
      · exact h4
    · exact rangeLoop_spec (Nat.succ_pos k) hP' hU' h5 j h6 (by omega)

/-- **A checked range.** The exact discrepancies of a table serve for `k < N`, the bounds `u k` from `N` on. -/
theorem enough_of_rangeCheck {W N K R : ℕ} {S G E f u : ℕ → ℕ} (hT : IsTable W N S G E)
    (hE : ∀ k < N, E k ≤ E (k + 1)) (hN : 1 ≤ N)
    (hf : factorCheck f u (2 * R) = true) (hr : rangeLoop W N K (E N) f u (2 * R) 1 0 0 = true)
    {m r : ℕ} (hr2 : 2 ≤ r) (hNr : N ≤ 2 * r) (hK : K < 2 * r) (hR : r ≤ R) (h1 : r * r ≤ m)
    (h2 : m < (r + 1) * (r + 1)) (a : ℕ) : ∃ k < 3, Enough m ((a + k) % m) := by
  have hf' := of_factorCheck hf
  have hr' := rangeLoop_spec (by omega) (by simp) (by simp) hr
  have hW : (0 : ℚ) < W := by exact_mod_cast hT.pos
  let D : ℕ → ℚ := fun k => if k < N then ((E (k + 1) : ℚ) - E k) / W else u k
  refine enough_of_ratio (c := 2 / 7) D hr2 h1 h2 (by norm_num) (fun n h0 hn => ?_)
    (fun k h0 hk => ?_) (fun k => ?_) ?_ a
  · have h3 := (hr' n h0 (by omega)).1
    have h4 : ∑ i ∈ Finset.Ico 1 (n + 1), f i = totientSum n :=
      Finset.sum_congr rfl fun i hi => (hf' i (Finset.mem_Ico.1 hi).1
        (by have := Finset.mem_Ico.1 hi; omega)).1
    rw [h4] at h3
    have h5 : (2 * (n * (n + 1)) : ℚ) ≤ 7 * totientSum n := by exact_mod_cast h3
    linarith
  · by_cases h : k < N
    · simp only [D, h, ite_true]; exact hT.disc k h h0
    · simp only [D, h, ite_false]; exact (hf' k h0 (by omega)).2.hasDiscrepancy
  · simp only [D]
    split_ifs with h
    · have : (E k : ℚ) ≤ E (k + 1) := by exact_mod_cast hE k h
      exact div_nonneg (by linarith) hW.le
    · positivity
  · have h3 := (hr' (2 * r - 1) (by omega) (by omega)).2 (by omega) (by omega)
    rw [show 2 * r - 1 + 1 = 2 * r by omega, show 2 * r / 2 = r by omega] at h3
    have h4 : ∑ k ∈ Finset.Ico 1 (2 * r), D k ≤ (E N : ℚ) / W +
        ∑ i ∈ Finset.Ico 1 (2 * r), (if N ≤ i then (u i : ℚ) else 0) := by
      rw [← Finset.sum_Ico_consecutive D hN hNr, ← Finset.sum_Ico_consecutive _ hN hNr]
      have h5 : ∑ k ∈ Finset.Ico 1 N, D k ≤ (E N : ℚ) / W := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) (hT.sum_disc hN)
        simp only [D, (Finset.mem_Ico.1 hk).2, ite_true]
      have h6 : (0 : ℚ) ≤ ∑ i ∈ Finset.Ico 1 N, (if N ≤ i then (u i : ℚ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have h7 : ∑ k ∈ Finset.Ico N (2 * r), D k =
          ∑ i ∈ Finset.Ico N (2 * r), (if N ≤ i then (u i : ℚ) else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_Ico.1 hi).1
          simp only [D, not_lt.2 this, ite_false, this, ite_true]
      linarith
    set U : ℚ := ∑ i ∈ Finset.Ico 1 (2 * r), (if N ≤ i then (u i : ℚ) else 0) with hU
    have h5 : 28 * ((E N : ℚ) + W * U) < W * (r * r + 14) := by
      rw [hU]; exact_mod_cast h3
    have h6 : 28 * ((E N : ℚ) / W + U) < r * r + 14 := by
      have : (E N : ℚ) / W + U = (E N + W * U) / W := by field_simp
      rw [this, ← mul_div_assoc, div_lt_iff₀ hW]
      linarith
    linarith

end CyclicCut
