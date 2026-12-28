module

public import MusicConjectures.Chords.BCITwistedOrder
import all TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# The groups `²D₄(2)`, `²D₅(2)`, `²D₆(2)`, `²E₆(2)` and `³D₄(2)`

For `q = 2`, the general argument of `BCITwistedFamily.lean` covers the `n` that 4 does not divide.
For the multiples of 4, the order of the group leaves few numbers `n`
(`simplePrimeOnce_twisted_of_countSum`; the section "Small fields, by the orders" of
`notes/problems/bci-lie-type-argument.md`): a prime `r` that divides the order once only, larger
than the number of simple reflections and than the orders of the simple root groups, divides `n` or
is at most the greatest common divisor of `n - 1` and of the order.

| group | primes `r` | multiples of 4 left |
|---|---|---|
| `²D₄(2)` | 7, 17 | |
| `²D₅(2)` | 7, 11, 17 | |
| `²D₆(2)` | 7, 11, 13, 31 | |
| `²E₆(2)` | 11, 13, 17, 19 | 20, 28 |
| `³D₄(2)` | 13 | 28 |

For 20 and 28 in `²E₆(2)`, an element of order 17, or 19, is a cycle, and the theorem of Jordan
applies (`simplePrimeOnce_of_prime_dvd_card`). The number 28 is left out for `³D₄(2)`.
-/

@[expose] public section

/-- The prime powers equal to 2. -/
theorem Nat.Prime.eq_two_and_eq_one_of_pow_eq_two {p k : ℕ} (hp : p.Prime) (h : p ^ k = 2) :
    p = 2 ∧ k = 1 := by
  have hk : k ≠ 0 := by rintro rfl; simp at h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h ▸ dvd_pow_self p hk)
  exact ⟨rfl, Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)⟩

namespace TauCeti.DynkinType

open OrbitCover.Squarefree

variable {p k : ℕ} [Fact p.Prime] {K : Type} [Field K] [ExpChar K p] [IsAlgClosed K]

/-- **The statement on `²D₄(2)`**, for the multiples of 4. -/
theorem simplePrimeOnce_twistedD4_two {ht : (D 4).Valid}
    {hσ : graphPermD 4 (by decide) ∈ (D 4).diagramSymmetry}
    (horth : ∀ i j : Fin (D 4).rank, (graphPermD 4 (by decide)).SameCycle i j → i ≠ j →
      (D 4).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  let ν : Fin 3 → Fin 4 := ![0, 2, 3]
  let O : Fin 3 → Finset (Fin 4) := ![{0, 1}, {2}, {3}]
  have hO : ∀ i j, j ∈ O i ↔ (graphPermD 4 (by decide)).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  refine simplePrimeOnce_twisted_of_countSum ht hσ 2 1 horth (by norm_num) (by simp) (r := 3)
    (by norm_num) hO hν hcov (m := 12) (s := 16065)
    (N := 16065 * 1358954496) (o := 2) (by norm_num) ?_
    (orderOf_graphPermD 4 _) (by simp)
    (P := [7, 17]) (l := [3, 5])
    (by decide +kernel) ?_ hn fun hcard => ?_
  · rw [cartanMatrix_D]
    decide +kernel
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 24) (L := [2, 7, 17, 3, 5]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5]).filter fun i => i ≠ 1 ∧ ∀ r ∈ [7, 17], r ≤
        (i - 1).gcd (16065 * 1358954496)).filter (4 ∣ ·) = [] := by
      decide +kernel
    intro i hi hin
    replace hi := List.mem_filter (p := (4 ∣ ·)).2 ⟨hi, decide_eq_true (hin ▸ h4)⟩
    rw [this] at hi
    exact absurd hi List.not_mem_nil

/-- **The statement on `²D₅(2)`**, for the multiples of 4. -/
theorem simplePrimeOnce_twistedD5_two {ht : (D 5).Valid}
    {hσ : graphPermD 5 (by decide) ∈ (D 5).diagramSymmetry}
    (horth : ∀ i j : Fin (D 5).rank, (graphPermD 5 (by decide)).SameCycle i j → i ≠ j →
      (D 5).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  let ν : Fin 4 → Fin 5 := ![0, 2, 3, 4]
  let O : Fin 4 → Finset (Fin 5) := ![{0, 1}, {2}, {3}, {4}]
  have hO : ∀ i j, j ∈ O i ↔ (graphPermD 5 (by decide)).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  refine simplePrimeOnce_twisted_of_countSum ht hσ 2 1 horth (by norm_num) (by simp) (r := 4)
    (by norm_num) hO hν hcov (m := 20) (s := 7952175)
    (N := 7952175 * 267181325549568) (o := 2) (by norm_num) ?_
    (orderOf_graphPermD 5 _) (by simp)
    (P := [7, 11, 17]) (l := [3, 5])
    (by decide +kernel) ?_ hn fun hcard => ?_
  · rw [cartanMatrix_D]
    decide +kernel
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 40) (L := [2, 7, 11, 17, 3, 5]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5]).filter fun i => i ≠ 1 ∧ ∀ r ∈ [7, 11, 17], r ≤
        (i - 1).gcd (7952175 * 267181325549568)).filter (4 ∣ ·) = [] := by
      decide +kernel
    intro i hi hin
    replace hi := List.mem_filter (p := (4 ∣ ·)).2 ⟨hi, decide_eq_true (hin ▸ h4)⟩
    rw [this] at hi
    exact absurd hi List.not_mem_nil

/-- **The statement on `²D₆(2)`**, for the multiples of 4. -/
theorem simplePrimeOnce_twistedD6_two {ht : (D 6).Valid}
    {hσ : graphPermD 6 (by decide) ∈ (D 6).diagramSymmetry}
    (horth : ∀ i j : Fin (D 6).rank, (graphPermD 6 (by decide)).SameCycle i j → i ≠ j →
      (D 6).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  let ν : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]
  let O : Fin 5 → Finset (Fin 6) := ![{0, 1}, {2}, {3}, {4}, {5}]
  have hO : ∀ i j, j ∈ O i ↔ (graphPermD 6 (by decide)).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  refine simplePrimeOnce_twisted_of_countSum ht hσ 2 1 horth (by norm_num) (by simp) (r := 5)
    (by norm_num) hO hν hcov (m := 30) (s := 16023632625)
    (N := 16023632625 * 840479776858391445504) (o := 2) (by norm_num) ?_
    (orderOf_graphPermD 6 _) (by simp)
    (P := [7, 11, 13, 31]) (l := [3, 5, 17])
    (by decide +kernel) ?_ hn fun hcard => ?_
  · rw [cartanMatrix_D]
    decide +kernel
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 60) (L := [2, 7, 11, 13, 31, 3, 5, 17]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5, 17]).filter fun i => i ≠ 1 ∧ ∀ r ∈ [7, 11, 13, 31], r ≤
        (i - 1).gcd (16023632625 * 840479776858391445504)).filter (4 ∣ ·) = [] := by
      decide +kernel
    intro i hi hin
    replace hi := List.mem_filter (p := (4 ∣ ·)).2 ⟨hi, decide_eq_true (hin ▸ h4)⟩
    rw [this] at hi
    exact absurd hi List.not_mem_nil

/-- **The statement on `²D_r(2)`**, `r ≤ 6`, for the multiples of 4. -/
theorem simplePrimeOnce_twistedD_two {r : ℕ} (hr : 4 ≤ r) (hr6 : r ≤ 6) {ht : (D r).Valid}
    {hσ : graphPermD r (by omega) ∈ (D r).diagramSymmetry}
    (horth : ∀ i j : Fin (D r).rank, (graphPermD r (by omega)).SameCycle i j → i ≠ j →
      (D r).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain rfl | rfl | rfl : r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · exact simplePrimeOnce_twistedD4_two horth hpk hn h4
  · exact simplePrimeOnce_twistedD5_two horth hpk hn h4
  · exact simplePrimeOnce_twistedD6_two horth hpk hn h4

/-- **The statement on `²E₆(2)`**, for the multiples of 4. -/
theorem simplePrimeOnce_twistedE6_two {ht : E6.Valid}
    {hσ : graphPermE6 ∈ E6.diagramSymmetry}
    (horth : ∀ i j : Fin E6.rank, (graphPermE6).SameCycle i j → i ≠ j →
      E6.cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  let ν : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  let O : Fin 4 → Finset (Fin 6) := ![{0, 5}, {1}, {2, 4}, {3}]
  have hO : ∀ i j, j ∈ O i ↔ (graphPermE6).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  refine simplePrimeOnce_twisted_of_countSum ht hσ 2 1 horth (by norm_num) (by simp) (r := 4)
    (by norm_num) hO hν hcov (m := 30) (s := 371231385525)
    (N := 371231385525 * 3442605166011971360784384) (o := 2) (by norm_num) ?_
    (orderOf_graphPermE6) (by simp)
    (P := [11, 13, 17, 19]) (l := [3, 5, 7])
    (by decide +kernel) ?_ hn fun hcard => ?_
  · rw [cartanMatrix_E6]
    decide +kernel
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 72) (L := [2, 11, 13, 17, 19, 3, 5, 7]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 5, 7]).filter fun i => i ≠ 1 ∧ ∀ r ∈ [11, 13, 17, 19], r ≤
        (i - 1).gcd (371231385525 * 3442605166011971360784384)).filter (4 ∣ ·) = [28, 20] := by
      decide +kernel
    intro i hi hin
    replace hi := List.mem_filter (p := (4 ∣ ·)).2 ⟨hi, decide_eq_true (hin ▸ h4)⟩
    rw [this] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact simplePrimeOnce_of_prime_dvd_card (p := 19) (by norm_num)
        (dvd_trans (by norm_num) hcard) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact simplePrimeOnce_of_prime_dvd_card (p := 17) (by norm_num)
        (dvd_trans (by norm_num) hcard) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The statement on `³D₄(2)`**, for the multiples of 4 other than 28. -/
theorem simplePrimeOnce_trialityD4_two {ht : (D 4).Valid}
    {hσ : trialityPermD4 ∈ (D 4).diagramSymmetry}
    (horth : ∀ i j : Fin (D 4).rank, (trialityPermD4).SameCycle i j → i ≠ j →
      (D 4).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) (h28 : n ≠ 28) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  let ν : Fin 2 → Fin 4 := ![0, 2]
  let O : Fin 2 → Finset (Fin 4) := ![{0, 1, 3}, {2}]
  have hO : ∀ i j, j ∈ O i ↔ (trialityPermD4).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  refine simplePrimeOnce_twisted_of_countSum ht hσ 2 1 horth (by norm_num) (by simp) (r := 2)
    (by norm_num) hO hν hcov (m := 10) (s := 7371)
    (N := 7371 * 164995463643136) (o := 3) (by norm_num) ?_
    (orderOf_trialityPermD4) (by simp)
    (P := [13]) (l := [3, 7])
    (by decide +kernel) ?_ hn fun hcard => ?_
  · rw [cartanMatrix_D]
    decide +kernel
  · intro q hq hq2 hqN
    have := mem_of_dvd_prod_pow (k := 36) (L := [2, 13, 3, 7]) (by decide +kernel)
      (by norm_num) hq hqN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have : ((almostSquarefreeList [3, 7]).filter fun i => i ≠ 1 ∧ ∀ r ∈ [13], r ≤
        (i - 1).gcd (7371 * 164995463643136)).filter (4 ∣ ·) = [28] := by
      decide +kernel
    intro i hi hin
    replace hi := List.mem_filter (p := (4 ∣ ·)).2 ⟨hi, decide_eq_true (hin ▸ h4)⟩
    rw [this] at hi
    exact absurd (hin.symm.trans (List.mem_singleton.1 hi)) h28

end TauCeti.DynkinType
