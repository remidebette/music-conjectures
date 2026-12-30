module

public import MusicConjectures.Chords.BCITrialityTwo
public import MusicConjectures.Chords.BCITwistedOrder
public import MusicConjectures.Chords.BCITwistedTwo
import all TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# The groups `²D_r(2)`, `²E₆(2)` and `³D₄(2)`

For `q = 2`, the general argument of `BCITwistedFamily.lean` covers the `n` that 4 does not divide.
For the multiples of 4, `²D_r(2)`, `r > 4`, and `²E₆(2)` are done in `BCITwistedTwo.lean`. For the
two other groups the order of the group leaves few numbers `n`
(`simplePrimeOnce_twisted_of_countSum`; the section "Small fields, by the orders" of
`notes/problems/bci-lie-type-argument.md`): a prime `r` that divides the order once only, larger
than the number of simple reflections and than the orders of the simple root groups, divides `n` or
is at most the greatest common divisor of `n - 1` and of the order.

| group | primes `r` | multiples of 4 left |
|---|---|---|
| `²D₄(2)` | 7, 17 | |
| `³D₄(2)` | 13 | 28 |

The number 28 is excluded in `BCITrialityTwo.lean`: `³D₄(2)` acts on no set of fewer than 32 points.
-/

@[expose] public section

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

/-- **The statement on `²D_r(2)`**, for the multiples of 4: for `r > 4`, by the general argument of
`BCITwistedTwo.lean`. -/
theorem simplePrimeOnce_twistedD_two {r : ℕ} (hr : 4 ≤ r) {ht : (D r).Valid}
    {hσ : graphPermD r (by omega) ∈ (D r).diagramSymmetry}
    (horth : ∀ i j : Fin (D r).rank, (graphPermD r (by omega)).SameCycle i j → i ≠ j →
      (D r).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain rfl | hr5 := hr.eq_or_lt
  · exact simplePrimeOnce_twistedD4_two horth hpk hn h4
  have hfix : ∀ i : Fin r, 2 ≤ (i : ℕ) → graphPermD r (by omega) i = i := fun i hi =>
    graphPermD_apply_of_ne_of_ne r (by omega) i (by omega) (by omega)
  refine simplePrimeOnce_twisted_of_card_eq_two ht hσ p k horth (by omega) hpk (by simp) (by simp)
    (nodes_twisted ht hσ _ _ _ horth _ (i := (⟨2, by omega⟩ : Fin r))
      (j := (⟨3, by omega⟩ : Fin r)) (l := (⟨0, by omega⟩ : Fin r)) (hfix _ le_rfl)
      (hfix _ (by simp)) (by simp) (by simp) (by simp)) (orderOf_graphPermD r _) (fun i => ?_) hn
  rw [cartanMatrix_D]
  change ∃ j : Fin r, CartanMatrix.D r i j = 0 ∧ CartanMatrix.D r i (graphPermD r _ j) = 0
  change Fin r at i
  have h : ∀ k (hk : k < r), (k = 3 ∧ (i : ℕ) < 2 ∨ k = 4 ∧ (i : ℕ) = 2 ∨ k < 2 ∧ 2 < (i : ℕ)) →
      CartanMatrix.D r i ⟨k, hk⟩ = 0 := fun k hk h => by
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  rcases lt_trichotomy (i : ℕ) 2 with hi | hi | hi
  · exact ⟨⟨3, by omega⟩, h _ _ (by omega), by rw [hfix _ (by simp)]; exact h _ _ (by omega)⟩
  · exact ⟨⟨4, by omega⟩, h _ _ (by omega), by rw [hfix _ (by simp)]; exact h _ _ (by omega)⟩
  · refine ⟨⟨0, by omega⟩, h _ _ (by omega), ?_⟩
    rw [show graphPermD r (by omega) ⟨0, by omega⟩ = ⟨1, by omega⟩ by simp]
    exact h _ _ (by omega)

/-- **The statement on `²E₆(2)`**, by the general argument of `BCITwistedTwo.lean`. -/
theorem simplePrimeOnce_twistedE6_two {ht : E6.Valid}
    {hσ : graphPermE6 ∈ E6.diagramSymmetry}
    (horth : ∀ i j : Fin E6.rank, (graphPermE6).SameCycle i j → i ≠ j →
      E6.cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  refine simplePrimeOnce_twisted_of_card_eq_two ht hσ p k horth (by omega) hpk (by simp) (by simp)
    (nodes_twisted ht hσ _ _ _ horth _ (i := (1 : Fin 6)) (j := (3 : Fin 6)) (l := (0 : Fin 6))
      graphPermE6_apply_one graphPermE6_apply_three (by decide : (1 : Fin 6) ≠ 3)
      (by decide : (1 : Fin 6) ≠ 0) (by decide : (3 : Fin 6) ≠ 0)) orderOf_graphPermE6 ?_ hn
  rw [cartanMatrix_E6]
  let J : Fin 6 → Fin 6 := ![1, 0, 1, 0, 1, 1]
  have h1 : ∀ i, CartanMatrix.E 6 i (J i) = 0 := by decide +kernel
  have h2 : ∀ i, CartanMatrix.E 6 i (graphPermE6 (J i)) = 0 := by decide +kernel
  exact fun i => ⟨J i, h1 i, h2 i⟩

/-- **The statement on `³D₄(2)`**, for the multiples of 4. -/
theorem simplePrimeOnce_trialityD4_two {ht : (D 4).Valid}
    {hσ : trialityPermD4 ∈ (D 4).diagramSymmetry}
    (horth : ∀ i j : Fin (D 4).rank, (trialityPermD4).SameCycle i j → i ≠ j →
      (D 4).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  by_cases h28 : n = 28
  · exact simplePrimeOnce_trialityD4_two_of_lt horth hpk (by omega)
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
