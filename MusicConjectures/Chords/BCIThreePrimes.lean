module

public import MusicConjectures.Chords.BCICyclicStepLarge
public import MusicConjectures.Chords.BCIPrimeSucc

/-!
# BCI for 70, 154 and 165 notes, with no hypothesis

70 = 7 · 10, 154 = 11 · 14 and 165 = 11 · 15 are products `ℓ m` with `ℓ` prime and
`ℓ + 3 ≤ m < 2 ℓ`. So the first step of the chain holds for a group that keeps a partition
(`blockStep_of_large`, `BCICyclicStepLarge.lean`). A primitive group would come from a difference
set, and there are only the trivial ones (`BCIDifferenceSets.lean`). The other steps are on fewer
points and come from Sylow's theorem. `isBCI_mul_mul_of_large` is the general statement for three
primes.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, sections 6 and 7.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwicePrime

/-- **BCI for `ℓ (q r)` notes**, `q < r < ℓ` primes with `ℓ + 3 ≤ q r < 2 ℓ`, when the only
difference sets are the trivial ones. -/
theorem isBCI_mul_mul_of_large {ℓ q r : ℕ} [NeZero (ℓ * (q * r))] (hℓ : ℓ.Prime) (hq : q.Prime)
    (hr : r.Prime) (hqr : q < r) (hrℓ : r < ℓ) (h3 : ℓ + 3 ≤ q * r) (h2 : q * r < 2 * ℓ)
    (hD : OnlyTrivialDifferenceSets (ℓ * (q * r))) : IsBCI (ℓ * (q * r)) := by
  have c1 : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hqr.ne
  have c2 : Nat.Coprime ℓ (q * r) := Nat.Coprime.mul_right
    ((Nat.coprime_primes hℓ hq).2 (hqr.trans hrℓ).ne') ((Nat.coprime_primes hℓ hr).2 hrℓ.ne')
  refine isBCI_of_blockStep hℓ (by omega) h2 (fun s hs hsd => ?_) (blockStep_of_large hℓ h3 h2) rfl
    ((Nat.squarefree_mul c2).2 ⟨hℓ.squarefree,
      (Nat.squarefree_mul c1).2 ⟨hq.squarefree, hr.squarefree⟩⟩) hD fun d hd => ?_
  · rcases (Nat.Prime.dvd_mul hs).1 hsd with h | h
    · exact (Nat.le_of_dvd hq.pos h).trans_lt (hqr.trans hrℓ)
    · exact (Nat.le_of_dvd hr.pos h).trans_lt hrℓ
  · obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 hd
    rcases (Nat.dvd_prime hr).1 hb with rfl | rfl
    · rcases (Nat.dvd_prime hq).1 ha with rfl | rfl
      · exact cyclicStep_prime_pow Nat.prime_two 0
      · simpa using cyclicStep_prime_pow hq 1
    · rw [mul_comm]
      exact cyclicStep_mul_of_lt hr ((Nat.le_of_dvd hq.pos ha).trans_lt hqr)

/-- **70 notes.** -/
theorem isBCI_70 : IsBCI 70 :=
  isBCI_mul_mul_of_large (ℓ := 7) (q := 2) (r := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) onlyTrivialDifferenceSets_70

/-- **154 notes.** -/
theorem isBCI_154 : IsBCI 154 :=
  isBCI_mul_mul_of_large (ℓ := 11) (q := 2) (r := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) onlyTrivialDifferenceSets_154

/-- **165 notes.** -/
theorem isBCI_165 : IsBCI 165 :=
  isBCI_mul_mul_of_large (ℓ := 11) (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) onlyTrivialDifferenceSets_165

end OrbitCover.Squarefree
