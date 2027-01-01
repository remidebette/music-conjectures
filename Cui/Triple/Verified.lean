module

public import Cui.Triple.Main
public import Cui.Triple.GeneralSecond
public import Cui.Triple.OddSemiprime

/-! Subfamilies used before the final double-repeat argument. -/

@[expose] public section

namespace TriplePriority

theorem verified_common {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : p = 2 ∨ Odd N ∨ ¬ p^2 ∣ N ∨ ¬ q^2 ∣ N) : CommonAt N (p*q*r) := by
  rcases h with h | h | h | h
  · exact triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inl h)
  · exact triple_odd_modulus hp hq hr hpq hqr h
  · exact triple_of_smallest_square_free dyadic_middle hp hq hr hpq hqr h
  · exact triple_second hp hq hr hpq hqr h

theorem verified_common_explicit {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : p = 2 ∨ Odd N ∨ ¬ p^2 ∣ N ∨ ¬ q^2 ∣ N)
    (B : Finset (ZMod N)) (hB : B.card = p*q*r) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, ZMod.stdAddChar (x * (u-v)) = (0 : ℂ)) →
      ∀ z : ZMod N, ∃! atpair : ZMod N × ZMod N,
        atpair.1 ∈ A ∧ atpair.2 ∈ T ∧ atpair.1 + atpair.2 = z := by
  obtain ⟨T,hT⟩ := verified_common hp hq hr hpq hqr h B hB
  exact ⟨T,fun A hA hs ↦ hT A hA ⟨hA.trans hB.symm,hs⟩⟩

/-- Both smaller primes repeat, and an extra binary factor is present. -/
def DoubleRepeatGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ c a b : ℕ, 0 < c → 2 ≤ a → 2 ≤ b →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r → CommonAt N (p*q*r)

theorem triple_iff_double_repeat : TripleGoal ↔ DoubleRepeatGoal := by
  constructor
  · intro h p q r hp hq hr _ hpq hqr c a b _ _ _ N inst _
    exact h p q r hp hq hr hpq hqr N
  · intro h
    apply triple_residual.mpr
    intro p q r hp hq hr h2 hpq hqr c a b hc ha hb N inst he
    by_cases hb' : 2 ≤ b
    · exact h p q r hp hq hr h2 hpq hqr c a b hc ha hb' N he
    have hb1 : b=1 := by omega
    have hn : N=2^c*(p^a*(q*r)) := by rw [he,hb1,pow_one]; ring
    have hl : ¬p ∣ q*r := hp.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
        ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
    have ho : Odd (p^a*(q*r)) := (hp.odd_of_ne_two h2.ne').pow.mul
      ((hq.odd_of_ne_two (h2.trans hpq).ne').mul (hr.odd_of_ne_two
        ((h2.trans hpq).trans hqr).ne'))
    rw [mul_assoc p q r]
    exact common_one_odd_axis hp h2 hn hl ho

/-- The point count can contain four distinct primes and a square.
Here 5775 = 3·1925 with 1925 = 5²·7·11. -/
theorem common_5775 : CommonAt 13305600 5775 :=
  common_one_odd_axis (p:=3) (L:=1925) (a:=3) (c:=8) (by decide) (by decide)
    (by decide) (by decide) (Nat.odd_iff.mpr (by decide))

end TriplePriority
