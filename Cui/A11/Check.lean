module

public import Cui.A11.Statement

/-! Independent definition using lifted complex phases and bijectivity.
The full result is supplied by A11.finite in Finite.lean. -/

@[expose] public section

namespace A11.Check

def Literal (n s : ℕ) : Prop :=
  ∀ Y : Finset (ZMod n), Y.card = s →
  ∃ T : Finset (ZMod n), ∀ X : Finset (ZMod n), X.card = s →
    (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b →
      (∑ t ∈ X, Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) *
        ((a.val : ℂ) - (b.val : ℂ)) / (n : ℂ))) = 0) →
    Function.Bijective (fun v : X × T ↦ v.1.val + v.2.val) ∧ s ∣ n

theorem powers (n p k : ℕ) (hn : 0 < n) (hp : p.Prime) : Literal n (p^k) :=
  prime_power_explicit n p k hn hp

theorem products (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) : Literal n (p*q) := semiprime_explicit n p q hn hp hq lt

theorem even (n q k : ℕ) (hn : 0 < n) (hq : q.Prime) (gt : 2 < q)
    (lt : 2^k < q) : Literal n (2^k*q) := even_large_explicit n q k hn hq gt lt

theorem remaining :
    (∀ n s : ℕ, 0 < n → 0 < s → s.primeFactors.card ≤ 2 → Literal n s) ↔ A11.Core :=
  explicit_iff_core

end A11.Check
