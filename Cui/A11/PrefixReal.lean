module

public import Cui.A11.States

/-!
# Local two-axis data from the original spectral pair

For the odd conductor we reduce only the coefficient field. The natural
labels, their multiplicities, and all the original row and column indices
are retained. In characteristic two the Gram scalar is nonzero precisely
when the point count is odd.
-/

@[expose] public section

namespace A11.Sync
open TriplePriority ZMod Prefix

variable {N p r q s c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

private theorem complex_root (n : ℕ) (hn : n ≠ 0) :
    ∃ a : ℂ, IsPrimitiveRoot a n := by
  let _ : NeZero n := ⟨hn⟩
  exact ⟨stdAddChar (1 : ZMod n), by
    simpa only [ZMod.addOrderOf_one] using primitive_value (1 : ZMod n)⟩

/-- Includes p = 2 or q = 2 and either exponent zero. -/
theorem Data.complex (hs : SpectralPair A B) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hN : N = p ^ r * q ^ s) :
    Data ℂ (label A) (label B) p r q s := by
  have co := (Nat.coprime_primes hp hq).mpr ne
  exact ⟨hp, hq, Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hq.ne_zero,
    complex_root _ (pow_pos hp.pos r).ne', complex_root _ (pow_pos hq.pos s).ne',
    rows_of_spectral hs co (.full hN), rows_of_spectral hs.symm co (.full hN)⟩

theorem binary_cast {n : ℕ} (hn : Odd n) :
    (n : AlgebraicClosure (ZMod 2)) = 1 := by
  rw [CharP.cast_eq_mod _ 2, Nat.odd_iff.mp hn, Nat.cast_one]

/-- All primitive substitutions in characteristic two. This conclusion
alone records off-diagonal orthogonality. Use binary_cast on an odd
point count for the diagonal entries. -/
theorem Data.binary (hs : SpectralPair A B) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hN : N = 2 ^ c * (p ^ r * q ^ s)) (op : Odd p) (oq : Odd q) :
    Data (AlgebraicClosure (ZMod 2)) (label A) (label B) p r q s := by
  have co := (Nat.coprime_primes hp hq).mpr ne
  have hc : Conductor (AlgebraicClosure (ZMod 2)) N (p ^ r * q ^ s) :=
    .binary c hN (op.pow.mul oq.pow)
  exact ⟨hp, hq, (binary_cast op).trans_ne one_ne_zero, (binary_cast oq).trans_ne one_ne_zero,
    exists_binary_root op.pow, exists_binary_root oq.pow,
    rows_of_spectral hs co hc, rows_of_spectral hs.symm co hc⟩

end A11.Sync
