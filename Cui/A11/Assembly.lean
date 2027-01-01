module

public import Cui.A11.Check
public import Cui.A11.Routes

/-! Final wiring for A11. Both construction problems below are solved in
Finite.lean. They are not part of the definition of the target. -/

@[expose] public section

namespace A11.Routes
open TriplePriority

/-- For two prime axes, construct grids and through-trees.
Endpoints and all trees may depend on the individual spectral pair. -/
def TwoAxisTrees : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∀ k l : ℕ, 0 < k → 0 < l → (1 < k ∨ 1 < l) →
  ∀ a b N : ℕ, ∀ [NeZero N], N = p^a * q^b →
  ∀ A B : Finset (ZMod N), B.card = p^k * q^l → SpectralPair A B →
    ∀ x ∈ A, ∀ y ∈ B, ∃ L R, Network A B x y p q a b L R

/-- With an additional binary coordinate, construct the odd-branch
trees directly from the genuine pair, before any complex projection. -/
def BinaryTrees : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q →
  ∀ k l : ℕ, 0 < k → 0 < l → (1 < k ∨ 1 < l) →
  ∀ c a b N : ℕ, ∀ [NeZero N], 0 < c → N = 2^c * (p^a * q^b) →
  ∀ A B : Finset (ZMod N), B.card = p^k * q^l → SpectralPair A B →
    Binary.Certificate A B c

theorem of_two_axis_trees (trees : TwoAxisTrees)
    {p q k l a b N : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hk : 0 < k) (hl : 0 < l) (rep : 1 < k ∨ 1 < l)
    (he : N = p^a * q^b) : CommonAt N (p^k * q^l) := by
  apply Family.common_of_geometry hp hq lt.ne
    ((dvd_mul_right (p^a) (q^b)).trans he.symm.dvd)
    ((dvd_mul_left (q^b) (p^a)).trans he.symm.dvd)
    (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  intro B hB y hy A hs x hx
  obtain ⟨L,R,net⟩ := trees p q hp hq lt k l hk hl rep a b N he A B hB hs x hx y hy
  exact ⟨L,R,net.geometry hp hq hy hs⟩

theorem core_of_trees (plain : TwoAxisTrees) (binary : BinaryTrees) : Core := by
  intro p q hp hq lt k l hk hl rep c a b N inst h2 he
  by_cases e : c = 0
  · rw [e,pow_zero,one_mul] at he
    exact of_two_axis_trees plain hp hq lt hk hl rep he
  have gt : 2 < p := by have := hp.two_le; exact lt_of_le_of_ne this (fun he => e (h2 he.symm))
  have op := hp.odd_of_ne_two gt.ne'
  have oq := hq.odd_of_ne_two (gt.trans lt).ne'
  let _ : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  rw [mul_assoc] at he
  apply Binary.common_remove_two he (op.pow.mul oq.pow) (op.pow.mul oq.pow)
  · exact binary p q hp hq gt lt k l hk hl rep c a b N (Nat.pos_of_ne_zero e) he
  exact of_two_axis_trees plain hp hq lt hk hl rep rfl

/-- Conditional assembly, with the independent statement on the right. -/
theorem conditional_finite (plain : TwoAxisTrees) (binary : BinaryTrees)
    (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (few : m.primeFactors.card ≤ 2) :
    Check.Literal N m :=
  Check.remaining.mpr (core_of_trees plain binary) N m hN hm few

end A11.Routes
