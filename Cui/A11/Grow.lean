module

public import Cui.A11.GrowNetwork
public import Cui.A11.Assembly

/-!
# A single local construction problem

Only the existence of a legal-piece predicate with the exact local
grids and sibling steps is left as an input here. Neither trees nor
mode-specific assumptions about deleted complex orthogonality occur in it.
-/

@[expose] public section

namespace A11.Grow
open TriplePriority Routes

/-- Construction proved in Finite.lean. P may vary with the pair. It is tested on actual
row and column pieces, not on abstract labels or on individual paths. -/
def LocalGrids : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∀ k l : ℕ, 0 < k → 0 < l → (1 < k ∨ 1 < l) →
  ∀ D a b N : ℕ, ∀ [NeZero N], (p = 2 → D = 0) → N = 2^D * (p^a * q^b) →
  ∀ A B : Finset (ZMod N), B.card = p^k * q^l → SpectralPair A B →
    ∃ P, Arena (A := A) (B := B) P p q a b

theorem LocalGrids.plain (h : LocalGrids) : TwoAxisTrees := by
  intro p q hp hq lt k l hk hl rep a b N inst hn A B hB hs x hx y hy
  obtain ⟨P,g⟩ := h p q hp hq lt k l hk hl rep 0 a b N (fun _ ↦ rfl)
    (by simpa using hn) A B hB hs
  exact g.network hp hq lt.ne hn ⟨x,hx⟩ ⟨y,hy⟩

theorem LocalGrids.binary (h : LocalGrids) : BinaryTrees := by
  intro p q hp hq gt lt k l hk hl rep D a b N inst _ hn A B hB hs
  obtain ⟨P,g⟩ := h p q hp hq lt k l hk hl rep D a b N
    (fun he ↦ (gt.ne' he).elim) hn A B hB hs
  have op := hp.odd_of_ne_two gt.ne'
  have oq := hq.odd_of_ne_two (gt.trans lt).ne'
  exact g.certificate hp hq lt.ne op oq hn hs (by rw [hs.1,hB]; exact op.pow.mul oq.pow)

/-- Conditional assembly, retaining the independently stated quantifiers. -/
theorem LocalGrids.finite (h : LocalGrids)
    (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (few : m.primeFactors.card ≤ 2) :
    Check.Literal N m :=
  conditional_finite h.plain h.binary N m hN hm few

end A11.Grow
