module

public import Cui.A11.GrowGrid
public import Cui.A11.PrefixReal

/-! Apply the abstract grid result in the two relevant fields, using
the original point labels even in characteristic two. -/

@[expose] public section

namespace A11.Grow
open Sync

def GeometrySupply (K : Type) [Field K] (p r q s : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (X : I → ℕ) (Y : J → ℕ),
    Data K X Y p r q s → (Fintype.card I : K) ≠ 0 → Fintype.card I = Fintype.card J →
      ∀ (x : I) (y : J),
        Axes.Grid r s
          (fun h u ↦ Edge K Y X y x p r q (r-h) (s-u) h u)
          (fun h u ↦ Edge K X Y x y p r q h u (r-h) (s-u)) ∧
        Axes.NoSkip r s
          (fun h u ↦ Edge K Y X y x p r q (r-h) (s-u) h u)
          (fun h u ↦ Edge K X Y x y p r q h u (r-h) (s-u))

theorem supply (plain : ∀ p r q s : ℕ, p.Prime → q.Prime → p < q → GeometrySupply ℂ p r q s)
    (odd : ∀ p r q s : ℕ, p.Prime → q.Prime → 2 < p → p < q →
      GeometrySupply (AlgebraicClosure (ZMod 2)) p r q s) : LocalGrids := by
  intro p q hp hq lt k l _ _ _ D a b N inst h2 he A B hB hs
  have sz : Fintype.card A = Fintype.card B := by simpa using hs.1
  have count : Fintype.card A = p^k*q^l := by simpa using hs.1.trans hB
  by_cases ed : D = 0
  · rw [ed,pow_zero,one_mul] at he
    have d := Data.complex hs hp hq lt.ne he
    have nz : (Fintype.card A : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [count]; exact (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne')
    exact arena_of_grid d nz sz (plain p a q b hp hq lt _ _ d nz sz)
  · have gt := lt_of_le_of_ne hp.two_le (fun h ↦ ed (h2 h.symm))
    have op := hp.odd_of_ne_two gt.ne'
    have oq := hq.odd_of_ne_two (gt.trans lt).ne'
    have d := Data.binary hs hp hq lt.ne he op oq
    have hm : Odd (Fintype.card A) := by rw [count]; exact op.pow.mul oq.pow
    have nz := (binary_cast hm).trans_ne one_ne_zero
    exact arena_of_grid d nz sz (odd p a q b hp hq gt lt _ _ d nz sz)

end A11.Grow
