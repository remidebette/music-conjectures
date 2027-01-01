module

public import Cui.A11.Diagonal
public import Cui.A11.GrowSupply

/-!
# The finite two-prime-factor theorem

Both construction problems of Assembly.lean are solved from the original
spectral pair. No certificate, grid, divisibility or projected complex
orthogonality occurs among the parameters of the final theorem.
-/

@[expose] public section

namespace A11
open Sync Grow TriplePriority

theorem complex_geometry (p r q s : ℕ) : GeometrySupply ℂ p r q s := by
  intro I J _ _ X Y d nz sz x y
  let g : Sync.System ℂ X Y p r q s := ⟨d,nz,sz,d.gates,d.swap.gates⟩
  exact ⟨g.grid x y,g.noSkip (.inl inferInstance) x y⟩

theorem odd_geometry (K : Type) [Field K] {p q : ℕ}
    (r s : ℕ) (hp : 2 < p) (hq : 2 < q) : GeometrySupply K p r q s := by
  intro I J _ _ X Y d nz sz x y
  let g : Sync.System K X Y p r q s := ⟨d,nz,sz,
    fun ht uv => d.oddBoundary hp ht uv, fun ht uv => d.swap.oddBoundary hq ht uv⟩
  exact ⟨g.grid x y,g.noSkip (.inr ⟨hp,hq⟩) x y⟩

theorem local_grids : LocalGrids :=
  supply (fun p r q s _ _ _ => complex_geometry p r q s)
    (fun _ r _ s _ _ hp lt => odd_geometry _ r s hp (hp.trans lt))

theorem two_axis_trees : Routes.TwoAxisTrees := local_grids.plain

theorem binary_trees : Routes.BinaryTrees := local_grids.binary

theorem core : Core := Routes.core_of_trees two_axis_trees binary_trees

theorem common : Goal := goal_of_core core

/-- For every positive group order, every positive size with at most
two distinct prime divisors, and every spectrum, choose ONE finite T.
All genuine partners tile with T, and their common size divides N. -/
theorem finite (N m : ℕ) (hN : 0 < N) (hm : 0 < m) (few : m.primeFactors.card ≤ 2) :
    Check.Literal N m :=
  Routes.conditional_finite two_axis_trees binary_trees N m hN hm few

theorem divides {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (hs : SpectralPair A B) (hm : 0 < B.card) (few : B.card.primeFactors.card ≤ 2) :
    B.card ∣ N := by
  obtain ⟨T,hT⟩ := common_iff_explicit.mp (common N _ hm few) B rfl
  exact (hT A hs.1 (by simpa only [IndependentCheck.character_of_lifts] using hs.2)).2

end A11
