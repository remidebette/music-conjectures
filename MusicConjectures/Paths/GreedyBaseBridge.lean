module

public import MusicConjectures.Paths.FairCayleyPaths
public import PaperLib.Combinatorics.Polymatroid.Equiv

/-!
# Our greedy vertices and PaperLib's greedy base

`BasePolytope.greedy` (`KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean`) takes an
ordering of the ground set as a list, over an ordered field. PaperLib has integer base
polymatroids (`BasePolymatroid`, `PaperLib/Combinatorics/Polymatroid/BasePolymatroid.lean`) and
Edmonds' greedy base for a linear order of the elements, `BasePolymatroid.greedyBase`
(`PaperLib/Combinatorics/Polymatroid/Equiv.lean`; PaperLib is AI-written, statements read): `x`
gets `rk {y ∈ E | y ≤ x} − rk {y ∈ E | y < x}`. They agree: the greedy vertex of the ground set
listed in increasing order, with the rank read in `ℚ`, is PaperLib's greedy base
(`greedy_sort_eq_greedyBase`). So PaperLib's `isBase_greedyBase` and our `isBase_greedy` are the
same statement on integer polymatroids; only ours has the convex hull.

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace MusicConjectures.GreedyBaseBridge

open Finset

/-- On a strictly increasing list, the greedy vertex at `x` is the rank of the elements up to `x`
minus the rank of those below `x` (both zero apart when `x` is not in the list). -/
theorem greedy_apply_of_sorted {ι 𝕜 : Type*} [LinearOrder ι] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (f : Finset ι → 𝕜) {l : List ι} (hl : l.Pairwise (· < ·)) (x : ι) :
    BasePolytope.greedy f l x =
      f (l.filter (· ≤ x)).toFinset - f (l.filter (· < x)).toFinset := by
  induction l using List.reverseRecOn with
  | nil => simp [BasePolytope.greedy]
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hl
    have hlt : ∀ b ∈ l, b < a := fun b hb => hl.2.2 b hb a (List.mem_singleton_self a)
    rw [FairCayley.greedy_snoc, Pi.add_apply, ih hl.1, List.filter_append, List.filter_append]
    rcases lt_trichotomy x a with hxa | rfl | hax
    · rw [Pi.single_eq_of_ne hxa.ne, add_zero]
      simp [not_le.2 hxa, not_lt.2 hxa.le]
    · have h1 : l.filter (· ≤ x) = l := List.filter_eq_self.2 fun b hb => by simpa using (hlt b hb).le
      have h2 : l.filter (· < x) = l := List.filter_eq_self.2 fun b hb => by simpa using hlt b hb
      simp [h1, h2, List.toFinset_append]
    · have hxl : x ∉ l := fun hx => lt_asymm hax (hlt x hx)
      have heq : l.filter (· ≤ x) = l.filter (· < x) :=
        List.filter_congr fun b hb => by
          simp [le_iff_lt_or_eq, show b ≠ x from fun h => hxl (h ▸ hb)]
      rw [Pi.single_eq_of_ne hax.ne', heq]
      simp [hax.le, hax]

/-- **Our greedy vertex is PaperLib's greedy base.** For an integer base polymatroid `P` on a
linearly ordered type, the greedy vertex of `P.E` listed in increasing order, for the rank read
in `ℚ`, is `P.greedyBase`. -/
theorem greedy_sort_eq_greedyBase {α : Type*} [LinearOrder α] (P : BasePolymatroid α) (x : α) :
    BasePolytope.greedy (fun A => (P.rk A : ℚ)) P.E.sort x = P.greedyBase x := by
  rw [greedy_apply_of_sorted _ (Finset.sortedLT_sort P.E).pairwise x]
  have hf : ∀ p : α → Prop, [DecidablePred p] →
      (P.E.sort.filter (fun y => decide (p y))).toFinset = P.E.filter p := by
    intro p _
    ext y; simp
  rw [hf, hf]
  by_cases hx : x ∈ P.E
  · rw [BasePolymatroid.greedyBase_apply_of_mem _ hx]; push_cast; rfl
  · rw [BasePolymatroid.greedyBase_apply_of_notMem _ hx]
    have : P.E.filter (· ≤ x) = P.E.filter (· < x) :=
      filter_congr fun y hy => by
        simp [le_iff_lt_or_eq, show y ≠ x from fun h => hx (h ▸ hy)]
    rw [this, sub_self, Int.cast_zero]

end MusicConjectures.GreedyBaseBridge
