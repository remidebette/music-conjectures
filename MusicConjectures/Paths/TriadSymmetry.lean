module

public import KnownResults.Combinatorics.Graph.ArcTransitiveHaar
public import MusicConjectures.Paths.FairClock

/-!
# When the three moves between triads are interchangeable

In the triad graph of `FairClock`, on the note clock `ZMod n`, the move `i` joins the major triad on
`r` to the minor triad on `r + c i`; with 12 notes and the offsets 0, 4, 9 the moves are P, L and R.
The offsets are the notes of a chord of the kind considered, up to transposition. The graph treats
its three moves alike when its symmetries carry any step to any other, that is when it is
arc-transitive.

**`triad_isArcTransitive_iff`**: for a connected triad graph this happens exactly when the three
offsets satisfy `a² + b² + c² = ab + bc + ca` modulo `n`, or when `n` is 4 or 8 and they are
`z, z + d, z + 3d`.

**`not_isArcTransitive_triad_of_even`**: it never happens for an even `n` other than 4 and 8, so for
no chord of 12 or 24 notes; `plr_not_isArcTransitive` is the case of P, L and R. The first values
where it does happen are `n = 3, 4, 7, 8, 13, 19, 21, 31`.

The theorem on graphs is that of D. Marušič and T. Pisanski, Croat. Chem. Acta 73 (2000) 969–981,
Theorem 1, pp. 974–975 (`SimpleGraph.isArcTransitive_cyclicHaar_iff`). Ours (no source): reading it
on the triads.
-/

@[expose] public section

namespace FairClock

open SimpleGraph

variable {n : ℕ} [NeZero n]

/-- The triad graph is the cyclic Haar graph of its offsets: the major triads are the first copy of
the note clock, the minor triads the second. -/
def triadIsoCyclicHaar (c : Fin 3 → ZMod n) : triad c ≃g cyclicHaar {c 0, c 1, c 2} where
  toFun
    | (r, false) => .inl r
    | (r, true) => .inr r
  invFun
    | .inl r => (r, false)
    | .inr r => (r, true)
  left_inv := by rintro ⟨r, _ | _⟩ <;> rfl
  right_inv := by rintro (r | r) <;> rfl
  map_rel_iff' := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩
    · simp [triad, fromRel_adj, rel, cyclicHaar]
    · simp [triad, fromRel_adj, rel, cyclicHaar, Fin.exists_fin_succ, sub_eq_iff_eq_add']
    · simp [triad, fromRel_adj, rel, cyclicHaar, Fin.exists_fin_succ, sub_eq_iff_eq_add']
    · simp [triad, fromRel_adj, rel, cyclicHaar]

/-- **The three moves of a connected triad graph are interchangeable exactly when the offsets
satisfy one equation, but for two exceptions on 4 and 8 notes.** -/
theorem triad_isArcTransitive_iff {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hgen : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    (triad c).IsArcTransitive ↔
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = c 0 * c 1 + c 1 * c 2 + c 2 * c 0 ∨
      (n = 4 ∨ n = 8) ∧ ∃ z d, ({c 0, c 1, c 2} : Set (ZMod n)) = {z, z + d, z + 3 * d} := by
  rw [← isArcTransitive_cyclicHaar_iff (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
    hgen]
  exact ⟨fun h => h.of_iso (triadIsoCyclicHaar c).symm, fun h => h.of_iso (triadIsoCyclicHaar c)⟩

/-- On an even number of notes other than 4 and 8, the three moves are never interchangeable. -/
theorem not_isArcTransitive_triad_of_even (hn : 2 ∣ n) (h4 : n ≠ 4) (h8 : n ≠ 8)
    {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hgen : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) : ¬ (triad c).IsArcTransitive :=
  fun h => not_isArcTransitive_cyclicHaar_of_even hn h4 h8 (hc.ne (by decide)) (hc.ne (by decide))
    (hc.ne (by decide)) hgen (h.of_iso (triadIsoCyclicHaar c).symm)

/-- No symmetry of the graph of the 24 triads makes P, L and R interchangeable. -/
theorem plr_not_isArcTransitive : ¬ (triad (![0, 4, 9] : Fin 3 → ZMod 12)).IsArcTransitive := by
  refine not_isArcTransitive_triad_of_even (by decide) (by decide) (by decide) (by decide) ?_
  refine AddSubgroup.eq_top_iff' _ |>.mpr fun x => AddSubgroup.mem_closure_pair.mpr ?_
  revert x
  have : ∀ x : ZMod 12, ∃ a b : Fin 12, (a : ℕ) • (4 - 0 : ZMod 12) + (b : ℕ) • (9 - 0) = x := by
    decide
  intro x
  obtain ⟨a, b, h⟩ := this x
  exact ⟨(a : ℕ), (b : ℕ), by rw [natCast_zsmul, natCast_zsmul]; exact h⟩

end FairClock
