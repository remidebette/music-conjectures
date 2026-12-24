module

public import KnownResults.Combinatorics.Graph.HoneycombContacts
public import MusicConjectures.PureTuning.CommaDrift

/-!
# The tightest families of triads

Take some major and minor triads on the unrolled Tonnetz, the infinite plane where no triad comes
back (`CommaDrift.UTriad`). How many pairs of them can be one `P`, `L` or `R` move apart?

* `isGreatest_ncard_moves`: among `N` triads, at most `2 N - ⌈(N + √(6 N)) / 2⌉` pairs, and some
  family of `N` triads reaches this number.
* `isGreatest_ncard_moves_two_mul`: for `2 n` triads this is `3 n - ⌈√(3 n)⌉`.
* `isGreatest_ncard_moves_six`, `isGreatest_ncard_moves_twenty_four`: six triads have at most `6`
  such pairs (the ring of the six triads that hold one note), twenty-four triads at most `30`.
  The 24 triads of the note clock of 12 notes have 36: there the plane closes up into a torus.

The triads joined by `P`, `L` and `R` are the vertices of the honeycomb lattice (`honeycombIso`),
so this is `Honeycomb.isGreatest_ncard_edgeSet_induce`, the least perimeter of `N` triangles of
F. Harary and H. Harborth, "Extremal animals", *J. Combin. Inform. System Sci.* 1 (1976), no. 1,
1–8; the sources are given there.
-/

@[expose] public section

open Finset Honeycomb CommaDrift

namespace TriadClusters

/-- The unrolled triads joined by `P`, `L`, `R` form the honeycomb lattice. -/
def honeycombIso : Honeycomb.graph ≃g plr where
  toFun p := ((-p.1.2, p.1.1 + p.1.2), p.2)
  invFun x := ((x.1.1 + x.1.2, -x.1.1), x.2)
  left_inv p := by ext <;> simp
  right_inv x := by ext <;> simp
  map_rel_iff' := by
    rintro ⟨⟨a, b⟩, s⟩ ⟨⟨c, d⟩, t⟩
    have key : (∃ m : Move, ((-d, c + d), t) = m.step ((-b, a + b), s)) ↔
        ((-d, c + d), t) = Move.P.step ((-b, a + b), s) ∨
        ((-d, c + d), t) = Move.L.step ((-b, a + b), s) ∨
        ((-d, c + d), t) = Move.R.step ((-b, a + b), s) :=
      ⟨fun ⟨m, h⟩ => by cases m <;> simp [h], by rintro (h | h | h) <;> exact ⟨_, h⟩⟩
    change (∃ m : Move, _ = m.step _) ↔ Honeycomb.Rel _ _ ∨ Honeycomb.Rel _ _
    simp only [Equiv.coe_fn_mk]
    rw [key]
    cases s <;> cases t <;> simp [Move.step, Move.disp, Honeycomb.Rel] <;> omega

private lemma ncard_edgeSet_induce_map (S : Finset Vertex) :
    (plr.induce (S.map honeycombIso.toEquiv.toEmbedding : Set UTriad)).edgeSet.ncard =
      (Honeycomb.graph.induce (S : Set Vertex)).edgeSet.ncard := by
  let e : Honeycomb.graph.induce (S : Set Vertex) ≃g
      plr.induce (S.map honeycombIso.toEquiv.toEmbedding : Set UTriad) :=
    { toEquiv := honeycombIso.toEquiv.subtypeEquiv fun a => by simp
      map_rel_iff' := honeycombIso.map_rel_iff' }
  exact (Nat.card_congr e.mapEdgeSet).symm

private lemma setOf_eq (N : ℕ) :
    {e | ∃ S : Finset UTriad, #S = N ∧ (plr.induce (S : Set UTriad)).edgeSet.ncard = e} =
      {e | ∃ S : Finset Vertex, #S = N ∧
        (Honeycomb.graph.induce (S : Set Vertex)).edgeSet.ncard = e} := by
  ext e
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map honeycombIso.symm.toEquiv.toEmbedding, by rw [card_map, hS], ?_⟩
    have h' : (S.map honeycombIso.symm.toEquiv.toEmbedding).map
        honeycombIso.toEquiv.toEmbedding = S := by
      ext x
      simp only [map_map, mem_map, Function.Embedding.trans_apply]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx => ⟨x, hx, by simp⟩⟩
    rw [← ncard_edgeSet_induce_map, h', h]
  · rintro ⟨S, hS, h⟩
    exact ⟨S.map honeycombIso.toEquiv.toEmbedding, by rw [card_map, hS],
      (ncard_edgeSet_induce_map S).trans h⟩

/-- **The tightest families of `N` triads**: on the unrolled Tonnetz, the most pairs one `P`, `L`
or `R` move apart is `2 N - ⌈(N + √(6 N)) / 2⌉`. -/
theorem isGreatest_ncard_moves (N : ℕ) :
    IsGreatest {e | ∃ S : Finset UTriad, #S = N ∧
      (plr.induce (S : Set UTriad)).edgeSet.ncard = e} (2 * N - ⌈(N + √(6 * N)) / 2⌉₊) :=
  setOf_eq N ▸ isGreatest_ncard_edgeSet_induce N

/-- Among `2 n` triads, the most pairs one move apart is `3 n - ⌈√(3 n)⌉`. -/
theorem isGreatest_ncard_moves_two_mul (n : ℕ) :
    IsGreatest {e | ∃ S : Finset UTriad, #S = 2 * n ∧
      (plr.induce (S : Set UTriad)).edgeSet.ncard = e} (3 * n - ⌈√(3 * n)⌉₊) :=
  setOf_eq (2 * n) ▸ isGreatest_ncard_edgeSet_induce_two_mul n

/-- Six triads have at most six pairs one move apart, and some six have six. -/
theorem isGreatest_ncard_moves_six :
    IsGreatest {e | ∃ S : Finset UTriad, #S = 6 ∧
      (plr.induce (S : Set UTriad)).edgeSet.ncard = e} 6 := by
  have h : √(3 * (3 : ℕ)) = (3 : ℕ) := by
    rw [show (3 * (3 : ℕ) : ℝ) = (3 : ℕ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have := isGreatest_ncard_moves_two_mul 3
  rwa [h, Nat.ceil_natCast] at this

/-- Twenty-four triads have at most thirty pairs one move apart, and some have thirty. -/
theorem isGreatest_ncard_moves_twenty_four :
    IsGreatest {e | ∃ S : Finset UTriad, #S = 24 ∧
      (plr.induce (S : Set UTriad)).edgeSet.ncard = e} 30 := by
  have h : √(3 * (12 : ℕ)) = (6 : ℕ) := by
    rw [show (3 * (12 : ℕ) : ℝ) = (6 : ℕ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have := isGreatest_ncard_moves_two_mul 12
  rwa [h, Nat.ceil_natCast] at this

end TriadClusters
