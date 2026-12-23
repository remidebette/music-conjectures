module

public import KnownResultsCslib.Computability.CyclicEditDistance
public import MusicConjectures.Paths.FairClock
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distance between two progressions

How far apart are two chord progressions? Turn one into the other by edits: delete a chord or
insert one at cost `g` (the *gap cost*), or replace a chord by another at a cost that grows with
how far apart the two chords are. The least total cost is the *edit distance* (cslib-frontier's
`Cslib.Algorithms.Lean.EditDistance.editDist`). Replacing a chord never costs more than deleting
it and inserting the other, so the replacement cost is `min (d a b) (2 * g)` for a distance `d`
between chords (`chordCosts`). In the main example `d` is the number of P, L, R moves between two
triads, the distance in the triad graph (`chordCosts_dist`).

* `isMetric_chordCosts`, `isSymmetric_chordCosts`: when `d` is zero on the diagonal and
  satisfies the triangle inequality, so do these costs; when `d` is symmetric, they are. Then
  cslib-frontier's `editDist_triangle`, `editDist_comm` and `editDist_eq_zero_iff` say that the
  edit distance is a metric on progressions (zero only on equal ones when `g > 0` and `d`
  separates chords).
* Loops have no first chord. Their distance is the cyclic edit distance
  (`Cslib.Algorithms.Lean.EditDistance.cycleEditDist`, in `KnownResultsCslib`): the least edit
  distance over rotations. It is enough to rotate one of the two loops, and on loops (Mathlib's
  `Cycle`) it is again a metric (`cycleEditDist_triangle`, `cycleEditDist_eq_zero_iff`).
  Some cyclic distances used for chord sequences are not metrics; this one is.
* `Cslib.Algorithms.Lean.EditDistance.editDist_map_equiv`,
  `Cslib.Algorithms.Lean.EditDistance.cyclicEditDist_map_equiv`: renaming the chords by a
  bijection that keeps the costs keeps both distances. So any automorphism of the triad graph
  keeps them (`cyclicEditDist_map_iso`), and transposing two progressions by the same interval
  does too (`transpose`, `cyclicEditDist_transpose`).

`PLRDistance.lean` computes the P, L, R distance and checks examples by kernel computation.
`scripts/progression_distance.py` computes examples on the P, L, R graph by brute force over
rotations, and checks on all short words that rotating one side is enough and that the triangle
inequality holds.

**Sources.** P. Charalampopoulos, S. P. Pissis, J. Radoszewski, W. Rytter, T. Waleń, W. Zuba,
*Approximate Circular Pattern Matching Under Edit Distance*, STACS 2024,
https://ir.cwi.nl/pub/34041/34041.pdf, p. 24:2 (edit distance up to rotation). W. B. de Haas,
M. Wiering, R. C. Veltkamp, *A Geometrical Distance Measure for Determining the Similarity of
Musical Harmony*, Utrecht University, UU-CS-2011-015,
https://ics-archive.science.uu.nl/research/techreps/repo/CS-2011/2011-015.pdf, pp. 9–10 (their
cyclic-shift distance between chord sequences is not a metric). M. Granroth-Wilding, PhD thesis,
University of Edinburgh (2013), §5.3.7.1, pp. 121–123 (edit distance between paths of chords in
the tonal space).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.EditDistance

open List

variable {α : Type*} (C : Costs α)

/-- An edit operation with its letters renamed. -/
private def mapOp (e : α → α) : EditOp α → EditOp α
  | .del a => .del (e a)
  | .ins b => .ins (e b)
  | .sub a b => .sub (e a) (e b)

private theorem src_map (e : α → α) (s : EditScript α) :
    EditScript.src (s.map (mapOp e)) = (EditScript.src s).map e := by
  induction s with
  | nil => simp
  | cons o s ih => cases o <;> simp [mapOp, EditOp.src, ih]

private theorem tgt_map (e : α → α) (s : EditScript α) :
    EditScript.tgt (s.map (mapOp e)) = (EditScript.tgt s).map e := by
  induction s with
  | nil => simp
  | cons o s ih => cases o <;> simp [mapOp, EditOp.tgt, ih]

private theorem editDist_map_le (e : α → α) (hdel : ∀ a, C.del (e a) = C.del a)
    (hins : ∀ a, C.ins (e a) = C.ins a) (hsub : ∀ a b, C.sub (e a) (e b) = C.sub a b)
    (x y : List α) : editDist C (x.map e) (y.map e) ≤ editDist C x y := by
  have hcost (s : EditScript α) : EditScript.cost C (s.map (mapOp e)) = EditScript.cost C s := by
    induction s with
    | nil => simp
    | cons o s ih => cases o <;> simp [mapOp, EditOp.cost, hdel, hins, hsub, ih]
  have h := editDist_le_cost C ((optScript C x y).map (mapOp e))
  rwa [src_map, tgt_map, src_optScript, tgt_optScript, hcost, cost_optScript] at h

/-- Renaming the letters by a bijection that keeps all costs keeps the edit distance. -/
theorem editDist_map_equiv (e : α ≃ α) (hdel : ∀ a, C.del (e a) = C.del a)
    (hins : ∀ a, C.ins (e a) = C.ins a) (hsub : ∀ a b, C.sub (e a) (e b) = C.sub a b)
    (x y : List α) : editDist C (x.map e) (y.map e) = editDist C x y := by
  refine le_antisymm (editDist_map_le C e hdel hins hsub x y) ?_
  have h := editDist_map_le C e.symm (fun a => by simpa using (hdel (e.symm a)).symm)
    (fun a => by simpa using (hins (e.symm a)).symm)
    (fun a b => by simpa using (hsub (e.symm a) (e.symm b)).symm) (x.map e) (y.map e)
  simpa [List.map_map] using h

/-- Renaming the letters by a bijection that keeps all costs keeps the cyclic edit distance. -/
theorem cyclicEditDist_map_equiv (e : α ≃ α) (hdel : ∀ a, C.del (e a) = C.del a)
    (hins : ∀ a, C.ins (e a) = C.ins a) (hsub : ∀ a b, C.sub (e a) (e b) = C.sub a b)
    (x y : List α) : cyclicEditDist C (x.map e) (y.map e) = cyclicEditDist C x y := by
  simp only [cyclicEditDist, length_map, ← map_rotate, editDist_map_equiv C e hdel hins hsub]

end Cslib.Algorithms.Lean.EditDistance

namespace ProgressionDistance

open Cslib.Algorithms.Lean.EditDistance

variable {α : Type*}

/-- Edit costs from a distance `d` between chords and a gap cost `g`: deleting or inserting a
chord costs `g`, replacing `a` by `b` costs `d a b`, capped at `2 * g` (the cost of deleting `a`
and inserting `b`, which an optimal edit would do instead). -/
def chordCosts (d : α → α → ℕ) (g : ℕ) : Costs α where
  del _ := g
  ins _ := g
  sub a b := min (d a b) (2 * g)

variable (d : α → α → ℕ) (g : ℕ)

theorem isMetric_chordCosts (hself : ∀ a, d a a = 0)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) : (chordCosts d g).IsMetric where
  sub_self a := by simp [chordCosts, hself]
  sub_triangle a b c := by
    have := htri a b c
    simp only [chordCosts]
    omega
  sub_le_del_add_ins a b := by simp only [chordCosts]; omega
  del_le_sub_add_del a b := by simp only [chordCosts]; omega
  ins_le_ins_add_sub a b := by simp only [chordCosts]; omega

theorem isSymmetric_chordCosts (hcomm : ∀ a b, d a b = d b a) :
    (chordCosts d g).IsSymmetric where
  del_eq_ins _ := rfl
  sub_comm a b := by simp [chordCosts, hcomm a b]

/-- Two loops are at distance zero exactly when they are equal as loops, when the gap cost is
positive and `d` separates chords. -/
theorem cycleEditDist_chordCosts_eq_zero_iff (hself : ∀ a, d a a = 0)
    (hpos : ∀ a b, a ≠ b → 0 < d a b) (hg : 0 < g) {c₁ c₂ : Cycle α} :
    cycleEditDist (chordCosts d g) c₁ c₂ = 0 ↔ c₁ = c₂ :=
  cycleEditDist_eq_zero_iff _ (fun a => by simp [chordCosts, hself]) (fun _ => hg) (fun _ => hg)
    fun hab => by simp only [chordCosts]; have := hpos _ _ hab; omega

/-! ### Distance in a chord graph -/

variable {V : Type*} (G : SimpleGraph V)

/-- On a connected chord graph, the edit costs from the graph distance satisfy the triangle
inequality and are symmetric: the edit distance and the cyclic edit distance are metrics. -/
theorem isMetric_chordCosts_dist (hG : G.Connected) : (chordCosts G.dist g).IsMetric :=
  isMetric_chordCosts _ g (fun _ => SimpleGraph.dist_self) fun _ _ _ => hG.dist_triangle

theorem isSymmetric_chordCosts_dist : (chordCosts G.dist g).IsSymmetric :=
  isSymmetric_chordCosts _ g fun _ _ => SimpleGraph.dist_comm

/-- An automorphism of the chord graph keeps the cyclic edit distance between two loops. -/
theorem cyclicEditDist_map_iso (φ : G ≃g G) (x y : List V) :
    cyclicEditDist (chordCosts G.dist g) (x.map φ) (y.map φ) =
      cyclicEditDist (chordCosts G.dist g) x y :=
  cyclicEditDist_map_equiv _ φ.toEquiv (fun _ => rfl) (fun _ => rfl)
    (fun a b => by simp [chordCosts, φ.dist_eq]) x y

/-! ### Transposition in the triad graphs -/

variable {n : ℕ} (c : Fin 3 → ZMod n)

/-- Transposing every triad by `t`: an automorphism of the triad graph. -/
def transpose (t : ZMod n) : FairClock.triad c ≃g FairClock.triad c where
  toEquiv := (Equiv.addRight t).prodCongr (Equiv.refl Bool)
  map_rel_iff' {x y} := by
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    simp only [FairClock.triad, SimpleGraph.fromRel_adj, FairClock.rel, Equiv.prodCongr_apply,
      Prod.map, Equiv.coe_addRight, Equiv.refl_apply, ne_eq, Prod.mk.injEq, add_left_inj]
    simp only [add_right_comm _ t, add_left_inj]

/-- Transposing two loops of triads by the same interval keeps their cyclic edit distance. -/
theorem cyclicEditDist_transpose (t : ZMod n) (x y : List (ZMod n × Bool)) :
    cyclicEditDist (chordCosts (FairClock.triad c).dist g) (x.map (transpose c t))
      (y.map (transpose c t)) = cyclicEditDist (chordCosts (FairClock.triad c).dist g) x y :=
  cyclicEditDist_map_iso g _ (transpose c t) x y

end ProgressionDistance
