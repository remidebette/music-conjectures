module

public import MusicConjectures.Harmony.ProgressionDistance
public import MusicConjectures.Paths.TriadCycles

/-!
# The P, L, R distance, computed, and distances between progressions checked by Lean

Mathlib's distance in a graph, `SimpleGraph.dist`, is defined as a least length and cannot be
evaluated. To check examples of `ProgressionDistance` by computation, this file gives a table
`plrDist` of the number of P, L, R moves between two triads on 12 notes and proves it is the graph
distance (`dist_plr_eq`).

The proof needs no search algorithm: a table `f` is the distance of a graph as soon as it is `0`
from a vertex to itself, it changes by at most one along an edge, and from every other vertex some
neighbour is one step closer (`SimpleGraph.dist_eq_of_forall_adj`). These three facts are checked
for the table by `decide`. The table itself is read from two rows (from C major and from C minor,
written `(0, false)` and `(0, true)`), since transposing is an automorphism of the graph.

Examples, with gap cost `g = 2` (deleting or inserting a chord costs 2, replacing one triad by
another costs the number of P, L, R moves between them, at most 4), checked by the kernel:

* `C Am F G` and `C G Am F`: edit distance 4, and 4 as loops;
* `C G Am F` and `Am F C G`: edit distance 8, but 0 as loops, since one is a rotation of the
  other;
* `C F G` and `C Dm G`: 1, the F major and D minor triads being one R move apart.

They agree with `scripts/progression_distance.py`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **A table of distances, checked edge by edge.** If `f` is zero on the diagonal, grows by at
most one along an edge, and from any vertex other than `b` some neighbour is one step closer to
`b`, then `f` is the distance in `G`. -/
theorem dist_eq_of_forall_adj {f : V → V → ℕ} (h0 : ∀ b, f b b = 0)
    (hlip : ∀ a c b, G.Adj a c → f a b ≤ f c b + 1)
    (hdesc : ∀ a b, a ≠ b → ∃ c, G.Adj a c ∧ f c b + 1 = f a b) (a b : V) :
    G.dist a b = f a b := by
  have hle : ∀ (a b : V) (p : G.Walk a b), f a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp [h0]
    | cons h p ih => exact (hlip _ _ _ h).trans (by simp [ih])
  have hwalk : ∀ k a, f a b = k → ∃ p : G.Walk a b, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro a ha
      by_cases hab : a = b
      · subst hab; exact ⟨.nil, rfl⟩
      · obtain ⟨c, -, hc⟩ := hdesc a b hab; omega
    | succ k ih =>
      intro a ha
      by_cases hab : a = b
      · subst hab; rw [h0] at ha; omega
      · obtain ⟨c, hac, hc⟩ := hdesc a b hab
        obtain ⟨p, hp⟩ := ih c (by omega)
        exact ⟨.cons hac p, by simp [hp]⟩
  obtain ⟨p, hp⟩ := hwalk _ a rfl
  refine le_antisymm (hp ▸ dist_le p) ?_
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact hq ▸ hle a b q

end SimpleGraph

namespace PLRDistance

open Cslib.Algorithms.Lean.EditDistance ProgressionDistance

/-- The number of P, L, R moves from a triad to another, on 12 notes: `(r, false)` is the major
triad on `r`, `(r, true)` the minor one. By transposition it depends on the difference of the
roots and the two modes. -/
def plrDist (x y : ZMod 12 × Bool) : ℕ :=
  let d := (y.1 - x.1).val
  match x.2, y.2 with
  | false, false => [0, 4, 4, 2, 2, 2, 4, 2, 2, 2, 4, 4].getD d 0
  | false, true => [1, 3, 3, 3, 1, 3, 3, 3, 3, 1, 5, 3].getD d 0
  | true, false => [1, 3, 5, 1, 3, 3, 3, 3, 1, 3, 3, 3].getD d 0
  | true, true => [0, 4, 4, 2, 2, 2, 4, 2, 2, 2, 4, 4].getD d 0

/-- The P, L, R graph on 12 notes, as a triad graph. -/
abbrev plr : SimpleGraph (ZMod 12 × Bool) := FairClock.triad ![0, 4, 9]

instance : DecidableRel plr.Adj := fun x y => by
  unfold plr FairClock.triad FairClock.rel
  infer_instance

/-- **The table is the P, L, R distance.** -/
theorem dist_plr_eq (x y : ZMod 12 × Bool) : plr.dist x y = plrDist x y :=
  SimpleGraph.dist_eq_of_forall_adj (by decide) (by decide) (by decide) x y

/-- The edit costs of `ProgressionDistance` for P, L, R, from the table. -/
theorem chordCosts_dist_plr (g : ℕ) : chordCosts plr.dist g = chordCosts plrDist g := by
  simp only [chordCosts, dist_plr_eq]

/-! ### Examples -/

/-- The triad on root `r`, major or minor. -/
abbrev maj (r : ZMod 12) : ZMod 12 × Bool := (r, false)
abbrev min (r : ZMod 12) : ZMod 12 × Bool := (r, true)

example : plr.dist (maj 0) (min 9) = 1 := by rw [dist_plr_eq]; decide
example : plr.dist (maj 0) (maj 7) = 2 := by rw [dist_plr_eq]; decide

example : editDist (chordCosts plr.dist 2) [maj 0, min 9, maj 5, maj 7] [maj 0, maj 7, min 9, maj 5] = 4 := by
  rw [chordCosts_dist_plr]; decide
example : cyclicEditDist (chordCosts plr.dist 2) [maj 0, min 9, maj 5, maj 7]
    [maj 0, maj 7, min 9, maj 5] = 4 := by
  rw [chordCosts_dist_plr]; decide
example : editDist (chordCosts plr.dist 2) [maj 0, maj 7, min 9, maj 5]
    [min 9, maj 5, maj 0, maj 7] = 8 := by
  rw [chordCosts_dist_plr]; decide
example : cyclicEditDist (chordCosts plr.dist 2) [maj 0, maj 7, min 9, maj 5]
    [min 9, maj 5, maj 0, maj 7] = 0 := by
  rw [chordCosts_dist_plr]; decide
example : cyclicEditDist (chordCosts plr.dist 2) [maj 0, maj 5, maj 7] [maj 0, min 2, maj 7] = 1 := by
  rw [chordCosts_dist_plr]; decide

end PLRDistance
