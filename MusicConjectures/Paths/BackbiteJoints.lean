module

public import MusicConjectures.Paths.BackbiteJointsThree
public import MusicConjectures.Paths.BackbiteJointsFour
public import MusicConjectures.Paths.BackbiteJointsFive
public import MusicConjectures.Paths.BackbiteJointsSix

/-!
# Up to six joints with the crossing property

On a graph with the crossing property (every Hamiltonian path has a crossing), whatever its number of
vertices:

* `CrossingProperty.loopsLinked_six`: **a Hamiltonian path with at most six joints relative to a loop
  is linked by backbites to a path of that loop**;
* `CrossingProperty.linked_of_card_sdiff_le_seven`: so **two Hamiltonian cycles that differ by at most
  seven edges are linked**;
* `CrossingProperty.linked_of_joints_steps_le_five`: **two Hamiltonian paths that differ by at most
  five steps are linked**.

**Why.** Two joints are never too many, on any graph (`BackbiteNear`). Each further joint is a finite
check: the path is cut at its joints in blocks of any length, the loop meets them in finitely many
orders, and each order has a certificate that the kernel checks (`BackbiteBlocks`, `BackbiteOrders`).

What is left for all Hamiltonian paths is the same step from seven joints on
(`CrossingProperty.backbiteLinked_of_step_six`). The question is A. Kazazi's (`Backbite`), in the wide
form of `BackbiteCrossing`; the theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open HamCycles

variable {V : Type*} {G : SimpleGraph V}

/-- **Six joints are never too many**, with the crossing property. -/
theorem CrossingProperty.loopsLinked_six (hG : CrossingProperty G) : LoopsLinked G 6 :=
  have h3 : LoopsLinked G 3 := Blocks.succ_of_tree hG loopsLinked_two _ _ Blocks.checkTree_three
  have h4 : LoopsLinked G 4 := Blocks.succ_of_tree hG h3 _ _ Blocks.checkTree_four
  have h5 : LoopsLinked G 5 := Blocks.succ_of_tree hG h4 _ _ Blocks.checkTree_five
  Blocks.succ_of_tree hG h5 _ _ Blocks.checkTree_six

/-- **On a graph with the crossing property, two Hamiltonian cycles that differ by at most seven
edges are linked by backbites.** -/
theorem CrossingProperty.linked_of_card_sdiff_le_seven [DecidableEq V] (hG : CrossingProperty G)
    {l m : List V} (hl : IsHamPath G l) (hlj : EndsJoined G l) (hm : IsHamPath G m)
    (hmj : EndsJoined G m) (h3 : 3 ≤ l.length)
    (h : ((cycleEdges l).toFinset \ (cycleEdges m).toFinset).card ≤ 7) : Linked G l m :=
  hG.loopsLinked_six.linked_of_card_sdiff_le hl hlj hm hmj h3 h

/-- **On a graph with the crossing property, two Hamiltonian paths that differ by at most five steps
are linked by backbites.** -/
theorem CrossingProperty.linked_of_joints_steps_le_five (hG : CrossingProperty G) {l m : List V}
    (hl : IsHamPath G l) (hm : IsHamPath G m) (h : joints (steps m) l ≤ 5) : Linked G l m :=
  hG.linked_of_joints_steps_le hG.loopsLinked_six hl hm h

/-- **What is left**: on a graph with the crossing property, backbites link all Hamiltonian paths as soon
as, for each `k ≥ 6` such that `k` joints are never too many, a path with `k + 1` joints relative to
a loop is linked to one with at most `k`. That step (`hs`) is a hypothesis here; it is open. -/
theorem CrossingProperty.backbiteLinked_of_step_six (hG : CrossingProperty G)
    (hs : ∀ k, 6 ≤ k → LoopsLinked G k → ∀ D : SimpleGraph V, IsLoop D → D ≤ G →
      ∀ l, IsHamPath G l → joints D l = k + 1 → ∃ l', Linked G l l' ∧ joints D l' ≤ k) :
    BackbiteLinked G := by
  have key : ∀ k, LoopsLinked G (k + 6) := by
    intro k
    induction k with
    | zero => exact hG.loopsLinked_six
    | succ k ih =>
      intro D hD hDG l hl hj
      rcases Nat.lt_or_ge (joints D l) (k + 7) with h | h
      · exact ih D hD hDG l hl (by omega)
      · obtain ⟨l', h1, h2⟩ := hs (k + 6) (by omega) ih D hD hDG l hl (by omega)
        obtain ⟨l'', h3, h4⟩ := ih D hD hDG l' (h1.isHamPath hl) h2
        exact ⟨l'', h1.trans h3, h4⟩
  exact fun l m hl hm =>
    hG.linked_of_joints_steps_le (k := joints (steps m) l + 5) (key _) hl hm (by omega)

end Backbite
