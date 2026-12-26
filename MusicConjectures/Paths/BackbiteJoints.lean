module

public import MusicConjectures.Paths.BackbiteJointsFour
public import MusicConjectures.Paths.BackbiteJointsFive
public import MusicConjectures.Paths.BackbiteJointsSix

/-!
# Up to six joints, and paths that differ by at most five steps

On a graph with the crossing property (every Hamiltonian path has a crossing), **a Hamiltonian path with
at most six joints relative to a loop is linked by backbites to a path of that loop**
(`CrossingProperty.loopsLinked_six`), so **two Hamiltonian paths that differ by at most five steps are
linked** (`CrossingProperty.linked_of_joints_steps_le_five`), whatever the number of vertices.

**Why.** Three joints are never too many (`BackbiteNear`). Each further joint is one step of the induction of
`BackbiteExchange`, and that step is a finite check: the path is cut at its joints in blocks of any length, the loop meets
them in finitely many orders, and each order has a certificate (`BackbiteBlocks`, `BackbiteOrders`). For four joints the
certificates also use the longest stretch of the loop in the path.

What is left for all Hamiltonian paths is the same step from seven joints on
(`CrossingProperty.backbiteLinked_of_step_six`). The question is A. Kazazi's (see `BackbiteRings`); the
theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

variable {V : Type*} {G : SimpleGraph V}

/-- Four joints are never too many, with the crossing property. -/
theorem CrossingProperty.loopsLinked_four (hG : CrossingProperty G) : LoopsLinked G 4 :=
  Blocks.succ_of_tree hG hG.loopsLinked_three _ _ Blocks.checkTree_four

/-- Five joints are never too many, with the crossing property. -/
theorem CrossingProperty.loopsLinked_five (hG : CrossingProperty G) : LoopsLinked G 5 :=
  Blocks.succ_of_tree hG hG.loopsLinked_four _ _ Blocks.checkTree_five

/-- **Six joints are never too many**, with the crossing property. -/
theorem CrossingProperty.loopsLinked_six (hG : CrossingProperty G) : LoopsLinked G 6 :=
  Blocks.succ_of_tree hG hG.loopsLinked_five _ _ Blocks.checkTree_six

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
  refine hG.backbiteLinked_of_step fun k hk h D hD hDG l hl hj => ?_
  rcases Nat.lt_or_ge k 6 with h6 | h6
  · obtain ⟨l', h1, h2⟩ := hG.loopsLinked_six D hD hDG l hl (by omega)
    exact ⟨l', h1, by omega⟩
  · exact hs k h6 h D hD hDG l hl hj

end Backbite
