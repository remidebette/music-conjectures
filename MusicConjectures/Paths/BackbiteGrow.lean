module

public import MusicConjectures.Paths.BackbiteNear

/-!
# One common stretch that grows

Are all Hamiltonian paths of a graph with the crossing property linked by backbites? This file
reduces the question to a local one. Fix a Hamiltonian cycle as a graph `D` (`IsLoop`). A path and
the cycle have **stretches** in common: blocks of consecutive vertices of the path whose steps are
all edges of `D`. `Grows G D l` says that for every stretch of the path `l`, unless `l` has no
joint, `l` is linked to a path with a longer stretch that contains it.

* `IsLoop.linked_of_grows`: **if every path linked to `l` grows, `l` is linked to the paths of the
  cycle.** The quantity that decreases is the number of vertices out of one stretch; the number of
  joints may go up on the way.
* `linked_of_grows`: the same for two Hamiltonian cycles given as lists.
* `IsLoop.grow_of_endsJoined`: a stretch of a path **with joined ends** always grows. No hypothesis
  on the graph.
* `IsLoop.grow_of_crossing`: so does a stretch that lies on one side of a crossing. So the only
  crossings that do not help at once are those that cut the stretch in two. In particular a stretch
  of one vertex grows as soon as the path has a crossing (`IsLoop.grow_singleton`).

Whether the crossing property makes every path grow is open: nothing here proves it. The search for
a proof by finitely many cases is in `scripts/backbite_prove.cpp`
(`notes/problems/arxiv-2610.05068.md`). The question is A. Kazazi's, "Connectivity of the
reconfiguration graph of Hamiltonian paths", arXiv:2610.05068 (2026), in the wide form of
`BackbiteCrossing`; the theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

variable {V : Type*} {G D : SimpleGraph V}

/-- `l` is linked to a path that has in common with `D` a stretch longer than `T`, which contains `T`
read one way or the other. -/
def GrowsPast (G D : SimpleGraph V) (l T : List V) : Prop :=
  ∃ l' T', Linked G l l' ∧ T' <:+: l' ∧ T'.IsChain D.Adj ∧ T.length < T'.length ∧
    (T <:+: T' ∨ T.reverse <:+: T')

/-- Every common stretch of `l` and `D` can be made longer, unless `l` has no joint. -/
def Grows (G D : SimpleGraph V) (l : List V) : Prop :=
  0 < joints D l → ∀ T, T ≠ [] → T <:+: l → T.IsChain D.Adj → GrowsPast G D l T

namespace IsLoop

/-- The last vertex of a stretch has a neighbour in `D` out of the stretch, when there is a vertex
out of it. -/
theorem exists_next (hD : IsLoop D) {X : List V} {y v : V} (hc : (X ++ [y]).IsChain D.Adj)
    (hnd : (X ++ [y]).Nodup) (hv : v ∉ X ++ [y]) : ∃ w, w ∉ X ++ [y] ∧ D.Adj y w := by
  rcases eq_or_ne X [] with rfl | hX
  · obtain ⟨w, hw, h⟩ := hD.exists_other y y
    exact ⟨w, by simpa using hw, h⟩
  · obtain ⟨p, hp⟩ := exists_last hX
    exact hD.exists_exit hc hnd hp hv

/-- **A stretch of a path with joined ends grows**: open the closed path at the last vertex of the
stretch, and add the next edge of `D` by one backbite. -/
theorem grow_of_endsJoined (hD : IsLoop D) (hDG : D ≤ G) {U T W : List V}
    (hl : IsHamPath G (U ++ (T ++ W))) (hj : EndsJoined G (U ++ (T ++ W))) (hT : T ≠ [])
    (hc : T.IsChain D.Adj) (hne : W ++ U ≠ []) :
    GrowsPast G D (U ++ (T ++ W)) T := by
  obtain ⟨a, b, ha, hb, hab⟩ := hj
  have e : (U ++ T) ++ W = U ++ (T ++ W) := append_assoc ..
  have h1 : Linked G (U ++ (T ++ W)) (W ++ (U ++ T)) := by
    rw [← e] at hl ha hb ⊢
    exact linked_rot hl ha hb hab
  have hl1 := h1.isHamPath hl
  have h2 := h1.trans (Linked.reverse (G := G) (W ++ (U ++ T)))
  obtain ⟨X, y, rfl⟩ := (nil_or_snoc T).resolve_left hT
  obtain ⟨v, hv⟩ := exists_mem_of_ne_nil _ hne
  have hnd : ((W ++ U) ++ (X ++ [y])).Nodup := by simpa using hl1.1
  have hdis := (nodup_append.mp hnd).2.2
  obtain ⟨w, hw, hyw⟩ := hD.exists_next hc (nodup_append.mp hnd).2.1
    (fun h => hdis v hv v h rfl)
  have hwm : w ∈ (W ++ U).reverse := by
    have := hl.2.1 w
    simp only [mem_append, mem_reverse] at this hw ⊢
    tauto
  obtain ⟨Q₁, Q₂, hQ⟩ := append_of_mem hwm
  have e2 : (W ++ (U ++ (X ++ [y]))).reverse = ((X ++ [y]).reverse ++ Q₁) ++ w :: Q₂ := by
    rw [append_assoc, ← hQ]; simp
  rw [e2] at h2
  have h3 := linked_front (G := G) (U := (X ++ [y]).reverse ++ Q₁) (W := w :: Q₂) (u := y) (w := w)
    (by simp) rfl (hDG hyw)
  refine ⟨_, (X ++ [y]) ++ [w], h2.trans h3, ⟨Q₁.reverse, Q₂, by simp⟩, ?_, by simp,
    Or.inl ⟨[], [w], by simp⟩⟩
  refine IsChain.append hc (by simp) fun a ha b hb => ?_
  simp only [getLast?_append, getLast?_singleton, Option.some_or, Option.mem_def,
    Option.some.injEq, head?_cons] at ha hb
  exact ha ▸ hb ▸ hyw

/-- **A stretch on one side of a crossing grows.** The path is `X ++ Y`, and the crossing is
between `X` and `Y`. -/
theorem grow_of_crossing (hD : IsLoop D) (hDG : D ≤ G) {X Y T : List V} {x x' y y' : V}
    (hl : IsHamPath G (X ++ Y)) (hx : X.head? = some x) (hx' : X.getLast? = some x')
    (hy : Y.head? = some y) (hy' : Y.getLast? = some y') (hxy : G.Adj x y) (hyx : G.Adj y' x')
    (hT : T ≠ []) (hc : T.IsChain D.Adj) (h : T <:+: X ∨ T <:+: Y) :
    GrowsPast G D (X ++ Y) T := by
  have hk := linked_front (G := G) hx hy hxy
  have hl' := hk.isHamPath hl
  have hj : EndsJoined G (X.reverse ++ Y) :=
    ⟨x', y', by simp [head?_append, hx'], by simp [getLast?_append, hy'], hyx.symm⟩
  have hX : X ≠ [] := by rintro rfl; simp at hx
  have hY : Y ≠ [] := by rintro rfl; simp at hy
  rcases h with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩
  · have e : (A ++ T ++ B).reverse ++ Y = B.reverse ++ (T.reverse ++ (A.reverse ++ Y)) := by simp
    rw [e] at hl' hj hk
    obtain ⟨l', T', h1, h2, h3, h4, h5⟩ := hD.grow_of_endsJoined hDG hl' hj (by simpa using hT)
      (isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)) (by simp [hY])
    exact ⟨l', T', hk.trans h1, h2, h3, by simpa using h4, by simpa using h5.symm⟩
  · have e : X.reverse ++ (A ++ T ++ B) = (X.reverse ++ A) ++ (T ++ B) := by simp
    rw [e] at hl' hj hk
    obtain ⟨l', T', h1, h2, h3, h4, h5⟩ := hD.grow_of_endsJoined hDG hl' hj hT hc (by simp [hX])
    exact ⟨l', T', hk.trans h1, h2, h3, h4, h5⟩

/-- **A single vertex always grows** on a path that has a crossing: no crossing cuts it. So
such a path is linked to one with an edge of the loop at any given vertex. -/
theorem grow_singleton (hD : IsLoop D) (hDG : D ≤ G) {l : List V} (hl : IsHamPath G l)
    (h : HasCrossing G l) (a : V) : GrowsPast G D l [a] := by
  obtain ⟨X, Y, x, x', y, y', rfl, hx, hx', hy, hy', hxy, hyx⟩ := h.exists_blocks
  refine hD.grow_of_crossing hDG (T := [a]) hl hx hx' hy hy' hxy hyx (by simp) (by simp) ?_
  rcases mem_append.mp (hl.2.1 a) with h | h
  · obtain ⟨A, B, rfl⟩ := append_of_mem h
    exact Or.inl ⟨A, B, by simp⟩
  · obtain ⟨A, B, rfl⟩ := append_of_mem h
    exact Or.inr ⟨A, B, by simp⟩

/-- **Growing one stretch is enough**: if every path linked to `l` grows, `l` is linked to a path
without joints. -/
theorem exists_linked_of_grows {l : List V} (hl : IsHamPath G l)
    (h : ∀ l', Linked G l l' → Grows G D l') : ∃ l', Linked G l l' ∧ joints D l' = 0 := by
  suffices H : ∀ n l' T, Linked G l l' → T ≠ [] → T <:+: l' → T.IsChain D.Adj →
      l.length - T.length = n → ∃ l', Linked G l l' ∧ joints D l' = 0 by
    rcases l with _ | ⟨a, l⟩
    · exact ⟨[], Relation.ReflTransGen.refl, rfl⟩
    · exact H _ (a :: l) [a] Relation.ReflTransGen.refl (by simp) ⟨[], l, rfl⟩ (by simp) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l' T hll hT hTl hc hn
    rcases Nat.eq_zero_or_pos (joints D l') with h0 | h0
    · exact ⟨l', hll, h0⟩
    obtain ⟨l'', T', h1, h2, h3, h4, -⟩ := h l' hll h0 T hT hTl hc
    have hl'' := (hll.trans h1).isHamPath hl
    have hlen : l''.length = l.length :=
      ((perm_ext_iff_of_nodup hl''.1 hl.1).mpr fun v => by simp [hl''.2.1 v, hl.2.1 v]).length_eq
    have := h2.length_le
    exact ih (l.length - T'.length) (by omega) l'' T' (hll.trans h1)
      (by rintro rfl; simp at h4) h2 h3 rfl

/-- **If every path linked to `l` grows, `l` is linked to the paths of the loop.** -/
theorem linked_of_grows (hD : IsLoop D) (hDG : D ≤ G) {l m : List V} (hl : IsHamPath G l)
    (h : ∀ l', Linked G l l' → Grows G D l') (hm : IsHamPath D m) (hmj : EndsJoined D m) :
    Linked G l m := by
  obtain ⟨l', h1, h0⟩ := exists_linked_of_grows hl h
  have hl' := h1.isHamPath hl
  have := hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h0⟩ hm hmj
  exact h1.trans (this.symm ⟨hm.1, hm.2.1, hm.2.2.imp fun _ _ h => hDG h⟩)

end IsLoop

/-- **The reduction for a whole graph**: if, for every loop `D` in `G`, every Hamiltonian path
grows, then every Hamiltonian path is linked to every Hamiltonian cycle. -/
theorem linked_of_grows [DecidableEq V]
    (h : ∀ D ≤ G, IsLoop D → ∀ l, IsHamPath G l → Grows G D l) {l m : List V}
    (hl : IsHamPath G l) (hm : IsHamPath G m) (hmj : EndsJoined G m) (h3 : 3 ≤ m.length) :
    Linked G l m := by
  obtain ⟨D, hDG, hD, -, hmD, hmjD⟩ := exists_isLoop hm hmj h3
  exact hD.linked_of_grows hDG hl (fun l' hl' => h D hDG hD l' (hl'.isHamPath hl)) hmD hmjD

end Backbite
