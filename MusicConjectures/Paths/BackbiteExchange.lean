module

public import MusicConjectures.Paths.BackbiteNear
public import MusicConjectures.Paths.BackbitePair

/-!
# Exchanging two steps of a path

On a graph with the crossing property, **two Hamiltonian paths that differ by at most two steps are
linked by backbites** (`CrossingProperty.linked_of_joints_steps_le_two`). In particular a block of
a path may be turned round when the two new steps are edges, wherever the block is
(`CrossingProperty.linked_exchange`); a backbite does it only for a block at an end.

**Why.** Close the second path by its crossing: this loop keeps all its steps but one. So the first
path has at most three steps out of the loop, and `IsLoop.linked_of_joints_le_three` applies.

For the growth of a common stretch (`BackbiteGrow`, `BackbitePair`): if the path reads
`X A B v Y`, and the last vertex of `X` is joined to the last of `B`, and the first of `A` to `v`, then
it is linked to a path where `v` is next to `A` (`CrossingProperty.exists_linked_cons_infix`). Nothing is
asked about the lengths, nor about the places of the crossings.

The hypothesis is on all the Hamiltonian paths of the graph. The question is A. Kazazi's (see
`BackbiteRings`); the theorems and proofs here are ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

variable {V : Type*} {G D S : SimpleGraph V}

/-- When `D` has all the edges of `S` but one, a path has at most one joint more relative to `D`;
none more if it avoids an end of that edge. -/
theorem joints_le_of_forall {p q : V} (h : ∀ a b, S.Adj a b → D.Adj a b ∨ s(a, b) = s(p, q)) :
    ∀ {l : List V}, l.Nodup →
      joints D l ≤ joints S l + 1 ∧ (p ∉ l ∨ q ∉ l → joints D l ≤ joints S l)
  | [], _ => by simp [joints]
  | [_], _ => by simp [joints]
  | a :: b :: l, hl => by
    have ih := joints_le_of_forall h (nodup_cons.mp hl).2
    have ha := (nodup_cons.mp hl).1
    simp only [joints]
    by_cases hS : S.Adj a b
    · rcases h a b hS with hD | he
      · rw [off_eq_zero.mpr hD, off_eq_zero.mpr hS]
        grind
      · have h1 : off D a b ≤ 1 := by unfold off; split <;> omega
        rw [off_eq_zero.mpr hS]
        have hpq : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by simpa using he
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := ih.2 (Or.inl ha)
          grind
        · have := ih.2 (Or.inr ha)
          grind
    · have h1 : off D a b ≤ 1 := by unfold off; split <;> omega
      rw [off_eq_one hS]
      grind

/-- Two consecutive vertices of `X ++ Y` are consecutive in `X` or in `Y`, or are the last of `X` and
the first of `Y`. -/
theorem pair_infix_append {X Y : List V} {a b : V} (h : [a, b] <:+: X ++ Y) :
    [a, b] <:+: X ∨ [a, b] <:+: Y ∨ (X.getLast? = some a ∧ Y.head? = some b) := by
  obtain ⟨s, t, h⟩ := h
  rw [append_assoc] at h
  rcases append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · rcases c with _ | ⟨a', _ | ⟨b', c⟩⟩
    · exact Or.inr (Or.inl ⟨[], t, by simpa using hc⟩)
    · simp only [cons_append, nil_append, cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Or.inr (Or.inr ⟨by simp, by simp⟩)
    · simp only [cons_append, nil_append, cons.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact Or.inl ⟨s, c, by simp⟩
  · exact Or.inr (Or.inl ⟨c, t, by simp [hc]⟩)

/-- Consecutive vertices are joined, when all the steps are edges. -/
theorem adj_of_pair_infix {X : List V} (hX : X.IsChain D.Adj) {a b : V} (h : [a, b] <:+: X) :
    D.Adj a b := by
  simpa using hX.infix h

/-- Every Hamiltonian path with at most `k` joints relative to a loop of `G` is linked to a path of
that loop. -/
def LoopsLinked (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : SimpleGraph V, IsLoop D → D ≤ G → ∀ l, IsHamPath G l → joints D l ≤ k →
    ∃ l', Linked G l l' ∧ joints D l' = 0

/-- Three joints are never too many, with the crossing property (`IsLoop.exists_linked`). -/
theorem CrossingProperty.loopsLinked_three (hG : CrossingProperty G) : LoopsLinked G 3 :=
  fun _ hD hDG _ hl hj =>
    hD.exists_linked hDG hl hj (Or.inr fun _ h => hG _ (h.isHamPath hl))

/-- **From loops to paths.** If `k + 1` joints relative to a loop are never too many, two Hamiltonian
paths that differ by at most `k` steps are linked: close one of them by its crossing. -/
theorem CrossingProperty.linked_of_joints_steps_le (hG : CrossingProperty G) {k : ℕ}
    (hk : LoopsLinked G (k + 1)) {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (h : joints (steps m) l ≤ k) : Linked G l m := by
  classical
  obtain ⟨X, Y, x, x', y, y', rfl, hx, hx', hy, hy', hxy, hyx⟩ := (hG m hm).exists_blocks
  have hlk : Linked G (X ++ Y) (X.reverse ++ Y) := linked_front hx hy hxy
  have hm' := hlk.isHamPath hm
  have hX : X ≠ [] := by rintro rfl; simp at hx
  have hY : Y ≠ [] := by rintro rfl; simp at hy
  have hj : EndsJoined G (X.reverse ++ Y) :=
    ⟨x', y', by simp [head?_append, hx'], by simp [getLast?_append, hy'], hyx.symm⟩
  by_cases h3 : 3 ≤ (X.reverse ++ Y).length
  · obtain ⟨D, hDG, hD, -, hmD, hmj⟩ := exists_isLoop hm' hj h3
    have hc := isChain_append.mp hmD.2.2
    have hXD : X.IsChain D.Adj := by
      simpa using isChain_reverse.mpr (hc.1.imp fun _ _ h => SimpleGraph.Adj.symm h)
    have key : ∀ a b, [a, b] <:+: X ++ Y → D.Adj a b ∨ s(a, b) = s(x', y) := by
      intro a b hab
      rcases pair_infix_append hab with h | h | ⟨h1, h2⟩
      · exact Or.inl (adj_of_pair_infix hXD h)
      · exact Or.inl (adj_of_pair_infix hc.2.1 h)
      · grind
    have h4 : joints D l ≤ joints (steps (X ++ Y)) l + 1 := by
      refine (joints_le_of_forall (p := x') (q := y) (fun a b hab => ?_) hl.1).1
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨-, h | h⟩
      · exact key a b h
      · rcases key b a h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Sym2.eq_swap.trans h)
    obtain ⟨l', h5, h6⟩ := hk D hD hDG l hl (by omega)
    have hl' := h5.isHamPath hl
    have h7 := hD.linked_of_isHamPath hDG ⟨hl'.1, hl'.2.1, joints_eq_zero.mp h6⟩ hmD hmj
    exact (h5.trans (h7.symm hm')).trans (hlk.symm hm)
  · -- two vertices
    have hlen := hl.length_eq hm
    have h1 := length_pos_iff.mpr hX
    have h2 := length_pos_iff.mpr hY
    simp only [length_append, length_reverse] at h3 hlen
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (show X.length = 1 by omega)
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp (show Y.length = 1 by omega)
    obtain ⟨c, d, rfl⟩ := length_eq_two.mp (show l.length = 2 by simpa using hlen)
    have ha := hl.2.1 a
    have hb := hl.2.1 b
    have hn := hm.1
    have : [c, d] = [a, b] ∨ [c, d] = [a, b].reverse := by simp at ha hb hn ⊢; grind
    rcases this with h | h
    · rw [h]; exact Relation.ReflTransGen.refl
    · rw [h]; exact (Linked.reverse (G := G) [a, b]).symm hm

/-- **On a graph with the crossing property, two Hamiltonian paths that differ by at most two steps
are linked.** -/
theorem CrossingProperty.linked_of_joints_steps_le_two (hG : CrossingProperty G) {l m : List V}
    (hl : IsHamPath G l) (hm : IsHamPath G m) (h : joints (steps m) l ≤ 2) : Linked G l m :=
  hG.linked_of_joints_steps_le hG.loopsLinked_three hl hm h

/-- **One more joint, with a second quantity.** If `k` joints are never too many, then `k + 1` are not
either, as soon as every path with `k + 1` joints is linked to one with fewer, or to one with as many
where a bounded quantity `μ` is larger (for instance the length of the longest stretch shared with
the loop). -/
theorem LoopsLinked.succ_of_measure {k : ℕ} (hk : LoopsLinked G k)
    (μ : SimpleGraph V → List V → ℕ) (B : ℕ) (hB : ∀ D l, IsHamPath G l → μ D l ≤ B)
    (hs : ∀ D : SimpleGraph V, IsLoop D → D ≤ G → ∀ l, IsHamPath G l → joints D l = k + 1 →
      ∃ l', Linked G l l' ∧ (joints D l' ≤ k ∨ joints D l' = k + 1 ∧ μ D l < μ D l')) :
    LoopsLinked G (k + 1) := by
  intro D hD hDG
  have key : ∀ n l, IsHamPath G l → joints D l ≤ k + 1 → B - μ D l ≤ n →
      ∃ l', Linked G l l' ∧ joints D l' = 0 := by
    intro n
    induction n with
    | zero =>
      intro l hl hj hn
      rcases Nat.lt_or_ge (joints D l) (k + 1) with h | h
      · exact hk D hD hDG l hl (by omega)
      · obtain ⟨l', h1, h2 | ⟨-, h3⟩⟩ := hs D hD hDG l hl (by omega)
        · obtain ⟨m, h4, h5⟩ := hk D hD hDG l' (h1.isHamPath hl) h2
          exact ⟨m, h1.trans h4, h5⟩
        · have := hB D l' (h1.isHamPath hl)
          omega
    | succ n ih =>
      intro l hl hj hn
      rcases Nat.lt_or_ge (joints D l) (k + 1) with h | h
      · exact hk D hD hDG l hl (by omega)
      · obtain ⟨l', h1, h2⟩ := hs D hD hDG l hl (by omega)
        have hl' := h1.isHamPath hl
        have : ∃ m, Linked G l' m ∧ joints D m = 0 := by
          rcases h2 with h2 | ⟨h2, h3⟩
          · exact hk D hD hDG l' hl' h2
          · exact ih l' hl' h2.le (by omega)
        obtain ⟨m, h4, h5⟩ := this
        exact ⟨m, h1.trans h4, h5⟩
  exact fun l hl hj => key _ l hl hj le_rfl

/-- **The induction on the number of joints.** On a graph with the crossing property, backbites link
all Hamiltonian paths as soon as one step holds: for `k ≥ 3`, when `k` joints relative to a loop are
never too many, a path with `k + 1` joints relative to a loop is linked to one with at most `k`. That
step (`hs`) is a hypothesis here; it is open. -/
theorem CrossingProperty.backbiteLinked_of_step (hG : CrossingProperty G)
    (hs : ∀ k, 3 ≤ k → LoopsLinked G k → ∀ D : SimpleGraph V, IsLoop D → D ≤ G →
      ∀ l, IsHamPath G l → joints D l = k + 1 → ∃ l', Linked G l l' ∧ joints D l' ≤ k) :
    BackbiteLinked G := by
  have key : ∀ k, LoopsLinked G (k + 3) := by
    intro k
    induction k with
    | zero => exact hG.loopsLinked_three
    | succ k ih =>
      intro D hD hDG l hl hj
      rcases Nat.lt_or_ge (joints D l) (k + 4) with h | h
      · exact ih D hD hDG l hl (by omega)
      · obtain ⟨l', h1, h2⟩ := hs (k + 3) (by omega) ih D hD hDG l hl (by omega)
        obtain ⟨l'', h3, h4⟩ := ih D hD hDG l' (h1.isHamPath hl) h2
        exact ⟨l'', h1.trans h3, h4⟩
  intro l m hl hm
  exact hG.linked_of_joints_steps_le (k := joints (steps m) l + 2) (key _) hl hm (by omega)

/-- The steps of a block of `m` are steps of `m`. -/
theorem joints_steps_of_infix {T m : List V} (hm : m.Nodup) (h : T <:+: m) :
    joints (steps m) T = 0 := by
  refine joints_eq_zero.mpr (isChain_iff_forall_rel_of_append_cons_cons.mpr ?_)
  rintro a b U W rfl
  have hab : [a, b] <:+: m := IsInfix.trans ⟨U, W, by simp⟩ h
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simpa using hab.sublist.nodup hm, Or.inl hab⟩

/-- At a place where two lists meet there is at most one joint. -/
theorem joints_append_le (U W : List V) : joints D (U ++ W) ≤ joints D U + joints D W + 1 := by
  rcases eq_or_ne U [] with rfl | hU
  · simp [joints]
  rcases eq_or_ne W [] with rfl | hW
  · simp [joints]
  obtain ⟨a, ha⟩ := exists_last hU
  obtain ⟨b, hb⟩ := exists_head hW
  have h1 : off D a b ≤ 1 := by unfold off; split <;> omega
  rw [joints_append ha hb]
  omega

/-- **A block may be turned round** when the two new steps are edges, wherever it is. -/
theorem CrossingProperty.linked_exchange (hG : CrossingProperty G) {X M Y : List V}
    (h : IsHamPath G (X ++ (M ++ Y))) (h' : IsHamPath G (X ++ (M.reverse ++ Y))) :
    Linked G (X ++ (M ++ Y)) (X ++ (M.reverse ++ Y)) := by
  refine hG.linked_of_joints_steps_le_two h h' ?_
  have h1 := joints_steps_of_infix h'.1 (T := X) ⟨[], M.reverse ++ Y, by simp⟩
  have h2 := joints_steps_of_infix h'.1 (T := M.reverse) ⟨X, Y, by simp⟩
  have h3 := joints_steps_of_infix h'.1 (T := Y) ⟨X ++ M.reverse, [], by simp⟩
  rw [joints_reverse] at h2
  have h4 := joints_append_le (D := steps (X ++ (M.reverse ++ Y))) X (M ++ Y)
  have h5 := joints_append_le (D := steps (X ++ (M.reverse ++ Y))) M Y
  omega

/-- **The ring of two joints.** The path reads `X`, `A`, `B`, `v :: Y`; the last vertex of `X` is
joined to the last of `A ++ B`, and the first of `A` to `v`. Then the path is linked to one where
`v` comes next to `A`. -/
theorem CrossingProperty.exists_linked_cons_infix (hG : CrossingProperty G) {X A B Y : List V}
    {x a u v : V} (h : IsHamPath G (X ++ ((A ++ B) ++ v :: Y))) (hx : X.getLast? = some x)
    (ha : A.head? = some a) (hu : (A ++ B).getLast? = some u) (hxu : G.Adj x u) (hav : G.Adj a v) :
    ∃ l, Linked G (X ++ ((A ++ B) ++ v :: Y)) l ∧ v :: A <:+: l.reverse := by
  have hr : (A ++ B).head? = some a := by simp [head?_append, ha]
  have h1 := isChain_append.mp h.2.2
  have h2 := isChain_append.mp h1.2.1
  have h' : IsHamPath G (X ++ ((A ++ B).reverse ++ v :: Y)) := by
    refine ⟨?_, fun w => ?_, isChain_append.mpr ⟨h1.1, isChain_append.mpr
      ⟨isChain_reverse.mpr (h2.1.imp fun _ _ h => h.symm), h2.2.1, ?_⟩, ?_⟩⟩
    · exact (((reverse_perm (A ++ B)).append_right _).append_left X).nodup_iff.mpr h.1
    · exact (((reverse_perm (A ++ B)).append_right _).append_left X).mem_iff.mpr (h.2.1 w)
    · intro p hp q hq
      rw [getLast?_reverse, hr] at hp
      simp only [Option.mem_def, Option.some.injEq, head?_cons] at hp hq
      exact hp ▸ hq ▸ hav
    · intro p hp q hq
      rw [head?_append, head?_reverse, hu] at hq
      rw [hx] at hp
      simp only [Option.mem_def, Option.some.injEq, Option.some_or] at hp hq
      exact hp ▸ hq ▸ hxu
  exact ⟨_, hG.linked_exchange h h', Y.reverse, B ++ X.reverse, by simp⟩

end Backbite
