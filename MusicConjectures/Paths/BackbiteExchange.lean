module

public import MusicConjectures.Paths.BackbiteNear

/-!
# Two paths that differ by few steps

`BackbiteNear` counts the steps of a path out of a loop. Here the second object is a path `m`, whose
steps are the graph `steps m`; `joints (steps m) l` counts the steps of `l` that are not steps of `m`.

* `CrossingProperty.linked_of_joints_steps_le`: on a graph with the crossing property, if `k + 1`
  joints relative to a loop are never too many, **two Hamiltonian paths that differ by at most `k`
  steps are linked**. Close the second path by its crossing: this loop keeps all its steps but one.
* `joints_steps_of_infix`: the steps of a block of `m` are steps of `m`.

This is what lets a certificate (`BackbiteBlocks`) jump from a path to another one without naming the
backbites between them. The question is A. Kazazi's (`Backbite`); the theorems and proofs here are
ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

variable {V : Type*} {G D S : SimpleGraph V}

/-- The steps of a list, as a graph: `a` and `b` are consecutive in `m`, in one order or the other. -/
def steps (m : List V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => [a, b] <:+: m

/-- The steps of a block of `m` are steps of `m`. -/
theorem joints_steps_of_infix {T m : List V} (hm : m.Nodup) (h : T <:+: m) :
    joints (steps m) T = 0 := by
  refine joints_eq_zero.mpr (isChain_iff_forall_rel_of_append_cons_cons.mpr ?_)
  rintro a b U W rfl
  have hab : [a, b] <:+: m := IsInfix.trans ⟨U, W, by simp⟩ h
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simpa using hab.sublist.nodup hm, Or.inl hab⟩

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
      · have h1 := off_le_one (D := D) a b
        rw [off_eq_zero.mpr hS]
        have hpq : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by simpa using he
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := ih.2 (Or.inl ha)
          grind
        · have := ih.2 (Or.inr ha)
          grind
    · have h1 := off_le_one (D := D) a b
      rw [off_eq_one hS]
      grind

/-- Two consecutive vertices of `X ++ Y` are consecutive in `X` or in `Y`, or are the last of `X` and
the first of `Y`. -/
theorem pair_infix_append {X Y : List V} {a b : V} (h : [a, b] <:+: X ++ Y) :
    [a, b] <:+: X ∨ [a, b] <:+: Y ∨ (X.getLast? = some a ∧ Y.head? = some b) := by
  rcases infix_append_iff_ne_nil.mp h with h | h | ⟨s, t, hs, ht, e, ⟨X, rfl⟩, ⟨Y, rfl⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨rfl, rfl⟩ : s = [a] ∧ t = [b] := by
      rcases s with _ | ⟨c, _ | ⟨d, s⟩⟩ <;> simp_all
    exact Or.inr (Or.inr ⟨by simp, by simp⟩)

/-- With at most two vertices, all Hamiltonian paths are linked. -/
theorem linked_of_length_le_two {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (h : l.length ≤ 2) : Linked G l m := by
  have hlen := hl.length_eq hm
  have hp : l ~ m := (perm_ext_iff_of_nodup hl.1 hm.1).mpr fun v => by simp [hl.2.1 v, hm.2.1 v]
  match l, m, h, hlen with
  | [], [], _, _ => exact .refl
  | [a], [b], _, _ =>
    obtain rfl : a = b := by simpa using hp
    exact .refl
  | [a, b], [c, d], _, _ =>
    have h1 := hp.mem_iff (a := c)
    have h2 := hp.mem_iff (a := d)
    have h3 := hm.1
    simp only [mem_cons, not_mem_nil, or_false, true_or, or_true, iff_true, nodup_cons,
      not_false_eq_true, nodup_nil, and_self, and_true] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl h3
    · exact .refl
    · exact Linked.reverse (G := G) [_, _]
    · exact absurd rfl h3

/-- **From loops to paths.** If `k + 1` joints relative to a loop are never too many, two Hamiltonian
paths that differ by at most `k` steps are linked: close one of them by its crossing. -/
theorem CrossingProperty.linked_of_joints_steps_le (hG : CrossingProperty G) {k : ℕ}
    (hk : LoopsLinked G (k + 1)) {l m : List V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (h : joints (steps m) l ≤ k) : Linked G l m := by
  classical
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · exact linked_of_length_le_two hl hm (by omega)
  obtain ⟨X, Y, rfl, hc⟩ := (hG m hm).exists_cut
  obtain ⟨hXY, hj⟩ := hc.linked
  have hm' := hXY.isHamPath hm
  obtain ⟨D, hDG, hD, hmD, -⟩ := exists_isLoop hm' hj (hl.length_eq hm' ▸ h3)
  obtain ⟨x, x', y, y', -, hx', hy, -⟩ := hc
  have hc := isChain_append.mp hmD.2.2
  have hX : X.IsChain D.Adj := by rw [← joints_eq_zero, ← joints_reverse, joints_eq_zero]; exact hc.1
  -- the loop has all the steps of `X ++ Y` but the one between `X` and `Y`
  have key : ∀ a b, [a, b] <:+: X ++ Y → D.Adj a b ∨ s(a, b) = s(x', y) := by
    intro a b hab
    rcases pair_infix_append hab with h | h | ⟨h1, h2⟩
    · exact Or.inl (by simpa using hX.infix h)
    · exact Or.inl (by simpa using hc.2.1.infix h)
    · grind
  have h4 : joints D l ≤ joints (steps (X ++ Y)) l + 1 := by
    refine (joints_le_of_forall (p := x') (q := y) (fun a b hab => ?_) hl.1).1
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨-, h | h⟩
    · exact key a b h
    · exact (key b a h).imp SimpleGraph.Adj.symm Sym2.eq_swap.trans
  exact (hk.linked hD hDG hl (by omega) hmD).trans (hXY.symm hm)

end Backbite
