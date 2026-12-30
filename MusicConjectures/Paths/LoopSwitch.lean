module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring

/-!
# Pieces of a loop joined again into one loop

A loop is cut into pieces by dropping some of its edges. `E` is the set of the ends of the pieces;
`β` sends each end to the other end of its piece, `α` to the end it is joined to by a new edge. Walk
from an end `h`: cross by `α`, follow the piece by `β`, and so on. If `h` does not come back before
`N` crossings, where `2 N` is the number of ends, then the new edges make one loop of all the pieces.

* `sum_ends`: the walk meets each end once, before or after a crossing.
* `exists_loop`: the new loop as a list. It has each vertex as many times as the pieces do, and its
  edges are those inside the pieces and the `N` new ones.

It is the step from the count of `BoardSwitching.lean` to a loop of a graph
(`notes/problems/gillibert-fair-traversal.md`, "Many steps in N: every p, with one class on the
line").

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace LoopSwitch

open Finset

variable {E V : Type*} {α β : E → E}

/-- The end reached after `k` crossings from `h`. -/
def at' (α β : E → E) (h : E) (k : ℕ) : E := (fun a => β (α a))^[k] h

theorem at'_succ (h : E) (k : ℕ) : at' α β h (k + 1) = β (α (at' α β h k)) :=
  Function.iterate_succ_apply' _ _ _

/-- An end met before a crossing is not met after one: if it were, the walk would turn round
somewhere, at an end fixed by `α` or `β`. -/
theorem at'_ne_cross (hα : ∀ a, α (α a) = a) (hα' : ∀ a, α a ≠ a) (hβ : ∀ a, β (β a) = a)
    (hβ' : ∀ a, β a ≠ a) (h : E) : ∀ d i, at' α β h (i + d) ≠ α (at' α β h i)
  | 0, i, h0 => hα' _ h0.symm
  | 1, i, h0 => by rw [at'_succ] at h0; exact hβ' _ h0
  | d + 2, i, h0 => by
    refine at'_ne_cross hα hα' hβ hβ' h d (i + 1) ?_
    rw [show i + (d + 2) = i + 1 + d + 1 by ring, at'_succ] at h0
    rw [at'_succ, ← h0, hβ, hα]

theorem at'_ne_cross' (hα : ∀ a, α (α a) = a) (hα' : ∀ a, α a ≠ a) (hβ : ∀ a, β (β a) = a)
    (hβ' : ∀ a, β a ≠ a) (h : E) (i j : ℕ) : at' α β h i ≠ α (at' α β h j) := by
  rcases le_total j i with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact at'_ne_cross hα hα' hβ hβ' h d j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    intro h0
    exact at'_ne_cross hα hα' hβ hβ' h d i (by rw [h0, hα])

/-- **The walk meets every end once**, before or after a crossing. -/
theorem sum_ends [Fintype E] (hα : ∀ a, α (α a) = a) (hα' : ∀ a, α a ≠ a)
    (hβ : ∀ a, β (β a) = a) (hβ' : ∀ a, β a ≠ a) {h : E} {N : ℕ} (hN : Fintype.card E = 2 * N)
    (hret : ∀ k, 0 < k → k < N → at' α β h k ≠ h) (g : E → ℕ) :
    ∑ k ∈ range N, (g (at' α β h k) + g (α (at' α β h k))) = ∑ a, g a := by
  have hinj : Function.Injective fun a => β (α a) := fun a b hab => by
    have := congrArg β hab
    simp only [hβ] at this
    rw [← hα a, this, hα]
  have hne : ∀ i j, i < j → j < N → at' α β h i ≠ at' α β h j := fun i j hij hj h0 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine hret (d + 1) (by omega) (by omega) (hinj.iterate i ?_).symm
    unfold at' at h0 ⊢
    rw [h0, ← Function.iterate_add_apply, add_assoc]
  have hat : ∀ i < N, ∀ j < N, at' α β h i = at' α β h j → i = j := fun i hi j hj h0 => by
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h0 (hne i j h1 hj)
    · exact h1
    · exact absurd h0.symm (hne j i h1 hi)
  obtain ⟨F, hF⟩ : ∃ F : Fin N ⊕ Fin N → E, F =
      Sum.elim (fun k : Fin N => at' α β h k) fun k : Fin N => α (at' α β h k) := ⟨_, rfl⟩
  have hFinj : Function.Injective F := by
    rw [hF]
    refine Function.Injective.sumElim (fun i j hij => Fin.ext (hat i i.2 j j.2 hij))
      (fun i j hij => Fin.ext (hat i i.2 j j.2 ?_)) fun i j => at'_ne_cross' hα hα' hβ hβ' h i j
    have := congrArg α hij
    simpa only [hα] using this
  have hbij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2
    ⟨hFinj, by simp only [Fintype.card_sum, Fintype.card_fin, hN]; ring⟩
  rw [← hbij.sum_comp g, Fintype.sum_sum_type, sum_add_distrib, hF]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_range, Finset.sum_range]

/-- The sum of `w` over the edges of a list. -/
def edgeSum (w : V → V → ℕ) : List V → ℕ
  | x :: y :: l => w x y + edgeSum w (y :: l)
  | _ => 0

theorem edgeSum_append (w : V → V → ℕ) {x y : V} : ∀ {l l' : List V}, l.getLast? = some x →
    l'.head? = some y → edgeSum w (l ++ l') = edgeSum w l + w x y + edgeSum w l'
  | [], _, h, _ => by simp at h
  | [z], y' :: l', h, h' => by
    simp only [List.getLast?_singleton, Option.some.injEq, List.head?_cons] at h h'
    subst h h'
    simp [edgeSum]
  | z :: z' :: l, l', h, h' => by
    rw [List.getLast?_cons_cons] at h
    rw [List.cons_append, List.cons_append, edgeSum, ← List.cons_append, edgeSum_append w h h',
      edgeSum]
    ring

theorem edgeSum_reverse {w : V → V → ℕ} (hw : ∀ x y, w x y = w y x) :
    ∀ l : List V, edgeSum w l.reverse = edgeSum w l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have h1 : (y :: l).reverse.getLast? = some y := by simp
    rw [List.reverse_cons, edgeSum_append w h1 rfl, edgeSum_reverse hw (y :: l), hw y x]
    simp only [edgeSum]
    ring

/-- **The new loop.** `P a` is the piece that starts at the end `a`, a list of vertices from `v a` to
`v (β a)`; read from its other end it is the reverse. The new edges join `v a` to `v (α a)`. If the
walk from `h` comes back to `h` after `N` crossings and not before, there is a list `L` of vertices,
closed by one more new edge, with adjacent neighbours, which goes through the pieces once each (the
sums over the ends count each piece twice). -/
theorem exists_loop [Fintype E] [DecidableEq V] (hα : ∀ a, α (α a) = a) (hα' : ∀ a, α a ≠ a)
    (hβ : ∀ a, β (β a) = a) (hβ' : ∀ a, β a ≠ a) {h : E} {N : ℕ} (hN : Fintype.card E = 2 * N)
    (hN0 : 0 < N) (hret : ∀ k, 0 < k → k < N → at' α β h k ≠ h) (hlast : at' α β h N = h)
    {R : V → V → Prop} {v : E → V} {P : E → List V} (hP : ∀ a, (P a).IsChain R)
    (hhead : ∀ a, (P a).head? = some (v a)) (hrev : ∀ a, P (β a) = (P a).reverse)
    (hR : ∀ a, R (v a) (v (α a))) {w : V → V → ℕ} (hw : ∀ x y, w x y = w y x) :
    ∃ L : List V, L.IsChain R ∧ L.head? = some (v (α h)) ∧ L.getLast? = some (v h) ∧
      (∀ x, 2 * L.count x = ∑ a, (P a).count x) ∧
        2 * (edgeSum w L + w (v h) (v (α h))) =
          ∑ a, edgeSum w (P a) + ∑ a, w (v a) (v (α a)) := by
  have hlastP : ∀ a, (P a).getLast? = some (v (β a)) := fun a => by
    rw [← hhead, hrev, List.head?_reverse]
  obtain ⟨L, hL⟩ : ∃ L : ℕ → List V, ∀ n, L n = (List.range n).flatMap
      fun k => P (α (at' α β h k)) := ⟨_, fun _ => rfl⟩
  have hsucc : ∀ n, L (n + 1) = L n ++ P (α (at' α β h n)) := fun n => by
    rw [hL, hL, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have key : ∀ n, (L (n + 1)).IsChain R ∧ (L (n + 1)).head? = some (v (α h)) ∧
      (L (n + 1)).getLast? = some (v (at' α β h (n + 1))) ∧
        edgeSum w (L (n + 1)) + w (v h) (v (α h)) =
          ∑ k ∈ range (n + 1), (edgeSum w (P (α (at' α β h k))) +
            w (v (at' α β h k)) (v (α (at' α β h k)))) := by
    intro n
    induction n with
    | zero =>
      have h0 : L 1 = P (α h) := by rw [hsucc, hL]; rfl
      rw [h0]
      exact ⟨hP _, hhead _, by rw [hlastP]; rfl, by rw [sum_range_one]; rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [hsucc (n + 1)]
      refine ⟨List.isChain_append.2 ⟨h1, hP _, fun x hx y hy => ?_⟩, ?_, ?_, ?_⟩
      · rw [h3, Option.mem_some_iff] at hx
        rw [hhead, Option.mem_some_iff] at hy
        subst hx hy
        exact hR _
      · rw [List.head?_append, h2]; rfl
      · rw [List.getLast?_append, hlastP, at'_succ h (n + 1)]; rfl
      · rw [edgeSum_append w h3 (hhead _), sum_range_succ, ← h4]
        ring
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := key n
  -- each piece is counted from both of its ends
  have htwice : ∀ g : List V → ℕ, (∀ l, g l.reverse = g l) →
      2 * ∑ k ∈ range (n + 1), g (P (α (at' α β h k))) = ∑ a, g (P a) := by
    intro g hg
    have hshift : ∑ k ∈ range (n + 1), g (P (at' α β h k)) =
        ∑ k ∈ range (n + 1), g (P (at' α β h (k + 1))) := by
      have h5 := sum_range_succ (fun k => g (P (at' α β h k))) (n + 1)
      rw [sum_range_succ', hlast] at h5
      exact (Nat.add_right_cancel h5).symm
    rw [← sum_ends hα hα' hβ hβ' hN hret, sum_add_distrib, hshift, two_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [at'_succ, hrev, hg]
  refine ⟨L (n + 1), h1, h2, by rw [h3, hlast], fun x => ?_, ?_⟩
  · have hcount : ∀ m, (L m).count x = ∑ k ∈ range m, (P (α (at' α β h k))).count x := by
      intro m
      induction m with
      | zero => rw [hL]; rfl
      | succ m ih => rw [hsucc, List.count_append, ih, sum_range_succ]
    rw [hcount]
    exact htwice (fun l => l.count x) fun l => List.count_reverse
  · rw [h4, sum_add_distrib, mul_add, htwice _ (edgeSum_reverse hw),
      ← sum_ends hα hα' hβ hβ' hN hret fun a => w (v a) (v (α a)), mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hα, hw (v (α _)), two_mul]

end LoopSwitch
