module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Distance in a circulant graph is the least number of steps

A circulant graph on an abelian group `G` (Mathlib's `SimpleGraph.circulantGraph s`) joins `x` and
`y` when `y - x` or `x - y` lies in the step set `s`. A walk is then a list of steps, each a
nonzero element of `s` or of `-s`, and the distance from `x` to `y` is the least length of a list
of steps adding up to `y - x` (the word length of `y - x`).

* `circulantGraph_adj_iff`: `x` and `y` are joined when `y - x` is a step (`IsCirculantStep`).
* `exists_walk_length_eq_iff`: walks of length `k` from `x` to `y` are lists of `k` steps from
  `x` to `y`.
* `edist_circulantGraph_le_iff`: `x` and `y` are at distance at most `k` exactly when some list of
  at most `k` steps leads from `x` to `y`.

This is the word metric of a Cayley graph, specialised to circulant graphs (Mathlib's
`circulantGraph` is the Cayley graph of the steps and their negatives). The proof is ours.

## Sources

M. Hamann, *Geometric Group Theory*, lecture notes, Universität Hamburg, 2022/23,
https://www.math.uni-hamburg.de/home/hamann/Lehre/GeoGrTh/GeoGrThEn.pdf: §1.2 p. 7 (Cayley
graphs, edges `(g, g s)`), §3.1 p. 33 (the word metric) and Remark 3.1.1 (the word distance of
`g` and `h` is the least number of generators and inverses whose product is `g⁻¹ h`). On an
abelian group the side of the multiplication does not matter. In music: J. Hook, *Exploring
Musical Spaces*, Oxford University Press 2023, §12.3 pp. 497–499 (word-length distance on a
Cayley diagram, with the neo-Riemannian distance for `P`, `L`, `R`).
-/

@[expose] public section

namespace SimpleGraph

variable {G : Type*} [AddCommGroup G] {s : Set G}

/-- A step of the circulant graph with steps `s`: a nonzero element of `s` or of `-s`. -/
def IsCirculantStep (s : Set G) (a : G) : Prop := a ≠ 0 ∧ (a ∈ s ∨ -a ∈ s)

theorem circulantGraph_adj_iff {x y : G} :
    (circulantGraph s).Adj x y ↔ IsCirculantStep s (y - x) := by
  simp only [circulantGraph_adj, IsCirculantStep, ne_eq, sub_eq_zero, neg_sub]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨Ne.symm h, h'.symm⟩
  · rintro ⟨h, h'⟩; exact ⟨Ne.symm h, h'.symm⟩

/-- **Walks are lists of steps.** -/
theorem exists_walk_length_eq_iff {x y : G} {k : ℕ} :
    (∃ p : (circulantGraph s).Walk x y, p.length = k) ↔
      ∃ l : List G, l.length = k ∧ (∀ a ∈ l, IsCirculantStep s a) ∧ x + l.sum = y := by
  induction k generalizing x with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨[], rfl, by simp, by simpa using p.eq_of_length_eq_zero hp⟩
    · rintro ⟨l, hl, -, hsum⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simp only [List.sum_nil, add_zero] at hsum
      subst hsum
      exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | @cons _ z _ h q =>
        obtain ⟨l, hl, hs, hsum⟩ := (ih (x := z)).1 ⟨q, by simpa using hp⟩
        refine ⟨(z - x) :: l, by simp [hl], ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact circulantGraph_adj_iff.1 h
          · exact hs a ha
        · rw [List.sum_cons, ← hsum, ← add_assoc, add_sub_cancel]
    · rintro ⟨l, hl, hs, hsum⟩
      cases l with
      | nil => simp at hl
      | cons a l =>
        obtain ⟨q, hq⟩ := (ih (x := x + a)).2
          ⟨l, by simpa using hl, fun b hb => hs b (List.mem_cons_of_mem a hb),
            by rw [← hsum, List.sum_cons, add_assoc]⟩
        have hadj : (circulantGraph s).Adj x (x + a) :=
          circulantGraph_adj_iff.2 (by simpa using hs a List.mem_cons_self)
        exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- **Distance is word length.** In a circulant graph, `x` and `y` are at distance at most `k`
exactly when some list of at most `k` steps leads from `x` to `y`. -/
theorem edist_circulantGraph_le_iff {x y : G} {k : ℕ} :
    (circulantGraph s).edist x y ≤ k ↔
      ∃ l : List G, l.length ≤ k ∧ (∀ a ∈ l, IsCirculantStep s a) ∧ x + l.sum = y := by
  constructor
  · intro h
    have hr : (circulantGraph s).Reachable x y :=
      reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨l, hl, hs, hsum⟩ := exists_walk_length_eq_iff.1 ⟨p, rfl⟩
    exact ⟨l, by rw [hl]; exact_mod_cast hp ▸ h, hs, hsum⟩
  · rintro ⟨l, hl, hs, hsum⟩
    obtain ⟨p, hp⟩ := exists_walk_length_eq_iff.2 ⟨l, rfl, hs, hsum⟩
    exact (edist_le p).trans (by rw [hp]; exact_mod_cast hl)

end SimpleGraph
