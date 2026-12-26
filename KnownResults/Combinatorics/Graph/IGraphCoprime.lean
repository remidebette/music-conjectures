module

public import KnownResults.Combinatorics.Graph.IGraphArcs
public import Mathlib.Tactic.IntervalCases

/-!
# Generalized Petersen graphs whose two steps generate: Hamilton cycles from nine tables

Take an I-graph on `n` notes with steps `a` and `b`, where `b = K • a` and `a = C • b`: both steps generate everything,
and `K * C = 1` modulo `n`. The outer cycle and the inner cycle are changed on three or four unit squares, whose corners
are the notes `x`, `x + a`, `x + b`, `x + a + b`: the four sides leave the two cycles, and the four spokes come in. For
well-chosen squares the result is one cycle.

Which squares do depends on the order of their corners on the two cycles, so on the sizes of `K / n` and `C / n` only.
Nine orders are enough, one table for each.

* **`SimpleGraph.isHamiltonian_of_coprime`**: the I-graph is Hamiltonian if `n ≥ 24`, `5 ≤ K < n / 2` and `5 ≤ C ≤ n -
  5`.

**Source.** Ours; the tables were found by a computer search and are checked by the kernel. The statement is part of
the theorem of K. Bannai, "Hamiltonian cycles in generalized Petersen graphs", *J. Combin. Theory Ser. B* 24 (1978),
181–188, as stated in B. Alspach, "The classification of Hamiltonian generalized Petersen graphs", *J. Combin. Theory
Ser. B* 34 (1983), 293–312, Theorem 1, p. 294.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {a b : ZMod n}

private def tableList (O I : List (ℤ × ℤ × ℤ)) (e : Bool) (s : ℕ) : ℤ × ℤ × ℤ := (bif e then I else O).getD s (0, 0, 0)

private theorem isHamiltonian_of_lists [NeZero n] (hn : 2 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ}
    (hK : (b : ZMod n) = K * a) (hC : a = C * b) (M : ℕ) (O I : List (ℤ × ℤ × ℤ)) (r : List (ℕ × Bool))
    (h : ∀ e, (0 ≤ tablePlace n K C e (tableList O I e 0) ∧
      tablePlace n K C e (tableList O I e 0) + n = tablePlace n K C e (tableList O I e (2 * M - 1)) + 1) ∧
      (∀ s < M, tablePlace n K C e (tableList O I e (2 * s)) ≤ tablePlace n K C e (tableList O I e (2 * s + 1))) ∧
      ∀ s < M - 1, tablePlace n K C e (tableList O I e (2 * s + 2)) = tablePlace n K C e (tableList O I e
          (2 * s + 1)) + 1)
    (hr : 0 < M ∧ (∀ t < 2 * M, (r.getD t (0, false)).1 < M) ∧
      (∀ t' < 2 * M, ∀ t < t', t % 2 = t' % 2 → (r.getD t (0, false)).1 ≠ (r.getD t' (0, false)).1) ∧
      (∀ s < M, (∃ t < 2 * M, t % 2 = 0 ∧ (r.getD t (0, false)).1 = s) ∧
        ∃ t < 2 * M, t % 2 = 1 ∧ (r.getD t (0, false)).1 = s) ∧
      ∀ t < 2 * M, ∀ t' < 2 * M, t' = (t + 1) % (2 * M) →
        (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (tableList O I (t % 2 == 1)
          (2 * (r.getD t (0, false)).1 + bif (r.getD t (0, false)).2 then 0 else 1)) =
        (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (tableList O I (t' % 2 == 1)
          (2 * (r.getD t' (0, false)).1 + bif (r.getD t' (0, false)).2 then 1 else 0))) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_table hn ha hb hK hC hr.1 (tableList O I) (fun t => (r.getD t (0, false)).1)
    (fun t => (r.getD t (0, false)).2) (fun e => (h e).1.1) (fun e => (h e).2.1) (fun e => (h e).2.2) (fun e =>
        (h e).1.2)
    hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2

/-- The inequalities of a table, place by place. -/
local macro "table_places" : tactic => `(tactic| (
  intro e
  refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
  · cases e <;> simp [tableList, tablePlace] <;> omega
  · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega
  · interval_cases s <;> cases e <;> simp [tableList, tablePlace] <;> omega))

/-- The two copies exchanged. -/
def igraphSwap (a b : ZMod n) : bicirculant {a} {0} {b} ≃g bicirculant {b} {0} {a} where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · change x - y = 0 ↔ y - x = 0
      rw [sub_eq_zero, sub_eq_zero, eq_comm]
    · change y - x = 0 ↔ x - y = 0
      rw [sub_eq_zero, sub_eq_zero, eq_comm]
    · exact Iff.rfl

/-- A step and its opposite give the same graph. -/
theorem bicirculant_neg_left (a b : ZMod n) : bicirculant {-a} {0} {b} = bicirculant {a} {0} {b} := by
  ext (x | x) (y | y)
  · change x ≠ y ∧ (y - x = -a ∨ x - y = -a) ↔ x ≠ y ∧ (y - x = a ∨ x - y = a)
    rw [← neg_eq_iff_eq_neg, neg_sub, ← neg_eq_iff_eq_neg, neg_sub, or_comm]
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

theorem isHamiltonian_igraph_swap [NeZero n] (hn : 2 ≤ n) (h : (bicirculant {b} {0} {a}).IsHamiltonian) :
    (bicirculant {a} {0} {b}).IsHamiltonian := fun _ => by
  obtain ⟨v, p, hp⟩ := h (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact ⟨_, p.map (igraphSwap b a).toHom, hp.map (igraphSwap b a).bijective⟩

theorem tableOne [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 3 ≤ K) (h2 : 3 * K + 1 ≤ n) (h3 : 3 ≤ C) (h4 : 3 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0),
    (1, 3, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 1, 0), (3, 0, 0),
    (3, 1, 0), (0, 0, 1)]
    [(0, false), (3, true), (5, false), (5, true), (3, false), (0, true), (1, true), (4, true), (2, true),
    (2, false), (4, false), (1, false)]
    (by table_places) (by decide +kernel)

private theorem tableTwo [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : n + 3 ≤ 3 * K) (h2 : 2 * K + 1 ≤ n) (h3 : 3 ≤ C) (h4 : 3 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 3, -1), (1, 3, -1), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (0, 2, 0),
    (1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 1, 0), (3, 0, 0),
    (3, 1, 0), (0, 0, 1)]
    [(0, false), (3, true), (2, false), (0, false), (4, true), (5, false), (5, true), (2, true), (3, false),
    (4, false), (1, false), (1, false)]
    (by table_places) (by decide +kernel)

private theorem tableThree [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : n + 2 ≤ 3 * C) (h4 : 5 * C ≤ 2 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (3, 0, -1), (3, 1, -1), (-2, 1, 1), (-2, 2, 1), (1, 0, 0), (1, 1, 0), (-1, 1, 1), (-1, 2, 1),
    (2, 0, 0), (2, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (5, false), (5, true), (3, true), (3, false), (2, false), (0, false), (1, false),
    (1, true), (4, false), (2, false)]
    (by table_places) (by decide +kernel)

private theorem tableFour [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 2 * n + 2 ≤ 5 * C) (h4 : 2 * C + 1 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (-2, 1, 1), (-2, 2, 1), (3, 0, -1), (3, 1, -1), (1, 0, 0), (1, 1, 0), (-1, 1, 1), (-1, 2, 1),
    (2, 0, 0), (2, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (5, false), (5, true), (3, true), (3, false), (2, false), (0, false), (1, true),
    (1, true), (4, true), (2, false)]
    (by table_places) (by decide +kernel)

private theorem tableFive [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : n + 2 ≤ 2 * C) (h4 : 5 * C ≤ 3 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (2, 0, -1), (2, 1, -1), (-1, 1, 1), (-1, 2, 1), (1, 0, 0), (1, 1, 0), (3, 0, -1), (3, 1, -1),
    (-2, 1, 2), (-2, 2, 2), (0, 0, 1)]
    [(0, false), (0, true), (2, true), (1, true), (3, true), (3, false), (1, false), (4, true), (4, false),
    (5, false), (5, true), (2, false)]
    (by table_places) (by decide +kernel)

private theorem tableSix [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 3 * n + 2 ≤ 5 * C) (h4 : 3 * C + 1 ≤ 2 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (2, 0, -1), (2, 1, -1), (-1, 1, 1), (-1, 2, 1), (1, 0, 0), (1, 1, 0), (-2, 1, 2), (-2, 2, 2),
    (3, 0, -1), (3, 1, -1), (0, 0, 1)]
    [(0, false), (0, true), (2, true), (1, true), (3, true), (3, false), (1, true), (4, true), (4, true),
    (5, false), (5, true), (2, false)]
    (by table_places) (by decide +kernel)

private theorem tableSeven [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 5 ≤ K) (h2 : 2 * K ≤ n + 1) (h3 : 2 * n + 2 ≤ 3 * C) (h4 : 4 * C ≤ 3 * n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 6
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-2, 1, 0), (-1, 1, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0),
    (-2, 2, 0), (-1, 2, 0), (0, 0, 1)]
    [(0, 1, 0), (3, 0, -2), (3, 1, -2), (-1, 1, 1), (-1, 2, 1), (2, 0, -1), (2, 1, -1), (-2, 1, 2), (-2, 2, 2),
    (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (2, true), (5, false), (5, true), (3, false), (3, false), (1, true), (0, true), (2, true),
    (1, true), (4, false), (4, false)]
    (by table_places) (by decide +kernel)

private theorem tableEight [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : 4 ≤ K) (h2 : 4 * K + 3 ≤ n) (h3 : 3 * n + 4 ≤ 4 * C) (h4 : C + 4 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 8
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0), (-1, 3, 0), (0, 3, 0), (2, 3, 0),
    (3, 3, 0), (-1, 4, 0), (0, 4, 0), (2, 4, 0), (3, 4, 0), (0, 0, 1)]
    [(0, 1, 0), (0, 3, 0), (0, 4, 0), (-1, 3, 1), (-1, 4, 1), (3, 0, -2), (3, 1, -2), (3, 3, -2), (3, 4, -2),
    (2, 0, -1), (2, 1, -1), (2, 3, -1), (2, 4, -1), (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (7, false), (7, true), (2, false), (5, false), (4, true), (0, true), (1, true),
    (2, true), (5, true), (3, true), (3, false), (1, true), (6, false), (6, false)]
    (by table_places) (by decide +kernel)

private theorem tableNine [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ} (hK : (b : ZMod n) = K * a)
    (hC : a = C * b) (h1 : n + 4 ≤ 3 * K) (h2 : 2 * K + 3 ≤ n) (h3 : 3 * n + 4 ≤ 4 * C) (h4 : C + 4 ≤ n) :
    (bicirculant {a} {0} {b}).IsHamiltonian :=
  isHamiltonian_of_lists (by omega) ha hb hK hC 8
    [(1, 0, 0), (2, 0, 0), (3, 0, 0), (-1, 3, -1), (0, 3, -1), (2, 3, -1), (3, 3, -1), (0, 1, 0), (1, 1, 0),
    (2, 1, 0), (3, 1, 0), (-1, 4, -1), (0, 4, -1), (2, 4, -1), (3, 4, -1), (0, 0, 1)]
    [(0, 1, 0), (0, 3, 0), (0, 4, 0), (-1, 3, 1), (-1, 4, 1), (3, 0, -2), (3, 1, -2), (3, 3, -2), (3, 4, -2),
    (2, 0, -1), (2, 1, -1), (2, 3, -1), (2, 4, -1), (1, 0, 0), (1, 1, 0), (0, 0, 1)]
    [(0, false), (4, true), (7, false), (7, true), (4, false), (5, false), (2, true), (0, true), (3, true),
    (3, true), (5, false), (2, false), (1, false), (1, true), (6, false), (6, false)]
    (by table_places) (by decide +kernel)

/-! ### Which table -/

/-- A line `p * C = r * n + q` gives one for `K`. -/
private theorem dvd_of_line {n K C : ℤ} (h : n ∣ K * C - 1) {p r q : ℤ} (hp : p * C = r * n + q) : n ∣ p - q * K := by
  obtain ⟨z, hz⟩ := h
  exact ⟨K * r - p * z, by linear_combination K * hp - p * hz⟩

private theorem small_multiple {n x : ℤ} (hn : 0 < n) (h : n ∣ x) (h1 : -(3 * n) < x) (h2 : x < 3 * n) :
    x = -(2 * n) ∨ x = -n ∨ x = 0 ∨ x = n ∨ x = 2 * n := by
  obtain ⟨w, rfl⟩ := h
  have h3 : -3 < w := by nlinarith
  have h4 : w < 3 := by nlinarith
  interval_cases w <;> omega

/-- **Both steps generate, and neither is small on the other's cycle.** -/
theorem isHamiltonian_of_coprime [NeZero n] (hn : 24 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {K C : ℤ}
    (hK : (b : ZMod n) = K * a) (hC : a = C * b) (hKC : (n : ℤ) ∣ K * C - 1) (h1 : 5 ≤ K) (h2 : 2 * K < n) (h3 : 5 ≤ C)
    (h4 : C + 5 ≤ n) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hCK : (n : ℤ) ∣ C * K - 1 := by rwa [mul_comm]
  -- the two cycles exchanged, and both turned round
  have swap : (bicirculant {b} {0} {a}).IsHamiltonian → (bicirculant {a} {0} {b}).IsHamiltonian
      := isHamiltonian_igraph_swap (by omega)
  have hneg : (bicirculant {-b} {0} {a}).IsHamiltonian → (bicirculant {a} {0} {b}).IsHamiltonian := fun h =>
    swap (by rwa [bicirculant_neg_left] at h)
  have hK' : a = ((n : ℤ) - C : ℤ) * -b := by push_cast; rw [ZMod.natCast_self]; linear_combination hC
  have hC' : -b = ((n : ℤ) - K : ℤ) * a := by push_cast; rw [ZMod.natCast_self]; linear_combination -hK
  have line : ∀ {p r q : ℤ}, p * C = r * n + q → -(3 * (n : ℤ)) < p - q * K → p - q * K < 3 * n → _ := fun h h5 h6 =>
    small_multiple (by omega) (dvd_of_line hKC h) h5 h6
  have line' : ∀ {p r q : ℤ}, p * K = r * n + q → -(3 * (n : ℤ)) < p - q * C → p - q * C < 3 * n → _ := fun h h5 h6 =>
    small_multiple (by omega) (dvd_of_line hCK h) h5 h6
  rcases lt_or_ge (3 * C) n with c1 | c1
  · rcases lt_or_ge (3 * K) n with k1 | k1
    · exact tableOne ha hb hK hC (by omega) (by omega) (by omega) (by omega)
    · by_cases k2 : 3 * K = 1 * n + 0
      · have := line' k2 (by omega) (by omega); omega
      by_cases k3 : 3 * K = 1 * n + 1
      · have := line' k3 (by omega) (by omega); omega
      by_cases k4 : 3 * K = n + 2
      · exact swap (tableThree hb ha hC hK (by omega) (by omega) (by omega) (by omega))
      · exact tableTwo ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c2 : 3 * C = 1 * n + 0
  · have := line c2 (by omega) (by omega); omega
  by_cases c3 : 3 * C = 1 * n + 1
  · have := line c3 (by omega) (by omega); omega
  rcases le_or_gt (5 * C) (2 * n) with c4 | c4
  · exact tableThree ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c5 : 5 * C = 2 * n + 1
  · have := line c5 (by omega) (by omega)
    exact swap (tableTwo hb ha hC hK (by omega) (by omega) (by omega) (by omega))
  rcases lt_or_ge (2 * C) n with c6 | c6
  · exact tableFour ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases c7 : 2 * C = 1 * n + 0
  · have := line c7 (by omega) (by omega); omega
  by_cases c8 : 2 * C = 1 * n + 1
  · have := line c8 (by omega) (by omega); omega
  rcases le_or_gt (5 * C) (3 * n) with c9 | c9
  · exact tableFive ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d1 : 5 * C = 3 * n + 1
  · have := line d1 (by omega) (by omega)
    exact hneg (tableNine hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  rcases lt_or_ge (3 * C) (2 * n) with d2 | d2
  · exact tableSix ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d3 : 3 * C = 2 * n + 0
  · have := line d3 (by omega) (by omega); omega
  by_cases d4 : 3 * C = 2 * n + 1
  · have := line d4 (by omega) (by omega); omega
  rcases le_or_gt (4 * C) (3 * n) with d5 | d5
  · exact tableSeven ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases d6 : 4 * C = 3 * n + 1
  · have := line d6 (by omega) (by omega); omega
  by_cases d7 : 4 * C = 3 * n + 2
  · have := line d7 (by omega) (by omega); omega
  by_cases d8 : 4 * C = 3 * n + 3
  · have := line d8 (by omega) (by omega)
    exact hneg (tableSix hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  rcases le_or_gt (4 * K + 3) n with k1 | k1
  · exact tableEight ha hb hK hC (by omega) (by omega) (by omega) (by omega)
  by_cases k2 : 4 * K = 1 * n + -2
  · have := line' k2 (by omega) (by omega); omega
  by_cases k3 : 4 * K = 1 * n + -1
  · have := line' k3 (by omega) (by omega); omega
  by_cases k4 : 3 * K = 1 * n + -1
  · have := line' k4 (by omega) (by omega); omega
  by_cases k5 : 3 * K = 1 * n + 0
  · have := line' k5 (by omega) (by omega); omega
  by_cases k6 : 3 * K = 1 * n + 1
  · have := line' k6 (by omega) (by omega); omega
  by_cases k7 : 3 * K = 1 * n + 2
  · have := line' k7 (by omega) (by omega); omega
  by_cases k8 : 3 * K = 1 * n + 3
  · have := line' k8 (by omega) (by omega); omega
  by_cases k9 : 2 * K = 1 * n + -1
  · have := line' k9 (by omega) (by omega); omega
  by_cases e0 : 2 * K = 1 * n + -2
  · have := line' e0 (by omega) (by omega); omega
  rcases lt_or_ge (3 * K) n with e1 | e1
  · exact hneg (tableSeven hb.neg ha hK' hC' (by omega) (by omega) (by omega) (by omega))
  · exact tableNine ha hb hK hC (by omega) (by omega) (by omega) (by omega)

end SimpleGraph
