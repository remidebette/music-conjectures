module

public import MusicConjectures.Paths.SwitchedWalks

/-!
# Steps in one class: closed walks modulo a subgroup that exchange parallel edges

`K` is a subgroup of a finite commutative group `A`. When two steps `a`, `b` are in the same
class modulo `K`, an edge of `a` and an edge of `b` from the same place lead to the same class:
they are parallel modulo `K`. A closed walk modulo `K` that takes one of them can take the other
instead, and its move after one round changes by `b - a`.

* `ClassWalks.Walk.parallel`: one edge of a walk exchanged for a parallel one.
* **`ClassWalks.exists_walks_same_class`**: three steps in one class. Each walk gives its first
  edge to the next one, and the moves are `n • a + (b - a)`, `n • b + (c - b)` and
  `n • c + (a - c)`, where `n` is the index of `K`.
* **`ClassWalks.exists_walks_two_same`**: two steps `a`, `b` in one class and a third `c` in the
  class of `v • a`. The walks of `a` and `b` exchange their first edges, then that of `a`
  exchanges a square with that of `c`. The moves are `n • a + (b - a) + 2 • (c - v • a)`,
  `n • b + (a - b)` and `n • c + 2 • (a - j • c)`, where `a` is in the class of `j • c`.

To lift Hamilton cycles of a quotient is the method of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {t : A} {d : ℕ} {q : ℤ → A}

/-- The copies of an edge of a walk are in its lift. -/
theorem rung_le_lift (l : ℤ) : rung K (q l) (q (l + 1)) ≤ lift K q := by
  intro x x' h
  rw [rung, fromRel_adj] at h
  rw [lift, fromRel_adj]
  exact ⟨h.1, h.2.imp (fun ⟨k, hk, e, e'⟩ => ⟨l, k, hk, e, e'⟩)
    fun ⟨k, hk, e, e'⟩ => ⟨l, k, hk, e, e'⟩⟩

/-- The copies of two edges of a walk that follow each other have no common edge. -/
theorem Walk.disjoint_rung_succ (W : Walk K d q t) (hd : 3 ≤ d) (l : ℤ) :
    Disjoint (rung K (q l) (q (l + 1))) (rung K (q (l + 1)) (q (l + 1 + 1))) := by
  rw [SimpleGraph.disjoint_left]
  intro x x' hx hx'
  have nd : ¬ (d : ℤ) ∣ l + 1 - l := by
    rw [add_sub_cancel_left]
    intro h
    have := Int.le_of_dvd one_pos h
    omega
  rw [rung, fromRel_adj] at hx'
  obtain ⟨-, ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ := hx'
  · exact W.not_rung_adj hd nd hk hx
  · exact W.not_rung_adj hd nd hk (SimpleGraph.Adj.symm hx)

omit [AddCommGroup A] in
/-- An edge set taken out and put back. -/
theorem parallel_sup {L R R₂ R' : SimpleGraph A} (le : R₂ ≤ L) (dj : Disjoint R R₂) :
    (L \ (R ⊔ R₂)) ⊔ (R' ⊔ R₂) = (L \ R) ⊔ R' := by
  rw [SimpleGraph.disjoint_left] at dj
  ext x x'
  have := @le x x'
  have := dj x x'
  simp only [sup_adj, sdiff_adj]
  tauto

/-- **One edge of a walk exchanged for a parallel one.** The walk takes the step `h` after the
place `i`; the new walk takes the step `h + κ` there, with `κ` in `K`, and is moved by `κ` more
after one round. -/
theorem Walk.parallel (W : Walk K d q t) (hd : 3 ≤ d) {i : ℤ} (hi : 0 ≤ i) (hj : i + 1 < d)
    {h κ : A} (hκ : κ ∈ K) (ei : q (i + 1) = q i + h) :
    Walk K d (ClassWalks.switch q d i (i + 1) κ κ t) (t + κ) ∧
      lift K (ClassWalks.switch q d i (i + 1) κ κ t) =
        (lift K q \ rung K (q i) (q i + h)) ⊔ rung K (q i) (q i + (h + κ)) := by
  refine ⟨W.switch hi (by omega) hj hκ hκ, ?_⟩
  rw [W.lift_switch hd hi (by omega) hj hκ hκ,
    rung_eq (y := q (i + 1)) (y' := q (i + 1 + 1)) (z := q (i + 1) + κ)
      (z' := q (i + 1 + 1) + κ) (by simpa using hκ) (by abel),
    parallel_sup (rung_le_lift (i + 1)) (W.disjoint_rung_succ hd i), ei, add_assoc]

omit [AddCommGroup A] in
/-- Three graphs without common edge, each of which gives an edge set to the one before: the
first two share no edge. -/
theorem rotated_disjoint {Ca Cb Cc Pa Pb Pc : SimpleGraph A} (dab : Disjoint Ca Cb)
    (dac : Disjoint Ca Cc) (dbc : Disjoint Cb Cc) (la : Pa ≤ Ca) (lb : Pb ≤ Cb) (lc : Pc ≤ Cc) :
    Disjoint (Ca \ Pa ⊔ Pb) (Cb \ Pb ⊔ Pc) := by
  rw [SimpleGraph.disjoint_left] at dab dac dbc
  rw [SimpleGraph.disjoint_left]
  intro x x'
  have := dab x x'; have := dac x x'; have := dbc x x'
  have := @la x x'; have := @lb x x'; have := @lc x x'
  simp only [sup_adj, sdiff_adj]
  tauto

omit [AddCommGroup A] in
/-- After the three gifts, the three graphs have the same edges as before. -/
theorem rotated_sup {Ca Cb Cc Pa Pb Pc : SimpleGraph A} (la : Pa ≤ Ca) (lb : Pb ≤ Cb)
    (lc : Pc ≤ Cc) :
    (Ca \ Pa ⊔ Pb) ⊔ (Cb \ Pb ⊔ Pc) ⊔ (Cc \ Pc ⊔ Pa) = Ca ⊔ Cb ⊔ Cc := by
  ext x x'
  have := @la x x'; have := @lb x x'; have := @lc x x'
  simp only [sup_adj, sdiff_adj]
  tauto

/-- **Three steps in one class give three walks with known moves.** The class of `a` generates
the quotient by `K`, of three elements or more, and `b`, `c` are in the class of `a`. -/
theorem exists_walks_same_class [Finite A] {a b c : A}
    (ta : AddSubgroup.zmultiples (a : A ⧸ K) = ⊤) (n3 : 3 ≤ K.index) (hb : b - a ∈ K)
    (hc : c - a ∈ K) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ q₀ q₁ q₂ : ℤ → A,
      Walk K K.index q₀ ((K.index : ℤ) • a + (b - a)) ∧
      Walk K K.index q₁ ((K.index : ℤ) • b + (c - b)) ∧
      Walk K K.index q₂ ((K.index : ℤ) • c + (a - c)) ∧
      Disjoint (lift K q₀) (lift K q₁) ∧ Disjoint (lift K q₀) (lift K q₂) ∧
      Disjoint (lift K q₁) (lift K q₂) ∧
      lift K q₀ ⊔ lift K q₁ ⊔ lift K q₂ = circulantGraph {a, b, c} := by
  have eb : (b : A ⧸ K) = a := QuotientAddGroup.eq_iff_sub_mem.2 hb
  have ec : (c : A ⧸ K) = a := QuotientAddGroup.eq_iff_sub_mem.2 hc
  have tb : AddSubgroup.zmultiples (b : A ⧸ K) = ⊤ := by rw [eb]; exact ta
  have tc : AddSubgroup.zmultiples (c : A ⧸ K) = ⊤ := by rw [ec]; exact ta
  obtain ⟨n, hn⟩ : ∃ n, n = K.index := ⟨_, rfl⟩
  rw [← hn] at n3 ⊢
  have Wa := walk_multiples ta
  have Wb := walk_multiples tb
  have Wc := walk_multiples tc
  rw [← hn] at Wa Wb Wc
  have za : ∀ {x : ℤ}, x • a ∈ K → x ≠ 0 → -n < x → x < n → False := by
    intro x h x0 h1 h2
    have h3 := Wa.inj (i := x) (j := 0) (by simpa using h)
    rw [sub_zero] at h3
    exact x0 (Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨h1, h2⟩))
  have a0 : a ≠ 0 := fun h => za (x := 1) (by simp [h, K.zero_mem]) one_ne_zero (by omega)
    (by omega)
  have b0 : b ≠ 0 := fun h => za (x := -1) (by
    rw [h, zero_sub] at hb; simpa using hb) (by omega) (by omega) (by omega)
  have c0 : c ≠ 0 := fun h => za (x := -1) (by
    rw [h, zero_sub] at hc; simpa using hc) (by omega) (by omega) (by omega)
  have two : ∀ {k : A}, k ∈ K → (-2 : ℤ) • a ≠ k := fun {k} hk h =>
    za (x := -2) (h ▸ hk) (by omega) (by omega) (by omega)
  have dab : Disjoint (circulantGraph {a}) (circulantGraph ({b} : Set A)) :=
    circulantGraph_singleton_disjoint ab fun h => two hb (by
      rw [show b = -a from eq_neg_of_add_eq_zero_right h]; module)
  have dac : Disjoint (circulantGraph {a}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint ac fun h => two hc (by
      rw [show c = -a from eq_neg_of_add_eq_zero_right h]; module)
  have dbc : Disjoint (circulantGraph {b}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint bc fun h => two (K.add_mem hb hc) (by
      rw [show c = -b from eq_neg_of_add_eq_zero_right h]; module)
  obtain ⟨W₀, L₀⟩ := Wa.parallel n3 (i := 0) le_rfl (by omega) (h := a) hb (by module)
  obtain ⟨W₁, L₁⟩ := Wb.parallel n3 (i := 0) le_rfl (by omega) (h := b)
    (κ := c - b) (by
      have := K.sub_mem hc hb
      rwa [sub_sub_sub_cancel_right] at this) (by module)
  obtain ⟨W₂, L₂⟩ := Wc.parallel n3 (i := 0) le_rfl (by omega) (h := c)
    (κ := a - c) (by
      have := K.neg_mem hc
      rwa [neg_sub] at this) (by module)
  rw [lift_multiples a0 n3 Wa, add_sub_cancel] at L₀
  rw [lift_multiples b0 n3 Wb, add_sub_cancel] at L₁
  rw [lift_multiples c0 n3 Wc, add_sub_cancel] at L₂
  simp only [zero_smul] at L₀ L₁ L₂
  have la := rung_le (K := K) 0 a
  have lb := rung_le (K := K) 0 b
  have lc := rung_le (K := K) 0 c
  have h1 := rotated_disjoint dab dac dbc la lb lc
  have h2 := rotated_disjoint dbc dab.symm dac.symm lb lc la
  have h3 := rotated_disjoint dac.symm dbc.symm dab lc la lb
  have h4 := rotated_sup la lb lc
  rw [← L₀, ← L₁, ← L₂] at h4
  rw [← L₀, ← L₁] at h1
  rw [← L₁, ← L₂] at h2
  rw [← L₂, ← L₀] at h3
  refine ⟨_, _, _, W₀, W₁, W₂, h1, h3.symm, h2, h4.trans ?_⟩
  ext x x'
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Two steps in one class and a third one give three walks with known moves.** The classes
of `a` and of `c` generate the quotient by `K`; `b` is in the class of `a`, and `c` in that of
`v • a`, with `v` from 2 on and `v + 2` at most the index of `K`. -/
theorem exists_walks_two_same [Finite A] {a b c : A} {v : ℤ}
    (ta : AddSubgroup.zmultiples (a : A ⧸ K) = ⊤) (tc : AddSubgroup.zmultiples (c : A ⧸ K) = ⊤)
    (hb : b - a ∈ K) (ab : a ≠ b) (hv : 2 ≤ v) (hvn : v + 2 ≤ K.index) (hc : c - v • a ∈ K) :
    ∃ (j : ℤ) (q₀ q₁ q₂ : ℤ → A), 0 < j ∧ j < K.index ∧ a - j • c ∈ K ∧
      Walk K K.index q₀ ((K.index : ℤ) • a + (b - a) + (c - v • a + (c - v • a))) ∧
      Walk K K.index q₁ ((K.index : ℤ) • b + (a - b)) ∧
      Walk K K.index q₂ ((K.index : ℤ) • c + (a - j • c + (a - j • c))) ∧
      Disjoint (lift K q₀) (lift K q₁) ∧ Disjoint (lift K q₀) (lift K q₂) ∧
      Disjoint (lift K q₁) (lift K q₂) ∧
      lift K q₀ ⊔ lift K q₁ ⊔ lift K q₂ = circulantGraph {a, b, c} := by
  have eb : (b : A ⧸ K) = a := QuotientAddGroup.eq_iff_sub_mem.2 hb
  have tb : AddSubgroup.zmultiples (b : A ⧸ K) = ⊤ := by rw [eb]; exact ta
  obtain ⟨n, hn⟩ : ∃ n, n = K.index := ⟨_, rfl⟩
  rw [← hn] at hvn ⊢
  have n3 : 3 ≤ n := by omega
  have Wa := walk_multiples ta
  have Wb := walk_multiples tb
  have Wc := walk_multiples tc
  rw [← hn] at Wa Wb Wc
  have za : ∀ {x : ℤ}, x • a ∈ K → x ≠ 0 → -n < x → x < n → False := by
    intro x h x0 h1 h2
    have h3 := Wa.inj (i := x) (j := 0) (by simpa using h)
    rw [sub_zero] at h3
    exact x0 (Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨h1, h2⟩))
  have a0 : a ≠ 0 := fun h => za (x := 1) (by simp [h, K.zero_mem]) one_ne_zero (by omega)
    (by omega)
  have b0 : b ≠ 0 := fun h => za (x := -1) (by
    rw [h, zero_sub] at hb; simpa using hb) (by omega) (by omega) (by omega)
  have nc : ∀ {x : ℤ}, x - v ≠ 0 → -n < x - v → x - v < n → c ≠ x • a := fun h0 h1 h2 e =>
    za (by rw [e, ← sub_smul] at hc; exact hc) h0 h1 h2
  have c0 : c ≠ 0 := fun h => nc (x := 0) (by omega) (by omega) (by omega) (by simp [h])
  have dab : Disjoint (circulantGraph {a}) (circulantGraph ({b} : Set A)) :=
    circulantGraph_singleton_disjoint ab fun h => za (x := -2) (by
      convert hb using 1
      rw [show b = -a from eq_neg_of_add_eq_zero_right h]; module) (by omega) (by omega)
      (by omega)
  have dac : Disjoint (circulantGraph {a}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint
      (fun h => nc (x := 1) (by omega) (by omega) (by omega) (by simp [h]))
      fun h => nc (x := -1) (by omega) (by omega) (by omega)
        (by rw [neg_smul, one_smul]; exact (neg_eq_of_add_eq_zero_right h).symm)
  have dbc : Disjoint (circulantGraph {b}) (circulantGraph ({c} : Set A)) :=
    circulantGraph_singleton_disjoint
      (fun h => za (x := v - 1) (by
        have := K.sub_mem hb hc
        rw [h] at this
        convert this using 1
        module) (by omega) (by omega) (by omega))
      fun h => za (x := 1 + v) (by
        have := K.neg_mem (K.add_mem hb hc)
        convert this using 1
        rw [show b = -c from eq_neg_of_add_eq_zero_left h]
        module) (by omega) (by omega) (by omega)
  -- the place of the class of `a` on the walk of `c`
  obtain ⟨j, j0, jn, hj⟩ : ∃ j : ℤ, 0 < j ∧ j < n ∧ a - j • c ∈ K := by
    obtain ⟨i, hi⟩ := Wc.surj a
    have d0 : (0 : ℤ) < n := by omega
    have h1 : a - (i % n) • c ∈ K := by
      have := K.add_mem hi (Wc.sub_emod_mem i)
      rwa [sub_add_sub_cancel] at this
    refine ⟨i % n, lt_of_le_of_ne (Int.emod_nonneg i d0.ne') fun h => ?_,
      Int.emod_lt_of_pos i d0, h1⟩
    rw [← h, zero_smul, sub_zero] at h1
    exact za (x := 1) (by simpa using h1) one_ne_zero (by omega) (by omega)
  have hab : a - b ∈ K := by
    have := K.neg_mem hb
    rwa [neg_sub] at this
  -- the walks of `a` and of `b` exchange their first edges
  obtain ⟨W₁, L₁⟩ := Wa.parallel n3 (i := 0) le_rfl (by omega) (h := a) hb (by module)
  obtain ⟨W₁', L₁'⟩ := Wb.parallel n3 (i := 0) le_rfl (by omega) (h := b) hab (by module)
  have e₁ : ∀ r : ℤ, 1 ≤ r → r ≤ n → switch (fun i : ℤ => i • a) n 0 (0 + 1) (b - a) (b - a)
      ((n : ℤ) • a) r = r • a + (b - a) := by
    intro r h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · rw [switch_of_mid le_rfl (by omega) (by omega) (by omega)]
      norm_num
    · exact Wa.switch_of_gt le_rfl (by omega) (by omega) h2
  -- then the walk of `a` gives two edges to that of `c`
  obtain ⟨W₂, L₂⟩ := W₁.square n3 (i := 1) (j := 1 + v) (by omega) (by omega)
    (by omega) (g := c) (h := a) hc
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
    (by rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)]; module)
  rw [e₁ _ (by omega) (by omega), e₁ _ (by omega) (by omega)] at L₂
  have Wc' := Wc.add_right ((1 : ℤ) • a + (b - a))
  obtain ⟨W₂', L₂'⟩ := Wc'.square n3 (i := 0) (j := j) le_rfl j0 jn (g := a) (h := c) hj
    (by module) (by module) (by module)
  rw [lift_multiples a0 n3 Wa, add_sub_cancel] at L₁
  rw [lift_multiples b0 n3 Wb, add_sub_cancel] at L₁'
  rw [lift_multiples_add c0 n3 Wc'] at L₂'
  simp only [zero_smul] at L₁ L₁'
  -- the same edges, named once
  have r₅ : rung K (j • c + ((1 : ℤ) • a + (b - a))) (j • c + ((1 : ℤ) • a + (b - a)) + c) =
      rung K ((1 : ℤ) • a + (b - a) + a + (c - v • a))
        ((1 : ℤ) • a + (b - a) + a + (c - v • a) + c) :=
    (rung_eq (by
      have := K.add_mem hj hc
      convert this using 1
      module) (by abel)).symm
  have r₆ : rung K ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)) + c + (a - j • c))
      ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)) + c + (a - j • c) + a) =
      rung K ((1 + v) • a + (b - a)) ((1 + v) • a + (b - a) + a) :=
    rung_eq (by
      have := K.add_mem hj hc
      convert this using 1
      module) (by abel)
  have r₇ : rung K ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)))
      ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)) + c) =
      rung K ((1 : ℤ) • a + (b - a)) ((1 : ℤ) • a + (b - a) + c) := by
    rw [zero_smul, zero_add]
  have r₈ : rung K ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)))
      ((0 : ℤ) • c + ((1 : ℤ) • a + (b - a)) + a) =
      rung K ((1 : ℤ) • a + (b - a)) ((1 : ℤ) • a + (b - a) + a) := by
    rw [zero_smul, zero_add]
  rw [r₇, r₅, r₈, r₆] at L₂'
  -- the edges given by the walk of `a` are different
  have a2 : a + a ≠ 0 := fun h => za (x := 2) (by
    rw [show (2 : ℤ) • a = a + a by module, h]; exact K.zero_mem) (by omega) (by omega) (by omega)
  have out : ∀ {x : ℤ}, x ≠ 0 → -n < x → x < n → (0 : A) - (x • a + (b - a)) ∉ K :=
    fun {x} h0 h1 h2 h =>
    za (x := -x) (by
      have := K.add_mem h hb
      convert this using 1
      module) (by omega) (by omega) (by omega)
  have dR : Disjoint (rung K (0 : A) (0 + a))
      (rung K ((1 : ℤ) • a + (b - a)) ((1 : ℤ) • a + (b - a) + a) ⊔
        rung K ((1 + v) • a + (b - a)) ((1 + v) • a + (b - a) + a)) :=
    disjoint_sup_right.2 ⟨disjoint_rung (out (by omega) (by omega) (by omega)) a2,
      disjoint_rung (out (by omega) (by omega) (by omega)) a2⟩
  -- the edges are shared out
  have lR := rung_le (K := K) 0 a
  have lR' := sup_le (rung_le (K := K) ((1 : ℤ) • a + (b - a)) a)
    (rung_le (K := K) ((1 + v) • a + (b - a)) a)
  have lS := rung_le (K := K) 0 b
  have lT := sup_le (rung_le (K := K) ((1 : ℤ) • a + (b - a)) c)
    (rung_le (K := K) ((1 : ℤ) • a + (b - a) + a + (c - v • a)) c)
  have h1 := shared_first dab dac dbc dR lR lR' lS lT
  have h2 := shared_second dab dac dbc dR lR lR' lS lT
  have h3 := shared_third dab dac dbc dR lR lR' lS lT
  have h4 := shared_sup dab lR lR' lS lT
  rw [← L₁, ← L₁', ← L₂, ← L₂'] at h4
  rw [← L₁, ← L₁'] at h1
  rw [← L₁, ← L₂'] at h2
  rw [← L₁', ← L₂'] at h3
  rw [← L₂] at h1 h2
  refine ⟨j, _, _, _, j0, jn, hj, W₂, W₁', W₂', h1, h2, h3, h4.trans ?_⟩
  ext x x'
  simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end ClassWalks
