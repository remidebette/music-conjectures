module

public import KnownResults.Combinatorics.Graph.IGraphUnits
public import Mathlib.GroupTheory.Index

/-!
# I-graphs with an even number of outer cycles

An I-graph with steps `a` and `b` is a set of outer cycles (the cosets of `⟨a⟩`) crossed by its inner cycles. Take three
neighbouring lines of the inner copy, through `x`, `x + a` and `x + 2a`, and climb along `b`. On two rows one above the
other, exchange the unit square between two of the three lines: the two outer cycles then join these lines, one at its
foot and one at its top. Doing this for the first and second line, then the second and third, and so on in turn, uses
all the outer cycles, two by two, and the ends of the three lines stay joined in one of two ways only.

* **`SimpleGraph.strip`**: the two ways, for any number of pairs of rows, in any graph with such rows and lines.
* **`SimpleGraph.isHamiltonian_of_even_index`**: an I-graph is Hamiltonian when `b` generates everything and the number
  of outer cycles is even.

**Source.** Ours. The statement is part of the theorem on I-graphs of S. Bonvicini and T. Pisanski, "A novel
characterization of cubic Hamiltonian graphs via the associated quartic graphs", *Ars Math. Contemp.* 12 (2017), 1–24.
-/

@[expose] public section

namespace SimpleGraph

section Strip

variable {V : Type*} {G : SimpleGraph V}

/-- Two routes that share an end. -/
theorem Route.trans {u v w : V} {m m' : ℕ} {S S' : Set V} (h : Route G u v m S) (h' : Route G v w m' S') :
    Route G u w (m + m' - 1) (S ∪ S') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  refine ⟨p.append p', by rw [Walk.length_append]; omega, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff]
  exact hy.imp (h2 y) (h2' y)

theorem Route.mono {u v : V} {m : ℕ} {S S' : Set V} (h : Route G u v m S) (hS : S' ⊆ S) : Route G u v m S' := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, fun x hx => h2 x (hS hx)⟩

theorem Route.pos {u v : V} {m : ℕ} {S : Set V} (h : Route G u v m S) : 0 < m := by
  obtain ⟨p, h1, -⟩ := h; omega

/-- A route that comes back to its start. -/
theorem Route.isHamiltonian_of_closed [Fintype V] [DecidableEq V] {u : V} {S : Set V}
    (h : Route G u u (Fintype.card V + 1) S) (hS : ∀ x, x ∈ S) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  obtain ⟨p, h1, h2⟩ := h
  cases p with
  | nil => rw [Walk.length_nil] at h1; omega
  | cons huv q =>
    refine Route.isHamiltonian (S := Set.univ) ⟨q, by rw [Walk.length_cons] at h1; omega,
        fun x _ => ?_⟩ (fun _ => trivial)
      huv h3
    have := h2 x (hS x)
    rw [Walk.support_cons, List.mem_cons] at this
    rcases this with rfl | h
    · exact q.end_mem_support
    · exact h

/-- Three routes with `M` vertices in all that visit `S`. -/
def ThreeRoutes (G : SimpleGraph V) (u u' v v' w w' : V) (M : ℕ) (S : Set V) : Prop :=
  ∃ m₁ m₂ m₃ S₁ S₂ S₃, Route G u u' m₁ S₁ ∧ Route G v v' m₂ S₂ ∧ Route G w w' m₃ S₃ ∧ m₁ + m₂ + m₃ = M ∧
    S ⊆ S₁ ∪ S₂ ∪ S₃

/-- **The ladder.** `P c j` is the note of line `c` on row `j`; row `j` has a route from line `c` to line `c + 1`
through `m` vertices that visits `row j`. After an odd number of pairs of rows, the feet of lines 0 and 1 are joined, so
are their tops, and line 2 goes through; after an even number, the feet of lines 0 and 1 are joined, the tops of lines 1
and 2, and the foot of line 2 goes to the top of line 0. -/
theorem strip {P : ℕ → ℕ → V} {row : ℕ → Set V} {m : ℕ} (hP : ∀ c < 3, ∀ j, G.Adj (P c j) (P c (j + 1)))
    (hrow : ∀ j, ∀ c < 2, Route G (P c j) (P (c + 1) j) m (row j ∪ {P c j, P (c + 1) j})) (i : ℕ) :
    ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (4 * i + 1)) (P 0 (4 * i + 1)) (P 1 (4 * i + 1)) ((4 * i + 2) * (m + 1))
      {v | ∃ j < 4 * i + 2, v ∈ row j ∨ ∃ c < 3, P c j = v} ∧
    ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 (4 * i + 3)) (P 1 (4 * i + 3)) (P 2 (4 * i + 3)) ((4 * i + 4) * (m + 1))
      {v | ∃ j < 4 * i + 4, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
  -- from the first way to the second
  have up1 : ∀ l, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 l) (P 0 l) (P 1 l) ((l + 1) * (m + 1))
      {v | ∃ j < l + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} →
      ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 (l + 2)) (P 1 (l + 2)) (P 2 (l + 2)) ((l + 3) * (m + 1))
      {v | ∃ j < l + 3, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    rintro l ⟨m₁, m₂, m₃, S₁, S₂, S₃, h1, h2, h3, h4, h5⟩
    refine ⟨_, _, _, _, _, _, h1, ((((h2.join (hP 2 (by omega) l) (hrow (l + 1) 1 (by omega)).symm).join
      (hP 1 (by omega) l).symm h3.symm).join (hP 0 (by omega) l) (.single _)).join (hP 0 (by
          omega) (l + 1)) (.single _)),
      hrow (l + 2) 1 (by omega), by
        have h6 : (l + 3) * (m + 1) = (l + 1) * (m + 1) + 2 * m + 2 := by ring
        rw [h6, ← h4]; ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    rcases (by omega : j < l + 1 ∨ j = l + 1 ∨ j = l + 2) with hj | rfl | rfl
    · rcases h5 ⟨j, hj, hv⟩ with (h | h) | h <;> simp [h]
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have up2 : ∀ l, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 0 l) (P 1 l) (P 2 l) ((l + 1) * (m + 1))
      {v | ∃ j < l + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} →
      ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (l + 2)) (P 0 (l + 2)) (P 1 (l + 2)) ((l + 3) * (m + 1))
      {v | ∃ j < l + 3, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    rintro l ⟨m₁, m₂, m₃, S₁, S₂, S₃, h1, h2, h3, h4, h5⟩
    refine ⟨_, _, _, _, _, _, h1, ((((h2.join (hP 0 (by omega) l) (hrow (l + 1) 0 (by omega))).join
      (hP 1 (by omega) l).symm h3).join (hP 2 (by omega) l) (.single _)).join (hP 2 (by omega) (l + 1)) (.single _)),
      hrow (l + 2) 0 (by omega), by
        have h6 : (l + 3) * (m + 1) = (l + 1) * (m + 1) + 2 * m + 2 := by ring
        rw [h6, ← h4]; ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    rcases (by omega : j < l + 1 ∨ j = l + 1 ∨ j = l + 2) with hj | rfl | rfl
    · rcases h5 ⟨j, hj, hv⟩ with (h | h) | h <;> simp [h]
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have h0 : ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 1) (P 0 1) (P 1 1) ((1 + 1) * (m + 1))
      {v | ∃ j < 1 + 1, v ∈ row j ∨ ∃ c < 3, P c j = v} := by
    refine ⟨_, _, _, _, _, _, hrow 0 0 (by omega), (Route.single _).join (hP 2 (by omega) 0) (.single _),
      hrow 1 0 (by omega), by ring, ?_⟩
    rintro v ⟨j, hj, hv⟩
    interval_cases j
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
    · rcases hv with h | ⟨c, hc, rfl⟩
      · simp [h]
      · interval_cases c <;> simp
  have key : ∀ i, ThreeRoutes G (P 0 0) (P 1 0) (P 2 0) (P 2 (4 * i + 1)) (P 0 (4 * i + 1)) (P 1 (4 * i + 1))
      ((4 * i + 2) * (m + 1)) {v | ∃ j < 4 * i + 2, v ∈ row j ∨ ∃ c < 3, P c j = v} := fun i => by
    induction i with
    | zero => exact h0
    | succ i ih => exact up2 _ (up1 _ ih)
  exact ⟨key i, up1 _ (key i)⟩

end Strip

variable {n : ℕ} {a b : ZMod n}

/-! ### Rows, lines and cosets -/

/-- Along the outer copy. -/
theorem route_outer (ha : a ≠ 0) (y : ZMod n) (m : ℕ) :
    Route (bicirculant {a} {0} {b}) (.inl y) (.inl (y + m • a)) (m + 1) {v | ∃ i ≤ m, v = .inl (y + i • a)} := by
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    refine (Route.single _).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp [Nat.le_zero.1 hi]
  | succ m ih =>
    have h : (bicirculant {a} {0} {b}).Adj (.inl (y + m • a)) (.inl (y + (m + 1) • a)) := by
      change y + m • a ≠ y + (m + 1) • a ∧ (y + (m + 1) • a - (y + m • a) = a ∨ _)
      refine ⟨fun h => ha ?_, .inl (by rw [succ_nsmul]; abel)⟩
      rw [succ_nsmul] at h; simpa using h
    refine (ih.join h (.single _)).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.le_succ_iff.1 hi with h | rfl
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr rfl

/-- Along the inner copy. -/
theorem route_inner (hb : b ≠ 0) (y : ZMod n) (m : ℕ) :
    Route (bicirculant {a} {0} {b}) (.inr y) (.inr (y + m • b)) (m + 1) {v | ∃ i ≤ m, v = .inr (y + i • b)} := by
  induction m with
  | zero =>
    rw [zero_smul, add_zero]
    refine (Route.single _).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp [Nat.le_zero.1 hi]
  | succ m ih =>
    have h : (bicirculant {a} {0} {b}).Adj (.inr (y + m • b)) (.inr (y + (m + 1) • b)) := by
      change y + m • b ≠ y + (m + 1) • b ∧ (y + (m + 1) • b - (y + m • b) = b ∨ _)
      refine ⟨fun h => hb ?_, .inl (by rw [succ_nsmul]; abel)⟩
      rw [succ_nsmul] at h; simpa using h
    refine (ih.join h (.single _)).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.le_succ_iff.1 hi with h | rfl
    · exact .inl ⟨i, h, rfl⟩
    · exact .inr rfl

theorem adj_inner (hb : b ≠ 0) (y : ZMod n) : (bicirculant {a} {0} {b}).Adj (.inr y) (.inr (y + b)) :=
  ⟨fun h => hb (by simpa using h), .inl (by simp)⟩

theorem adj_spoke (y : ZMod n) : (bicirculant {a} {0} {b}).Adj (.inl y) (.inr y) := sub_self y

/-- A whole outer cycle, from a line to the next: up a spoke, round the long way, down a spoke. -/
theorem route_row [NeZero n] (ha : a ≠ 0) (y : ZMod n) :
    Route (bicirculant {a} {0} {b}) (.inr y) (.inr (y + a)) (addOrderOf a + 2)
      ({v | ∃ i : ℕ, v = .inl (y + i • a)} ∪ {.inr y, .inr (y + a)}) := by
  have hs : 0 < addOrderOf a := addOrderOf_pos a
  have h := route_outer (b := b) ha (y + a) (addOrderOf a - 1)
  have h1 : y + a + (addOrderOf a - 1) • a = y := by
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel hs, addOrderOf_nsmul_eq_zero, add_zero]
  rw [h1] at h
  have h2 := ((Route.single _).join (adj_spoke y).symm h.symm).join (adj_spoke (b := b) (y + a)) (.single _)
  obtain ⟨p, h3, h4⟩ := h2
  refine ⟨p, by omega, ?_⟩
  rintro v (⟨i, rfl⟩ | rfl | rfl)
  · refine h4 _ (.inl (.inr ⟨(i + (addOrderOf a - 1)) % addOrderOf a,
      by have := Nat.mod_lt (i + (addOrderOf a - 1)) hs; omega, ?_⟩))
    rw [mod_addOrderOf_nsmul, add_nsmul, add_assoc, add_comm a, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hs,
      addOrderOf_nsmul_eq_zero, add_zero]
  · exact h4 _ (.inl (.inl rfl))
  · exact h4 _ (.inr rfl)

/-- Every note is `i • a + j • b` with `j` less than the number of outer cycles. -/
theorem exists_grid [NeZero n] (hab : AddSubgroup.closure {a, b} = ⊤) (z : ZMod n) :
    ∃ i j : ℕ, j < (AddSubgroup.zmultiples a).index ∧ z = i • a + j • b := by
  set H := AddSubgroup.zmultiples a
  have hz : z ∈ AddSubgroup.closure {a, b} := hab ▸ AddSubgroup.mem_top z
  obtain ⟨x, y, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
  have hpos : (0 : ℤ) < H.index := by exact_mod_cast Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have h1 : H.index • b ∈ H := AddSubgroup.nsmul_index_mem H b
  have h2 : (x • a + y • b) - (y % H.index).toNat • b ∈ H := by
    have h3 : (x • a + y • b) - (y % H.index).toNat • b = x • a + (y / H.index) • (H.index • b) := by
      rw [← natCast_zsmul _ (y % H.index).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), Int.emod_def,
          sub_smul,
        ← natCast_zsmul b H.index, smul_smul, mul_comm (y / _)]
      abel
    rw [h3]
    exact H.add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples a) x) (AddSubgroup.zsmul_mem _ h1 _)
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  have hs : (0 : ℤ) < addOrderOf a := by exact_mod_cast addOrderOf_pos a
  refine ⟨(i % addOrderOf a).toNat, (y % H.index).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos y hpos
    have := Int.emod_nonneg y hpos.ne'
    omega
  · rw [← natCast_zsmul a, Int.toNat_of_nonneg (Int.emod_nonneg _ hs.ne'), mod_addOrderOf_zsmul, hi]
    abel

theorem addOrderOf_mul_index [NeZero n] (a : ZMod n) : addOrderOf a * (AddSubgroup.zmultiples a).index = n := by
  rw [← Nat.card_zmultiples, AddSubgroup.card_mul_index, Nat.card_zmod]

/-! ### An even number of outer cycles -/

theorem isHamiltonian_of_even_index [NeZero n] (hb : IsUnit b) (ha : a ≠ -a)
    (ht : Even (AddSubgroup.zmultiples a).index) : (bicirculant {a} {0} {b}).IsHamiltonian := by
  -- up to the sign of `a`, `a` is `C` times `b` with `0 < 2 * C < n`
  wlog hC : ∃ C : ℕ, 2 * C ≤ n ∧ a = (C : ℤ) * b generalizing a with H
  · obtain ⟨C, h1, h2⟩ := exists_natCast_mul hb a
    have h3 : a = -((C : ℤ) * b) := h2.resolve_left fun h => hC ⟨C, h1, h⟩
    have h4 := H (a := -a) (by rwa [neg_neg, ne_comm]) (by
        rwa [AddSubgroup.zmultiples_neg]) ⟨C, h1, by rw [h3, neg_neg]⟩
    rwa [bicirculant_neg_left] at h4
  obtain ⟨C, hC2, hC⟩ := hC
  have hCb : a = C • b := by rw [hC, nsmul_eq_mul]; push_cast; rfl
  have hnb : n • b = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha (by rw [hCb, smul_zero, neg_zero])
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by rw [neg_zero])
  have hC0 : 0 < C := Nat.pos_of_ne_zero (by rintro rfl; exact ha0 (by rw [hCb, zero_smul]))
  have hC2' : 2 * C < n := lt_of_le_of_ne hC2 fun h => ha (by
    rw [eq_neg_iff_add_eq_zero, ← two_nsmul, hCb, smul_smul, h, hnb])
  set t := (AddSubgroup.zmultiples a).index with ht'
  have ht0 : 0 < t := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hord : addOrderOf b = n := by
    obtain ⟨u, rfl⟩ := hb
    refine (addOrderOf_eq_iff (NeZero.pos n)).2 ⟨hnb, fun m hm hm0 h => ?_⟩
    rw [nsmul_eq_mul, Units.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm0 h) (by omega)
  have hst := addOrderOf_mul_index a
  rw [← ht'] at hst
  -- the number of outer cycles divides `C`
  have htC : t ∣ C := by
    have h1 : addOrderOf a = n / n.gcd C := by rw [hCb, addOrderOf_nsmul' b hC0.ne', hord]
    have h2 : n.gcd C * addOrderOf a = n := by rw [h1]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : t = n.gcd C := by
      have := addOrderOf_pos a
      exact Nat.eq_of_mul_eq_mul_left this (by rw [hst, mul_comm, h2])
    rw [h3]; exact Nat.gcd_dvd_right _ _
  have htn : t ∣ n := ⟨addOrderOf a, by rw [mul_comm, hst]⟩
  have hCt : t ≤ C := Nat.le_of_dvd hC0 htC
  have hCn : 2 * C + t ≤ n := by
    have : t ≤ n - 2 * C := Nat.le_of_dvd (by omega) ((Nat.dvd_sub htn (Dvd.dvd.mul_left htC 2)))
    omega
  have hab : AddSubgroup.closure {a, b} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨u, rfl⟩ := hb
    refine AddSubgroup.mem_closure_pair.2 ⟨0, ((z * (↑u⁻¹ : ZMod n)).val : ℤ), ?_⟩
    rw [zero_smul, zero_add, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
  -- the three lines
  let P : ℕ → ℕ → ZMod n ⊕ ZMod n := fun c j => .inr ((c * C + j) • b)
  let row : ℕ → Set (ZMod n ⊕ ZMod n) := fun j => {v | ∃ i : ℕ, v = .inl (j • b + i • a)}
  have hP : ∀ c < 3, ∀ j, (bicirculant {a} {0} {b}).Adj (P c j) (P c (j + 1)) := fun c _ j => by
    have := adj_inner (a := a) hb0 ((c * C + j) • b)
    rwa [← succ_nsmul] at this
  have hrow : ∀ j, ∀ c < 2, Route (bicirculant {a} {0} {b}) (P c j) (P (c + 1) j) (addOrderOf a + 2)
      (row j ∪ {P c j, P (c + 1) j}) := fun j c _ => by
    have h1 := route_row (b := b) ha0 ((c * C + j) • b)
    have h2 : (c * C + j) • b + a = ((c + 1) * C + j) • b := by
      rw [hCb, ← add_nsmul]; congr 1; ring
    rw [h2] at h1
    refine h1.mono (Set.union_subset_union_left _ ?_)
    rintro _ ⟨i, rfl⟩
    -- the row does not depend on where it starts
    have hs := addOrderOf_pos a
    refine ⟨i + (addOrderOf a - 1) * c, ?_⟩
    have h3 : c • a + ((addOrderOf a - 1) * c) • a = 0 := by
      rw [← add_nsmul, show c + (addOrderOf a - 1) * c = c * addOrderOf a by
        obtain ⟨s, hs'⟩ : ∃ s, addOrderOf a = s + 1 := ⟨addOrderOf a - 1, by omega⟩
        rw [hs']; simp only [Nat.add_sub_cancel]; ring, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
    have h4 : (c * C + j) • b = c • a + j • b := by rw [add_nsmul, mul_nsmul', ← hCb]
    rw [h4, add_nsmul, show c • a + j • b + (i • a + ((addOrderOf a - 1) * c) • a) =
      j • b + i • a + (c • a + ((addOrderOf a - 1) * c) • a) by abel, h3, add_zero]
  -- the links between them
  have link : ∀ c m, t - 1 + m = C → Route (bicirculant {a} {0} {b}) (P c (t - 1)) (P (c + 1) 0) (m + 1)
      {v | ∃ i ≤ m, v = .inr ((c * C + (t - 1) + i) • b)} := fun c m hm => by
    have h1 := route_inner (a := a) hb0 ((c * C + (t - 1)) • b) m
    simp only [← add_nsmul] at h1
    rwa [show c * C + (t - 1) + m = (c + 1) * C + 0 by rw [← hm]; ring] at h1
  have link2 : Route (bicirculant {a} {0} {b}) (P 2 (t - 1)) (P 0 0) (n - (2 * C + (t - 1)) + 1)
      {v | ∃ i ≤ n - (2 * C + (t - 1)), v = .inr ((2 * C + (t - 1) + i) • b)} := by
    have h1 := route_inner (a := a) hb0 ((2 * C + (t - 1)) • b) (n - (2 * C + (t - 1)))
    simp only [← add_nsmul] at h1
    rw [show 2 * C + (t - 1) + (n - (2 * C + (t - 1))) = n by omega, hnb] at h1
    simpa [P] using h1
  have hc : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by rw [Fintype.card_sum, ZMod.card]; omega
  -- everything is visited
  have cover : ∀ v : ZMod n ⊕ ZMod n, (∃ j < t, v ∈ row j ∨ ∃ c < 3, P c j = v) ∨
      (∃ c < 2, ∃ i ≤ C - (t - 1), v = .inr ((c * C + (t - 1) + i) • b)) ∨
      ∃ i ≤ n - (2 * C + (t - 1)), v = .inr ((2 * C + (t - 1) + i) • b) := by
    rintro (z | z)
    · obtain ⟨i, j, hj, rfl⟩ := exists_grid hab z
      exact .inl ⟨j, hj, .inl ⟨i, by rw [add_comm]⟩⟩
    · obtain ⟨v, hv, rfl⟩ : ∃ v < n, z = v • b := by
        obtain ⟨u, rfl⟩ := hb
        refine ⟨(z * (↑u⁻¹ : ZMod n)).val, ZMod.val_lt _, ?_⟩
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
      rcases lt_or_ge v C with h1 | h1
      · rcases lt_or_ge v t with h2 | h2
        · exact .inl ⟨v, h2, .inr ⟨0, by omega, by simp [P]⟩⟩
        · exact .inr (.inl ⟨0, by omega, v - (t - 1), by omega, by congr 2; omega⟩)
      rcases lt_or_ge v (2 * C) with h3 | h3
      · rcases lt_or_ge v (C + t) with h2 | h2
        · exact .inl ⟨v - C, by omega, .inr ⟨1, by omega, by change Sum.inr _ = _; congr 2; omega⟩⟩
        · exact .inr (.inl ⟨1, by omega, v - (C + (t - 1)), by omega, by congr 2; omega⟩)
      rcases lt_or_ge v (2 * C + t) with h2 | h2
      · exact .inl ⟨v - 2 * C, by omega, .inr ⟨2, by omega, by change Sum.inr _ = _; congr 2; omega⟩⟩
      · exact .inr (.inr ⟨v - (2 * C + (t - 1)), by omega, by congr 2; omega⟩)
  have l0 := link 0 (C - (t - 1)) (by omega)
  have l1 := link 1 (C - (t - 1)) (by omega)
  have hcount : ∀ m₁ m₂ m₃ : ℕ, 0 < m₁ → 0 < m₂ → 0 < m₃ → m₁ + m₂ + m₃ = t * (addOrderOf a + 2 + 1) →
      m₁ + m₂ + m₃ + (C - (t - 1) + 1) + (C - (t - 1) + 1) + (n - (2 * C + (t - 1)) + 1) - 6 = 2 * n
          := fun _ _ _ _ _ _ h => by
    have h1 : t * (addOrderOf a + 2 + 1) = addOrderOf a * t + 3 * t := by ring
    rw [hst] at h1
    omega
  obtain ⟨k, hk⟩ := ht
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨m₁, m₂, m₃, S₁, S₂, S₃, r1, r2, r3, h4, h5⟩ := (strip hP hrow (i - 1)).2
    have e1 : 4 * (i - 1) + 3 = t - 1 := by omega
    have e2 : 4 * (i - 1) + 4 = t := by omega
    rw [e1] at r2 r3
    rw [e2] at h4 h5
    have h6 := hcount _ _ _ r1.pos r2.pos r3.pos h4
    have h7 := ((((r1.symm.trans link2.symm).trans r3.symm).trans l1).trans r2).trans l0
    refine Route.isHamiltonian_of_closed (u := P 1 0) (S := Set.univ) ?_ (fun _ => trivial) (by omega)
    obtain ⟨p, h8, h9⟩ := h7
    refine ⟨p, by omega, fun v _ => ?_⟩
    rcases cover v with h | ⟨c, hc, h⟩ | h
    · rcases h5 h with (h | h) | h <;> exact h9 v (by simp [h])
    · interval_cases c
      · exact h9 v (.inr h)
      · exact h9 v (.inl (.inl (.inr h)))
    · exact h9 v (.inl (.inl (.inl (.inl (.inr h)))))
  · obtain ⟨m₁, m₂, m₃, S₁, S₂, S₃, r1, r2, r3, h4, h5⟩ := (strip hP hrow i).1
    have e1 : 4 * i + 1 = t - 1 := by omega
    have e2 : 4 * i + 2 = t := by omega
    rw [e1] at r2 r3
    rw [e2] at h4 h5
    have h6 := hcount _ _ _ r1.pos r2.pos r3.pos h4
    have h7 := ((((r1.symm.trans link2.symm).trans r2.symm).trans l1.symm).trans r3.symm).trans l0
    refine Route.isHamiltonian_of_closed (u := P 1 0) (S := Set.univ) ?_ (fun _ => trivial) (by omega)
    obtain ⟨p, h8, h9⟩ := h7
    refine ⟨p, by omega, fun v _ => ?_⟩
    rcases cover v with h | ⟨c, hc, h⟩ | h
    · rcases h5 h with (h | h) | h <;> exact h9 v (by simp [h])
    · interval_cases c
      · exact h9 v (.inr h)
      · exact h9 v (.inl (.inl (.inr h)))
    · exact h9 v (.inl (.inl (.inl (.inl (.inr h)))))

end SimpleGraph
