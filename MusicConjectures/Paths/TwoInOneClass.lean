module

public import MusicConjectures.Paths.DoubledSheet
public import MusicConjectures.Paths.EightNeighboursLargeClocks
public import MusicConjectures.Paths.JoinedSheetFew
public import MusicConjectures.Paths.OneColumn

/-!
# Two steps in one class modulo a third

Four steps `s`, `a`, `b` and `c`, where `b - c` is a multiple of `s`: the steps `b` and `c` are in
one *class* modulo `s`. The class of `b` has order `q`; the subgroup of `s` and `b` has `g` classes,
and that of `s` and `a` has `h`.

**`LiftedTours.isHamiltonDecomposableInto_of_two_in_class`**, and
`EightSteps.isHamiltonDecomposableInto_of_two_in_class` for a set of eight steps of a note clock:
the graph splits into four Hamilton cycles if `s` has order 3 or more and enough classes, and if
`2 a`, `2 b`, `a - b` and `a + b` are no multiples of `s`. Two cases are left out: `g` and `h` are
both even, which does not occur on a note clock, and `q = 4` unless `g` and `h` are both odd.
Example: the steps 99, 2, 9 and 108 on 396 notes, with 99 as `s`: 9 rows of 11 places, one circle of
`a`, and a shift by two places.

This puts together, and completes, what is done for

* one row, `g = 1` (`DoubledClass.lean`),
* 5 circles of `a` or more (`DoubledSheet.lean`),
* 2, 3 or 4 circles, or one circle where `g a` is `b` or `2 b`, up to the sign and a multiple of
  `s` (`JoinedSheetFew.lean`),
* one circle in the other cases, for `q ≥ 8` (`OneColumn.lean`),
* and rows of 3, 4, 5 or 7 places (`DoubledRows.lean`).
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- Turning `b` and `c` round does not change the graph. -/
theorem circulantGraph_neg_two (s a b c : A) :
    circulantGraph {s, a, -b, -c} = circulantGraph {s, a, b, c} := by
  ext x y
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have e : ∀ z, x - y = -z ↔ y - x = z := fun z => by rw [← neg_sub, neg_inj]
  have e' : ∀ z, y - x = -z ↔ x - y = z := fun z => by rw [← neg_sub, neg_inj]
  rw [e, e, e', e']
  tauto

theorem closure_pair_neg (s b : A) : AddSubgroup.closure {s, -b} = AddSubgroup.closure {s, b} := by
  have h : ∀ x : A, AddSubgroup.closure {s, -x} ≤ AddSubgroup.closure {s, x} := fun x => by
    rw [AddSubgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨AddSubgroup.subset_closure (by simp), neg_mem (AddSubgroup.subset_closure (by simp))⟩
  refine le_antisymm (h b) ?_
  have := h (-b)
  rwa [neg_neg] at this

/-- The number of classes is that of the rows times that of the places in one. -/
theorem index_eq_mul [Finite A] : (AddSubgroup.zmultiples s).index =
    (AddSubgroup.closure {s, b}).index * addOrderOf (cls s b) := by
  have e : AddSubgroup.closure {s, b} =
      (AddSubgroup.zmultiples (cls s b)).comap (QuotientAddGroup.mk' _) := by
    ext x
    rw [AddSubgroup.mem_closure_pair, AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨l, k, rfl⟩
      refine ⟨k, cls_eq.2 ⟨l, ?_⟩⟩
      abel
    · rintro ⟨k, h⟩
      obtain ⟨l, h⟩ := cls_eq.1 (show cls s (k • b) = cls s x from h)
      exact ⟨l, k, by rw [h]; abel⟩
  rw [e, AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective _), mul_comm,
    ← Nat.card_zmultiples, AddSubgroup.card_mul_index]
  rfl

/-- An inverse of `t` modulo `q`, up to the sign, that is neither small nor near `q / 2`. -/
theorem exists_inverse {t q : ℕ} (co : Nat.gcd t q = 1) (t3 : 3 ≤ t) (half : 2 * t ≤ q)
    (q8 : 8 ≤ q) : ∃ T : ℕ, T.Coprime q ∧ 2 ≤ T ∧ 2 * T + 2 ≤ q ∧
      ((q : ℤ) ∣ T * t - 1 ∨ (q : ℤ) ∣ T * t + 1) := by
  have q0 : (0 : ℤ) < q := by omega
  obtain ⟨T, hT, d⟩ : ∃ T : ℕ, T < q ∧ (q : ℤ) ∣ T * t - 1 := by
    refine ⟨(Nat.gcdA t q % q).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos (Nat.gcdA t q) q0
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ q0.ne')]
      have b := Nat.gcd_eq_gcd_ab t q
      rw [co] at b
      push_cast at b
      have e := Int.emod_add_mul_ediv (Nat.gcdA t q) q
      exact ⟨-Nat.gcdB t q - Nat.gcdA t q / q * t, by linear_combination -b + (t : ℤ) * e⟩
  have small : ∀ x : ℤ, (q : ℤ) ∣ x → -q < x → x < q → x = 0 := fun x h h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)
  have cop : ∀ T : ℕ, ((q : ℤ) ∣ T * t - 1 ∨ (q : ℤ) ∣ T * t + 1) → T.Coprime q := by
    rintro T (⟨m, h⟩ | ⟨m, h⟩) <;> rw [← Nat.isCoprime_iff_coprime]
    · exact ⟨t, -m, by linear_combination h⟩
    · exact ⟨-t, m, by linear_combination -h⟩
  have n0 : T ≠ 0 := by
    rintro rfl
    have := small _ d (by push_cast; omega) (by push_cast; omega)
    push_cast at this; omega
  have n1 : T ≠ 1 := by
    rintro rfl
    have := small _ d (by push_cast; omega) (by push_cast; omega)
    push_cast at this; omega
  have n2 : T + 1 ≠ q := fun h => by
    have h' : (T : ℤ) = q - 1 := by omega
    have : (q : ℤ) ∣ t + 1 := by
      have := dvd_sub (dvd_mul_right (q : ℤ) t) d
      rw [h'] at this
      convert this using 1; ring
    have := small _ this (by omega) (by omega)
    omega
  have n3 : 2 * T ≠ q := fun h => by
    obtain ⟨m, hm⟩ := d
    have : (T : ℤ) ∣ 1 := ⟨t - 2 * m, by rw [← h] at hm; push_cast at hm; linear_combination -hm⟩
    have := Int.le_of_dvd one_pos this
    omega
  have n4 : 2 * T + 1 ≠ q := fun h => by
    have h' : (2 * T : ℤ) = q - 1 := by omega
    have : (q : ℤ) ∣ t + 2 := by
      have := dvd_sub (dvd_mul_right (q : ℤ) t) (d.mul_left 2)
      convert this using 1
      linear_combination (t : ℤ) * h'
    have := small _ this (by omega) (by omega)
    omega
  have n5 : 2 * T ≠ q + 1 := fun h => by
    have h' : (2 * T : ℤ) = q + 1 := by omega
    have : (q : ℤ) ∣ t - 2 := by
      have := dvd_sub (d.mul_left 2) (dvd_mul_right (q : ℤ) t)
      convert this using 1
      linear_combination -(t : ℤ) * h'
    have := small _ this (by omega) (by omega)
    omega
  rcases Nat.lt_or_ge q (2 * T) with h | h
  · have d' : (q : ℤ) ∣ ((q - T : ℕ) : ℤ) * t + 1 := by
      have := dvd_sub (dvd_mul_right (q : ℤ) t) d
      rw [Nat.cast_sub (by omega)]
      convert this using 1; ring
    exact ⟨q - T, cop _ (.inr d'), by omega, by omega, .inr d'⟩
  · exact ⟨T, cop _ (.inl d), by omega, by omega, .inl d⟩

/-- The theorem when the shift is at most half of a row. -/
theorem isHamiltonDecomposableInto_of_shift [Finite A] (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (large : 13 ≤ (AddSubgroup.zmultiples s).index)
    (small : (AddSubgroup.zmultiples s).index ∉ [14, 15, 25])
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (g2 : 2 ≤ (AddSubgroup.closure {s, b}).index)
    (odd : Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index)
    (four' : addOrderOf (cls s b) ≠ 4 ∨
      Odd (AddSubgroup.closure {s, b}).index ∧ Odd (AddSubgroup.closure {s, a}).index)
    {t : ℕ} (half : 2 * t ≤ addOrderOf (cls s b))
    (wrap : (AddSubgroup.closure {s, b}).index • a - (t : ℤ) • b ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at small
  rcases Nat.lt_or_ge (AddSubgroup.closure {s, a}).index 5 with h5 | h5
  swap
  · exact isHamiltonDecomposableInto_of_sheet three index gen a2 b2 ab ab' bc ne g2 (.inl h5) odd
  have q3 := EightSteps.three_le_addOrderOf_cls b2
  have : NeZero (addOrderOf (cls s b)) := ⟨by omega⟩
  have hh := index_eq_gcd gen wrap
  have hg := EightSteps.zsmul_mem_closure_pair_iff gen
  have hb := EightSteps.zsmul_mem_zmultiples_iff (s := s) (b := b)
  have mul := index_eq_mul (s := s) (b := b)
  have top : (AddSubgroup.closure {s, a}).index = 1 → AddSubgroup.closure {s, a} = ⊤ :=
    AddSubgroup.index_eq_one.1
  have t0 : t ≠ 0 ∨ addOrderOf (cls s b) < 5 := by
    refine or_iff_not_imp_left.2 fun h => ?_
    rw [not_not] at h
    rw [h, Nat.gcd_zero_left] at hh
    omega
  obtain ⟨row, col, S⟩ := exists_rowSheet (by omega) gen bc hg hb wrap
  -- short rows
  have short : ∀ u n : ℤ, 3 ≤ (AddSubgroup.closure {s, b}).index → 0 ≤ u →
      u ≤ (AddSubgroup.closure {s, b}).index → n = (AddSubgroup.closure {s, b}).index - 2 * u →
      (addOrderOf (cls s b) : ℤ) ∣ n - t → Int.gcd n ((addOrderOf (cls s b) : ℤ) - 2) = 1 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
    intro u n g3 u0 ug hn hd co
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le u0
    refine isHamiltonDecomposableInto_of_doubled_rows (u := u) three index gen bc ne g3 q3 hg hb
      (by omega) ?_ (by rwa [← hn, Int.isCoprime_iff_gcd_eq_one])
    have := sub_mem wrap ((hb _).2 hd)
    rw [← hn]
    convert this using 1
    rw [sub_smul]; abel
  have hq : (AddSubgroup.closure {s, a}).index ∣ addOrderOf (cls s b) :=
    hh ▸ Nat.gcd_dvd_right _ _
  have ht : (AddSubgroup.closure {s, a}).index ∣ t := hh ▸ Nat.gcd_dvd_left _ _
  -- one circle, and a shift by three places or more
  have long : (AddSubgroup.closure {s, a}).index = 1 → 3 ≤ t → 8 ≤ addOrderOf (cls s b) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
    intro h1 t3 q8
    obtain ⟨T, co, T2, Tq, d⟩ := exists_inverse (hh.symm.trans h1) t3 half q8
    have w := zsmul_mem wrap T
    rcases d with d | d
    · refine isHamiltonDecomposableInto_of_one_column three index (top h1) mul bc ne ?_ co g2 q8
        (.inl T2) Tq
      have := neg_mem (add_mem w ((hb _).2 d))
      convert this using 1
      rw [sub_smul, smul_sub, smul_smul, one_smul, ← natCast_zsmul, ← natCast_zsmul, smul_smul]
      push_cast
      rw [mul_comm (T : ℤ) ((AddSubgroup.closure {s, b}).index : ℤ)]
      abel
    · rw [← circulantGraph_neg_two]
      refine isHamiltonDecomposableInto_of_one_column three index (top h1) mul
        (by rw [neg_sub_neg, ← neg_sub]; exact neg_mem bc) (fun h => ne (neg_injective h)) ?_ co g2
        q8 (.inl T2) Tq
      have := sub_mem (neg_mem w) ((hb _).2 d)
      convert this using 1
      rw [add_smul, smul_sub, smul_smul, one_smul, ← natCast_zsmul, ← natCast_zsmul, smul_smul]
      push_cast
      rw [mul_comm (T : ℤ) ((AddSubgroup.closure {s, b}).index : ℤ)]
      abel
  rw [Nat.odd_iff, Nat.odd_iff] at odd four'
  generalize (AddSubgroup.closure {s, b}).index = g at *
  generalize (AddSubgroup.closure {s, a}).index = h at *
  generalize addOrderOf (cls s b) = q at *
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q) with rfl | rfl | rfl | q6
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one g with
      e | e
    · exact short (g / 2) 0 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact short ((g - 3) / 2) 3 (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
    · exact short ((g + 2) / 2) (-2) (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
    · exact short ((g - 1) / 2) 1 (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
  · obtain ⟨og, oh⟩ := four'.resolve_left (by simp)
    have : t = 1 := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
      · simp at hh; omega
      · rfl
      · simp at hh; omega
    subst this
    exact short ((g - 1) / 2) 1 (by omega) (by omega) (by omega) (by omega) (by decide)
      (by decide)
  · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one g with
      e | e
    · exact short ((g + 4) / 2) (-4) (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
    · exact short ((g - 1) / 2) 1 (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
    · exact short ((g - 2) / 2) 2 (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
    · exact short ((g - 7) / 2) 7 (by omega) (by omega) (by omega) (by omega) (by decide)
        (by decide)
  have t0 := t0.resolve_right (by omega)
  have go := fun {P Q} =>
    S.isHamiltonDecomposableInto (P := P) (Q := Q) three index a2 b2 ab ab' bc ne
  have h0 : 0 < h := Nat.pos_of_dvd_of_pos hq (by omega)
  rcases (by omega : (h = 2 ∨ h = 4) ∨ (h = 3 ∨ h = 1 ∧ t = 1) ∨ h = 1 ∧ t = 2 ∨ h = 1 ∧ 3 ≤ t) with
    h24 | h31 | ⟨rfl, rfl⟩ | ⟨rfl, t3⟩
  · -- two or four circles
    have og : g % 2 = 1 := by omega
    have tq : t + h ≤ q := by
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_sub_iff_left (by omega : t ≤ q) ht).2 hq)
      omega
    have q2 : q % 2 = 0 := by rcases h24 with rfl | rfl <;> omega
    have t2 : t % 2 = 0 := by rcases h24 with rfl | rfl <;> omega
    obtain ⟨A1, A2⟩ := RowSheet.evenCircles_apart (g := g) og (by omega) q6 q2 t2 (by omega)
    exact go A1 A2 (RowSheet.stack_joins g2 1 0 (by omega))
      (RowSheet.evenCircles_joins og (by omega) q6 t2 (by omega) (by omega))
      (RowSheet.evenCircles_joins_a og (by omega) q6 (by omega))
  · -- three circles, or a shift by one
    have hh' : Nat.gcd t q = 3 ∨ t = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    · obtain ⟨A1, A2⟩ := RowSheet.stacks_apart (g := g) (q := q) (t := t) (v := 0) (v' := 0)
        (W := 2) (w := 5) le_rfl le_rfl (by omega) (by omega) fun _ => rfl
      exact go A1 A2 (RowSheet.stack_joins g2 0 0 (by omega))
        (RowSheet.stack_joins g2 0 2 (by omega)) (RowSheet.even_joins_few e g2 (by omega) hh')
    · obtain ⟨A1, A2⟩ := RowSheet.stacks_apart (g := g) (q := q) (t := t) (v := 0) (v' := 0)
        (W := 3) (w := 6) (by omega) le_rfl (by omega) (by omega) fun _ => rfl
      exact go A1 A2 (RowSheet.stack_joins g2 0 0 (by omega))
        (RowSheet.stack_joins g2 0 3 (by omega)) (RowSheet.odd_joins_few e (by omega) q6 hh')
  · -- one circle, a shift by two
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    · rcases (by omega : g = 2 ∨ 4 ≤ g) with rfl | g4
      · obtain ⟨A1, A2⟩ := RowSheet.lastOne_apart (q := q) (by omega)
        exact go A1 A2 (RowSheet.stack_joins g2 1 0 (by omega)) (RowSheet.lastOne_joins (by omega))
          (RowSheet.lastOne_joins_a (by omega) hh.symm)
      · obtain ⟨A1, A2⟩ := RowSheet.skipped_apart (g := g) (q := q) e q6
        exact go A1 A2 (RowSheet.stack_joins g2 1 0 (by omega)) (RowSheet.skipped_joins e g4 q6)
          (RowSheet.skipped_joins_a e g4 (by omega) hh.symm)
    · obtain ⟨A1, A2⟩ := RowSheet.stacks_apart (g := g) (q := q) (t := 2) (v := 1) (v' := 1)
        (W := 2) (w := 5) le_rfl le_rfl (by omega) (by omega) fun _ => rfl
      exact go A1 A2 (RowSheet.stack_joins g2 1 0 (by omega))
        (RowSheet.stack_joins g2 1 2 (by omega)) (RowSheet.odd_joins_two e (by omega) (by omega)
          hh.symm)
  · rcases (by omega : q = 6 ∨ q = 7 ∨ 8 ≤ q) with rfl | rfl | q8
    · obtain rfl : t = 3 := by omega
      norm_num at hh
    · obtain rfl : t = 3 := by omega
      rcases Nat.mod_two_eq_zero_or_one g with e | e
      · exact short ((g + 4) / 2) (-4) (by omega) (by omega) (by omega) (by omega) (by decide)
          (by decide)
      · exact short ((g - 3) / 2) 3 (by omega) (by omega) (by omega) (by omega) (by decide)
          (by decide)
    · exact long rfl t3 q8

/-- **Two steps in one class modulo a third.** Four steps `s`, `a`, `b`, `c`: `s` has order 3 or
more and enough classes, not 14, 15 or 25 (rows of 5 or 7 places, too few for this proof), `s`, `a`
and `b` generate the group, `b - c` is a multiple of `s`, and
`2 a`, `2 b`, `a - b` and `a + b` are not. The numbers of classes of the subgroup of `s` and `b` and
of that of `s` and `a` are not both even, and both are odd if `b` has order 4 modulo `s`. The graph
splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_in_class [Finite A] (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (large : 13 ≤ (AddSubgroup.zmultiples s).index)
    (small : (AddSubgroup.zmultiples s).index ∉ [14, 15, 25])
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (odd : Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index)
    (four' : addOrderOf (cls s b) ≠ 4 ∨
      Odd (AddSubgroup.closure {s, b}).index ∧ Odd (AddSubgroup.closure {s, a}).index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have g0 : (AddSubgroup.closure {s, b}).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  rcases (by omega : (AddSubgroup.closure {s, b}).index = 1 ∨
    2 ≤ (AddSubgroup.closure {s, b}).index) with g1 | g2
  · exact isHamiltonDecomposableInto_of_doubled_class (by omega) index
      (AddSubgroup.index_eq_one.1 g1) a2 ab ab' bc ne
  have hb := EightSteps.zsmul_mem_zmultiples_iff (s := s) (b := b)
  obtain ⟨t, tq, wrap⟩ := exists_rowShift gen b2
  rcases Nat.lt_or_ge (addOrderOf (cls s b)) (2 * t) with h | h
  swap
  · exact isHamiltonDecomposableInto_of_shift three index large small gen a2 b2 ab ab' bc ne g2 odd
      four' h wrap
  have o : addOrderOf (cls s (-b)) = addOrderOf (cls s b) := addOrderOf_neg (cls s b)
  rw [← circulantGraph_neg_two]
  refine isHamiltonDecomposableInto_of_shift (t := addOrderOf (cls s b) - t) three index large
    small ?_ a2 (fun h => b2 ?_) (by rwa [sub_neg_eq_add]) (by rwa [← sub_eq_add_neg])
    (by rw [neg_sub_neg, ← neg_sub]; exact neg_mem bc) (fun h => ne (neg_injective h))
    (by rwa [closure_pair_neg]) (by rwa [closure_pair_neg]) (by rwa [closure_pair_neg, o])
    (by rw [o]; omega) ?_
  · rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
    · rw [SetLike.mem_coe, ← neg_mem_iff]
      exact AddSubgroup.subset_closure (by simp)
  · rw [← neg_add] at h
    exact neg_mem_iff.1 h
  · rw [closure_pair_neg, Nat.cast_sub tq.le]
    have := add_mem wrap ((hb _).2 dvd_rfl)
    convert this using 1
    rw [sub_smul, smul_neg, smul_neg]; abel

end LiftedTours

namespace EightSteps
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- **Eight neighbours on a note clock, two steps in one class modulo a third.** The conditions are
those of `LiftedTours.isHamiltonDecomposableInto_of_two_in_class`; on a note clock, the two numbers
of classes are never both even. -/
theorem isHamiltonDecomposableInto_of_two_in_class [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (large : 13 ≤ (AddSubgroup.zmultiples s).index)
    (small : (AddSubgroup.zmultiples s).index ∉ [14, 15, 25])
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (four' : addOrderOf (LiftedTours.cls s b) ≠ 4 ∨
      Odd (AddSubgroup.closure {s, b}).index ∧ Odd (AddSubgroup.closure {s, a}).index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega
  rw [circulantGraph_eq_of_doubled_class eight neg hs ha hb hc s2 a2 b2 ab ab' bc ne]
  refine LiftedTours.isHamiltonDecomposableInto_of_two_in_class three index large small gen a2 b2 ab
    ab' bc ne ?_ four'
  -- the two numbers of classes have no common divisor
  have cop := index_sup_eq_gcd (AddSubgroup.closure {s, b}) (AddSubgroup.closure {s, a})
  have top : AddSubgroup.closure {s, b} ⊔ AddSubgroup.closure {s, a} = ⊤ := by
    rw [← AddSubgroup.closure_union, eq_top_iff, ← gen]
    refine AddSubgroup.closure_mono ?_
    rintro x (rfl | rfl | rfl) <;> simp
  rw [top, AddSubgroup.index_top] at cop
  by_contra h
  rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at h
  have := Nat.dvd_gcd h.1.two_dvd h.2.two_dvd
  omega

end EightSteps
