module

public import MusicConjectures.Paths.JoinedSheetEven
public import MusicConjectures.Paths.DoubledRows

/-!
# Two steps in one class modulo a third, when the fourth makes five circles or more

Four steps `s`, `a`, `b` and `c`. Two elements are in one *class* if they differ by a multiple of
`s`. Here `b - c` is a multiple of `s`. The classes make `g` rows along `b`, where `g` is the number
of classes of the subgroup of `s` and `b`, and `h` circles along `a`, where `h` is that of the
subgroup of `s` and `a`.

**`LiftedTours.isHamiltonDecomposableInto_of_sheet`**, and
`EightSteps.isHamiltonDecomposableInto_of_doubled_sheet` for a set of eight steps: the graph splits
into four Hamilton cycles if `s` has order 3 or more and enough classes, if `2 a`, `2 b`,
`a - b` and `a + b` are no multiples of `s`, if `g` is 2 or more and `h` is 5 or more, or 3 or more
when `g` is 2, and if `g` and `h` are not both even. On a note clock they never are, as `s`, `a` and
`b` generate it. There is no condition on how the rows close up, unlike in `DoubledRows.lean`,
`DoubledColumns.lean` and `OneColumn.lean`, which also reach smaller `h`. Example: the steps 90, 5,
6 and 96 on 360 notes, with 90 as `s`: `g = 6` and `h = 5`.

The proof takes the rows of `b`, those of `c` and the circles of `a`, and joins each kind into one
piece by squares (`JoinedSheet.lean`, `JoinedSheetOdd.lean`, `JoinedSheetEven.lean`).
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- The two numbers of a sheet: with `g` rows of `q` places, and a shift of `t` places, the number
of classes of the subgroup of `s` and `a` is the greatest common divisor of `t` and `q`. -/
theorem index_eq_gcd [Finite A] (gen : AddSubgroup.closure {s, a, b} = ⊤) {t : ℕ}
    (wrap : (AddSubgroup.closure {s, b}).index • a - (t : ℤ) • b ∈ AddSubgroup.zmultiples s) :
    (AddSubgroup.closure {s, a}).index = Nat.gcd t (addOrderOf (cls s b)) := by
  have hg := EightSteps.zsmul_mem_closure_pair_iff gen
  have hh := EightSteps.zsmul_mem_closure_pair_iff (s := s) (a := b) (b := a)
    (by rw [Set.pair_comm]; exact gen)
  have hq := EightSteps.zsmul_mem_zmultiples_iff (s := s) (b := b)
  have sa : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, a} := by
    rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
  have aa : a ∈ AddSubgroup.closure {s, a} := AddSubgroup.subset_closure (by simp)
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Int.natCast_dvd_natCast.1 ((hh _).1 ?_))
      (Int.natCast_dvd_natCast.1 ((hh _).1 (sa ((hq _).2 dvd_rfl))))
    have := sub_mem (nsmul_mem aa (AddSubgroup.closure {s, b}).index) (sa wrap)
    rwa [sub_sub_cancel] at this
  · obtain ⟨l, m, h⟩ := AddSubgroup.mem_closure_pair.1 ((hh _).2 dvd_rfl)
    have h1 : m • a ∈ AddSubgroup.closure {s, b} := by
      rw [← add_sub_cancel_left (l • s) (m • a), h]
      exact sub_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
        (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
    obtain ⟨m', hm⟩ := (hg _).1 h1
    have h2 := (hq (((AddSubgroup.closure {s, a}).index : ℤ) - m' * t)).1 (by
      have := add_mem (zsmul_mem (AddSubgroup.mem_zmultiples s) l) (zsmul_mem wrap m')
      convert this using 1
      rw [sub_smul, ← h, hm, ← natCast_zsmul]; module)
    have d1 : ((Nat.gcd t (addOrderOf (cls s b)) : ℕ) : ℤ) ∣ t :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have d2 := (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right t (addOrderOf (cls s b)))).trans h2
    have := dvd_add d2 (d1.mul_left m')
    rw [sub_add_cancel] at this
    exact Int.natCast_dvd_natCast.1 this

/-- The rows close up with a shift of `t` places, less than the length of a row. -/
theorem exists_rowShift [Finite A] (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) : ∃ t : ℕ, t < addOrderOf (cls s b) ∧
      (AddSubgroup.closure {s, b}).index • a - (t : ℤ) • b ∈ AddSubgroup.zmultiples s := by
  have q3 := EightSteps.three_le_addOrderOf_cls b2
  have h := (EightSteps.zsmul_mem_closure_pair_iff gen _).2 (dvd_refl _)
  obtain ⟨l, n, h⟩ := AddSubgroup.mem_closure_pair.1 h
  have q0 : (0 : ℤ) < addOrderOf (cls s b) := by omega
  have n0 := Int.emod_nonneg n q0.ne'
  have n1 := Int.emod_lt_of_pos n q0
  refine ⟨(n % addOrderOf (cls s b)).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg n0]
  have := add_mem (zsmul_mem (AddSubgroup.mem_zmultiples s) l)
    ((EightSteps.zsmul_mem_zmultiples_iff (s := s) (b := b) _).2
      (dvd_mul_right _ (n / addOrderOf (cls s b))))
  convert this using 1
  rw [← natCast_zsmul, ← h, ← sub_eq_iff_eq_add'.2 (Int.emod_add_mul_ediv n _).symm, sub_smul]
  abel

/-- **Two steps in one class modulo a third, on a sheet.** Four steps `s`, `a`, `b`, `c`: `s` has
order 3 or more and enough classes, `s`, `a` and `b` generate the group, `b - c` is a multiple
of `s`, and `2 a`, `2 b`, `a - b` and `a + b` are not. The subgroup of `s` and `b` has `g ≥ 2`
classes, and that of `s` and `a` has 5 or more, or 3 or more if `g = 2`; the two numbers are not
both even. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_sheet [Finite A] (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (g2 : 2 ≤ (AddSubgroup.closure {s, b}).index)
    (h5 : 5 ≤ (AddSubgroup.closure {s, a}).index ∨
      (AddSubgroup.closure {s, b}).index = 2 ∧ 3 ≤ (AddSubgroup.closure {s, a}).index)
    (odd : Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have q3 := EightSteps.three_le_addOrderOf_cls b2
  have : NeZero (addOrderOf (cls s b)) := ⟨by omega⟩
  obtain ⟨t, tq, wrap⟩ := exists_rowShift gen b2
  have hh := index_eq_gcd gen wrap
  have t0 : (AddSubgroup.closure {s, b}).index = 2 → t ≠ 0 := by
    rintro h rfl
    rw [h, two_nsmul, Nat.cast_zero, zero_smul, sub_zero] at wrap
    exact a2 wrap
  obtain ⟨row, col, S⟩ := exists_rowSheet (by omega) gen bc
    (EightSteps.zsmul_mem_closure_pair_iff gen) EightSteps.zsmul_mem_zmultiples_iff wrap
  generalize (AddSubgroup.closure {s, b}).index = g at *
  generalize (AddSubgroup.closure {s, a}).index = h at *
  generalize addOrderOf (cls s b) = q at *
  have hq : h ∣ q := hh ▸ Nat.gcd_dvd_right _ _
  have ht : h ∣ t := hh ▸ Nat.gcd_dvd_left _ _
  have room : t + h ≤ q := by
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_sub_iff_left tq.le ht).2 hq)
    omega
  rw [Nat.odd_iff, Nat.odd_iff] at odd
  rcases Nat.mod_two_eq_zero_or_one g with even | og
  · have oh := odd.resolve_left (by omega)
    rcases (by omega : g = 2 ∨ 4 ≤ g) with rfl | g4
    · obtain ⟨A1, A2⟩ := RowSheet.two_apart (h := h) (t := t) oh hq ht (by omega)
      exact S.isHamiltonDecomposableInto three index a2 b2 ab ab' bc ne A1 A2
        (RowSheet.two_joins_b (by omega) room)
        (RowSheet.two_joins_c (by omega) oh (Nat.le_of_dvd (by have := t0 rfl; omega) ht) room)
        (RowSheet.two_joins_a (by omega) oh hh)
    · obtain ⟨i, rfl⟩ : ∃ i, g = i + 4 := ⟨g - 4, by omega⟩
      have h5 : 5 ≤ h := by omega
      have even : i % 2 = 0 := by omega
      obtain ⟨A1, A2⟩ := RowSheet.even_apart (h := h) (t := t) even h5 hq ht (by omega)
      exact S.isHamiltonDecomposableInto three index a2 b2 ab ab' bc ne A1 A2
        (RowSheet.even_joins_b even h5 room) (RowSheet.even_joins_c even h5 oh room)
        (RowSheet.even_joins_a even h5 oh hh)
  · have h5 : 5 ≤ h := by omega
    obtain ⟨A1, A2⟩ := RowSheet.odd_apart (g := g) (h := h) (t := t) (by omega) og h5 hq ht
      (by omega)
    exact S.isHamiltonDecomposableInto three index a2 b2 ab ab' bc ne A1 A2
      (RowSheet.odd_joins_b (by omega) h5 room) (RowSheet.odd_joins_c (by omega) og h5 room)
      (RowSheet.odd_joins_a (by omega) og h5 hh)

end LiftedTours

namespace EightSteps
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- **Eight neighbours, two steps in one class modulo a third, on a sheet.** The conditions are
those of `LiftedTours.isHamiltonDecomposableInto_of_sheet`. -/
theorem isHamiltonDecomposableInto_of_doubled_sheet [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (ab : a - b ∉ AddSubgroup.zmultiples s)
    (ab' : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (g2 : 2 ≤ (AddSubgroup.closure {s, b}).index)
    (h5 : 5 ≤ (AddSubgroup.closure {s, a}).index ∨
      (AddSubgroup.closure {s, b}).index = 2 ∧ 3 ≤ (AddSubgroup.closure {s, a}).index)
    (odd : Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega
  rw [circulantGraph_eq_of_doubled_class eight neg hs ha hb hc s2 a2 b2 ab ab' bc ne]
  exact LiftedTours.isHamiltonDecomposableInto_of_sheet three index gen a2 b2 ab ab' bc ne g2 h5 odd

end EightSteps
