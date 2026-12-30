module

public import MusicConjectures.Paths.EightNeighboursLargeClocks
public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.FewerTours

/-!
# Eight neighbours on a large note clock: what is left

A step `y` cuts the note clock into *classes*: two notes are in one class if their difference is a
multiple of `y`. If `y` has 88 classes or more, and the six other steps are in six different
classes, none of them the class of 0, the graph splits into four Hamilton cycles
(`EightSteps.isHamiltonDecomposableInto_of_many_classes` in `EightNeighbours.lean`). If every step
has 87 classes or fewer, a large note clock is settled (`EightNeighboursLargeClocks.lean`).

**`EightSteps.isHamiltonDecomposableInto_of_hasRoom`** adds one more kind, on any note clock. `y`
has `n` classes, and the six other steps generate a subgroup with `M` classes and 29 elements or
more. If `n` is at least 2 and at most `M - 3`, or `M - 1` when `M` is odd, the graph splits, unless
`n` is even and none of the six is twice a note (`EightSteps.HasRoom`). This rests on
`FewerTours.lean`, and on `OneJoins.lean` when `n` and `M` are odd. Example: the steps 4, 5, 10 and
15 on 180 notes. The multiples of 4 have 4 classes, and the subgroup of the others has 5.

So one kind of case is left:

**`EightSteps.isHamiltonDecomposableInto_or_forall_sharesClass`**: on a note clock of more than
36 785 340 notes, eight steps that generate it give four Hamilton cycles, or no step has room, some
step has 88 classes or more, and each such step *shares a class* (`EightSteps.SharesClass`): another
step is a multiple of it, or twice another step is, or the difference of two others.

`EightSteps.SharedClassStatement` is that case as a statement, for a given number of notes, and
`EightSteps.isHamiltonDecomposableInto_of_sharedClassStatement` gives all eight-neighbour graphs of
a large note clock from it. The statement is a hypothesis there, not a theorem. Parts of it are
proved: `TwinSteps.lean`, `HalfSteps.lean` and the files on few tours.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed.
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A]

/-- `y` **shares a class**: a step of `S` other than `y` and `-y` is a multiple of `y`, or twice
such a step is, or the difference of two of them that are neither equal nor opposite. -/
def SharesClass (S : Finset A) (y : A) : Prop :=
  ∃ x ∈ S, x ≠ y ∧ x ≠ -y ∧ (x ∈ AddSubgroup.zmultiples y ∨ x + x ∈ AddSubgroup.zmultiples y ∨
    ∃ x' ∈ S, x' ≠ y ∧ x' ≠ -y ∧ x' ≠ x ∧ x' ≠ -x ∧ x - x' ∈ AddSubgroup.zmultiples y)

/-- A step with 88 classes or more that shares none gives the four cycles. -/
theorem isHamiltonDecomposableInto_or_sharesClass [Finite A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (own : ∀ x ∈ S, x + x ≠ 0) {y : A} (hy : y ∈ S)
    (index : 88 ≤ (AddSubgroup.zmultiples y).index) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 ∨ SharesClass S y := by
  classical
  refine or_iff_not_imp_right.2 fun h => ?_
  have mem : ∀ x, x ∈ S \ {y, -y} ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x => by simp
  refine isHamiltonDecomposableInto_of_many_classes eight (fun h0 => own 0 h0 (add_zero 0)) neg gen
    hy (fun h' => own y hy (eq_neg_iff_add_eq_zero.1 h')) index (fun x hx h' => ?_)
    fun x hx x' hx' h' => ?_
  · obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    exact h ⟨x, h1, h2, h3, Or.inl h'⟩
  · obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    obtain ⟨g1, g2, g3⟩ := (mem x').1 hx'
    by_contra e
    by_cases e' : x' = -x
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inl (by rwa [e', sub_neg_eq_add] at h'))⟩
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inr ⟨x', g1, g2, g3, Ne.symm e, e', h'⟩)⟩

/-- On a note clock, a set of an even number of steps has no step that is its own opposite. -/
theorem add_self_ne_zero_of_cyclic [Finite A] [IsAddCyclic A] {S : Finset A} (even : Even S.card)
    (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) : ∀ x ∈ S, x + x ≠ 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro h hh h2
  have only : ∀ x ∈ S, x + x = 0 → x = h := by
    intro x hx x2
    by_contra e
    have h1 := IsAddCyclic.card_nsmul_eq_zero_le (α := A) (n := 2) two_pos
    have h3 : ({0, x, h} : Finset A) ⊆ Finset.univ.filter fun a => 2 • a = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hz with rfl | rfl | rfl
      exacts [smul_zero _, by rw [two_nsmul, x2], by rw [two_nsmul, h2]]
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem, Finset.card_pair e] at h4
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun k => zero (k ▸ hx), fun k => zero (k ▸ hh)⟩
  have nh : -h = h := neg_eq_iff_add_eq_zero.2 h2
  have sum : ∑ _x ∈ S.erase h, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => -x) (fun _ _ => by decide) (fun x hx _ e => by
      obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hx
      exact h1 (only x h3 (neg_eq_iff_add_eq_zero.1 e))) (fun x hx => by
      obtain ⟨h1, h3⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨fun e => h1 (by rw [← neg_neg x, e, nh]), neg x h3⟩)
      fun x _ => neg_neg x
  rw [Finset.sum_const, Finset.card_erase_of_mem hh, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff_even] at sum
  have := Finset.card_pos.2 ⟨h, hh⟩
  obtain ⟨a, ha⟩ := even
  obtain ⟨b, hb⟩ := sum
  omega

/-- `y` **has room**: it has `n ≥ 2` classes, and the subgroup of the six other steps has `M`, at
least `n + 3`, or at least `n + 1` if `M` is odd; the subgroup has 29 elements or more; and `n` is
odd, or one of the six is twice an element. -/
def HasRoom [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  (AddSubgroup.zmultiples y).index ≠ 1 ∧
    ((AddSubgroup.zmultiples y).index + 3 ≤
        (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∧
        (AddSubgroup.zmultiples y).index <
          (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index) ∧
    29 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ∧
      (Odd (AddSubgroup.zmultiples y).index ∨ ∃ x, x + x ∈ S \ {y, -y})

/-- **Eight neighbours on a note clock, one step makes fewer tours than the others have layers.**
A step that has room gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_hasRoom [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (room : HasRoom S y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨one, le, size, two⟩ := room
  have n0 : (AddSubgroup.zmultiples y).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have gen' := closure_insert_rest gen y
  rcases Nat.even_or_odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index with
    even | odd
  · -- the two numbers of classes have no common divisor
    have top : AddSubgroup.zmultiples y ⊔ AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) =
        ⊤ := by
      rw [eq_top_iff, ← gen', AddSubgroup.closure_le, Set.insert_subset_iff]
      exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y), fun t ht =>
        AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ht)⟩
    have cop := index_sup_eq_gcd (AddSubgroup.zmultiples y)
      (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
    rw [top, AddSubgroup.index_top] at cop
    have le := le.resolve_right fun h => Nat.not_even_iff_odd.2 h.1 even
    have oddn : Odd (AddSubgroup.zmultiples y).index := by
      by_contra h
      have := Nat.dvd_gcd (Nat.not_odd_iff_even.1 h).two_dvd even.two_dvd
      omega
    have n3 : 3 ≤ (AddSubgroup.zmultiples y).index := by
      obtain ⟨j, hj⟩ := oddn
      omega
    obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
      add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
    rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
    exact LayerStages.isHamiltonDecomposableInto_of_fewer_tours
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen' size (Or.inl ⟨oddn, n3, even, le⟩) cycles
  · rcases Nat.even_or_odd (AddSubgroup.zmultiples y).index with evenn | oddn
    · obtain ⟨x, hx⟩ := two.resolve_left (Nat.not_odd_iff_even.2 evenn)
      rcases Nat.lt_or_ge (AddSubgroup.zmultiples y).index 4 with h | n4
      · have n2 : (AddSubgroup.zmultiples y).index = 2 := by
          obtain ⟨j, hj⟩ := evenn
          omega
        exact isHamiltonDecomposableInto_of_index_le eight zero neg gen hy one odd (by omega)
          (Or.inr ⟨_, hx, AddSubgroup.add_self_mem_of_index_two n2 x⟩) (Or.inl (by omega))
      · obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
          add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy
            (eq_neg_iff_add_eq_zero.1 h)
        rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
        exact LayerStages.isHamiltonDecomposableInto_of_fewer_tours
          (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen' size
          (Or.inr ⟨evenn, n4, odd, by omega, x, Finset.mem_coe.2 hx⟩) cycles
    · exact isHamiltonDecomposableInto_of_index_le eight zero neg gen hy one odd (by omega)
        (Or.inl oddn) (Or.inl (by omega))

/-- **What is left on large note clocks.** The group is cyclic, with more than 36 785 340 elements,
and the eight steps generate it. Then the graph splits into four Hamilton cycles, or no step has
room, one of the steps has 88 classes or more, and each such step shares a class. -/
theorem isHamiltonDecomposableInto_or_forall_sharesClass [Finite A] [IsAddCyclic A]
    [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (large : 36785340 < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 ∨
      (∀ y ∈ S, ¬ HasRoom S y) ∧ (∃ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index) ∧
        ∀ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index → SharesClass S y := by
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  refine or_iff_not_imp_left.2 fun h => ⟨fun y hy room => h
    (isHamiltonDecomposableInto_of_hasRoom eight zero neg gen hy room), ?_, fun y hy index =>
    (isHamiltonDecomposableInto_or_sharesClass eight neg gen own hy index).resolve_left h⟩
  by_contra hh
  push Not at hh
  exact h (isHamiltonDecomposableInto_of_large_cyclic eight neg gen (t := 87)
    (fun u hu => Nat.le_of_lt_succ (hh u hu)) (by omega))

/-- **The statement that is left**, on a note clock of `n` notes: no step has room, some step has 88
classes or more, and each such step shares a class. -/
def SharedClassStatement (n : ℕ) : Prop :=
  ∀ S : Finset (ZMod n), S.card = 8 → 0 ∉ S → (∀ x ∈ S, -x ∈ S) →
    AddSubgroup.closure (S : Set (ZMod n)) = ⊤ →
    (∀ y ∈ S, ¬ HasRoom S y) → (∃ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index) →
    (∀ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index → SharesClass S y) →
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4

/-- **Eight neighbours on large note clocks, reduced** to steps that share a class. -/
theorem isHamiltonDecomposableInto_of_sharedClassStatement {n : ℕ} (large : 36785340 < n)
    (H : SharedClassStatement n) {S : Finset (ZMod n)} (eight : S.card = 8) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 := by
  have : NeZero n := ⟨by omega⟩
  rcases isHamiltonDecomposableInto_or_forall_sharesClass eight zero neg gen
    (by rwa [Nat.card_zmod]) with h | ⟨h0, h1, h2⟩
  exacts [h, H S eight zero neg gen h0 h1 h2]

end EightSteps
