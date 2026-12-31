module

public import MusicConjectures.Paths.EightNeighboursLargeClocks
public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.EightNeighboursSmallLayers
public import MusicConjectures.Paths.FewerTours
public import MusicConjectures.Paths.FewToursEvenLayers
public import MusicConjectures.Paths.TwoStepsUp
public import MusicConjectures.Paths.OneEvenStep
public import MusicConjectures.Paths.RoundsThenZigzag
public import MusicConjectures.Paths.TwoZigzags
public import MusicConjectures.Paths.LeafTour
public import MusicConjectures.Paths.ShortLayersWrap
public import MusicConjectures.Paths.ZigzagTours
public import MusicConjectures.Paths.FillingStep
public import MusicConjectures.Paths.StepInside
public import MusicConjectures.Paths.TwoInOneClass

/-!
# Eight neighbours on a note clock: steps that share a class

A step `y` cuts the note clock into *classes*: two notes are in one class if their difference is a
multiple of `y`. If `y` has enough classes, and the six other steps are in six different
classes, none of them the class of 0, the graph splits into four Hamilton cycles
(`EightSteps.isHamiltonDecomposableInto_of_many_classes` in `EightNeighbours.lean`). If every step
has 53 classes or fewer, a large note clock is settled (`EightNeighboursLargeClocks.lean`). Here are
the other kinds.

**`EightSteps.isHamiltonDecomposableInto_of_hasRoom`** adds one more kind, on any note clock. `y`
has `n` classes, and the six other steps generate a subgroup with `M` classes and 29 elements or
more. If `n` is at least 2 and at most `M - 3`, or `M - 1` when `M` is odd, or if `n` is at least 14
and `n + 27` at most `3 M`, the graph splits, unless `n` is even and none of the six is twice a note
(`EightSteps.HasRoom`). This rests on `FewerTours.lean`, on `OneJoins.lean` when `n` and `M` are
odd, and on `SharedGaps.lean` for the last condition. Example: the steps 4, 5, 10 and 15 on 180
notes. The multiples of 4 have 4 classes, and the subgroup of the others has 5.

**`EightSteps.isHamiltonDecomposableInto_of_goUpTogether`** is for two steps `x` and `x'` whose
difference is in the subgroup `K` of the four others. If they have `n` and `n'` classes, 2 or more
each, and `K` has 29 elements or more, and at least `n + n' + 7` classes or half of `n + n' + 27`,
the graph splits, unless `n` or `n'` is even and none of the four is twice a note
(`EightSteps.GoUpTogether`). This is `TwoStepsUp.lean`. Example: the steps 13, 429, 32 and 64 on
2080 notes, with 13, 13 and 32 classes.

**`EightSteps.isHamiltonDecomposableInto_of_oneFills`** is for a step `y` with an even number `n` of
classes, where one step `b` alone generates the subgroup of the six others, and the four that are
left generate it too. If this subgroup has more than `n` classes, and 29 elements or more, the graph
splits (`EightSteps.OneFills`). This is `OneEvenStep.lean`. Example: the steps 2, 3, 9 and 15 on 210
notes, with 2 and 3 classes.

**`EightSteps.isHamiltonDecomposableInto_of_fillsLongLayers`** is for the same two steps when the
subgroup has fewer classes, even two only: `y` has `n` classes, 3 or more, even or odd, and the
subgroup has `5 n` elements or more, and `3 n + 26` or more unless it has two classes
(`EightSteps.FillsLongLayers`). This is `FillingStep.lean`. Example: the steps 2, 4, 6 and 9 on 108
notes; 9 has 9 classes, and 2 generates alone the subgroup of the others, with 2 classes.

**`EightSteps.isHamiltonDecomposableInto_of_longLayers`** is for a step `y` with more classes than
the subgroup of the others has: that subgroup may have 5 classes only, 4 if it is an even number, or
3 if both numbers are odd. It must have about `6 n` elements or more, where `n` is the number of
classes of `y`, and if `n` is even, one of the six other steps must be twice a note
(`EightSteps.LongLayers`). This is `ZigzagTours.lean`. Example: the steps 3, 5, 9 and 12 on 150
notes; the step 5 has 5 classes, and the subgroup of the others has 3.

**`EightSteps.isHamiltonDecomposableInto_of_fewToursEvenLayers`** is the same for a step `y` with 5
classes or more, an odd number, when the others leave an even number of classes, 4 or more, if at
most one of the others is a multiple of `y`; their subgroup must have more than 40 elements
(`EightSteps.FewToursEvenLayers`). This is `FewToursEvenLayers.lean`. Example: the steps 9, 30, 20
and 140 on 1800 notes; the step 9 has 9 classes, and the subgroup of the others has 10.

**`EightSteps.isHamiltonDecomposableInto_of_hasMultiple`** is for a step `s` with another step among
its multiples. If the multiples of `s` are `u` times as many as those of the other step, the number
of classes modulo `s` must be at least the order of `s` plus `4 u - 2`. Two steps `r` and `t`,
neither equal nor opposite, must be such that `2 r` and `2 t` are no multiples of `s`
(`EightSteps.HasMultiple`). This is `StepInside.lean`. Example: the steps 48, 240, 3 and 8 on 1200
notes.

**`EightSteps.isHamiltonDecomposableInto_of_hasDoubledClass`** is for a step `s` with enough
classes and two other steps `b` and `c` whose difference is a multiple of `s`. The steps `s` and `b`
must generate the note clock, and the fourth step `a` must be such that `2 a`, `a - b` and `a + b`
are no multiples of `s` (`EightSteps.HasDoubledClass`). This is `DoubledClass.lean`. Example: the
steps 100, 3, 1 and 101 on 400 notes, with 100 as `s`.

**`EightSteps.isHamiltonDecomposableInto_of_hasTwoInClass`** is for the same steps when `s` and `b`
need not generate the note clock. The step `s` must have order 3 or more and 13 classes or more,
enough for its order, and `2 a`, `2 b`, `a - b` and `a + b` must be no multiples of `s`. One case
is left out: `4 b` is a multiple of `s`, unless the subgroup of `s` and `b` and that of `s` and `a`
both have an odd number of classes (`EightSteps.HasTwoInClass`). This is `TwoInOneClass.lean`,
which puts together `DoubledClass.lean`, `DoubledRows.lean`, `OneColumn.lean`, `DoubledSheet.lean`
and `JoinedSheetFew.lean`. Example: the steps 99, 2, 9 and 108 on 396 notes, with 99 as `s`.

**`EightSteps.isHamiltonDecomposableInto_of_smallLayers`** is for a step `y` such that the six
others generate a subgroup of 28 elements or fewer, with `m ≥ 2` classes. If `y` has `3 m - 2`
classes or fewer, the graph splits (`EightSteps.SmallLayers`). This is
`EightNeighboursSmallLayers.lean`. Example: the steps 21, 40, 80 and 120 on 840 notes, with 21 as
`y`: the others generate 21 notes.

**`EightSteps.isHamiltonDecomposableInto_of_rounds`** is for a step with more tours than three
cycles can join, and layers too short for one cycle to join them all: the three join a part, and one
joins the others. This is `RoundsThenZigzag.lean`. Example: the steps 37, 74, 111 and 85 on
15 725 notes.

**`EightSteps.isHamiltonDecomposableInto_of_shortLayers`** is for a step with 14 classes or a few
more, however short the layers are for so many tours: 5 layers or 6 are enough if they have 65
elements or more, and 11 to 13 if they have 29 or more (`EightSteps.ShortLayers`). No other step is
a multiple of this one. The others may share classes, if the step has classes enough: 25 always are
(`EightSteps.ManyForShared`). This is `FreshPath.lean`, `ShortLayers.lean` and `TwoZigzags.lean`.
Examples: the steps 33, 5, 10 and 15 on 495 notes, with 33 classes, and 5 for the subgroup of the
others; and the steps 22, 20, 90 and 5 on 330 notes, where 20 + 90 is a multiple of 22.

**`EightSteps.isHamiltonDecomposableInto_of_filledShortLayers`** is the same for a step with 15
classes or more, or 17 or more if the others leave an even number, when one of the others, `b`,
generates alone the subgroup of the others, and the two last together do
(`EightSteps.FilledShortLayers`). None of the six need be twice a note. Only the two last must be in
different classes, or the step has classes enough. This is `ShortLayersWrap.lean`. Examples: the
steps 46, 27, 81 and 135 on 4 968 notes, and the steps 40, 51, 629 and 731 on 2 040 notes, where 51
+ 629 and 731 - 51 are multiples of 40. If each of the three others generates alone their subgroup,
they may all be in one class (`EightSteps.isHamiltonDecomposableInto_of_three_fill`). Example: the
steps 52, 51, 2703 and 5355 on 10 608 notes.

**`EightSteps.isHamiltonDecomposableInto_of_leafTour`** is for a step with an even number `n` of
classes, when the others leave 3 classes, or a larger odd number, and generate `11 n` elements or
more, none of the others being a multiple of the step. If `n` is 10 or less, `n²` and `6 n + 17`
are enough. This is `LeafTour.lean`. Example: the steps 14, 21, 6 and 12 on 504 notes, with 14 as
the step.

Several of these conditions, with the theorems on few classes, on twin steps and on half steps, are
enough on every note clock of more than 1 440 notes: this is `LargeNoteClocks.lean`.
`EightSteps.SharesClass` is the word for a step that the first theorem does not reach.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed.
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph
open ColourSwitch (Steps)

variable {A : Type*} [AddCommGroup A]

/-- `y` **shares a class**: a step of `S` other than `y` and `-y` is a multiple of `y`, or twice
such a step is, or the difference of two of them that are neither equal nor opposite. -/
def SharesClass (S : Finset A) (y : A) : Prop :=
  ∃ x ∈ S, x ≠ y ∧ x ≠ -y ∧ (x ∈ AddSubgroup.zmultiples y ∨ x + x ∈ AddSubgroup.zmultiples y ∨
    ∃ x' ∈ S, x' ≠ y ∧ x' ≠ -y ∧ x' ≠ x ∧ x' ≠ -x ∧ x - x' ∈ AddSubgroup.zmultiples y)

/-- A step with enough classes that shares none gives the four cycles. -/
theorem isHamiltonDecomposableInto_or_sharesClass [Finite A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (own : ∀ x ∈ S, x + x ≠ 0) {y : A} (hy : y ∈ S)
    (index : LiftedTours.EnoughClasses (addOrderOf y) (AddSubgroup.zmultiples y).index) :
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
least `n + 3`, or at least `n + 1` if `M` is odd, or `n ≥ 14` and `3 M` is at least `n + 27`; the
subgroup has 29 elements or more; and `n` is odd, or one of the six is twice an element. -/
def HasRoom [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  (AddSubgroup.zmultiples y).index ≠ 1 ∧
    ((AddSubgroup.zmultiples y).index + 3 ≤
        (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∧
        (AddSubgroup.zmultiples y).index <
          (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      14 ≤ (AddSubgroup.zmultiples y).index ∧ (AddSubgroup.zmultiples y).index + 27 ≤
        3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index) ∧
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
  -- the two numbers of classes have no common divisor
  have cop := index_sup_eq_gcd (AddSubgroup.zmultiples y)
    (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  rw [AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union, Set.singleton_union, gen',
    AddSubgroup.index_top, ← AddSubgroup.zmultiples_eq_closure] at cop
  rw [← or_assoc] at le
  rcases le with le | ⟨n14, le⟩
  swap
  · obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
      add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
    rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
    refine LayerStages.isHamiltonDecomposableInto_of_shared_gaps
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen' size n14 le ?_ cycles
    refine or_iff_not_imp_left.2 fun h => ⟨?_, two.resolve_left h⟩
    by_contra h'
    have := Nat.dvd_gcd (Nat.not_odd_iff_even.1 h).two_dvd (Nat.not_odd_iff_even.1 h').two_dvd
    omega
  rcases Nat.even_or_odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index with
    even | odd
  · have le := le.resolve_right fun h => Nat.not_even_iff_odd.2 h.1 even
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

/-- One more step for two sets of steps that give the same graph. -/
theorem circulantGraph_insert_congr {T T' : Set A}
    (h : circulantGraph T = circulantGraph T') (x : A) :
    circulantGraph (insert x T) = circulantGraph (insert x T') := by
  ext v w
  have h : (circulantGraph T).Adj v w ↔ (circulantGraph T').Adj v w := by rw [h]
  rw [circulantGraph_adj, circulantGraph_adj] at h ⊢
  simp only [Set.mem_insert_iff]
  constructor
  · rintro ⟨h1, (h2 | h2) | h2 | h2⟩
    · exact ⟨h1, Or.inl (Or.inl h2)⟩
    · exact ⟨h1, (h.1 ⟨h1, Or.inl h2⟩).2.imp Or.inr Or.inr⟩
    · exact ⟨h1, Or.inr (Or.inl h2)⟩
    · exact ⟨h1, (h.1 ⟨h1, Or.inr h2⟩).2.imp Or.inr Or.inr⟩
  · rintro ⟨h1, (h2 | h2) | h2 | h2⟩
    · exact ⟨h1, Or.inl (Or.inl h2)⟩
    · exact ⟨h1, (h.2 ⟨h1, Or.inl h2⟩).2.imp Or.inr Or.inr⟩
    · exact ⟨h1, Or.inr (Or.inl h2)⟩
    · exact ⟨h1, (h.2 ⟨h1, Or.inr h2⟩).2.imp Or.inr Or.inr⟩

/-- The steps other than `x`, `x'` and their opposites: there are four, without 0, with the opposite
of each; `x` and `x'` with them give the same graph. -/
theorem rest_two [Finite A] [DecidableEq A] {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (own : ∀ x ∈ S, x + x ≠ 0) {x x' : A} (hx : x ∈ S) (hx' : x' ∈ S)
    (ne : x' ≠ x) (ne' : x' ≠ -x) :
    ((S \ {x, -x}) \ {x', -x'}).card = 2 * 2 ∧ 0 ∉ (S \ {x, -x}) \ {x', -x'} ∧
      (∀ t ∈ (S \ {x, -x}) \ {x', -x'}, -t ∈ (S \ {x, -x}) \ {x', -x'}) ∧
      circulantGraph (S : Set A) = circulantGraph
        (insert x (insert x' (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A))) := by
  obtain ⟨card₁, zero₁, neg₁, -⟩ := rest eight zero neg hx fun h =>
    own x hx (eq_neg_iff_add_eq_zero.1 h)
  have mem₁ : x' ∈ S \ {x, -x} := by simp [hx', ne, ne']
  have graph := circulantGraph_sdiff_pair zero₁ mem₁ (neg₁ _ mem₁)
  have card₂ : ((S \ {x, -x}) \ {x', -x'}).card = 2 * 2 := by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, mem₁, neg₁ _ mem₁]), card₁,
      Finset.card_pair fun h => own x' hx' (eq_neg_iff_add_eq_zero.1 h)]
  set L := (S \ {x, -x}) \ {x', -x'} with hL
  have zeroL : 0 ∉ L := fun h => zero₁ (Finset.mem_sdiff.1 h).1
  have negL : ∀ t ∈ L, -t ∈ L := fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    refine Finset.mem_sdiff.2 ⟨neg₁ t h1, fun h => h2 ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_inj] at h ⊢
    exact h.symm.imp id fun h => by rw [← h, neg_neg]
  refine ⟨card₂, zeroL, negL, ?_⟩
  rw [circulantGraph_sdiff_pair zero hx (neg x hx)]
  exact circulantGraph_insert_congr graph x

/-- `x` and the steps other than `x`, `x'` and their opposites generate the group, if `x' - x` is in
the subgroup of these other steps. -/
theorem closure_insert_rest_two [DecidableEq A] {S : Finset A}
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {x x' : A}
    (diff : x' - x ∈ AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)) :
    AddSubgroup.closure (insert x (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)) = ⊤ ∧
      AddSubgroup.closure (insert x' (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)) = ⊤ := by
  set L := (S \ {x, -x}) \ {x', -x'} with hL
  have hx₀ := AddSubgroup.subset_closure (Set.mem_insert x (L : Set A))
  have hx₁ : x' ∈ AddSubgroup.closure (insert x (L : Set A)) := by
    have := add_mem (AddSubgroup.closure_mono (Set.subset_insert x (L : Set A)) diff) hx₀
    rwa [sub_add_cancel] at this
  have genL : AddSubgroup.closure (insert x (L : Set A)) = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    intro t ht
    by_cases h : t = x ∨ t = -x ∨ t = x' ∨ t = -x'
    · rcases h with rfl | rfl | rfl | rfl
      exacts [hx₀, neg_mem hx₀, hx₁, neg_mem hx₁]
    · exact AddSubgroup.subset_closure (Or.inr (by simpa [hL, and_assoc, ht] using h))
  refine ⟨genL, ?_⟩
  rw [eq_top_iff, ← genL, AddSubgroup.closure_le, Set.insert_subset_iff]
  refine ⟨?_, fun t ht => AddSubgroup.subset_closure (Or.inr ht)⟩
  have := sub_mem (AddSubgroup.subset_closure (Set.mem_insert x' (L : Set A)))
    (AddSubgroup.closure_mono (Set.subset_insert x' (L : Set A)) diff)
  rwa [sub_sub_cancel] at this

/-- `x` and `x'` **go up together**: they are two steps, neither equal nor opposite, and their
difference is in the subgroup `K` that the four other steps generate. `x` has `n ≥ 2` classes and
`x'` has `n' ≥ 2`, and `K` has 29 elements or more, and at least `n + n' + 7` classes, or half of
`n + n' + 27`; and `n` and `n'` are odd, or one of the four is twice an element. -/
def GoUpTogether [DecidableEq A] (S : Finset A) (x x' : A) : Prop :=
  x' ≠ x ∧ x' ≠ -x ∧
    x' - x ∈ AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A) ∧
    (AddSubgroup.zmultiples x).index ≠ 1 ∧ (AddSubgroup.zmultiples x').index ≠ 1 ∧
    ((AddSubgroup.zmultiples x).index + (AddSubgroup.zmultiples x').index + 7 ≤
        (AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)).index ∨
      (AddSubgroup.zmultiples x).index + (AddSubgroup.zmultiples x').index + 27 ≤
        2 * (AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)).index) ∧
    29 ≤ Nat.card (AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)) ∧
      (Odd (AddSubgroup.zmultiples x).index ∧ Odd (AddSubgroup.zmultiples x').index ∨
        ∃ z, z + z ∈ (S \ {x, -x}) \ {x', -x'})

/-- **Eight neighbours on a note clock, two steps that go up together** give the four cycles. -/
theorem isHamiltonDecomposableInto_of_goUpTogether [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {x x' : A} (hx : x ∈ S) (hx' : x' ∈ S)
    (up : GoUpTogether S x x') : IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨ne, ne', diff, one, one', room, size, two⟩ := up
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨card, zeroL, negL, graph⟩ := rest_two eight zero neg own hx hx' ne ne'
  obtain ⟨genL, genL'⟩ := closure_insert_rest_two gen diff
  rw [graph]
  set L := (S \ {x, -x}) \ {x', -x'} with hL
  -- the numbers of classes have no common divisor with the number of layers
  have par : ∀ u, AddSubgroup.closure (insert u (L : Set A)) = ⊤ →
      Even (AddSubgroup.closure (L : Set A)).index → Odd (AddSubgroup.zmultiples u).index := by
    intro u hu even
    have cop := index_sup_eq_gcd (AddSubgroup.zmultiples u) (AddSubgroup.closure (L : Set A))
    rw [AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union, Set.singleton_union, hu,
      AddSubgroup.index_top, ← AddSubgroup.zmultiples_eq_closure] at cop
    by_contra h
    have := Nat.dvd_gcd (Nat.not_odd_iff_even.1 h).two_dvd even.two_dvd
    omega
  have p0 : ∀ u : A, (AddSubgroup.zmultiples u).index ≠ 0 := fun u =>
    AddSubgroup.index_ne_zero_of_finite
  have := p0 x
  have := p0 x'
  obtain ⟨k, k', fit, fit', sum⟩ := LayerStages.exists_fits (by omega) (by omega) room fun h =>
    ⟨par x genL h, par x' genL' h⟩
  have free : ∀ u, AddSubgroup.closure (insert u (L : Set A)) = ⊤ → (u = x ∨ u = x') →
      Odd (AddSubgroup.zmultiples u).index ∨
        Odd (AddSubgroup.closure (L : Set A)).index ∧ ∃ z, z + z ∈ (L : Set A) := by
    intro u hu e
    refine or_iff_not_imp_left.2 fun h => ⟨?_, ?_⟩
    · by_contra h'
      exact h (par u hu (Nat.not_odd_iff_even.1 h'))
    · refine two.resolve_left fun h' => h ?_
      rcases e with rfl | rfl
      exacts [h'.1, h'.2]
  exact LayerStages.isHamiltonDecomposableInto_of_two_up (x := ![x, x']) (μ := ![k, k'])
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl genL diff ne size
    (Fin.forall_fin_two.2 ⟨free x genL (Or.inl rfl), free x' genL' (Or.inr rfl)⟩)
    (Fin.forall_fin_two.2 ⟨fit, fit'⟩) sum
    (isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)

/-- Two steps `y` and `b` and the others, without the opposites of `y` and `b`, still generate. -/
theorem closure_insert_two [DecidableEq A] {S : Finset A}
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (y b : A) :
    AddSubgroup.closure (insert y (insert b (((S \ {y, -y}) \ {b, -b} : Finset A) : Set A))) =
      ⊤ := by
  set L := (S \ {y, -y}) \ {b, -b} with hL
  have h1 := AddSubgroup.subset_closure (Set.mem_insert y (insert b (L : Set A)))
  have h2 := AddSubgroup.subset_closure (k := insert y (insert b (L : Set A)))
    (Or.inr (Set.mem_insert b (L : Set A)))
  rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
  intro t ht
  by_cases h : t = y ∨ t = -y ∨ t = b ∨ t = -b
  · rcases h with rfl | rfl | rfl | rfl
    exacts [h1, neg_mem h1, h2, neg_mem h2]
  · exact AddSubgroup.subset_closure (Or.inr (Or.inr (by simpa [hL, and_assoc, ht] using h)))

/-- On a note clock, if `y` and the subgroup of `b` generate, the numbers of classes of `y` and of
`b` have no common divisor: one of them is odd. -/
theorem odd_or_odd_index [Finite A] [IsAddCyclic A] {y b : A} {L : Set A}
    (genL : AddSubgroup.closure (insert y (insert b L)) = ⊤)
    (eq : AddSubgroup.zmultiples b = AddSubgroup.closure L) :
    Odd (AddSubgroup.zmultiples y).index ∨ Odd (AddSubgroup.zmultiples b).index := by
  have cop := index_sup_eq_gcd (AddSubgroup.zmultiples y) (AddSubgroup.zmultiples b)
  have top : AddSubgroup.zmultiples y ⊔ AddSubgroup.zmultiples b = ⊤ := by
    rw [eq_top_iff, ← genL, AddSubgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y),
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b), fun t ht =>
        AddSubgroup.mem_sup_right (eq ▸ AddSubgroup.subset_closure ht)⟩
  rw [top, AddSubgroup.index_top] at cop
  by_contra h
  rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at h
  have := Nat.dvd_gcd h.1.two_dvd h.2.two_dvd
  omega

/-- `b` **fills alone the layers of** `y`: `y` has an even number `n` of classes, `b` is another
step, the multiples of `b` are the subgroup that the four steps other than `y`, `b` and their
opposites generate, and this subgroup has 29 elements or more, and more than `n` classes. -/
def OneFills [DecidableEq A] (S : Finset A) (y b : A) : Prop :=
  b ≠ y ∧ b ≠ -y ∧ Even (AddSubgroup.zmultiples y).index ∧
    AddSubgroup.zmultiples b =
      AddSubgroup.closure (((S \ {y, -y}) \ {b, -b} : Finset A) : Set A) ∧
    29 ≤ Nat.card (AddSubgroup.zmultiples b) ∧
      (AddSubgroup.zmultiples y).index < (AddSubgroup.zmultiples b).index

/-- **Eight neighbours on a note clock, one even step and a step that fills its layers alone** give
the four cycles. -/
theorem isHamiltonDecomposableInto_of_oneFills [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y b : A} (hy : y ∈ S) (hb : b ∈ S)
    (fills : OneFills S y b) : IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨ne, ne', even, eq, size, lt⟩ := fills
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨card, zeroL, negL, graph⟩ := rest_two eight zero neg own hy hb ne ne'
  rw [graph]
  set L := (S \ {y, -y}) \ {b, -b} with hL
  have genL : AddSubgroup.closure (insert y (insert b (L : Set A))) = ⊤ :=
    closure_insert_two gen y b
  -- the two numbers of classes have no common divisor
  have odd : Odd (AddSubgroup.zmultiples b).index :=
    (odd_or_odd_index genL eq).resolve_left (Nat.not_odd_iff_even.2 even)
  refine LayerStages.isHamiltonDecomposableInto_of_one_even_step
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl eq ⟨by simp [hL], by simp [hL]⟩ genL (eq ▸ size)
    (fun h => ?_) even (eq ▸ odd) (eq ▸ lt)
    (isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)
  rw [h] at even
  exact absurd even (by decide)

/-- `b` **fills alone the long layers of** `y`: `y` has `n` classes, 3 or more, `b` is another step,
the multiples of `b` are the subgroup that the four steps other than `y`, `b` and their opposites
generate, and this subgroup is not the whole group; it has `5 n` elements or more, and `3 n + 26` or
more unless it has two classes. -/
def FillsLongLayers [DecidableEq A] (S : Finset A) (y b : A) : Prop :=
  b ≠ y ∧ b ≠ -y ∧ 3 ≤ (AddSubgroup.zmultiples y).index ∧
    AddSubgroup.zmultiples b =
      AddSubgroup.closure (((S \ {y, -y}) \ {b, -b} : Finset A) : Set A) ∧
    2 ≤ (AddSubgroup.zmultiples b).index ∧
    5 * (AddSubgroup.zmultiples y).index ≤ Nat.card (AddSubgroup.zmultiples b) ∧
    ((AddSubgroup.zmultiples b).index = 2 ∨
      3 * (AddSubgroup.zmultiples y).index + 26 ≤ Nat.card (AddSubgroup.zmultiples b))

/-- **Eight neighbours on a note clock, a step that fills alone the long layers of another one**
gives the four cycles, even if there are two layers only. -/
theorem isHamiltonDecomposableInto_of_fillsLongLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y b : A} (hy : y ∈ S) (hb : b ∈ S)
    (fills : FillsLongLayers S y b) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨ne, ne', three, eq, index, size, size'⟩ := fills
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨card, zeroL, negL, graph⟩ := rest_two eight zero neg own hy hb ne ne'
  have genL := closure_insert_two gen y b
  rw [graph]
  exact LayerStages.isHamiltonDecomposableInto_of_filled_layers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) eq.symm rfl ⟨by simp, by simp⟩ genL index three
    (odd_or_odd_index genL eq) size size'
    (eq ▸ isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)

/-- `y` **has long layers**: it has `n` classes, and the six other steps generate a subgroup of `h`
elements with `M` classes, not less than about `6 n`. If `n` and `M` are odd, `M ≥ 3`; if `M` is
even, `M ≥ 4` and `n ≥ 17`; if `n` is even, `M ≥ 5` and one of the six is twice an element. -/
def LongLayers [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  let n := (AddSubgroup.zmultiples y).index
  let M := (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index
  let h := Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  Odd n ∧ Odd M ∧ 3 ≤ M ∧ 3 ≤ n ∧ 6 * n + 11 ≤ h ∧ 2 * n + 27 ≤ h ∨
    Odd n ∧ Even M ∧ 4 ≤ M ∧ 11 ≤ n ∧ 6 * n ≤ h + 1 ∨
    Even n ∧ Odd M ∧ 5 ≤ M ∧ 4 ≤ n ∧ (∃ x, x + x ∈ S \ {y, -y}) ∧ 6 * n + 5 ≤ h ∧ 2 * n + 25 ≤ h

/-- **Eight neighbours on a note clock, one step has long layers**, even if there are few of them:
this gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_longLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (long : LongLayers S y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
    add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_zigzag_group
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) long cycles

/-- `y` **has few tours over an even number of layers**: it has `n` classes, `n` odd, 5 or more, and
the six other steps generate a subgroup of `h` elements with `M` classes, `M` even, 4 or more, where
`h > 40` and `h ≥ 6 n - 1`. At most one of the six and its opposite are multiples of `y`. -/
def FewToursEvenLayers [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  let n := (AddSubgroup.zmultiples y).index
  let M := (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index
  let h := Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  Odd n ∧ 5 ≤ n ∧ Even M ∧ 4 ≤ M ∧ 6 * n ≤ h + 1 ∧ 40 < h ∧
    ∀ x ∈ S \ {y, -y}, ∀ z ∈ S \ {y, -y}, x ∈ AddSubgroup.zmultiples y →
      z ∈ AddSubgroup.zmultiples y → z = x ∨ z = -x

/-- **Eight neighbours on a note clock, one step has few tours over an even number of layers**: this
gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_fewToursEvenLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (few : FewToursEvenLayers S y) : IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
    own y hy (eq_neg_iff_add_eq_zero.1 h)
  obtain ⟨h1, h2, h3, h4, h5, h6, one⟩ := few
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_fewToursEvenLayers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) h1 h2 h3 h4 h5 h6
    (fun x hx => own x (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1) (by exact_mod_cast one) cycles

/-- **Eight neighbours on a note clock, more tours than three cycles can join.** The multiples of
`y` have `n` classes, and the six other steps generate a subgroup of `h` elements with `M` classes.
For a number `g` of gaps, 1 or more and at most `M - 3`, with `M - g` odd, `3 g + 8 ≤ n` and
`6 n + 17 ≤ h + 18 g`, or `6 n + 11 ≤ h + 18 g` if `n - 3 g` is odd, the graph splits into four
Hamilton cycles, if `n` is odd, or if `M` is odd and one of the six is twice an element. -/
theorem isHamiltonDecomposableInto_of_rounds [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) {g : ℕ} (g1 : 1 ≤ g)
    (room : g + 3 ≤ (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (odd : Odd ((AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - g))
    (many : 3 * g + 8 ≤ (AddSubgroup.zmultiples y).index)
    (size : 6 * (AddSubgroup.zmultiples y).index + 17 ≤
        Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) + 18 * g ∨
      Odd ((AddSubgroup.zmultiples y).index - 3 * g) ∧
        6 * (AddSubgroup.zmultiples y).index + 11 ≤
          Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) + 18 * g)
    (par : Odd (AddSubgroup.zmultiples y).index ∨
      Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∧
        ∃ x, x + x ∈ S \ {y, -y}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
    add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_rounds_zigzag_group
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl (closure_insert_rest gen y) g1 room odd many size par
    cycles

/-- `y` **has short layers**: it has `n` classes, and the six other steps generate a subgroup of `h`
elements, 29 or more, with `M` classes. If `n` and `M` are odd, `n ≥ 15` and `M ≥ 5`; if `M` is
even, `n ≥ 17` and `M ≥ 6`; if `n` is even, `n ≥ 14`, `M ≥ 5` and one of the six is twice an
element. If `h` is less than 65, `M` is at least 11, 12 or 13 in these cases, and `n` at least 16 in
the last one. -/
def ShortLayers [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  let n := (AddSubgroup.zmultiples y).index
  let M := (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index
  let h := Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  29 ≤ h ∧ (Odd n ∧ Odd M ∧ 15 ≤ n ∧ 5 ≤ M ∧ (11 ≤ M ∨ 65 ≤ h) ∨
    Odd n ∧ Even M ∧ 17 ≤ n ∧ 6 ≤ M ∧ (12 ≤ M ∨ 65 ≤ h) ∨
      Even n ∧ Odd M ∧ 14 ≤ n ∧ 5 ≤ M ∧ (16 ≤ n ∧ 13 ≤ M ∨ 65 ≤ h) ∧ ∃ x, x + x ∈ S \ {y, -y})

/-- `y` **has classes enough for steps that share them**: three times as many as the other steps
are in, and five times as many unless `easy` holds. The six other steps are in 5 classes at most as
soon as two of them share one, and in 4 at most if twice each of them is no multiple of `y`. -/
def ManyForShared (S : Finset A) (y : A) (easy : Prop) : Prop :=
  ∃ d, (d = 5 ∨ d = 4 ∧ ∀ x ∈ S, x ≠ y → x ≠ -y → x + x ∉ AddSubgroup.zmultiples y) ∧
    3 * d ≤ (AddSubgroup.zmultiples y).index ∧
      (easy ∨ 5 * d ≤ (AddSubgroup.zmultiples y).index)

/-- The classes of the six other steps, when two of them share one and none is a multiple of `y`. -/
theorem SharesClass.exists_fewClasses [DecidableEq A] {S : Finset A} {y : A}
    (h : SharesClass S y) (six : (S \ {y, -y}).card = 6) (neg : ∀ x ∈ S, -x ∈ S)
    (own : ∀ x ∈ S, x + x ≠ 0)
    (out : ∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y) {H : AddSubgroup A}
    (hH : ∀ x ∈ S \ {y, -y}, x ∈ H) :
    ∃ D, LayerStages.FewClasses y H ((S \ {y, -y} : Finset A) : Set A) D ∧
      (D.card = 4 ∨ D.card = 5 ∧ ∃ x ∈ S, x ≠ y ∧ x ≠ -y ∧ x + x ∈ AddSubgroup.zmultiples y) := by
  have mem : ∀ x, x ∈ S \ {y, -y} ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x => by simp
  have negL : ∀ x ∈ S \ {y, -y}, -x ∈ S \ {y, -y} := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    exact (mem _).2 ⟨neg x h1, fun e => h3 (neg_eq_iff_eq_neg.1 e), fun e => h2 (neg_inj.1 e)⟩
  have out' : ∀ x ∈ ((S \ {y, -y} : Finset A) : Set A), x ∉ AddSubgroup.zmultiples y :=
    fun x hx => by
      obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
      exact out x h1 h2 h3
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  have hx := (mem x).2 ⟨h1, h2, h3⟩
  have ne : -x ≠ x := fun e => own x h1 (neg_eq_iff_add_eq_zero.1 e)
  rcases h4 with h4 | h4 | ⟨x', g1, g2, g3, n1, n2, h4⟩
  · exact absurd h4 (out x h1 h2 h3)
  · refine ⟨(S \ {y, -y}).erase x, ⟨fun d hd => hH d (Finset.mem_of_mem_erase hd), out',
      fun t ht => ?_⟩, Or.inr ⟨by rw [Finset.card_erase_of_mem hx, six], x, h1, h2, h3, h4⟩⟩
    by_cases e : t = x
    · exact ⟨-x, Finset.mem_erase.2 ⟨ne, negL x hx⟩, by rwa [e, sub_neg_eq_add]⟩
    · exact ⟨t, Finset.mem_erase.2 ⟨e, ht⟩, by rw [sub_self]; exact zero_mem _⟩
  · have hx' := (mem x').2 ⟨g1, g2, g3⟩
    refine ⟨((S \ {y, -y}).erase x).erase (-x), ⟨fun d hd =>
      hH d (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)), out', fun t ht => ?_⟩,
      Or.inl (by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ne, negL x hx⟩),
        Finset.card_erase_of_mem hx, six])⟩
    by_cases e : t = x
    · exact ⟨x', Finset.mem_erase.2 ⟨n2, Finset.mem_erase.2 ⟨n1, hx'⟩⟩, by rwa [e]⟩
    by_cases e' : t = -x
    · refine ⟨-x', Finset.mem_erase.2 ⟨fun k => n1 (neg_inj.1 k), Finset.mem_erase.2
        ⟨fun k => n2 (neg_eq_iff_eq_neg.1 k), negL x' hx'⟩⟩, ?_⟩
      rw [e', ← neg_mem_iff]
      simpa [add_comm, sub_eq_add_neg] using h4
    · exact ⟨t, Finset.mem_erase.2 ⟨e', Finset.mem_erase.2 ⟨e, ht⟩⟩, by
        rw [sub_self]; exact zero_mem _⟩

/-- The same, with the bound on the number of classes. -/
theorem ManyForShared.exists_fewClasses [DecidableEq A] {S : Finset A} {y : A} {easy : Prop}
    (many : ManyForShared S y easy) (h : SharesClass S y) (six : (S \ {y, -y}).card = 6)
    (neg : ∀ x ∈ S, -x ∈ S) (own : ∀ x ∈ S, x + x ≠ 0)
    (out : ∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y) {H : AddSubgroup A}
    (hH : ∀ x ∈ S \ {y, -y}, x ∈ H) :
    ∃ D, LayerStages.FewClasses y H ((S \ {y, -y} : Finset A) : Set A) D ∧
      3 * D.card ≤ (AddSubgroup.zmultiples y).index ∧
        (easy ∨ 5 * D.card ≤ (AddSubgroup.zmultiples y).index) := by
  obtain ⟨d, hd, d3, d5⟩ := many
  obtain ⟨D, F, hD⟩ := h.exists_fewClasses six neg own out hH
  have le : D.card ≤ d := by
    rcases hd with rfl | ⟨rfl, no⟩ <;> rcases hD with e | ⟨e, x, h1, h2, h3, h4⟩
    exacts [by omega, by omega, by omega, absurd h4 (no x h1 h2 h3)]
  exact ⟨D, F, by omega, d5.imp_right fun h => by omega⟩

/-- **Eight neighbours on a note clock, a step with short layers.** This gives the four cycles if no
other step is a multiple of `y`. The other steps may share classes modulo `y`, if there are enough
of these (`ManyForShared`): 15 or 25 are always enough, and 12 or 20 if twice each step is no
multiple of `y`. The smaller number is for the cases where `y` and the subgroup of the others both
have an odd number of classes, or `y` has an even number of them and the subgroup has 65 elements
or more. -/
theorem isHamiltonDecomposableInto_of_shortLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (short : ShortLayers S y)
    (out : ∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y)
    (many : SharesClass S y → ManyForShared S y (Odd (AddSubgroup.zmultiples y).index ∧
        Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      Even (AddSubgroup.zmultiples y).index ∧
        65 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨size, gaps⟩ := short
  obtain ⟨six, zeroL, negL, cycles⟩ := rest eight zero neg hy fun h =>
    own y hy (eq_neg_iff_add_eq_zero.1 h)
  have mem : ∀ x, x ∈ S \ {y, -y} ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x => by simp
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  refine LayerStages.isHamiltonDecomposableInto_of_short_layers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) negL rfl (closure_insert_rest gen y) size gaps
    (fun x hx => ?_) ?_ cycles
  · obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    exact out x h1 h2 h3
  by_cases h : SharesClass S y
  · obtain ⟨D, F, d3, d5⟩ := (many h).exists_fewClasses h six neg own out
      fun x hx => AddSubgroup.subset_closure (Finset.mem_coe.2 hx)
    exact Or.inr ⟨D, F, d3, or_assoc.1 d5⟩
  · refine Or.inl fun x hx x' hx' e h' => ?_
    obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    obtain ⟨g1, g2, g3⟩ := (mem x').1 hx'
    by_cases e' : x' = -x
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inl (by rwa [e', sub_neg_eq_add] at h'))⟩
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inr ⟨x', g1, g2, g3, Ne.symm e, e', h'⟩)⟩

/-- `y` **has short layers that** `b` **fills alone**: `b` is another step, and its multiples are
the subgroup that the four steps other than `y`, `b` and their opposites generate. The step `y` has
17 classes or more, or 15 or more if that subgroup has an odd number of them. The subgroup has 65
elements or more and 5 classes or more, or 29 elements or more and 11 classes or more. -/
def FilledShortLayers [DecidableEq A] (S : Finset A) (y b : A) : Prop :=
  b ≠ y ∧ b ≠ -y ∧ (17 ≤ (AddSubgroup.zmultiples y).index ∨
    15 ≤ (AddSubgroup.zmultiples y).index ∧ Odd (AddSubgroup.zmultiples b).index) ∧
      AddSubgroup.zmultiples b =
        AddSubgroup.closure (((S \ {y, -y}) \ {b, -b} : Finset A) : Set A) ∧
          (65 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 5 ≤ (AddSubgroup.zmultiples b).index ∨
            29 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 11 ≤ (AddSubgroup.zmultiples b).index)

/-- **Eight neighbours on a note clock, a step with short layers that another one fills alone.**
This gives the four cycles if twice `b` is no multiple of `y`, and one of these holds. Twice each
other step is no multiple of `y` either, and the two last steps are neither in one class nor in
opposite ones; the step `b` may be in the class of one of them. Or no other step is a multiple of
`y`, and `y` has classes enough (`ManyForShared`). -/
theorem isHamiltonDecomposableInto_of_filledShortLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y b : A} (hy : y ∈ S) (hb : b ∈ S)
    (short : FilledShortLayers S y b)
    (twice_b : b + b ∉ AddSubgroup.zmultiples y)
    (kind : (∀ x ∈ S, x ≠ y → x ≠ -y → x + x ∉ AddSubgroup.zmultiples y) ∧
        (∀ x ∈ (S \ {y, -y}) \ {b, -b}, ∀ x' ∈ (S \ {y, -y}) \ {b, -b}, x' ≠ x → x' ≠ -x →
          x - x' ∉ AddSubgroup.zmultiples y) ∨
      (∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y) ∧
        ManyForShared S y (Odd (AddSubgroup.zmultiples y).index ∧
          Odd (AddSubgroup.zmultiples b).index)) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨ne, ne', many, eq, size⟩ := short
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  obtain ⟨card, zeroL, negL, graph⟩ := rest_two eight zero neg own hy hb ne ne'
  rw [graph]
  set L := (S \ {y, -y}) \ {b, -b} with hL
  have genL : AddSubgroup.closure (insert y (insert b (L : Set A))) = ⊤ :=
    closure_insert_two gen y b
  obtain ⟨C, hC⟩ := isHamiltonDecomposableInto_iff.1
    (isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)
  refine LayerStages.isHamiltonDecomposableInto_of_filled_short_layers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl eq ⟨by simp [hL], by simp [hL]⟩ genL
    (eq ▸ odd_or_odd_index genL eq) (eq ▸ many) (eq ▸ size) twice_b hC ?_
  have inS : ∀ x ∈ L, x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x hx => by
    simp only [hL, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hx.1
  -- without a shared class, the second kind is the first one
  have kind : (∀ x ∈ S, x ≠ y → x ≠ -y → x + x ∉ AddSubgroup.zmultiples y) ∧
      (∀ x ∈ L, ∀ x' ∈ L, x' ≠ x → x' ≠ -x → x - x' ∉ AddSubgroup.zmultiples y) ∨
      SharesClass S y ∧ (∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y) ∧
        ManyForShared S y (Odd (AddSubgroup.zmultiples y).index ∧
          Odd (AddSubgroup.zmultiples b).index) := by
    rcases kind with h | h
    · exact Or.inl h
    by_cases shares : SharesClass S y
    · exact Or.inr ⟨shares, h⟩
    refine Or.inl ⟨fun x h1 h2 h3 h4 => shares ⟨x, h1, h2, h3, Or.inr (Or.inl h4)⟩,
      fun x hx x' hx' n1 n2 h4 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := inS x hx
    obtain ⟨g1, g2, g3⟩ := inS x' hx'
    exact shares ⟨x, h1, h2, h3, Or.inr (Or.inr ⟨x', g1, g2, g3, n1, n2, h4⟩)⟩
  rcases kind with ⟨twice, apart⟩ | ⟨shares, out, enough⟩
  swap
  · have six := (rest eight zero neg hy fun h => own y hy (eq_neg_iff_add_eq_zero.1 h)).1
    have bH : b ∈ AddSubgroup.closure (L : Set A) := eq ▸ AddSubgroup.mem_zmultiples b
    have split : ∀ x ∈ S \ {y, -y}, x = b ∨ x = -b ∨ x ∈ L := fun x hx => by
      simp only [hL, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      tauto
    obtain ⟨D, F, d3, d5⟩ := enough.exists_fewClasses shares six neg own out
      (H := AddSubgroup.closure (L : Set A)) fun x hx => by
        rcases split x hx with rfl | rfl | h
        exacts [bH, neg_mem bH, AddSubgroup.subset_closure (Finset.mem_coe.2 h)]
    have sub : ∀ x ∈ insert b (insert (-b) (L : Set A)), x ∈ S \ {y, -y} := by
      have : ∀ x, x ∈ S \ {y, -y} ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x => by simp
      rintro x (rfl | rfl | h)
      · exact (this _).2 ⟨hb, ne, ne'⟩
      · exact (this _).2 ⟨neg b hb, fun e => ne' (neg_eq_iff_eq_neg.1 e), fun e => ne (neg_inj.1 e)⟩
      · exact (this _).2 (inS x h)
    exact Or.inr ⟨negL, D, ⟨F.mem, fun x hx => F.out x (Finset.mem_coe.2 (sub x hx)),
      fun x hx => F.cover x (Finset.mem_coe.2 (sub x hx))⟩, d3, eq ▸ d5⟩
  refine Or.inl fun r v x x' hx hx' e => ?_
  have twice' : ∀ x ∈ L, x + x ∉ AddSubgroup.zmultiples y := fun x hx => by
    simp only [hL, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact twice x hx.1.1 hx.1.2.1 hx.1.2.2
  have adj : ∀ {t}, (C r).Adj v t → ((v - t : AddSubgroup.closure (L : Set A)) : A) ∈ L :=
    fun {t} h => by
      have := ((isHamiltonDecomposition_iff.1 hC).1 r).le h
      rw [circulantGraph_adj] at this
      rcases this.2 with h | h
      · exact h
      · have := negL _ h
        rwa [← AddSubgroup.coe_neg, neg_sub] at this
  refine ⟨fun h => twice' _ (adj hx) (add_mem h h), fun h => ?_⟩
  have h1 := adj hx
  have h2 := adj hx'
  have sub : ((x - x' : AddSubgroup.closure (L : Set A)) : A) = ((v - x' :
      AddSubgroup.closure (L : Set A)) : A) - ((v - x : AddSubgroup.closure (L : Set A)) : A) := by
    rw [← AddSubgroup.coe_sub, sub_sub_sub_cancel_left]
  rw [sub] at h
  by_cases k : ((v - x : AddSubgroup.closure (L : Set A)) : A) =
      -((v - x' : AddSubgroup.closure (L : Set A)) : A)
  · rw [k, sub_neg_eq_add] at h
    exact twice' _ h2 h
  · exact apart _ h2 _ h1 (fun k' => e (sub_right_injective (Subtype.ext k'))) k h

/-- **Eight neighbours on a note clock, three steps with the same multiples.** The step `a` has 17
classes or more, or 15 or more if the others have an odd number of them; each of the three others
generates alone the same subgroup, with 65 elements or more and 5 classes or more, or 29 elements or
more and 11 classes or more; and twice each of them is no multiple of `a`. Two of them, or all, may
be in one class modulo `a`. -/
theorem isHamiltonDecomposableInto_of_three_fill [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c)
    (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (gen : AddSubgroup.closure {a, b, c, d} = ⊤)
    (hbc : AddSubgroup.zmultiples c = AddSubgroup.zmultiples b)
    (hbd : AddSubgroup.zmultiples d = AddSubgroup.zmultiples b)
    (many : 17 ≤ (AddSubgroup.zmultiples a).index ∨
      15 ≤ (AddSubgroup.zmultiples a).index ∧ Odd (AddSubgroup.zmultiples b).index)
    (size : 65 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 5 ≤ (AddSubgroup.zmultiples b).index ∨
      29 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 11 ≤ (AddSubgroup.zmultiples b).index)
    (b2 : b + b ∉ AddSubgroup.zmultiples a) (c2 : c + c ∉ AddSubgroup.zmultiples a)
    (d2 : d + d ∉ AddSubgroup.zmultiples a) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  have n : ∀ {x y : A}, Steps x y → x ≠ y ∧ x ≠ -y := fun st =>
    ⟨st.ne, fun e => st.ne_neg (by rw [e, neg_add_cancel])⟩
  have eq : AddSubgroup.zmultiples b = AddSubgroup.closure {c, d} := by
    refine le_antisymm ?_ ?_
    · rw [← hbc, AddSubgroup.zmultiples_le]
      exact AddSubgroup.subset_closure (by simp)
    · rw [AddSubgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hbc ▸ AddSubgroup.mem_zmultiples c, hbd ▸ AddSubgroup.mem_zmultiples d⟩
  exact LayerStages.isHamiltonDecomposableInto_of_three_fill rfl hbc hbd (n bc) (n bd) (n cd) gen
    (odd_or_odd_index gen eq) many size b2 c2 d2

/-- **Eight neighbours on a note clock, an even number of tours and an odd number of layers**, 3 or
more. The six steps other than `y` and `-y` are no multiples of `y`, one of them is twice an
element, and they generate at least `11 n` elements, where `n` is the number of classes of `y`; if
`n` is 10 or less, `n²` and `6 n + 17` elements are enough. -/
theorem isHamiltonDecomposableInto_of_leafTour [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (even : Even (AddSubgroup.zmultiples y).index) (n4 : 4 ≤ (AddSubgroup.zmultiples y).index)
    (odd : Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (m3 : 3 ≤ (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index)
    (half : ∃ x, x + x ∈ S \ {y, -y})
    (size : min (AddSubgroup.zmultiples y).index 11 * (AddSubgroup.zmultiples y).index ≤
      Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (size' : 6 * (AddSubgroup.zmultiples y).index + 17 ≤
      Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨six, zeroL, negL, cycles⟩ := rest eight zero neg hy fun h =>
    add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact LayerStages.isHamiltonDecomposableInto_of_leaf_group
    (fun h => zeroL (Finset.mem_coe.1 h)) negL rfl (closure_insert_rest gen y) even n4 odd m3 half
    (by rw [Set.ncard_coe_finset, six]) size size' out cycles

/-- `s` **has the multiple** `y`: `y` is a multiple of `s`, neither `s` nor `-s`; the order of `s`
is `u` times that of `y`, and there are at least `4 u - 2` more classes modulo `s` than elements in
one; and two other steps, neither equal nor opposite, are no multiples of `s`, nor are their
doubles. -/
def HasMultiple (S : Finset A) (s y : A) : Prop :=
  y ∈ AddSubgroup.zmultiples s ∧ y ≠ s ∧ y ≠ -s ∧
    (∃ u, addOrderOf s = u * addOrderOf y ∧
      4 * u + addOrderOf s ≤ (AddSubgroup.zmultiples s).index + 2) ∧
    ∃ r ∈ S, ∃ t ∈ S, r ≠ t ∧ r + t ≠ 0 ∧ r + r ∉ AddSubgroup.zmultiples s ∧
      t + t ∉ AddSubgroup.zmultiples s

/-- **Eight neighbours, one step has another as a multiple**: this gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_hasMultiple [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (own : ∀ x ∈ S, x + x ≠ 0) {s y : A} (hs : s ∈ S) (hy : y ∈ S) (mult : HasMultiple S s y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨hy', n1, n2, ⟨u, hu, large⟩, r, hr, t, ht, h1, h2, r2, t2⟩ := mult
  refine isHamiltonDecomposableInto_of_multiple eight neg gen hs hy hr ht hy' ?_ hu large n1 n2
    r2 t2
    h1 h2
  by_contra h
  have := addOrderOf_pos y
  refine own y hy ?_
  rcases (by omega : addOrderOf y = 1 ∨ addOrderOf y = 2) with h | h
  · rw [AddMonoid.addOrderOf_eq_one_iff.1 h, add_zero]
  · rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero]

/-- `s` **has a doubled class**, that of `b`: `s` has enough classes, `s` and `b` generate the
group, another step `c` differs from `b` by a multiple of `s`, and a step `a` is such that `2 a`,
`a - b` and `a + b` are no multiples of `s`. -/
def HasDoubledClass (S : Finset A) (s b : A) : Prop :=
  LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index ∧
    AddSubgroup.closure {s, b} = ⊤ ∧
    (∃ c ∈ S, b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s) ∧
    ∃ a ∈ S, a + a ∉ AddSubgroup.zmultiples s ∧ a - b ∉ AddSubgroup.zmultiples s ∧
      a + b ∉ AddSubgroup.zmultiples s

/-- **Eight neighbours, two steps in one class modulo a third**: this gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_hasDoubledClass [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (own : ∀ x ∈ S, x + x ≠ 0) {s b : A} (hs : s ∈ S)
    (hb : b ∈ S) (doubled : HasDoubledClass S s b) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨index, gb, ⟨c, hc, ne, bc⟩, a, ha, a2, n1, n2⟩ := doubled
  exact isHamiltonDecomposableInto_of_doubled_class eight neg hs ha hb hc (own s hs) index gb a2 n1
    n2 bc ne

/-- `s` **has two in a class**: `s` has order 3 or more and enough classes, 13 or more but not 14,
15 or 25, and three other steps `a`, `b` and `c` are such that `b - c` is a multiple of `s`, and
`2 a`, `2 b`, `a - b` and `a + b` are not, and that `s`, `a` and `b` generate the group. If `b`
has order 4 modulo `s`, the subgroup of `s` and `b` and that of `s` and `a` have an odd number of
classes. -/
def HasTwoInClass (S : Finset A) (s : A) : Prop :=
  3 ≤ addOrderOf s ∧
    LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index ∧
    13 ≤ (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ∉ [14, 15, 25] ∧
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    AddSubgroup.closure {s, a, b} = ⊤ ∧ b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s ∧
    a + a ∉ AddSubgroup.zmultiples s ∧ b + b ∉ AddSubgroup.zmultiples s ∧
    a - b ∉ AddSubgroup.zmultiples s ∧ a + b ∉ AddSubgroup.zmultiples s ∧
    (addOrderOf (LiftedTours.cls s b) ≠ 4 ∨
      Odd (AddSubgroup.closure {s, b}).index ∧ Odd (AddSubgroup.closure {s, a}).index)

/-- **Eight neighbours on a note clock, two steps in one class modulo a third**: this gives the four
cycles. -/
theorem isHamiltonDecomposableInto_of_hasTwoInClass [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S)
    (two : HasTwoInClass S s) : IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨three, index, large, small, a, ha, b, hb, c, hc, gen, ne, bc, a2, b2, ab, ab', four'⟩ :=
    two
  exact isHamiltonDecomposableInto_of_two_in_class eight neg hs ha hb hc three index large small gen
    a2 b2 ab ab' bc ne four'

/-- `y` **has small layers**: the six other steps generate a subgroup of 28 elements or fewer and
index `m ≥ 2`, and `y` has `3 m - 2` classes or fewer. -/
def SmallLayers [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)) ≤ 28 ∧
    AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A) ≠ ⊤ ∧
    (AddSubgroup.zmultiples y).index ≤
      3 * (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index - 2

/-- **Eight neighbours on a note clock, small layers.** A step that has them gives the four
cycles. -/
theorem isHamiltonDecomposableInto_of_smallLayers [Finite A] [IsAddCyclic A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (small : SmallLayers S y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨size, top, few⟩ := small
  exact isHamiltonDecomposableInto_of_few_notes eight zero neg gen hy
    (fun h => add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy
      (eq_neg_iff_add_eq_zero.1 h)) inferInstance size top few

end EightSteps
