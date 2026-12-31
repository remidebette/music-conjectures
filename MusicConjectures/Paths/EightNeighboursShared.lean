module

public import MusicConjectures.Paths.EightNeighboursLargeClocks
public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.EightNeighboursSmallLayers
public import MusicConjectures.Paths.FewerTours
public import MusicConjectures.Paths.TwoStepsUp
public import MusicConjectures.Paths.OneEvenStep
public import MusicConjectures.Paths.ZigzagTours
public import MusicConjectures.Paths.StepInside
public import MusicConjectures.Paths.DoubledColumns
public import MusicConjectures.Paths.OneColumn
public import MusicConjectures.Paths.DoubledSheet

/-!
# Eight neighbours on a large note clock: what is left

A step `y` cuts the note clock into *classes*: two notes are in one class if their difference is a
multiple of `y`. If `y` has 88 classes or more, and the six other steps are in six different
classes, none of them the class of 0, the graph splits into four Hamilton cycles
(`EightSteps.isHamiltonDecomposableInto_of_many_classes` in `EightNeighbours.lean`). If every step
has 87 classes or fewer, a large note clock is settled (`EightNeighboursLargeClocks.lean`).

**`EightSteps.isHamiltonDecomposableInto_of_hasRoom`** adds one more kind, on any note clock. `y`
has `n` classes, and the six other steps generate a subgroup with `M` classes and 29 elements or
more. If `n` is at least 2 and at most `M - 3`, or `M - 1` when `M` is odd, or if `n` is at least 22
and `n + 39` at most `3 M`, the graph splits, unless `n` is even and none of the six is twice a note
(`EightSteps.HasRoom`). This rests on `FewerTours.lean`, on `OneJoins.lean` when `n` and `M` are
odd, and on `SharedGaps.lean` for the last condition. Example: the steps 4, 5, 10 and 15 on 180
notes. The multiples of 4 have 4 classes, and the subgroup of the others has 5.

**`EightSteps.isHamiltonDecomposableInto_of_goUpTogether`** is for two steps `x` and `x'` whose
difference is in the subgroup `K` of the four others. If they have `n` and `n'` classes, 2 or more
each, and `K` has 29 elements or more, and at least `n + n' + 7` classes or half of `n + n' + 38`,
the graph splits, unless `n` or `n'` is even and none of the four is twice a note
(`EightSteps.GoUpTogether`). This is `TwoStepsUp.lean`. Example: the steps 13, 429, 32 and 64 on
2080 notes, with 13, 13 and 32 classes.

**`EightSteps.isHamiltonDecomposableInto_of_oneFills`** is for a step `y` with an even number `n` of
classes, where one step `b` alone generates the subgroup of the six others, and the four that are
left generate it too. If this subgroup has more than `n` classes, and 29 elements or more, the graph
splits (`EightSteps.OneFills`). This is `OneEvenStep.lean`. Example: the steps 2, 3, 9 and 15 on 210
notes, with 2 and 3 classes.

**`EightSteps.isHamiltonDecomposableInto_of_longLayers`** is for a step `y` with more classes than
the subgroup of the others has: that subgroup may have 5 classes only, 4 if it is an even number, or
3 if both numbers are odd. It must have about `6 n` elements or more, where `n` is the number of
classes of `y`, and if `n` is even, one of the six other steps must be twice a note
(`EightSteps.LongLayers`). This is `ZigzagTours.lean`. Example: the steps 3, 5, 9 and 12 on 150
notes; the step 5 has 5 classes, and the subgroup of the others has 3.

**`EightSteps.isHamiltonDecomposableInto_of_hasMultiple`** is for a step `s` with another step among
its multiples. The number of classes modulo `s` must be at least three times the order of `s`, and
two steps `r` and `t`, neither equal nor opposite, must be such that `2 r` and `2 t` are no
multiples of `s` (`EightSteps.HasMultiple`). This is `StepInside.lean`. Example: the steps 100, 300,
3 and 8 on 1200 notes.

**`EightSteps.isHamiltonDecomposableInto_of_hasDoubledClass`** is for a step `s` with 88 classes or
more and two other steps `b` and `c` whose difference is a multiple of `s`. The steps `s` and `b`
must generate the note clock, and the fourth step `a` must be such that `2 a`, `a - b` and `a + b`
are no multiples of `s` (`EightSteps.HasDoubledClass`). This is `DoubledClass.lean`. Example: the
steps 100, 3, 1 and 101 on 400 notes, with 100 as `s`.

**`EightSteps.isHamiltonDecomposableInto_of_hasDoubledRows`** is for the same steps when `s` and `b`
do not generate the note clock. The classes modulo `s` then make `g` rows of `q` classes, one row
for each class of the subgroup of `s` and `b`. The step `s` must have order 4 or more, `g` and `q`
must be 3 or more, and `g a` must be `n b` up to a multiple of `s`, for a number `n = g - 2 u` from
`-g` to `g` that is prime to `q - 2` (`EightSteps.HasDoubledRows`). If `q` is odd and `g` is at
least `q (q - 2)`, there is such a number. This is `DoubledRows.lean`. Example: the steps 300, 1, 60
and 360 on 1200 notes, with 300 as `s` and 60 rows of 5 classes.

**`EightSteps.isHamiltonDecomposableInto_of_hasDoubledColumns`** takes the same classes the other
way round, as `Q` columns of `G` classes along `a`. The step `s` must have order 4 or more, `G` and
`Q` must be 3 or more, `Q` must be odd, and `Q b` must be `n a` up to a multiple of `s`, for a
number `n = Q - 2 u` from `-Q` to `Q` that is prime to `G - 1` (`EightSteps.HasDoubledColumns`). If
`G` is odd and `2 Q` is at least `G (G - 1)`, there is such a number. This is `DoubledColumns.lean`.
Example: the steps 93, 62, 15 and 201 on 372 notes, with 93 as `s` and 31 columns of 3 classes.

**`EightSteps.isHamiltonDecomposableInto_of_hasOneColumn`** is for the same steps when `s` and `a`
alone generate the note clock. The step `s` must have order 4 or more and `g q` classes, and `b`
must be `g T` times `a` up to a multiple of `s`, with `T` prime to `q`. Here `g` is at least 2, `q`
at least 8, `2 T` at most `q - 2`, and `T` at least 2, or 1 if `g` is even
(`EightSteps.HasOneColumn`). This is `OneColumn.lean`. Example: the steps 91, 122, 105 and 287 on
364 notes, with 91 as `s`, `g = 7`, `q = 13` and `T = 3`.

**`EightSteps.isHamiltonDecomposableInto_of_hasDoubledSheet`** is for the same steps when `s` and
`b` generate a subgroup with `g` classes, 2 or more, and `s` and `a` one with `h` classes, 5 or
more, or 3 or more when `g` is 2 (`EightSteps.HasDoubledSheet`). The step `s` must have order 4 or
more, and `2 a`, `2 b`, `a - b` and `a + b` must be no multiples of `s`. There is no condition on
how the classes close up. This is `DoubledSheet.lean`. Example: the steps 90, 5, 6 and 96 on 360
notes, with 90 as `s`, `g = 6` and `h = 5`.

**`EightSteps.isHamiltonDecomposableInto_of_smallLayers`** is for a step `y` such that the six
others generate a subgroup of 28 elements or fewer, with `m ≥ 2` classes. If `y` has `3 m - 2`
classes or fewer, the graph splits (`EightSteps.SmallLayers`). This is
`EightNeighboursSmallLayers.lean`. Example: the steps 21, 40, 80 and 120 on 840 notes, with 21 as
`y`: the others generate 21 notes.

So one kind of case is left:

**`EightSteps.isHamiltonDecomposableInto_or_forall_sharesClass`**: on a note clock of more than 36
785 340 notes, eight steps that generate it give four Hamilton cycles, or no step has room, no two
steps go up together, no step fills the layers of an even one alone, no step has long layers, no
step has another as such a multiple, no step has two others in one class in these five senses, no
step has small layers, some step has 88 classes or more, and each such step *shares a class*
(`EightSteps.SharesClass`): another step is a multiple of it, or twice another step is, or the
difference of two others.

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
least `n + 3`, or at least `n + 1` if `M` is odd, or `n ≥ 22` and `3 M` is at least `n + 39`; the
subgroup has 29 elements or more; and `n` is
odd, or one of the six is twice an element. -/
def HasRoom [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  (AddSubgroup.zmultiples y).index ≠ 1 ∧
    ((AddSubgroup.zmultiples y).index + 3 ≤
        (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∧
        (AddSubgroup.zmultiples y).index <
          (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      22 ≤ (AddSubgroup.zmultiples y).index ∧ (AddSubgroup.zmultiples y).index + 39 ≤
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
  rcases le with le | ⟨n22, le⟩
  swap
  · obtain ⟨-, zeroL, -, cycles⟩ := rest eight zero neg hy fun h =>
      add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg y hy (eq_neg_iff_add_eq_zero.1 h)
    rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
    refine LayerStages.isHamiltonDecomposableInto_of_shared_gaps
      (fun h => zeroL (Finset.mem_coe.1 h)) rfl gen' size n22 le ?_ cycles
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
`n + n' + 38`; and `n` and `n'` are odd, or one of the four is twice an element. -/
def GoUpTogether [DecidableEq A] (S : Finset A) (x x' : A) : Prop :=
  x' ≠ x ∧ x' ≠ -x ∧
    x' - x ∈ AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A) ∧
    (AddSubgroup.zmultiples x).index ≠ 1 ∧ (AddSubgroup.zmultiples x').index ≠ 1 ∧
    ((AddSubgroup.zmultiples x).index + (AddSubgroup.zmultiples x').index + 7 ≤
        (AddSubgroup.closure (((S \ {x, -x}) \ {x', -x'} : Finset A) : Set A)).index ∨
      (AddSubgroup.zmultiples x).index + (AddSubgroup.zmultiples x').index + 38 ≤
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
  have genL : AddSubgroup.closure (insert y (insert b (L : Set A))) = ⊤ := by
    have h1 := AddSubgroup.subset_closure (Set.mem_insert y (insert b (L : Set A)))
    have h2 := AddSubgroup.subset_closure (k := insert y (insert b (L : Set A)))
      (Or.inr (Set.mem_insert b (L : Set A)))
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    intro t ht
    by_cases h : t = y ∨ t = -y ∨ t = b ∨ t = -b
    · rcases h with rfl | rfl | rfl | rfl
      exacts [h1, neg_mem h1, h2, neg_mem h2]
    · exact AddSubgroup.subset_closure (Or.inr (Or.inr (by simpa [hL, and_assoc, ht] using h)))
  -- the two numbers of classes have no common divisor
  have odd : Odd (AddSubgroup.zmultiples b).index := by
    have cop := index_sup_eq_gcd (AddSubgroup.zmultiples y) (AddSubgroup.zmultiples b)
    have top : AddSubgroup.zmultiples y ⊔ AddSubgroup.zmultiples b = ⊤ := by
      rw [eq_top_iff, ← genL, AddSubgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff]
      exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y),
        AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b), fun t ht =>
          AddSubgroup.mem_sup_right (eq ▸ AddSubgroup.subset_closure ht)⟩
    rw [top, AddSubgroup.index_top] at cop
    by_contra h
    have := Nat.dvd_gcd even.two_dvd (Nat.not_odd_iff_even.1 h).two_dvd
    omega
  refine LayerStages.isHamiltonDecomposableInto_of_one_even_step
    (fun h => zeroL (Finset.mem_coe.1 h)) rfl eq ⟨by simp [hL], by simp [hL]⟩ genL (eq ▸ size)
    (fun h => ?_) even (eq ▸ odd) (eq ▸ lt)
    (isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)
  rw [h] at even
  exact absurd even (by decide)

/-- `y` **has long layers**: it has `n` classes, and the six other steps generate a subgroup of `h`
elements with `M` classes, not less than about `6 n`. If `n` and `M` are odd, `M ≥ 3`; if `M` is
even, `M ≥ 4` and `n ≥ 17`; if `n` is even, `M ≥ 5` and one of the six is twice an element. -/
def LongLayers [DecidableEq A] (S : Finset A) (y : A) : Prop :=
  let n := (AddSubgroup.zmultiples y).index
  let M := (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index
  let h := Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A))
  Odd n ∧ Odd M ∧ 3 ≤ M ∧ 3 ≤ n ∧ 6 * n + 11 ≤ h ∧ 2 * n + 27 ≤ h ∨
    Odd n ∧ Even M ∧ 4 ≤ M ∧ 17 ≤ n ∧ 6 * n ≤ h + 1 ∨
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

/-- `s` **has the multiple** `y`: `y` is a multiple of `s`, neither `s` nor `-s`; there are at least
three times as many classes modulo `s` as elements in one; and two other steps, neither equal nor
opposite, are no multiples of `s`, nor are their doubles. -/
def HasMultiple (S : Finset A) (s y : A) : Prop :=
  y ∈ AddSubgroup.zmultiples s ∧ y ≠ s ∧ y ≠ -s ∧
    3 * addOrderOf s ≤ (AddSubgroup.zmultiples s).index ∧
    ∃ r ∈ S, ∃ t ∈ S, r ≠ t ∧ r + t ≠ 0 ∧ r + r ∉ AddSubgroup.zmultiples s ∧
      t + t ∉ AddSubgroup.zmultiples s

/-- **Eight neighbours, one step has another as a multiple**: this gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_hasMultiple [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (own : ∀ x ∈ S, x + x ≠ 0) {s y : A} (hs : s ∈ S) (hy : y ∈ S) (mult : HasMultiple S s y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨hy', n1, n2, large, r, hr, t, ht, h1, h2, r2, t2⟩ := mult
  refine isHamiltonDecomposableInto_of_multiple eight neg gen hs hy hr ht hy' ?_ large n1 n2 r2 t2
    h1 h2
  by_contra h
  have := addOrderOf_pos y
  refine own y hy ?_
  rcases (by omega : addOrderOf y = 1 ∨ addOrderOf y = 2) with h | h
  · rw [AddMonoid.addOrderOf_eq_one_iff.1 h, add_zero]
  · rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero]

/-- `s` **has a doubled class**, that of `b`: `s` has 88 classes or more, `s` and `b` generate the
group, another step `c` differs from `b` by a multiple of `s`, and a step `a` is such that `2 a`,
`a - b` and `a + b` are no multiples of `s`. -/
def HasDoubledClass (S : Finset A) (s b : A) : Prop :=
  88 ≤ (AddSubgroup.zmultiples s).index ∧ AddSubgroup.closure {s, b} = ⊤ ∧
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

/-- `s` **has doubled rows**, along `b`: `s` has order 4 or more and 88 classes or more, `2 b` is no
multiple of `s`, another step `c` differs from `b` by one, and `s` and `b` generate a subgroup with
`g` classes, 3 or more. With a step `a` they generate the group, and `g a` is `(g - 2 u) b` up to a
multiple of `s`, for some `u` from 0 to `g`, where `g - 2 u` is prime to `q - 2` if `b` has order
`q` modulo `s`. -/
def HasDoubledRows (S : Finset A) (s b : A) : Prop :=
  4 ≤ addOrderOf s ∧ 88 ≤ (AddSubgroup.zmultiples s).index ∧ b + b ∉ AddSubgroup.zmultiples s ∧
    3 ≤ (AddSubgroup.closure {s, b}).index ∧
    (∃ c ∈ S, b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s) ∧
    ∃ a ∈ S, AddSubgroup.closure {s, a, b} = ⊤ ∧ ∃ u ≤ (AddSubgroup.closure {s, b}).index,
      (AddSubgroup.closure {s, b}).index • a -
        (((AddSubgroup.closure {s, b}).index : ℤ) - 2 * u) • b ∈ AddSubgroup.zmultiples s ∧
      IsCoprime (((AddSubgroup.closure {s, b}).index : ℤ) - 2 * u)
        ((addOrderOf (LiftedTours.cls s b) : ℤ) - 2)

/-- **Eight neighbours, two steps in one class modulo a third, in rows**: this gives the four
cycles. -/
theorem isHamiltonDecomposableInto_of_hasDoubledRows [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s b : A} (hs : s ∈ S) (hb : b ∈ S)
    (rows : HasDoubledRows S s b) : IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨four, index, b2, g3, ⟨c, hc, ne, bc⟩, a, ha, gen, u, hu, wrap, co⟩ := rows
  exact isHamiltonDecomposableInto_of_doubled_rows eight neg hs ha hb hc four index gen g3 b2 bc ne
    hu wrap co

/-- `s` **has doubled columns**, along `a`: `s` has order 4 or more and 88 classes or more, `2 a` is
no multiple of `s`, and `s` and `a` generate a subgroup with an odd number `Q` of classes, 3 or
more. With a step `b` they generate the group, another step `c` differs from `b` by a multiple of
`s`, and `Q b` is `(Q - 2 u) a` up to a multiple of `s`, for some `u` from 0 to `Q`, where `Q - 2 u`
is prime to `G - 1` if `a` has order `G` modulo `s`. -/
def HasDoubledColumns (S : Finset A) (s a : A) : Prop :=
  4 ≤ addOrderOf s ∧ 88 ≤ (AddSubgroup.zmultiples s).index ∧ a + a ∉ AddSubgroup.zmultiples s ∧
    3 ≤ (AddSubgroup.closure {s, a}).index ∧ Odd (AddSubgroup.closure {s, a}).index ∧
    ∃ b ∈ S, AddSubgroup.closure {s, a, b} = ⊤ ∧
      (∃ c ∈ S, b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s) ∧
      ∃ u ≤ (AddSubgroup.closure {s, a}).index, (AddSubgroup.closure {s, a}).index • b -
        (((AddSubgroup.closure {s, a}).index : ℤ) - 2 * u) • a ∈ AddSubgroup.zmultiples s ∧
        IsCoprime (((AddSubgroup.closure {s, a}).index : ℤ) - 2 * u)
          ((addOrderOf (LiftedTours.cls s a) : ℤ) - 1)

/-- **Eight neighbours, two steps in one class modulo a third, in columns**: this gives the four
cycles. -/
theorem isHamiltonDecomposableInto_of_hasDoubledColumns [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s a : A} (hs : s ∈ S) (ha : a ∈ S)
    (columns : HasDoubledColumns S s a) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨four, index, a2, Q3, odd, b, hb, gen, ⟨c, hc, ne, bc⟩, u, hu, wrap, co⟩ := columns
  exact isHamiltonDecomposableInto_of_doubled_columns eight neg hs ha hb hc four index gen Q3 odd a2
    bc ne hu wrap co

/-- `s` **has one column**, along `a`: `s` has order 4 or more and `g q` classes, 88 or more, and
`s` and `a` generate the group. A step `b` is `g T` times `a` up to a multiple of `s`, where `T` is
prime to `q`, and another step `c` differs from `b` by a multiple of `s`. Here `g` is at least 2,
`q` at least 8, `2 T` at most `q - 2`, and `T` at least 2, or 1 if `g` is even. -/
def HasOneColumn (S : Finset A) (s a : A) : Prop :=
  4 ≤ addOrderOf s ∧ 88 ≤ (AddSubgroup.zmultiples s).index ∧ AddSubgroup.closure {s, a} = ⊤ ∧
    ∃ b ∈ S, (∃ c ∈ S, b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s) ∧
      ∃ g q T : ℕ, (AddSubgroup.zmultiples s).index = g * q ∧
        b - (g * T) • a ∈ AddSubgroup.zmultiples s ∧ T.Coprime q ∧ 2 ≤ g ∧ 8 ≤ q ∧
        (2 ≤ T ∨ T = 1 ∧ Even g) ∧ 2 * T + 2 ≤ q

/-- **Eight neighbours, two steps in one class modulo a third, and a fourth that reaches every
class**: this gives the four cycles. -/
theorem isHamiltonDecomposableInto_of_hasOneColumn [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s a : A} (hs : s ∈ S) (ha : a ∈ S)
    (column : HasOneColumn S s a) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨four, index, gen, b, hb, ⟨c, hc, ne, bc⟩, g, q, T, cl, hbT, co, g2, q8, T0, T2⟩ := column
  exact isHamiltonDecomposableInto_of_one_column eight neg hs ha hb hc four index gen cl bc ne hbT
    co g2 q8 T0 T2

/-- `s` **has a doubled sheet**, with rows along `b`: `s` has order 4 or more and 88 classes or
more, another step `c` differs from `b` by a multiple of `s`, and with a step `a` they generate the
group; `2 a`, `2 b`, `a - b` and `a + b` are no multiples of `s`. The subgroup of `s` and `b` has
`g ≥ 2` classes, and that of `s` and `a` has 5 or more, or 3 or more if `g = 2`; the two numbers are
not both even. -/
def HasDoubledSheet (S : Finset A) (s b : A) : Prop :=
  4 ≤ addOrderOf s ∧ 88 ≤ (AddSubgroup.zmultiples s).index ∧ b + b ∉ AddSubgroup.zmultiples s ∧
    2 ≤ (AddSubgroup.closure {s, b}).index ∧ (∃ c ∈ S, b ≠ c ∧ b - c ∈ AddSubgroup.zmultiples s) ∧
    ∃ a ∈ S, AddSubgroup.closure {s, a, b} = ⊤ ∧ a + a ∉ AddSubgroup.zmultiples s ∧
      a - b ∉ AddSubgroup.zmultiples s ∧ a + b ∉ AddSubgroup.zmultiples s ∧
      (5 ≤ (AddSubgroup.closure {s, a}).index ∨
        (AddSubgroup.closure {s, b}).index = 2 ∧ 3 ≤ (AddSubgroup.closure {s, a}).index) ∧
      (Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index)

/-- **Eight neighbours, two steps in one class modulo a third, on a sheet**: this gives the four
cycles. -/
theorem isHamiltonDecomposableInto_of_hasDoubledSheet [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s b : A} (hs : s ∈ S) (hb : b ∈ S)
    (sheet : HasDoubledSheet S s b) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨four, index, b2, g2, ⟨c, hc, ne, bc⟩, a, ha, gen, a2, ab, ab', h5, odd⟩ := sheet
  exact isHamiltonDecomposableInto_of_doubled_sheet eight neg hs ha hb hc four index gen a2 b2 ab
    ab' bc ne g2 h5 odd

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

/-- **What is left on large note clocks.** The group is cyclic, with more than 36 785 340 elements,
and the eight steps generate it. Then the graph splits into four Hamilton cycles, or no step has
room, no two steps go up together, no step fills alone the layers of an even one, no step has long
layers, no step has another as a multiple in the sense of `HasMultiple`, no step has a doubled class
in the sense of `HasDoubledClass`, doubled rows in that of `HasDoubledRows`, doubled columns in that
of `HasDoubledColumns`, one column in that of `HasOneColumn` or a doubled sheet in that of
`HasDoubledSheet`, no step has small layers, one of the steps has 88 classes or more, and each such
step shares a class. -/
theorem isHamiltonDecomposableInto_or_forall_sharesClass [Finite A] [IsAddCyclic A]
    [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) (large : 36785340 < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 ∨
      (∀ y ∈ S, ¬ HasRoom S y) ∧ (∀ x ∈ S, ∀ x' ∈ S, ¬ GoUpTogether S x x') ∧
        (∀ y ∈ S, ∀ b ∈ S, ¬ OneFills S y b) ∧ (∀ y ∈ S, ¬ LongLayers S y) ∧
        (∀ s ∈ S, ∀ y ∈ S, ¬ HasMultiple S s y) ∧ (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledClass S s b) ∧
        (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledRows S s b) ∧
        (∀ s ∈ S, ∀ a ∈ S, ¬ HasDoubledColumns S s a) ∧
        (∀ s ∈ S, ∀ a ∈ S, ¬ HasOneColumn S s a) ∧
        (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledSheet S s b) ∧ (∀ y ∈ S, ¬ SmallLayers S y) ∧
        (∃ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index) ∧
        ∀ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index → SharesClass S y := by
  have own := add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg
  refine or_iff_not_imp_left.2 fun h => ⟨fun y hy room => h
    (isHamiltonDecomposableInto_of_hasRoom eight zero neg gen hy room), fun x hx x' hx' up => h
    (isHamiltonDecomposableInto_of_goUpTogether eight zero neg gen hx hx' up), fun y hy b hb f => h
    (isHamiltonDecomposableInto_of_oneFills eight zero neg gen hy hb f), fun y hy long => h
    (isHamiltonDecomposableInto_of_longLayers eight zero neg gen hy long), fun s hs y hy mult => h
    (isHamiltonDecomposableInto_of_hasMultiple eight neg gen own hs hy mult), fun s hs b hb two => h
    (isHamiltonDecomposableInto_of_hasDoubledClass eight neg own hs hb two), fun s hs b hb r => h
    (isHamiltonDecomposableInto_of_hasDoubledRows eight neg hs hb r), fun s hs a ha r => h
    (isHamiltonDecomposableInto_of_hasDoubledColumns eight neg hs ha r), fun s hs a ha r => h
    (isHamiltonDecomposableInto_of_hasOneColumn eight neg hs ha r), fun s hs b hb r => h
    (isHamiltonDecomposableInto_of_hasDoubledSheet eight neg hs hb r), fun y hy small => h
    (isHamiltonDecomposableInto_of_smallLayers eight zero neg gen hy small), ?_, fun y hy index =>
    (isHamiltonDecomposableInto_or_sharesClass eight neg gen own hy index).resolve_left h⟩
  by_contra hh
  push Not at hh
  exact h (isHamiltonDecomposableInto_of_large_cyclic eight neg gen (t := 87)
    (fun u hu => Nat.le_of_lt_succ (hh u hu)) (by omega))

/-- **The statement that is left**, on a note clock of `n` notes: no step has room, no two steps go
up together, no step fills alone the layers of an even one, no step has long layers, no step has
another as a multiple (`HasMultiple`), a doubled class (`HasDoubledClass`), doubled rows
(`HasDoubledRows`), doubled columns (`HasDoubledColumns`), one column (`HasOneColumn`) or a doubled
sheet (`HasDoubledSheet`), no step has small layers, some step has 88 classes or more, and each such
step shares a class. -/
def SharedClassStatement (n : ℕ) : Prop :=
  ∀ S : Finset (ZMod n), S.card = 8 → 0 ∉ S → (∀ x ∈ S, -x ∈ S) →
    AddSubgroup.closure (S : Set (ZMod n)) = ⊤ →
    (∀ y ∈ S, ¬ HasRoom S y) → (∀ x ∈ S, ∀ x' ∈ S, ¬ GoUpTogether S x x') →
    (∀ y ∈ S, ∀ b ∈ S, ¬ OneFills S y b) → (∀ y ∈ S, ¬ LongLayers S y) →
    (∀ s ∈ S, ∀ y ∈ S, ¬ HasMultiple S s y) → (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledClass S s b) →
    (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledRows S s b) →
    (∀ s ∈ S, ∀ a ∈ S, ¬ HasDoubledColumns S s a) →
    (∀ s ∈ S, ∀ a ∈ S, ¬ HasOneColumn S s a) → (∀ s ∈ S, ∀ b ∈ S, ¬ HasDoubledSheet S s b) →
    (∀ y ∈ S, ¬ SmallLayers S y) →
    (∃ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index) →
    (∀ y ∈ S, 88 ≤ (AddSubgroup.zmultiples y).index → SharesClass S y) →
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4

/-- **Eight neighbours on large note clocks, reduced** to steps that share a class. -/
theorem isHamiltonDecomposableInto_of_sharedClassStatement {n : ℕ} (large : 36785340 < n)
    (H : SharedClassStatement n) {S : Finset (ZMod n)} (eight : S.card = 8) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 := by
  have : NeZero n := ⟨by omega⟩
  rcases isHamiltonDecomposableInto_or_forall_sharesClass eight zero neg gen
    (by rwa [Nat.card_zmod]) with h | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exacts [h, H S eight zero neg gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12]

end EightSteps
