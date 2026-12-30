module

public import MusicConjectures.Chords.BCIMarkedNotes
public import KnownResultsPaperLib.Combinatorics.Additive.CyclicDifferenceSets

/-!
# Chords whose web keeps the pairs of notes at half an octave, with a group 2-transitive on them

`A` is a chord on `n = 2 w` notes, `h = w` is half an octave, and `π : ZMod n →+* ZMod w` the
reduction modulo `w`: its classes are the *pairs* `{x, x + h}`. `G` is a group of symmetries
`(a, b)` of the web of `A` (`a` on the notes, `b` on the blocks) that carries pairs to pairs, and
two different pairs to any two different pairs.

`exists_isHalfChord`: if `w` is 2 modulo 4 and has only trivial difference sets, then `A` is kept by
`x ↦ x + h`, or `|A| ≤ 1`, or `|A| ≥ n - 1`, or `A` is a *half chord* (`IsHalfChord`): each pair but
one has exactly one note of `A`, the last one has none or two, and the intervals `d` and `d + h`
occur the same number of times in `A`, except for `d` = `0`, `h`.

`IsHalfChord.of_web`: an isomorphism of webs that carries pairs to pairs carries half chords to
half chords. The signs `sgn` of a half chord on 60 notes (1 if `x` is in `A`, `-1` if `x + h` is)
give the rows of a conference matrix of order 30: `BCIConference.lean`.

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8, lemma 7.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset ZMod

section Pairs

variable {n w : ℕ} [NeZero n] {π : ZMod n →+* ZMod w} {h : ZMod n}

/-- The classes of `π` are the pairs `{x, x + h}`. -/
structure PairMap (π : ZMod n →+* ZMod w) (h : ZMod n) : Prop where
  ker : ∀ x, π x = 0 ↔ x = 0 ∨ x = h
  ne : h ≠ 0

namespace PairMap

variable (hπ : PairMap π h)
include hπ

omit [NeZero n] in
theorem map_half : π h = 0 := (hπ.ker h).2 (.inr rfl)

omit [NeZero n] in
theorem add_self : h + h = 0 := by
  rcases (hπ.ker (h + h)).1 (by rw [map_add, hπ.map_half, add_zero]) with h1 | h1
  · exact h1
  · exact absurd (by simpa using h1) hπ.ne

omit [NeZero n] in
theorem neg_half : -h = h := neg_eq_of_add_eq_zero_left hπ.add_self

omit [NeZero n] in
theorem add_add (x : ZMod n) : x + h + h = x := by rw [add_assoc, hπ.add_self, add_zero]

omit [NeZero n] in
theorem map_add_half (x : ZMod n) : π (x + h) = π x := by rw [map_add, hπ.map_half, add_zero]

omit [NeZero n] in
theorem eq_iff {x y : ZMod n} : π x = π y ↔ x = y ∨ x = y + h := by
  rw [← sub_eq_zero, ← map_sub, hπ.ker, sub_eq_zero, sub_eq_iff_eq_add, add_comm h]

omit [NeZero n] in
/-- A bijection that carries pairs to pairs. -/
theorem apply_add_half {a : Equiv.Perm (ZMod n)} (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    (x : ZMod n) : a (x + h) = a x + h := by
  rcases hπ.eq_iff.1 ((ha (x + h) x).1 (hπ.map_add_half x)) with h1 | h1
  · exact absurd (by simpa using a.injective h1) hπ.ne
  · exact h1

/-- A sum over the notes. -/
theorem sum_eq [NeZero w] (F : ZMod n → ℤ) (hF : ∀ x, F (x + h) = F x) :
    ∃ s : ZMod w → ZMod n, (∀ r, π (s r) = r) ∧ ∑ x, F x = 2 * ∑ r, F (s r) := by
  classical
  have hs := ZMod.ringHom_surjective π
  refine ⟨Function.surjInv hs, Function.surjInv_eq hs, ?_⟩
  rw [← sum_fiberwise_of_maps_to (g := π) (t := univ) fun x _ => mem_univ _, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h1 : (univ.filter fun x => π x = r) =
      {Function.surjInv hs r, Function.surjInv hs r + h} := by
    ext x
    conv_lhs => rw [mem_filter, ← Function.surjInv_eq hs r, hπ.eq_iff]
    simp
  rw [h1, sum_pair (by simpa using hπ.ne), hF, two_mul]

end PairMap

/-! ### Signs -/

/-- `1` if only `x` is in `A`, `-1` if only `x + h` is, `0` if both are or none is. -/
def sgn (h : ZMod n) (A : Finset (ZMod n)) (x : ZMod n) : ℤ := ind A x - ind A (x + h)

theorem diffCount_neg (A : Finset (ZMod n)) (d : ZMod n) : diffCount A (-d) = diffCount A d := by
  have h1 := card_blocks A 0 d
  have h2 := card_blocks A d 0
  rw [sub_zero] at h1
  rw [zero_sub] at h2
  rw [← h1, ← h2]
  congr 1
  ext z
  simp [and_comm]

omit [NeZero n] in
theorem PairMap.sgn_add (hπ : PairMap π h) (A : Finset (ZMod n)) (x : ZMod n) :
    sgn h A (x + h) = -sgn h A x := by
  rw [sgn, sgn, hπ.add_add]; ring

/-- The correlations of the signs. -/
theorem PairMap.sum_sgn_mul (hπ : PairMap π h) (A : Finset (ZMod n)) (d : ZMod n) :
    ∑ x, sgn h A (x + d) * sgn h A x = 2 * (diffCount A d - diffCount A (d + h) : ℤ) := by
  have e1 : _ = (diffCount A d : ℤ) := sum_ind_mul A d
  have e2 : _ = (diffCount A (d + h) : ℤ) := sum_ind_mul A (d + h)
  have e3 : ∑ x, ind A (x + d + h) * ind A (x + h) = diffCount A d := by
    rw [← e1, ← Equiv.sum_comp (Equiv.addRight h) fun x => ind A (x + d) * ind A x]
    exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, add_right_comm]
  have e4 : ∑ x, ind A (x + d) * ind A (x + h) = diffCount A (d + h) := by
    rw [← e2, ← Equiv.sum_comp (Equiv.addRight h) fun x => ind A (x + (d + h)) * ind A x]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [show x + h + (d + h) = x + d + h + h by ring, hπ.add_add]
  simp_rw [← add_assoc] at e2
  have e5 : ∀ x, sgn h A (x + d) * sgn h A x = ind A (x + d) * ind A x -
      ind A (x + d + h) * ind A x + ind A (x + d + h) * ind A (x + h) -
        ind A (x + d) * ind A (x + h) := fun x => by rw [sgn, sgn]; ring
  simp_rw [e5, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, e1, e2, e3, e4]
  ring

/-! ### Half chords -/

/-- Each pair has exactly one note of `A`, except the pair of `r`, which has none or two; `d` and
`d + h` occur the same number of times as an interval of `A`, except for `d` = `0`, `h`. -/
structure IsHalfChord (π : ZMod n →+* ZMod w) (h : ZMod n) (A : Finset (ZMod n)) (r : ZMod n) :
    Prop where
  one : ∀ x, π x ≠ π r → (x + h ∈ A ↔ x ∉ A)
  other : ∀ x, π x = π r → (x + h ∈ A ↔ x ∈ A)
  diff : ∀ d, π d ≠ 0 → diffCount A (d + h) = diffCount A d

/-- **An isomorphism of webs that carries pairs to pairs carries half chords to half chords.** -/
theorem IsHalfChord.of_web (hπ : PairMap π h) {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ B) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    {r : ZMod n} (hA : IsHalfChord π h A r) : ∃ r', IsHalfChord π h B r' := by
  have hah := hπ.apply_add_half ha
  -- the pairs with none or two notes
  have key : ∀ x z, (z - x + h ∈ A ↔ z - x ∈ A) ↔ (b z - a x + h ∈ B ↔ b z - a x ∈ B) := by
    intro x z
    have e : ∀ u v : ZMod n, u - v + h = u - (v + h) := fun u v => by
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (u - v), hπ.neg_half]
    rw [e, e, ← hah, ← hw, ← hw]
  have hA' : ∀ v, (v + h ∈ A ↔ v ∈ A) ↔ π v = π r := fun v => by
    by_cases hv : π v = π r
    · exact iff_of_true (hA.other v hv) hv
    · refine iff_of_false (fun h1 => ?_) hv
      have := hA.one v hv
      tauto
  set r' := b r - a 0 with hr'
  have hB : ∀ v, (v + h ∈ B ↔ v ∈ B) ↔ π v = π r' := fun v => by
    -- the block `r` meets the pairs of `0` only in none or two notes
    have h1 : ∀ x, (b r - a x + h ∈ B ↔ b r - a x ∈ B) ↔ π x = 0 := fun x => by
      rw [← key, hA', map_sub, sub_eq_self]
    have h2 := h1 (a.symm (b r - v))
    rw [Equiv.apply_symm_apply, sub_sub_cancel] at h2
    rw [h2]
    have h3 := ha (a.symm (b r - v)) 0
    rw [map_zero, Equiv.apply_symm_apply] at h3
    rw [h3, hr', map_sub, map_sub]
    constructor
    · intro h4; rw [← h4]; ring
    · intro h4; rw [h4]; ring
  refine ⟨r', fun x hx => ?_, fun x hx => (hB x).2 hx, fun d hd => ?_⟩
  · have := (hB x).not.2 hx
    tauto
  · obtain ⟨y, hy⟩ := a.surjective (a 0 + d)
    have h1 := WebIso.diffCount_eq hw 0 y
    have h2 := WebIso.diffCount_eq hw 0 (y + h)
    rw [hah, hy, sub_zero] at h2
    rw [hy, sub_zero, add_sub_cancel_left] at h1
    rw [show a 0 + d + h - a 0 = d + h by ring] at h2
    rw [← h1, ← h2]
    refine hA.diff y fun h3 => hd ?_
    have h4 := (ha y 0).1 (by rw [h3, map_zero])
    rw [hy, map_add] at h4
    simpa using h4

/-- **A half chord on `2 w` notes, `w` = 2 modulo 4, writes `w - 1` as a sum of two squares.** These
are the sums of the signs over two classes modulo 4. -/
theorem IsHalfChord.exists_sq_add_sq (hπ : PairMap π h) (hw4 : w % 4 = 2) (hn : n = 2 * w)
    {A : Finset (ZMod n)} {r : ZMod n} (hA : IsHalfChord π h A r) :
    ∃ s t : ℤ, s ^ 2 + t ^ 2 = w - 1 := by
  classical
  have h4 : 4 ∣ n := by omega
  let ψ := ZMod.castHom h4 (ZMod 4)
  have hψh : ψ h = 2 := by
    have h1 : n ∣ 2 * h.val := by
      rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add, ZMod.natCast_zmod_val, hπ.add_self]
    have h2 := ZMod.val_lt h
    have h3 : h.val ≠ 0 := (ZMod.val_ne_zero h).2 hπ.ne
    have h5 : h.val = w := by
      obtain ⟨c, hc⟩ := h1
      have : c < 2 := by by_contra! hc2; have := Nat.mul_le_mul_left n hc2; omega
      interval_cases c <;> omega
    rw [← ZMod.natCast_zmod_val h, map_natCast, h5, ← Nat.div_add_mod w 4, hw4]
    push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; ring
  let g := sgn h A
  let F : ZMod 4 → ℤ := fun i => ∑ x with ψ x = i, g x
  have hF : ∀ i, F (i + 2) = -F i := fun i => by
    rw [← sum_neg_distrib]
    symm
    refine sum_equiv (Equiv.addRight h) (fun x => ?_) fun x _ => ?_
    · simp [hψh]
    · rw [Equiv.coe_addRight]; exact (hπ.sgn_add A x).symm
  -- the correlations
  have hc : ∀ d, ψ d = 0 → d ≠ 0 → ∑ x, g (x + d) * g x = 0 := fun d hd hd0 => by
    have h1 : π d ≠ 0 := fun h1 => by
      rcases (hπ.ker d).1 h1 with h2 | h2
      · exact hd0 h2
      · rw [h2, hψh] at hd; exact absurd hd (by decide)
    rw [hπ.sum_sgn_mul, hA.diff d h1]; ring
  have hc0 : ∑ x, g x * g x = 2 * (w - 1) := by
    have h1 : ∀ x, g x * g x = 1 - if x ∈ ({r, r + h} : Finset (ZMod n)) then 1 else 0 :=
        fun x => by
      have h2 : x ∈ ({r, r + h} : Finset (ZMod n)) ↔ π x = π r := by
        rw [mem_insert, mem_singleton, hπ.eq_iff]
      by_cases hx : π x = π r
      · have := hA.other x hx
        rw [ite_eq_left (h2.2 hx)]
        by_cases hxA : x ∈ A <;> simp [g, sgn, ind, hxA, this]
      · have := hA.one x hx
        rw [ite_eq_right (h2.not.2 hx)]
        by_cases hxA : x ∈ A <;> simp [g, sgn, ind, hxA, this]
    simp_rw [h1, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter]
    rw [card_pair (by simpa using hπ.ne), sum_const, card_univ, ZMod.card, hn]
    push_cast [nsmul_eq_mul]
    ring
  -- the squares of the sums over the classes
  have hsq : ∑ i, F i * F i = 2 * (w - 1) := by
    have h1 : ∀ i, F i * F i = ∑ x with ψ x = i, ∑ y, if ψ y = ψ x then g y * g x else 0 :=
      fun i => by
        rw [mul_comm, sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2, ← sum_filter, mul_comm, sum_mul]
    simp_rw [h1]
    rw [sum_fiberwise]
    have h2 : ∀ x, (∑ y, if ψ y = ψ x then g y * g x else 0) =
        ∑ d, if ψ d = 0 then g (x + d) * g x else 0 := fun x => by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      exact sum_congr rfl fun d _ => by simp
    simp_rw [h2]
    rw [sum_comm, sum_eq_single 0]
    · simpa using hc0
    · intro d _ hd
      by_cases h3 : ψ d = 0
      · simpa [h3] using hc d h3 hd
      · simp [h3]
    · simp
  refine ⟨F 0, F 1, ?_⟩
  have e2 : F 2 = -F 0 := by simpa using hF 0
  have e3 : F 3 = -F 1 := hF 1
  have h5 : ∑ i, F i * F i = F 0 * F 0 + F 1 * F 1 + F 2 * F 2 + F 3 * F 3 := Fin.sum_univ_four _
  rw [h5, e2, e3] at hsq
  linarith

/-! ### The lemma -/

variable [NeZero w] {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-- **A group 2-transitive on the pairs.** -/
theorem exists_isHalfChord (hπ : PairMap π h) (hw4 : w % 4 = 2) (hw2 : 2 < w) (hn : n = 2 * w)
    (htriv : OnlyTrivialDifferenceSets w) (ht : ∃ t : ZMod n, π t ≠ 0 ∧ t + h = -t)
    {A : Finset (ZMod n)} (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p q p' q', π p ≠ π q → π p' ≠ π q' →
      ∃ g ∈ G, π (g.1 p) = π p' ∧ π (g.1 q) = π q')
    (hper : ¬ ∀ x, x + h ∈ A ↔ x ∈ A) (h1 : 1 < #A) (h1' : #A < n - 1) :
    ∃ r, IsHalfChord π h A r := by
  classical
  have hsurj := ZMod.ringHom_surjective π
  -- all the intervals other than `0`, `h` occur the same number of times
  obtain ⟨c, hc⟩ : ∃ c, ∀ d, π d ≠ 0 → diffCount A d = c := by
    obtain ⟨t, ht0, ht⟩ := ht
    refine ⟨diffCount A t, fun d hd => ?_⟩
    obtain ⟨g, hg, g0, gd⟩ := h2 0 d 0 t (by rw [map_zero]; exact hd.symm)
      (by rw [map_zero]; exact ht0.symm)
    have h3 := WebIso.diffCount_eq (hA hg) 0 d
    rw [sub_zero] at h3
    rw [h3]
    have h4 : π (g.1 d - g.1 0) = π t := by rw [map_sub, g0, gd, map_zero, sub_zero]
    rcases hπ.eq_iff.1 h4 with h5 | h5
    · rw [h5]
    · rw [h5, ht, diffCount_neg]
  have hdiff : ∀ d, π d ≠ 0 → diffCount A (d + h) = diffCount A d := fun d hd => by
    rw [hc d hd, hc _ (by rwa [hπ.map_add_half])]
  -- the number of notes of each pair
  let N : ZMod w → ℕ := fun s => #(A.filter fun u => π u = s)
  have hN2 : ∀ x, N (π x) = (if x ∈ A then 1 else 0) + if x + h ∈ A then 1 else 0 := fun x => by
    have : (A.filter fun u => π u = π x) = ({x, x + h} : Finset (ZMod n)).filter (· ∈ A) := by
      ext u; simp only [mem_filter, mem_insert, mem_singleton, hπ.eq_iff]; tauto
    change #(A.filter fun u => π u = π x) = _
    rw [this, card_filter, sum_pair (by simpa using hπ.ne)]
  have hN : ∀ z p, N (π z - π p) = #(univ.filter fun y => π y = π p ∧ z - y ∈ A) := fun z p => by
    refine card_bij (fun u _ => z - u) (fun u hu => ?_) (fun u _ u' _ h => sub_right_injective h)
      fun y hy => ⟨z - y, ?_, sub_sub_cancel _ _⟩
    · rw [mem_filter] at hu
      rw [mem_filter, map_sub, hu.2, sub_sub_cancel, sub_sub_cancel]
      exact ⟨mem_univ _, rfl, hu.1⟩
    · rw [mem_filter] at hy
      rw [mem_filter, map_sub, hy.2.1]
      exact ⟨hy.2.2, rfl⟩
  have hNg : ∀ g ∈ G, ∀ z p, N (π (g.2 z) - π (g.1 p)) = N (π z - π p) := fun g hg z p => by
    rw [hN, hN]
    symm
    refine card_bij (fun y _ => g.1 y) (fun y hy => ?_) (fun y _ y' _ h => g.1.injective h)
      fun y hy => ⟨g.1.symm y, ?_, by simp⟩
    · rw [mem_filter] at hy ⊢
      exact ⟨mem_univ _, (hG g hg _ _).1 hy.2.1, (hA hg y z).1 hy.2.2⟩
    · rw [mem_filter] at hy ⊢
      refine ⟨mem_univ _, (hG g hg _ _).2 (by simpa using hy.2.1), (hA hg _ z).2 ?_⟩
      simpa using hy.2.2
  let T : ℕ → Finset (ZMod w) := fun s => univ.filter fun r => N r = s
  have hT : ∀ s, #(T s) ≤ 1 ∨ w - 1 ≤ #(T s) := by
    intro s
    -- the blocks that meet two pairs in `s` notes
    have h3 : ∀ p q, #(univ.filter fun z : ZMod n => N (π z - π p) = s ∧ N (π z - π q) = s) =
        2 * diffCount (T s) (π q - π p) := fun p q => by
      rw [← card_blocks]
      have h4 := card_eq_sum_card_fiberwise (f := π)
        (s := univ.filter fun z : ZMod n => N (π z - π p) = s ∧ N (π z - π q) = s)
        (t := univ.filter fun z => z - π p ∈ T s ∧ z - π q ∈ T s)
        (fun z hz => by simpa [T] using hz)
      rw [h4, sum_const_nat (m := 2), mul_comm]
      intro r hr
      obtain ⟨x, rfl⟩ := hsurj r
      rw [show ((univ.filter fun z : ZMod n => N (π z - π p) = s ∧ N (π z - π q) = s).filter
        fun z => π z = π x) = {x, x + h} by
          ext u
          rw [mem_insert, mem_singleton, ← hπ.eq_iff, mem_filter]
          refine ⟨fun h5 => h5.2, fun h5 => ⟨?_, h5⟩⟩
          rw [mem_filter, h5]
          simpa [T] using hr]
      exact card_pair (by simpa using hπ.ne)
    have hw1 : π 1 ≠ 0 := by
      rw [map_one]
      have : Fact (1 < w) := ⟨by omega⟩
      exact one_ne_zero
    refine htriv (T s) _ (diffCount (T s) 1) ⟨ZMod.card w, rfl, fun d hd => ?_⟩
    obtain ⟨d, rfl⟩ := hsurj d
    obtain ⟨g, hg, g0, gd⟩ := h2 0 d 0 1 (by rw [map_zero]; exact hd.symm)
      (by rw [map_zero]; exact hw1.symm)
    have h4 := h3 0 d
    have h5 := h3 0 1
    rw [map_zero, sub_zero] at h4 h5
    rw [map_one] at h5
    have e0 : ∀ z, N (π (g.2 z) - 0) = N (π z - 0) := fun z => by
      have := hNg g hg z 0
      rwa [g0, map_zero] at this
    have ed : ∀ z, N (π (g.2 z) - 1) = N (π z - π d) := fun z => by
      have := hNg g hg z d
      rwa [gd, map_one] at this
    simp only [sub_zero] at e0
    refine Nat.eq_of_mul_eq_mul_left two_pos (h4.symm.trans (Eq.trans ?_ h5))
    refine card_bij (fun z _ => g.2 z) (fun z hz => ?_) (fun y _ y' _ h => g.2.injective h)
      fun z hz => ⟨g.2.symm z, ?_, by simp⟩
    · simp only [mem_filter, sub_zero, e0, ed] at hz ⊢
      exact ⟨mem_univ _, hz.2⟩
    · simp only [mem_filter, sub_zero, ← e0 (g.2.symm z), ← ed (g.2.symm z),
        Equiv.apply_symm_apply] at hz ⊢
      exact ⟨mem_univ _, hz.2⟩
  have hNle : ∀ r, N r = 0 ∨ N r = 1 ∨ N r = 2 := fun r => by
    obtain ⟨x, rfl⟩ := hsurj r
    rw [hN2]; split_ifs <;> simp
  have hsum1 : #(T 0) + #(T 1) + #(T 2) = w := by
    have h3 : ∑ r : ZMod w, ((if N r = 0 then 1 else 0) + (if N r = 1 then 1 else 0) +
        if N r = 2 then 1 else 0) = ∑ r : ZMod w, 1 := sum_congr rfl fun r _ => by
      rcases hNle r with h4 | h4 | h4 <;> simp [h4]
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter,
      ← card_eq_sum_ones, card_univ, ZMod.card] at h3
    exact h3
  have hsum2 : #(T 1) + 2 * #(T 2) = #A := by
    have h3 : ∑ r : ZMod w, ((if N r = 1 then 1 else 0) + 2 * if N r = 2 then 1 else 0) =
        ∑ r : ZMod w, N r := sum_congr rfl fun r _ => by
      rcases hNle r with h4 | h4 | h4 <;> simp [h4]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter] at h3
    rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => by simp]
    exact h3
  have hone : ∀ x, N (π x) = 1 ↔ (x + h ∈ A ↔ x ∉ A) := fun x => by
    rw [hN2]; split_ifs <;> simp_all
  have hnone : ∀ x, N (π x) ≠ 1 ↔ (x + h ∈ A ↔ x ∈ A) := fun x => by
    rw [hN2]; split_ifs <;> simp_all
  have h10 : #(T 1) ≠ 0 := fun h3 => hper fun x => (hnone x).1 fun h4 => by
    rw [card_eq_zero] at h3
    exact notMem_empty (π x) (h3 ▸ by simpa [T] using h4)
  -- a pair without exactly one note
  have h1w : #(T 1) ≠ w := by
    intro h3
    have h4 : ∀ x, x + h ∈ A ↔ x ∉ A := fun x => (hone x).1 (by
      have h5 : T 1 = univ := (card_eq_iff_eq_univ _).1 (h3.trans (ZMod.card w).symm)
      have := h5 ▸ mem_univ (π x)
      simpa [T] using this)
    have hs : ∀ x, sgn h A x = 1 ∨ sgn h A x = -1 := fun x => by
      by_cases hx : x ∈ A <;> simp [sgn, ind, h4, hx]
    have h0 : ∀ d, π d ≠ 0 → ∑ x, sgn h A (x + d) * sgn h A x = 0 := fun d hd => by
      rw [hπ.sum_sgn_mul, hdiff d hd]; ring
    have hk : ∀ k : ℕ, 0 < k → k < w → π k ≠ 0 := fun k h5 h6 h7 => by
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h7
      exact absurd (Nat.le_of_dvd h5 h7) (by omega)
    let F : ZMod n → ℤ := fun x =>
      (sgn h A x + sgn h A (x + 1)) * (sgn h A x + sgn h A (x + 2))
    have hF : ∀ x, F (x + h) = F x := fun x => by
      simp only [F, add_right_comm x h, hπ.sgn_add]; ring
    obtain ⟨s, -, hsF⟩ := hπ.sum_eq F hF
    have h4F : ∀ x, (4 : ℤ) ∣ F x := fun x => by
      rcases hs x with e1 | e1 <;> rcases hs (x + 1) with e2 | e2 <;>
        rcases hs (x + 2) with e3 | e3 <;> simp only [F, e1, e2, e3] <;> decide
    have hFs : ∑ x, F x = n := by
      have e1 := h0 1 (by simpa using hk 1 one_pos (by omega))
      have e2 := h0 2 (by simpa using hk 2 two_pos (by omega))
      have e3 : ∑ x, sgn h A (x + 2) * sgn h A (x + 1) = 0 := by
        rw [← e1, ← Equiv.sum_comp (Equiv.addRight 1) fun x => sgn h A (x + 1) * sgn h A x]
        exact sum_congr rfl fun x _ => by
          simp only [Equiv.coe_addRight, add_assoc, one_add_one_eq_two]
      have e4 : ∀ x, F x = 1 + sgn h A (x + 2) * sgn h A x + sgn h A (x + 1) * sgn h A x +
          sgn h A (x + 2) * sgn h A (x + 1) := fun x => by
        have : sgn h A x * sgn h A x = 1 := by rcases hs x with e | e <;> rw [e] <;> norm_num
        simp only [F]; linear_combination this
      simp_rw [e4, sum_add_distrib, e1, e2, e3]
      simp [ZMod.card]
    obtain ⟨m, hm⟩ := dvd_sum (s := univ) fun r _ => h4F (s r)
    rw [hm, hFs, hn] at hsF
    push_cast at hsF
    omega
  have h1w' : #(T 1) = w - 1 := by
    have hw6 : 6 ≤ w := by omega
    clear hw4
    rcases hT 0 with e0 | e0 <;> rcases hT 1 with e1 | e1 <;> rcases hT 2 with e2 | e2 <;> omega
  obtain ⟨r, hr⟩ : ∃ r, univ.filter (fun r => N r ≠ 1) = {r} := card_eq_one.1 (by
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod w))) (fun r => N r = 1)
    rw [card_univ, ZMod.card] at this
    have h3 : #(T 1) + #(univ.filter fun r => ¬ N r = 1) = w := this
    change #(univ.filter fun r => ¬ N r = 1) = 1
    omega)
  have hr' : ∀ s, N s ≠ 1 ↔ s = r := fun s => by
    rw [← mem_singleton, ← hr]; simp
  obtain ⟨r, rfl⟩ := hsurj r
  exact ⟨r, fun x hx => (hone x).1 (not_not.1 fun h3 => hx ((hr' _).1 h3)),
    fun x hx => (hnone x).1 ((hr' _).2 hx), hdiff⟩

end Pairs

/-- The intervals of `A` in a class modulo `m`, from the numbers of notes in the classes. -/
theorem sum_diffCount_class_mod {n m : ℕ} [NeZero n] [NeZero m] (ρ : ZMod n →+* ZMod m)
    (A : Finset (ZMod n)) (r : ZMod m) :
    ∑ d with ρ d = r, (diffCount A d : ℤ) =
      ∑ c, (pieceCard ρ A (c + r) : ℤ) * pieceCard ρ A c := by
  let E : ZMod m → ℤ := fun r => pieceCard ρ A r
  change _ = ∑ c, E (c + r) * E c
  have h2 : ∀ d, (diffCount A d : ℤ) = ∑ x, ind A (x + d) * ind A x := fun d =>
    (sum_ind_mul A d).symm
  have h3 : ∀ r, E r = ∑ x, if ρ x = r then ind A x else 0 := fun r => by
    simp only [E, pieceCard, ← filter_filter, ind, ← sum_filter]
    simp [filter_filter, and_comm]
  simp_rw [h2]
  rw [sum_comm]
  have h4 : ∀ x, ∑ d with ρ d = r, ind A (x + d) * ind A x = E (ρ x + r) * ind A x := fun x => by
    rw [h3, ← sum_mul, sum_filter, ← Equiv.sum_comp (Equiv.addLeft x)
      (fun y => if ρ y = ρ x + r then ind A y else 0)]
    simp [map_add]
  rw [sum_congr rfl fun x _ => h4 x, ← sum_fiberwise univ ρ]
  refine sum_congr rfl fun c _ => ?_
  rw [h3 c, mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => ρ x = c)
    (fun x => E (c + r) * if ρ x = c then ind A x else 0)]
  rw [sum_eq_zero (s := univ.filter fun x => ¬ ρ x = c) fun x hx => by
    simp [(mem_filter.1 hx).2], add_zero]
  exact sum_congr rfl fun x hx => by simp [(mem_filter.1 hx).2]

end OrbitCover.Squarefree
