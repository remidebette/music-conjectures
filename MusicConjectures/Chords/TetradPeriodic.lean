module

public import MusicConjectures.Chords.SmallOrder
public import MusicConjectures.Chords.TetradClasses

/-!
# Four-note chords that repeat when shifted

A chord of four notes can be left in place by a transposition other than 0, like the diminished
seventh chord on 12 degrees. Then the transposition by half the note clock `h` leaves it in place
too, and up to a transposition the chord is `{0, h, b, b + h}`.

**The nerve of its cover determines such a chord up to an affine map, on every number of degrees**
(`settled_of_period`). This is the part on chords with a period of the theorem of H. Koike and
I. Kovács ("Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
arXiv:1212.3208, Theorem 1.1, p. 2), by a direct proof, which does not need that 8 does not divide
the number of degrees.

* A nerve isomorphism sends a chord with a period to a chord with a period: two degrees carry the
  same block on one side when they do on the other.
* It keeps the number of degrees that can be reached from 0. On a cyclic group this number gives the
  set of these degrees, and so `b` up to a unit and up to half the note clock.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- If `Y` sends the intervals of a set `S` into a subgroup `H`, it sends there the intervals that
`S` generates. -/
theorem sub_mem_of_mem_closure {S : Set (ZMod n)} {H : AddSubgroup (ZMod n)} {Y : ZMod n → ZMod n}
    (h : ∀ a ∈ S, ∀ x, Y (x + a) - Y x ∈ H) :
    ∀ d ∈ AddSubgroup.closure S, ∀ x, Y (x + d) - Y x ∈ H := by
  intro d hd
  induction hd using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => intro x; rw [add_zero, sub_self]; exact H.zero_mem
  | add d d' _ _ ih ih' =>
    intro x
    have := H.add_mem (ih' (x + d)) (ih x)
    rwa [sub_add_sub_cancel, add_assoc] at this
  | neg d _ ih =>
    intro x
    have := H.neg_mem (ih (x + -d))
    rwa [neg_add_cancel_right, neg_sub] at this

/-- Then `S` generates no more intervals than there are in `H`. -/
theorem card_closure_le {S : Set (ZMod n)} {H : AddSubgroup (ZMod n)} {Y : ZMod n → ZMod n}
    (hinj : Function.Injective Y) (h : ∀ a ∈ S, ∀ x, Y (x + a) - Y x ∈ H) :
    Nat.card (AddSubgroup.closure S) ≤ Nat.card H :=
  Nat.card_le_card_of_injective
    (fun d => ⟨Y (0 + d.1) - Y 0, sub_mem_of_mem_closure h d.1 d.2 0⟩) fun _ _ hdd =>
      Subtype.ext (add_left_cancel (hinj (sub_left_injective (congrArg Subtype.val hdd))))

omit [NeZero n] in
/-- A nerve isomorphism sends the degrees reached from `0` by the notes of `A` to degrees reached
from the image of `0` by the notes of `B`. -/
theorem sub_mem_closure_of_nerveIso {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h0A : (0 : ZMod n) ∈ A) (e : Equiv.Perm (ZMod n))
    (he : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) :
    ∀ d ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ x,
      e (x + d) - e x ∈ AddSubgroup.closure (B : Set (ZMod n)) := by
  choose Y hY using blocks_of_nerveIso hAB e he
  refine sub_mem_of_mem_closure fun a ha x => ?_
  have h₁ := AddSubgroup.subset_closure (mem_coe.mpr (rename_mem hY (x + a) h0A))
  have h₂ := AddSubgroup.subset_closure (mem_coe.mpr (rename_mem hY (x + a) (mem_coe.mp ha)))
  have := AddSubgroup.sub_mem _ h₂ h₁
  rwa [sub_zero, add_sub_cancel_right, sub_sub_sub_cancel_left] at this

/-- As many degrees are reached on both sides. -/
theorem card_closure_le_of_nerveIso {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h0A : (0 : ZMod n) ∈ A) (h : NerveIso A B) :
    Nat.card (AddSubgroup.closure (A : Set (ZMod n))) ≤
      Nat.card (AddSubgroup.closure (B : Set (ZMod n))) := by
  obtain ⟨e, he⟩ := h
  exact card_closure_le e.injective fun a ha =>
    sub_mem_closure_of_nerveIso hAB h0A e he a (AddSubgroup.subset_closure ha)

/-- A chord of four notes whose blocks repeat contains, with each note, the note half the note clock
away. -/
theorem exists_half_period {A : Finset (ZMod n)} (hA : A.card = 4)
    (h : ¬ Function.Injective fun x : ZMod n => A.image (x - ·)) :
    ∃ o : ZMod n, o ≠ 0 ∧ 2 * o = 0 ∧ ∀ a ∈ A, a + o ∈ A := by
  obtain ⟨t, h4, ht, hAt⟩ : ∃ t : ZMod n, 4 * t = 0 ∧ t ≠ 0 ∧ A.image (t + ·) = A := by
    by_contra hne
    push Not at hne
    exact h (injective_blocks_of_forall hA hne)
  have step : ∀ a ∈ A, a + t ∈ A := fun a ha => by
    have := mem_image_of_mem (t + ·) ha
    rw [hAt, add_comm] at this
    exact this
  by_cases h2 : 2 * t = 0
  · exact ⟨t, ht, h2, step⟩
  · refine ⟨2 * t, h2, by linear_combination h4, fun a ha => ?_⟩
    have := step _ (step a ha)
    rwa [show a + t + t = a + 2 * t by ring] at this

omit [NeZero n] in
/-- Up to a transposition, a chord of four notes left in place by `o`, with `2 * o = 0`, is
`{0, o, b, b + o}`. -/
theorem exists_affineEquiv_of_half_period {A : Finset (ZMod n)} (hA : A.card = 4) {o : ZMod n}
    (ho : o ≠ 0) (h2 : 2 * o = 0) (hAo : ∀ a ∈ A, a + o ∈ A) :
    ∃ b : ZMod n, AffineEquiv A {0, o, b, b + o} ∧
      ({0, o, b, b + o} : Finset (ZMod n)).card = 4 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [hA]; norm_num : 0 < A.card)
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ A, c ∉ ({a, a + o} : Finset (ZMod n)) := by
    by_contra hne
    push Not at hne
    have := (card_le_card fun x hx => hne x hx).trans card_le_two
    omega
  simp only [mem_insert, mem_singleton, not_or] at hc'
  have card4 : ({a, a + o, c, c + o} : Finset (ZMod n)).card = 4 := by
    have h₁ : a ≠ a + o := fun e => ho (by linear_combination -e)
    have h₂ : a ≠ c + o := fun e => hc'.2 (by linear_combination -e - h2)
    have h₃ : a + o ≠ c + o := fun e => hc'.1 (by linear_combination -e)
    have h₄ : c ≠ c + o := fun e => ho (by linear_combination -e)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h₄]
    · simpa using ⟨Ne.symm hc'.2, fun e => hc'.1 e.symm⟩
    · simpa using ⟨ho, Ne.symm hc'.1, h₂⟩
  have hset : ({a, a + o, c, c + o} : Finset (ZMod n)) = A := by
    refine eq_of_subset_of_card_le ?_ (by rw [hA, card4])
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hAo a ha
    · exact hc
    · exact hAo c hc
  have himg : A.image (fun x => 1 * x + -a) = {0, o, c - a, c - a + o} := by
    rw [← hset]
    simp only [image_insert, image_singleton]
    congr 1
    · ring
    congr 1
    · ring
    congr 1
    · ring
    congr 1
    ring
  refine ⟨c - a, ⟨1, 1, -a, one_mul 1, himg⟩, ?_⟩
  rw [← himg, card_image_of_injective _ fun x y hxy => by linear_combination hxy, hA]

/-- **The nerve of its cover determines a chord of four notes that repeats when shifted**, up to an
affine map, on every number of degrees. -/
theorem settled_of_period {A : Finset (ZMod n)} (hA : A.card = 4)
    (hper : ¬ Function.Injective fun x : ZMod n => A.image (x - ·)) : Settled A := by
  intro B hB hN
  have hAB : A.card = B.card := hA.trans hB.symm
  -- `B` has a period too
  have hperB : ¬ Function.Injective fun x : ZMod n => B.image (x - ·) := by
    intro hinj
    obtain ⟨e, he⟩ := hN.symm
    choose Y hY using blocks_of_nerveIso hAB.symm e he
    have Yinj := rename_injective hinj hY
    have Ysurj := (Finite.injective_iff_surjective (f := Y)).mp Yinj
    refine hper fun x x' hxx => ?_
    obtain ⟨y, rfl⟩ := Ysurj x
    obtain ⟨y', rfl⟩ := Ysurj x'
    have h₁ : A.image (Y y - ·) = A.image (Y y' - ·) := hxx
    rw [← hY y, ← hY y'] at h₁
    exact congrArg Y (hinj (map_injective _ h₁))
  obtain ⟨o, ho, h2, hAo⟩ := exists_half_period hA hper
  obtain ⟨o', ho', h2', hBo⟩ := exists_half_period hB hperB
  -- only half the note clock vanishes when doubled
  have two : ∀ x : ZMod n, 2 * x = 0 → x = 0 ∨ x = o := fun x hx =>
    or_iff_not_imp_left.mpr fun h0 => eq_of_double_eq_zero hx h2 h0 ho
  obtain rfl : o' = o := (two o' h2').resolve_left ho'
  obtain ⟨b, hAb, cA⟩ := exists_affineEquiv_of_half_period hA ho h2 hAo
  obtain ⟨c, hBc, cB⟩ := exists_affineEquiv_of_half_period hB ho h2 hBo
  refine hAb.trans (AffineEquiv.trans ?_ hBc.symm)
  have hN' : NerveIso {0, o', b, b + o'} {0, o', c, c + o'} :=
    hAb.symm.nerveIso.trans (hN.trans hBc.nerveIso)
  -- the two chords reach the same degrees
  have hcard := le_antisymm (card_closure_le_of_nerveIso (cA.trans cB.symm) (by simp) hN')
    (card_closure_le_of_nerveIso (cB.trans cA.symm) (by simp) hN'.symm)
  have hcl := le_antisymm (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr hcard.dvd)
    (IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr hcard.symm.dvd)
  -- a degree reached is a multiple of `b`, up to half the note clock
  have reach : ∀ b x : ZMod n,
      x ∈ AddSubgroup.closure (({0, o', b, b + o'} : Finset (ZMod n)) : Set (ZMod n)) →
      ∃ k : ZMod n, 2 * x = k * (2 * b) := by
    intro b x hx
    induction hx using AddSubgroup.closure_induction with
    | mem a ha =>
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨0, by ring⟩
      · exact ⟨0, by linear_combination h2⟩
      · exact ⟨1, by ring⟩
      · exact ⟨1, by linear_combination h2⟩
    | zero => exact ⟨0, by ring⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by linear_combination hk + hl⟩
    | neg x _ hx =>
      obtain ⟨k, hk⟩ := hx
      exact ⟨-k, by linear_combination -hk⟩
  obtain ⟨k, hk⟩ := reach b c (by rw [hcl]; exact AddSubgroup.subset_closure (by simp))
  obtain ⟨l, hl⟩ := reach c b (by rw [← hcl]; exact AddSubgroup.subset_closure (by simp))
  obtain ⟨u, v, huv, hu⟩ := exists_unit_mul_eq (2 * b) (2 * c) fun m =>
    ⟨fun e => by linear_combination (m : ZMod n) * hk + k * e,
      fun e => by linear_combination (m : ZMod n) * hl + l * e⟩
  -- a unit leaves half the note clock in place
  have huo : u * o' = o' := (two _ (by linear_combination u * h2)).resolve_left fun h0 =>
    ho (by linear_combination v * h0 - o' * huv)
  refine ⟨u, v, 0, huv, ?_⟩
  simp only [image_insert, image_singleton, mul_zero, add_zero, mul_add, huo]
  rcases two (u * b - c) (by linear_combination hu) with e | e
  · rw [sub_eq_zero.mp e]
  · have e₁ : u * b = c + o' := by linear_combination e
    have e₂ : u * b + o' = c := by linear_combination e + h2
    rw [e₂, e₁, pair_comm]

end OrbitCover
