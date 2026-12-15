module

public import MusicConjectures.Chords.OrbitCover

/-!
# What a nerve isomorphism must preserve: counts of notes shared by chords of the cover

The chords of the orbit cover of `A`, as the nerve sees them, are the blocks `x - A`. A nerve
isomorphism of two chords of the same size relabels the degrees so that the blocks of one cover
become the blocks of the other (`OrbitCover.blocks_of_nerveIso`). So every quantity read off the
family of blocks that does not depend on the names of the degrees is the same for both chords.

* `blocks` : the family of blocks of a chord.
* `NerveIso.blocks_image` : a nerve isomorphism carries the blocks onto the blocks.
* `tupleCount` : the number of `m`-tuples of members of a family that satisfy a condition.
* `tupleCount_image_map` : it does not change when the degrees are relabelled, if the condition
  does not.
* `sharePattern`, `NerveIso.tupleCount_share_eq` : in particular the number of `m`-tuples of
  chords in which the `i`-th and `j`-th share `w i j` degrees is the same for both chords.
* `reach`, `NerveIso.card_reach_eq` : so is, for a chord with no period, the number of chords
  reached in `r` steps, a step going between chords that share a number of degrees in a given
  set.

For two chords this is the count of transpositions that keep `k` notes of the chord, the
interval content of the chord read without the names of the intervals.

Computed, not proved here: on 12 notes these counts on up to five chords at a time separate the
21 affine classes of four-note chords except `{0, 1, 4, 7}` and `{0, 1, 3, 9}`. Those two differ
on six chords: the chords of the first cover that share no note with a given one are a whole tone
away and close into two rings of six, those of the second are a fourth away and form one ring of
twelve.

Used towards the theorem of H. Koike and I. Kovács for four notes ("Isomorphic tetravalent cyclic
Haar graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The blocks of the orbit cover of `A`: the sets `x - A`. -/
def blocks (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  univ.image fun x => A.image (x - ·)

/-- A nerve isomorphism of two chords of the same size carries the blocks of one cover onto the
blocks of the other. -/
theorem NerveIso.blocks_image {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) :
    (blocks A).image (fun s => s.map e.toEmbedding) = blocks B := by
  ext t
  simp only [blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := blocks_of_nerveIso hAB e h x
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := blocks_of_nerveIso_symm hAB e h y
    exact ⟨_, ⟨x, rfl⟩, hx⟩

omit [NeZero n] in
/-- The number of `m`-tuples of members of the family `F` that satisfy `P`. -/
def tupleCount {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
    (P : (Fin m → Finset α) → Prop) [DecidablePred P] : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => F).filter P).card

omit [NeZero n] in
/-- Relabelling the degrees does not change a count of tuples, when the condition counted does
not depend on the names of the degrees. -/
theorem tupleCount_image_map {α : Type*} [DecidableEq α] (e : α ≃ α) (F : Finset (Finset α))
    (m : ℕ) (P : (Fin m → Finset α) → Prop) [DecidablePred P]
    (hP : ∀ t : Fin m → Finset α, P (fun i => (t i).map e.toEmbedding) ↔ P t) :
    tupleCount (F.image fun s => s.map e.toEmbedding) m P = tupleCount F m P := by
  unfold tupleCount
  symm
  refine card_bij (fun t _ i => (t i).map e.toEmbedding) ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, Fintype.mem_piFinset] at ht ⊢
    exact ⟨fun i => mem_image_of_mem _ (ht.1 i), (hP t).mpr ht.2⟩
  · intro t _ t' _ htt
    funext i
    exact map_injective _ (congrFun htt i)
  · intro t ht
    rw [mem_filter, Fintype.mem_piFinset] at ht
    choose s hs hst using fun i => mem_image.mp (ht.1 i)
    refine ⟨s, ?_, funext hst⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨hs, (hP s).mp ?_⟩
    have : (fun i => (s i).map e.toEmbedding) = t := funext hst
    rw [this]; exact ht.2

omit [NeZero n] in
/-- The `i`-th and `j`-th members of the tuple share `w i j` degrees, for all `i` and `j`. -/
def sharePattern {α : Type*} [DecidableEq α] {m : ℕ} (w : Fin m → Fin m → ℕ)
    (t : Fin m → Finset α) : Prop :=
  ∀ i j, (t i ∩ t j).card = w i j

instance {α : Type*} [DecidableEq α] {m : ℕ} (w : Fin m → Fin m → ℕ) :
    DecidablePred (sharePattern (α := α) w) := fun _ => by
  unfold sharePattern; infer_instance

omit [NeZero n] in
theorem sharePattern_map {α : Type*} [DecidableEq α] {m : ℕ} (w : Fin m → Fin m → ℕ)
    (e : α ≃ α) (t : Fin m → Finset α) :
    sharePattern w (fun i => (t i).map e.toEmbedding) ↔ sharePattern w t := by
  unfold sharePattern
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← map_inter, card_map]

/-- **Two chords with isomorphic nerves have the same number of `m`-tuples of chords of their
covers that share notes in a given pattern.** -/
theorem NerveIso.tupleCount_share_eq {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h : NerveIso A B) {m : ℕ} (w : Fin m → Fin m → ℕ) :
    tupleCount (blocks A) m (sharePattern w) = tupleCount (blocks B) m (sharePattern w) := by
  obtain ⟨e, he⟩ := h
  rw [← NerveIso.blocks_image hAB e he]
  exact (tupleCount_image_map e _ m _ (sharePattern_map w e)).symm

/-! ### Chords reached by steps that share a given number of notes -/

/-- The number of degrees shared by the chords `x` and `y` of the cover of `A`. -/
def share (A : Finset (ZMod n)) (x y : ZMod n) : ℕ :=
  (A.image (x - ·) ∩ A.image (y - ·)).card

/-- The chords reached from the chord `x` in at most `r` steps, a step going from a chord to one
that shares with it a number of degrees in `C`. -/
def reach (A : Finset (ZMod n)) (C : Finset ℕ) (x : ZMod n) : ℕ → Finset (ZMod n)
  | 0 => {x}
  | r + 1 => reach A C x r ∪ univ.filter fun y => ∃ z ∈ reach A C x r, share A z y ∈ C

/-- A relabelling of the chords that keeps the numbers of shared degrees carries the chords
reached from `x` onto the chords reached from its image. -/
theorem reach_image {A B : Finset (ZMod n)} (Y : Equiv.Perm (ZMod n))
    (hY : ∀ x y, share A x y = share B (Y x) (Y y)) (C : Finset ℕ) (x : ZMod n) :
    ∀ r, (reach A C x r).image Y = reach B C (Y x) r
  | 0 => by simp [reach]
  | r + 1 => by
    have ih := reach_image Y hY C x r
    rw [reach, reach, image_union, ih]
    congr 1
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨y0, ⟨z, hz, hs⟩, rfl⟩
      refine ⟨Y z, ?_, ?_⟩
      · rw [← ih]; exact mem_image_of_mem _ hz
      · rw [← hY]; exact hs
    · rintro ⟨z', hz', hs⟩
      rw [← ih] at hz'
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hz'
      refine ⟨Y.symm y, ⟨z, hz, ?_⟩, by simp⟩
      rw [hY]; simpa using hs

omit [NeZero n] in
/-- Transposing two chords of the cover together does not change what they share. -/
theorem share_add (A : Finset (ZMod n)) (x y t : ZMod n) :
    share A (x + t) (y + t) = share A x y := by
  unfold share
  have h : ∀ z : ZMod n, A.image (z + t - ·) = (A.image (z - ·)).image (· + t) := by
    intro z
    rw [image_image]
    refine image_congr fun a _ => ?_
    simp only [Function.comp]; ring
  rw [h x, h y, ← image_inter _ _ (add_left_injective t),
    card_image_of_injective _ (add_left_injective t)]

/-- As many chords are reached from any chord as from the chord `0`. -/
theorem card_reach (A : Finset (ZMod n)) (C : Finset ℕ) (x : ZMod n) (r : ℕ) :
    (reach A C x r).card = (reach A C 0 r).card := by
  have h := reach_image (A := A) (B := A) (Equiv.addRight x)
    (fun a b => (share_add A a b x).symm) C 0 r
  rw [Equiv.coe_addRight] at h
  simp only [zero_add] at h
  rw [← h, card_image_of_injective _ (add_left_injective x)]

/-- Two chords with isomorphic nerves have covers with the same number of different chords. -/
theorem NerveIso.card_blocks_eq {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h : NerveIso A B) : (blocks A).card = (blocks B).card := by
  obtain ⟨e, he⟩ := h
  rw [← NerveIso.blocks_image hAB e he, card_image_of_injective _ (map_injective _)]

/-- **Two chords with isomorphic nerves, the first with no period, have the same numbers of
chords reached in `r` steps**, for every set `C` of allowed numbers of shared degrees. -/
theorem NerveIso.card_reach_eq {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hinj : Function.Injective fun x : ZMod n => A.image (x - ·)) (h : NerveIso A B)
    (C : Finset ℕ) (r : ℕ) : (reach A C 0 r).card = (reach B C 0 r).card := by
  obtain ⟨e, he⟩ := h
  choose Y hY using blocks_of_nerveIso hAB e he
  have Yinj : Function.Injective Y := by
    intro x x' hxx
    apply hinj
    have h1 := hY x
    rw [hxx, ← hY x'] at h1
    exact map_injective _ h1
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp Yinj)
  have hs : ∀ x y, share A x y = share B (Yp x) (Yp y) := by
    intro x y
    change _ = (B.image (Y x - ·) ∩ B.image (Y y - ·)).card
    rw [← hY x, ← hY y, ← map_inter, card_map]
    rfl
  have h2 := reach_image Yp hs C 0 r
  rw [← card_reach B C (Yp 0) r, ← h2, card_image_of_injective _ Yp.injective]

end OrbitCover
