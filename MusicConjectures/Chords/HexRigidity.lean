module

public import MusicConjectures.Chords.NerveInvariants
public import MusicConjectures.Chords.TriadThird

/-!
# Chords determined by the rings of six in their cover

A chord `A` on `n` degrees and its cover make a graph: the chords `x - A` on one side, the degrees
on the other, a chord being joined to its degrees. Leave the chord `x` by its note `a`, take the
chord that has this degree as its note `b`, leave it by its note `c`, and so on with `a`, `b`, `c`:
after six steps the walk is closed, because `a - b + c - a + b - c = 0`. In such a ring of six
opposite steps use the same note.

**If every ring of six in the cover of `A` is of this kind (`HexRigid A`) and `A` has no period,
the nerve of the cover determines `A` up to an affine map** (`affineEquiv_of_nerveIso_hexRigid`).
The size of the chord is free, and so is the number of degrees.

The proof. A nerve isomorphism sends the rings of six of one cover to rings of six of the other.
Opposite steps of the image use the same note, so the note by which a step is taken is renamed in
the same way on opposite steps. This forces the renaming of notes to be the same on two chords
that share a degree (`rename_step`), hence on all the chords that can be joined, and the
isomorphism then moves by constant steps.

For four notes this covers the chords in general position. The theorem of H. Koike and I. Kovács
("Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
arXiv:1212.3208, Theorem 1.1, p. 2) covers every connected chord of four notes; their proof goes
through the automorphism groups of the graphs, and is not followed here.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- Every ring of six steps in the cover of `A`, two steps in a row never using the same note,
uses the same note on opposite steps. -/
def HexRigid (A : Finset (ZMod n)) : Prop :=
  ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ s₃ ∈ A, ∀ s₄ ∈ A, ∀ s₅ ∈ A, ∀ s₆ ∈ A,
    s₁ ≠ s₂ → s₂ ≠ s₃ → s₃ ≠ s₄ → s₄ ≠ s₅ → s₅ ≠ s₆ → s₆ ≠ s₁ →
      s₁ + s₃ + s₅ = s₂ + s₄ + s₆ → s₁ = s₄

/-! ### From constant steps to an affine map -/

/-- An isomorphism of nerves that moves by a constant step along each note of `A`, at every index
reached from `0` by the notes of `A`, gives an affine map from `A` onto `B`. -/
theorem affineEquiv_of_nerveIso_notes {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding))
    (hstep : ∀ a ∈ A, ∃ d, ∀ x ∈ AddSubgroup.closure (A : Set (ZMod n)), e (x + a) = e x + d) :
    AffineEquiv A B := by
  set H := AddSubgroup.closure (A : Set (ZMod n)) with hH
  have all : ∀ c ∈ H, ∃ d, ∀ x ∈ H, e (x + c) = e x + d := by
    intro c hc
    induction hc using AddSubgroup.closure_induction with
    | mem a ha => exact hstep a ha
    | zero => exact ⟨0, fun x _ => by simp⟩
    | add c c' hc hc' ih ih' =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨d', hd'⟩ := ih'
      refine ⟨d + d', fun x hx => ?_⟩
      rw [← add_assoc, hd' _ (H.add_mem hx hc), hd x hx, add_assoc]
    | neg c hc ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨-d, fun x hx => ?_⟩
      have := hd (x + -c) (H.add_mem hx (H.neg_mem hc))
      rw [neg_add_cancel_right] at this
      rw [this]; ring
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨d, hd⟩ := all g hg
  have hmem : ∀ k : ℕ, (k : ZMod n) * g ∈ H := fun k => by
    rw [← nsmul_eq_mul]; exact H.nsmul_mem hg k
  refine affineEquiv_of_nerveIso_line e h g d (fun k => ?_) (fun s hs => ?_)
  · induction k with
    | zero => simp
    | succ k ih =>
      have e1 : ((k + 1 : ℕ) : ZMod n) * g = (k : ZMod n) * g + g := by push_cast; ring
      rw [e1, hd _ (hmem k), ih]; push_cast; ring
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hgen ⟨s, AddSubgroup.subset_closure (mem_coe.mpr hs)⟩)
    have hk' : (k : ZMod n) * g = s := by
      rw [← zsmul_eq_mul]; exact congrArg Subtype.val hk
    refine ⟨((k : ℤ) : ZMod n).val, ?_⟩
    rw [ZMod.natCast_zmod_val, hk']

/-! ### The renaming of the notes -/

section Rename

variable {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}

omit [NeZero n] in
/-- The note of `B` that stands for the note `a` of `A` in the chord `x` is a note of `B`. -/
theorem rename_mem (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (x : ZMod n) {a : ZMod n} (ha : a ∈ A) : Y x - e (x - a) ∈ B := by
  have : e (x - a) ∈ B.image (Y x - ·) := by
    rw [← hY x]
    exact mem_map_of_mem e.toEmbedding (mem_image_of_mem _ ha)
  obtain ⟨b, hb, hbe⟩ := mem_image.mp this
  rw [← hbe, sub_sub_cancel]; exact hb

omit [NeZero n] in
/-- Different notes of a chord are renamed differently. -/
theorem rename_inj (x : ZMod n) {a b : ZMod n} (h : Y x - e (x - a) = Y x - e (x - b)) : a = b :=
  sub_right_injective (e.injective (sub_right_injective h))

omit [NeZero n] in
/-- Every note of `B` stands for a note of `A` in the chord `x`. -/
theorem rename_surj (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (x : ZMod n) {b : ZMod n} (hb : b ∈ B) : ∃ a ∈ A, Y x - e (x - a) = b := by
  have : Y x - b ∈ (A.image (x - ·)).map e.toEmbedding := by
    rw [hY x]; exact mem_image_of_mem _ hb
  obtain ⟨z, hz, hze⟩ := mem_map.mp this
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  refine ⟨a, ha, ?_⟩
  have h1 : e (x - a) = Y x - b := hze
  rw [h1, sub_sub_cancel]

omit [NeZero n] in
/-- The ring of six through the notes `a`, `b`, `c`: the note `c` has the same name in the chords
`x` and `x - a + b`. -/
theorem rename_hex (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (hB : HexRigid B) (x : ZMod n) {a b c : ZMod n}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c) := by
  have m := fun y {a : ZMod n} (ha : a ∈ A) => rename_mem hY y ha
  -- the two other chords of the ring, and its three degrees
  have p₁ : x - a + b - b = x - a := by ring
  have p₂ : x - c + b - a = x - a + b - c := by ring
  have p₃ : x - c + b - b = x - c := by ring
  have n₁ : x ≠ x - a + b := fun h => hab (by linear_combination h)
  have n₂ : x - a + b ≠ x - c + b := fun h => hac (by linear_combination -h)
  have n₃ : x - c + b ≠ x := fun h => hbc (by linear_combination h)
  refine hB _ (m (x - a + b) hc) _ (m (x - c + b) ha) _ (m (x - c + b) hb) _ (m x hc) _ (m x ha) _
    (m (x - a + b) hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [p₂]; exact fun h => n₂ (hinj (sub_left_injective h))
  · exact fun h => hab (rename_inj _ h)
  · rw [p₃]; exact fun h => n₃ (hinj (sub_left_injective h))
  · exact fun h => hac (rename_inj _ h).symm
  · rw [p₁]; exact fun h => n₁ (hinj (sub_left_injective h))
  · exact fun h => hbc (rename_inj _ h)
  · rw [p₁, p₂, p₃]; ring

omit [NeZero n] in
/-- Two chords that share a degree rename the notes in the same way, as soon as rings of six do not
change the name of a note. -/
theorem rename_step_of_hex
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y)
    (hex : ∀ (x : ZMod n) {a b c : ZMod n}, a ∈ A → b ∈ A → c ∈ A → a ≠ b → a ≠ c → b ≠ c →
      Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c))
    (x : ZMod n) {a b : ZMod n} (ha : a ∈ A) (hb : b ∈ A) {c : ZMod n} (hc : c ∈ A) :
    Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [sub_add_cancel]
  have p₁ : x - a + b - b = x - a := by ring
  have n₁ : x ≠ x - a + b := fun h => hab (by linear_combination h)
  have other : ∀ c ∈ A, a ≠ c → b ≠ c →
      Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c) :=
    fun c hc hac hbc => hex x ha hb hc hab hac hbc
  -- the note `b`: its name in the second chord is the name of no other note in the first
  have hbb : Y (x - a + b) - e (x - a + b - b) = Y x - e (x - b) := by
    obtain ⟨t, ht, hte⟩ := rename_surj hY x (rename_mem hY (x - a + b) hb)
    rcases eq_or_ne t b with rfl | htb
    · exact hte.symm
    rcases eq_or_ne a t with rfl | hat
    · rw [p₁] at hte
      exact absurd (hinj (sub_left_injective hte)) n₁
    · rw [← other t ht hat htb.symm] at hte
      exact absurd (rename_inj _ hte) htb
  rcases eq_or_ne b c with rfl | hbc
  · exact hbb
  rcases eq_or_ne a c with rfl | hac
  · -- the note `a`: the only name left
    obtain ⟨t, ht, hte⟩ := rename_surj hY x (rename_mem hY (x - a + b) ha)
    rcases eq_or_ne a t with rfl | hat
    · exact hte.symm
    rcases eq_or_ne b t with rfl | hbt
    · rw [← hbb] at hte
      exact absurd (rename_inj _ hte).symm hab
    · rw [← other t ht hat hbt] at hte
      exact absurd (rename_inj _ hte).symm hat
  · exact other c hc hac hbc

omit [NeZero n] in
/-- Two chords that share a degree rename the notes in the same way. -/
theorem rename_step (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·))
    (hinj : Function.Injective Y) (hB : HexRigid B) (x : ZMod n) {a b : ZMod n}
    (ha : a ∈ A) (hb : b ∈ A) {c : ZMod n} (hc : c ∈ A) :
    Y (x - a + b) - e (x - a + b - c) = Y x - e (x - c) :=
  rename_step_of_hex hY hinj (fun x _ _ _ => rename_hex hY hinj hB x) x ha hb hc

end Rename

/-! ### Two general steps -/

/-- If the renaming of the notes is the same on all the chords reached from `0` by the notes of
`A`, an affine map sends `A` onto `B`. -/
theorem affineEquiv_of_rename_const {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)}
    {Y : ZMod n → ZMod n} (he : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding))
    (h0 : (0 : ZMod n) ∈ A)
    (const : ∀ x ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ c ∈ A,
      Y x - e (x - c) = Y 0 - e (0 - c)) : AffineEquiv A B := by
  refine affineEquiv_of_nerveIso_notes e he fun a ha => ?_
  refine ⟨(Y 0 - e (0 - a)) - (Y 0 - e (0 - 0)), fun x hx => ?_⟩
  have hxa := AddSubgroup.add_mem _ hx (AddSubgroup.subset_closure (mem_coe.mpr ha))
  have h1 := const _ hxa a ha
  have h2 := const _ hxa 0 h0
  rw [add_sub_cancel_right] at h1
  rw [sub_zero] at h2
  linear_combination h1 - h2

/-- Two chords with isomorphic nerves have a period together. -/
theorem NerveIso.injective_blocks {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hper : Function.Injective fun x : ZMod n => A.image (x - ·)) (h : NerveIso A B) :
    Function.Injective fun x : ZMod n => B.image (x - ·) := by
  have hcard : (blocks A).card = n := by
    rw [blocks, card_image_of_injective _ hper, card_univ, ZMod.card]
  have hc : (univ.image fun x : ZMod n => B.image (x - ·)).card =
      (univ : Finset (ZMod n)).card := by
    rw [card_univ, ZMod.card]; exact (h.card_blocks_eq hAB).symm.trans hcard
  exact fun x y hxy => card_image_iff.mp hc (mem_coe.mpr (mem_univ x))
    (mem_coe.mpr (mem_univ y)) hxy

/-- To show that a chord `A` with no period is determined by its nerve, it is enough to compare it
with the chords that contain `0`. -/
theorem affineEquiv_of_forall_zero {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hper : Function.Injective fun x : ZMod n => A.image (x - ·)) (h : NerveIso A B)
    (H : ∀ C : Finset (ZMod n), (0 : ZMod n) ∈ C → C.card = A.card →
      (Function.Injective fun x : ZMod n => C.image (x - ·)) → NerveIso C A → AffineEquiv C A) :
    AffineEquiv A B := by
  have hperB := h.injective_blocks hAB hper
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [card_empty, card_eq_zero] at hAB
    subst hAB
    exact AffineEquiv.refl _
  -- move a note of `B` to `0`
  have hBC : AffineEquiv B (B.image fun x => 1 * x + -b) := ⟨1, 1, -b, one_mul 1, rfl⟩
  have tinj : Function.Injective fun x : ZMod n => 1 * x + -b := by
    intro x y hxy
    have : 1 * x = 1 * y := add_right_cancel hxy
    simpa using this
  have hcard : (B.image fun x => 1 * x + -b).card = A.card := by
    rw [card_image_of_injective _ tinj, hAB]
  have hCA := hBC.symm.nerveIso.trans h.symm
  exact (hBC.trans (H _ (mem_image.mpr ⟨b, hb, by ring⟩) hcard
    (hCA.symm.injective_blocks hcard.symm hper) hCA)).symm

omit [NeZero n] in
/-- The chord that a nerve isomorphism sends the chord `x` to is another one for another `x`. -/
theorem rename_injective {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}
    (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (hY : ∀ x, (A.image (x - ·)).map e.toEmbedding = B.image (Y x - ·)) :
    Function.Injective Y := by
  intro x x' hxx
  apply hper
  have h1 := hY x
  rw [hxx, ← hY x'] at h1
  exact map_injective _ h1

/-! ### The theorem -/

/-- **A chord with no period, in whose cover opposite steps of every ring of six use the same
note, is determined by the nerve of its cover up to an affine map.** The size of the chord and the
number of degrees are free. -/
theorem affineEquiv_of_nerveIso_hexRigid {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (hA : HexRigid A) (hper : Function.Injective fun x : ZMod n => A.image (x - ·))
    (h : NerveIso A B) : AffineEquiv A B := by
  refine affineEquiv_of_forall_zero hAB hper h fun C h0 hCA hperC ⟨e, he⟩ => ?_
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  have const : ∀ d ∈ AddSubgroup.closure (C : Set (ZMod n)), ∀ x, ∀ c ∈ C,
      Y (x + d) - e (x + d - c) = Y x - e (x - c) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha =>
      intro x c hc
      have := rename_step hY hinj hA x h0 (mem_coe.mp ha) hc
      rwa [sub_zero] at this
    | zero => intro x c _; rw [add_zero]
    | add d d' _ _ ih ih' => intro x c hc; rw [← add_assoc, ih' _ c hc, ih x c hc]
    | neg d _ ih =>
      intro x c hc
      have := ih (x + -d) c hc
      rw [neg_add_cancel_right] at this
      exact this.symm
  refine affineEquiv_of_rename_const (Y := Y) he h0 fun x hx c hc => ?_
  have := const x hx 0 c hc
  rwa [zero_add] at this

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The chord `{0, 1, 4, 5}` on 17 degrees satisfies the hypothesis. -/
theorem hexRigid_seventeen : HexRigid ({0, 1, 4, 5} : Finset (ZMod 17)) := by
  have key : ∀ s₁ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)), ∀ s₂ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)),
      ∀ s₃ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)), ∀ s₄ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)),
      ∀ s₅ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)),
        s₁ ≠ s₂ ∧ s₂ ≠ s₃ ∧ s₃ ≠ s₄ ∧ s₄ ≠ s₅ ∧ s₅ ≠ s₁ + s₃ + s₅ - s₂ - s₄ ∧
          s₁ + s₃ + s₅ - s₂ - s₄ ≠ s₁ ∧
          s₁ + s₃ + s₅ - s₂ - s₄ ∈ ({0, 1, 4, 5} : Finset (ZMod 17)) → s₁ = s₄ := by
    decide +kernel
  intro s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅ s₆ h₆ n₁ n₂ n₃ n₄ n₅ n₆ hs
  have h6 : s₁ + s₃ + s₅ - s₂ - s₄ = s₆ := by rw [hs]; ring
  exact key s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ s₅ h₅
    (by rw [h6]; exact ⟨n₁, n₂, n₃, n₄, n₅, n₆, h₆⟩)

/-- For instance `{0, 1, 4, 5}` on 17 degrees, two steps of one degree three degrees apart: every
chord of four notes whose cover has an isomorphic nerve is an affine image of it. -/
theorem affineEquiv_of_nerveIso_seventeen {B : Finset (ZMod 17)} (hB : B.card = 4)
    (h : NerveIso {0, 1, 4, 5} B) : AffineEquiv {0, 1, 4, 5} B :=
  affineEquiv_of_nerveIso_hexRigid (by rw [hB]; decide) hexRigid_seventeen (by decide +kernel) h

end OrbitCover
