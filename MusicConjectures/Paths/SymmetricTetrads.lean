module

public import MusicConjectures.Chords.TetradFamilies
public import MusicConjectures.Paths.SymmetricChords

/-!
# The four-note chords whose notes are all interchangeable

Join each transposition of a chord to the notes it contains (`SimpleGraph.cyclicHaar`). The notes of
the chord are interchangeable when this graph is arc-transitive.

**`isArcTransitive_tetrad_iff`**: for a connected chord of four notes, on any number `n` of notes,
this happens exactly

* when the affine maps `x ↦ r x + t` that keep the chord carry any of its notes to any other
  (`IsAffineHomogeneous`), or
* when `n = 7`, `13` or `14` and the chord is an affine image of `{0, 1, 2, 4}`, `{0, 1, 3, 9}` or
  `{0, 1, 4, 6}` (`exceptions`).

On 12 notes only the affine reason is left. The connected chords with interchangeable notes are the
transpositions of `{0, 3, 4, 7}`, a triad with both its thirds, `{0, 2, 3, 5}`, the first four notes
of the Dorian mode, and `{0, 1, 6, 7}` (`isArcTransitive_twelve_iff`). The major, dominant and minor
seventh chords are not among them (`not_isArcTransitive_sevenths`). The diminished seventh chord
`{0, 3, 6, 9}` and the French sixth `{0, 2, 6, 8}` are not connected, and have the affine reason
(`isAffineHomogeneous_twelve_iff`).

**Sources.** I. Kovács, B. Kuzman, A. Malnič, "On non-normal arc-transitive 4-valent dihedrants",
Acta Math. Sinica (Engl. Ser.) 26 (2010) 1485–1498, doi:10.1007/s10114-010-8271-8, Theorem 1.1,
pp. 1486–1487, with Table 1. They list the graphs in which the transpositions are not a normal
subgroup of the symmetries: an infinite family and five graphs, on 5, 7, 13, 14 and 15 notes. The
family and the graphs on 5 and 15 notes have the affine reason too, so they are not exceptions here.

The proof is another one. The equalities between sums of three notes of a chord follow one of 177
patterns (`OrbitCover.exists_pattern`). For 146 of them a symmetry that keeps the transpositions
apart from the notes renames the notes of all the transpositions in the same way
(`OrbitCover.steady_rigid`), so it is affine. The chords with a period have affine maps enough. In
those with a half, three thirds or three quarters of the note clock, the numbers of walks tell two
notes apart. The five patterns left are the five graphs.
-/

@[expose] public section

open Finset

namespace SymmetricChords

open SimpleGraph SimpleGraph.CyclicHaar OrbitCover

variable {n : ℕ}

/-! ### The affine reason -/

/-- The affine map `x ↦ r x + t` keeps the chord and carries its note `a` to `b`. -/
def Carries (S : Set (ZMod n)) (a b : ZMod n) : Prop :=
  ∃ (r : (ZMod n)ˣ) (t : ZMod n), r * a + t = b ∧ ∀ x, x ∈ S ↔ r * x + t ∈ S

/-- The affine maps that keep the chord carry any of its notes to any other. -/
def IsAffineHomogeneous (S : Set (ZMod n)) : Prop := ∀ a ∈ S, ∀ b ∈ S, Carries S a b

theorem Carries.symm {S : Set (ZMod n)} {a b : ZMod n} (h : Carries S a b) : Carries S b a := by
  obtain ⟨r, t, rfl, h⟩ := h
  have e : ∀ x, (r : ZMod n) * ((r⁻¹ : (ZMod n)ˣ) * x + -((r⁻¹ : (ZMod n)ˣ) * t)) + t = x := by
    intro x
    linear_combination (x - t) * r.mul_inv
  refine ⟨r⁻¹, -((r⁻¹ : (ZMod n)ˣ) * t), ?_, fun x => ?_⟩
  · linear_combination a * r.inv_mul
  · rw [h (_ + _), e]

theorem Carries.trans {S : Set (ZMod n)} {a b c : ZMod n} (h : Carries S a b)
    (h' : Carries S b c) : Carries S a c := by
  obtain ⟨r, t, rfl, h⟩ := h
  obtain ⟨r', t', rfl, h'⟩ := h'
  refine ⟨r' * r, r' * t + t', by push_cast; ring, fun x => ?_⟩
  rw [h, h', show (r' : ZMod n) * (r * x + t) + t' = (r' * r : (ZMod n)ˣ) * x + (r' * t + t') by
    push_cast; ring]

/-- It is enough to carry one note to all the others. -/
theorem isAffineHomogeneous_of_base {S : Set (ZMod n)} {a : ZMod n}
    (h : ∀ b ∈ S, Carries S a b) : IsAffineHomogeneous S :=
  fun b hb c hc => (h b hb).symm.trans (h c hc)

/-- On a finite chord it is enough that the map sends notes to notes. -/
theorem carries_of_maps {S : Finset (ZMod n)} {a b : ZMod n} (r : (ZMod n)ˣ) (t : ZMod n)
    (hab : r * a + t = b) (h : ∀ x ∈ S, r * x + t ∈ S) : Carries (S : Set (ZMod n)) a b := by
  have hinj : Function.Injective fun x : ZMod n => r * x + t := fun x y hxy =>
    r.isUnit.mul_left_cancel (add_right_cancel hxy)
  have hS : S.image (fun x => r * x + t) = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective _ hinj).ge
  refine ⟨r, t, hab, fun x => ⟨h x, fun hx => ?_⟩⟩
  rw [mem_coe, ← hS] at hx
  obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
  exact hinj hyx ▸ hy

/-- The affine reason is enough, whatever the number of notes. -/
theorem IsAffineHomogeneous.isArcTransitive [NeZero n] {S : Set (ZMod n)}
    (h : IsAffineHomogeneous S) : (cyclicHaar S).IsArcTransitive := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [isArcTransitive_iff]
    rintro (x | x) (y | y) _ _ h <;> exact absurd h (by simp [cyclicHaar])
  refine isArcTransitive_of_neighbours a fun s hs => ?_
  obtain ⟨r, t, rfl, hr⟩ := h a ha s hs
  exact ⟨affineIso r t 0 hr, congrArg Sum.inl (by simp), congrArg Sum.inr (add_zero _)⟩

/-! ### The three exceptions -/

/-- The three chords with another reason, with their number of notes. -/
def exceptions : List (ℕ × (Fin 4 → ℕ)) :=
  [(7, ![0, 1, 2, 4]), (13, ![0, 1, 3, 9]), (14, ![0, 1, 4, 6])]

/-- The chord of a model: four integers read on `n` notes. -/
def model (n : ℕ) (w : Fin 4 → ℕ) : Finset (ZMod n) := univ.image fun i => (w i : ZMod n)

/-- A symmetry given by its values and those of its inverse. -/
def tableIso {S : Finset (ZMod n)} (α β α' β' : ZMod n → ZMod n)
    (h : (∀ x, α' (α x) = x ∧ α (α' x) = x) ∧ ∀ x, β' (β x) = x ∧ β (β' x) = x)
    (hS : ∀ x y, β y - α x ∈ S ↔ y - x ∈ S) :
    cyclicHaar (S : Set (ZMod n)) ≃g cyclicHaar (S : Set (ZMod n)) where
  toFun := Sum.map α β
  invFun := Sum.map α' β'
  left_inv := by rintro (x | x) <;> simp [h]
  right_inv := by rintro (x | x) <;> simp [h]
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · exact hS x y
    · exact hS y x
    · exact Iff.rfl

theorem isArcTransitive_seven :
    (cyclicHaar (model 7 ![0, 1, 2, 4] : Set (ZMod 7))).IsArcTransitive := by
  refine isArcTransitive_of_neighbours 0 fun s hs => ?_
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 := by revert hs; revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨RelIso.refl _, rfl, rfl⟩
  · exact ⟨tableIso ![0, 5, 2, 4, 3, 1, 6] ![1, 0, 2, 6, 4, 5, 3] ![0, 5, 2, 4, 3, 1, 6]
      ![1, 0, 2, 6, 4, 5, 3] (by decide) (by decide), rfl, rfl⟩
  · exact ⟨tableIso ![0, 6, 4, 2, 3, 1, 5] ![2, 0, 1, 6, 4, 3, 5] ![0, 5, 3, 4, 2, 6, 1]
      ![1, 2, 0, 5, 4, 6, 3] (by decide) (by decide), rfl, rfl⟩
  · exact ⟨tableIso ![0, 6, 1, 2, 5, 4, 3] ![4, 0, 1, 3, 2, 6, 5] ![0, 2, 3, 6, 5, 4, 1]
      ![1, 2, 4, 3, 0, 6, 5] (by decide) (by decide), rfl, rfl⟩

theorem isArcTransitive_thirteen :
    (cyclicHaar (model 13 ![0, 1, 3, 9] : Set (ZMod 13))).IsArcTransitive := by
  refine isArcTransitive_of_neighbours 0 fun s hs => ?_
  have hs : s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 := by revert hs; revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨RelIso.refl _, rfl, rfl⟩
  · exact ⟨tableIso ![0, 4, 3, 7, 11, 12, 8, 2, 6, 9, 5, 10, 1]
      ![1, 0, 4, 3, 7, 12, 8, 11, 2, 9, 5, 6, 10] ![0, 12, 7, 2, 1, 10, 8, 3, 6, 9, 11, 4, 5]
      ![1, 0, 8, 3, 2, 10, 11, 4, 6, 9, 12, 7, 5] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩
  · exact ⟨tableIso ![0, 4, 5, 11, 7, 12, 9, 1, 6, 8, 3, 10, 2]
      ![3, 0, 5, 1, 7, 8, 12, 10, 2, 9, 4, 6, 11] ![0, 7, 12, 10, 1, 2, 8, 4, 9, 6, 11, 3, 5]
      ![1, 3, 8, 0, 10, 2, 11, 4, 5, 9, 7, 12, 6] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩
  · exact ⟨tableIso ![0, 4, 11, 5, 9, 12, 7, 1, 2, 3, 8, 10, 6]
      ![9, 0, 7, 1, 5, 12, 8, 10, 2, 3, 4, 11, 6] ![0, 7, 8, 9, 1, 3, 12, 6, 10, 4, 11, 2, 5]
      ![1, 3, 8, 9, 10, 4, 12, 2, 6, 0, 7, 11, 5] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩

theorem isArcTransitive_fourteen :
    (cyclicHaar (model 14 ![0, 1, 4, 6] : Set (ZMod 14))).IsArcTransitive := by
  refine isArcTransitive_of_neighbours 0 fun s hs => ?_
  have hs : s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 6 := by revert hs; revert s; decide
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨RelIso.refl _, rfl, rfl⟩
  · exact ⟨tableIso ![0, 8, 6, 4, 3, 5, 2, 7, 1, 13, 11, 10, 12, 9]
      ![1, 0, 12, 10, 4, 9, 6, 8, 7, 5, 3, 11, 2, 13]
      ![0, 8, 6, 4, 3, 5, 2, 7, 1, 13, 11, 10, 12, 9]
      ![1, 0, 12, 10, 4, 9, 6, 8, 7, 5, 3, 11, 2, 13] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩
  · exact ⟨tableIso ![0, 10, 6, 11, 1, 2, 5, 7, 3, 13, 4, 8, 9, 12]
      ![4, 0, 10, 12, 1, 2, 6, 11, 7, 3, 5, 8, 9, 13]
      ![0, 4, 5, 8, 10, 6, 2, 7, 11, 12, 1, 3, 13, 9]
      ![1, 4, 5, 9, 0, 10, 6, 8, 11, 12, 2, 7, 3, 13] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩
  · exact ⟨tableIso ![0, 13, 3, 9, 1, 4, 12, 7, 6, 10, 2, 8, 11, 5]
      ![6, 0, 3, 9, 1, 5, 4, 13, 7, 10, 2, 8, 12, 11]
      ![0, 4, 10, 2, 5, 13, 8, 7, 11, 3, 9, 12, 6, 1]
      ![1, 4, 10, 2, 6, 5, 0, 8, 11, 3, 9, 13, 12, 7] (by decide +kernel) (by decide +kernel),
      rfl, rfl⟩

/-- The chord is an affine image of one of the three exceptions, on the same number of notes. -/
def IsExceptionalTetrad (S : Finset (ZMod n)) : Prop :=
  ∃ W ∈ exceptions, n = W.1 ∧ ∃ (r : (ZMod n)ˣ) (t : ZMod n),
    S = univ.image fun i => r * (W.2 i : ZMod n) + t

theorem IsExceptionalTetrad.isArcTransitive {S : Finset (ZMod n)} (h : IsExceptionalTetrad S) :
    (cyclicHaar (S : Set (ZMod n))).IsArcTransitive := by
  obtain ⟨W, hW, rfl, r, t, rfl⟩ := h
  have key : (cyclicHaar (model W.1 W.2 : Set (ZMod W.1))).IsArcTransitive := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl
    exacts [isArcTransitive_seven, isArcTransitive_thirteen, isArcTransitive_fourteen]
  refine (Iso.isArcTransitive_iff (affineIso r t 0 fun s => ?_).symm).mpr key
  simp only [model, mem_coe, mem_image, mem_univ, true_and, add_left_inj]
  exact exists_congr fun i => r.isUnit.mul_right_inj.symm

/-! ### What a symmetry does to the notes of a chord -/

section Symmetry

variable [NeZero n] {S : Finset (ZMod n)}

omit [NeZero n] in
/-- A symmetry of a connected graph that keeps the note `0` among the notes sends notes to notes
and transpositions to transpositions. -/
theorem keeps_sides (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤)
    (φ : cyclicHaar (S : Set (ZMod n)) ≃g cyclicHaar (S : Set (ZMod n)))
    (h0 : φ (.inl 0) = .inl 0) (hS : S.Nonempty) :
    (∀ x, ∃ z, φ (.inl x) = .inl z) ∧ ∀ y, ∃ z, φ (.inr y) = .inr z := by
  have up : ∀ x y, y - x ∈ S → ((∃ z, φ (.inl x) = .inl z) ↔ ∃ z, φ (.inr y) = .inr z) := by
    intro x y h
    have h' := φ.map_rel_iff.mpr (show (cyclicHaar (S : Set (ZMod n))).Adj (.inl x) (.inr y) from h)
    rcases hx : φ (.inl x) with u | u <;> rcases hy : φ (.inr y) with v | v <;>
      rw [hx, hy] at h' <;> first | exact h'.elim | simp
  have left : ∀ d, ∀ x, (∃ z, φ (.inl x) = .inl z) ↔ ∃ z, φ (.inl (x + d)) = .inl z := by
    intro d
    have hd : d ∈ AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} := hgen ▸ trivial
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hd
      intro x
      rw [up x (x + s) (by simpa using hs), up (x + (s - t)) (x + s) (by
        rwa [show x + s - (x + (s - t)) = t by ring])]
    | zero => intro x; rw [add_zero]
    | add d d' _ _ h h' => intro x; rw [h x, h' (x + d), add_assoc]
    | neg d _ h => intro x; rw [h (x + -d), neg_add_cancel_right]
  have hl : ∀ x, ∃ z, φ (.inl x) = .inl z := fun x => by
    have := (left x 0).mp ⟨0, h0⟩
    rwa [zero_add] at this
  obtain ⟨s, hs⟩ := hS
  exact ⟨hl, fun y => (up (y - s) y (by simpa using hs)).mp (hl _)⟩

/-- A symmetry that fixes the note `0` and carries the transposition `a` to `b`, read as a renaming
`e` of the notes and `Y` of the transpositions. The chord is first moved by `-o`, so that its
notes can be read from `0`. -/
theorem exists_renaming (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤)
    (h : (cyclicHaar (S : Set (ZMod n))).IsArcTransitive) {a b : ZMod n} (ha : a ∈ S) (hb : b ∈ S)
    (o : ZMod n) :
    ∃ (e : Equiv.Perm (ZMod n)) (Y : ZMod n → ZMod n), Function.Injective Y ∧ e 0 = 0 ∧
      Y (a - o) = b ∧ ∀ x, ((S.image (· - o)).image (x - ·)).map e.toEmbedding =
        S.image (Y x - ·) := by
  have adj : ∀ {s}, s ∈ S → (cyclicHaar (S : Set (ZMod n))).Adj (.inl 0) (.inr s) := by
    intro s hs
    change s - 0 ∈ (S : Set (ZMod n)); rwa [sub_zero]
  obtain ⟨φ, h0, hab⟩ := isArcTransitive_iff.mp h (adj ha) (adj hb)
  obtain ⟨hl, hr⟩ := keeps_sides hgen φ h0 ⟨a, ha⟩
  choose f hf using hl
  choose g hg using hr
  have finj : Function.Injective f := fun x y hxy =>
    Sum.inl_injective (φ.injective (by rw [hf, hf, hxy]))
  have ginj : Function.Injective g := fun x y hxy =>
    Sum.inr_injective (φ.injective (by rw [hg, hg, hxy]))
  have rel : ∀ x y, y - x ∈ S → g y - f x ∈ S := fun x y hxy => by
    have := φ.map_rel_iff.mpr (show (cyclicHaar (S : Set (ZMod n))).Adj (.inl x) (.inr y) from hxy)
    rw [hf, hg] at this
    exact this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), fun x => g (x + o),
    fun x y hxy => add_right_cancel (ginj hxy), Sum.inl_injective ((hf 0).symm.trans h0),
    Sum.inr_injective ((hg _).symm.trans (by rw [sub_add_cancel]; exact hab)), fun x => ?_⟩
  refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨_, rel (x - (s - o)) (x + o) ?_, sub_sub_cancel _ _⟩
    rwa [show x + o - (x - (s - o)) = s by ring]
  · rw [card_map, card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_left_injective]

/-- If the renaming of the notes is the same on all the transpositions, it is affine. -/
theorem carries_of_const {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n} {a b o : ZMod n}
    (ho : o ∈ S)
    (hgen : AddSubgroup.closure ((S.image (· - o) : Finset (ZMod n)) : Set (ZMod n)) = ⊤)
    (he0 : e 0 = 0) (hab : Y (a - o) = b)
    (hY : ∀ x, ((S.image (· - o)).image (x - ·)).map e.toEmbedding = S.image (Y x - ·))
    (const : ∀ x, ∀ c ∈ S.image (· - o), Y x - e (x - c) = Y 0 - e (0 - c)) :
    Carries (S : Set (ZMod n)) a b := by
  have h0 : (0 : ZMod n) ∈ S.image (· - o) := mem_image.mpr ⟨o, ho, sub_self o⟩
  have hY0 : ∀ x, Y x = e x + Y 0 := fun x => by
    have := const x 0 h0
    rw [sub_zero, sub_zero, he0] at this
    linear_combination this
  -- the renaming is additive
  have add : ∀ d x, e (x + d) = e x + e d := by
    intro d
    have hd : d ∈ AddSubgroup.closure ((S.image (· - o) : Finset (ZMod n)) : Set (ZMod n)) :=
      hgen ▸ trivial
    induction hd using AddSubgroup.closure_induction with
    | mem c hc =>
      intro x
      have h1 := const (x + c) c hc
      have h2 := const c c hc
      rw [add_sub_cancel_right, hY0 (x + c)] at h1
      rw [sub_self, he0, hY0 c] at h2
      linear_combination h1 - h2
    | zero => intro x; rw [add_zero, he0, add_zero]
    | add d d' _ _ h h' => intro x; rw [← add_assoc, h' (x + d), h x, h' d]; ring
    | neg d _ h =>
      intro x
      have h1 := h (x + -d)
      have h2 := h (-d)
      rw [neg_add_cancel_right] at h1
      rw [neg_add_cancel, he0] at h2
      linear_combination h2 - h1
  have mul : ∀ x, e x = e 1 * x := by
    intro x
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    induction k with
    | zero => rw [Nat.cast_zero, he0, mul_zero]
    | succ k ih => rw [Nat.cast_succ, add, ih]; ring
  obtain ⟨v, hv⟩ := e.surjective 1
  rw [mul] at hv
  refine carries_of_maps (Units.mkOfMulEqOne _ v hv) (Y 0 - e 1 * o) ?_ fun x hx => ?_
  · rw [← hab, hY0 (a - o), mul (a - o), Units.val_mkOfMulEqOne]; ring
  · have h := rename_mem hY (x - o) (a := 0) h0
    rw [sub_zero, hY0, mul] at h
    have h' := rename_mem hY (x - o) (mem_image_of_mem (· - o) hx)
    rw [sub_self, he0, sub_zero, hY0, mul] at h'
    rw [Units.val_mkOfMulEqOne]
    rwa [show e 1 * x + (Y 0 - e 1 * o) = e 1 * (x - o) + Y 0 by ring]

end Symmetry

/-! ### The patterns one by one -/

/-- The numbers of walks tell the note `0` of these models from another one. -/
def distinguished (W : ℕ × (Fin 4 → ℕ)) : Bool :=
  [1, 2, 3].any fun j => orders.all fun p => !(p 0 == j) || !sameCounts W W p

set_option maxRecDepth 100000 in
theorem distinguished_check :
    ∀ W ∈ halfModels ++ (triangleModels ++ quarterModels), distinguished W = true := by
  decide +kernel

variable [NeZero n] {s : Fin 4 → ZMod n} {W : ℕ × (Fin 4 → ℕ)}

omit [NeZero n] in
theorem closure_sub_eq_top {S : Finset (ZMod n)} {o : ZMod n}
    (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤) :
    AddSubgroup.closure ((S.image (· - o) : Finset (ZMod n)) : Set (ZMod n)) = ⊤ := by
  rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [← sub_sub_sub_cancel_right s t o]
  exact sub_mem (AddSubgroup.subset_closure (mem_image_of_mem (· - o) hs))
    (AddSubgroup.subset_closure (mem_image_of_mem (· - o) ht))

/-- When the names of the notes cannot change, the symmetries are affine. -/
theorem homogeneous_of_steady (hs : Function.Injective s) (h : SamePattern s W)
    (hl : steady W id = true)
    (hgen : AddSubgroup.closure {d | ∃ x ∈ univ.image s, ∃ y ∈ univ.image s, d = x - y} = ⊤)
    (harc : (cyclicHaar ((univ.image s : Finset (ZMod n)) : Set (ZMod n))).IsArcTransitive) :
    IsAffineHomogeneous ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) := by
  intro a ha b hb
  have ho : s 0 ∈ univ.image s := mem_image_of_mem s (mem_univ 0)
  obtain ⟨e, Y, hinj, he0, hab, hY⟩ := exists_renaming hgen harc ha hb (s 0)
  have htop := closure_sub_eq_top (o := s 0) hgen
  refine carries_of_const ho htop he0 hab hY fun x c hc => ?_
  obtain ⟨i, -, hi⟩ := mem_image.mp (rename_mem hY 0 hc)
  obtain ⟨j, -, hj⟩ := mem_image.mp (rename_mem hY x hc)
  rw [← hi, ← hj]
  exact congrArg s (label_stays hY hinj hs h hl (mem_image.mpr ⟨s 0, ho, sub_self _⟩)
    (htop ▸ trivial : x ∈ _) 0 c hc i j hi.symm (by rw [zero_add]; exact hj.symm)).symm

/-- When the numbers of walks tell two notes apart, the notes are not interchangeable. -/
theorem not_isArcTransitive_of_distinguished (hs : Function.Injective s) (h : SamePattern s W)
    (hd : distinguished W = true)
    (hgen : AddSubgroup.closure {d | ∃ x ∈ univ.image s, ∃ y ∈ univ.image s, d = x - y} = ⊤) :
    ¬ (cyclicHaar ((univ.image s : Finset (ZMod n)) : Set (ZMod n))).IsArcTransitive := by
  intro harc
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hd
  obtain ⟨e, Y, hinj, he0, hab, hY⟩ := exists_renaming hgen harc
    (mem_image_of_mem s (mem_univ 0)) (mem_image_of_mem s (mem_univ j)) (s 0)
  have ht : Function.Injective fun i => s i - s 0 := fun i j e => hs (sub_left_injective e)
  rw [image_image] at hY
  obtain ⟨p, hp, hc, hps⟩ := exists_sameCounts hs ht h (h.sub_const _) hY hinj 0
  have h0 := hps 0
  rw [sub_self] at hab
  simp only [sub_self, he0, sub_zero, hab] at h0
  have := List.all_eq_true.mp hj p hp
  rw [← hs h0, hc] at this
  simp at this

omit [NeZero n] in
/-- A chord with a period has affine maps enough. -/
theorem homogeneous_of_periodModels (hW : W ∈ periodModels) (h : SamePattern s W) :
    IsAffineHomogeneous ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) := by
  have r : (2 * W.2 0 + W.2 2) % W.1 = (2 * W.2 1 + W.2 2) % W.1 ∧
      (W.2 0 + W.2 3 + W.2 0) % W.1 = (W.2 1 + W.2 2 + W.2 0) % W.1 := by
    clear h; revert W; decide
  have e₁ := (h 0 0 2 1 1 2).mpr (by simpa only [two_mul] using r.1)
  have e₂ := (h 0 3 0 1 2 0).mpr r.2
  have hm : ∀ i, s i ∈ univ.image s := fun i => mem_image_of_mem s (mem_univ i)
  have all : ∀ {P : ZMod n → Prop}, (∀ i, P (s i)) → ∀ x ∈ univ.image s, P x := by
    intro P hP x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact hP i
  -- half the note clock, and a mirror
  have half : ∀ i : Fin 4, Carries ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) (s i)
      (s (![1, 0, 3, 2] i)) := by
    have : ∀ i : Fin 4, ((1 : (ZMod n)ˣ) : ZMod n) * s i + (s 1 - s 0) = s (![1, 0, 3, 2] i) := by
      intro i; rw [Units.val_one]
      fin_cases i <;> simp
      · linear_combination -e₁
      · linear_combination -e₂
      · linear_combination e₂ - e₁
    exact fun i => carries_of_maps 1 (s 1 - s 0) (this i) (all fun j => by rw [this]; exact hm _)
  have mirror : Carries ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) (s 0) (s 2) := by
    refine carries_of_maps (-1) (s 2 + s 0) (by simp) (all fun i => ?_)
    have : ∀ i : Fin 4, ((-1 : (ZMod n)ˣ) : ZMod n) * s i + (s 2 + s 0) = s (![2, 3, 0, 1] i) := by
      intro i; rw [Units.val_neg, Units.val_one]
      fin_cases i <;> simp
      · linear_combination -e₂ + e₁
      · linear_combination -e₂ + e₁
    rw [this]; exact hm _
  refine isAffineHomogeneous_of_base (a := s 0) (all fun i => ?_)
  fin_cases i
  exacts [⟨1, 0, by simp, by simp⟩, half 0, mirror, mirror.trans (half 2)]

/-- The five small models: on 5 and 15 notes an affine map goes round the chord, the others are the
exceptions. -/
theorem homogeneous_or_exceptional_of_smallModels (hs : Function.Injective s)
    (hW : W ∈ smallModels) (h : SamePattern s W)
    (hgen : AddSubgroup.closure {d | ∃ x ∈ univ.image s, ∃ y ∈ univ.image s, d = x - y} = ⊤) :
    IsAffineHomogeneous ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) ∨
      IsExceptionalTetrad (univ.image s) := by
  obtain ⟨g, hg, hsg⟩ := exists_step_of_small hs hW h
  -- the step goes through all the notes
  have hall : AddSubgroup.zmultiples g = ⊤ := by
    rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    refine ⟨(W.2 i : ℤ) - W.2 j, ?_⟩
    simp only [zsmul_eq_mul]
    rw [hsg i, hsg j]; push_cast; ring
  have hn : n = W.1 := by
    rw [← hg, ← Nat.card_zmultiples, hall, AddSubgroup.card_top, Nat.card_zmod]
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v • g = 1 :=
    AddSubgroup.mem_zmultiples_iff.mp (hall ▸ trivial : (1 : ZMod n) ∈ AddSubgroup.zmultiples g)
  rw [zsmul_eq_mul] at hv
  have except : W ∈ exceptions → IsExceptionalTetrad (univ.image s) := fun hW' =>
    ⟨W, hW', hn, Units.mkOfMulEqOne g v (by rw [mul_comm]; exact hv), s 0,
      image_congr fun i _ => by
        simp only [Units.val_mkOfMulEqOne]; rw [hsg i]; ring⟩
  -- the map `x ↦ 2 x + 1` goes round `0 1 3 2` on 5 notes and `0 1 3 7` on 15
  have round : ∀ (c : Equiv.Perm (Fin 4)) (u : ZMod n), 2 * u = 1 →
      (∀ i, ∃ k : Fin 4, (c ^ (k : ℕ)) 0 = i) →
      (∀ i, (2 * W.2 i + 1) % W.1 = W.2 (c i) % W.1) →
      IsAffineHomogeneous ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) := by
    intro c u hu hc hW2
    have hm : ∀ i, s i ∈ univ.image s := fun i => mem_image_of_mem s (mem_univ i)
    have step : ∀ i, 2 * s i + (g - s 0) = s (c i) := fun i => by
      have := (ZMod.natCast_eq_natCast_iff' (2 * W.2 i + 1) (W.2 (c i)) n).mpr (by
        rw [hn]; exact hW2 i)
      push_cast at this
      rw [hsg i, hsg (c i)]
      linear_combination g * this
    have one : ∀ i, Carries ((univ.image s : Finset (ZMod n)) : Set (ZMod n)) (s i) (s (c i)) := by
      refine fun i => carries_of_maps (Units.mkOfMulEqOne 2 u hu) (g - s 0)
        (by rw [Units.val_mkOfMulEqOne]; exact step i) fun x hx => ?_
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      rw [Units.val_mkOfMulEqOne, step j]
      exact hm _
    refine isAffineHomogeneous_of_base (a := s 0) fun b hb => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp hb
    obtain ⟨k, rfl⟩ := hc i
    generalize (k : ℕ) = k
    clear hb
    induction k with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (one _)
  simp only [smallModels, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · subst hn
    exact .inl (round (Equiv.swap 2 3 * finRotate 4 * Equiv.swap 2 3) 3 (by decide) (by decide)
      (by decide))
  · exact .inr (except (by decide))
  · exact .inr (except (by decide))
  · exact .inr (except (by decide))
  · subst hn
    exact .inl (round (finRotate 4) 8 (by decide) (by decide) (by decide))

/-! ### The theorem -/

/-- **The four-note chords whose notes are all interchangeable**, on any number of notes: the
affine maps that keep the chord carry any note to any other, or the chord is one of three
exceptions, on 7, 13 and 14 notes. -/
theorem isArcTransitive_tetrad_iff {S : Finset (ZMod n)} (hS : S.card = 4)
    (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤) :
    (cyclicHaar (S : Set (ZMod n))).IsArcTransitive ↔
      IsAffineHomogeneous (S : Set (ZMod n)) ∨ IsExceptionalTetrad S := by
  refine ⟨fun harc => ?_, fun h => h.elim (·.isArcTransitive) (·.isArcTransitive)⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin 4 → ZMod n, Function.Injective s ∧ univ.image s = S := by
    let f := S.equivFinOfCardEq hS
    refine ⟨fun i => (f.symm i : ZMod n), fun i j h => f.symm.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (f.symm i).2, fun hx => ⟨f ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨W, hW, σ, hσ⟩ := exists_pattern hs
  have hs' := hs.comp σ.injective
  have himg : univ.image (s ∘ σ) = univ.image s := by
    rw [← image_image, image_univ_of_surjective σ.surjective]
  rw [← himg] at harc hgen ⊢
  have dist : W ∈ halfModels ++ (triangleModels ++ quarterModels) → False := fun hW =>
    not_isArcTransitive_of_distinguished hs' hσ (distinguished_check W hW) hgen harc
  simp only [patterns, List.mem_append] at hW dist
  rcases hW with ((((hW | hW) | hW) | hW) | hW) | hW
  · exact .inl (homogeneous_of_steady hs' hσ (steady_rigid W hW) hgen harc)
  · exact (dist (.inl hW)).elim
  · exact .inl (homogeneous_of_periodModels hW hσ)
  · exact (dist (.inr (.inl hW))).elim
  · exact (dist (.inr (.inr hW))).elim
  · exact homogeneous_or_exceptional_of_smallModels hs' hW hσ hgen

/-- Away from 7, 13 and 14 notes only the affine reason is left. -/
theorem isArcTransitive_tetrad_iff_homogeneous (h7 : n ≠ 7) (h13 : n ≠ 13) (h14 : n ≠ 14)
    {S : Finset (ZMod n)} (hS : S.card = 4)
    (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤) :
    (cyclicHaar (S : Set (ZMod n))).IsArcTransitive ↔ IsAffineHomogeneous (S : Set (ZMod n)) := by
  rw [isArcTransitive_tetrad_iff hS hgen, or_iff_left]
  rintro ⟨W, hW, hn, -⟩
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl
  exacts [h7 hn, h13 hn, h14 hn]

/-! ### On 12 notes -/

/-- The chords with the affine reason on 12 notes, up to transposition. -/
def twelve : List (Finset (ZMod 12)) :=
  [{0, 3, 4, 7}, {0, 2, 3, 5}, {0, 1, 6, 7}, {0, 2, 6, 8}, {0, 3, 6, 9}]

omit [NeZero n] in
/-- The affine reason does not depend on the transposition. -/
theorem IsAffineHomogeneous.add_right {T : Finset (ZMod n)}
    (h : IsAffineHomogeneous (T : Set (ZMod n))) (t : ZMod n) :
    IsAffineHomogeneous ((T.image (· + t) : Finset (ZMod n)) : Set (ZMod n)) := by
  intro a ha b hb
  obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
  obtain ⟨r, u, rfl, hr⟩ := h a ha' b hb'
  refine carries_of_maps r (u + t - r * t) (by ring) fun x hx => ?_
  obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_, (hr x).mp hx', by ring⟩

/-- The maps `x ↦ r x + y` modulo 12 that carry the note `0` of a chord to the others. -/
def reach (l : List ℕ) : Bool :=
  l.all fun y => [1, 5, 7, 11].any fun r => l.all fun x => l.contains ((r * x + y) % 12)

/-- The chord contains a transposition of one of the five. -/
def listed (l : List ℕ) : Bool :=
  [[0, 3, 4, 7], [0, 2, 3, 5], [0, 1, 6, 7], [0, 2, 6, 8], [0, 3, 6, 9]].any fun T =>
    (List.range 12).any fun t => T.all fun x => l.contains ((x + t) % 12)

set_option maxRecDepth 100000 in
theorem twelve_check : ((List.range 12).all fun a => (List.range 12).all fun b =>
    (List.range 12).all fun c => !reach [0, a, b, c] || listed [0, a, b, c] ||
      a == 0 || b == 0 || c == 0 || a == b || a == c || b == c) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem twelve_affine : ∀ T ∈ twelve, T.card = 4 ∧
    ∀ b ∈ T, ∃ r ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∀ x ∈ T, r * x + b ∈ T := by
  decide +kernel

theorem units_twelve : ∀ r : ZMod 12, (∃ v, r * v = 1) ↔
    r ∈ ({1, 5, 7, 11} : Finset (ZMod 12)) := by decide

/-- The four-note chords with the affine reason on 12 notes are the transpositions of five. -/
theorem isAffineHomogeneous_twelve_iff {S : Finset (ZMod 12)} (hS : S.card = 4) :
    IsAffineHomogeneous (S : Set (ZMod 12)) ↔ ∃ T ∈ twelve, ∃ t, S = T.image (· + t) := by
  constructor
  swap
  · rintro ⟨T, hT, t, rfl⟩
    refine IsAffineHomogeneous.add_right (isAffineHomogeneous_of_base (a := 0) fun b hb => ?_) t
    obtain ⟨r, hr, h⟩ := (twelve_affine T hT).2 b hb
    obtain ⟨v, hv⟩ := (units_twelve r).mpr hr
    exact carries_of_maps (Units.mkOfMulEqOne r v hv) b (by rw [mul_zero, zero_add]) h
  intro h
  obtain ⟨o, p, q, r, hop, hoq, hor, hpq, hpr, hqr, rfl⟩ := card_eq_four.mp hS
  -- the chord read from its first note
  let l : List ℕ := [0, (p - o).val, (q - o).val, (r - o).val]
  have mem : ∀ m : ℕ, (m : ZMod 12) + o ∈ ({o, p, q, r} : Finset (ZMod 12)) ↔
      l.contains (m % 12) = true := by
    intro m
    have e : ∀ x : ZMod 12, (m : ZMod 12) + o = x ↔ m % 12 = (x - o).val := fun x => by
      rw [← ZMod.val_natCast, (ZMod.val_injective 12).eq_iff, eq_sub_iff_add_eq]
    simp only [mem_insert, mem_singleton, e, sub_self, ZMod.val_zero, l, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  have hl : ∀ x ∈ l, (x : ZMod 12) + o ∈ ({o, p, q, r} : Finset (ZMod 12)) ∧ x % 12 = x := by
    intro x hx
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    all_goals exact ⟨by rw [ZMod.natCast_zmod_val, sub_add_cancel]; simp,
      Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  have hreach : reach l = true := by
    refine List.all_eq_true.mpr fun y hy => List.any_eq_true.mpr ?_
    obtain ⟨u, t, hu, hr⟩ := h o (by simp) _ (hl y hy).1
    have hu' := (units_twelve u).mp ⟨_, u.mul_inv⟩
    have key : ∀ k : ℕ, (u : ZMod 12) = k → (l.all fun x => l.contains ((k * x + y) % 12)) = true :=
      fun k hk => List.all_eq_true.mpr fun x hx => (mem _).mp (by
        have := (hr _).mp (hl x hx).1
        rw [show (((k * x + y : ℕ) : ZMod 12)) + o = u * (x + o) + t by
          push_cast; rw [← hk]; linear_combination -hu]
        exact this)
    simp only [mem_insert, mem_singleton] at hu'
    rcases hu' with hu' | hu' | hu' | hu'
    · exact ⟨1, by decide, key 1 (by simpa using hu')⟩
    · exact ⟨5, by decide, key 5 (by simpa using hu')⟩
    · exact ⟨7, by decide, key 7 (by simpa using hu')⟩
    · exact ⟨11, by decide, key 11 (by simpa using hu')⟩
  have hlisted : listed l = true := by
    have c := twelve_check
    simp only [List.all_eq_true, List.mem_range] at c
    have c := c _ (p - o).val_lt _ (q - o).val_lt _ (r - o).val_lt
    have hz : ∀ x : ZMod 12, o ≠ x → (x - o).val ≠ 0 := fun x hx h0 =>
      hx (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
    have hne : ∀ x y : ZMod 12, x ≠ y → (x - o).val ≠ (y - o).val := fun x y hxy h0 =>
      hxy (sub_left_injective (ZMod.val_injective 12 h0))
    change (!reach l || listed l || _ || _ || _ || _ || _ || _) = true at c
    simpa [hreach, hz p hop, hz q hoq, hz r hor, hne p q hpq, hne p r hpr, hne q r hqr] using c
  obtain ⟨T, hT, hTl⟩ := List.any_eq_true.mp hlisted
  obtain ⟨t, -, ht⟩ := List.any_eq_true.mp hTl
  have ht := List.all_eq_true.mp ht
  have hT' : (T.map fun x : ℕ => (x : ZMod 12)).toFinset ∈ twelve := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> simp [twelve]
  refine ⟨_, hT', t + o, (eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => ?_) ?_).symm⟩
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have := (mem (x + t)).mpr (ht x hx')
    rwa [Nat.cast_add, add_assoc] at this
  · rw [card_image_of_injective _ (add_left_injective _), (twelve_affine _ hT').1, hS]

/-- **On 12 notes the connected four-note chords whose notes are interchangeable are the
transpositions of `{0, 3, 4, 7}`, `{0, 2, 3, 5}` and `{0, 1, 6, 7}`.** -/
theorem isArcTransitive_twelve_iff {S : Finset (ZMod 12)} (hS : S.card = 4)
    (hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤) :
    (cyclicHaar (S : Set (ZMod 12))).IsArcTransitive ↔
      ∃ T ∈ twelve.take 3, ∃ t, S = T.image (· + t) := by
  rw [isArcTransitive_tetrad_iff_homogeneous (by decide) (by decide) (by decide) hS hgen,
    isAffineHomogeneous_twelve_iff hS]
  refine ⟨?_, fun ⟨T, hT, h⟩ => ⟨T, List.mem_of_mem_take hT, h⟩⟩
  rintro ⟨T, hT, t, rfl⟩
  -- the last two do not reach all the notes
  have small : ∀ k : ZMod 12, k * 1 ≠ 0 → (∀ x ∈ T, ∀ y ∈ T, k * (x - y) = 0) → False := by
    intro k hk h
    have h1 : (1 : ZMod 12) ∈ AddSubgroup.closure
        {d | ∃ x ∈ T.image (· + t), ∃ y ∈ T.image (· + t), d = x - y} := hgen ▸ trivial
    refine hk ?_
    clear hgen
    generalize (1 : ZMod 12) = z at h1
    induction h1 using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hd
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      rw [add_sub_add_right_eq_sub]; exact h x' hx' y' hy'
    | zero => exact mul_zero k
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | neg x _ hx => rw [mul_neg, hx, neg_zero]
  simp only [twelve, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [twelve], t, rfl⟩
  · exact ⟨_, by simp [twelve], t, rfl⟩
  · exact ⟨_, by simp [twelve], t, rfl⟩
  · exact (small 6 (by decide) (by decide)).elim
  · exact (small 4 (by decide) (by decide)).elim

set_option maxRecDepth 100000 in
/-- The notes of the major, dominant and minor seventh chords are not interchangeable. -/
theorem not_isArcTransitive_sevenths {S : Finset (ZMod 12)}
    (hS : S ∈ [({0, 4, 7, 11} : Finset (ZMod 12)), {0, 4, 7, 10}, {0, 3, 7, 10}]) :
    ¬ (cyclicHaar (S : Set (ZMod 12))).IsArcTransitive := by
  -- two of the notes are a fifth apart, which is enough to reach all the notes
  have key : ∀ S ∈ [({0, 4, 7, 11} : Finset (ZMod 12)), {0, 4, 7, 10}, {0, 3, 7, 10}],
      S.card = 4 ∧ 7 ∈ S ∧ 0 ∈ S := by decide
  obtain ⟨hc, h7, h0⟩ := key S hS
  have hgen : AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤ := by
    refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
    have h := AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure
      (show (7 : ZMod 12) ∈ {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} from
        ⟨7, h7, 0, h0, (sub_zero _).symm⟩)) (7 * x).val
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val] at h
    have e : ∀ x : ZMod 12, 7 * x * 7 = x := by decide
    rwa [e] at h
  rw [isArcTransitive_twelve_iff hc hgen]
  have none : ∀ S ∈ [({0, 4, 7, 11} : Finset (ZMod 12)), {0, 4, 7, 10}, {0, 3, 7, 10}],
      ¬ ∃ T ∈ twelve.take 3, ∃ t, S = T.image (· + t) := by decide +kernel
  exact none S hS

end SymmetricChords
