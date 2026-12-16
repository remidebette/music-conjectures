module

public import MusicConjectures.Chords.TetradSeventh

/-!
# Four-note chords with two pairs of notes on the fifths of the note clock

Let `φ` place the five fifths on the note clock, and `A = {0, φ 1, s, s + φ 2}`: a pair of notes one
fifth apart and a pair two fifths apart. **The nerve of the cover determines `A` up to an affine
map** (`settled_fifth`), when neither `2 * s` nor `3 * s` is a fifth.

This is a case of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof: the layers are kept (`sub_mem_iff_of_meets`), each pair is followed from degree to degree,
and the renaming goes through a layer in equal steps, the same in all the layers that can be
reached.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- Two pairs `{0, u}` and `{κ, κ + u'}` that are equal. -/
theorem five_pair : ∀ u u' κ : ZMod 5, u ≠ 0 → u' ≠ 0 → (κ = 0 ∨ κ = u) →
    (κ + u' = 0 ∨ κ + u' = u) → (u' = u ∧ κ = 0) ∨ u' = -u := by
  decide +kernel

theorem five_neg : ∀ u : ZMod 5, u ≠ 0 → u ≠ -u := by decide +kernel

theorem five_double : ∀ u : ZMod 5, u ≠ 0 → 2 * u ≠ 0 := by decide +kernel

theorem five_missing : ∀ j : ZMod 5,
    3 ≤ (univ.filter fun i : ZMod 5 => i ≠ 3 ∧ i - j ≠ 3).card := by
  decide +kernel

theorem five_cover : ∀ j : ZMod 5, j = 0 ∨ j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 := by decide +kernel

theorem five_cover' : ∀ j : ZMod 5, j ≠ 3 → j = 0 ∨ j = 2 ∨ j = -1 ∨ j = 2 - 1 := by
  decide +kernel

variable {n : ℕ} [NeZero n]

/-- **Two notes a fifth of the note clock apart and two notes two fifths apart** are determined by
the nerve of their cover up to an affine map, when neither the double nor the triple of the interval
between the pairs is a fifth. -/
theorem settled_fifth (φ : ZMod 5 →+ ZMod n) (hφ : Function.Injective φ) {s : ZMod n}
    (h2 : 2 * s ∉ φ.range) (h3 : 3 * s ∉ φ.range) :
    Settled ({0, φ 1, s, s + φ 2} : Finset (ZMod n)) := by
  have hs : s ∉ φ.range := fun h => h2 (by rw [two_mul]; exact add_mem h h)
  have ran : ∀ j, φ j ∈ φ.range := fun j => ⟨j, rfl⟩
  set A : Finset (ZMod n) := {0, φ 1, s, s + φ 2} with hAdef
  have memA : ∀ a, a ∈ A ↔ a = 0 ∨ a = φ 1 ∨ a = s ∨ a = s + φ 2 := fun a => by simp [hAdef]
  have m0 : (0 : ZMod n) ∈ A := (memA _).mpr (.inl rfl)
  have m1 : φ 1 ∈ A := (memA _).mpr (.inr (.inl rfl))
  have ms : s ∈ A := (memA _).mpr (.inr (.inr (.inl rfl)))
  have mt : s + φ 2 ∈ A := (memA _).mpr (.inr (.inr (.inr rfl)))
  have φ1 : φ 1 ≠ 0 := fun h => absurd (hφ (h.trans (map_zero φ).symm)) (by decide)
  have φ2 : φ 2 ≠ 0 := fun h => absurd (hφ (h.trans (map_zero φ).symm)) (by decide)
  have st : ∀ i j, s + φ i ≠ φ j := fun i j h => hs (by
    have := sub_mem (ran j) (ran i); rwa [← h, add_sub_cancel_right] at this)
  have cA : A.card = 4 := by
    rw [hAdef, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> simp only [mem_insert, mem_singleton, not_or]
    · exact fun h => φ2 (by linear_combination -h)
    · exact ⟨fun h => hs (h ▸ ran 1), fun h => st 2 1 h.symm⟩
    · exact ⟨φ1.symm, fun h => hs (h ▸ zero_mem _),
        fun h => st 2 0 (by rw [map_zero]; exact h.symm)⟩
  have hper : Function.Injective fun x : ZMod n => A.image (x - ·) := by
    intro x x' hxx
    have shift : ∀ a ∈ A, a + (x' - x) ∈ A := by
      intro a ha
      have : x - a ∈ A.image (x' - ·) := by
        rw [← show A.image (x - ·) = A.image (x' - ·) from hxx]; exact mem_image_of_mem _ ha
      obtain ⟨c, hc, hce⟩ := mem_image.mp this
      rwa [show a + (x' - x) = c by linear_combination hce]
    have up : ∀ j, x' - x = s + φ j → False := by
      intro j hd
      have h := shift _ ms
      rw [hd] at h
      rcases (memA _).mp h with h | h | h | h
      · refine h2 ?_
        rw [show 2 * s = -φ j by linear_combination h]; exact neg_mem (ran j)
      · refine h2 ?_
        rw [show 2 * s = φ 1 - φ j by linear_combination h]; exact sub_mem (ran 1) (ran j)
      · refine hs ?_
        rw [show s = -φ j by linear_combination h]; exact neg_mem (ran j)
      · refine hs ?_
        rw [show s = φ 2 - φ j by linear_combination h]; exact sub_mem (ran 2) (ran j)
    have h₀ := shift _ m0
    rw [zero_add] at h₀
    rcases (memA _).mp h₀ with h | h | h | h
    · linear_combination -h
    · have h₁ := shift _ m1
      rw [h, ← map_add] at h₁
      rcases (memA _).mp h₁ with h' | h' | h' | h'
      · exact absurd (hφ (h'.trans (map_zero φ).symm)) (by decide)
      · exact absurd (hφ h') (by decide)
      · exact absurd (h' ▸ ran _) hs
      · exact absurd h'.symm (st _ _)
    · exact (up 0 (by rw [h, map_zero, add_zero])).elim
    · exact (up 2 h).elim
  intro B hB hN
  have hAB := cA.trans hB.symm
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso hAB e he
  have hinj := rename_injective hper hY
  -- the layers
  set S : Finset (ZMod n) := (univ.filter fun i : ZMod 5 => i ≠ 3).image (fun i => s + φ i) with hS
  have mS : ∀ c, c ∈ S ↔ ∃ i, i ≠ 3 ∧ c = s + φ i := by
    intro c
    simp only [hS, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  have meets : ∀ d, Meets A d ↔ d ∈ φ.range ∨ d ∈ S ∨ -d ∈ S := by
    intro d
    rw [mS, mS]
    constructor
    · rintro ⟨a, ha, hd⟩
      rcases (memA _).mp ha with h | h | h | h <;> rcases (memA _).mp hd with h' | h' | h' | h'
      · exact .inl ⟨0, by rw [map_zero]; linear_combination h - h'⟩
      · exact .inl ⟨1, by linear_combination h - h'⟩
      · exact .inr (.inl ⟨0, by decide, by rw [map_zero]; linear_combination h' - h⟩)
      · exact .inr (.inl ⟨2, by decide, by linear_combination h' - h⟩)
      · exact .inl ⟨-1, by rw [map_neg]; linear_combination h - h'⟩
      · exact .inl ⟨0, by rw [map_zero]; linear_combination h - h'⟩
      · exact .inr (.inl ⟨-1, by decide, by rw [map_neg]; linear_combination h' - h⟩)
      · exact .inr (.inl ⟨2 - 1, by decide, by rw [map_sub]; linear_combination h' - h⟩)
      · exact .inr (.inr ⟨0, by decide, by rw [map_zero]; linear_combination h - h'⟩)
      · exact .inr (.inr ⟨-1, by decide, by rw [map_neg]; linear_combination h - h'⟩)
      · exact .inl ⟨0, by rw [map_zero]; linear_combination h - h'⟩
      · exact .inl ⟨2, by linear_combination h - h'⟩
      · exact .inr (.inr ⟨2, by decide, by linear_combination h - h'⟩)
      · exact .inr (.inr ⟨2 - 1, by decide, by rw [map_sub]; linear_combination h - h'⟩)
      · exact .inl ⟨-2, by rw [map_neg]; linear_combination h - h'⟩
      · exact .inl ⟨0, by rw [map_zero]; linear_combination h - h'⟩
    · have pos : ∀ d, (∃ i, i ≠ 3 ∧ d = s + φ i) → ∃ a ∈ A, a + d ∈ A := by
        rintro d ⟨i, hi, rfl⟩
        rcases five_cover' i hi with rfl | rfl | rfl | rfl
        · exact ⟨0, m0, by rw [map_zero, add_zero, zero_add]; exact ms⟩
        · exact ⟨0, m0, by rw [zero_add]; exact mt⟩
        · exact ⟨φ 1, m1, by
            rw [map_neg, show φ 1 + (s + -φ 1) = s by ring]; exact ms⟩
        · exact ⟨φ 1, m1, by
            rw [map_sub, show φ 1 + (s + (φ 2 - φ 1)) = s + φ 2 by ring]; exact mt⟩
      rintro (⟨j, rfl⟩ | h | h)
      · rcases five_cover j with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, m0, by rw [map_zero, add_zero]; exact m0⟩
        · exact ⟨0, m0, by rw [zero_add]; exact m1⟩
        · exact ⟨φ 1, m1, by rw [map_neg, add_neg_cancel]; exact m0⟩
        · exact ⟨s, ms, mt⟩
        · exact ⟨s + φ 2, mt, by rw [map_neg, add_neg_cancel_right]; exact ms⟩
      · exact pos d h
      · obtain ⟨a, ha, h'⟩ := pos _ h
        exact ⟨a + -d, h', by rw [neg_add_cancel_right]; exact ha⟩
  have hcard : Nat.card φ.range = 5 := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective hφ).toEquiv, Nat.card_zmod]
  have sinj : Function.Injective fun i => s + φ i := fun i j h => hφ (add_left_cancel h)
  have hcl : ∀ x y, Y y - Y x ∈ φ.range ↔ y - x ∈ φ.range := by
    refine sub_mem_iff_of_meets φ.range (c := s) (fun c hc => ?_) h2 h3 meets (l := 3) ?_ ?_ hinj hY
    · obtain ⟨i, -, rfl⟩ := (mS c).mp hc
      rw [add_sub_cancel_left]; exact ran i
    · rintro _ ⟨j, rfl⟩
      refine (five_missing j).trans ?_
      rw [← card_image_of_injective _ sinj]
      refine card_le_card fun c hc => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      obtain ⟨h, h'⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨(mS _).mpr ⟨i, h, rfl⟩,
        (mS _).mpr ⟨i - j, h', by rw [map_sub]; ring⟩⟩
    · have h₁ : S.card = 4 := by
        rw [hS, card_image_of_injective _ sinj]; decide
      omega
  have hg : ∀ y j, ∃ i, φ i = Y (y + φ j) - Y y := fun y j =>
    (hcl y (y + φ j)).mpr (by rw [add_sub_cancel_left]; exact ran j)
  choose g hg using hg
  have g0 : ∀ y, g y 0 = 0 := fun y => hφ (by rw [hg, map_zero, add_zero, sub_self])
  have gne : ∀ y {j}, j ≠ 0 → g y j ≠ 0 := fun y j hj h => hj (hφ (by
    have h' := congrArg φ h
    rw [hg, map_zero] at h'
    rw [map_zero]
    exact add_left_cancel (a := y) (by rw [add_zero]; exact hinj (sub_eq_zero.mp h'))))
  have inB : ∀ y, ∀ a ∈ A, Y (y + a) - e y ∈ B := fun y a ha => by
    simpa using rename_mem hY (y + a) ha
  have pB : ∀ y, Y y - e y ∈ B := fun y => by simpa using inB y 0 m0
  have mem : ∀ y b, b ∈ B → b = Y y - e y ∨ b = Y y - e y + φ (g y 1) ∨ b = Y (y + s) - e y ∨
      b = Y (y + s) - e y + φ (g (y + s) 2) := by
    intro y b hb
    rw [← link hAB hinj hY y] at hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rcases (memA a).mp ha with rfl | rfl | rfl | rfl
    · exact .inl (by rw [add_zero])
    · exact .inr (.inl (by rw [hg]; ring))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (by rw [hg, add_assoc]; ring)))
  have far : ∀ y, Y (y + s) - Y y ∉ φ.range := fun y h => hs (by simpa using (hcl _ _).mp h)
  have far2 : ∀ y, Y (y + s + s) - Y y ∉ φ.range := fun y h => h2 (by
    have := (hcl _ _).mp h
    rwa [show y + s + s - y = 2 * s by ring] at this)
  -- the two pairs of the second chord, seen from `y`
  have near : ∀ y b, b ∈ B → b - (Y y - e y) ∈ φ.range →
      b = Y y - e y ∨ b = Y y - e y + φ (g y 1) := by
    intro y b hb h
    rcases mem y b hb with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · refine absurd ?_ (far y)
      rw [show Y (y + s) - Y y = b - (Y y - e y) by linear_combination -h']; exact h
    · refine absurd ?_ (far y)
      rw [show Y (y + s) - Y y = b - (Y y - e y) - φ (g (y + s) 2) by linear_combination -h']
      exact sub_mem h (ran _)
  have away : ∀ y b, b ∈ B → b - (Y y - e y) ∉ φ.range →
      b = Y (y + s) - e y ∨ b = Y (y + s) - e y + φ (g (y + s) 2) := by
    intro y b hb h
    rcases mem y b hb with h' | h' | h' | h'
    · exact absurd (by rw [h', sub_self]; exact zero_mem _) h
    · exact absurd (by rw [h', add_sub_cancel_left]; exact ran _) h
    · exact .inl h'
    · exact .inr h'
  have away' : ∀ y b, b ∈ B → b - (Y y - e y) ∉ φ.range → b - (Y (y + s) - e y) ∈ φ.range := by
    intro y b hb h
    rcases away y b hb h with h' | h'
    · rw [h', sub_self]; exact zero_mem _
    · rw [h', add_sub_cancel_left]; exact ran _
  -- if the first pair at `y'` is the second pair at `y`, the interval between the pairs turns over
  have turn : ∀ y y', Y y' - e y' - (Y y - e y) ∉ φ.range →
      Y (y' + s) - Y y' + (Y (y + s) - Y y) ∈ φ.range := by
    intro y y' h
    have h₁ := away' y _ (pB y') h
    have h₄ : Y (y' + s) - e y' - (Y y - e y) ∈ φ.range := by
      by_contra h₃
      have h₅ := away' y _ (inB y' s ms) h₃
      refine far y' ?_
      convert sub_mem h₅ h₁ using 1; ring
    convert sub_mem h₄ h₁ using 1; ring
  have keep_s : ∀ y, Y (y + s) - e (y + s) - (Y y - e y) ∈ φ.range := by
    intro y
    by_contra h
    refine far2 y ?_
    convert turn y (y + s) h using 1; ring
  have keep_φ : ∀ y j, Y (y + φ j) - e (y + φ j) - (Y y - e y) ∈ φ.range := by
    intro y j
    by_contra h
    have h₁ := turn y (y + φ j) h
    have h₂ := (hcl (y + s) (y + φ j + s)).mpr (by
      rw [show y + φ j + s - (y + s) = φ j by ring]; exact ran j)
    have h₃ := (hcl y (y + φ j)).mpr (by rw [add_sub_cancel_left]; exact ran j)
    -- twice the interval between the pairs is a fifth
    have h₄ : 2 * (Y (y + s) - Y y) ∈ φ.range := by
      convert add_mem (sub_mem h₁ h₂) h₃ using 1; ring
    have h₅ : Y (y + s + s) - e (y + s) - (Y y - e y) ∉ φ.range := by
      intro h'
      refine far (y + s) ?_
      convert sub_mem h' (keep_s y) using 1; ring
    have h₆ := away' y _ (inB (y + s) s ms) h₅
    refine far2 y ?_
    convert add_mem (sub_mem h₆ (keep_s y)) h₄ using 1; ring
  -- the first pair is followed from `y` to `y'`
  have pair : ∀ y y', Y y' - e y' - (Y y - e y) ∈ φ.range →
      (g y' 1 = g y 1 ∧ Y y' - e y' = Y y - e y) ∨ g y' 1 = -g y 1 := by
    intro y y' h
    obtain ⟨κ, hκ⟩ := h
    have h₁ := near y _ (pB y') ⟨κ, hκ⟩
    have h₂ := near y _ (inB y' _ m1) (by
      convert add_mem (ran κ) (ran (g y' 1)) using 1
      rw [hκ, hg]; ring)
    have k₁ : κ = 0 ∨ κ = g y 1 := by
      rcases h₁ with h₁ | h₁
      · exact .inl (hφ (by rw [map_zero]; linear_combination hκ + h₁))
      · exact .inr (hφ (by linear_combination hκ + h₁))
    have k₂ : κ + g y' 1 = 0 ∨ κ + g y' 1 = g y 1 := by
      have hh : φ (κ + g y' 1) = Y (y' + φ 1) - e y' - (Y y - e y) := by
        rw [map_add, hκ, hg]; ring
      rcases h₂ with h₂ | h₂
      · exact .inl (hφ (by rw [hh, map_zero]; linear_combination h₂))
      · exact .inr (hφ (by rw [hh]; linear_combination h₂))
    rcases five_pair _ _ _ (gne y (by decide)) (gne y' (by decide)) k₁ k₂ with ⟨h, h'⟩ | h
    · refine .inl ⟨h, ?_⟩
      rw [h', map_zero] at hκ
      linear_combination -hκ
    · exact .inr h
  have next : ∀ y, g (y + φ 1) 1 = g y 1 ∧ Y (y + φ 1) - e (y + φ 1) = Y y - e y := by
    intro y
    refine (pair y (y + φ 1) (keep_φ y 1)).resolve_right fun h => ?_
    have h₁ := congrArg φ h
    rw [map_neg, hg, hg, add_assoc, ← map_add] at h₁
    exact gne y (j := 1 + 1) (by decide) (hφ (by rw [hg, map_zero]; linear_combination h₁))
  have nexts : ∀ m : ℕ, ∀ y, g (y + φ m) 1 = g y 1 ∧
      Y (y + φ m) - e (y + φ m) = Y y - e y ∧ Y (y + φ m) = Y y + φ (m * g y 1) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      obtain ⟨a₁, a₂, a₃⟩ := ih y
      obtain ⟨b₁, b₂⟩ := next (y + φ m)
      have eq : y + φ ((m + 1 : ℕ) : ZMod 5) = y + φ m + φ 1 := by
        rw [Nat.cast_succ, map_add]; ring
      rw [eq]
      refine ⟨b₁.trans a₁, b₂.trans a₂, ?_⟩
      have := hg (y + φ m) 1
      rw [a₁] at this
      rw [Nat.cast_succ, add_mul, one_mul, map_add]
      linear_combination a₃ - this
  have layer : ∀ j y, g (y + φ j) 1 = g y 1 ∧ Y (y + φ j) - e (y + φ j) = Y y - e y ∧
      Y (y + φ j) = Y y + φ (j * g y 1) := by
    intro j
    rw [← ZMod.natCast_zmod_val j]
    exact nexts _
  have g2 : ∀ y, g y 2 = 2 * g y 1 := fun y => hφ (by rw [hg, (layer 2 y).2.2]; ring)
  -- the second pair is followed too
  have second : ∀ y y', Y y' - e y' - (Y y - e y) ∈ φ.range → g (y' + s) 1 = g (y + s) 1 →
      Y (y' + s) - e y' = Y (y + s) - e y := by
    intro y y' h hu
    have no : ∀ b, b - (Y (y' + s) - e y') ∈ φ.range → b - (Y y - e y) ∉ φ.range := by
      intro b hb h'
      refine far y' ?_
      convert sub_mem (sub_mem h' hb) h using 1; ring
    have h₁ := away y _ (inB y' s ms) (no _ (by rw [sub_self]; exact zero_mem _))
    have h₂ := away y _ (inB y' _ mt) (no _ (by
      rw [← add_assoc]
      convert ran (g (y' + s) 2) using 1
      rw [hg]; ring))
    obtain ⟨κ, hκ⟩ := away' y _ (inB y' s ms) (no _ (by rw [sub_self]; exact zero_mem _))
    have u0 := five_double _ (gne (y + s) (j := 1) (by decide))
    have k₁ : κ = 0 ∨ κ = 2 * g (y + s) 1 := by
      rcases h₁ with h₁ | h₁
      · exact .inl (hφ (by rw [map_zero]; linear_combination hκ + h₁))
      · rw [g2] at h₁
        exact .inr (hφ (by linear_combination hκ + h₁))
    have k₂ : κ + 2 * g (y + s) 1 = 0 ∨ κ + 2 * g (y + s) 1 = 2 * g (y + s) 1 := by
      have hh : φ (κ + 2 * g (y + s) 1) = Y (y' + (s + φ 2)) - e y' - (Y (y + s) - e y) := by
        rw [map_add, hκ, ← hu, ← g2, hg, add_assoc]; ring
      rcases h₂ with h₂ | h₂
      · exact .inl (hφ (by rw [hh, map_zero]; linear_combination h₂))
      · rw [g2] at h₂
        exact .inr (hφ (by rw [hh]; linear_combination h₂))
    rcases five_pair _ _ _ u0 u0 k₁ k₂ with ⟨-, h'⟩ | h'
    · rw [h', map_zero] at hκ
      linear_combination -hκ
    · exact absurd h' (five_neg _ u0)
  -- the steps are the same in the next layer
  have slope_s : ∀ y, g (y + s) 1 = g y 1 := by
    intro y
    have hu : g (y + φ 1 + s) 1 = g (y + s) 1 := by
      rw [show y + φ 1 + s = y + s + φ 1 by ring]; exact (next (y + s)).1
    have h₁ := second y (y + φ 1) (keep_φ y 1) hu
    refine hφ ?_
    rw [hg, hg, show y + s + φ 1 = y + φ 1 + s by ring]
    linear_combination h₁ - (next y).2
  have first_s : ∀ y, Y (y + s) - e (y + s) = Y y - e y := by
    intro y
    rcases pair y (y + s) (keep_s y) with h | h
    · exact h.2
    · rw [slope_s] at h
      exact absurd h (five_neg _ (gne y (by decide)))
  have const : ∀ d ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ x,
      g (x + d) 1 = g x 1 ∧ Y (x + d) - e (x + d) = Y x - e x := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha =>
      intro x
      rcases (memA a).mp (mem_coe.mp ha) with rfl | rfl | rfl | rfl
      · rw [add_zero]; exact ⟨rfl, rfl⟩
      · exact next x
      · exact ⟨slope_s x, first_s x⟩
      · rw [← add_assoc]
        obtain ⟨h₁, h₂, -⟩ := layer 2 (x + s)
        exact ⟨h₁.trans (slope_s x), h₂.trans (first_s x)⟩
    | zero => intro x; rw [add_zero]; exact ⟨rfl, rfl⟩
    | add d d' _ _ ih ih' =>
      intro x
      rw [← add_assoc]
      exact ⟨(ih' _).1.trans (ih x).1, (ih' _).2.trans (ih x).2⟩
    | neg d _ ih =>
      intro x
      have := ih (x + -d)
      rw [neg_add_cancel_right] at this
      exact ⟨this.1.symm, this.2.symm⟩
  refine affineEquiv_of_rename_const (Y := Y) he m0 fun x hx c hc => ?_
  have hc' := AddSubgroup.subset_closure (mem_coe.mpr hc)
  obtain ⟨hu, hp⟩ : g (x - c) 1 = g (0 - c) 1 ∧
      Y (x - c) - e (x - c) = Y (0 - c) - e (0 - c) := by
    have h := const x hx (0 - c)
    rwa [show 0 - c + x = x - c by ring] at h
  have hr : Y (x - c + s) - e (x - c) = Y (0 - c + s) - e (0 - c) :=
    second _ _ (by rw [hp, sub_self]; exact zero_mem _) (by rw [slope_s, slope_s, hu])
  rcases (memA c).mp hc with rfl | rfl | rfl | rfl
  · simpa using hp
  · have h₁ := hg (x - φ 1) 1
    have h₂ := hg (0 - φ 1) 1
    rw [sub_add_cancel] at h₁ h₂
    rw [hu] at h₁
    linear_combination h₂ - h₁ + hp
  · rwa [sub_add_cancel, sub_add_cancel] at hr
  · have h₁ := hg (x - (s + φ 2) + s) 2
    have h₂ := hg (0 - (s + φ 2) + s) 2
    rw [show x - (s + φ 2) + s + φ 2 = x by ring, g2, slope_s, hu] at h₁
    rw [show 0 - (s + φ 2) + s + φ 2 = 0 by ring, g2, slope_s] at h₂
    linear_combination h₂ - h₁ + hr

/-- The same on `n = 5 * k` degrees: the notes `0`, `k`, `s` and `s + 2 * k`, when `10 * s ≠ 0` and
`15 * s ≠ 0`. -/
theorem settled_pairs_of_fifths {k : ℕ} (hn : n = 5 * k) {s : ZMod n} (h2 : 10 * s ≠ 0)
    (h3 : 15 * s ≠ 0) : Settled ({0, (k : ZMod n), s, s + 2 * (k : ZMod n)} : Finset (ZMod n)) := by
  obtain ⟨φ, hφ, h1, hr⟩ := exists_division hn
  have e2 : φ 2 = 2 * (k : ZMod n) := by
    rw [show (2 : ZMod 5) = 1 + 1 by decide, map_add, h1]; ring
  rw [← e2, ← h1]
  refine settled_fifth φ hφ (fun h => h2 ?_) (fun h => h3 ?_)
  · have := hr _ h
    push_cast at this; linear_combination this
  · have := hr _ h
    push_cast at this; linear_combination this

end OrbitCover
