module

public import MusicConjectures.Chords.CoverLayers

/-!
# Four-note chords with three notes on the sevenths of the note clock

Let `φ` place the seven sevenths on the note clock, and `A = {0, φ 1, φ 3, s}`: three notes that
form a line of the Fano plane, and one more note. **The nerve of the cover determines `A` up to an
affine map** (`settled_seventh`), when neither `2 * s` nor `3 * s` is a seventh.

This is a case of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof: the layers are kept (`sub_mem_iff_of_meets`), and a renaming of seven indices that keeps the
lines and the opposite lines, with 0 in place, is a multiplication (`seven_linear`).
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- The three indices are on one line `κ + {0, t, t'}`. -/
def OnLine (t t' x y z : ZMod 7) : Prop :=
  ∃ κ, (x = κ ∨ x = κ + t ∨ x = κ + t') ∧ (y = κ ∨ y = κ + t ∨ y = κ + t') ∧
    (z = κ ∨ z = κ + t ∨ z = κ + t')

instance (t t' x y z : ZMod 7) : Decidable (OnLine t t' x y z) := by
  unfold OnLine; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
-- one finite check with many nested quantifiers
/-- A renaming of the seven indices that keeps lines and opposite lines is a multiplication. -/
theorem seven_linear : ∀ t t' : ZMod 7, t ≠ 0 ∧ t' ≠ 0 ∧ t ≠ t' →
    ∀ a : ZMod 7, a ∉ [0] → ∀ c, c ∉ [0, a] ∧ OnLine t t' 0 a c →
    ∀ b, b ∉ [0, a, c] ∧ OnLine (-t) (-t') c b 0 →
    ∀ d, d ∉ [0, a, b, c] ∧ OnLine t t' a b d ∧ OnLine (-t) (-t') d c a →
    ∀ f, f ∉ [0, a, b, c, d] ∧ OnLine t t' b c f ∧ OnLine (-t) (-t') a 0 f →
    ∀ g, g ∉ [0, a, b, c, d, f] ∧ OnLine t t' c d g ∧ OnLine (-t) (-t') b a g →
      b = 2 * a ∧ c = 3 * a ∧ d = 4 * a ∧ f = 5 * a ∧ g = 6 * a := by
  decide +kernel

/-- A line is left in place by no transposition. -/
theorem seven_line_shift : ∀ u d : ZMod 7, u ≠ 0 → (d = 0 ∨ d = u ∨ d = 3 * u) →
    (d + u = 0 ∨ d + u = u ∨ d + u = 3 * u) → (d + 3 * u = 0 ∨ d + 3 * u = u ∨ d + 3 * u = 3 * u) →
    d = 0 := by
  decide +kernel

theorem seven_line_cover : ∀ j : ZMod 7, ∃ i, (i = 0 ∨ i = 1 ∨ i = 3) ∧
    (i + j = 0 ∨ i + j = 1 ∨ i + j = 3) := by
  decide +kernel

theorem seven_cases : ∀ j : ZMod 7,
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
  decide +kernel

variable {n : ℕ} [NeZero n]

/-- **Three notes on the sevenths of the note clock that form a line of the Fano plane, and one more
note**, are determined by the nerve of their cover up to an affine map, when neither the double nor
the triple of the other note is a seventh. -/
theorem settled_seventh (φ : ZMod 7 →+ ZMod n) (hφ : Function.Injective φ) {s : ZMod n}
    (h2 : 2 * s ∉ φ.range) (h3 : 3 * s ∉ φ.range) :
    Settled ({0, φ 1, φ 3, s} : Finset (ZMod n)) := by
  have hs : s ∉ φ.range := fun h => h2 (by rw [two_mul]; exact add_mem h h)
  have ran : ∀ j, φ j ∈ φ.range := fun j => ⟨j, rfl⟩
  have ns : ∀ j, φ j ≠ s := fun j h => hs (h ▸ ran j)
  set A : Finset (ZMod n) := {0, φ 1, φ 3, s} with hAdef
  have memA : ∀ a, a ∈ A ↔ (∃ i, (i = 0 ∨ i = 1 ∨ i = 3) ∧ a = φ i) ∨ a = s := by
    intro a
    simp only [hAdef, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact .inl ⟨0, .inl rfl, by rw [h, map_zero]⟩
      · exact .inl ⟨1, .inr (.inl rfl), h⟩
      · exact .inl ⟨3, .inr (.inr rfl), h⟩
      · exact .inr h
    · rintro (⟨i, rfl | rfl | rfl, h⟩ | h)
      · exact .inl (by rw [h, map_zero])
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  have mφ : ∀ {i : ZMod 7}, (i = 0 ∨ i = 1 ∨ i = 3) → φ i ∈ A := fun hi =>
    (memA _).mpr (.inl ⟨_, hi, rfl⟩)
  have ms : s ∈ A := (memA s).mpr (.inr rfl)
  have n01 : φ 0 ≠ φ 1 := fun h => absurd (hφ h) (by decide)
  have n03 : φ 0 ≠ φ 3 := fun h => absurd (hφ h) (by decide)
  have n13 : φ 1 ≠ φ 3 := fun h => absurd (hφ h) (by decide)
  have cA : A.card = 4 := by
    rw [hAdef, ← map_zero φ, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> simp only [mem_insert, mem_singleton, not_or]
    · exact ns 3
    · exact ⟨n13, ns 1⟩
    · exact ⟨n01, n03, ns 0⟩
  have hper : Function.Injective fun x : ZMod n => A.image (x - ·) := by
    intro x x' hxx
    have shift : ∀ a ∈ A, a + (x' - x) ∈ A := by
      intro a ha
      have : x - a ∈ A.image (x' - ·) := by
        rw [← show A.image (x - ·) = A.image (x' - ·) from hxx]; exact mem_image_of_mem _ ha
      obtain ⟨c, hc, hce⟩ := mem_image.mp this
      rwa [show a + (x' - x) = c by linear_combination hce]
    have hd : x' - x ∈ φ.range := by
      have h₀ := shift _ (mφ (.inl rfl))
      rw [map_zero, zero_add] at h₀
      rcases (memA _).mp h₀ with ⟨i, -, h⟩ | h
      · exact ⟨i, h.symm⟩
      · have h₁ := shift _ (mφ (.inr (.inl rfl)))
        rw [h] at h₁
        rcases (memA _).mp h₁ with ⟨i, -, h'⟩ | h'
        · exact absurd ⟨i - 1, by rw [map_sub]; linear_combination -h'⟩ hs
        · exact absurd (by rw [map_zero]; linear_combination -h') n01
    rcases (memA _).mp (shift s ms) with ⟨i, -, h⟩ | h
    · refine absurd ?_ hs
      convert sub_mem (ran i) hd using 1; linear_combination h
    · linear_combination -h
  intro B hB hN
  have hAB := cA.trans hB.symm
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso hAB e he
  have hinj := rename_injective hper hY
  -- the layers
  have meets : ∀ d, Meets A d ↔ d ∈ φ.range ∨ d ∈ ({s, s - φ 1, s - φ 3} : Finset (ZMod n)) ∨
      -d ∈ ({s, s - φ 1, s - φ 3} : Finset (ZMod n)) := by
    intro d
    have mS : ∀ c, c ∈ ({s, s - φ 1, s - φ 3} : Finset (ZMod n)) ↔
        ∃ i, (i = 0 ∨ i = 1 ∨ i = 3) ∧ c = s - φ i := by
      intro c
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact ⟨0, .inl rfl, by rw [h, map_zero, sub_zero]⟩
        · exact ⟨1, .inr (.inl rfl), h⟩
        · exact ⟨3, .inr (.inr rfl), h⟩
      · rintro ⟨i, rfl | rfl | rfl, h⟩
        · exact .inl (by rw [h, map_zero, sub_zero])
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    rw [mS, mS]
    constructor
    · rintro ⟨a, ha, hd⟩
      rcases (memA _).mp ha with ⟨i, hi, h⟩ | h <;> rcases (memA _).mp hd with ⟨j, hj, h'⟩ | h'
      · exact .inl ⟨j - i, by rw [map_sub]; linear_combination h - h'⟩
      · exact .inr (.inl ⟨i, hi, by linear_combination h' - h⟩)
      · exact .inr (.inr ⟨j, hj, by linear_combination h - h'⟩)
      · exact .inl ⟨0, by rw [map_zero]; linear_combination h - h'⟩
    · rintro (⟨j, rfl⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · obtain ⟨i, hi, hj⟩ := seven_line_cover j
        exact ⟨φ i, mφ hi, by rw [← map_add]; exact mφ hj⟩
      · exact ⟨φ i, mφ hi, by rw [h, add_sub_cancel]; exact ms⟩
      · refine ⟨s, ms, ?_⟩
        rw [show s + d = φ i by linear_combination -h]; exact mφ hi
  have hcard : Nat.card φ.range = 7 := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective hφ).toEquiv, Nat.card_zmod]
  have hcl : ∀ x y, Y y - Y x ∈ φ.range ↔ y - x ∈ φ.range := by
    refine sub_mem_iff_of_meets φ.range (c := s) (fun c hc => ?_) h2 h3 meets (l := 0)
      (fun _ _ => Nat.zero_le _) ?_ hinj hY
    · simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · rw [sub_self]; exact zero_mem _
      · rw [sub_sub_cancel_left]; exact neg_mem (ran 1)
      · rw [sub_sub_cancel_left]; exact neg_mem (ran 3)
    · have := card_le_three (a := s) (b := s - φ 1) (c := s - φ 3)
      omega
  have hg : ∀ y j, ∃ i, φ i = Y (y + φ j) - Y y := fun y j =>
    (hcl y (y + φ j)).mpr (by rw [add_sub_cancel_left]; exact ran j)
  choose g hg using hg
  have g0 : ∀ y, g y 0 = 0 := fun y => hφ (by rw [hg, map_zero, add_zero, sub_self])
  have ginj : ∀ y, Function.Injective (g y) := fun y i j h => by
    have h' := congrArg φ h
    rw [hg, hg] at h'
    exact hφ (add_left_cancel (hinj (sub_left_injective h')))
  have mem : ∀ y b, b ∈ B → (∃ i, (i = 0 ∨ i = 1 ∨ i = 3) ∧ b = Y (y + φ i) - e y) ∨
      b = Y (y + s) - e y := by
    intro y b hb
    rw [← link hAB hinj hY y] at hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rcases (memA a).mp ha with ⟨i, hi, rfl⟩ | rfl
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr rfl
  have inB : ∀ y, ∀ a ∈ A, Y (y + a) - e y ∈ B := fun y a ha => by
    simpa using rename_mem hY (y + a) ha
  have out : ∀ y j, Y (y + s) - Y (y + φ j) ∉ φ.range := by
    intro y j h
    refine hs ?_
    convert add_mem ((hcl _ _).mp h) (ran j) using 1; ring
  -- the other note is the same from every degree
  have other : ∀ y y', Y (y + s) - e y = Y (y' + s) - e y' := by
    intro y y'
    refine (mem y' _ (inB y s ms)).resolve_left ?_
    rintro ⟨i, hi, h⟩
    have key : ∀ j, (j = 0 ∨ j = 1 ∨ j = 3) → Y (y + φ j) - e y = Y (y' + s) - e y' := by
      intro j hj
      refine (mem y' _ (inB y _ (mφ hj))).resolve_left ?_
      rintro ⟨i', -, h'⟩
      refine out y j ?_
      have : Y (y + s) - Y (y + φ j) = φ (g y' i) - φ (g y' i') := by
        rw [hg, hg]; linear_combination h - h'
      rw [this]
      exact sub_mem (ran _) (ran _)
    have := (key 0 (.inl rfl)).trans (key 1 (.inr (.inl rfl))).symm
    exact n01 (add_left_cancel (hinj (sub_left_injective this)))
  have line : ∀ y y' i, (i = 0 ∨ i = 1 ∨ i = 3) → ∃ i', (i' = 0 ∨ i' = 1 ∨ i' = 3) ∧
      Y (y + φ i) - e y = Y (y' + φ i') - e y' := by
    intro y y' i hi
    refine (mem y' _ (inB y _ (mφ hi))).resolve_right fun h => ?_
    rw [← other y y'] at h
    exact ns i (add_left_cancel (hinj (sub_left_injective h)))
  have pick : ∀ y, ∀ {i : ZMod 7}, (i = 0 ∨ i = 1 ∨ i = 3) →
      g y i = 0 ∨ g y i = g y 1 ∨ g y i = g y 3 := by
    rintro y i (rfl | rfl | rfl)
    · exact .inl (g0 y)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  -- in a layer, lines go to lines and opposite lines to opposite lines
  have lines : ∀ y j, OnLine (g y 1) (g y 3) (g y j) (g y (j + 1)) (g y (j + 3)) := by
    intro y j
    have key : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → ∃ i', (i' = 0 ∨ i' = 1 ∨ i' = 3) ∧
        φ (g y (j + i)) = e (y + φ j) - e y + φ (g y i') := by
      intro i hi
      obtain ⟨i', hi', h⟩ := line (y + φ j) y i hi
      refine ⟨i', hi', ?_⟩
      rw [hg, hg, map_add, ← add_assoc]; linear_combination h
    obtain ⟨i₀, -, h₀⟩ := key 0 (.inl rfl)
    have hκ : φ (g y (j + 0) - g y i₀) = e (y + φ j) - e y := by
      rw [map_sub]; linear_combination h₀
    have fin : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → g y (j + i) = g y (j + 0) - g y i₀ ∨
        g y (j + i) = g y (j + 0) - g y i₀ + g y 1 ∨
        g y (j + i) = g y (j + 0) - g y i₀ + g y 3 := by
      intro i hi
      obtain ⟨i', hi', h⟩ := key i hi
      have h' : g y (j + i) = g y (j + 0) - g y i₀ + g y i' := hφ (by rw [map_add, hκ, h])
      rcases pick y hi' with k | k | k <;> rw [k] at h'
      · exact .inl (by rw [h', add_zero])
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    refine ⟨g y (j + 0) - g y i₀, ?_, fin 1 (.inr (.inl rfl)), fin 3 (.inr (.inr rfl))⟩
    have := fin 0 (.inl rfl)
    rw [add_zero] at this ⊢
    exact this
  have colines : ∀ y p, OnLine (-g y 1) (-g y 3) (g y p) (g y (p - 1)) (g y (p - 3)) := by
    intro y p
    set w := Y (y - s + φ p) + (Y (y + s) - e y) - Y y - (Y y - e y) with hw
    have key : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → ∃ i', (i' = 0 ∨ i' = 1 ∨ i' = 3) ∧
        φ (g y (p - i)) = w - φ (g y i') := by
      intro i hi
      obtain ⟨i', hi', h⟩ := line (y - s + φ (p - i)) y i hi
      have h₁ := other (y - s + φ (p - i)) y
      rw [add_assoc (y - s), ← map_add, sub_add_cancel] at h
      rw [show y - s + φ (p - i) + s = y + φ (p - i) by ring] at h₁
      refine ⟨i', hi', ?_⟩
      rw [hg, hg, hw]; linear_combination h₁ - h
    obtain ⟨i₀, -, h₀⟩ := key 0 (.inl rfl)
    have hκ : φ (g y (p - 0) + g y i₀) = w := by rw [map_add]; linear_combination h₀
    have fin : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → g y (p - i) = g y (p - 0) + g y i₀ ∨
        g y (p - i) = g y (p - 0) + g y i₀ + -g y 1 ∨
        g y (p - i) = g y (p - 0) + g y i₀ + -g y 3 := by
      intro i hi
      obtain ⟨i', hi', h⟩ := key i hi
      have h' : g y (p - i) = g y (p - 0) + g y i₀ - g y i' := hφ (by rw [map_sub, hκ, h])
      rcases pick y hi' with k | k | k <;> rw [k] at h'
      · exact .inl (by rw [h', sub_zero])
      · exact .inr (.inl (by rw [h', sub_eq_add_neg]))
      · exact .inr (.inr (by rw [h', sub_eq_add_neg]))
    refine ⟨g y (p - 0) + g y i₀, ?_, fin 1 (.inr (.inl rfl)), fin 3 (.inr (.inr rfl))⟩
    have := fin 0 (.inl rfl)
    rw [sub_zero] at this ⊢
    exact this
  have linear : ∀ y j, g y j = j * g y 1 := by
    intro y
    have ne : ∀ {i j : ZMod 7}, i ≠ j → g y i ≠ g y j := fun h h' => h (ginj y h')
    have ne0 : ∀ {i : ZMod 7}, i ≠ 0 → g y i ≠ 0 := fun h h' => h (ginj y (h'.trans (g0 y).symm))
    have L := lines y
    have M := colines y
    have l0 := L 0
    have l1 := L 1
    have l2 := L 2
    have l3 := L 3
    have m3 := M 3
    have m4 := M 4
    have m1 := M 1
    have m2 := M 2
    simp only [g0, zero_add, sub_self,
      show (1 : ZMod 7) + 1 = 2 by decide, show (1 : ZMod 7) + 3 = 4 by decide,
      show (2 : ZMod 7) + 1 = 3 by decide, show (2 : ZMod 7) + 3 = 5 by decide,
      show (3 : ZMod 7) + 1 = 4 by decide, show (3 : ZMod 7) + 3 = 6 by decide,
      show (3 : ZMod 7) - 1 = 2 by decide, show (4 : ZMod 7) - 1 = 3 by decide,
      show (4 : ZMod 7) - 3 = 1 by decide, show (1 : ZMod 7) - 3 = 5 by decide,
      show (2 : ZMod 7) - 1 = 1 by decide, show (2 : ZMod 7) - 3 = 6 by decide]
      at l0 l1 l2 l3 m1 m2 m3 m4
    obtain ⟨r2, r3, r4, r5, r6⟩ := seven_linear (g y 1) (g y 3)
      ⟨ne0 (by decide), ne0 (by decide), ne (by decide)⟩ (g y 1)
      (by simpa using ne0 (by decide)) (g y 3)
      ⟨by simpa using ⟨ne0 (by decide), ne (by decide)⟩, l0⟩ (g y 2)
      ⟨by simpa using ⟨ne0 (by decide), ne (by decide), ne (by decide)⟩, m3⟩ (g y 4)
      ⟨by simpa using ⟨ne0 (by decide), ne (by decide), ne (by decide), ne (by decide)⟩, l1, m4⟩
      (g y 5) ⟨by simpa using ⟨ne0 (by decide), ne (by decide), ne (by decide), ne (by decide),
        ne (by decide)⟩, l2, m1⟩ (g y 6)
      ⟨by simpa using ⟨ne0 (by decide), ne (by decide), ne (by decide), ne (by decide),
        ne (by decide), ne (by decide)⟩, l3, m2⟩
    intro j
    rcases seven_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g0, zero_mul]
    · rw [one_mul]
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
  have unfold : ∀ y j, Y (y + φ j) = Y y + φ (j * g y 1) := fun y j => by
    rw [← linear, hg]; ring
  -- the first note is the same from two degrees whose layers have the same slope
  have first : ∀ y y', g y 1 = g y' 1 → Y y - e y = Y y' - e y' := by
    intro y y' hu
    have key : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → ∃ i', (i' = 0 ∨ i' = 1 ∨ i' = 3) ∧
        Y y - e y + φ (i * g y 1) = Y y' - e y' + φ (i' * g y 1) := by
      intro i hi
      obtain ⟨i', hi', h⟩ := line y y' i hi
      rw [unfold, unfold, ← hu] at h
      exact ⟨i', hi', by linear_combination h⟩
    obtain ⟨i₀, -, h₀⟩ := key 0 (.inl rfl)
    rw [zero_mul, map_zero, add_zero] at h₀
    have fin : ∀ i, (i = 0 ∨ i = 1 ∨ i = 3) → i₀ * g y 1 + i * g y 1 = 0 ∨
        i₀ * g y 1 + i * g y 1 = g y 1 ∨ i₀ * g y 1 + i * g y 1 = 3 * g y 1 := by
      intro i hi
      obtain ⟨i', hi', h⟩ := key i hi
      have h' : i₀ * g y 1 + i * g y 1 = i' * g y 1 :=
        hφ (by rw [map_add]; linear_combination h - h₀)
      rcases hi' with rfl | rfl | rfl
      · exact .inl (by rw [h', zero_mul])
      · exact .inr (.inl (by rw [h', one_mul]))
      · exact .inr (.inr h')
    have hu0 : g y 1 ≠ 0 := fun h => absurd (ginj y (h.trans (g0 y).symm)) (by decide)
    have := seven_line_shift (g y 1) (i₀ * g y 1) hu0
      (by simpa using fin 0 (.inl rfl)) (by simpa using fin 1 (.inr (.inl rfl)))
      (fin 3 (.inr (.inr rfl)))
    rw [h₀, this, map_zero, add_zero]
  have slopeφ : ∀ y j, g (y + φ j) 1 = g y 1 := by
    intro y j
    refine hφ ?_
    rw [hg, add_assoc, ← map_add, unfold, unfold, ← sub_eq_zero]
    rw [add_mul, one_mul, map_add]; ring
  have slopes : ∀ y, g (y + s) 1 = g y 1 := by
    intro y
    refine hφ ?_
    rw [hg, hg, show y + s + φ 1 = y + φ 1 + s by ring]
    linear_combination other (y + φ 1) y - first (y + φ 1) y (slopeφ y 1)
  have slope : ∀ d ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ x, g (x + d) 1 = g x 1 := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha =>
      intro x
      rcases (memA a).mp (mem_coe.mp ha) with ⟨i, -, rfl⟩ | rfl
      · exact slopeφ x i
      · exact slopes x
    | zero => intro x; rw [add_zero]
    | add d d' _ _ ih ih' => intro x; rw [← add_assoc, ih', ih]
    | neg d _ ih =>
      intro x
      have := ih (x + -d)
      rwa [neg_add_cancel_right, eq_comm] at this
  refine affineEquiv_of_rename_const (Y := Y) he (by simp [hAdef]) fun x hx c hc => ?_
  have hc' := AddSubgroup.subset_closure (mem_coe.mpr hc)
  have hu : g (x - c) 1 = g (0 - c) 1 := by
    have h₁ := slope _ (sub_mem hx hc') 0
    have h₂ := slope _ (neg_mem hc') 0
    rw [zero_add] at h₁ h₂
    rw [h₁, zero_sub, h₂]
  rcases (memA c).mp hc with ⟨i, -, rfl⟩ | rfl
  · have h₁ := unfold (x - φ i) i
    have h₂ := unfold (0 - φ i) i
    rw [sub_add_cancel] at h₁ h₂
    rw [h₁, h₂, hu]
    linear_combination first _ _ hu
  · have := other (x - c) (0 - c)
    rwa [sub_add_cancel, sub_add_cancel] at this

/-- The equal divisions of the note clock in `q` parts. -/
theorem exists_division {q k : ℕ} [NeZero q] (hn : n = q * k) :
    ∃ φ : ZMod q →+ ZMod n, Function.Injective φ ∧ φ 1 = k ∧
      ∀ x ∈ φ.range, (q : ZMod n) * x = 0 := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, mul_zero])
  have hqk : (q : ZMod n) * k = 0 := by
    rw [← Nat.cast_mul, ← hn]; exact ZMod.natCast_self n
  let φ : ZMod q →+ ZMod n := ZMod.lift q ⟨zmultiplesHom (ZMod n) (k : ZMod n), by simpa using hqk⟩
  have hval : ∀ m : ℕ, φ (m : ZMod q) = ((m * k : ℕ) : ZMod n) := by
    intro m
    have := ZMod.lift_coe q ⟨zmultiplesHom (ZMod n) (k : ZMod n), by simpa using hqk⟩ (m : ℤ)
    simpa using this
  refine ⟨φ, ?_, by simpa using hval 1, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← ZMod.natCast_zmod_val x, hval, ZMod.natCast_eq_zero_iff] at hx
    have h₁ : x.val * k < n := by rw [hn]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hk
    have h₂ := Nat.eq_zero_of_dvd_of_lt hx h₁
    exact (ZMod.val_eq_zero x).mp ((Nat.mul_eq_zero.mp h₂).resolve_right hk.ne')
  · rintro _ ⟨x, rfl⟩
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- The same on `n = 7 * k` degrees: the notes `0`, `k`, `3 * k` and `s`, when `14 * s ≠ 0` and
`21 * s ≠ 0`. -/
theorem settled_line_of_sevenths {k : ℕ} (hn : n = 7 * k) {s : ZMod n} (h2 : 14 * s ≠ 0)
    (h3 : 21 * s ≠ 0) : Settled ({0, (k : ZMod n), 3 * (k : ZMod n), s} : Finset (ZMod n)) := by
  obtain ⟨φ, hφ, h1, hr⟩ := exists_division hn
  have e3 : φ 3 = 3 * (k : ZMod n) := by
    rw [show (3 : ZMod 7) = 1 + 1 + 1 by decide, map_add, map_add, h1]; ring
  rw [← e3, ← h1]
  refine settled_seventh φ hφ (fun h => h2 ?_) (fun h => h3 ?_)
  · have := hr _ h
    push_cast at this; linear_combination this
  · have := hr _ h
    push_cast at this; linear_combination this

end OrbitCover
