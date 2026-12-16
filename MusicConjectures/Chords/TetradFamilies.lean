module

public import MusicConjectures.Chords.TetradHalf
public import MusicConjectures.Chords.TetradNames
public import MusicConjectures.Chords.TetradPeriodic
public import Mathlib.Tactic.NormNum.Prime

/-!
# The four-note chords whose names can change

`TetradNames` settles the chords in which the names of the notes cannot change from one chord of the
cover to the next: 146 of the 177 patterns. This file settles the others.

* A chord with a period (3 patterns) is settled by `TetradPeriodic`.
* With two notes half the note clock apart (17 patterns), only these two can exchange their names
  (`steady_half`). So a nerve isomorphism keeps the pairs of degrees half the note clock apart, and
  `TetradHalf` applies (`affineEquiv_or_halfTwins_of_halfModels`).
* For the other 11 patterns, two chords with isomorphic nerves have the same numbers of walks, which
  leaves three cases (`last_check`). Either both have the three thirds of the note clock, or both
  have three of its four quarters: the fourth note keeps its name, and the steps along it give the
  affine map (`affineEquiv_of_thirds`, `affineEquiv_of_quarters`). Or both have the pattern of the
  same small model, like `{0, 1, 2, 4}` on 7 degrees: their notes are the same multiples of two
  intervals of the same order (`exists_step_of_small`), and no isomorphism is needed.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

theorem image_four (s : Fin 4 → ZMod n) : univ.image s = {s 0, s 1, s 2, s 3} := by
  ext x
  simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, mem_singleton]
  simp [eq_comm]

theorem card_image_four {s : Fin 4 → ZMod n} (hs : Function.Injective s) :
    (univ.image s).card = 4 := by rw [card_image_of_injective _ hs]; rfl

theorem affineEquiv_image_sub (s : Fin 4 → ZMod n) (o : ZMod n) :
    AffineEquiv (univ.image s) (univ.image fun i => s i - o) := by
  refine ⟨1, 1, -o, one_mul 1, ?_⟩
  rw [image_image]
  refine image_congr fun i _ => ?_
  simp only [Function.comp, one_mul, sub_eq_add_neg]

theorem SamePattern.sub_const {s : Fin 4 → ZMod n} {W : ℕ × (Fin 4 → ℕ)} (h : SamePattern s W)
    (o : ZMod n) : SamePattern (fun i => s i - o) W := by
  intro i j k i' j' k'
  rw [← h i j k i' j' k']
  constructor <;> intro e <;> linear_combination e

variable [NeZero n]

/-! ### A period -/

theorem settled_of_periodModels {s : Fin 4 → ZMod n} (hs : Function.Injective s)
    {W : ℕ × (Fin 4 → ℕ)} (hW : W ∈ periodModels) (h : SamePattern s W) :
    Settled (univ.image s) := by
  have r : (2 * W.2 0 + W.2 2) % W.1 = (2 * W.2 1 + W.2 2) % W.1 ∧
      (W.2 0 + W.2 3 + W.2 0) % W.1 = (W.2 1 + W.2 2 + W.2 0) % W.1 := by
    clear h; revert W; decide
  have e₁ := (h 0 0 2 1 1 2).mpr (by simpa only [two_mul] using r.1)
  have e₂ := (h 0 3 0 1 2 0).mpr r.2
  refine settled_of_period (card_image_four hs) fun hinj =>
    hs.ne (show (1 : Fin 4) ≠ 0 by decide) ?_
  refine sub_eq_zero.mp (hinj (?_ : (univ.image s).image (s 1 - s 0 - ·) =
    (univ.image s).image (0 - ·)))
  rw [image_four]
  simp only [image_insert, image_singleton]
  rw [show s 1 - s 0 - s 0 = 0 - s 1 by linear_combination -e₁,
    show s 1 - s 0 - s 1 = 0 - s 0 by ring,
    show s 1 - s 0 - s 2 = 0 - s 3 by linear_combination e₂ - e₁,
    show s 1 - s 0 - s 3 = 0 - s 2 by linear_combination -e₂, insert_comm,
    pair_comm (0 - s 3)]

/-! ### Half the note clock -/

set_option maxRecDepth 100000 in
/-- Two notes half the note clock apart can only exchange their names. -/
theorem steady_half : ∀ W ∈ halfModels, steady W ![0, 0, 1, 1] = true := by decide +kernel

/-- A chord with two notes half the note clock apart is determined up to an affine map and to the
move of one note by half the note clock. -/
theorem affineEquiv_or_halfTwins_of_halfModels {s : Fin 4 → ZMod n} (hs : Function.Injective s)
    {W : ℕ × (Fin 4 → ℕ)} (hW : W ∈ halfModels) (h : SamePattern s W)
    (hper : Function.Injective fun x : ZMod n => (univ.image s).image (x - ·))
    {B : Finset (ZMod n)} (hB : B.card = 4) (hN : NerveIso (univ.image s) B) :
    AffineEquiv (univ.image s) B ∨ HalfTwins (univ.image s) B := by
  have hcard := card_image_four hs
  have r : (2 * W.2 0 + W.2 2) % W.1 = (2 * W.2 1 + W.2 2) % W.1 := by
    clear h; revert W; decide
  have e₁ := (h 0 0 2 1 1 2).mpr (by simpa only [two_mul] using r)
  -- half the note clock
  have d₂ : 2 * (s 1 - s 0) = 0 := by linear_combination -e₁
  have d₀ : s 1 - s 0 ≠ 0 := sub_ne_zero.mpr (hs.ne (by decide))
  obtain ⟨m, hm⟩ : 2 ∣ n := by
    have := addOrderOf_dvd_card (x := s 1 - s 0)
    rwa [addOrderOf_two_pow (k := 0) (by simpa using d₀) (by simpa using d₂), ZMod.card] at this
  have half : ∀ x : ZMod n, 2 * x = 0 → x ≠ 0 → x = m := fun x hx hx0 =>
    (eq_zero_or_half hm (by linear_combination hx)).resolve_left hx0
  have oo := half_add_half hm
  obtain ⟨C, hBC, h0, hCA, hperC, e, he⟩ :=
    exists_zero_mem (hcard.trans hB.symm) hper hN (card_pos.mp (by omega))
  suffices AffineEquiv C (univ.image s) ∨ HalfTwins C (univ.image s) from
    this.imp (fun h => (hBC.trans h).symm) fun h => (h.of_affineEquiv hBC).symm
  choose Y hY using blocks_of_nerveIso hCA e he
  have hinj := rename_injective hperC hY
  -- two notes of `C` with the names `0` and `1` in the chord `z`
  have pair : ∀ z, ∃ a b, a ∈ C ∧ b ∈ C ∧ a = b + m ∧ e (z + m) = e z + m := by
    intro z
    obtain ⟨t, ht, htC, hts⟩ := exists_names hY hs z
    have m₀ := (htC _).mpr ⟨0, rfl⟩
    have m₁ := (htC _).mpr ⟨1, rfl⟩
    have step : ∀ d ∈ AddSubgroup.closure (C : Set (ZMod n)),
        e (z + d - t 0) = e (z + d - t 1) + m := by
      intro d hd
      have name : ∀ i, (i = 0 ∨ i = 1) → Y (z + d) - e (z + d - t i) = s 0 ∨
          Y (z + d) - e (z + d - t i) = s 1 := by
        intro i hi
        obtain ⟨j, -, hj⟩ := mem_image.mp (rename_mem hY (z + d) ((htC _).mpr ⟨i, rfl⟩))
        have := label_stays hY hinj hs h (steady_half W hW) h0 hd z _ ((htC _).mpr ⟨i, rfl⟩) i j
          (hts i) hj.symm
        have key : ∀ i j : Fin 4, (i = 0 ∨ i = 1) →
            (![0, 0, 1, 1] : Fin 4 → Fin 4) i = ![0, 0, 1, 1] j → j = 0 ∨ j = 1 := by decide
        rcases key i j hi this with rfl | rfl
        exacts [.inl hj.symm, .inr hj.symm]
      refine sub_eq_iff_eq_add'.mp (half _ ?_ fun e' => ?_)
      · rcases name 0 (.inl rfl) with a | a <;> rcases name 1 (.inr rfl) with b | b <;>
          first
            | linear_combination 2 * b - 2 * a
            | linear_combination 2 * b - 2 * a + d₂
            | linear_combination 2 * b - 2 * a - d₂
      · exact hs.ne (show (0 : Fin 4) ≠ 1 by decide) (congrArg s (ht (sub_right_injective
          (e.injective (sub_eq_zero.mp e')))))
    have c₀ := AddSubgroup.subset_closure (mem_coe.mpr m₀)
    have c₁ := AddSubgroup.subset_closure (mem_coe.mpr m₁)
    have u₁ := step _ c₀
    have u₂ := step _ (sub_mem (add_mem c₀ c₀) c₁)
    rw [show z + t 0 - t 0 = z by ring] at u₁
    rw [show z + (t 0 + t 0 - t 1) - t 0 = z + t 0 - t 1 by ring] at u₂
    have w : 2 * (t 0 - t 1) = 0 := by
      have := e.injective (show e z = e (z + (t 0 + t 0 - t 1) - t 1) by
        linear_combination u₁ + u₂ + oo)
      linear_combination -this
    have w' := half _ w (sub_ne_zero.mpr (ht.ne (by decide)))
    refine ⟨t 0, t 1, m₀, m₁, by linear_combination w', ?_⟩
    rw [u₁, show z + t 0 - t 1 = z + m by linear_combination w', add_assoc, oo, add_zero]
  -- read `C` from the second of them
  obtain ⟨a, p, ha, hp, rfl, -⟩ := pair 0
  have hC4 : C.card = 4 := hCA.trans hcard
  have hpm : p + m ≠ p := fun e => half_ne_zero hm (by linear_combination e)
  obtain ⟨b, c, hbc, hC⟩ : ∃ b c, b ≠ c ∧ (C.erase p).erase (p + m) = {b, c} :=
    card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hpm, ha⟩), card_erase_of_mem hp, hC4])
  have hCset : C = {p, p + m, b, c} := by
    rw [← hC, insert_erase (mem_erase.mpr ⟨hpm, ha⟩), insert_erase hp]
  have hC' : C.image (· - p) = {0, (m : ZMod n), b - p, c - p} := by
    rw [hCset]; simp only [image_insert, image_singleton, sub_self, add_sub_cancel_left]
  have blk : ∀ x, (C.image (· - p)).image (x - ·) = C.image (x + p - ·) := by
    intro x
    rw [image_image]
    refine image_congr fun a _ => ?_
    simp only [Function.comp]; ring
  have hCC' : AffineEquiv C {0, (m : ZMod n), b - p, c - p} :=
    ⟨1, 1, -p, one_mul 1, by rw [← hC']; exact image_congr fun x _ => by ring⟩
  refine (affineEquiv_or_halfTwins hm ?_ ?_ hcard hper (Y := fun x => Y (x + p)) ?_
    fun x => (pair x).choose_spec.choose_spec.2.2.2).imp hCC'.trans (·.of_affineEquiv hCC')
  · rw [← hC', card_image_of_injective _ (sub_left_injective), hC4]
  · rw [← hC']; intro x y hxy
    simp only [blk] at hxy
    exact add_right_cancel (hperC hxy)
  · intro x; rw [← hC', blk]; exact hY _

/-! ### The three thirds, or three of the four quarters -/

section Last

variable {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}

omit [NeZero n] in
/-- An affine map that sends each note of a chord to a note of the other. -/
theorem affineEquiv_of_forall_mem {A B : Finset (ZMod n)} (hAB : A.card = B.card) {u v t : ZMod n}
    (huv : u * v = 1) (h : ∀ a ∈ A, u * a + t ∈ B) : AffineEquiv A B := by
  refine ⟨u, v, t, huv, eq_of_subset_of_card_le (image_subset_iff.mpr h) ?_⟩
  rw [card_image_of_injective _ fun x y hxy => ?_, hAB]
  have hxy : u * x + t = u * y + t := hxy
  linear_combination v * hxy - (x - y) * huv

/-- **Two chords that contain the three thirds of the note clock**, when the fourth note keeps its
name. -/
theorem affineEquiv_of_thirds {p p' c c' β : ZMod n} (hp : 3 * p = 0) (hp0 : p ≠ 0)
    (hp' : 3 * p' = 0) (hp0' : p' ≠ 0)
    (hAB : ({0, p, 2 * p, c} : Finset (ZMod n)).card =
      ({β, β + p', β + 2 * p', β + c'} : Finset (ZMod n)).card)
    (hY : ∀ x, (({0, p, 2 * p, c} : Finset (ZMod n)).image (x - ·)).map e.toEmbedding =
      ({β, β + p', β + 2 * p', β + c'} : Finset (ZMod n)).image (Y x - ·))
    (hc0 : c ≠ 0 ∧ c ≠ p ∧ c ≠ 2 * p)
    (hc : ∀ x ∈ AddSubgroup.closure (({0, p, 2 * p, c} : Finset (ZMod n)) : Set (ZMod n)),
      Y x - e (x - c) = β + c') :
    AffineEquiv {0, p, 2 * p, c} {β, β + p', β + 2 * p', β + c'} := by
  set A : Finset (ZMod n) := {0, p, 2 * p, c} with hA
  set B : Finset (ZMod n) := {β, β + p', β + 2 * p', β + c'} with hB
  have thirds : ∀ z, 3 * z = 0 → β + z ∈ B := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hB, hz0]
    rcases eq_or_neg_of_triple hz hp' hz0 hp0' with rfl | rfl
    · simp [hB]
    · rw [show β + -p' = β + 2 * p' by linear_combination -hp']; simp [hB]
  have other : ∀ x ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ a ∈ A, a ≠ c →
      3 * e (x - a) = 3 * Y x - 3 * β := by
    intro x hx a ha hac
    have hm := rename_mem hY x ha
    simp only [hB, mem_insert, mem_singleton] at hm
    rcases hm with m | m | m | m
    · linear_combination -3 * m
    · linear_combination -3 * m - hp'
    · linear_combination -3 * m - 2 * hp'
    · exact absurd (rename_inj x (m.trans (hc x hx).symm)) hac
  have e0 : ∀ x ∈ AddSubgroup.closure (A : Set (ZMod n)), 3 * e x = 3 * Y x - 3 * β := by
    intro x hx
    have := other x hx 0 (by simp [hA]) hc0.1.symm
    rwa [sub_zero] at this
  have h0 := zero_mem (AddSubgroup.closure (A : Set (ZMod n)))
  have cm : -c ∈ AddSubgroup.closure (A : Set (ZMod n)) :=
    neg_mem (AddSubgroup.subset_closure (by simp [hA]))
  obtain ⟨u, v, huv, hu⟩ := exists_unit_of_steps 3 e (a := -c) (a' := -c') (fun z hz => by
      by_cases hz0 : z = 0
      · rw [hz0]
      rw [e0 0 h0]
      rcases eq_or_neg_of_triple hz hp hz0 hp0 with rfl | rfl
      · have := other 0 h0 (2 * z) (by simp [hA]) hc0.2.2.symm
        rwa [show 0 - 2 * z = z by linear_combination -hz] at this
      · have := other 0 h0 p (by simp [hA]) hc0.2.1.symm
        rwa [zero_sub] at this) (fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hx : (m : ZMod n) * -c ∈ AddSubgroup.closure (A : Set (ZMod n)) := by
          rw [← nsmul_eq_mul]; exact nsmul_mem cm m
        rw [show ((m + 1 : ℕ) : ZMod n) * -c = m * -c - c by push_cast; ring]
        push_cast
        linear_combination ih - e0 _ hx - 3 * hc _ hx)
  refine affineEquiv_of_forall_mem hAB huv (t := β - (u * c - c')) fun a ha => ?_
  simp only [hA, mem_insert, mem_singleton] at ha
  have j3 : 3 * (u * c - c') = 0 := by linear_combination -hu
  rcases ha with rfl | rfl | rfl | rfl
  · rw [show u * 0 + (β - (u * c - c')) = β + -(u * c - c') by ring]
    exact thirds _ (by linear_combination -j3)
  · rw [show u * a + (β - (u * c - c')) = β + (u * a - (u * c - c')) by ring]
    exact thirds _ (by linear_combination u * hp - j3)
  · rw [show u * (2 * p) + (β - (u * c - c')) = β + (u * (2 * p) - (u * c - c')) by ring]
    exact thirds _ (by linear_combination 2 * u * hp - j3)
  · rw [show u * a + (β - (u * a - c')) = β + c' by ring]; simp [hB]

/-- **Two chords that contain three of the four quarters of the note clock**, when the fourth note
keeps its name. -/
theorem affineEquiv_of_quarters {q q' c c' β : ZMod n} (hq : 4 * q = 0) (hq0 : 2 * q ≠ 0)
    (hq' : 4 * q' = 0) (hq0' : 2 * q' ≠ 0)
    (hAB : ({0, q, -q, c} : Finset (ZMod n)).card =
      ({β, β + q', β - q', β + c'} : Finset (ZMod n)).card)
    (hY : ∀ x, (({0, q, -q, c} : Finset (ZMod n)).image (x - ·)).map e.toEmbedding =
      ({β, β + q', β - q', β + c'} : Finset (ZMod n)).image (Y x - ·))
    (hc0 : c ≠ 0 ∧ c ≠ q ∧ c ≠ -q) (hc0' : c' ≠ 0 ∧ c' ≠ q' ∧ c' ≠ -q')
    (hc : ∀ x ∈ AddSubgroup.closure (({0, q, -q, c} : Finset (ZMod n)) : Set (ZMod n)),
      Y x - e (x - c) = β + c') :
    AffineEquiv {0, q, -q, c} {β, β + q', β - q', β + c'} := by
  set A : Finset (ZMod n) := {0, q, -q, c} with hA
  set B : Finset (ZMod n) := {β, β + q', β - q', β + c'} with hB
  set H := AddSubgroup.closure (A : Set (ZMod n)) with hH
  have q1 : q ≠ 0 := fun e => hq0 (by rw [e, mul_zero])
  have qH : q ∈ H := AddSubgroup.subset_closure (by simp [hA])
  have cH : c ∈ H := AddSubgroup.subset_closure (by simp [hA])
  have other : ∀ x ∈ H, ∀ a ∈ A, a ≠ c → 4 * e (x - a) = 4 * Y x - 4 * β := by
    intro x hx a ha hac
    have hm := rename_mem hY x ha
    simp only [hB, mem_insert, mem_singleton] at hm
    rcases hm with m | m | m | m
    · linear_combination -4 * m
    · linear_combination -4 * m - hq'
    · linear_combination -4 * m + hq'
    · exact absurd (rename_inj x (m.trans (hc x hx).symm)) hac
  -- the quarter that is missing
  have miss : ∀ x ∈ H, Y x - e (x + 2 * q) = β + 2 * q' := by
    intro x hx
    have m₀ := other x hx (-q) (by simp [hA]) hc0.2.2.symm
    have m₁ := other (x + q) (add_mem hx qH) 0 (by simp [hA]) hc0.1.symm
    have m₂ := other (x + q) (add_mem hx qH) (-q) (by simp [hA]) hc0.2.2.symm
    rw [show x - -q = x + q by ring] at m₀
    rw [sub_zero] at m₁
    rw [show x + q - -q = x + 2 * q by ring] at m₂
    have w4 : 4 * (Y x - e (x + 2 * q) - β) = 0 := by linear_combination m₁ - m₀ - m₂
    -- its name is not the name of a note
    have no : ∀ b ∈ B, b ≠ β + c' → Y x - e (x + 2 * q) ≠ b := by
      intro b hb hbc hw
      obtain ⟨a, ha, hab⟩ := rename_surj hY x hb
      have hac : a ≠ c := fun e' => hbc (by rw [← hab, e', hc x hx])
      have ea : x - a = x + 2 * q := e.injective (sub_right_injective (hab.trans hw.symm))
      simp only [hA, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hq0 (by linear_combination -ea)
      · exact q1 (by linear_combination ea + hq)
      · exact q1 (by linear_combination -ea)
      · exact hac rfl
    by_cases w2 : 2 * (Y x - e (x + 2 * q) - β) = 0
    · by_cases w0 : Y x - e (x + 2 * q) - β = 0
      · exact absurd (by linear_combination w0) (no β (by simp [hB]) fun e =>
          hc0'.1 (by linear_combination -e))
      · linear_combination eq_of_double_eq_zero w2 (by linear_combination hq') w0 hq0'
    · rcases eq_or_neg_of_quadruple w4 hq' w2 hq0' with w | w
      · exact absurd (by linear_combination w) (no (β + q') (by simp [hB]) fun e =>
          hc0'.2.1 (by linear_combination -e))
      · exact absurd (by linear_combination w) (no (β - q') (by simp [hB]) fun e =>
          hc0'.2.2 (by linear_combination -e))
  have step : ∀ z ∈ H, e (z + (c + 2 * q)) = e z + (c' + 2 * q') := by
    intro z hz
    have m₁ := miss (z + c) (add_mem hz cH)
    have m₂ := hc (z + c) (add_mem hz cH)
    rw [add_sub_cancel_right] at m₂
    rw [← add_assoc]
    linear_combination m₂ - m₁ - hq'
  obtain ⟨u, v, huv, hu⟩ := exists_unit_of_steps 1 e (a := c + 2 * q) (a' := c' + 2 * q')
    (fun z hz => by rw [one_mul] at hz; rw [hz]) (fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hx : (m : ZMod n) * (c + 2 * q) ∈ H := by
          rw [← nsmul_eq_mul]
          exact nsmul_mem (add_mem cH (by rw [two_mul]; exact add_mem qH qH)) m
        rw [show ((m + 1 : ℕ) : ZMod n) * (c + 2 * q) = m * (c + 2 * q) + (c + 2 * q) by
          push_cast; ring, step _ hx]
        push_cast
        linear_combination ih)
  have u2 : 2 * (u * q) ≠ 0 := fun e => hq0 (by linear_combination v * e - 2 * q * huv)
  have u2' : 2 * (u * q) = 2 * q' := eq_of_double_eq_zero (by linear_combination u * hq)
    (by linear_combination hq') u2 hq0'
  refine affineEquiv_of_forall_mem hAB huv (t := β) fun a ha => ?_
  have uq := eq_or_neg_of_quadruple (by linear_combination u * hq) hq' u2 hq0'
  simp only [hA, mem_insert, mem_singleton] at ha
  simp only [hB, mem_insert, mem_singleton]
  rcases ha with rfl | rfl | rfl | rfl
  · exact .inl (by ring)
  · rcases uq with w | w
    · exact .inr (.inl (by linear_combination w))
    · exact .inr (.inr (.inl (by linear_combination w)))
  · rcases uq with w | w
    · exact .inr (.inr (.inl (by linear_combination -w)))
    · exact .inr (.inl (by linear_combination -w))
  · exact .inr (.inr (.inr (by linear_combination hu - u2')))

end Last

/-! ### The small models -/

omit [NeZero n] in
/-- The notes of a chord with the pattern of a small model are multiples of one interval, whose
order is the number of degrees of the model. -/
theorem exists_step_of_small {s : Fin 4 → ZMod n} (hs : Function.Injective s)
    {W : ℕ × (Fin 4 → ℕ)} (hW : W ∈ smallModels) (h : SamePattern s W) :
    ∃ g, addOrderOf g = W.1 ∧ ∀ i, s i = s 0 + W.2 i * g := by
  have g0 : s 1 - s 0 ≠ 0 := sub_ne_zero.mpr (hs.ne (by decide))
  refine ⟨s 1 - s 0, ?_⟩
  -- the order, from the multiples that vanish and those that do not
  have order : ∀ {N : ℕ}, 0 < N → (N : ZMod n) * (s 1 - s 0) = 0 →
      (∀ q ∈ N.primeFactors, ((N / q : ℕ) : ZMod n) * (s 1 - s 0) ≠ 0) →
      addOrderOf (s 1 - s 0) = N := fun hN h₀ h₁ =>
    addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by rw [← nsmul_eq_mul] at h₀; exact h₀)
      fun q hq hqN => by
        have := h₁ q (Nat.mem_primeFactors.mpr ⟨hq, hqN, hN.ne'⟩)
        rwa [← nsmul_eq_mul] at this
  simp only [smallModels, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · have a := (h 2 0 0 1 1 0).mpr (by decide)
    have b := (h 3 0 0 2 1 0).mpr (by decide)
    have c := (h 2 3 0 0 0 0).mpr (by decide)
    refine ⟨order (by norm_num) (by push_cast; linear_combination c - 2 * a - b) ?_, ?_⟩
    · rw [Nat.Prime.primeFactors (by norm_num)]; simpa using g0
    · intro i; fin_cases i <;> simp <;> first | linear_combination a | linear_combination a + b
  · have a := (h 2 0 0 1 1 0).mpr (by decide)
    have b := (h 3 0 0 2 2 0).mpr (by decide)
    have c := (h 1 2 3 0 0 0).mpr (by decide)
    refine ⟨order (by norm_num) (by push_cast; linear_combination c - 3 * a - b) ?_, ?_⟩
    · rw [Nat.Prime.primeFactors (by norm_num)]; simpa using g0
    · intro i; fin_cases i <;> simp <;>
        first | linear_combination a | linear_combination 2 * a + b
  · have a := (h 2 0 0 1 1 1).mpr (by decide)
    have b := (h 3 0 0 2 2 2).mpr (by decide)
    have c := (h 1 2 3 0 0 0).mpr (by decide)
    refine ⟨order (by norm_num) (by push_cast; linear_combination c - 4 * a - b) ?_, ?_⟩
    · rw [Nat.Prime.primeFactors (by norm_num)]; simpa using g0
    · intro i; fin_cases i <;> simp <;>
        first | linear_combination a | linear_combination 3 * a + b
  · have a := (h 1 1 2 3 0 0).mpr (by decide)
    have b := (h 3 3 3 2 0 0).mpr (by decide)
    have c := (h 2 2 3 0 0 0).mpr (by decide)
    refine ⟨order (by norm_num) (by push_cast; linear_combination 7 * a + 3 * b - 2 * c) ?_, ?_⟩
    · rw [show Nat.primeFactors 14 = {2, 7} by decide +kernel]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> push_cast at e
      · exact absurd ((h 1 3 0 0 0 0).mp (by linear_combination e - 3 * a - b + c)) (by decide)
      · exact absurd ((h 1 1 0 0 0 0).mp (by linear_combination e)) (by decide)
    · intro i; fin_cases i <;> simp <;>
        first | linear_combination -2 * a - b + c | linear_combination -3 * a - b + c
  · have a := (h 2 0 0 1 1 1).mpr (by decide)
    have b := (h 3 0 0 2 2 1).mpr (by decide)
    have c := (h 1 3 3 0 0 0).mpr (by decide)
    refine ⟨order (by norm_num) (by push_cast; linear_combination c - 2 * b - 4 * a) ?_, ?_⟩
    · rw [show Nat.primeFactors 15 = {3, 5} by decide +kernel]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> push_cast at e
      · exact absurd ((h 1 1 2 0 0 0).mp (by linear_combination e + a)) (by decide)
      · exact hs.ne (show (2 : Fin 4) ≠ 0 by decide) (by linear_combination e + a)
    · intro i; fin_cases i <;> simp <;>
        first | linear_combination a | linear_combination b + 2 * a

/-! ### Two chords of the last eleven patterns -/

/-- The 11 patterns that are not settled one chord at a time. -/
def lastModels : List (ℕ × (Fin 4 → ℕ)) := triangleModels ++ quarterModels ++ smallModels

/-- The order `p` sends the numbers of walks of the model `W'` to those of `W`. -/
def sameCounts (W W' : ℕ × (Fin 4 → ℕ)) (p : Fin 4 → Fin 4) : Bool :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].all fun i : Fin 4 × Fin 4 =>
    counts W (p i.1) (p i.2) == counts W' i.1 i.2

set_option maxRecDepth 100000 in
/-- Two of these patterns with the same numbers of walks are of the same family, with the same
fourth note, or the same small model. -/
theorem last_check : (lastModels.all fun W => lastModels.all fun W' => orders.all fun p =>
    !sameCounts W W' p ||
      (decide (W ∈ triangleModels) && decide (W' ∈ triangleModels) && p 3 == 3) ||
      (decide (W ∈ quarterModels) && decide (W' ∈ quarterModels) && p 3 == 3) ||
      (decide (W ∈ smallModels) && decide (W = W'))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The note outside the thirds, or outside the quarters, keeps its name. -/
theorem steady_last :
    ∀ W ∈ triangleModels ++ quarterModels, steady W ![0, 0, 0, 1] = true := by decide +kernel

/-- The names that a nerve isomorphism gives to a chord whose pattern is known. -/
theorem exists_sameCounts {s t : Fin 4 → ZMod n} (hs : Function.Injective s)
    (ht : Function.Injective t) {W W' : ℕ × (Fin 4 → ℕ)} (h : SamePattern s W)
    (h' : SamePattern t W') {e : Equiv.Perm (ZMod n)} {Y : ZMod n → ZMod n}
    (hY : ∀ x, ((univ.image t).image (x - ·)).map e.toEmbedding = (univ.image s).image (Y x - ·))
    (hinj : Function.Injective Y) (x : ZMod n) :
    ∃ p ∈ orders, sameCounts W W' p = true ∧ ∀ i, Y x - e (x - t i) = s (p i) := by
  choose p hp using fun i => by
    simpa using rename_mem hY x (mem_image_of_mem t (mem_univ i))
  refine ⟨p, mem_orders p fun i j hij => ht ?_, List.all_eq_true.mpr fun i _ => ?_,
    fun i => (hp i).symm⟩
  · exact rename_inj (e := e) (Y := Y) x (by rw [← hp, ← hp, hij])
  · have walk : ∀ m i j, walks (univ.image s) m 0 (s (p i) - s (p j)) =
        walks (univ.image t) m 0 (t i - t j) := by
      intro m i j
      rw [hp, hp, walks_rename_chord hY hinj]
    rw [beq_iff_eq, counts_eq, counts_eq, ← walks_one_eq hs h, ← walks_one_eq ht h',
      ← walks_two_eq hs h, ← walks_two_eq ht h', walk, walk]

/-- Two chords with the pattern of the same small model are affinely equivalent. -/
theorem affineEquiv_of_small {s t : Fin 4 → ZMod n} (hs : Function.Injective s)
    (ht : Function.Injective t) {W : ℕ × (Fin 4 → ℕ)} (hW : W ∈ smallModels)
    (h : SamePattern s W) (h' : SamePattern t W) :
    AffineEquiv (univ.image t) (univ.image s) := by
  obtain ⟨g, hg, hsg⟩ := exists_step_of_small hs hW h
  obtain ⟨g', hg', htg⟩ := exists_step_of_small ht hW h'
  obtain ⟨u, v, huv, hu⟩ := exists_unit_mul_eq g' g fun k => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hg, hg']
  refine ⟨u, v, s 0 - u * t 0, huv, ?_⟩
  rw [image_image]
  refine image_congr fun i _ => ?_
  simp only [Function.comp]
  rw [hsg i, htg i]
  linear_combination (W.2 i : ZMod n) * hu

/-- **Two chords of the last eleven patterns whose covers have isomorphic nerves are affinely
equivalent.** -/
theorem affineEquiv_of_lastModels {s t : Fin 4 → ZMod n} (hs : Function.Injective s)
    (ht : Function.Injective t) {W W' : ℕ × (Fin 4 → ℕ)} (hW : W ∈ lastModels)
    (hW' : W' ∈ lastModels) (h : SamePattern s W) (h' : SamePattern t W')
    (hper : Function.Injective fun x : ZMod n => (univ.image t).image (x - ·))
    (hN : NerveIso (univ.image t) (univ.image s)) :
    AffineEquiv (univ.image t) (univ.image s) := by
  -- read the first chord from its first note
  wlog h0 : t 0 = 0 generalizing t
  · have hT := affineEquiv_image_sub t (t 0)
    refine hT.trans (this (t := fun i => t i - t 0) (fun i j e => ht (sub_left_injective e))
      (h'.sub_const _) ?_ (hT.symm.nerveIso.trans hN) (sub_self _))
    exact hT.nerveIso.injective_blocks (by
      rw [card_image_four ht, card_image_four fun i j e => ht (sub_left_injective e)]) hper
  have hcard := (card_image_four ht).trans (card_image_four hs).symm
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso hcard e he
  have hinj := rename_injective hper hY
  obtain ⟨p, hp, hm, hps⟩ := exists_sameCounts hs ht h h' hY hinj 0
  -- the fourth note keeps its name
  have keep : W ∈ triangleModels ++ quarterModels → p 3 = 3 →
      ∀ x ∈ AddSubgroup.closure ((univ.image t : Finset (ZMod n)) : Set (ZMod n)),
        Y x - e (x - t 3) = s 0 + (s 3 - s 0) := by
    intro hW p3 x hx
    obtain ⟨j, -, hj⟩ := mem_image.mp (rename_mem hY x (mem_image_of_mem t (mem_univ 3)))
    have := label_stays hY hinj hs h (steady_last W hW) (mem_image.mpr ⟨0, mem_univ _, h0⟩) hx 0 _
      (mem_image_of_mem t (mem_univ 3)) 3 j (by rw [hps, p3]) (by rw [zero_add]; exact hj.symm)
    have key : ∀ j : Fin 4, (![0, 0, 0, 1] : Fin 4 → Fin 4) 3 = ![0, 0, 0, 1] j → j = 3 := by decide
    rw [← hj, key j this]; ring
  have t0 : ∀ i, i ≠ 0 → t i ≠ 0 := fun i hi => h0 ▸ ht.ne hi
  have s0 : ∀ i, i ≠ 0 → s i - s 0 ≠ 0 := fun i hi => sub_ne_zero.mpr (hs.ne hi)
  have check := last_check
  simp only [List.all_eq_true] at check
  have check := check W hW W' hW' p hp
  simp only [hm, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at check
  rcases check with (⟨⟨hW, hW'⟩, p3⟩ | ⟨⟨hW, hW'⟩, p3⟩) | ⟨hW, rfl⟩
  · -- the three thirds
    have read : ∀ {r : Fin 4 → ZMod n} {V : ℕ × (Fin 4 → ℕ)}, V ∈ triangleModels →
        SamePattern r V → 3 * (r 1 - r 0) = 0 ∧ r 2 = r 0 + 2 * (r 1 - r 0) := by
      intro r V hV hr
      have c : (V.2 1 + V.2 1 + V.2 1) % V.1 = (V.2 0 + V.2 0 + V.2 0) % V.1 ∧
          (V.2 2 + V.2 0 + V.2 0) % V.1 = (V.2 1 + V.2 1 + V.2 0) % V.1 := by
        clear hr; revert V; decide
      have c₁ := (hr _ _ _ _ _ _).mpr c.1
      have c₂ := (hr _ _ _ _ _ _).mpr c.2
      exact ⟨by linear_combination c₁, by linear_combination c₂⟩
    obtain ⟨a₁, a₂⟩ := read hW h
    obtain ⟨b₁, b₂⟩ := read hW' h'
    rw [h0, sub_zero] at b₁ b₂
    rw [zero_add] at b₂
    have A : univ.image t = {0, t 1, 2 * t 1, t 3} := by rw [image_four, h0, b₂]
    have B : univ.image s = {s 0, s 0 + (s 1 - s 0), s 0 + 2 * (s 1 - s 0), s 0 + (s 3 - s 0)} := by
      rw [image_four, ← a₂, add_sub_cancel, add_sub_cancel]
    have hc := keep (List.mem_append_left _ hW) p3
    rw [A, B] at hcard hY ⊢
    rw [A] at hc
    exact affineEquiv_of_thirds b₁ (t0 1 (by decide)) a₁ (s0 1 (by decide)) hcard hY
      ⟨t0 3 (by decide), ht.ne (by decide), b₂ ▸ ht.ne (by decide)⟩ hc
  · -- three of the four quarters
    have read : ∀ {r : Fin 4 → ZMod n} {V : ℕ × (Fin 4 → ℕ)}, V ∈ quarterModels →
        SamePattern r V → 4 * (r 1 - r 0) = 0 ∧ r 2 = r 0 - (r 1 - r 0) := by
      intro r V hV hr
      have c : (V.2 1 + V.2 1 + V.2 0) % V.1 = (V.2 2 + V.2 2 + V.2 0) % V.1 ∧
          (V.2 2 + V.2 1 + V.2 0) % V.1 = (V.2 0 + V.2 0 + V.2 0) % V.1 := by
        clear hr; revert V; decide
      have c₁ := (hr _ _ _ _ _ _).mpr c.1
      have c₂ := (hr _ _ _ _ _ _).mpr c.2
      exact ⟨by linear_combination c₁ + 2 * c₂, by linear_combination c₂⟩
    obtain ⟨a₁, a₂⟩ := read hW h
    obtain ⟨b₁, b₂⟩ := read hW' h'
    have a₃ : 2 * (s 1 - s 0) ≠ 0 := fun e => hs.ne (show (1 : Fin 4) ≠ 2 by decide)
      (by linear_combination e - a₂)
    have b₃ : 2 * t 1 ≠ 0 := fun e => ht.ne (show (1 : Fin 4) ≠ 2 by decide)
      (by linear_combination e - b₂ - 2 * h0)
    rw [h0, sub_zero] at b₁ b₂
    rw [zero_sub] at b₂
    have A : univ.image t = {0, t 1, -t 1, t 3} := by rw [image_four, h0, b₂]
    have B : univ.image s = {s 0, s 0 + (s 1 - s 0), s 0 - (s 1 - s 0), s 0 + (s 3 - s 0)} := by
      rw [image_four, ← a₂, add_sub_cancel, add_sub_cancel]
    have hc := keep (List.mem_append_right _ hW) p3
    rw [A, B] at hcard hY ⊢
    rw [A] at hc
    exact affineEquiv_of_quarters b₁ b₃ a₁ a₃ hcard hY
      ⟨t0 3 (by decide), ht.ne (by decide), b₂ ▸ ht.ne (by decide)⟩
      ⟨s0 3 (by decide), fun e => hs.ne (show (3 : Fin 4) ≠ 1 by decide) (sub_left_injective e),
        fun e => hs.ne (show (3 : Fin 4) ≠ 2 by decide) (by linear_combination e - a₂)⟩ hc
  · exact affineEquiv_of_small hs ht hW h h'

end OrbitCover
