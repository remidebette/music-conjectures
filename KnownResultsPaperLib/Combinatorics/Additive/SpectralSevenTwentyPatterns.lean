module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyClasses
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairTreeBase
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Classification into the 38 `(a, b)` mod-3 size patterns for 720 pulses, 60 onsets

For a spectral pair `(A, B)` of size `60` in `ℤ/720`:

1. `TilingCanons.card_class_9_le_20`: every residue class modulo `9` has at most `20` elements
   (partitioned into `5` classes modulo `45`, each of size at most `4` since `¬ 2³ ∣ 60`).
2. `TilingCanons.patterns720`: the 38 tuples `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)`.
3. `TilingCanons.exists_inPattern`: if both sides have some `m_s > 0` in the
   class-size equation `|A_{s,u}| * |B_t| = 20 * m_s + 60 * r` (with `|A_{s,u}|, |B_{t,v}| ≤ 20`),
   then up to swapping `(A, B)`, the pair `(M₃(A), M₉(A), M₃(B), M₉(B))` belongs to one of the
   38 patterns.
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- Every residue class of `B` modulo `9` has at most `20` elements when `(A, B)` is a spectral
pair of size `60` in `ℤ/720`. -/
theorem card_class_9_le_20 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (r : ℕ) :
    (B.filter fun b => b.val % 9 = r % 9).card ≤ 20 := by
  classical
  have h45 : ∀ y : ℕ, (B.filter fun b => b.val % 45 = y % 45).card ≤ 4 := by
    intro y
    let e : ZMod (2 ^ 4 * 45) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
    let A' : Finset (ZMod (2 ^ 4 * 45)) := A.image e.symm
    let B' : Finset (ZMod (2 ^ 4 * 45)) := B.image e.symm
    have hAB' : ZMod.IsSpectralPair A' B' := by
      rw [ZMod.isSpectralPair_iff]
      refine ⟨by rw [Finset.card_image_of_injective _ e.symm.injective,
        Finset.card_image_of_injective _ e.symm.injective, h.card_eq], fun b₁ hb₁ b₂ hb₂ hne => ?_⟩
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hb₂
      have hxne : x₁ ≠ x₂ := fun he => hne (by rw [he])
      have h0 := h.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hxne
      rw [Finset.sum_image e.symm.injective.injOn]
      have hchar : ∀ a : ZMod 720, stdAddChar (e.symm a * (e.symm x₁ - e.symm x₂)) =
          stdAddChar (a * (x₁ - x₂)) := fun a => by
        rw [← map_sub, ← map_mul]
        congr 1
      rw [Finset.sum_congr rfl fun a _ => hchar a]
      exact h0
    have hA' : A'.card = 60 := by rw [Finset.card_image_of_injective _ e.symm.injective, hA]
    have hle := card_class_le (p := 2) (k := 4) (r := 45) Nat.prime_two (by norm_num)
      (by norm_num) hAB' (y % 45)
    have hpow : (levels 2 4 A').card ≤ 2 := by
      by_contra h1
      have h3 : 3 ≤ (levels 2 4 A').card := by omega
      have h8 : 2 ^ 3 ∣ A'.card :=
        (pow_dvd_pow 2 h3).trans (pow_card_levels_dvd Nat.prime_two (by norm_num : 2 ^ 4 ∣ 2 ^ 4 * 45) A')
      rw [hA'] at h8; norm_num at h8
    have hcard_eq : (B.filter fun b => b.val % 45 = y % 45).card =
        (B'.filter fun b' => b'.val % 45 = y % 45).card := by
      rw [← Finset.card_image_of_injective _ e.symm.injective]
      congr 1; ext b'
      simp only [Finset.mem_image, Finset.mem_filter, B']
      constructor
      · rintro ⟨b, ⟨hb, hbm⟩, rfl⟩
        have hval : (e.symm b).val = b.val := by simp [e]
        exact ⟨⟨b, hb, rfl⟩, by rwa [hval]⟩
      · rintro ⟨⟨b, hb, rfl⟩, hbm⟩
        have hval : (e.symm b).val = b.val := by simp [e]
        exact ⟨b, ⟨hb, by rwa [← hval]⟩, rfl⟩
    rw [hcard_eq]
    exact hle.trans (by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hpow
      norm_num at this ⊢; exact this)
  have hpart : (B.filter fun b => b.val % 9 = r % 9).card =
      ∑ q ∈ Finset.range 5, (B.filter fun b => b.val % 45 = r % 9 + 9 * q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b : ZMod 720 => (b.val % 45) / 9)
      (t := Finset.range 5)]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : q < 5 := Finset.mem_range.1 hq
      congr 1; ext b
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hb, h9⟩, hqeq⟩; refine ⟨hb, ?_⟩
        have h45_lt : b.val % 45 < 45 := Nat.mod_lt _ (by norm_num)
        have h9_eq : (b.val % 45) % 9 = r % 9 := by
          rw [Nat.mod_mod_of_dvd _ (by norm_num : 9 ∣ 45)]; exact h9
        omega
      · rintro ⟨hb, h45eq⟩
        have h45_lt : b.val % 45 < 45 := Nat.mod_lt _ (by norm_num)
        have hr_lt : r % 9 < 9 := Nat.mod_lt _ (by norm_num)
        refine ⟨⟨hb, ?_⟩, ?_⟩
        · rw [← Nat.mod_mod_of_dvd b.val (by norm_num : 9 ∣ 45), h45eq]; omega
        · rw [h45eq]; omega
    · intro b _
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      change b.val % 45 / 9 < 5
      have := Nat.mod_lt b.val (by norm_num : 0 < 45); omega
  rw [hpart]
  calc ∑ q ∈ Finset.range 5, (B.filter fun b => b.val % 45 = r % 9 + 9 * q).card
      ≤ ∑ _q ∈ Finset.range 5, 4 := Finset.sum_le_sum fun q _ => by
        have hmod : (r % 9 + 9 * q) % 45 = r % 9 + 9 * q :=
          Nat.mod_eq_of_lt (by
            have := Finset.mem_range.1 ‹_›
            have := Nat.mod_lt r (by norm_num : 0 < 9)
            omega)
        simpa [hmod] using h45 (r % 9 + 9 * q)
    _ = 20 := by simp

/-- The 38 valid `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)` bounds for `720, 60`. -/
def patterns720 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (2736, 944, 976, 1350, 450, 900)
  , (1872, 656, 944, 1350, 450, 900)
  , (1584, 560, 912, 1350, 450, 900)
  , (2550, 900, 950, 1584, 528, 816)
  , (2550, 900, 950, 1296, 432, 720)
  , (2150, 750, 950, 1584, 720, 720)
  , (1850, 650, 900, 1584, 720, 720)
  , (1650, 600, 950, 1584, 528, 816)
  , (1650, 600, 950, 1296, 432, 720)
  , (1550, 550, 900, 1584, 720, 720)
  , (2376, 792, 936, 1800, 800, 800)
  , (2376, 864, 864, 1400, 600, 800)
  , (1944, 648, 984, 1800, 800, 800)
  , (1944, 720, 864, 1400, 600, 800)
  , (1656, 552, 984, 1800, 800, 800)
  , (1656, 576, 864, 1400, 600, 800)
  , (1512, 504, 912, 1800, 800, 800)
  , (1512, 576, 792, 1400, 600, 800)
  , (2064, 720, 944, 1350, 450, 900)
  , (1488, 528, 944, 1350, 450, 900)
  , (1800, 650, 850, 1584, 528, 888)
  , (1800, 800, 800, 1368, 456, 936)
  , (1800, 650, 850, 1296, 432, 960)
  , (1800, 800, 800, 1224, 408, 1056)
  , (1550, 550, 850, 1584, 720, 720)
  , (1400, 500, 950, 1584, 576, 792)
  , (1400, 600, 800, 1368, 504, 864)
  , (1400, 500, 950, 1296, 504, 720)
  , (1400, 600, 800, 1224, 432, 864)
  , (1350, 500, 800, 1584, 528, 816)
  , (1350, 500, 800, 1296, 432, 720)
  , (1584, 528, 848, 1350, 450, 900)
  , (1584, 720, 720, 1250, 450, 900)
  , (1584, 528, 906, 1200, 450, 950)
  , (1296, 432, 880, 1350, 450, 900)
  , (1296, 432, 960, 1200, 450, 950)
  , (1350, 450, 900, 1296, 464, 944)
  , (1350, 450, 918, 1200, 432, 976) ]

/-- The numbers `M₃, M₉` of the two rhythms lie within the bounds of the pattern `p`. -/
def InPattern (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (a a' b b' : ℕ) : Prop :=
  (a = p.1 ∧ p.2.1 ≤ a' ∧ a' ≤ p.2.2.1) ∧ b = p.2.2.2.1 ∧ p.2.2.2.2.1 ≤ b' ∧ b' ≤ p.2.2.2.2.2

namespace Patterns720

/-- A class of `c` onsets is compatible with the three class sizes `b₀, b₁, b₂` of the other
rhythm: the three products are multiples of `20`, all equal modulo `60`. -/
def fit (b₀ b₁ b₂ c : ℕ) : Bool :=
  c * b₀ % 20 == 0 && c * b₁ % 60 == c * b₀ % 60 && c * b₂ % 60 == c * b₀ % 60

/-- The sizes up to `20` that are compatible with `b₀, b₁, b₂`. -/
def fits (b₀ b₁ b₂ : ℕ) : List ℕ := (List.range 21).filter (fit b₀ b₁ b₂)

/-- The conditions on the second child `c₁`, the third being `s - c₀ - c₁`. When `pos` holds, the
common number `m` of the class equation is asked to be positive. -/
def second (pos : Bool) (s b₀ b₁ b₂ c₀ c₁ : ℕ) : Bool :=
  decide (c₀ + c₁ ≤ s) && decide (s - c₀ - c₁ ≤ 20) && c₁ * b₀ % 60 == c₀ * b₀ % 60 &&
  (s - c₀ - c₁) * b₀ % 60 == c₀ * b₀ % 60 && fit b₀ b₁ b₂ (s - c₀ - c₁) &&
  (!pos || c₀ * b₀ % 60 != 0 ||
    (decide (60 ≤ c₀ * b₀) && decide (60 ≤ c₁ * b₀) && decide (60 ≤ (s - c₀ - c₁) * b₀)))

/-- The sums of the squares of the ways to split a class of size `s` in three. -/
def opts (pos : Bool) (s b₀ b₁ b₂ : ℕ) : List ℕ :=
  (fits b₀ b₁ b₂).flatMap fun c₀ =>
    ((fits b₀ b₁ b₂).filter (second pos s b₀ b₁ b₂ c₀)).map fun c₁ =>
      c₀ * c₀ + c₁ * c₁ + (s - c₀ - c₁) * (s - c₀ - c₁)

/-- Every sum of one member of each list is between `lo` and `hi`. -/
def chk (lo hi : ℕ) (x y z : List ℕ) : Bool :=
  x.isEmpty || y.isEmpty || z.isEmpty ||
    (decide (lo ≤ x.foldr min 10000 + y.foldr min 10000 + z.foldr min 10000) &&
      decide (x.foldr max 0 + y.foldr max 0 + z.foldr max 0 ≤ hi))

/-- Every way to split the classes `a₀, a₁, a₂`, one of them with a positive `m`, has its sum of
squares between `lo` and `hi`. -/
def within (a₀ a₁ a₂ b₀ b₁ b₂ lo hi : ℕ) : Bool :=
  chk lo hi (opts true a₀ b₀ b₁ b₂) (opts false a₁ b₀ b₁ b₂) (opts false a₂ b₀ b₁ b₂) &&
  chk lo hi (opts false a₀ b₀ b₁ b₂) (opts true a₁ b₀ b₁ b₂) (opts false a₂ b₀ b₁ b₂) &&
  chk lo hi (opts false a₀ b₀ b₁ b₂) (opts false a₁ b₀ b₁ b₂) (opts true a₂ b₀ b₁ b₂)

/-- The sum of three squares. -/
def sq3 (a₀ a₁ a₂ : ℕ) : ℕ := a₀ * a₀ + a₁ * a₁ + a₂ * a₂

/-- The class sizes `a` and `b` have no admissible splitting (the bounds `1, 0` leave none), or
one pattern bounds all of them, in one of the two orders. -/
def covered (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) : Bool :=
  within a₀ a₁ a₂ b₀ b₁ b₂ 1 0 || within b₀ b₁ b₂ a₀ a₁ a₂ 1 0 ||
  patterns720.any fun p =>
    (sq3 a₀ a₁ a₂ == p.1 && sq3 b₀ b₁ b₂ == p.2.2.2.1 &&
      within a₀ a₁ a₂ b₀ b₁ b₂ p.2.1 p.2.2.1 &&
      within b₀ b₁ b₂ a₀ a₁ a₂ p.2.2.2.2.1 p.2.2.2.2.2) ||
    (sq3 b₀ b₁ b₂ == p.1 && sq3 a₀ a₁ a₂ == p.2.2.2.1 &&
      within b₀ b₁ b₂ a₀ a₁ a₂ p.2.1 p.2.2.1 &&
      within a₀ a₁ a₂ b₀ b₁ b₂ p.2.2.2.2.1 p.2.2.2.2.2)

/-- The products of the class sizes that have to be multiples of `60`. -/
def dvds (x b₀ b₁ b₂ : ℕ) : Bool := x * b₀ % 60 == 0 && x * b₁ % 60 == 0 && x * b₂ % 60 == 0

/-- All sorted class sizes `a` against the sorted class sizes `b`. -/
def rowCovered (a₀ a₁ : ℕ) : Bool :=
  (List.range 21).all fun b₀ => (List.range 31).all fun b₁ =>
    !(dvds a₀ b₀ b₁ (60 - b₀ - b₁) && dvds a₁ b₀ b₁ (60 - b₀ - b₁) &&
      dvds (60 - a₀ - a₁) b₀ b₁ (60 - b₀ - b₁)) ||
    !(decide (b₀ ≤ b₁) && decide (b₀ + 2 * b₁ ≤ 60)) ||
    covered a₀ a₁ (60 - a₀ - a₁) b₀ b₁ (60 - b₀ - b₁)

theorem rowCovered_all : ((List.range 21).all fun a₀ => (List.range 31).all fun a₁ =>
    !(decide (a₀ ≤ a₁) && decide (a₀ + 2 * a₁ ≤ 60)) || rowCovered a₀ a₁) = true := by
  decide +kernel

theorem foldr_min_le {l : List ℕ} {x : ℕ} (h : x ∈ l) : l.foldr min 10000 ≤ x := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem of_chk {lo hi : ℕ} {X Y Z : List ℕ} (h : chk lo hi X Y Z = true) {x y z : ℕ}
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) : lo ≤ x + y + z ∧ x + y + z ≤ hi := by
  have hX : X.isEmpty = false := by simpa using List.ne_nil_of_mem hx
  have hY : Y.isEmpty = false := by simpa using List.ne_nil_of_mem hy
  have hZ : Z.isEmpty = false := by simpa using List.ne_nil_of_mem hz
  simp only [chk, hX, hY, hZ, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  have := foldr_min_le hx
  have := foldr_min_le hy
  have := foldr_min_le hz
  have := le_foldr_max hx
  have := le_foldr_max hy
  have := le_foldr_max hz
  omega

/-- The class equation puts the three children among the options. -/
theorem mem_opts {pos : Bool} {s m : ℕ} {b c : Fin 3 → ℕ} (hs : ∑ u, c u = s)
    (hc : ∀ u, c u ≤ 20) (h : ∀ u t, ∃ r, c u * b t = 20 * m + 60 * r)
    (hm : pos = true → m ≠ 0) :
    ∑ u, c u ^ 2 ∈ opts pos s (b 0) (b 1) (b 2) := by
  have hfit : ∀ u, fit (b 0) (b 1) (b 2) (c u) = true := fun u => by
    obtain ⟨r₀, h₀⟩ := h u 0
    obtain ⟨r₁, h₁⟩ := h u 1
    obtain ⟨r₂, h₂⟩ := h u 2
    simp only [fit, Bool.and_eq_true, beq_iff_eq]
    omega
  have hmem : ∀ u, c u ∈ fits (b 0) (b 1) (b 2) := fun u =>
    List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le (hc u)), hfit u⟩
  have h2 : s - c 0 - c 1 = c 2 := by
    rw [Fin.sum_univ_three] at hs
    omega
  refine List.mem_flatMap.2 ⟨c 0, hmem 0, List.mem_map.2 ⟨c 1, List.mem_filter.2
    ⟨hmem 1, ?_⟩, ?_⟩⟩
  · obtain ⟨r₀, h₀⟩ := h 0 0
    obtain ⟨r₁, h₁⟩ := h 1 0
    obtain ⟨r₂, h₂⟩ := h 2 0
    have hc2 := hc 2
    rw [Fin.sum_univ_three] at hs
    simp only [second, h2, hfit 2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, and_true]
    refine ⟨⟨⟨⟨by omega, hc2⟩, by omega⟩, by omega⟩, ?_⟩
    cases pos with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      have := hm rfl
      omega
  · rw [h2, Fin.sum_univ_three]
    ring

/-- What the check of `within` says about the children of three classes. -/
theorem of_within {lo hi : ℕ} {a b m : Fin 3 → ℕ} {c : Fin 3 → Fin 3 → ℕ}
    (hw : within (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) lo hi = true) (hs : ∀ s, ∑ u, c s u = a s)
    (hc : ∀ s u, c s u ≤ 20) (h : ∀ s u t, ∃ r, c s u * b t = 20 * m s + 60 * r)
    (hm : ∃ s, m s ≠ 0) : lo ≤ ∑ s, ∑ u, c s u ^ 2 ∧ ∑ s, ∑ u, c s u ^ 2 ≤ hi := by
  have hf : ∀ s, ∑ u, c s u ^ 2 ∈ opts false (a s) (b 0) (b 1) (b 2) := fun s =>
    mem_opts (hs s) (hc s) (h s) (by simp)
  simp only [within, Bool.and_eq_true] at hw
  obtain ⟨s, hms⟩ := hm
  have ht : ∑ u, c s u ^ 2 ∈ opts true (a s) (b 0) (b 1) (b 2) :=
    mem_opts (hs s) (hc s) (h s) fun _ => hms
  rw [Fin.sum_univ_three (fun s => ∑ u, c s u ^ 2)]
  fin_cases s
  · exact of_chk hw.1.1 ht (hf 1) (hf 2)
  · exact of_chk hw.1.2 (hf 0) ht (hf 2)
  · exact of_chk hw.2 (hf 0) (hf 1) ht

/-- The classification when the class sizes modulo `3` are sorted. -/
theorem exists_inPattern_of_monotone {a b m m' : Fin 3 → ℕ} {c d : Fin 3 → Fin 3 → ℕ}
    (hma : Monotone a) (hmb : Monotone b) (ha : ∑ s, a s = 60) (hb : ∑ t, b t = 60)
    (hca : ∀ s, ∑ u, c s u = a s) (hdb : ∀ t, ∑ v, d t v = b t)
    (hc : ∀ s u, c s u ≤ 20) (hd : ∀ t v, d t v ≤ 20)
    (h : ∀ s u t, ∃ r, c s u * b t = 20 * m s + 60 * r) (hm : ∃ s, m s ≠ 0)
    (h' : ∀ t v s, ∃ r, d t v * a s = 20 * m' t + 60 * r) (hm' : ∃ t, m' t ≠ 0) :
    ∃ p ∈ patterns720,
      InPattern p (∑ s, a s ^ 2) (∑ s, ∑ u, c s u ^ 2) (∑ t, b t ^ 2) (∑ t, ∑ v, d t v ^ 2) ∨
      InPattern p (∑ t, b t ^ 2) (∑ t, ∑ v, d t v ^ 2) (∑ s, a s ^ 2) (∑ s, ∑ u, c s u ^ 2) := by
  have hdvd : ∀ s t, a s * b t % 60 = 0 := fun s t => by
    obtain ⟨r₀, h₀⟩ := h s 0 t
    obtain ⟨r₁, h₁⟩ := h s 1 t
    obtain ⟨r₂, h₂⟩ := h s 2 t
    rw [← hca s, Fin.sum_univ_three, add_mul, add_mul, h₀, h₁, h₂]
    omega
  have a01 : a 0 ≤ a 1 := hma (by decide)
  have a12 : a 1 ≤ a 2 := hma (by decide)
  have b01 : b 0 ≤ b 1 := hmb (by decide)
  have b12 : b 1 ≤ b 2 := hmb (by decide)
  have sa : ∑ s, a s ^ 2 = sq3 (a 0) (a 1) (a 2) := by
    rw [Fin.sum_univ_three, sq3]
    ring
  have sb : ∑ t, b t ^ 2 = sq3 (b 0) (b 1) (b 2) := by
    rw [Fin.sum_univ_three, sq3]
    ring
  rw [Fin.sum_univ_three] at ha hb
  have ha2 : 60 - a 0 - a 1 = a 2 := by omega
  have hb2 : 60 - b 0 - b 1 = b 2 := by omega
  have hrow := List.all_eq_true.1 (List.all_eq_true.1 rowCovered_all (a 0)
    (List.mem_range.2 (by omega))) (a 1) (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, or_iff_right (by simp; omega), rowCovered] at hrow
  have hcov := List.all_eq_true.1 (List.all_eq_true.1 hrow (b 0)
    (List.mem_range.2 (by omega))) (b 1) (List.mem_range.2 (by omega))
  rw [ha2, hb2, Bool.or_eq_true, or_iff_right] at hcov
  swap
  · simp only [dvds, hdvd, Bool.or_eq_true, Bool.not_eq_true']
    simp
    omega
  have hA : ∀ {lo hi}, within (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) lo hi = true →
      lo ≤ ∑ s, ∑ u, c s u ^ 2 ∧ ∑ s, ∑ u, c s u ^ 2 ≤ hi := fun hw =>
    of_within hw hca hc h hm
  have hB : ∀ {lo hi}, within (b 0) (b 1) (b 2) (a 0) (a 1) (a 2) lo hi = true →
      lo ≤ ∑ t, ∑ v, d t v ^ 2 ∧ ∑ t, ∑ v, d t v ^ 2 ≤ hi := fun hw =>
    of_within hw hdb hd h' hm'
  simp only [covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  rcases hcov with (hw | hw) | ⟨p, hp, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  · have := hA hw
    omega
  · have := hB hw
    omega
  · exact ⟨p, hp, Or.inl ⟨⟨sa.trans h1, hA h3⟩, sb.trans h2, hB h4⟩⟩
  · exact ⟨p, hp, Or.inr ⟨⟨sb.trans h1, hB h3⟩, sa.trans h2, hA h4⟩⟩

end Patterns720

/-- **The 38 patterns.** Let `a` and `b` be the class sizes modulo `3` of two sets of `60`
points, `c` and `d` those modulo `9`, all at most `20`. If they satisfy the class equations both
ways, with some positive `m` each way, the four sums of squares lie in one of the patterns, in one
of the two orders. -/
theorem exists_inPattern {a b m m' : Fin 3 → ℕ} {c d : Fin 3 → Fin 3 → ℕ}
    (ha : ∑ s, a s = 60) (hb : ∑ t, b t = 60)
    (hca : ∀ s, ∑ u, c s u = a s) (hdb : ∀ t, ∑ v, d t v = b t)
    (hc : ∀ s u, c s u ≤ 20) (hd : ∀ t v, d t v ≤ 20)
    (h : ∀ s u t, ∃ r, c s u * b t = 20 * m s + 60 * r) (hm : ∃ s, m s ≠ 0)
    (h' : ∀ t v s, ∃ r, d t v * a s = 20 * m' t + 60 * r) (hm' : ∃ t, m' t ≠ 0) :
    ∃ p ∈ patterns720,
      InPattern p (∑ s, a s ^ 2) (∑ s, ∑ u, c s u ^ 2) (∑ t, b t ^ 2) (∑ t, ∑ v, d t v ^ 2) ∨
      InPattern p (∑ t, b t ^ 2) (∑ t, ∑ v, d t v ^ 2) (∑ s, a s ^ 2) (∑ s, ∑ u, c s u ^ 2) := by
  have key := Patterns720.exists_inPattern_of_monotone (a := a ∘ Tuple.sort a)
    (b := b ∘ Tuple.sort b) (m := m ∘ Tuple.sort a) (m' := m' ∘ Tuple.sort b)
    (c := c ∘ Tuple.sort a) (d := d ∘ Tuple.sort b)
    (Tuple.monotone_sort a) (Tuple.monotone_sort b)
    ((Equiv.sum_comp (Tuple.sort a) a).trans ha) ((Equiv.sum_comp (Tuple.sort b) b).trans hb)
    (fun s => hca _) (fun t => hdb _) (fun s => hc _) (fun t => hd _)
    (fun s u t => h _ u _) (hm.imp' (Tuple.sort a).symm fun s hs => by simpa using hs)
    (fun t v s => h' _ v _) (hm'.imp' (Tuple.sort b).symm fun s hs => by simpa using hs)
  simp only [Function.comp_apply] at key
  rwa [Equiv.sum_comp (Tuple.sort a) fun s => a s ^ 2,
    Equiv.sum_comp (Tuple.sort b) fun t => b t ^ 2,
    Equiv.sum_comp (Tuple.sort a) fun s => ∑ u, c s u ^ 2,
    Equiv.sum_comp (Tuple.sort b) fun t => ∑ v, d t v ^ 2] at key

end TilingCanons
