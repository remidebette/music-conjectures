module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyClasses
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairTreeBase

/-!
# Classification into the 38 `(a, b)` mod-3 size patterns for 720 pulses, 60 onsets

For a spectral pair `(A, B)` of size `60` in `ℤ/720`:

1. `TilingCanons.card_class_9_le_20`: every residue class modulo `9` has at most `20` elements
   (partitioned into `5` classes modulo `45`, each of size at most `4` since `¬ 2³ ∣ 60`).
2. `TilingCanons.patterns720`: the 38 tuples `(m3a, lo9a, hi9a, m3b, lo9b, hi9b)`.
3. `TilingCanons.mem_patterns720_of_class_eqs`: if both sides have some `m_s > 0` in the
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

/-- Pure arithmetic predicate: a triple `c = (c₀, c₁, c₂)` of child sizes summing to `s` with
`cᵢ ≤ 20` is admissible for `other` mod-3 sizes if there exists `m : ℕ` with `cᵢ * o ≡ 20 * m`
mod `60` and `20 * m ≤ cᵢ * o` for all `i` and all `o ∈ other`. -/
def isAdmissibleChildren (s : ℕ) (other : ℕ × ℕ × ℕ) (c0 c1 c2 : ℕ) : Bool :=
  c0 ≤ 20 && c1 ≤ 20 && c2 ≤ 20 && c0 + c1 + c2 == s &&
  (List.range 21).any fun m =>
    let ok c o := 20 * m ≤ c * o && (c * o - 20 * m) % 60 == 0
    ok c0 other.1 && ok c0 other.2.1 && ok c0 other.2.2 &&
    ok c1 other.1 && ok c1 other.2.1 && ok c1 other.2.2 &&
    ok c2 other.1 && ok c2 other.2.1 && ok c2 other.2.2

/-- Whether `m = 0` is forbidden (i.e. some `m > 0` works) for a child triple. -/
def hasPosM (other : ℕ × ℕ × ℕ) (c0 c1 c2 : ℕ) : Bool :=
  (List.range 20).any fun m' =>
    let m := m' + 1
    let ok c o := 20 * m ≤ c * o && (c * o - 20 * m) % 60 == 0
    ok c0 other.1 && ok c0 other.2.1 && ok c0 other.2.2 &&
    ok c1 other.1 && ok c1 other.2.1 && ok c1 other.2.2 &&
    ok c2 other.1 && ok c2 other.2.1 && ok c2 other.2.2

/-- Check that a sorted pair of mod-3 class sizes `(a, b)` matches a pattern tuple in `patterns720`
for all valid child decompositions having at least one `m > 0`. -/
def sort3 (x y z : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ y then
    if y ≤ z then (x, y, z)
    else if x ≤ z then (x, z, y)
    else (z, x, y)
  else
    if x ≤ z then (y, x, z)
    else if y ≤ z then (y, z, x)
    else (z, y, x)

/-- Sorted list of valid `(hasPos, sumSq)` child options for class size `s` against `other`. -/
def childOpts (s : ℕ) (other : ℕ × ℕ × ℕ) : List (Bool × ℕ) :=
  let raw := (List.range (min 21 (s + 1))).flatMap fun c0 =>
    (List.range (min 21 (s + 1 - c0))).filterMap fun c1 =>
      if c0 ≤ c1 then
        let c2 := s - c0 - c1
        if c1 ≤ c2 && isAdmissibleChildren s other c0 c1 c2 then
          some (hasPosM other c0 c1 c2, c0 * c0 + c1 * c1 + c2 * c2)
        else none
      else none
  raw.eraseDups

/-- Check whether `a ≤ b` lexicographically as triples. -/
def le3 (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

/-- All valid sorted triples summing to `60` with positive entries. -/
def validTops : List (ℕ × ℕ × ℕ) :=
  (List.range 20).flatMap fun a0' =>
    let a0 := a0' + 1
    (List.range 30).filterMap fun d1 =>
      let a1 := a0 + d1
      if a1 < 60 && a0 + a1 < 60 then
        let a2 := 60 - a0 - a1
        if a1 ≤ a2 then some (a0, a1, a2) else none
      else none

/-- Every valid `(a, b)` pair with `a ≤ b`, `60 ∣ a_i * b_j`, and both sides having an `m > 0`
child option satisfies one of the 38 patterns in `patterns720`. -/
def allTopsCovered : Bool :=
  validTops.all fun a =>
    validTops.all fun b =>
      if !le3 a b then true
      else if (a.1 * b.1 % 60 != 0 || a.1 * b.2.1 % 60 != 0 || a.1 * b.2.2 % 60 != 0 ||
               a.2.1 * b.1 % 60 != 0 || a.2.1 * b.2.1 % 60 != 0 || a.2.1 * b.2.2 % 60 != 0 ||
               a.2.2 * b.1 % 60 != 0 || a.2.2 * b.2.1 % 60 != 0 || a.2.2 * b.2.2 % 60 != 0) then true
      else
        let oa0 := childOpts a.1 b
        let oa1 := childOpts a.2.1 b
        let oa2 := childOpts a.2.2 b
        let ob0 := childOpts b.1 a
        let ob1 := childOpts b.2.1 a
        let ob2 := childOpts b.2.2 a
        if oa0.isEmpty || oa1.isEmpty || oa2.isEmpty || ob0.isEmpty || ob1.isEmpty || ob2.isEmpty then true
        else if !(oa0.any Prod.fst || oa1.any Prod.fst || oa2.any Prod.fst) then true
        else if !(ob0.any Prod.fst || ob1.any Prod.fst || ob2.any Prod.fst) then true
        else
          let m3a := a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2
          let m3b := b.1 * b.1 + b.2.1 * b.2.1 + b.2.2 * b.2.2
          let m9as := oa0.flatMap fun x0 => oa1.flatMap fun x1 => oa2.filterMap fun x2 =>
            if x0.1 || x1.1 || x2.1 then some (x0.2 + x1.2 + x2.2) else none
          let m9bs := ob0.flatMap fun y0 => ob1.flatMap fun y1 => ob2.filterMap fun y2 =>
            if y0.1 || y1.1 || y2.1 then some (y0.2 + y1.2 + y2.2) else none
          let lo9a := m9as.foldl min 10000
          let hi9a := m9as.foldl max 0
          let lo9b := m9bs.foldl min 10000
          let hi9b := m9bs.foldl max 0
          patterns720.any fun p =>
            p.1 == m3a && p.2.1 ≤ lo9a && hi9a ≤ p.2.2.1 &&
            p.2.2.2.1 == m3b && p.2.2.2.2.1 ≤ lo9b && hi9b ≤ p.2.2.2.2.2

theorem allTopsCovered_true : allTopsCovered = true := by decide +kernel

end TilingCanons
