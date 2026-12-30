module

public import MusicConjectures.Chords.GreenSidon
public import MusicConjectures.Chords.SidonClocksOfTwentyFive
public import MusicConjectures.Chords.SidonClocksOfTwentyFiveCone
public import MusicConjectures.Chords.SidonClocksOfTwentyFiveProd
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse

/-!
# Bounded-index subquotient reduction and fiber packing for Green's Problem 31

Two structural tools framing what remains open in `GreenSidon`:

1. **Bounded-index subquotient reduction (`AbelianStatementWith`):**
   Sidon sets transfer from subgroups (by inclusion) and from quotients (by lifting along a
   surjection via `Finset.IsBabaiSosSidon.exists_lift`), preserving `|S|` and losing only
   `√[G : H]` against `√|G|`. Consequently:
   * `abelianStatementWith_of_addSubgroup` and `abelianStatementWith_of_surjective`;
   * `abelianStatementWith_of_subquotient`: combines both steps for any subquotient `H →+ K` of
     index `|G| / |K| ≤ B`;
   * `forall_abelianStatement_of_not_hasSubquotientIn`: Green's Problem 31 (`0.01 √|G|`) for
     **all** finite abelian groups reduces to the groups having **no** subquotient of index `≤ B`
     in a family `C` whose members admit `(0.01 * √B) √|K|`-Sidon sets (in particular, `B = 10000`
     for any family of exact `√|K|`-Sidon sets such as `F × F`, `W₂(F)`, or cyclic groups).

2. **Fiber packing reformulation for `(ℤ / 2)^k × B` (`B` without nontrivial `2`-torsion):**
   Writing `S ⊆ A × B` as fibers `S_a = fiber S a ⊆ B` (`∀ a : A, a + a = 0`):
   * `isBabaiSosSidon_prod_expTwo_iff`: exact `s = 0` / `s ≠ 0` characterization;
   * `card_fiber_mul_sum_le`: for every `s ≠ 0`, `∑ a, |S_a| * |S_{a+s}| ≤ 2 |B|`;
   * `sum_fiber_choose_two_le`: `∑ a, |S_a| * (|S_a| - 1) / 2 ≤ |B| - |⋃_a S_a|` (using that
     `z ↦ 2 z` is injective on `B` and doubles cannot collide with non-doubles);
   * `not_isBabaiSosSidon_signFlip_orbit`: the full orbit `{(b, D b x) : b ∈ (ℤ / 2)^n}` under
     diagonal sign flips `D b ∈ {±1}^n` is **never** Babai–Sós Sidon for `n ≥ 2` (for any `x`),
     because `(0, x) + (e₀ + e₁, D (e₀ + e₁) x) = (e₀, D e₀ x) + (e₁, D e₁ x)`.
-/

@[expose] public section

open Finset

namespace SidonReduction

/-! ## 1. Bounded-index subquotient reduction -/

/-- Parameterised version of `GreenSidon.AbelianStatement`: `G` contains a Babai–Sós Sidon set
of size at least `c * √|G|`. -/
def AbelianStatementWith (c : ℝ) (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∃ S : Finset G, S.IsBabaiSosSidon ∧ c * Real.sqrt (Fintype.card G : ℝ) ≤ (#S : ℝ)

/-- At `c = 0.01`, `AbelianStatementWith` coincides with `GreenSidon.AbelianStatement`. -/
theorem abelianStatementWith_iff_green {G : Type*} [AddCommGroup G] [Fintype G] :
    AbelianStatementWith 0.01 G ↔ GreenSidon.AbelianStatement G := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    exact ⟨S, GreenSidon.isGroupSidon_coe_iff.2 hS, hcard⟩
  · rintro ⟨S, hS, hcard⟩
    exact ⟨S, GreenSidon.isGroupSidon_coe_iff.1 hS, hcard⟩

/-- Monotonicity in the constant `c`. -/
theorem AbelianStatementWith.mono {c₁ c₂ : ℝ} {G : Type*} [AddCommGroup G] [Fintype G]
    (h : c₁ ≤ c₂) (hG : AbelianStatementWith c₂ G) : AbelianStatementWith c₁ G := by
  obtain ⟨S, hS, hcard⟩ := hG
  exact ⟨S, hS, le_trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) hcard⟩

/-- Transfer along an `AddEquiv`. -/
theorem AbelianStatementWith.of_addEquiv {c : ℝ} {G H : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (e : G ≃+ H) (hH : AbelianStatementWith c H) : AbelianStatementWith c G := by
  classical
  obtain ⟨S, hS, hcard⟩ := hH
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective, Fintype.card_congr e.toEquiv]
  exact hcard

/-- Subgroup transfer: a `c √|H|`-Sidon set in `H ≤ G` with `|G| ≤ B * |H|` gives a
`(c / √B) √|G|`-Sidon set in `G`. -/
theorem abelianStatementWith_of_addSubgroup {c B : ℝ} {G : Type*} [AddCommGroup G] [Fintype G]
    (hB : 0 < B) (hc : 0 ≤ c) (H : AddSubgroup G) [Fintype H]
    (hH : AbelianStatementWith c H)
    (hidx : (Fintype.card G : ℝ) ≤ B * (Fintype.card H : ℝ)) :
    AbelianStatementWith (c / Real.sqrt B) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := hH
  refine ⟨S.image H.subtype, hS.image_of_injective H.subtype Subtype.val_injective, ?_⟩
  rw [card_image_of_injective _ (show Function.Injective H.subtype from Subtype.val_injective)]
  have hsqrt : Real.sqrt (Fintype.card G : ℝ) ≤
      Real.sqrt B * Real.sqrt (Fintype.card H : ℝ) := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt hidx
  have hpos : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  calc (c / Real.sqrt B) * Real.sqrt (Fintype.card G : ℝ)
      ≤ (c / Real.sqrt B) * (Real.sqrt B * Real.sqrt (Fintype.card H : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (div_nonneg hc hpos.le)
    _ = c * Real.sqrt (Fintype.card H : ℝ) := by field_simp
    _ ≤ (#S : ℝ) := hcard

/-- Quotient transfer: lifting a `c √|H|`-Sidon set along a surjection `f : G →+ H` with
`|G| ≤ B * |H|` gives a `(c / √B) √|G|`-Sidon set in `G`. -/
theorem abelianStatementWith_of_surjective {c B : ℝ} {G H : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (hB : 0 < B) (hc : 0 ≤ c) (f : G →+ H) (hf : Function.Surjective f)
    (hH : AbelianStatementWith c H)
    (hidx : (Fintype.card G : ℝ) ≤ B * (Fintype.card H : ℝ)) :
    AbelianStatementWith (c / Real.sqrt B) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := hH
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine ⟨T, hT, ?_⟩
  rw [hTcard]
  have hsqrt : Real.sqrt (Fintype.card G : ℝ) ≤
      Real.sqrt B * Real.sqrt (Fintype.card H : ℝ) := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt hidx
  have hpos : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  calc (c / Real.sqrt B) * Real.sqrt (Fintype.card G : ℝ)
      ≤ (c / Real.sqrt B) * (Real.sqrt B * Real.sqrt (Fintype.card H : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (div_nonneg hc hpos.le)
    _ = c * Real.sqrt (Fintype.card H : ℝ) := by field_simp
    _ ≤ (#S : ℝ) := hcard

/-- Combined subquotient transfer: if `H ≤ G` surjects onto `K` with `|G| ≤ B * |K|` and
`AbelianStatementWith c K`, then `AbelianStatementWith (c / √B) G`. -/
theorem abelianStatementWith_of_subquotient {c B : ℝ} {G K : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
    (hB : 0 < B) (hc : 0 ≤ c) (H : AddSubgroup G) (f : H →+ K) (hf : Function.Surjective f)
    (hK : AbelianStatementWith c K)
    (hidx : (Fintype.card G : ℝ) ≤ B * (Fintype.card K : ℝ)) :
    AbelianStatementWith (c / Real.sqrt B) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := hK
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine ⟨T.image H.subtype, hT.image_of_injective H.subtype Subtype.val_injective, ?_⟩
  rw [card_image_of_injective _ (show Function.Injective H.subtype from Subtype.val_injective), hTcard]
  have hsqrt : Real.sqrt (Fintype.card G : ℝ) ≤
      Real.sqrt B * Real.sqrt (Fintype.card K : ℝ) := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt hidx
  have hpos : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  calc (c / Real.sqrt B) * Real.sqrt (Fintype.card G : ℝ)
      ≤ (c / Real.sqrt B) * (Real.sqrt B * Real.sqrt (Fintype.card K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (div_nonneg hc hpos.le)
    _ = c * Real.sqrt (Fintype.card K : ℝ) := by field_simp
    _ ≤ (#S : ℝ) := hcard

/-- `G` has a subquotient of index at most `B` lying in the class `C` (of finite abelian groups
in the same universe). -/
def HasSubquotientIn.{u} (B : ℝ)
    (C : ∀ (K : Type u) [AddCommGroup K] [Fintype K], Prop)
    (G : Type u) [AddCommGroup G] [Fintype G] : Prop :=
  ∃ (H : AddSubgroup G) (K : Type u) (_ : AddCommGroup K) (_ : Fintype K)
    (f : H →+ K), Function.Surjective f ∧ C K ∧
      (Fintype.card G : ℝ) ≤ B * (Fintype.card K : ℝ)

/-- **Reduction theorem for Green's Problem 31:**
if every group in a family `C` satisfies `AbelianStatementWith (0.01 * √B)` (`B > 0`), and every
finite abelian group having **no** subquotient of index `≤ B` in `C` satisfies
`GreenSidon.AbelianStatement`, then **every** finite abelian group satisfies
`GreenSidon.AbelianStatement`. -/
theorem forall_abelianStatement_of_not_hasSubquotientIn.{u} {B : ℝ} (hB : 0 < B)
    (C : ∀ (K : Type u) [AddCommGroup K] [Fintype K], Prop)
    (hC : ∀ (K : Type u) [AddCommGroup K] [Fintype K],
      C K → AbelianStatementWith (0.01 * Real.sqrt B) K)
    (hrem : ∀ (G : Type u) [AddCommGroup G] [Fintype G],
      ¬ HasSubquotientIn B C G → GreenSidon.AbelianStatement G) :
    ∀ (G : Type u) [AddCommGroup G] [Fintype G], GreenSidon.AbelianStatement G := by
  intro G _ _
  by_cases hsub : HasSubquotientIn B C G
  · obtain ⟨H, K, _, _, f, hf, hKC, hidx⟩ := hsub
    have hK : AbelianStatementWith (0.01 * Real.sqrt B) K := hC K hKC
    have hG := abelianStatementWith_of_subquotient hB (by positivity) H f hf hK hidx
    have hpos : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hB).ne'
    have hsimp : (0.01 * Real.sqrt B) / Real.sqrt B = 0.01 := by field_simp
    rw [hsimp] at hG
    exact abelianStatementWith_iff_green.1 hG
  · exact hrem G hsub

/-- Specialisation at `B = 10000`: any family `C` of exact `√|K|`-Sidon sets automatically covers
every group with a subquotient of index `≤ 10000` in `C`. -/
theorem forall_abelianStatement_of_exact_subquotient.{u}
    (C : ∀ (K : Type u) [AddCommGroup K] [Fintype K], Prop)
    (hC : ∀ (K : Type u) [AddCommGroup K] [Fintype K],
      C K → AbelianStatementWith 1 K)
    (hrem : ∀ (G : Type u) [AddCommGroup G] [Fintype G],
      ¬ HasSubquotientIn 10000 C G → GreenSidon.AbelianStatement G) :
    ∀ (G : Type u) [AddCommGroup G] [Fintype G], GreenSidon.AbelianStatement G := by
  refine forall_abelianStatement_of_not_hasSubquotientIn (B := 10000) (by norm_num) C ?_ hrem
  intro K _ _ hKC
  have hsq : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq, show (0.01 : ℝ) * 100 = 1 by norm_num]
  exact hC K hKC

/-! ## 2. Fiber packing reformulation for `A × B` (`2 A = 0`, `B[2] = 0`) -/

section FiberPacking

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [DecidableEq A] [DecidableEq B]

/-- The `a`-fiber `S_a = {b ∈ B | (a, b) ∈ S}` of a subset `S ⊆ A × B`. -/
def fiber (S : Finset (A × B)) (a : A) : Finset B :=
  (S.filter fun p => p.1 = a).image Prod.snd

omit [AddCommGroup A] [AddCommGroup B] in
@[simp] lemma mem_fiber {S : Finset (A × B)} {a : A} {b : B} :
    b ∈ fiber S a ↔ (a, b) ∈ S := by
  simp only [fiber, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', b', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨a, b, ⟨hmem, rfl⟩, rfl⟩

omit [AddCommGroup A] [AddCommGroup B] in
lemma sum_card_fiber [Fintype A] (S : Finset (A × B)) :
    ∑ a : A, #(fiber S a) = #S := by
  have hpart : ∀ a : A, #(fiber S a) = #(S.filter fun p => p.1 = a) := fun a =>
    card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
      simp only [mem_coe, mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
  simp_rw [hpart, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Exact fiber-packing characterisation of Babai–Sós Sidon sets in `A × B` when `A` has exponent
dividing `2` (`a + a = 0`). -/
theorem isBabaiSosSidon_prod_expTwo_iff (hA : ∀ a : A, a + a = 0) {S : Finset (A × B)} :
    S.IsBabaiSosSidon ↔
      (∀ (a₁ a₂ : A) (x₁ y₁ x₂ y₂ : B),
        x₁ ∈ fiber S a₁ → y₁ ∈ fiber S a₁ → x₂ ∈ fiber S a₂ → y₂ ∈ fiber S a₂ →
        x₁ + y₁ = x₂ + y₂ →
        (a₁ = a₂ ∧ ((x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂))) ∨
          (x₁ = y₁ ∧ x₂ = y₂)) ∧
      (∀ (s : A), s ≠ 0 → ∀ (a₁ a₂ : A) (x₁ y₁ x₂ y₂ : B),
        x₁ ∈ fiber S a₁ → y₁ ∈ fiber S (a₁ + s) →
        x₂ ∈ fiber S a₂ → y₂ ∈ fiber S (a₂ + s) →
        x₁ + y₁ = x₂ + y₂ →
        (a₁ = a₂ ∧ x₁ = x₂ ∧ y₁ = y₂) ∨
          (a₁ = a₂ + s ∧ x₁ = y₂ ∧ y₁ = x₂)) := by
  have hadd_eq : ∀ a₁ b₁ a₂ b₂ : A, a₁ + b₁ = a₂ + b₂ ↔ b₁ = a₁ + (a₂ + b₂) := by
    intro a₁ b₁ a₂ b₂
    constructor
    · intro h; rw [← h, ← add_assoc, hA, zero_add]
    · intro h; rw [h, ← add_assoc, hA, zero_add]
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 hsum
      have h := hS (a₁, x₁) (mem_fiber.1 hx1) (a₁, y₁) (mem_fiber.1 hy1)
        (a₂, x₂) (mem_fiber.1 hx2) (a₂, y₂) (mem_fiber.1 hy2)
        (Prod.ext ((hA a₁).trans (hA a₂).symm) hsum)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨congrArg Prod.fst h1, Or.inl ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩
      · left; exact ⟨congrArg Prod.fst h1, Or.inr ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩
      · right; exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
    · intro s hs a₁ a₂ x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 hsum
      have hA_eq : a₁ + (a₁ + s) = a₂ + (a₂ + s) := by
        rw [← add_assoc, ← add_assoc, hA, hA]
      have h := hS (a₁, x₁) (mem_fiber.1 hx1) (a₁ + s, y₁) (mem_fiber.1 hy1)
        (a₂, x₂) (mem_fiber.1 hx2) (a₂ + s, y₂) (mem_fiber.1 hy2)
        (Prod.ext hA_eq hsum)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · left; exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd h2⟩
      · right; exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd h2⟩
      · exfalso
        have heq : a₁ + s = a₁ := (congrArg Prod.fst h1).symm
        exact hs (by
          calc s = a₁ + (a₁ + s) := by rw [← add_assoc, hA, zero_add]
            _ = a₁ + a₁ := by rw [heq]
            _ = 0 := hA a₁)
  · rintro ⟨h0, hs⟩ ⟨a₁, x₁⟩ ha ⟨b₁, y₁⟩ hb ⟨a₂, x₂⟩ hc ⟨b₂, y₂⟩ hd hsum
    have h1 : a₁ + b₁ = a₂ + b₂ := congrArg Prod.fst hsum
    have h2 : x₁ + y₁ = x₂ + y₂ := congrArg Prod.snd hsum
    set s := a₁ + b₁
    by_cases hs0 : s = 0
    · have hb1 : b₁ = a₁ := by
        calc b₁ = a₁ + (a₁ + b₁) := by rw [← add_assoc, hA, zero_add]
          _ = a₁ + s := rfl
          _ = a₁ + 0 := by rw [hs0]
          _ = a₁ := add_zero a₁
      have hb2 : b₂ = a₂ := by
        calc b₂ = a₂ + (a₂ + b₂) := by rw [← add_assoc, hA, zero_add]
          _ = a₂ + s := by rw [← h1]
          _ = a₂ + 0 := by rw [hs0]
          _ = a₂ := add_zero a₂
      rw [hb1] at hb
      rw [hb2] at hd
      rcases h0 a₁ a₂ x₁ y₁ x₂ y₂ (mem_fiber.2 ha) (mem_fiber.2 hb)
        (mem_fiber.2 hc) (mem_fiber.2 hd) h2 with ⟨ea, ⟨ex, ey⟩ | ⟨ex, ey⟩⟩ | ⟨e1, e2⟩
      · left; exact ⟨Prod.ext ea ex, Prod.ext (by rw [hb1, hb2, ea]) ey⟩
      · right; left; exact ⟨Prod.ext (by rw [hb2, ea]) ex, Prod.ext (by rw [hb1, ea]) ey⟩
      · right; right; exact ⟨Prod.ext hb1.symm e1, Prod.ext hb2.symm e2⟩
    · have hb1 : b₁ = a₁ + s := by
        calc b₁ = a₁ + (a₁ + b₁) := by rw [← add_assoc, hA, zero_add]
          _ = a₁ + s := rfl
      have hb2 : b₂ = a₂ + s := by
        calc b₂ = a₂ + (a₂ + b₂) := by rw [← add_assoc, hA, zero_add]
          _ = a₂ + s := by rw [← h1]
      rw [hb1] at hb hsum
      rw [hb2] at hd hsum
      rcases hs s hs0 a₁ a₂ x₁ y₁ x₂ y₂ (mem_fiber.2 ha) (mem_fiber.2 hb)
        (mem_fiber.2 hc) (mem_fiber.2 hd) h2 with ⟨ea, ex, ey⟩ | ⟨ea, ex, ey⟩
      · left; exact ⟨Prod.ext ea ex, Prod.ext (by rw [hb1, hb2, ea]) ey⟩
      · right; left
        refine ⟨Prod.ext (by rw [hb2, ea]) ex, Prod.ext ?_ ey⟩
        rw [hb1, ea, add_assoc, hA, add_zero]

/-- **Per-`s` fiber packing bound (`s ≠ 0`):**
for every `s ≠ 0`, `∑ a, |S_a| * |S_{a + s}| ≤ 2 * |B|`. -/
theorem card_fiber_mul_sum_le [Fintype A] [Fintype B] (hA : ∀ a : A, a + a = 0)
    {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) {s : A} (hs : s ≠ 0) :
    ∑ a : A, #(fiber S a) * #(fiber S (a + s)) ≤ 2 * Fintype.card B := by
  have hcond := (isBabaiSosSidon_prod_expTwo_iff hA).1 hS |>.2 s hs
  let P : Finset (A × B × B) :=
    (univ : Finset (A × B × B)).filter fun t => t.2.1 ∈ fiber S t.1 ∧ t.2.2 ∈ fiber S (t.1 + s)
  have hP_card : #P = ∑ a : A, #(fiber S a) * #(fiber S (a + s)) := by
    simp_rw [P, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ x : B, ∑ y : B, (if x ∈ fiber S a ∧ y ∈ fiber S (a + s) then 1 else 0) =
        if x ∈ fiber S a then #(fiber S (a + s)) else 0 := fun x => by
      by_cases hx : x ∈ fiber S a
      · simp only [hx, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
        congr 1; ext y; simp
      · simp [hx]
    simp_rw [hinner]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
    rw [show (univ.filter fun x : B => x ∈ fiber S a) = fiber S a by ext x; simp]
  rw [← hP_card]
  let f : A × B × B → B := fun t => t.2.1 + t.2.2
  have hfib_le : ∀ z ∈ (univ : Finset B), #(P.filter fun t => f t = z) ≤ 2 := by
    intro z _
    by_cases hne : (P.filter fun t => f t = z).Nonempty
    · obtain ⟨⟨a₀, x₀, y₀⟩, ht0⟩ := hne
      simp only [P, mem_filter, mem_univ, true_and, f] at ht0
      have hsub : (P.filter fun t => f t = z) ⊆ {(a₀, x₀, y₀), (a₀ + s, y₀, x₀)} := by
        intro ⟨a₁, x₁, y₁⟩ ht1
        simp only [P, mem_filter, mem_univ, true_and, f] at ht1
        rcases hcond a₁ a₀ x₁ y₁ x₀ y₀ ht1.1.1 ht1.1.2 ht0.1.1 ht0.1.2
          (ht1.2.trans ht0.2.symm) with ⟨ea, ex, ey⟩ | ⟨ea, ex, ey⟩
        · simp [ea, ex, ey]
        · simp [ea, ex, ey]
      calc #(P.filter fun t => f t = z)
          ≤ #({(a₀, x₀, y₀), (a₀ + s, y₀, x₀)} : Finset (A × B × B)) := card_le_card hsub
        _ ≤ 2 := card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]; omega
  calc #P = ∑ z : B, #(P.filter fun t => f t = z) := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    _ ≤ ∑ _z : B, 2 := Finset.sum_le_sum hfib_le
    _ = 2 * Fintype.card B := by simp [mul_comm]

/-- **`s = 0` fiber packing bound:** when `A` has exponent dividing `2` and `B` has no nontrivial
`2`-torsion, all unordered non-double pairs inside fibers map to distinct sums in `B` disjoint
from all doubles `2 z` (`z ∈ ⋃_a S_a`), so
`∑ a, |S_a| * (|S_a| - 1) ≤ 2 * (|B| - |⋃_a S_a|)`. -/
theorem sum_fiber_mul_pred_le [Fintype A] [Fintype B]
    (hA : ∀ a : A, a + a = 0) (hB : ∀ b : B, b + b = 0 → b = 0)
    {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) :
    ∑ a : A, #(fiber S a) * (#(fiber S a) - 1) ≤
      2 * (Fintype.card B - #(S.image Prod.snd)) := by
  have hcond := (isBabaiSosSidon_prod_expTwo_iff hA).1 hS |>.1
  let P : Finset (A × B × B) :=
    (univ : Finset (A × B × B)).filter fun t =>
      t.2.1 ∈ fiber S t.1 ∧ t.2.2 ∈ fiber S t.1 ∧ t.2.1 ≠ t.2.2
  have hP_card : #P = ∑ a : A, #(fiber S a) * (#(fiber S a) - 1) := by
    simp_rw [P, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdiag : (fiber S a).offDiag.card = #(fiber S a) * (#(fiber S a) - 1) := by
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hdiag]
    trans ∑ p : B × B, if p ∈ (fiber S a).offDiag then 1 else 0
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [mem_offDiag]
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  let D : Finset B := (S.image Prod.snd).image fun z => z + z
  have hD_card : #D = #(S.image Prod.snd) :=
    card_image_of_injective _ fun x y hxy => by
      have : (x - y) + (x - y) = 0 := by
        calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
          _ = 0 := sub_eq_zero.2 hxy
      exact sub_eq_zero.1 (hB _ this)
  let f : A × B × B → B := fun t => t.2.1 + t.2.2
  have hdisj_D : ∀ t ∈ P, f t ∉ D := by
    intro ⟨a, x, y⟩ ht hmem
    simp only [P, mem_filter, mem_univ, true_and] at ht
    obtain ⟨z, hz, hzz⟩ := mem_image.1 hmem
    obtain ⟨⟨a', z'⟩, haz', rfl⟩ := mem_image.1 hz
    rcases hcond a a' x y z' z' ht.1 ht.2.1 (mem_fiber.2 haz') (mem_fiber.2 haz')
      hzz.symm with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hxy, -⟩
    · exact ht.2.2 (h1.trans h2.symm)
    · exact ht.2.2 (h1.trans h2.symm)
    · exact ht.2.2 hxy
  have hfib_le : ∀ z ∈ univ \ D, #(P.filter fun t => f t = z) ≤ 2 := by
    intro z _
    by_cases hne : (P.filter fun t => f t = z).Nonempty
    · obtain ⟨⟨a₀, x₀, y₀⟩, ht0⟩ := hne
      simp only [P, mem_filter, mem_univ, true_and, f] at ht0
      have hsub : (P.filter fun t => f t = z) ⊆ {(a₀, x₀, y₀), (a₀, y₀, x₀)} := by
        intro ⟨a₁, x₁, y₁⟩ ht1
        simp only [P, mem_filter, mem_univ, true_and, f] at ht1
        rcases hcond a₁ a₀ x₁ y₁ x₀ y₀ ht1.1.1 ht1.1.2.1 ht0.1.1 ht0.1.2.1
          (ht1.2.trans ht0.2.symm) with ⟨ea, ⟨ex, ey⟩ | ⟨ex, ey⟩⟩ | ⟨hxy, -⟩
        · simp [ea, ex, ey]
        · simp [ea, ex, ey]
        · exact absurd hxy ht1.1.2.2
      calc #(P.filter fun t => f t = z)
          ≤ #({(a₀, x₀, y₀), (a₀, y₀, x₀)} : Finset (A × B × B)) := card_le_card hsub
        _ ≤ 2 := card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]; omega
  rw [← hP_card]
  calc #P = ∑ z ∈ univ \ D, #(P.filter fun t => f t = z) := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := univ \ D)
          (fun t ht => mem_sdiff.2 ⟨mem_univ _, hdisj_D t ht⟩)]
    _ ≤ ∑ _z ∈ univ \ D, 2 := Finset.sum_le_sum hfib_le
    _ = 2 * #(univ \ D) := by simp [mul_comm]
    _ = 2 * (Fintype.card B - #(S.image Prod.snd)) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hD_card]

/-- **No-go for the full diagonal sign-change ansatz:** for every `n ≥ 2` and every base vector
`x : Fin n → ZMod 3`, the full orbit `{(b, D b x) : b ∈ (ℤ / 2)^n}` under coordinatewise sign
flips `D b x i = (if b i = 0 then 1 else -1) * x i` is **never** Babai–Sós Sidon. -/
theorem not_isBabaiSosSidon_signFlip_orbit {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 3) :
    let D : (Fin n → ZMod 2) → (Fin n → ZMod 3) :=
      fun b i => (if b i = 0 then (1 : ZMod 3) else -1) * x i
    ¬ ((univ : Finset (Fin n → ZMod 2)).image fun b => (b, D b)).IsBabaiSosSidon := by
  intro D hS
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h => by
    have := congrArg Fin.val h; simp [i₀, i₁] at this
  let e₀ : Fin n → ZMod 2 := fun i => if i = i₀ then 1 else 0
  let e₁ : Fin n → ZMod 2 := fun i => if i = i₁ then 1 else 0
  let s : Fin n → ZMod 2 := e₀ + e₁
  have hmem : ∀ b : Fin n → ZMod 2,
      (b, D b) ∈ (univ : Finset (Fin n → ZMod 2)).image fun b => (b, D b) := fun b =>
    mem_image.2 ⟨b, mem_univ b, rfl⟩
  have hsum : (0, D 0) + (s, D s) = (e₀, D e₀) + (e₁, D e₁) := by
    refine Prod.ext (by simp [s]) ?_
    ext i
    change D 0 i + D s i = D e₀ i + D e₁ i
    by_cases h0 : i = i₀
    · subst h0; simp [D, s, e₀, e₁, hi_ne]
    · by_cases h1 : i = i₁
      · subst h1; simp [D, s, e₀, e₁, hi_ne.symm]
      · simp [D, s, e₀, e₁, h0, h1]
  rcases hS (0, D 0) (hmem 0) (s, D s) (hmem s) (e₀, D e₀) (hmem e₀) (e₁, D e₁) (hmem e₁) hsum
    with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrFun (congrArg Prod.fst h1) i₀; simp [e₀] at this
  · have := congrFun (congrArg Prod.fst h1) i₁; simp [e₁] at this
  · have := congrFun (congrArg Prod.fst h1) i₀; simp [s, e₀, e₁, hi_ne] at this

/-- The `b`-column of `S ⊆ A × B`: all `a ∈ A` with `(a, b) ∈ S`. -/
def col (S : Finset (A × B)) (b : B) : Finset A :=
  (S.filter fun p => p.2 = b).image Prod.fst

omit [AddCommGroup A] [AddCommGroup B] in
@[simp] lemma mem_col {S : Finset (A × B)} {a : A} {b : B} :
    a ∈ col S b ↔ (a, b) ∈ S := by
  simp only [col, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', b', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨a, b, ⟨hmem, rfl⟩, rfl⟩

omit [AddCommGroup A] [AddCommGroup B] in
lemma sum_card_col [Fintype B] (S : Finset (A × B)) :
    ∑ b : B, #(col S b) = #S := by
  have hpart : ∀ b : B, #(col S b) = #(S.filter fun p => p.2 = b) := fun b =>
    card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
      simp only [mem_coe, mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
  simp_rw [hpart, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- **Column multiplicity bound (`δ = 0`):** when `A` has exponent dividing `2`,
`∑ b, u_b * (u_b - 1) ≤ 2 * (|A| - 1)`, since every ordered same-`B` distinct pair yields a
nonzero order-`2` difference `(a₁ + a₂, 0)` appearing at most twice (up to swapping). -/
theorem sum_col_mul_pred_le [Fintype A] [Fintype B]
    (hA : ∀ a : A, a + a = 0) {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) :
    ∑ b : B, #(col S b) * (#(col S b) - 1) ≤ 2 * (Fintype.card A - 1) := by
  let P : Finset (B × A × A) :=
    (univ : Finset (B × A × A)).filter fun t =>
      t.2.1 ∈ col S t.1 ∧ t.2.2 ∈ col S t.1 ∧ t.2.1 ≠ t.2.2
  have hP_card : #P = ∑ b : B, #(col S b) * (#(col S b) - 1) := by
    simp_rw [P, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdiag : (col S b).offDiag.card = #(col S b) * (#(col S b) - 1) := by
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hdiag]
    trans ∑ p : A × A, if p ∈ (col S b).offDiag then 1 else 0
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [mem_offDiag]
    · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  let f : B × A × A → A := fun t => t.2.1 + t.2.2
  have hmem_erase : ∀ t ∈ P, f t ∈ (univ : Finset A).erase 0 := by
    intro ⟨b, x, y⟩ ht
    simp only [P, mem_filter, mem_univ, true_and] at ht
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    intro h0
    simp only [f] at h0
    have : x = y := by
      calc x = x + (y + y) := by rw [hA, add_zero]
        _ = (x + y) + y := (add_assoc x y y).symm
        _ = 0 + y := by rw [h0]
        _ = y := zero_add y
    exact ht.2.2 this
  have hfib_le : ∀ s ∈ (univ : Finset A).erase 0, #(P.filter fun t => f t = s) ≤ 2 := by
    intro s _
    by_cases hne : (P.filter fun t => f t = s).Nonempty
    · obtain ⟨⟨b₀, x₀, y₀⟩, ht0⟩ := hne
      simp only [P, mem_filter, mem_univ, true_and, f] at ht0
      have hsub : (P.filter fun t => f t = s) ⊆ {(b₀, x₀, y₀), (b₀, y₀, x₀)} := by
        intro ⟨b₁, x₁, y₁⟩ ht1
        simp only [P, mem_filter, mem_univ, true_and, f] at ht1
        have hsum : (x₁, b₁) + (y₀, b₀) = (x₀, b₀) + (y₁, b₁) := by
          refine Prod.ext ?_ (add_comm b₁ b₀)
          have hxy : x₁ + y₁ = x₀ + y₀ := ht1.2.trans ht0.2.symm
          calc x₁ + y₀ = (x₁ + y₁) + (y₁ + y₀) := by
                rw [add_assoc, ← add_assoc y₁ y₁ y₀, hA, zero_add]
            _ = (x₀ + y₀) + (y₁ + y₀) := by rw [hxy]
            _ = x₀ + (y₀ + y₀) + y₁ := by abel
            _ = x₀ + y₁ := by rw [hA, add_zero]
        rcases hS (x₁, b₁) (mem_col.1 ht1.1.1) (y₀, b₀) (mem_col.1 ht0.1.2.1)
          (x₀, b₀) (mem_col.1 ht0.1.1) (y₁, b₁) (mem_col.1 ht1.1.2.1) hsum
          with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
          exact Or.inl ⟨congrArg Prod.snd h1, congrArg Prod.fst h1, (congrArg Prod.fst h2).symm⟩
        · exact absurd (congrArg Prod.fst h1) ht1.1.2.2
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
          exact Or.inr ⟨congrArg Prod.snd h1, congrArg Prod.fst h1, (congrArg Prod.fst h2).symm⟩
      calc #(P.filter fun t => f t = s)
          ≤ #({(b₀, x₀, y₀), (b₀, y₀, x₀)} : Finset (B × A × A)) := card_le_card hsub
        _ ≤ 2 := card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]; omega
  rw [← hP_card]
  calc #P = ∑ s ∈ (univ : Finset A).erase 0, #(P.filter fun t => f t = s) := by
        rw [← Finset.card_eq_sum_card_fiberwise hmem_erase]
    _ ≤ ∑ _s ∈ (univ : Finset A).erase 0, 2 := Finset.sum_le_sum hfib_le
    _ = 2 * (Fintype.card A - 1) := by
        simp [Finset.card_erase_of_mem (mem_univ (0 : A)), mul_comm]

/-- **Column autocorrelation bound (`δ ≠ 0`):** when `A` has exponent dividing `2` and `B` has
no nontrivial `2`-torsion, `∑ b, u_b * u_{b + δ} ≤ |A|` for every `δ ≠ 0`. -/
theorem sum_col_mul_shift_le [Fintype A] [Fintype B]
    (hA : ∀ a : A, a + a = 0) (hB : ∀ b : B, b + b = 0 → b = 0)
    {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) {δ : B} (hδ : δ ≠ 0) :
    ∑ b : B, #(col S b) * #(col S (b + δ)) ≤ Fintype.card A := by
  let P : Finset (B × A × A) :=
    (univ : Finset (B × A × A)).filter fun t => t.2.1 ∈ col S t.1 ∧ t.2.2 ∈ col S (t.1 + δ)
  have hP_card : #P = ∑ b : B, #(col S b) * #(col S (b + δ)) := by
    simp_rw [P, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ x : A, ∑ y : A, (if x ∈ col S b ∧ y ∈ col S (b + δ) then 1 else 0) =
        if x ∈ col S b then #(col S (b + δ)) else 0 := fun x => by
      by_cases hx : x ∈ col S b
      · simp only [hx, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
        congr 1; ext y; simp
      · simp [hx]
    simp_rw [hinner]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
    rw [show (univ.filter fun x : A => x ∈ col S b) = col S b by ext x; simp]
  rw [← hP_card]
  have hinj : Set.InjOn (fun t : B × A × A => t.2.1 + t.2.2) P := by
    rintro ⟨b₁, x₁, y₁⟩ ht1 ⟨b₂, x₂, y₂⟩ ht2 hxy
    simp only [mem_coe, P, mem_filter, mem_univ, true_and] at ht1 ht2
    dsimp only at hxy
    have hsum : (x₁, b₁) + (y₂, b₂ + δ) = (x₂, b₂) + (y₁, b₁ + δ) := by
      refine Prod.ext ?_ (by change b₁ + (b₂ + δ) = b₂ + (b₁ + δ); abel)
      calc x₁ + y₂ = (x₁ + y₁) + (y₁ + y₂) := by
            rw [add_assoc, ← add_assoc y₁ y₁ y₂, hA, zero_add]
        _ = (x₂ + y₂) + (y₁ + y₂) := by rw [hxy]
        _ = x₂ + (y₂ + y₂) + y₁ := by abel
        _ = x₂ + y₁ := by rw [hA, add_zero]
    rcases hS (x₁, b₁) (mem_col.1 ht1.1) (y₂, b₂ + δ) (mem_col.1 ht2.2)
      (x₂, b₂) (mem_col.1 ht2.1) (y₁, b₁ + δ) (mem_col.1 ht1.2) hsum
      with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq] at h1 h2 ⊢
      exact ⟨h1.2, h1.1, h2.1.symm⟩
    · exfalso
      have hb1 : b₁ = b₁ + δ := congrArg Prod.snd h1
      exact hδ (by simpa using hb1.symm)
    · exfalso
      have hb1 : b₁ = b₂ + δ := congrArg Prod.snd h1
      have hb2 : b₂ = b₁ + δ := congrArg Prod.snd h2
      have h2δ : δ + δ = 0 := by
        have h : b₁ = b₁ + (δ + δ) := by
          calc b₁ = b₂ + δ := hb1
            _ = (b₁ + δ) + δ := by rw [hb2]
            _ = b₁ + (δ + δ) := add_assoc b₁ δ δ
        have := congrArg (fun z => z - b₁) h
        simpa using this.symm
      exact hδ (hB δ h2δ)
  calc #P = #(P.image fun t : B × A × A => t.2.1 + t.2.2) :=
        (card_image_of_injOn hinj).symm
    _ ≤ #(univ : Finset A) := card_le_univ _
    _ = Fintype.card A := card_univ

/-- **Combined fiber/column variance bound:** for any finite abelian groups `A, B` with `B`
having no nontrivial `2`-torsion and any Babai–Sós Sidon set `S ⊆ A × B`,
`|S| * (|S| + 1) ≤ (|A| - 1) * (|B| - 1) + ∑ a, |S_a|² + ∑ b, u_b²`.
At `|S| = √(|A| |B|)` with `2 A = 0`, this yields `∑ (|S_a| - |S| / |A|)² + R ≥ |A| - 1`. -/
theorem sum_fiber_sq_add_sum_col_sq_ge [Fintype A] [Fintype B]
    (hB : ∀ b : B, b + b = 0 → b = 0)
    {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) :
    #S * (#S + 1) ≤
      (Fintype.card A - 1) * (Fintype.card B - 1) +
        ∑ a : A, #(fiber S a) ^ 2 + ∑ b : B, #(col S b) ^ 2 := by
  let P : Finset ((A × B) × (A × B)) := S ×ˢ S
  let T : Finset ((A × B) × (A × B)) := P.filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2
  let E₁ : Finset ((A × B) × (A × B)) := P.filter fun p => p.1.1 = p.2.1
  let E₂ : Finset ((A × B) × (A × B)) := P.filter fun p => p.1.2 = p.2.2
  let D : Finset ((A × B) × (A × B)) := P.filter fun p => p.1 = p.2
  have hT_le : #T ≤ (Fintype.card A - 1) * (Fintype.card B - 1) := by
    let f : (A × B) × (A × B) → A × B := fun p => p.1 - p.2
    have hinj : Set.InjOn f T := by
      rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hsub
      simp only [mem_coe, T, mem_filter, P, mem_product] at h1 h2
      have hsum : x₁ + y₂ = x₂ + y₁ := by
        have := congrArg (fun z => z + y₁ + y₂) hsub
        simpa [f, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rcases hS x₁ h1.1.1 y₂ h2.1.2 x₂ h2.1.1 y₁ h1.1.2 hsum
        with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Prod.ext hx hy.symm
      · exact absurd (congrArg Prod.fst hx) h1.2.1
      · exfalso
        have h2d : (x₁.2 - y₁.2) + (x₁.2 - y₁.2) = 0 := by
          have hy2 : y₁.2 = x₂.2 := congrArg Prod.snd hy.symm
          have hx2 : x₁.2 = y₂.2 := congrArg Prod.snd hx
          have hsnd : x₁.2 - y₁.2 = x₂.2 - y₂.2 := congrArg Prod.snd hsub
          rw [← hy2, ← hx2] at hsnd
          calc (x₁.2 - y₁.2) + (x₁.2 - y₁.2) = (x₁.2 - y₁.2) + (y₁.2 - x₁.2) := by rw [hsnd]
            _ = 0 := by abel
        exact h1.2.2 (sub_eq_zero.1 (hB _ h2d))
    have hmap : ∀ p ∈ T, f p ∈ ((univ : Finset A).erase 0) ×ˢ ((univ : Finset B).erase 0) := by
      intro p hp
      simp only [T, mem_filter] at hp
      exact mem_product.2 ⟨mem_erase.2 ⟨sub_ne_zero.2 hp.2.1, mem_univ _⟩,
        mem_erase.2 ⟨sub_ne_zero.2 hp.2.2, mem_univ _⟩⟩
    calc #T = #(T.image f) := (card_image_of_injOn hinj).symm
      _ ≤ #(((univ : Finset A).erase 0) ×ˢ ((univ : Finset B).erase 0)) :=
          card_le_card (Finset.image_subset_iff.2 hmap)
      _ = (Fintype.card A - 1) * (Fintype.card B - 1) := by
          rw [card_product, Finset.card_erase_of_mem (mem_univ (0 : A)),
            Finset.card_erase_of_mem (mem_univ (0 : B)), card_univ, card_univ]
  have hE1 : #E₁ = ∑ a : A, #(fiber S a) ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (A × B) × (A × B) => p.1.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, ← card_product]
    refine card_bij (fun p _ => (p.1.2, p.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨a₁, x₁⟩, ⟨a₂, x₂⟩⟩ hp
      simp only [E₁, P, mem_filter, mem_product] at hp
      rcases hp with ⟨⟨⟨h1, h2⟩, heq⟩, ha⟩
      subst ha; subst heq
      exact mem_product.2 ⟨mem_fiber.2 h1, mem_fiber.2 h2⟩
    · rintro ⟨⟨a₁, x₁⟩, ⟨a₂, x₂⟩⟩ hp₁ ⟨⟨b₁, y₁⟩, ⟨b₂, y₂⟩⟩ hp₂ heq
      simp only [E₁, P, mem_filter, mem_product] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, heq1⟩, ha1⟩; rcases hp₂ with ⟨⟨_, heq2⟩, hb1⟩
      have hx : x₁ = y₁ := congrArg Prod.fst heq
      have hy : x₂ = y₂ := congrArg Prod.snd heq
      subst ha1; subst heq1; subst hb1; subst heq2; subst hx; subst hy
      rfl
    · intro ⟨x, y⟩ hxy
      simp only [mem_product, mem_fiber] at hxy
      exact ⟨((a, x), (a, y)), by simp [E₁, P, hxy.1, hxy.2], rfl⟩
  have hE2 : #E₂ = ∑ b : B, #(col S b) ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (A × B) × (A × B) => p.1.2) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sq, ← card_product]
    refine card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ hp
      simp only [E₂, P, mem_filter, mem_product] at hp
      rcases hp with ⟨⟨⟨h1, h2⟩, heq⟩, hb⟩
      subst hb; subst heq
      exact mem_product.2 ⟨mem_col.2 h1, mem_col.2 h2⟩
    · rintro ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ hp₁ ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩ hp₂ heq
      simp only [E₂, P, mem_filter, mem_product] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, heq1⟩, hb1⟩; rcases hp₂ with ⟨⟨_, heq2⟩, hc1⟩
      have hx : x₁ = y₁ := congrArg Prod.fst heq
      have hy : x₂ = y₂ := congrArg Prod.snd heq
      subst hb1; subst heq1; subst hc1; subst heq2; subst hx; subst hy
      rfl
    · intro ⟨x, y⟩ hxy
      simp only [mem_product, mem_col] at hxy
      exact ⟨((x, b), (y, b)), by simp [E₂, P, hxy.1, hxy.2], rfl⟩
  have hD : #D = #S := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [D, P, mem_filter, mem_product] at hp; exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [D, mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.symm.trans (heq.trans hp₂.2))
    · intro x hx; exact ⟨(x, x), by simp [D, P, hx], rfl⟩
  have hsub : P ⊆ T ∪ (E₁ ∪ E₂) := by
    intro p hp
    by_cases h1 : p.1.1 = p.2.1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hp, h1⟩))
    · by_cases h2 : p.1.2 = p.2.2
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hp, h2⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨hp, h1, h2⟩)
  have hinter : D = E₁ ∩ E₂ := by
    ext p
    simp only [D, E₁, E₂, mem_filter, mem_inter]
    constructor
    · rintro ⟨hp, heq⟩; exact ⟨⟨hp, congrArg Prod.fst heq⟩, ⟨hp, congrArg Prod.snd heq⟩⟩
    · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩; exact ⟨hp, Prod.ext h1 h2⟩
  have hP_card : #P = #S * #S := card_product S S
  have hcard_u : #(E₁ ∪ E₂) + #D = #E₁ + #E₂ := by
    rw [hinter, Finset.card_union_add_card_inter]
  have hle_u : #P ≤ #T + #(E₁ ∪ E₂) :=
    (card_le_card hsub).trans (card_union_le T (E₁ ∪ E₂))
  have hcalc : #S * (#S + 1) = #P + #D := by rw [hP_card, hD]; ring
  omega

/-- **Counting upper bound for `A × B` (`2 A = 0`, `B[2] = 0`):** every ordered pair `(x, y)` with
`x ≠ y` either has `x.2 ≠ y.2` (giving pairwise distinct differences outside `A × {0}`, at most
`|A| * (|B| - 1)`) or `x.2 = y.2` (at most `2 * (|A| - 1)` by `sum_col_mul_pred_le`). Hence
`|S| * (|S| - 1) ≤ |A| * |B| + |A| - 2`. -/
theorem card_mul_pred_le_prod_expTwo [Fintype A] [Fintype B]
    (hA : ∀ a : A, a + a = 0) (hB : ∀ b : B, b + b = 0 → b = 0)
    {S : Finset (A × B)} (hS : S.IsBabaiSosSidon) :
    #S * (#S - 1) ≤ Fintype.card A * Fintype.card B + Fintype.card A - 2 := by
  let P : Finset ((A × B) × (A × B)) := S.offDiag
  let T : Finset ((A × B) × (A × B)) := P.filter fun p => p.1.2 ≠ p.2.2
  let E : Finset ((A × B) × (A × B)) := P.filter fun p => p.1.2 = p.2.2
  have hP_card : #P = #S * (#S - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsplit : #P = #T + #E := by
    have := Finset.card_filter_add_card_filter_not (s := P) (fun p => p.1.2 = p.2.2)
    rw [add_comm] at this
    simpa [T, E] using this.symm
  have hT_le : #T ≤ Fintype.card A * (Fintype.card B - 1) := by
    let f : (A × B) × (A × B) → A × B := fun p => p.1 - p.2
    have hinj : Set.InjOn f T := by
      rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hsub
      simp only [mem_coe, T, P, mem_filter, mem_offDiag] at h1 h2
      have hsum : x₁ + y₂ = x₂ + y₁ := by
        have := congrArg (fun z => z + y₁ + y₂) hsub
        simpa [f, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rcases hS x₁ h1.1.1 y₂ h2.1.2.1 x₂ h2.1.1 y₁ h1.1.2.1 hsum
        with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Prod.ext hx hy.symm
      · exact absurd hx (by
          intro hxy
          exact h1.2 (congrArg Prod.snd hxy))
      · exfalso
        have h2d : (x₁.2 - y₁.2) + (x₁.2 - y₁.2) = 0 := by
          have hy2 : y₁.2 = x₂.2 := congrArg Prod.snd hy.symm
          have hx2 : x₁.2 = y₂.2 := congrArg Prod.snd hx
          have hsnd : x₁.2 - y₁.2 = x₂.2 - y₂.2 := congrArg Prod.snd hsub
          rw [← hy2, ← hx2] at hsnd
          calc (x₁.2 - y₁.2) + (x₁.2 - y₁.2) = (x₁.2 - y₁.2) + (y₁.2 - x₁.2) := by rw [hsnd]
            _ = 0 := by abel
        exact h1.2 (sub_eq_zero.1 (hB _ h2d))
    have hmap : ∀ p ∈ T, f p ∈ (univ : Finset A) ×ˢ ((univ : Finset B).erase 0) := by
      intro p hp
      simp only [T, mem_filter] at hp
      exact mem_product.2 ⟨mem_univ _, mem_erase.2 ⟨sub_ne_zero.2 hp.2, mem_univ _⟩⟩
    calc #T = #(T.image f) := (card_image_of_injOn hinj).symm
      _ ≤ #((univ : Finset A) ×ˢ ((univ : Finset B).erase 0)) :=
          card_le_card (Finset.image_subset_iff.2 hmap)
      _ = Fintype.card A * (Fintype.card B - 1) := by
          rw [card_product, Finset.card_erase_of_mem (mem_univ (0 : B)), card_univ, card_univ]
  have hE_eq : #E = ∑ b : B, #(col S b) * (#(col S b) - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (A × B) × (A × B) => p.1.2) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdiag : (col S b).offDiag.card = #(col S b) * (#(col S b) - 1) := by
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hdiag]
    refine card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ hp
      simp only [E, P, mem_filter, mem_offDiag] at hp
      rcases hp with ⟨⟨⟨h1, h2, hne⟩, heq⟩, hb⟩
      subst hb; subst heq
      exact mem_offDiag.2 ⟨mem_col.2 h1, mem_col.2 h2, fun hx => hne (Prod.ext hx rfl)⟩
    · rintro ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ hp₁ ⟨⟨y₁, c₁⟩, ⟨y₂, c₂⟩⟩ hp₂ heq
      simp only [E, P, mem_filter, mem_offDiag] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, heq1⟩, hb1⟩; rcases hp₂ with ⟨⟨_, heq2⟩, hc1⟩
      have hx : x₁ = y₁ := congrArg Prod.fst heq
      have hy : x₂ = y₂ := congrArg Prod.snd heq
      subst hb1; subst heq1; subst hc1; subst heq2; subst hx; subst hy
      rfl
    · intro ⟨x, y⟩ hxy
      simp only [mem_offDiag, mem_col] at hxy
      exact ⟨((x, b), (y, b)), by
        simp only [E, P, mem_filter, mem_offDiag]
        exact ⟨⟨⟨hxy.1, hxy.2.1, fun h => hxy.2.2 (congrArg Prod.fst h)⟩, trivial⟩, trivial⟩, rfl⟩
  have hE_le : #E ≤ 2 * (Fintype.card A - 1) := hE_eq.symm ▸ sum_col_mul_pred_le hA hS
  have hApos : 1 ≤ Fintype.card A := Fintype.card_pos
  have hBpos : 1 ≤ Fintype.card B := Fintype.card_pos
  calc #S * (#S - 1) = #T + #E := by rw [← hP_card, hsplit]
    _ ≤ Fintype.card A * (Fintype.card B - 1) + 2 * (Fintype.card A - 1) :=
        Nat.add_le_add hT_le hE_le
    _ = Fintype.card A * Fintype.card B + Fintype.card A - 2 := by
        have h2 : 2 ≤ Fintype.card A * Fintype.card B + Fintype.card A := by nlinarith
        zify [hApos, hBpos, h2]
        ring

/-- For every `m : ℕ`, any Babai–Sós Sidon set in `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)` has size
at most `6 ^ m` (since `6 ^ m * (6 ^ m + 1) = 36 ^ m + 6 ^ m > 36 ^ m + 4 ^ m - 2`). -/
theorem card_le_six_pow_of_mixed {m : ℕ}
    {S : Finset ((Fin (2 * m) → ZMod 2) × (Fin (2 * m) → ZMod 3))} (hS : S.IsBabaiSosSidon) :
    #S ≤ 6 ^ m := by
  have hA : ∀ a : Fin (2 * m) → ZMod 2, a + a = 0 := fun a => by
    ext i; exact (by decide : ∀ x : ZMod 2, x + x = 0) (a i)
  have hB : ∀ b : Fin (2 * m) → ZMod 3, b + b = 0 → b = 0 := fun b hb => by
    ext i; exact (by decide : ∀ x : ZMod 3, x + x = 0 → x = 0) (b i) (congrFun hb i)
  have hbound := card_mul_pred_le_prod_expTwo hA hB hS
  have hcA : Fintype.card (Fin (2 * m) → ZMod 2) = 4 ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; norm_num
  have hcB : Fintype.card (Fin (2 * m) → ZMod 3) = 9 ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; norm_num
  rw [hcA, hcB] at hbound
  have hprod : 4 ^ m * 9 ^ m = 6 ^ m * 6 ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h4le6 : 4 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by norm_num) m
  by_contra hlt
  push Not at hlt
  have hge : 6 ^ m + 1 ≤ #S := hlt
  have hmul : (6 ^ m + 1) * 6 ^ m ≤ #S * (#S - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hgt : 4 ^ m * 9 ^ m + 4 ^ m - 2 < (6 ^ m + 1) * 6 ^ m := by
    rw [hprod]
    have h6pos : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by norm_num)
    have h2le : 2 ≤ 6 ^ m * 6 ^ m + 4 ^ m := by
      have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      nlinarith
    zify [h2le]
    nlinarith
  omega

/-! ### Explicit `m = 2` witness of size `28` (invariant under `ord4` cyclic shift) -/

private def addM2 (x y : ℕ) : ℕ :=
  let u := (x % 16) ^^^ (y % 16)
  let a := x / 16
  let b := y / 16
  let r0 := (a % 3 + b % 3) % 3
  let r1 := ((a / 3) % 3 + (b / 3) % 3) % 3
  let r2 := ((a / 9) % 3 + (b / 9) % 3) % 3
  let r3 := ((a / 27) % 3 + (b / 27) % 3) % 3
  u + 16 * (r0 + 3 * r1 + 9 * r2 + 27 * r3)

private def decodeM2 (x : ℕ) : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 3) :=
  (fun i => (((x % 16) / 2 ^ i.val : ℕ) : ZMod 2),
   fun i => (((x / 16) / 3 ^ i.val : ℕ) : ZMod 3))

private lemma zmod2_add_xor (a b : ℕ) (i : Fin 4) :
    (((a ^^^ b) / 2 ^ i.val : ℕ) : ZMod 2) =
      (((a / 2 ^ i.val : ℕ) : ZMod 2) + ((b / 2 ^ i.val : ℕ) : ZMod 2)) := by
  have hbit : ∀ n : ℕ, ((n / 2 ^ i.val : ℕ) : ZMod 2) = if n.testBit i.val then 1 else 0 := by
    intro n
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (n / 2 ^ i.val) % 2 = 0 ∨ (n / 2 ^ i.val) % 2 = 1 := by omega
    rw [← ZMod.natCast_mod]
    rcases hmod with h | h <;> simp [h]
  rw [hbit (a ^^^ b), hbit a, hbit b, Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private lemma addM2_mod_16 (x y : ℕ) : addM2 x y % 16 = (x % 16) ^^^ (y % 16) := by
  have hlt : (x % 16) ^^^ (y % 16) < 16 := by
    apply Nat.xor_lt_two_pow (n := 4) <;> omega
  unfold addM2
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma addM2_div_16 (x y : ℕ) :
    addM2 x y / 16 =
      (x / 16 % 3 + y / 16 % 3) % 3 +
      3 * ((x / 16 / 3 % 3 + y / 16 / 3 % 3) % 3) +
      9 * ((x / 16 / 9 % 3 + y / 16 / 9 % 3) % 3) +
      27 * ((x / 16 / 27 % 3 + y / 16 / 27 % 3) % 3) := by
  have hlt : (x % 16) ^^^ (y % 16) < 16 := by
    apply Nat.xor_lt_two_pow (n := 4) <;> omega
  unfold addM2
  dsimp only
  rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 16), Nat.div_eq_of_lt hlt, zero_add]

private lemma addM2_lt_1296 (x y : ℕ) : addM2 x y < 1296 := by
  have hmod : addM2 x y % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hdiv : addM2 x y / 16 < 81 := by
    rw [addM2_div_16]
    omega
  omega

private lemma decodeM2_addM2 (x y : ℕ) :
    decodeM2 (addM2 x y) = decodeM2 x + decodeM2 y := by
  refine Prod.ext ?_ ?_
  · ext i
    change ((addM2 x y % 16 / 2 ^ i.val : ℕ) : ZMod 2) =
      ((x % 16 / 2 ^ i.val : ℕ) : ZMod 2) + ((y % 16 / 2 ^ i.val : ℕ) : ZMod 2)
    rw [addM2_mod_16]
    exact zmod2_add_xor (x % 16) (y % 16) i
  · ext i
    change ((addM2 x y / 16 / 3 ^ i.val : ℕ) : ZMod 3) =
      ((x / 16 / 3 ^ i.val : ℕ) : ZMod 3) + ((y / 16 / 3 ^ i.val : ℕ) : ZMod 3)
    rw [addM2_div_16]
    have hdig : ∀ r0 r1 r2 r3 : ℕ, r0 < 3 → r1 < 3 → r2 < 3 → r3 < 3 →
        (r0 + 3 * r1 + 9 * r2 + 27 * r3) / 1 % 3 = r0 ∧
        (r0 + 3 * r1 + 9 * r2 + 27 * r3) / 3 % 3 = r1 ∧
        (r0 + 3 * r1 + 9 * r2 + 27 * r3) / 9 % 3 = r2 ∧
        (r0 + 3 * r1 + 9 * r2 + 27 * r3) / 27 % 3 = r3 := by
      intro r0 r1 r2 r3 h0 h1 h2 h3; refine ⟨by omega, by omega, by omega, by omega⟩
    let r0 := (x / 16 % 3 + y / 16 % 3) % 3
    let r1 := (x / 16 / 3 % 3 + y / 16 / 3 % 3) % 3
    let r2 := (x / 16 / 9 % 3 + y / 16 / 9 % 3) % 3
    let r3 := (x / 16 / 27 % 3 + y / 16 / 27 % 3) % 3
    obtain ⟨hd0, hd1, hd2, hd3⟩ := hdig r0 r1 r2 r3
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    fin_cases i
    · change (((r0 + 3 * r1 + 9 * r2 + 27 * r3) / 1 : ℕ) : ZMod 3) =
        ((x / 16 / 1 : ℕ) : ZMod 3) + ((y / 16 / 1 : ℕ) : ZMod 3)
      rw [← ZMod.natCast_mod, hd0]
      simp [r0, ← Nat.cast_add, ZMod.natCast_mod]
    · change (((r0 + 3 * r1 + 9 * r2 + 27 * r3) / 3 : ℕ) : ZMod 3) =
        ((x / 16 / 3 : ℕ) : ZMod 3) + ((y / 16 / 3 : ℕ) : ZMod 3)
      rw [← ZMod.natCast_mod, hd1]
      simp [r1, ← Nat.cast_add, ZMod.natCast_mod]
    · change (((r0 + 3 * r1 + 9 * r2 + 27 * r3) / 9 : ℕ) : ZMod 3) =
        ((x / 16 / 9 : ℕ) : ZMod 3) + ((y / 16 / 9 : ℕ) : ZMod 3)
      rw [← ZMod.natCast_mod, hd2]
      simp [r2, ← Nat.cast_add, ZMod.natCast_mod]
    · change (((r0 + 3 * r1 + 9 * r2 + 27 * r3) / 27 : ℕ) : ZMod 3) =
        ((x / 16 / 27 : ℕ) : ZMod 3) + ((y / 16 / 27 : ℕ) : ZMod 3)
      rw [← ZMod.natCast_mod, hd3]
      simp [r3, ← Nat.cast_add, ZMod.natCast_mod]

private lemma decodeM2_injOn {x y : ℕ} (hx : x < 1296) (hy : y < 1296)
    (heq : decodeM2 x = decodeM2 y) : x = y := by
  have hb : ∀ i : Fin 4, (x % 16).testBit i.val = (y % 16).testBit i.val := by
    intro i
    have hi := congrFun (congrArg Prod.fst heq) i
    dsimp only [decodeM2] at hi
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod] at hi
    have hm : (x % 16 / 2 ^ i.val) % 2 = (y % 16 / 2 ^ i.val) % 2 := by
      have hv := congrArg ZMod.val hi
      simpa [ZMod.val_natCast, Nat.mod_mod] using hv
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hm]
  have hu : x % 16 = y % 16 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 4
    · exact hb ⟨i, hi⟩
    · have hx4 : x % 16 < 2 ^ i := lt_of_lt_of_le (by omega : x % 16 < 2 ^ 4)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hy4 : y % 16 < 2 ^ i := lt_of_lt_of_le (by omega : y % 16 < 2 ^ 4)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hx4, Nat.testBit_lt_two_pow hy4]
  have ht : ∀ i : Fin 4, (x / 16 / 3 ^ i.val) % 3 = (y / 16 / 3 ^ i.val) % 3 := by
    intro i
    have hi := congrFun (congrArg Prod.snd heq) i
    dsimp only [decodeM2] at hi
    have hv := congrArg ZMod.val hi
    simpa [ZMod.val_natCast] using hv
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3
  have h3' : (x / 16 / 27) % 3 = (y / 16 / 27) % 3 := by simpa using h3
  omega

private def isDisjointAdd (mask x : ℕ) : Option ℕ :=
  if mask.testBit x then none else some (mask ||| (1 <<< x))

private lemma testBit_setBit (m x k : ℕ) :
    (m ||| (1 <<< x)).testBit k = (m.testBit k || decide (x = k)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : x ≤ k
  · simp only [h, decide_true, Bool.true_and]
    by_cases he : x = k
    · subst he; simp
    · have hgt : 1 < 2 ^ (k - x) := by
        have hpos : 0 < k - x := by omega
        exact Nat.one_lt_pow hpos.ne' (by norm_num)
      rw [Nat.testBit_lt_two_pow hgt]
      simp [he]
  · have : x ≠ k := by omega
    simp [h, this]

private lemma foldlM_isDisjointAdd_sound (a : ℕ) (L : List ℕ) (m m' : ℕ)
    (hL : L.Nodup) (h : L.foldlM (fun acc b => isDisjointAdd acc (addM2 a b)) m = some m') :
    (∀ k, m.testBit k = true → m'.testBit k = true) ∧
    (∀ k, m'.testBit k = true → m.testBit k = true ∨ ∃ b ∈ L, addM2 a b = k) ∧
    (∀ b ∈ L, m.testBit (addM2 a b) = false ∧ m'.testBit (addM2 a b) = true) ∧
    (∀ b₁ ∈ L, ∀ b₂ ∈ L, addM2 a b₁ = addM2 a b₂ → b₁ = b₂) := by
  induction L generalizing m with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hk => hk, fun _ hk => Or.inl hk, fun _ hb => (List.not_mem_nil hb).elim,
      fun _ hb => (List.not_mem_nil hb).elim⟩
  | cons c rest ih =>
    simp only [List.nodup_cons] at hL
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨m1, hm1, hrest⟩ := h
    unfold isDisjointAdd at hm1
    by_cases hbit : m.testBit (addM2 a c) = true
    · simp [hbit] at hm1
    · have hbit_f : m.testBit (addM2 a c) = false := by
        cases h' : m.testBit (addM2 a c) <;> simp_all
      simp only [hbit_f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm1
      subst hm1
      obtain ⟨hmono, hback, hmem, hinj⟩ := ih (m ||| (1 <<< addM2 a c)) hL.2 hrest
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        exact hmono k (by rw [testBit_setBit, hk]; rfl)
      · intro k hk
        rcases hback k hk with hk1 | ⟨b, hb, heq⟩
        · rw [testBit_setBit] at hk1
          rcases (Bool.or_eq_true _ _).mp hk1 with hmk | hck
          · exact Or.inl hmk
          · exact Or.inr ⟨c, List.mem_cons_self, of_decide_eq_true hck⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem c hb, heq⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hbr
        · exact ⟨hbit_f, hmono _ (by rw [testBit_setBit]; simp)⟩
        · obtain ⟨hf, ht⟩ := hmem b hbr
          rw [testBit_setBit] at hf
          have hmf : m.testBit (addM2 a b) = false := (Bool.or_eq_false_iff.1 hf).1
          exact ⟨hmf, ht⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rcases List.mem_cons.1 hb₁ with rfl | h1 <;> rcases List.mem_cons.1 hb₂ with rfl | h2
        · rfl
        · have hf := (hmem b₂ h2).1
          rw [← heq, testBit_setBit] at hf
          simp at hf
        · have hf := (hmem b₁ h1).1
          rw [heq, testBit_setBit] at hf
          simp at hf
        · exact hinj b₁ h1 b₂ h2 heq

private def buildDistMask : List ℕ → ℕ → Option ℕ
  | [], m => some m
  | a :: rest, m =>
    match rest.foldlM (fun acc b => isDisjointAdd acc (addM2 a b)) m with
    | none => none
    | some m' => buildDistMask rest m'

private lemma buildDistMask_sound (L : List ℕ) (hL : L.Pairwise (· < ·)) (m m' : ℕ)
    (h : buildDistMask L m = some m') :
    (∀ k, m.testBit k = true → m'.testBit k = true) ∧
    (∀ a ∈ L, ∀ b ∈ L, a < b →
      m.testBit (addM2 a b) = false ∧ m'.testBit (addM2 a b) = true) ∧
    (∀ a₁ ∈ L, ∀ b₁ ∈ L, ∀ a₂ ∈ L, ∀ b₂ ∈ L,
      a₁ < b₁ → a₂ < b₂ → addM2 a₁ b₁ = addM2 a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) := by
  induction L generalizing m with
  | nil =>
    simp only [buildDistMask, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hk => hk, fun _ ha => (List.not_mem_nil ha).elim,
      fun _ ha => (List.not_mem_nil ha).elim⟩
  | cons a rest ih =>
    simp only [List.pairwise_cons] at hL
    have hnd : rest.Nodup := hL.2.imp fun hlt => ne_of_lt hlt
    unfold buildDistMask at h
    cases hfold : rest.foldlM (fun acc b => isDisjointAdd acc (addM2 a b)) m with
    | none => simp [hfold] at h
    | some m1 =>
      simp only [hfold] at h
      obtain ⟨hmono1, _, hmem1, hinj1⟩ := foldlM_isDisjointAdd_sound a rest m m1 hnd hfold
      obtain ⟨hmono2, hmem2, hinj2⟩ := ih hL.2 m1 h
      refine ⟨fun k hk => hmono2 k (hmono1 k hk), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases List.mem_cons.1 hx with rfl | hxr <;> rcases List.mem_cons.1 hy with rfl | hyr
        · omega
        · obtain ⟨hf, ht⟩ := hmem1 y hyr
          exact ⟨hf, hmono2 _ ht⟩
        · have := hL.1 x hxr; omega
        · obtain ⟨hf, ht⟩ := hmem2 x hxr y hyr hxy
          have hmf : m.testBit (addM2 x y) = false := by
            cases hm : m.testBit (addM2 x y)
            · rfl
            · have := hmono1 _ hm; rw [hf] at this; cases this
          exact ⟨hmf, ht⟩
      · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hlt₁ hlt₂ heq
        rcases List.mem_cons.1 hx₁ with rfl | hx₁r <;> rcases List.mem_cons.1 hx₂ with rfl | hx₂r
        · have hy₁r : y₁ ∈ rest := (List.mem_cons.1 hy₁).resolve_left (ne_of_gt hlt₁)
          have hy₂r : y₂ ∈ rest := (List.mem_cons.1 hy₂).resolve_left (ne_of_gt hlt₂)
          exact ⟨rfl, hinj1 y₁ hy₁r y₂ hy₂r heq⟩
        · have hy₁r : y₁ ∈ rest := (List.mem_cons.1 hy₁).resolve_left (ne_of_gt hlt₁)
          have hy₂r : y₂ ∈ rest := by
            rcases List.mem_cons.1 hy₂ with rfl | hr
            · have := hL.1 x₂ hx₂r; omega
            · exact hr
          have ht1 : m1.testBit (addM2 x₁ y₁) = true := (hmem1 y₁ hy₁r).2
          have hf2 : m1.testBit (addM2 x₂ y₂) = false := (hmem2 x₂ hx₂r y₂ hy₂r hlt₂).1
          rw [heq] at ht1; rw [ht1] at hf2; cases hf2
        · have hy₂r : y₂ ∈ rest := (List.mem_cons.1 hy₂).resolve_left (ne_of_gt hlt₂)
          have hy₁r : y₁ ∈ rest := by
            rcases List.mem_cons.1 hy₁ with rfl | hr
            · have := hL.1 x₁ hx₁r; omega
            · exact hr
          have ht2 : m1.testBit (addM2 x₂ y₂) = true := (hmem1 y₂ hy₂r).2
          have hf1 : m1.testBit (addM2 x₁ y₁) = false := (hmem2 x₁ hx₁r y₁ hy₁r hlt₁).1
          rw [← heq] at ht2; rw [ht2] at hf1; cases hf1
        · have hy₁r : y₁ ∈ rest := by
            rcases List.mem_cons.1 hy₁ with rfl | hr
            · have := hL.1 x₁ hx₁r; omega
            · exact hr
          have hy₂r : y₂ ∈ rest := by
            rcases List.mem_cons.1 hy₂ with rfl | hr
            · have := hL.1 x₂ hx₂r; omega
            · exact hr
          exact hinj2 x₁ hx₁r y₁ hy₁r x₂ hx₂r y₂ hy₂r hlt₁ hlt₂ heq

private def noHitMask (m : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => !(m.testBit (addM2 a a)) && noHitMask m rest

private lemma noHitMask_sound (m : ℕ) (L : List ℕ) (h : noHitMask m L = true) :
    ∀ a ∈ L, m.testBit (addM2 a a) = false := by
  induction L with
  | nil => intro _ ha; exact (List.not_mem_nil ha).elim
  | cons x rest ih =>
    simp only [noHitMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | hr
    · exact h.1
    · exact ih h.2 a hr

private def checkM2 (L : List ℕ) : Bool :=
  match buildDistMask L 0 with
  | none => false
  | some m => noHitMask m L

private def m2Witness : List ℕ :=
  [20, 56, 86, 116, 145, 239, 252, 279, 344, 434, 466, 655, 687, 729, 751, 830,
   860, 883, 943, 955, 1009, 1142, 1181, 1235, 1273, 1280, 1285, 1290]

/-- Explicit `m = 2` witness improving `(ℤ / 2)⁴ × (ℤ / 3)⁴` (`n = 1296`, `√n = 36`) from `27`
to `28`, invariant under the order-`4` cyclic coordinate shift. Verified directly via kernel
reduction of a bitmask uniqueness checker (no `native_decide`). -/
theorem exists_isBabaiSosSidon_two_pow_four_prod_three_pow_four_28 :
    ∃ S : Finset ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 3)),
      S.IsBabaiSosSidon ∧ #S = 28 := by
  have hsorted : m2Witness.Pairwise (· < ·) := by decide
  have hlt1296 : ∀ x ∈ m2Witness, x < 1296 := by decide
  have hlen : m2Witness.length = 28 := by decide
  have hchk : checkM2 m2Witness = true := by decide
  unfold checkM2 at hchk
  cases hbd : buildDistMask m2Witness 0 with
  | none => simp [hbd] at hchk
  | some m =>
    simp only [hbd] at hchk
    obtain ⟨_, hmem, hinj⟩ := buildDistMask_sound m2Witness hsorted 0 m hbd
    have hnodbl := noHitMask_sound m m2Witness hchk
    let S : Finset ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 3)) :=
      (m2Witness.map decodeM2).toFinset
    have hnd_L : (m2Witness.map decodeM2).Nodup := by
      have hnd_nat : m2Witness.Nodup := hsorted.imp fun h => ne_of_lt h
      exact hnd_nat.map_on fun x hx y hy heq =>
        decodeM2_injOn (hlt1296 x hx) (hlt1296 y hy) heq
    have hcard : #S = 28 := by
      rw [List.toFinset_card_of_nodup hnd_L, List.length_map, hlen]
    refine ⟨S, ?_, hcard⟩
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    simp only [S, List.mem_toFinset, List.mem_map] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨a₁, ha₁, rfl⟩ := hx₁
    obtain ⟨b₁, hb₁, rfl⟩ := hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := hx₂
    obtain ⟨b₂, hb₂, rfl⟩ := hy₂
    have hcomm : ∀ u v : ℕ, addM2 u v = addM2 v u := fun u v =>
      decodeM2_injOn (addM2_lt_1296 u v) (addM2_lt_1296 v u)
        (by rw [decodeM2_addM2, decodeM2_addM2, add_comm])
    have heq_sum : addM2 a₁ b₁ = addM2 a₂ b₂ :=
      decodeM2_injOn (addM2_lt_1296 a₁ b₁) (addM2_lt_1296 a₂ b₂)
        (by rw [decodeM2_addM2, decodeM2_addM2]; exact hsum)
    have hnot_eq_dbl : ∀ u ∈ m2Witness, ∀ v ∈ m2Witness, ∀ w ∈ m2Witness,
        u ≠ v → addM2 u v ≠ addM2 w w := by
      intro u hu v hv w hw huv he
      have ht : m.testBit (addM2 u v) = true := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact (hmem u hu v hv hlt).2
        · rw [hcomm u v]; exact (hmem v hv u hu hgt).2
      rw [he] at ht
      rw [hnodbl w hw] at ht
      cases ht
    by_cases h1 : a₁ = b₁
    · subst h1
      by_cases h2 : a₂ = b₂
      · subst h2; right; right; exact ⟨rfl, rfl⟩
      · exact absurd heq_sum.symm (hnot_eq_dbl a₂ ha₂ b₂ hb₂ a₁ ha₁ h2)
    · by_cases h2 : a₂ = b₂
      · subst h2; exact absurd heq_sum (hnot_eq_dbl a₁ ha₁ b₁ hb₁ a₂ ha₂ h1)
      · rcases lt_or_gt_of_ne h1 with h1lt | h1gt <;> rcases lt_or_gt_of_ne h2 with h2lt | h2gt
        · obtain ⟨ea, eb⟩ := hinj a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1lt h2lt heq_sum
          left; subst ea; subst eb; exact ⟨rfl, rfl⟩
        · obtain ⟨ea, eb⟩ := hinj a₁ ha₁ b₁ hb₁ b₂ hb₂ a₂ ha₂ h1lt h2gt
            (heq_sum.trans (hcomm a₂ b₂))
          right; left; subst ea; subst eb; exact ⟨rfl, rfl⟩
        · obtain ⟨ea, eb⟩ := hinj b₁ hb₁ a₁ ha₁ a₂ ha₂ b₂ hb₂ h1gt h2lt
            ((hcomm b₁ a₁).trans heq_sum)
          right; left; subst ea; subst eb; exact ⟨rfl, rfl⟩
        · obtain ⟨ea, eb⟩ := hinj b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ h1gt h2gt
            ((hcomm b₁ a₁).trans (heq_sum.trans (hcomm a₂ b₂)))
          left; subst ea; subst eb; exact ⟨rfl, rfl⟩

end FiberPacking

/-! ## 3. Concrete reduction of Green's Problem 31 to the minimal open region -/

section ConcreteReduction

/-- Any group isomorphic to `F × F` (for a finite field `F`) satisfies `AbelianStatementWith 1`. -/
theorem abelianStatementWith_one_of_addEquiv_prod_self {G : Type} [AddCommGroup G] [Fintype G]
    (F : Type) [Field F] [Finite F] (e : G ≃+ F × F) : AbelianStatementWith 1 G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_prod_self_sqrt_le F
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective, one_mul, ← Nat.card_eq_fintype_card,
    Nat.card_congr e.toEquiv]
  exact hcard

/-- Any group isomorphic to `(ℤ / 4) ^ m` satisfies `AbelianStatementWith 1`. -/
theorem abelianStatementWith_one_of_addEquiv_pi_zmod_four {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (e : G ≃+ (Fin m → ZMod 4)) : AbelianStatementWith 1 G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod_four m
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  have hc : Fintype.card G = (2 ^ m) ^ 2 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ e.symm.injective, hcard, hc, Nat.cast_pow,
    Real.sqrt_sq (by positivity), one_mul]

/-- Any group isomorphic to `(ℤ / 9) ^ m` satisfies `AbelianStatementWith (1 / 2)`. -/
theorem abelianStatementWith_half_of_addEquiv_pi_zmod_nine {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (e : G ≃+ (Fin m → ZMod 9)) : AbelianStatementWith (1 / 2) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod_nine m
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  have hc : Fintype.card G = (3 ^ m) ^ 2 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ e.symm.injective, hc, Nat.cast_pow,
    Real.sqrt_sq (by positivity)]
  have h' : (2 : ℝ) * (#S : ℝ) = (3 : ℝ) ^ m + 1 := by exact_mod_cast hcard
  push_cast; linarith

/-- Any group isomorphic to `(ℤ / 25) ^ m` (`m ≥ 1`) satisfies `AbelianStatementWith (2 / 25)`
(`≥ 0.08 √|G|`), via `SidonClocksOfTwentyFive`. -/
theorem abelianStatementWith_of_addEquiv_pi_zmod_twentyfive {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 1 ≤ m) (e : G ≃+ (Fin m → ZMod 25)) :
    AbelianStatementWith (2 / 25) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive m hm
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  have hc : Fintype.card G = (5 ^ m) ^ 2 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ e.symm.injective, hc, Nat.cast_pow,
    Real.sqrt_sq (by positivity)]
  have h' : (2 : ℝ) * (5 : ℝ) ^ m ≤ (25 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
  push_cast; linarith

/-- Any finite abelian group `G` having a subquotient of index `≤ 64` isomorphic to `(ℤ / 25) ^ m`
(`m ≥ 1`) satisfies Green's Problem 31 (`0.01 √|G|`), since `(2 / 25) / √64 = 0.01`. -/
theorem abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive {G : Type} [AddCommGroup G]
    [Fintype G] {m : ℕ} (hm : 1 ≤ m) (H : AddSubgroup G) (f : H →+ (Fin m → ZMod 25))
    (hf : Function.Surjective f) (hidx : Fintype.card G ≤ 64 * 25 ^ m) :
    GreenSidon.AbelianStatement G := by
  have hK : AbelianStatementWith (2 / 25) (Fin m → ZMod 25) :=
    abelianStatementWith_of_addEquiv_pi_zmod_twentyfive hm (AddEquiv.refl _)
  have hidx' : Fintype.card G ≤ 64 * Fintype.card (Fin m → ZMod 25) := by
    rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hG := abelianStatementWith_of_subquotient (B := 64) (by norm_num) (by norm_num)
    H f hf hK (by exact_mod_cast hidx')
  have hsq : (2 / 25 : ℝ) / Real.sqrt 64 = 0.01 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsq] at hG
  exact abelianStatementWith_iff_green.1 hG

/-- Any group isomorphic to `(ℤ / 25) ^ m × K` (`m ≥ 1`, `|K| ≤ 64`) satisfies Green's Problem 31
(`0.01 √|G|`). In particular, this covers `(ℤ / 25) ^ m × ℤ / 5` and `(ℤ / 25) ^ m × (ℤ / 5) ^ 2`. -/
theorem abelianStatement_green_of_addEquiv_pi_zmod_twentyfive_prod {G K : Type}
    [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (e : G ≃+ (Fin m → ZMod 25) × K) (hK : Fintype.card K ≤ 64) :
    GreenSidon.AbelianStatement G := by
  let f : (⊤ : AddSubgroup G) →+ (Fin m → ZMod 25) :=
    (AddMonoidHom.fst _ _).comp (e.toAddMonoidHom.comp (AddSubgroup.subtype _))
  have hf : Function.Surjective f := fun x =>
    ⟨⟨e.symm (x, 0), trivial⟩, by simp [f]⟩
  have hidx : Fintype.card G ≤ 64 * 25 ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ hK
  exact abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive hm ⊤ f hf hidx

/-- Any group isomorphic to `(ℤ / 25) ^ m` (`m ≥ 1`) satisfies `AbelianStatementWith (3 / 25)`
(`≥ 0.12 √|G|`), via `SidonClocksOfTwentyFiveCone`. -/
theorem abelianStatementWith_three_twentyfifths_of_addEquiv_pi_zmod_twentyfive {G : Type}
    [AddCommGroup G] [Fintype G] {m : ℕ} (hm : 1 ≤ m) (e : G ≃+ (Fin m → ZMod 25)) :
    AbelianStatementWith (3 / 25) G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_cone m hm
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  have hc : Fintype.card G = (5 ^ m) ^ 2 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ e.symm.injective, hc, Nat.cast_pow,
    Real.sqrt_sq (by positivity)]
  have h' : (3 : ℝ) * (5 : ℝ) ^ m ≤ (25 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
  push_cast; linarith

/-- Any finite abelian group `G` having a subquotient of index `≤ 144` isomorphic to `(ℤ / 25) ^ m`
(`m ≥ 1`) satisfies Green's Problem 31 (`0.01 √|G|`), since `(3 / 25) / √144 = 0.01`. -/
theorem abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive_cone {G : Type}
    [AddCommGroup G] [Fintype G] {m : ℕ} (hm : 1 ≤ m) (H : AddSubgroup G)
    (f : H →+ (Fin m → ZMod 25)) (hf : Function.Surjective f)
    (hidx : Fintype.card G ≤ 144 * 25 ^ m) : GreenSidon.AbelianStatement G := by
  have hK : AbelianStatementWith (3 / 25) (Fin m → ZMod 25) :=
    abelianStatementWith_three_twentyfifths_of_addEquiv_pi_zmod_twentyfive hm (AddEquiv.refl _)
  have hidx' : Fintype.card G ≤ 144 * Fintype.card (Fin m → ZMod 25) := by
    rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hG := abelianStatementWith_of_subquotient (B := 144) (by norm_num) (by norm_num)
    H f hf hK (by exact_mod_cast hidx')
  have hsq : (3 / 25 : ℝ) / Real.sqrt 144 = 0.01 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsq] at hG
  exact abelianStatementWith_iff_green.1 hG

/-- Any group isomorphic to `(ℤ / 25) ^ m × K` (`m ≥ 1`, `|K| ≤ 144`) satisfies Green's Problem 31
(`0.01 √|G|`). In particular, this covers `(ℤ / 25) ^ m × (ℤ / 5) ^ b` for `b ≤ 3`
(since `5 ^ 3 = 125 ≤ 144`). -/
theorem abelianStatement_green_of_addEquiv_pi_zmod_twentyfive_prod_cone {G K : Type}
    [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (e : G ≃+ (Fin m → ZMod 25) × K) (hK : Fintype.card K ≤ 144) :
    GreenSidon.AbelianStatement G := by
  let f : (⊤ : AddSubgroup G) →+ (Fin m → ZMod 25) :=
    (AddMonoidHom.fst _ _).comp (e.toAddMonoidHom.comp (AddSubgroup.subtype _))
  have hf : Function.Surjective f := fun x =>
    ⟨⟨e.symm (x, 0), trivial⟩, by simp [f]⟩
  have hidx : Fintype.card G ≤ 144 * 25 ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ hK
  exact abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive_cone hm ⊤ f hf hidx

/-- Any finite abelian group `G` having a subquotient of index `≤ 4` isomorphic to
`(ℤ / 25) ^ m × (ℤ / 5) ^ 3` (`m ≥ 1`) satisfies Green's Problem 31 (`0.01 √|G|`), via
`SidonClocksOfTwentyFiveProd` (`125 * #S ≥ 31 * 5 ^ m`, and `31 / (125 * √500) ≈ 0.01109 ≥ 0.01`). -/
theorem abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive_prod_five_cube {G : Type}
    [AddCommGroup G] [Fintype G] {m : ℕ} (hm : 1 ≤ m) (H : AddSubgroup G)
    (f : H →+ (Fin m → ZMod 25) × (Fin 3 → ZMod 5)) (hf : Function.Surjective f)
    (hidx : Fintype.card G ≤ 4 * (25 ^ m * 125)) : GreenSidon.AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_five_cube m hm
  have hK : AbelianStatementWith 0.02 ((Fin m → ZMod 25) × (Fin 3 → ZMod 5)) := by
    refine ⟨S, hS, ?_⟩
    have hc : Fintype.card ((Fin m → ZMod 25) × (Fin 3 → ZMod 5)) = (5 ^ m) ^ 2 * 125 := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, show (25 : ℕ) = 5 ^ 2 by norm_num,
        ← pow_mul, mul_comm 2 m, pow_mul]
      norm_num
    rw [hc]
    have hcard_r : (31 : ℝ) * (5 : ℝ) ^ m ≤ (125 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
    have hsq : (0.02 * Real.sqrt ((((5 ^ m) ^ 2 * 125 : ℕ) : ℝ))) ^ 2 ≤ (#S : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 5 by norm_num) m]
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hidx' : Fintype.card G ≤ 4 * Fintype.card ((Fin m → ZMod 25) × (Fin 3 → ZMod 5)) := by
    rwa [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hG := abelianStatementWith_of_subquotient (B := 4) (by norm_num) (by norm_num)
    H f hf hK (by exact_mod_cast hidx')
  have hsq : (0.02 : ℝ) / Real.sqrt 4 = 0.01 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsq] at hG
  exact abelianStatementWith_iff_green.1 hG

/-- Any group isomorphic to `(ℤ / 25) ^ m × (ℤ / 5) ^ 3 × K` (`m ≥ 1`, `|K| ≤ 4`) satisfies
Green's Problem 31 (`0.01 √|G|`). -/
theorem abelianStatement_green_of_addEquiv_pi_zmod_twentyfive_prod_five_cube_prod {G K : Type}
    [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K] {m : ℕ} (hm : 1 ≤ m)
    (e : G ≃+ ((Fin m → ZMod 25) × (Fin 3 → ZMod 5)) × K) (hK : Fintype.card K ≤ 4) :
    GreenSidon.AbelianStatement G := by
  let f : (⊤ : AddSubgroup G) →+ (Fin m → ZMod 25) × (Fin 3 → ZMod 5) :=
    (AddMonoidHom.fst _ _).comp (e.toAddMonoidHom.comp (AddSubgroup.subtype _))
  have hf : Function.Surjective f := fun x =>
    ⟨⟨e.symm (x, 0), trivial⟩, by simp [f]⟩
  have hidx : Fintype.card G ≤ 4 * (25 ^ m * 125) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ hK
  exact abelianStatement_green_of_hasSubquotient_pi_zmod_twentyfive_prod_five_cube hm ⊤ f hf hidx

/-- Explicit core of exact `√|K|`-Sidon groups (`F × F` and `(ℤ / 4) ^ m`). -/
def IsExactCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  (∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (K ≃+ F × F)) ∨
  (∃ m : ℕ, Nonempty (K ≃+ (Fin m → ZMod 4)))

/-- Explicit core of `(1 / 2) √|K|`-Sidon groups (`(ℤ / 9) ^ m` and the split torus
`ℤ / (p ^ m - 1) × (ℤ / p) ^ m`). -/
def IsHalfCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  (∃ m : ℕ, Nonempty (K ≃+ (Fin m → ZMod 9))) ∨
  (∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Nonempty (K ≃+ ZMod (p ^ m - 1) × (Fin m → ZMod p)))

/-- Explicit core of `(1 / 3) √|K|`-Sidon groups (the nonsplit torus
`ℤ / (p ^ m + 1) × (ℤ / p) ^ m`). -/
def IsThirdCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Nonempty (K ≃+ ZMod (p ^ m + 1) × (Fin m → ZMod p))

/-- Any group isomorphic to `ℤ / (p ^ m - 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) satisfies
`AbelianStatementWith (1 / 2)`. -/
theorem abelianStatementWith_half_of_addEquiv_zmod_pred_prod_pi {G : Type} [AddCommGroup G]
    [Fintype G] {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (e : G ≃+ ZMod (p ^ m - 1) × (Fin m → ZMod p)) : AbelianStatementWith (1 / 2) G := by
  classical
  have : NeZero (p ^ m - 1) := ⟨by have := one_lt_pow₀ hp.one_lt hm.ne'; omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_zmod_pred_prod_pi p m hp hm
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective, hcard]
  have hcardG : Fintype.card G = (p ^ m - 1) * p ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hq : 2 ≤ p ^ m := calc 2 ≤ p := hp.two_le
    _ ≤ p ^ m := le_self_pow₀ hp.one_lt.le hm.ne'
  have hle : Fintype.card G ≤ (2 * (p ^ m - 1)) ^ 2 := by
    have h1 : p ^ m ≤ 2 * (p ^ m - 1) := by omega
    rw [hcardG]; nlinarith
  have hsqrt : Real.sqrt (Fintype.card G : ℝ) ≤ 2 * ((p ^ m - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  linarith

/-- Any group isomorphic to `ℤ / (p ^ m + 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) satisfies
`AbelianStatementWith (1 / 3)`. -/
theorem abelianStatementWith_third_of_addEquiv_zmod_succ_prod_pi {G : Type} [AddCommGroup G]
    [Fintype G] {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (e : G ≃+ ZMod (p ^ m + 1) × (Fin m → ZMod p)) : AbelianStatementWith (1 / 3) G := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_zmod_succ_prod_pi p m hp hm
  refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
  rw [card_image_of_injective _ e.symm.injective]
  have hcardG : Fintype.card G = (p ^ m + 1) * p ^ m := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hq : 1 ≤ p ^ m := pow_pos hp.pos m
  have hle : 4 * Fintype.card G ≤ (3 * p ^ m) ^ 2 := by
    rw [hcardG]; nlinarith
  have hsqrt : 2 * Real.sqrt (Fintype.card G : ℝ) ≤ 3 * ((p ^ m : ℕ) : ℝ) := by
    have : Real.sqrt (4 * (Fintype.card G : ℝ)) ≤ 3 * ((p ^ m : ℕ) : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have h' : ((p ^ m : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group in `IsExactCore` satisfies `AbelianStatementWith 1`. -/
theorem abelianStatementWith_one_of_isExactCore (K : Type) [AddCommGroup K] [Fintype K]
    (hK : IsExactCore K) : AbelianStatementWith 1 K := by
  rcases hK with ⟨F, _, _, ⟨e⟩⟩ | ⟨m, ⟨e⟩⟩
  · exact abelianStatementWith_one_of_addEquiv_prod_self F e
  · exact abelianStatementWith_one_of_addEquiv_pi_zmod_four e

/-- Every group in `IsHalfCore` satisfies `AbelianStatementWith (1 / 2)`. -/
theorem abelianStatementWith_half_of_isHalfCore (K : Type) [AddCommGroup K] [Fintype K]
    (hK : IsHalfCore K) : AbelianStatementWith (1 / 2) K := by
  rcases hK with ⟨m, ⟨e⟩⟩ | ⟨p, m, hp, hm, ⟨e⟩⟩
  · exact abelianStatementWith_half_of_addEquiv_pi_zmod_nine e
  · exact abelianStatementWith_half_of_addEquiv_zmod_pred_prod_pi hp hm e

/-- Every group in `IsThirdCore` satisfies `AbelianStatementWith (1 / 3)`. -/
theorem abelianStatementWith_third_of_isThirdCore (K : Type) [AddCommGroup K] [Fintype K]
    (hK : IsThirdCore K) : AbelianStatementWith (1 / 3) K := by
  obtain ⟨p, m, hp, hm, ⟨e⟩⟩ := hK
  exact abelianStatementWith_third_of_addEquiv_zmod_succ_prod_pi hp hm e

/-- **Hasse arithmetic corollary:** for every finite field `F` with `|F| ≥ 9` and every elliptic
curve `W : WeierstrassCurve F`, Hasse's bound (`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`)
implies `|F| * |W(F)| ≤ 4 * (|W(F)| - 1)²` unconditionally. -/
theorem card_mul_point_le_four_mul_sq_of_nine_le {F : Type*} [Field F] [Fintype F]
    (hq : 9 ≤ Fintype.card F) (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype W.toAffine.Point] :
    Fintype.card F * Fintype.card W.toAffine.Point ≤
      4 * (Fintype.card W.toAffine.Point - 1) ^ 2 := by
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound W
  rw [Nat.card_eq_fintype_card] at hhasse
  have hqR : (9 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  set t : ℝ := Real.sqrt (Fintype.card F : ℝ)
  have ht_ge3 : 3 ≤ t := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hqR
  have ht_sq : t ^ 2 = (Fintype.card F : ℝ) := Real.sq_sqrt (by positivity)
  have hN_ge : t ^ 2 + 1 - 2 * t ≤ (Fintype.card W.toAffine.Point : ℝ) := by
    have hR : ((Fintype.card W.toAffine.Point : ℝ) - ((Fintype.card F : ℝ) + 1)) ^ 2 ≤
        (2 * t) ^ 2 := by
      have hh : ((Fintype.card W.toAffine.Point : ℝ) - ((Fintype.card F : ℝ) + 1)) ^ 2 ≤
          4 * (Fintype.card F : ℝ) := by exact_mod_cast hhasse
      nlinarith
    have habs := abs_le_of_sq_le_sq hR (by positivity)
    have hneg := neg_le_of_abs_le habs
    linarith
  have hN_pos : 1 ≤ Fintype.card W.toAffine.Point := by
    have : (1 : ℝ) ≤ (Fintype.card W.toAffine.Point : ℝ) := by nlinarith
    exact_mod_cast this
  set M : ℝ := ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ)
  have hM_eq : M = (Fintype.card W.toAffine.Point : ℝ) - 1 := by
    change ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub hN_pos, Nat.cast_one]
  have hM_ge : t ^ 2 - 2 * t ≤ M := by linarith
  have htargetR : (Fintype.card F : ℝ) * (Fintype.card W.toAffine.Point : ℝ) ≤ 4 * M ^ 2 := by
    have hM_eq' : (Fintype.card W.toAffine.Point : ℝ) = M + 1 := by linarith
    rw [hM_eq', ← ht_sq]
    have hkey : 0 ≤ (t ^ 2 - 2 * t) * (3 * t ^ 2 - 8 * t) - t ^ 2 := by
      have hfac : (t ^ 2 - 2 * t) * (3 * t ^ 2 - 8 * t) - t ^ 2 =
          t ^ 2 * ((t - 3) * (3 * t - 5)) := by ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg t) (mul_nonneg (by linarith) (by linarith))
    have hmono : (t ^ 2 - 2 * t) * (3 * t ^ 2 - 8 * t) ≤ M * (4 * M - t ^ 2) :=
      mul_le_mul hM_ge (by linarith) (by nlinarith) (by positivity)
    nlinarith
  change (Fintype.card F : ℝ) * (Fintype.card W.toAffine.Point : ℝ) ≤
    4 * ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) ^ 2 at htargetR
  exact_mod_cast htargetR

/-- Unconditional `(1 / 4) √|K|`-Sidon theorem for `GenJacTwo W.toAffine` over any finite field
of size `≥ 9` (Hasse bound discharged via `cslib-frontier`). -/
theorem abelianStatementWith_quarter_genJacTwo_of_nine_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 9 ≤ Fintype.card F) (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype W.toAffine.Point] [DecidableEq W.toAffine.Point] :
    AbelianStatementWith (1 / 4) (WeierstrassCurve.Affine.GenJacTwo W.toAffine) := by
  have hW := card_mul_point_le_four_mul_sq_of_nine_le hq W
  obtain ⟨S, hS, hScard⟩ := WeierstrassCurve.Affine.exists_isBabaiSosSidon_genJacTwo W.toAffine
  refine ⟨S, hS, ?_⟩
  have hKcard : Fintype.card (WeierstrassCurve.Affine.GenJacTwo W.toAffine) ≤
      4 * (Fintype.card W.toAffine.Point - 1) ^ 2 := by
    rw [WeierstrassCurve.Affine.GenJacTwo.card, mul_comm]; exact hW
  have hsqrt : Real.sqrt (Fintype.card (WeierstrassCurve.Affine.GenJacTwo W.toAffine) : ℝ) ≤
      2 * ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (Fintype.card (WeierstrassCurve.Affine.GenJacTwo W.toAffine) : ℝ) ≤
          4 * ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hKcard
      linarith⟩
  have h' : ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by
    exact_mod_cast hScard
  linarith

/-- Unconditional `(1 / 4) √|K|`-Sidon theorem for `W.toAffine.Point × F` over any finite field
of size `≥ 9` with `(|W(F)| : F) ≠ 0` (Hasse bound discharged via `cslib-frontier`). -/
theorem abelianStatementWith_quarter_point_prod_of_nine_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 9 ≤ Fintype.card F) (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype W.toAffine.Point] [DecidableEq W.toAffine.Point]
    (hcard : (Fintype.card W.toAffine.Point : F) ≠ 0) :
    AbelianStatementWith (1 / 4) (W.toAffine.Point × F) := by
  have hW := card_mul_point_le_four_mul_sq_of_nine_le hq W
  obtain ⟨S, hS, hScard⟩ :=
    WeierstrassCurve.Affine.exists_isBabaiSosSidon_point_prod_field W.toAffine hcard
  refine ⟨S, hS, ?_⟩
  have hKcard : Fintype.card (W.toAffine.Point × F) ≤
      4 * (Fintype.card W.toAffine.Point - 1) ^ 2 := by
    rw [Fintype.card_prod, mul_comm]; exact hW
  have hsqrt : Real.sqrt (Fintype.card (W.toAffine.Point × F) : ℝ) ≤
      2 * ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (Fintype.card (W.toAffine.Point × F) : ℝ) ≤
          4 * ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hKcard
      linarith⟩
  have h' : ((Fintype.card W.toAffine.Point - 1 : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by
    exact_mod_cast hScard
  linarith

/-- Explicit core of `(1 / 4) √|K|`-Sidon groups covering the unbounded-rank mixed-exponent
unit-series families `(ℤ / 8) ^ m × (ℤ / 2) ^ m` and `(ℤ / 9) ^ m × (ℤ / 3) ^ (2 m)`, the
mixed-exponent/mixed-prime polynomial-modulus family `(ℤ / 9) ^ m × (ℤ / 3) ^ m × ℤ / (3 ^ m - 1)`,
the four unconditional genus-2 Jacobian families (`y² = x⁵ - c`, `y² = x⁵ + a x³ + b x`, char-2
`y² + y = x⁵ + c`, and char-2 ordinary `y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`), and the
elliptic generalised Jacobian families `GenJacTwo W` and `W.Point × F` (unconditional for `|F| ≥ 9`
via Hasse's bound in `cslib-frontier`). -/
def IsQuarterCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  (∃ m : ℕ, 0 < m ∧ Nonempty (K ≃+ (Fin m → ZMod 8) × (Fin m → ZMod 2))) ∨
  (∃ m : ℕ, 0 < m ∧
    Nonempty (K ≃+ (Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3))) ∨
  (∃ m : ℕ, 0 < m ∧
    Nonempty (K ≃+ ((Fin m → ZMod 9) × (Fin m → ZMod 3)) × ZMod (3 ^ m - 1))) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (c : F)
    (_ : IsDomain (SidonGenusTwo.HypRing (Polynomial.X ^ 5 - Polynomial.C c))),
    (2 : F) ≠ 0 ∧ (5 : F) ≠ 0 ∧ Nat.Coprime 5 (Fintype.card F - 1) ∧ c ≠ 0 ∧
    Nonempty (K ≃+ Additive (ClassGroup (SidonGenusTwo.HypRing
      (Polynomial.X ^ 5 - Polynomial.C c))))) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (a b : F)
    (_ : IsDomain (SidonGenusTwo.HypRing
      (Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X))),
    (2 : F) ≠ 0 ∧ ¬ IsSquare (-1 : F) ∧ b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧
    Nonempty (K ≃+ Additive (ClassGroup (SidonGenusTwo.HypRing
      (Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X))))) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (c : F)
    (_ : IsDomain (SidonGenusTwoChar2.HypRing (Polynomial.X ^ 5 + Polynomial.C c))),
    (2 : F) = 0 ∧ Nat.Coprime 5 (Fintype.card F - 1) ∧
    Nonempty (K ≃+ Additive (ClassGroup (SidonGenusTwoChar2.HypRing
      (Polynomial.X ^ 5 + Polynomial.C c))))) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (a c : F)
    (_ : IsDomain (SidonGenusTwoChar2Gen.HypRing (Polynomial.X ^ 2 + Polynomial.X)
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 +
        Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c))),
    (2 : F) = 0 ∧ (¬ ∃ z : F, z ^ 2 + z = 1) ∧ c ≠ 0 ∧
    Nonempty (K ≃+ Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing
      (Polynomial.X ^ 2 + Polynomial.X)
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 +
        Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c))))) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
    (W : WeierstrassCurve F) (_ : W.IsElliptic)
    (_ : Fintype W.toAffine.Point) (_ : DecidableEq W.toAffine.Point),
    9 ≤ Fintype.card F ∧
    Nonempty (K ≃+ WeierstrassCurve.Affine.GenJacTwo W.toAffine)) ∨
  (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
    (W : WeierstrassCurve F) (_ : W.IsElliptic)
    (_ : Fintype W.toAffine.Point) (_ : DecidableEq W.toAffine.Point),
    9 ≤ Fintype.card F ∧ (Fintype.card W.toAffine.Point : F) ≠ 0 ∧
    Nonempty (K ≃+ W.toAffine.Point × F))

/-- Every group in `IsQuarterCore` satisfies `AbelianStatementWith (1 / 4)`. -/
theorem abelianStatementWith_quarter_of_isQuarterCore (K : Type) [AddCommGroup K] [Fintype K]
    (hK : IsQuarterCore K) : AbelianStatementWith (1 / 4) K := by
  classical
  rcases hK with ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩ |
    ⟨F, _, _, _, c, _, h2, h5, hcop, hc, ⟨e⟩⟩ |
    ⟨F, _, _, _, a, b, _, h2, hm1, hb, hdisc, ⟨e⟩⟩ |
    ⟨F, _, _, _, c, _, h2, hcop, ⟨e⟩⟩ |
    ⟨F, _, _, _, a, c, _, h2, hodd, hc, ⟨e⟩⟩ |
    ⟨F, _, _, _, W, _, _, _, hq, ⟨e⟩⟩ |
    ⟨F, _, _, _, W, _, _, _, hq, hcard, ⟨e⟩⟩
  · obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_pi_zmod_eight_prod_two m hm
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    have hc : Fintype.card K = (4 ^ m) ^ 2 := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, ZMod.card, Fintype.card_fin, ← mul_pow]
      rw [show (8 * 2 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [card_image_of_injective _ e.symm.injective, hc, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
    have h2le : 2 * 2 ^ m ≤ 4 ^ m := by
      have : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc 2 * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h2m
        _ = 4 ^ m := by rw [← mul_pow]; norm_num
    have h4 : 4 ^ m ≤ 4 * #S := by omega
    have h4' : ((4 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast h4
    push_cast at h4' ⊢; linarith
  · obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_pi_zmod_nine_prod_three m hm
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    have hc : Fintype.card K = (9 ^ m) ^ 2 := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod]
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
      rw [show (9 * (3 * 3) : ℕ) = 9 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [card_image_of_injective _ e.symm.injective, hc, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
    have h3le : 2 * 3 ^ m ≤ 9 ^ m := by
      have h3m : 2 ≤ 3 ^ m := by
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc 2 * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h3m
        _ = 9 ^ m := by rw [← mul_pow]; norm_num
    have h4 : 9 ^ m ≤ 4 * #S := by omega
    have h4' : ((9 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast h4
    push_cast at h4' ⊢; linarith
  · have : NeZero (3 ^ m - 1) := ⟨by
      have := one_lt_pow₀ (by norm_num : 1 < 3) hm.ne'; omega⟩
    obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_nine_three_prod_three_pred m hm
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    have hc : Fintype.card K ≤ (9 ^ m) ^ 2 := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod]
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc 9 ^ m * 3 ^ m * (3 ^ m - 1)
          ≤ 9 ^ m * 3 ^ m * 3 ^ m := by gcongr; exact Nat.sub_le _ _
        _ = (9 ^ m) ^ 2 := by
          rw [mul_assoc, ← mul_pow, show (3 * 3 : ℕ) = 9 by norm_num, ← sq]
    rw [card_image_of_injective _ e.symm.injective]
    have hsqrt : Real.sqrt (Fintype.card K : ℝ) ≤ ((9 ^ m : ℕ) : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hc⟩
    have h3le : 2 * 3 ^ m ≤ 9 ^ m := by
      have h3m : 2 ≤ 3 ^ m := by
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc 2 * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h3m
        _ = 9 ^ m := by rw [← mul_pow]; norm_num
    have h4 : 9 ^ m ≤ 4 * #S := by omega
    have h4' : ((9 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast h4
    linarith
  · let f : Polynomial F := Polynomial.X ^ 5 - Polynomial.C c
    have hf : f.natDegree = 5 := by
      have h1 : (Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
        simp
      rw [show f = Polynomial.X ^ 5 - Polynomial.C c from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hsqf : Squarefree f := SidonGenusTwo.HypRing.squarefree_X_pow_five_sub_C h5 hc
    have : IsDedekindDomain (SidonGenusTwo.HypRing f) :=
      SidonGenusTwo.HypRing.isDedekindDomain_of_squarefree h2 hf hsqf
    obtain ⟨S, hS, hScard⟩ :=
      SidonGenusTwo.HypRing.exists_isBabaiSosSidon_classGroup h2 hf hsqf
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rw [card_image_of_injective _ e.symm.injective, hScard]
    have hJ : Fintype.card K ≤ 4 * (Fintype.card F) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
      exact (SidonGenusTwo.HypRing.finite_and_natCard_classGroup_le h2 hf hsqf).2
    have hsqrt : Real.sqrt (Fintype.card K : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have : (Fintype.card K : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hJ
        linarith⟩
    have hcnt := SidonGenusTwo.HypRing.card_filter_isSquare_X_pow_five_sub_C h2 hcop c
    have hpts : (Fintype.card F : ℝ) ≤
        2 * ((haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
          #(univ.filter fun x : F => IsSquare (f.eval x)) : ℕ) : ℝ) := by
      have : Fintype.card F ≤ 2 * (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
          #(univ.filter fun x : F => IsSquare (f.eval x))) := by
        dsimp only [f]; omega
      exact_mod_cast this
    linarith
  · let f : Polynomial F :=
      Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X
    have hf : f.natDegree = 5 := by
      have hlt : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).natDegree <
          (Polynomial.X ^ 5 : Polynomial F).natDegree := by
        have h1 : (Polynomial.C a * Polynomial.X ^ 3 : Polynomial F).natDegree ≤ 3 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h2' : (Polynomial.C b * Polynomial.X : Polynomial F).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h3 : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).natDegree ≤ 3 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2'.trans (by decide)))
        simp only [Polynomial.natDegree_X_pow]; omega
      rw [show f = Polynomial.X ^ 5 + (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X)
        by dsimp [f]; ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_X_pow]
    have hsqf : Squarefree f := SidonGenusTwo.HypRing.squarefree_X_pow_five_add_odd h2 hb hdisc
    have hodd : ∀ x : F, f.eval (-x) = -f.eval x := fun x => by
      simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; ring
    have : IsDedekindDomain (SidonGenusTwo.HypRing f) :=
      SidonGenusTwo.HypRing.isDedekindDomain_of_squarefree h2 hf hsqf
    obtain ⟨S, hS, hScard⟩ :=
      SidonGenusTwo.HypRing.exists_isBabaiSosSidon_classGroup h2 hf hsqf
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rw [card_image_of_injective _ e.symm.injective, hScard]
    have hJ : Fintype.card K ≤ 4 * (Fintype.card F) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
      exact (SidonGenusTwo.HypRing.finite_and_natCard_classGroup_le h2 hf hsqf).2
    have hsqrt : Real.sqrt (Fintype.card K : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have : (Fintype.card K : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hJ
        linarith⟩
    have hcnt := SidonGenusTwo.HypRing.card_filter_isSquare_of_odd_of_not_isSquare_neg_one h2 hm1 hodd
    have hpts : (Fintype.card F : ℝ) ≤
        2 * ((haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
          #(univ.filter fun x : F => IsSquare (f.eval x)) : ℕ) : ℝ) := by
      have : Fintype.card F ≤ 2 * (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
          #(univ.filter fun x : F => IsSquare (f.eval x))) := by omega
      exact_mod_cast this
    linarith
  · let f : Polynomial F := Polynomial.X ^ 5 + Polynomial.C c
    have hf : f.natDegree = 5 := by
      have h1 : (Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
        simp
      rw [show f = Polynomial.X ^ 5 + Polynomial.C c from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have : IsDedekindDomain (SidonGenusTwoChar2.HypRing f) :=
      SidonGenusTwoChar2.HypRing.isDedekindDomain h2 hf
    obtain ⟨S, hS, hScard⟩ :=
      SidonGenusTwoChar2.HypRing.exists_isBabaiSosSidon_classGroup h2 hf
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rw [card_image_of_injective _ e.symm.injective, hScard]
    have hJ : Fintype.card K ≤ 4 * (Fintype.card F) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
      exact (SidonGenusTwoChar2.HypRing.finite_and_natCard_classGroup_le h2 hf).2
    have hsqrt : Real.sqrt (Fintype.card K : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have : (Fintype.card K : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hJ
        linarith⟩
    have hcnt := SidonGenusTwoChar2.HypRing.card_filter_artinSchreier_X_pow_five_add_C h2 hcop c
    have hpts : (Fintype.card F : ℝ) ≤
        2 * ((haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
          #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x) : ℕ) : ℝ) := by
      have : Fintype.card F ≤ 2 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
          #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)) := by
        dsimp only [f]; omega
      exact_mod_cast this
    linarith
  · let h : Polynomial F := Polynomial.X ^ 2 + Polynomial.X
    let f : Polynomial F := Polynomial.X ^ 5 + Polynomial.X ^ 3 +
      Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c
    have hh_ne : h ≠ 0 := fun h0 => by
      have := congrArg (fun p : Polynomial F => p.coeff 1) h0; simp [h] at this
    have hh : h.natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hf : f.natDegree = 5 := by
      have hlt : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) +
          Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
        have h1 : (Polynomial.X ^ 3 : Polynomial F).natDegree ≤ 4 := by simp
        have h2' : (Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) : Polynomial F).natDegree ≤ 4 :=
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
        have h3 : (Polynomial.C c : Polynomial F).natDegree ≤ 4 := by simp
        have h12 : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) :
            Polynomial F).natDegree ≤ 4 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2')
        have h123 : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) +
            Polynomial.C c : Polynomial F).natDegree ≤ 4 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le h12 h3)
        simp only [Polynomial.natDegree_X_pow]; omega
      rw [show f = Polynomial.X ^ 5 + (Polynomial.X ^ 3 +
          Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c)
        by dsimp [f]; ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_X_pow]
    have hsm := SidonGenusTwoChar2Gen.HypRing.isCoprime_ordinary_split h2 a c hc
    have : IsDedekindDomain (SidonGenusTwoChar2Gen.HypRing h f) :=
      SidonGenusTwoChar2Gen.HypRing.isDedekindDomain h2 hh_ne hh hf hsm
    obtain ⟨S, hS, hScard⟩ :=
      SidonGenusTwoChar2Gen.HypRing.exists_isBabaiSosSidon_classGroup h2 hh_ne hh hf hsm
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rw [card_image_of_injective _ e.symm.injective, hScard]
    have hJ : Fintype.card K ≤ 4 * (Fintype.card F) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
      exact (SidonGenusTwoChar2Gen.HypRing.finite_and_natCard_classGroup_le h2 hh_ne hh hf hsm).2
    have hsqrt : Real.sqrt (Fintype.card K : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have : (Fintype.card K : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hJ
        linarith⟩
    have hcnt := SidonGenusTwoChar2Gen.HypRing.card_filter_ordinary_split_eq h2 hodd a c
    have hpts : (Fintype.card F : ℝ) ≤
        2 * ((haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
          #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x) : ℕ) : ℝ) := by
      have : Fintype.card F ≤ 2 * (by
          letI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
          exact #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)) := by
        dsimp only [h, f] at hcnt ⊢; omega
      exact_mod_cast this
    linarith
  · obtain ⟨S, hS, hScard⟩ := abelianStatementWith_quarter_genJacTwo_of_nine_le hq W
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rwa [card_image_of_injective _ e.symm.injective, Fintype.card_congr e.toEquiv]
  · obtain ⟨S, hS, hScard⟩ := abelianStatementWith_quarter_point_prod_of_nine_le hq W hcard
    refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
    rwa [card_image_of_injective _ e.symm.injective, Fintype.card_congr e.toEquiv]

/-- Explicit core of `(3 / 25) √|K|`-Sidon groups (`(ℤ / 25) ^ m`, `m ≥ 1`). -/
def IsTwentyFiveCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (K ≃+ (Fin m → ZMod 25))

/-- Explicit core of `0.02 √|K|`-Sidon groups (`(ℤ / 25) ^ m × (ℤ / 5) ^ 3`, `m ≥ 1`). -/
def IsTwentyFiveProdCubeCore (K : Type) [AddCommGroup K] [Fintype K] : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (K ≃+ (Fin m → ZMod 25) × (Fin 3 → ZMod 5))

/-- **Minimal open region predicate:** finite abelian groups not covered by the elementary
thresholds, bounded rank, prime exponent, or a bounded-index subquotient in any `1`-Sidon
(index `≤ 10000`), `(1/2)`-Sidon (index `≤ 2500`), `(1/3)`-Sidon (index `≤ 1111`),
`(1/4)`-Sidon (index `≤ 625`), `(3/25)`-Sidon (index `≤ 144`), or `0.02`-Sidon (index `≤ 4`)
family. -/
def IsMinimalOpen (G : Type) [AddCommGroup G] [Fintype G] : Prop :=
  562500000000 < Fintype.card G ∧
  1250 * AddMonoid.exponent G < Fintype.card G ∧
  (∀ k ≤ 11, ∀ m : Fin k → ℕ, IsEmpty (G ≃+ ((i : Fin k) → ZMod (m i)))) ∧
  (∀ p, p.Prime → p ≤ 10000 → ¬ ∀ x : G, p • x = 0) ∧
  ¬ HasSubquotientIn 10000 (fun K _ _ => AbelianStatementWith 1 K) G ∧
  ¬ HasSubquotientIn 2500 (fun K _ _ => AbelianStatementWith (1 / 2) K) G ∧
  ¬ HasSubquotientIn 1111 (fun K _ _ => AbelianStatementWith (1 / 3) K) G ∧
  ¬ HasSubquotientIn 625 (fun K _ _ => AbelianStatementWith (1 / 4) K) G ∧
  ¬ HasSubquotientIn 144 (fun K _ _ => AbelianStatementWith (3 / 25) K) G ∧
  ¬ HasSubquotientIn 4 (fun K _ _ => AbelianStatementWith 0.02 K) G

/-- Any group `G` in `IsMinimalOpen` in particular has no subquotient of index `≤ 10000` in
`IsExactCore` (`F × F`, `(ℤ/4)^m`), no subquotient of index `≤ 2500` in `IsHalfCore`
(`(ℤ/9)^m`, `ℤ/(p^m - 1) × (ℤ/p)^m`), no subquotient of index `≤ 1111` in `IsThirdCore`
(`ℤ/(p^m + 1) × (ℤ/p)^m`), no subquotient of index `≤ 625` in `IsQuarterCore`
(`(ℤ/8)^m × (ℤ/2)^m`, `(ℤ/9)^m × (ℤ/3)^(2m)`, `(ℤ/9)^m × (ℤ/3)^m × ℤ/(3^m - 1)`, the four
unconditional genus-2 Jacobian families, and `GenJacTwo W` / `W.Point × F` for `|F| ≥ 9`),
no subquotient of index `≤ 144` in `IsTwentyFiveCore` (`(ℤ/25)^m`, `m ≥ 1`), and no subquotient
of index `≤ 4` in `IsTwentyFiveProdCubeCore` (`(ℤ/25)^m × (ℤ/5)^3`, `m ≥ 1`). -/
theorem IsMinimalOpen.not_hasSubquotientIn_cores {G : Type} [AddCommGroup G] [Fintype G]
    (hG : IsMinimalOpen G) :
    ¬ HasSubquotientIn 10000 IsExactCore G ∧
    ¬ HasSubquotientIn 2500 IsHalfCore G ∧
    ¬ HasSubquotientIn 1111 IsThirdCore G ∧
    ¬ HasSubquotientIn 625 IsQuarterCore G ∧
    ¬ HasSubquotientIn 144 IsTwentyFiveCore G ∧
    ¬ HasSubquotientIn 4 IsTwentyFiveProdCubeCore G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨H, K, _, _, f, hf, hKC, hidx⟩
    exact hG.2.2.2.2.1 ⟨H, K, _, _, f, hf, abelianStatementWith_one_of_isExactCore K hKC, hidx⟩
  · rintro ⟨H, K, _, _, f, hf, hKC, hidx⟩
    exact hG.2.2.2.2.2.1 ⟨H, K, _, _, f, hf, abelianStatementWith_half_of_isHalfCore K hKC, hidx⟩
  · rintro ⟨H, K, _, _, f, hf, hKC, hidx⟩
    exact hG.2.2.2.2.2.2.1 ⟨H, K, _, _, f, hf, abelianStatementWith_third_of_isThirdCore K hKC, hidx⟩
  · rintro ⟨H, K, _, _, f, hf, hKC, hidx⟩
    exact hG.2.2.2.2.2.2.2.1 ⟨H, K, _, _, f, hf, abelianStatementWith_quarter_of_isQuarterCore K hKC, hidx⟩
  · rintro ⟨H, K, _, _, f, hf, ⟨m, hm, ⟨e⟩⟩, hidx⟩
    exact hG.2.2.2.2.2.2.2.2.1 ⟨H, K, _, _, f, hf,
      abelianStatementWith_three_twentyfifths_of_addEquiv_pi_zmod_twentyfive hm e, hidx⟩
  · rintro ⟨H, K, _, _, f, hf, ⟨m, hm, ⟨e⟩⟩, hidx⟩
    have hK : AbelianStatementWith 0.02 K := by
      classical
      obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_five_cube m hm
      refine ⟨S.image e.symm, hS.image_of_injective e.symm e.symm.injective, ?_⟩
      rw [card_image_of_injective _ e.symm.injective]
      have hc : Fintype.card K = (5 ^ m) ^ 2 * 125 := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          show (25 : ℕ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
        norm_num
      rw [hc]
      have hcard_r : (31 : ℝ) * (5 : ℝ) ^ m ≤ (125 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
      have hsq : (0.02 * Real.sqrt ((((5 ^ m) ^ 2 * 125 : ℕ) : ℝ))) ^ 2 ≤ (#S : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 5 by norm_num) m]
      exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
    exact hG.2.2.2.2.2.2.2.2.2 ⟨H, K, _, _, f, hf, hK, hidx⟩

/-- **Formal reduction of Green's Problem 31 (abelian variant):**
if every `G : Type` satisfying `IsMinimalOpen G` satisfies `GreenSidon.AbelianStatement G`, then
**every** finite abelian group `G : Type` satisfies `GreenSidon.AbelianStatement G`. -/
theorem green31_reduces_to_minimal_open
    (hopen : ∀ (G : Type) [AddCommGroup G] [Fintype G],
      IsMinimalOpen G → GreenSidon.AbelianStatement G) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], GreenSidon.AbelianStatement G := by
  intro G _ _
  by_cases h1 : Fintype.card G ≤ 562500000000
  · exact GreenSidon.abelianStatement_of_card_le h1
  by_cases h2 : Fintype.card G ≤ 1250 * AddMonoid.exponent G
  · exact GreenSidon.abelianStatement_of_card_le_exponent h2
  by_cases h3 : ∃ k ≤ 11, ∃ m : Fin k → ℕ, Nonempty (G ≃+ ((i : Fin k) → ZMod (m i)))
  · obtain ⟨k, hk, m, ⟨e⟩⟩ := h3
    exact GreenSidon.abelianStatement_of_addEquiv_pi_zmod hk m e
  by_cases h4 : ∃ p, p.Prime ∧ p ≤ 10000 ∧ ∀ x : G, p • x = 0
  · obtain ⟨p, hp, hp', hG⟩ := h4
    exact GreenSidon.abelianStatement_of_prime_nsmul hp hp' hG
  by_cases h5 : HasSubquotientIn 10000 (fun K _ _ => AbelianStatementWith 1 K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h5
    have hG := abelianStatementWith_of_subquotient (B := 10000) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hsq : (1 : ℝ) / Real.sqrt 10000 = 0.01 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsq] at hG
    exact abelianStatementWith_iff_green.1 hG
  by_cases h6 : HasSubquotientIn 2500 (fun K _ _ => AbelianStatementWith (1 / 2) K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h6
    have hG := abelianStatementWith_of_subquotient (B := 2500) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hsq : (1 / 2 : ℝ) / Real.sqrt 2500 = 0.01 := by
      rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsq] at hG
    exact abelianStatementWith_iff_green.1 hG
  by_cases h7 : HasSubquotientIn 1111 (fun K _ _ => AbelianStatementWith (1 / 3) K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h7
    have hG := abelianStatementWith_of_subquotient (B := 1111) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hle : (0.01 : ℝ) ≤ (1 / 3 : ℝ) / Real.sqrt 1111 := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have hsq : (0.01 * Real.sqrt 1111) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1111 : ℝ)]
    exact abelianStatementWith_iff_green.1 (hG.mono hle)
  by_cases h8 : HasSubquotientIn 625 (fun K _ _ => AbelianStatementWith (1 / 4) K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h8
    have hG := abelianStatementWith_of_subquotient (B := 625) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hsq : (1 / 4 : ℝ) / Real.sqrt 625 = 0.01 := by
      rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsq] at hG
    exact abelianStatementWith_iff_green.1 hG
  by_cases h9 : HasSubquotientIn 144 (fun K _ _ => AbelianStatementWith (3 / 25) K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h9
    have hG := abelianStatementWith_of_subquotient (B := 144) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hsq : (3 / 25 : ℝ) / Real.sqrt 144 = 0.01 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsq] at hG
    exact abelianStatementWith_iff_green.1 hG
  by_cases h10 : HasSubquotientIn 4 (fun K _ _ => AbelianStatementWith 0.02 K) G
  · obtain ⟨H, K, _, _, f, hf, hK, hidx⟩ := h10
    have hG := abelianStatementWith_of_subquotient (B := 4) (by norm_num) (by norm_num)
      H f hf hK hidx
    have hsq : (0.02 : ℝ) / Real.sqrt 4 = 0.01 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsq] at hG
    exact abelianStatementWith_iff_green.1 hG
  refine hopen G ⟨by omega, by omega, ?_, ?_, h5, h6, h7, h8, h9, h10⟩
  · intro k hk m; exact ⟨fun e => h3 ⟨k, hk, m, ⟨e⟩⟩⟩
  · intro p hp hp' hG; exact h4 ⟨p, hp, hp', hG⟩

end ConcreteReduction

end SidonReduction
