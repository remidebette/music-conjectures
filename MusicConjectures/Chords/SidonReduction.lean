module

public import MusicConjectures.Chords.GreenSidon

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

end FiberPacking

end SidonReduction
