module

public import KnownResults.GroupTheory.SpecificGroups.ChevalleyTypeBCRoots
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Elementary

/-!
# The Chevalley groups of types `B_n` and `C_n` in characteristic 2

Over a field `K` of characteristic 2, `X_α(u) ↦ X_{α*}(u ^ m)` is a homomorphism from the group of
Steinberg's presentation of type `B_n` to the one of type `C_n` (`typeBToC`). Here `α*` is the root
of type `C_n` that is `α` if `α` is long and `2 α` if `α` is short, and `m = 1` in the first case,
`m = 2` in the second (`ChevalleyTypeBCRoots.lean`). If each element of `K` is a square, for example
if `K` is finite, the homomorphism is surjective (`typeBToC_surjective`).

This is the special isogeny of R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
Series 66, 2016, Chapter 10, Theorem 28. *Proof.* Steinberg's relations of type `B_n` are taken to
relations of type `C_n`. With norms 1 and 2 for the short and long roots of type `B_n`, the norms
of `α`, `β` and their scalar product say which sums are roots. The structure constants are `±1` and
`±2`, so 1 and 0 in `K`.
-/

@[expose] public section

open Multiplicative Set
open scoped commutatorElement

namespace TauCeti.DynkinType

section StructureConstant

variable {t : DynkinType} {ht : t.Valid}

/-- If `α + β` is a root and `β - α` is not, then `N_{α,β} = ±1`. -/
theorem structureConstant_eq_one_or_neg_one {α β γ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (h : (t.simplyConnectedRootDatum ht).root β - (t.simplyConnectedRootDatum ht).root α ∉
      range (t.simplyConnectedRootDatum ht).root) :
    t.structureConstant ht α β = 1 ∨ t.structureConstant ht α β = -1 := by
  have h1 := RootPairing.chainBotCoeff_eq_zero_iff.2 (.inr h)
  simpa [h1] using structureConstant_eq_natCast_or_eq_neg_natCast ⟨γ, hγ⟩

/-- If `β - α` and `α + β` are roots and `β - 2 α` is not, then `N_{α,β} = ±2`. -/
theorem structureConstant_eq_two_or_neg_two {α β γ δ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root β - (t.simplyConnectedRootDatum ht).root α)
    (h : (t.simplyConnectedRootDatum ht).root δ - (t.simplyConnectedRootDatum ht).root α ∉
      range (t.simplyConnectedRootDatum ht).root) :
    t.structureConstant ht α β = 2 ∨ t.structureConstant ht α β = -2 :=
  structureConstant_eq_two_or_neg_two_of_root_eq_add_of_root_eq_add_of_chainBotCoeff_eq_zero
    (β := δ) (by rw [hδ]; abel) hγ (RootPairing.chainBotCoeff_eq_zero_iff.2 (.inr h))

end StructureConstant

namespace TypeBC

variable {n : ℕ}

theorem norm_comb (p q : ℤ) (x y : Fin n → ℤ) :
    (p • x + q • y) ⬝ᵥ (p • x + q • y) =
      p ^ 2 * (x ⬝ᵥ x) + 2 * p * q * (x ⬝ᵥ y) + q ^ 2 * (y ⬝ᵥ y) := by
  rw [dotProduct_self_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The roots of type `B_n`. -/
theorem mem_range_B {hB : (B n).Valid} {x : Fin n → ℤ} :
    toB n x ∈ range ((B n).simplyConnectedRootDatum hB).root ↔ x ⬝ᵥ x = 1 ∨ x ⬝ᵥ x = 2 := by
  rw [simplyConnectedRootDatum_B]; exact mem_range_root_B_iff

/-- The roots of type `C_n`. -/
theorem mem_range_C {hC : (C n).Valid} {y : Fin n → ℤ} :
    toC n y ∈ range ((C n).simplyConnectedRootDatum hC).root ↔
      y ⬝ᵥ y = 2 ∨ ∃ x, x ⬝ᵥ x = 1 ∧ y = (2 : ℤ) • x := by
  rw [simplyConnectedRootDatum_C]; exact mem_range_root_C_iff

theorem notMem_range_C {hC : (C n).Valid} {y : Fin n → ℤ} (h2 : y ⬝ᵥ y ≠ 2) (h4 : y ⬝ᵥ y ≠ 4) :
    toC n y ∉ range ((C n).simplyConnectedRootDatum hC).root := by
  rw [mem_range_C]
  rintro (h | ⟨x, h, rfl⟩)
  · exact h2 h
  · rw [smul_dotProduct, dotProduct_smul, h] at h4
    simp at h4

/-- The root `α` of type `B_n` as a vector of norm 1 or 2. -/
noncomputable def vec (α : Fin (B n).numRoots) : Fin n → ℤ :=
  (exists_root_B_eq (n := n) α).choose

theorem root_B (hB : (B n).Valid) (α : Fin (B n).numRoots) :
    ((B n).simplyConnectedRootDatum hB).root α = toB n (vec α) := by
  rw [simplyConnectedRootDatum_B]; exact (exists_root_B_eq (n := n) α).choose_spec

theorem norm_vec (hB : (B n).Valid) (α : Fin (B n).numRoots) :
    vec α ⬝ᵥ vec α = 1 ∨ vec α ⬝ᵥ vec α = 2 :=
  mem_range_B.1 ⟨α, root_B hB α⟩

/-- 2 for the short roots of type `B_n`, 1 for the long roots. -/
noncomputable def mult (α : Fin (B n).numRoots) : ℕ := if vec α ⬝ᵥ vec α = 1 then 2 else 1

theorem mult_of_one {α : Fin (B n).numRoots} (h : vec α ⬝ᵥ vec α = 1) : mult α = 2 := by
  simp [mult, h]

theorem mult_of_two {α : Fin (B n).numRoots} (h : vec α ⬝ᵥ vec α = 2) : mult α = 1 := by
  simp [mult, h]

theorem exists_star (hB : (B n).Valid) (hC : (C n).Valid) (α : Fin (B n).numRoots) :
    ∃ β, ((C n).simplyConnectedRootDatum hC).root β = toC n ((mult α : ℤ) • vec α) := by
  refine mem_range_C.2 ?_
  rcases norm_vec hB α with h | h
  · exact .inr ⟨_, h, by rw [mult_of_one h]; rfl⟩
  · exact .inl (by rw [mult_of_two h]; simpa using h)

/-- The root of type `C_n` that is `α` for `α` long and `2 α` for `α` short. -/
noncomputable def star (hB : (B n).Valid) (hC : (C n).Valid) (α : Fin (B n).numRoots) :
    Fin (C n).numRoots := (exists_star hB hC α).choose

theorem root_star (hB : (B n).Valid) (hC : (C n).Valid) (α : Fin (B n).numRoots) :
    ((C n).simplyConnectedRootDatum hC).root (star hB hC α) = toC n ((mult α : ℤ) • vec α) :=
  (exists_star hB hC α).choose_spec

theorem star_surjective (hB : (B n).Valid) (hC : (C n).Valid) :
    Function.Surjective (star hB hC) := by
  intro β
  obtain ⟨y, hy⟩ := (TypeC.classicalWeightEquiv n).symm.surjective
    (((C n).simplyConnectedRootDatum hC).root β)
  have hy : ((C n).simplyConnectedRootDatum hC).root β = toC n y := hy.symm
  have key : ∀ x : Fin n → ℤ, (x ⬝ᵥ x = 1 ∧ y = (2 : ℤ) • x) ∨ (x ⬝ᵥ x = 2 ∧ y = x) →
      ∃ α, star hB hC α = β := by
    intro x hx
    obtain ⟨α, hα⟩ := (mem_range_B (hB := hB) (x := x)).2 (by tauto)
    have h1 : vec α = x := toB_injective ((root_B hB α).symm.trans hα)
    refine ⟨α, ((C n).simplyConnectedRootDatum hC).root.injective ?_⟩
    rw [root_star, hy, h1]
    rcases hx with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [mult_of_one (h1 ▸ h)]; rfl
    · rw [mult_of_two (h1 ▸ h)]; simp
  rcases mem_range_C.1 ⟨β, hy⟩ with h | ⟨x, h, h'⟩
  · exact key y (.inr ⟨h, rfl⟩)
  · exact key x (.inl ⟨h, h'⟩)

theorem smul_add_smul_B (hB : (B n).Valid) (p q : ℤ) (α β : Fin (B n).numRoots) :
    p • ((B n).simplyConnectedRootDatum hB).root α +
      q • ((B n).simplyConnectedRootDatum hB).root β = toB n (p • vec α + q • vec β) := by
  rw [root_B, root_B]
  exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

theorem smul_add_smul_C {hC : (C n).Valid} (p q : ℤ) {α β : Fin (C n).numRoots}
    {x y : Fin n → ℤ} (hα : ((C n).simplyConnectedRootDatum hC).root α = toC n x)
    (hβ : ((C n).simplyConnectedRootDatum hC).root β = toC n y) :
    p • ((C n).simplyConnectedRootDatum hC).root α +
      q • ((C n).simplyConnectedRootDatum hC).root β = toC n (p • x + q • y) := by
  rw [hα, hβ]
  exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

theorem vec_eq (hB : (B n).Valid) (p q : ℤ) {α β γ : Fin (B n).numRoots}
    (h : ((B n).simplyConnectedRootDatum hB).root γ =
      p • ((B n).simplyConnectedRootDatum hB).root α +
        q • ((B n).simplyConnectedRootDatum hB).root β) :
    vec γ = p • vec α + q • vec β :=
  toB_injective ((root_B hB γ).symm.trans (h.trans (smul_add_smul_B hB p q α β)))

theorem mem_range_B_comb (hB : (B n).Valid) (p q : ℤ) (α β : Fin (B n).numRoots) :
    p • ((B n).simplyConnectedRootDatum hB).root α +
        q • ((B n).simplyConnectedRootDatum hB).root β ∈
        range ((B n).simplyConnectedRootDatum hB).root ↔
      p ^ 2 * (vec α ⬝ᵥ vec α) + 2 * p * q * (vec α ⬝ᵥ vec β) + q ^ 2 * (vec β ⬝ᵥ vec β) = 1 ∨
      p ^ 2 * (vec α ⬝ᵥ vec α) + 2 * p * q * (vec α ⬝ᵥ vec β) + q ^ 2 * (vec β ⬝ᵥ vec β) = 2 := by
  rw [smul_add_smul_B, ← norm_comb]
  exact mem_range_B

theorem notMem_range_C_comb {hC : (C n).Valid} (p q : ℤ) {α β : Fin (C n).numRoots}
    {x y : Fin n → ℤ} (hα : ((C n).simplyConnectedRootDatum hC).root α = toC n x)
    (hβ : ((C n).simplyConnectedRootDatum hC).root β = toC n y)
    (h2 : p ^ 2 * (x ⬝ᵥ x) + 2 * p * q * (x ⬝ᵥ y) + q ^ 2 * (y ⬝ᵥ y) ≠ 2)
    (h4 : p ^ 2 * (x ⬝ᵥ x) + 2 * p * q * (x ⬝ᵥ y) + q ^ 2 * (y ⬝ᵥ y) ≠ 4) :
    p • ((C n).simplyConnectedRootDatum hC).root α +
      q • ((C n).simplyConnectedRootDatum hC).root β ∉
        range ((C n).simplyConnectedRootDatum hC).root := by
  rw [smul_add_smul_C p q hα hβ]
  exact notMem_range_C (by rwa [norm_comb]) (by rwa [norm_comb])

theorem vec_neg (hB : (B n).Valid) (γ : Fin (B n).numRoots) :
    vec (((B n).simplyConnectedRootDatum hB).reflectionPerm γ γ) = -vec γ := by
  refine toB_injective ((root_B hB _).symm.trans ?_)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, root_B]
  exact (map_neg _ _).symm

theorem mult_neg (hB : (B n).Valid) (γ : Fin (B n).numRoots) :
    mult (((B n).simplyConnectedRootDatum hB).reflectionPerm γ γ) = mult γ := by
  rw [mult, vec_neg, neg_dotProduct_neg, mult]

theorem star_neg (hB : (B n).Valid) (hC : (C n).Valid) (γ : Fin (B n).numRoots) :
    star hB hC (((B n).simplyConnectedRootDatum hB).reflectionPerm γ γ) =
      ((C n).simplyConnectedRootDatum hC).reflectionPerm (star hB hC γ) (star hB hC γ) := by
  refine ((C n).simplyConnectedRootDatum hC).root.injective ?_
  rw [root_star, mult_neg, vec_neg, smul_neg, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, root_star]
  exact map_neg _ _

/-! ### The relations -/

section Relations

variable (hB : (B n).Valid) (hC : (C n).Valid) {K : Type*} [Field K] [CharP K 2]

/-- The element of the group of type `C_n` for the generator `X_α(u)` of the group of type
`B_n`. -/
noncomputable def toCGen (α : Fin (B n).numRoots) (u : K) :
    PresentedGroup ((C n).steinbergRelators hC K) :=
  (C n).steinbergRootSubgroup hC K (star hB hC α) (ofAdd (u ^ mult α))

theorem mult_eq (α : Fin (B n).numRoots) : mult α = 1 ∨ mult α = 2 := by
  unfold mult; split_ifs <;> simp

theorem toCGen_add (α : Fin (B n).numRoots) (u v : K) :
    toCGen hB hC α (u + v) = toCGen hB hC α u * toCGen hB hC α v := by
  rw [toCGen, toCGen, toCGen, ← map_mul, ← ofAdd_add]
  congr 2
  rcases mult_eq α with h | h <;> rw [h]
  · simp
  · exact add_pow_char u v 2

omit [CharP K 2] in
theorem toCGen_zero (α : Fin (B n).numRoots) : toCGen hB hC α (0 : K) = 1 := by
  have : mult α ≠ 0 := by rcases mult_eq α with h | h <;> rw [h] <;> decide
  rw [toCGen, zero_pow this, ofAdd_zero, map_one]

omit [CharP K 2] in
theorem lift_steinbergWeylWord [CharP K 2] (γ : Fin (B n).numRoots) (s : Kˣ) :
    FreeGroup.lift (fun p : Fin (B n).numRoots × K => toCGen hB hC p.1 p.2)
        (steinbergWeylWord hB γ s) =
      (C n).steinbergWeylElement hC K (star hB hC γ) (s ^ mult γ) := by
  rw [steinbergWeylWord_def, steinbergWeylElement_eq]
  simp only [map_mul, FreeGroup.lift_apply_of, toCGen, mult_neg, star_neg]
  simp [CharTwo.neg_eq]

/-- A structure constant `±1` is 1 in characteristic 2. -/
private theorem cast_eq_one {z : ℤ} (h : z = 1 ∨ z = -1) : (z : K) = 1 := by
  rcases h with rfl | rfl <;> simp [CharTwo.neg_eq]

private theorem cast_eq_zero {z : ℤ} (h : z = 2 ∨ z = -2) : (z : K) = 0 := by
  rcases h with rfl | rfl <;> simp [CharTwo.two_eq_zero]

omit [CharP K 2] in
/-- The two generators commute if no root of type `C_n` is the sum of the two roots. -/
theorem commute_toCGen {α β : Fin (B n).numRoots} {a b c : ℤ}
    (ha : (mult α : ℤ) ^ 2 * (vec α ⬝ᵥ vec α) = a) (hb : (mult β : ℤ) ^ 2 * (vec β ⬝ᵥ vec β) = b)
    (hc : (mult α : ℤ) * mult β * (vec α ⬝ᵥ vec β) = c)
    (h2 : a + 2 * c + b ≠ 2) (h4 : a + 2 * c + b ≠ 4) (h0 : a + 2 * c + b ≠ 0) (u v : K) :
    ⁅toCGen hB hC α u, toCGen hB hC β v⁆ = 1 := by
  have h := norm_comb (mult α) (mult β) (vec α) (vec β)
  have h' : (mult α : ℤ) ^ 2 * (vec α ⬝ᵥ vec α) + 2 * mult α * mult β * (vec α ⬝ᵥ vec β) +
      (mult β : ℤ) ^ 2 * (vec β ⬝ᵥ vec β) = a + 2 * c + b := by rw [← ha, ← hb, ← hc]; ring
  rw [h'] at h
  have e : ((C n).simplyConnectedRootDatum hC).root (star hB hC α) +
      ((C n).simplyConnectedRootDatum hC).root (star hB hC β) =
        toC n ((mult α : ℤ) • vec α + (mult β : ℤ) • vec β) := by
    rw [root_star, root_star]
    exact (map_add _ _ _).symm
  refine commutatorElement_eq_one_of_root_add_notMem_range ?_ ?_ _ _ <;> rw [e]
  · exact notMem_range_C (h ▸ h2) (h ▸ h4)
  · intro h1
    rw [toC_injective (h1.trans (map_zero _).symm)] at h
    exact h0 (by simpa using h.symm)

private theorem cast_half {z w : ℤ} (hz : z = 1 ∨ z = -1) (hw : w = 2 ∨ w = -2) :
    ((z * w / 2 : ℤ) : K) = 1 := by
  refine cast_eq_one ?_
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> decide

private theorem smul_eq₁₁ {M : Type*} [AddCommGroup M] (x y : M) :
    x + y = (1 : ℤ) • x + (1 : ℤ) • y := by module

private theorem smul_eq₂₁ {M : Type*} [AddCommGroup M] (x y : M) :
    2 • x + y = (2 : ℤ) • x + (1 : ℤ) • y := by module

private theorem smul_eq₁₂ {M : Type*} [AddCommGroup M] (x y : M) :
    x + 2 • y = (1 : ℤ) • x + (2 : ℤ) • y := by module

private theorem smul_eq₃₁ {M : Type*} [AddCommGroup M] (x y : M) :
    3 • x + y = (3 : ℤ) • x + (1 : ℤ) • y := by module

private theorem smul_eq₁₃ {M : Type*} [AddCommGroup M] (x y : M) :
    x + 3 • y = (1 : ℤ) • x + (3 : ℤ) • y := by module

private theorem smul_eq_sub {M : Type*} [AddCommGroup M] (x y : M) :
    y - x = (-1 : ℤ) • x + (1 : ℤ) • y := by module

private theorem dot_smul (p q : ℕ) (x y : Fin n → ℤ) :
    ((p : ℤ) • x) ⬝ᵥ ((q : ℤ) • y) = p * q * (x ⬝ᵥ y) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The relation with one factor. -/
private theorem commutator_add {α β γ : Fin (B n).numRoots}
    (hγ : ((B n).simplyConnectedRootDatum hB).root γ =
      ((B n).simplyConnectedRootDatum hB).root α + ((B n).simplyConnectedRootDatum hB).root β)
    (hα : 2 • ((B n).simplyConnectedRootDatum hB).root α +
      ((B n).simplyConnectedRootDatum hB).root β ∉
        range ((B n).simplyConnectedRootDatum hB).root)
    (hβ : ((B n).simplyConnectedRootDatum hB).root α +
      2 • ((B n).simplyConnectedRootDatum hB).root β ∉
        range ((B n).simplyConnectedRootDatum hB).root) (u v : K) :
    ⁅toCGen hB hC α u, toCGen hB hC β v⁆ =
      toCGen hB hC γ (((B n).structureConstant hB α β : K) * (u * v)) := by
  have hγ' := hγ
  rw [smul_eq₁₁] at hγ'
  have hv := vec_eq hB 1 1 hγ'
  have hn := norm_vec hB γ
  rw [hv, norm_comb] at hn
  rw [smul_eq₂₁, mem_range_B_comb] at hα
  rw [smul_eq₁₂, mem_range_B_comb] at hβ
  have ha := norm_vec hB α
  have hb := norm_vec hB β
  have key : (vec α ⬝ᵥ vec α = 1 ∧ vec β ⬝ᵥ vec β = 1 ∧ vec α ⬝ᵥ vec β = 0) ∨
      (vec α ⬝ᵥ vec α = 2 ∧ vec β ⬝ᵥ vec β = 2 ∧ vec α ⬝ᵥ vec β = -1) := by omega
  rcases key with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [commute_toCGen hB hC (a := 4) (b := 4) (c := 0) (by rw [mult_of_one ha, ha]; rfl)
      (by rw [mult_of_one hb, hb]; rfl) (by rw [hc]; simp) (by decide) (by decide) (by decide)]
    obtain ⟨δ, hδ⟩ : ((B n).simplyConnectedRootDatum hB).root β -
        ((B n).simplyConnectedRootDatum hB).root α ∈
          range ((B n).simplyConnectedRootDatum hB).root := by
      rw [smul_eq_sub, mem_range_B_comb, ha, hb, hc]; decide
    rw [cast_eq_zero (structureConstant_eq_two_or_neg_two hγ hδ ?_), zero_mul, toCGen_zero]
    rw [hδ, show ∀ x y : Fin (B n).rank → ℤ, y - x - x = (-2 : ℤ) • x + (1 : ℤ) • y by
      intro x y; module, mem_range_B_comb, ha, hb, hc]
    decide
  · have h1 : ((B n).simplyConnectedRootDatum hB).root β -
        ((B n).simplyConnectedRootDatum hB).root α ∉
          range ((B n).simplyConnectedRootDatum hB).root := by
      rw [smul_eq_sub, mem_range_B_comb, ha, hb, hc]; decide
    rw [cast_eq_one (structureConstant_eq_one_or_neg_one hγ h1), one_mul]
    have hg : vec γ ⬝ᵥ vec γ = 2 := by rw [hv, norm_comb, ha, hb, hc]; rfl
    have hsα := root_star hB hC α
    have hsβ := root_star hB hC β
    have hsγ := root_star hB hC γ
    have hsum : ((C n).simplyConnectedRootDatum hC).root (star hB hC γ) =
        ((C n).simplyConnectedRootDatum hC).root (star hB hC α) +
          ((C n).simplyConnectedRootDatum hC).root (star hB hC β) := by
      rw [smul_eq₁₁, smul_add_smul_C 1 1 hsα hsβ, hsγ, mult_of_two ha, mult_of_two hb,
        mult_of_two hg, hv]
      simp
    have hxx : ((mult α : ℤ) • vec α) ⬝ᵥ ((mult α : ℤ) • vec α) = 2 := by
      rw [dot_smul, mult_of_two ha, ha]; rfl
    have hyy : ((mult β : ℤ) • vec β) ⬝ᵥ ((mult β : ℤ) • vec β) = 2 := by
      rw [dot_smul, mult_of_two hb, hb]; rfl
    have hxy : ((mult α : ℤ) • vec α) ⬝ᵥ ((mult β : ℤ) • vec β) = -1 := by
      rw [dot_smul, mult_of_two ha, mult_of_two hb, hc]; rfl
    have h := commutatorElement_eq_of_isSteinbergRelator (.commutator_add hsum
      (by rw [smul_eq₂₁]
          exact notMem_range_C_comb 2 1 hsα hsβ (by rw [hxx, hyy, hxy]; decide)
            (by rw [hxx, hyy, hxy]; decide))
      (by rw [smul_eq₁₂]
          exact notMem_range_C_comb 1 2 hsα hsβ (by rw [hxx, hyy, hxy]; decide)
            (by rw [hxx, hyy, hxy]; decide)) (u ^ mult α) (v ^ mult β))
    rw [cast_eq_one (structureConstant_eq_one_or_neg_one hsum (by
      rw [smul_eq_sub]
      exact notMem_range_C_comb _ _ hsα hsβ (by rw [hxx, hyy, hxy]; decide)
        (by rw [hxx, hyy, hxy]; decide))), one_mul] at h
    refine h.trans ?_
    rw [toCGen, steinbergRootSubgroup_ofAdd, mult_of_two ha, mult_of_two hb, mult_of_two hg]
    simp only [pow_one]

/-- The relation with two factors, for `α` short and `β` long. -/
private theorem commutator_two_nsmul_add {α β γ δ : Fin (B n).numRoots}
    (hγ : ((B n).simplyConnectedRootDatum hB).root γ = ((B n).simplyConnectedRootDatum hB).root α +
      ((B n).simplyConnectedRootDatum hB).root β) (hδ : ((B n).simplyConnectedRootDatum hB).root δ =
      2 • ((B n).simplyConnectedRootDatum hB).root α +
      ((B n).simplyConnectedRootDatum hB).root β) (u v : K) :
    ⁅toCGen hB hC α u, toCGen hB hC β v⁆ =
      toCGen hB hC γ (((B n).structureConstant hB α β : K) * (u * v)) *
        toCGen hB hC δ (((((B n).structureConstant hB α β *
          (B n).structureConstant hB α γ / 2 : ℤ)) : K) * (u ^ 2 * v)) := by
  have hγ' := hγ
  rw [smul_eq₁₁] at hγ'
  have hvγ := vec_eq hB 1 1 hγ'
  have hδ' := hδ
  rw [smul_eq₂₁] at hδ'
  have hvδ := vec_eq hB 2 1 hδ'
  have hnγ := norm_vec hB γ
  rw [hvγ, norm_comb] at hnγ
  have hnδ := norm_vec hB δ
  rw [hvδ, norm_comb] at hnδ
  have ha := norm_vec hB α
  have hb := norm_vec hB β
  obtain ⟨ha, hb, hc⟩ : vec α ⬝ᵥ vec α = 1 ∧ vec β ⬝ᵥ vec β = 2 ∧ vec α ⬝ᵥ vec β = -1 := by omega
  have hg : vec γ ⬝ᵥ vec γ = 1 := by rw [hvγ, norm_comb, ha, hb, hc]; rfl
  have hd : vec δ ⬝ᵥ vec δ = 2 := by rw [hvδ, norm_comb, ha, hb, hc]; rfl
  have hgd : vec γ ⬝ᵥ vec δ = 1 := by
    rw [hvγ, hvδ]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_comm (vec β) (vec α), ha, hb, hc]
    decide
  have h1 : ((B n).simplyConnectedRootDatum hB).root β -
      ((B n).simplyConnectedRootDatum hB).root α ∉
      range ((B n).simplyConnectedRootDatum hB).root := by
    rw [smul_eq_sub, mem_range_B_comb, ha, hb, hc]; decide
  rw [cast_eq_one (structureConstant_eq_one_or_neg_one hγ h1), one_mul,
    cast_half (structureConstant_eq_one_or_neg_one hγ h1)
      (structureConstant_eq_two_or_neg_two (γ := δ) (δ := β) (by rw [hδ, hγ]; module)
        (by rw [hγ]; abel) h1), one_mul]
  have hsα := root_star hB hC α
  have hsβ := root_star hB hC β
  have hsγ := root_star hB hC γ
  have hsδ := root_star hB hC δ
  have hsum : ((C n).simplyConnectedRootDatum hC).root (star hB hC δ) =
      ((C n).simplyConnectedRootDatum hC).root (star hB hC α) +
      ((C n).simplyConnectedRootDatum hC).root (star hB hC β) := by
    rw [smul_eq₁₁, smul_add_smul_C 1 1 hsα hsβ, hsδ, mult_of_one ha, mult_of_two hb,
      mult_of_two hd, hvδ]
    simp
  have hsum' : ((C n).simplyConnectedRootDatum hC).root (star hB hC γ) =
      ((C n).simplyConnectedRootDatum hC).root (star hB hC α) +
      2 • ((C n).simplyConnectedRootDatum hC).root (star hB hC β) := by
    rw [smul_eq₁₂, smul_add_smul_C 1 2 hsα hsβ, hsγ, mult_of_one ha, mult_of_two hb,
      mult_of_one hg, hvγ]
    simp
  have hxx : ((mult α : ℤ) • vec α) ⬝ᵥ ((mult α : ℤ) • vec α) = 4 := by
    rw [dot_smul, mult_of_one ha, ha]; rfl
  have hyy : ((mult β : ℤ) • vec β) ⬝ᵥ ((mult β : ℤ) • vec β) = 2 := by
    rw [dot_smul, mult_of_two hb, hb]; rfl
  have hxy : ((mult α : ℤ) • vec α) ⬝ᵥ ((mult β : ℤ) • vec β) = -2 := by
    rw [dot_smul, mult_of_one ha, mult_of_two hb, hc]; rfl
  have hyx : ((mult β : ℤ) • vec β) ⬝ᵥ ((mult α : ℤ) • vec α) = -2 := by
    rw [dotProduct_comm, hxy]
  have h := commutatorElement_eq_of_isSteinbergRelator (.commutator_add_two_nsmul hsum hsum'
    (by rw [smul_eq₂₁]
        exact notMem_range_C_comb 2 1 hsα hsβ (by rw [hxx, hyy, hxy]; decide)
          (by rw [hxx, hyy, hxy]; decide))
    (by rw [smul_eq₁₃]
        exact notMem_range_C_comb 1 3 hsα hsβ (by rw [hxx, hyy, hxy]; decide)
          (by rw [hxx, hyy, hxy]; decide)) (u ^ mult α) (v ^ mult β))
  have h2 : ((C n).simplyConnectedRootDatum hC).root (star hB hC β) -
    ((C n).simplyConnectedRootDatum hC).root (star hB hC α) ∉ range ((C n).simplyConnectedRootDatum
    hC).root := by
    rw [smul_eq_sub]
    exact notMem_range_C_comb _ _ hsα hsβ (by rw [hxx, hyy, hxy]; decide)
      (by rw [hxx, hyy, hxy]; decide)
  have h3 : ((C n).simplyConnectedRootDatum hC).root (star hB hC α) -
    ((C n).simplyConnectedRootDatum hC).root (star hB hC β) ∉ range ((C n).simplyConnectedRootDatum
    hC).root := by
    rw [smul_eq_sub]
    exact notMem_range_C_comb _ _ hsβ hsα (by rw [hxx, hyy, hyx]; decide)
      (by rw [hxx, hyy, hyx]; decide)
  have hsum₂ := hsum.trans (add_comm _ _)
  rw [cast_eq_one (structureConstant_eq_one_or_neg_one hsum h2), one_mul, Int.cast_neg,
    cast_half (structureConstant_eq_one_or_neg_one hsum₂ h3)
      (structureConstant_eq_two_or_neg_two (γ := star hB hC γ) (δ := star hB hC α)
        (by rw [hsum', hsum]; module) (by rw [hsum]; abel) h3), CharTwo.neg_eq, one_mul] at h
  refine (h.trans ?_).trans (commutatorElement_eq_one_iff_mul_comm.1
    (commute_toCGen hB hC (α := γ) (β := δ) (a := 4) (b := 2) (c := 2)
      (by rw [mult_of_one hg, hg]; rfl) (by rw [mult_of_two hd, hd]; rfl)
      (by rw [mult_of_one hg, mult_of_two hd, hgd]; rfl) (by decide) (by decide) (by decide)
      (u * v) (u ^ 2 * v))).symm
  rw [toCGen, toCGen, steinbergRootSubgroup_ofAdd, steinbergRootSubgroup_ofAdd, ← map_mul,
    mult_of_one ha, mult_of_two hb, mult_of_one hg, mult_of_two hd]
  simp only [pow_one, mul_pow]

/-- The relation with two factors, for `α` long and `β` short. -/
private theorem commutator_add_two_nsmul {α β γ δ : Fin (B n).numRoots}
    (hγ : ((B n).simplyConnectedRootDatum hB).root γ = ((B n).simplyConnectedRootDatum hB).root α +
      ((B n).simplyConnectedRootDatum hB).root β) (hδ : ((B n).simplyConnectedRootDatum hB).root δ =
      ((B n).simplyConnectedRootDatum hB).root α +
      2 • ((B n).simplyConnectedRootDatum hB).root β) (u v : K) :
    ⁅toCGen hB hC α u, toCGen hB hC β v⁆ =
      toCGen hB hC γ (((B n).structureConstant hB α β : K) * (u * v)) *
        toCGen hB hC δ (((-((B n).structureConstant hB β α *
          (B n).structureConstant hB β γ / 2) : ℤ) : K) * (u * v ^ 2)) := by
  -- it is the inverse of the relation for `β`, `α`
  have h := commutator_two_nsmul_add hB hC (α := β) (β := α) (γ := γ) (δ := δ)
    (hγ.trans (add_comm _ _)) (hδ.trans (add_comm _ _)) v u
  have hinv (ε : Fin (B n).numRoots) (w : K) : (toCGen hB hC ε w)⁻¹ = toCGen hB hC ε w := by
    rw [inv_eq_iff_mul_eq_one, ← toCGen_add, CharTwo.add_self_eq_zero, toCGen_zero]
  have hcomm : ∀ w w' : K, toCGen hB hC δ w * toCGen hB hC γ w' =
      toCGen hB hC γ w' * toCGen hB hC δ w := by
    have hnγ := norm_vec hB γ
    have hnδ := norm_vec hB δ
    have hγ' := hγ
    rw [smul_eq₁₁] at hγ'
    have hvγ := vec_eq hB 1 1 hγ'
    have hδ' := hδ
    rw [smul_eq₁₂] at hδ'
    have hvδ := vec_eq hB 1 2 hδ'
    have ha := norm_vec hB α
    have hb := norm_vec hB β
    rw [hvγ, norm_comb] at hnγ
    rw [hvδ, norm_comb] at hnδ
    obtain ⟨ha, hb, hc⟩ : vec α ⬝ᵥ vec α = 2 ∧ vec β ⬝ᵥ vec β = 1 ∧ vec α ⬝ᵥ vec β = -1 := by
      omega
    have hg : vec γ ⬝ᵥ vec γ = 1 := by rw [hvγ, norm_comb, ha, hb, hc]; rfl
    have hd : vec δ ⬝ᵥ vec δ = 2 := by rw [hvδ, norm_comb, ha, hb, hc]; rfl
    have hgd : vec δ ⬝ᵥ vec γ = 1 := by
      rw [hvγ, hvδ]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_comm (vec β) (vec α), ha, hb, hc]
      decide
    exact fun w w' => commutatorElement_eq_one_iff_mul_comm.1
      (commute_toCGen hB hC (α := δ) (β := γ) (a := 2) (b := 4) (c := 2)
        (by rw [mult_of_two hd, hd]; rfl) (by rw [mult_of_one hg, hg]; rfl)
        (by rw [mult_of_one hg, mult_of_two hd, hgd]; rfl) (by decide) (by decide) (by decide) w w')
  rw [← commutatorElement_inv, h, mul_inv_rev, hinv, hinv, hcomm, structureConstant_skew α β]
  simp only [Int.cast_neg, CharTwo.neg_eq, mul_comm u v, mul_comm u (v ^ 2)]

/-- The generators for `α` and `β` commute if `α + β` is neither a root nor zero. -/
private theorem commutator_eq_one {α β : Fin (B n).numRoots} (h :
    ((B n).simplyConnectedRootDatum hB).root α +
    ((B n).simplyConnectedRootDatum hB).root β ∉ range ((B n).simplyConnectedRootDatum hB).root)
    (h0 : ((B n).simplyConnectedRootDatum hB).root α +
      ((B n).simplyConnectedRootDatum hB).root β ≠ 0) (u v : K) :
      ⁅toCGen hB hC α u, toCGen hB hC β v⁆ = 1 := by
  have h0' : (1 : ℤ) • vec α + (1 : ℤ) • vec β ≠ 0 := fun e => h0 <| by
    rw [smul_eq₁₁, smul_add_smul_B, e]; exact map_zero _
  have hpos := (dotProduct_self_nonneg _).lt_of_ne' fun e => h0' (eq_zero_of_dotProduct_self e)
  rw [norm_comb] at hpos
  rw [smul_eq₁₁, mem_range_B_comb] at h
  rcases norm_vec hB α with ha | ha <;> rcases norm_vec hB β with hb | hb
  · exact commute_toCGen hB hC (a := 4) (b := 4) (by rw [mult_of_one ha, ha]; rfl)
      (by rw [mult_of_one hb, hb]; rfl) (by rw [mult_of_one ha, mult_of_one hb])
      (by omega) (by omega) (by omega) u v
  · exact commute_toCGen hB hC (a := 4) (b := 2) (by rw [mult_of_one ha, ha]; rfl)
      (by rw [mult_of_two hb, hb]; rfl) (by rw [mult_of_one ha, mult_of_two hb])
      (by omega) (by omega) (by omega) u v
  · exact commute_toCGen hB hC (a := 2) (b := 4) (by rw [mult_of_two ha, ha]; rfl)
      (by rw [mult_of_one hb, hb]; rfl) (by rw [mult_of_two ha, mult_of_one hb])
      (by omega) (by omega) (by omega) u v
  by_cases hc : vec α ⬝ᵥ vec β = 0
  swap
  · exact commute_toCGen hB hC (a := 2) (b := 2) (by rw [mult_of_two ha, ha]; rfl)
      (by rw [mult_of_two hb, hb]; rfl) (by rw [mult_of_two ha, mult_of_two hb])
      (by omega) (by omega) (by omega) u v
  -- two orthogonal long roots: their sum may be the double of a short root
  have hsα := root_star hB hC α
  have hsβ := root_star hB hC β
  rw [mult_of_two ha, Nat.cast_one, one_smul] at hsα
  rw [mult_of_two hb, Nat.cast_one, one_smul] at hsβ
  by_cases hs : ((C n).simplyConnectedRootDatum hC).root (star hB hC α) +
    ((C n).simplyConnectedRootDatum hC).root (star hB hC β) ∈ range ((C n).simplyConnectedRootDatum
    hC).root
  swap
  · refine commutatorElement_eq_one_of_root_add_notMem_range hs (fun e => h0' ?_) _ _
    rw [smul_eq₁₁, smul_add_smul_C 1 1 hsα hsβ] at e
    exact toC_injective (e.trans (map_zero _).symm)
  obtain ⟨γ, hγ⟩ := hs
  obtain ⟨δ, hδ⟩ : ((C n).simplyConnectedRootDatum hC).root (star hB hC β) -
    ((C n).simplyConnectedRootDatum hC).root (star hB hC α) ∈ range ((C n).simplyConnectedRootDatum
    hC).root := by
    have h1 := hγ
    rw [smul_eq₁₁, smul_add_smul_C 1 1 hsα hsβ] at h1
    rw [smul_eq_sub, smul_add_smul_C _ _ hsα hsβ]
    refine mem_range_C.2 ?_
    rcases mem_range_C.1 ⟨γ, h1⟩ with h2 | ⟨x, hx, h2⟩
    · rw [norm_comb, ha, hb, hc] at h2
      exact absurd h2 (by decide)
    · have h3 : (-1 : ℤ) • vec α + (1 : ℤ) • vec β = (2 : ℤ) • (x - vec α) := by
        rw [smul_sub, ← h2]; module
      refine .inr ⟨_, ?_, h3⟩
      have h4 := norm_comb (-1) 1 (vec α) (vec β)
      rw [h3, ha, hb, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h4
      omega
  have hr := commutatorElement_eq_of_isSteinbergRelator (.commutator_add hγ
    (by rw [smul_eq₂₁]
        exact notMem_range_C_comb 2 1 hsα hsβ (by rw [ha, hb, hc]; decide)
          (by rw [ha, hb, hc]; decide))
    (by rw [smul_eq₁₂]
        exact notMem_range_C_comb 1 2 hsα hsβ (by rw [ha, hb, hc]; decide)
          (by rw [ha, hb, hc]; decide)) (u ^ mult α) (v ^ mult β))
  rw [cast_eq_zero (structureConstant_eq_two_or_neg_two hγ hδ ?_), zero_mul,
    ← steinbergRootSubgroup_ofAdd, ofAdd_zero, map_one] at hr
  · exact hr
  · rw [hδ, show ∀ x y : Fin (C n).rank → ℤ, y - x - x = (-2 : ℤ) • x + (1 : ℤ) • y by
      intro x y; module]
    exact notMem_range_C_comb _ _ hsα hsβ (by rw [ha, hb, hc]; decide)
      (by rw [ha, hb, hc]; decide)

/-- **Steinberg's relations of type `B_n` hold for the elements `X_{α*}(u ^ m)`** of the group of
type `C_n`, in characteristic 2. -/
theorem lift_toCGen_eq_one {r : FreeGroup (Fin (B n).numRoots × K)}
    (hr : IsSteinbergRelator K (B n) hB r) :
    FreeGroup.lift (fun p : Fin (B n).numRoots × K => toCGen hB hC p.1 p.2) r = 1 := by
  cases hr with
  | add γ u v =>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [toCGen_add, mul_inv_cancel]
  | commute h h₀ u v =>
    simp only [map_commutatorElement, FreeGroup.lift_apply_of]
    exact commutator_eq_one hB hC h h₀ u v
  | commutator_add hγ hα hβ u v =>
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [commutator_add hB hC hγ hα hβ, mul_inv_cancel]
  | commutator_two_nsmul_add hγ hδ hα hβ u v =>
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [commutator_two_nsmul_add hB hC hγ hδ, mul_inv_cancel]
  | commutator_add_two_nsmul hγ hδ hα hβ u v =>
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [commutator_add_two_nsmul hB hC hγ hδ, mul_inv_cancel]
  | weyl_conj γ s u =>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, lift_steinbergWeylWord]
    rw [mul_inv_eq_one, toCGen, steinbergWeylElement_conj_steinbergRootSubgroup_self, toCGen,
      star_neg, mult_neg]
    congr 2
    rw [CharTwo.neg_eq, CharTwo.neg_eq, mul_pow, ← pow_mul, ← inv_pow, Units.val_pow_eq_pow_val,
      ← pow_mul, mul_comm 2]
  | coroot_mul γ s s' =>
    have h := PresentedGroup.one_of_mem (((C n).mem_steinbergRelators hC K).2
      (.coroot_mul (star hB hC γ) (s ^ mult γ) (s' ^ mult γ)))
    have hw (s : Kˣ) : PresentedGroup.mk ((C n).steinbergRelators hC K)
        (steinbergWeylWord hC (star hB hC γ) s) =
          (C n).steinbergWeylElement hC K (star hB hC γ) s := by
      rw [steinbergWeylWord_def, steinbergWeylElement_eq]
      simp only [map_mul, steinbergRootSubgroup_ofAdd]
    simp only [map_mul, map_inv, lift_steinbergWeylWord, one_pow, mul_pow, hw] at h ⊢
    exact h

/-- **The special isogeny in characteristic 2**, from the group of Steinberg's presentation of type
`B_n` to the one of type `C_n`: `X_α(u) ↦ X_{α*}(u ^ m)`. -/
noncomputable def typeBToC : PresentedGroup ((B n).steinbergRelators hB K) →*
    PresentedGroup ((C n).steinbergRelators hC K) :=
  PresentedGroup.toGroup fun _ hr =>
    lift_toCGen_eq_one hB hC (((B n).mem_steinbergRelators hB K).1 hr)

theorem typeBToC_of (α : Fin (B n).numRoots) (u : K) :
    typeBToC hB hC (PresentedGroup.of (α, u)) = toCGen hB hC α u :=
  PresentedGroup.toGroup.of _

/-- The special isogeny is surjective if each element of `K` is a square. -/
theorem typeBToC_surjective (hK : ∀ x : K, ∃ y, y ^ 2 = x) :
    Function.Surjective (typeBToC hB hC (K := K)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨⟨β, x⟩, rfl⟩
  obtain ⟨α, rfl⟩ := star_surjective hB hC β
  obtain ⟨y, hy⟩ : ∃ y, y ^ mult α = x := by
    rcases mult_eq α with h | h <;> rw [h]
    exacts [⟨x, pow_one x⟩, hK x]
  exact ⟨PresentedGroup.of (α, y), by
    rw [typeBToC_of, toCGen, hy, steinbergRootSubgroup_apply, toAdd_ofAdd]⟩

end Relations

end TypeBC

end TauCeti.DynkinType
