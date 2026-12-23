module

public import MusicConjectures.Chords.SandpileCurvePowers

/-!
# H₂, row E1: the ideals of the levels `π^a O`, and the step for `𝔹` between them

For a subgroup `L` of the exponents `O = ℤ[ω]` (pairs `(a, c)` for `a + c(1 + ω)`), the ideal
`I_L' = ((g^φ − 1)/z : φ ∈ L)` of `𝔹` (`Sandpile.CurveRing.idealOf`). For two generators it is
spanned by their two elements (`idealOf_closure_pair`: `xp` of a sum, a difference, is in the
ideal of the two). The levels `L_a = π^a O` (`Sandpile.CurveRing.level`) of
`notes/problems/sandpile-h2-torus.md` (§1) have the bases `π^(a+1), π^a` and, one level down,
`π^(a+1), 3π^a`, so that `L_a ⊃ L_(a+1)` is a step of `notes/problems/sandpile-h2-pairs.md` (§1)
with `v₂ = a + 1`, `v₁ = a`, and `d_(a+1) ≤ 2d_a`.

* `Sandpile.CurveRing.le_radical_idealOf_level`: for `a ≥ 1`, `I'_a` is primary to `𝔪`
  (from `3 ∈ I'_1`, `SandpileCurvePowers.lean`, down the steps).
* `Sandpile.CurveRing.colon_three_idealOf_level`: **the Theorem of torus §1 for `𝔹`**, in ideal
  form: for `a ≥ 1`, `(I'_(a+1) : 3) = I'_a`, and `I'_(a+1)` is spanned by a regular pair.

Ours.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

namespace CurveRing

/-- The ideal `I_L' = ((g^φ − 1)/z : φ ∈ L)`. -/
noncomputable def idealOf (L : AddSubgroup (ℤ × ℤ)) : Ideal CurveRing :=
  Ideal.span (xp '' (L : Set (ℤ × ℤ)))

/-- **Two generators, two elements**: the ideal of `⟨f₁, f₂⟩` is `(xp f₁, xp f₂)`. -/
theorem idealOf_closure_pair (f₁ f₂ : ℤ × ℤ) :
    idealOf (AddSubgroup.closure {f₁, f₂}) = Ideal.span {xp f₁, xp f₂} := by
  apply le_antisymm
  · rw [idealOf, Ideal.span_le]
    rintro _ ⟨φ, hφ, rfl⟩
    let K : AddSubgroup (ℤ × ℤ) :=
      { carrier := {φ | xp φ ∈ Ideal.span {xp f₁, xp f₂}}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [xp_add]
          exact Ideal.add_mem _ (Ideal.add_mem _ ha hb) (Ideal.mul_mem_left _ _ hb)
        zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [xp_zero]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [xp_neg]
          exact Ideal.mul_mem_left _ _ ha }
    have hle : AddSubgroup.closure {f₁, f₂} ≤ K := by
      rw [AddSubgroup.closure_le]
      intro f hf
      rcases hf with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    exact hle hφ
  · rw [Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact Ideal.subset_span ⟨f₁, AddSubgroup.subset_closure (by simp), rfl⟩
    · exact Ideal.subset_span ⟨f₂, AddSubgroup.subset_closure (by simp), rfl⟩

/-- Multiplication by `π = 1 − ω` on `O`, in the basis `1, 1 + ω`. -/
def mulPi : ℤ × ℤ →+ ℤ × ℤ where
  toFun e := (2 * e.1 + e.2, e.2 - e.1)
  map_zero' := by simp
  map_add' a b := by ext <;> simp <;> ring

@[simp] theorem mulPi_apply (e : ℤ × ℤ) : mulPi e = (2 * e.1 + e.2, e.2 - e.1) := rfl

/-- Multiplication by `π^a`. -/
def mulPiPow : ℕ → (ℤ × ℤ →+ ℤ × ℤ)
  | 0 => AddMonoidHom.id _
  | a + 1 => (mulPiPow a).comp mulPi

theorem mulPi_injective : Function.Injective mulPi := by
  intro a b h
  simp only [mulPi_apply, Prod.mk.injEq] at h
  ext <;> omega

theorem mulPiPow_injective (a : ℕ) : Function.Injective (mulPiPow a) := by
  induction a with
  | zero => exact fun _ _ h => h
  | succ a ih => exact ih.comp mulPi_injective

theorem mulPiPow_succ' (a : ℕ) (e : ℤ × ℤ) : mulPiPow (a + 1) e = mulPi (mulPiPow a e) := by
  induction a generalizing e with
  | zero => rfl
  | succ a ih =>
    change mulPiPow a (mulPi (mulPi e)) = mulPi (mulPiPow a (mulPi e))
    exact ih (mulPi e)

theorem eisensteinVal_mulPi {e : ℤ × ℤ} (he : e ≠ 0) :
    eisensteinVal (mulPi e).1 (mulPi e).2 = eisensteinVal e.1 e.2 + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hN := norm_ne_zero (a := e.1) (c := e.2) (by rwa [Prod.mk.eta])
  unfold eisensteinVal
  simp only [mulPi_apply]
  rw [show (2 * e.1 + e.2) ^ 2 + (2 * e.1 + e.2) * (e.2 - e.1) + (e.2 - e.1) ^ 2 =
      3 * (e.1 ^ 2 + e.1 * e.2 + e.2 ^ 2) by ring, Int.natAbs_mul,
    show Int.natAbs 3 = 3 from rfl, Nat.multiplicity_mul (by norm_num) (Int.natAbs_ne_zero.2 hN),
    Nat.Prime.multiplicity_self, add_comm]

theorem eisensteinVal_mulPiPow (a : ℕ) {e : ℤ × ℤ} (he : e ≠ 0) :
    eisensteinVal (mulPiPow a e).1 (mulPiPow a e).2 = eisensteinVal e.1 e.2 + a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [mulPiPow_succ', eisensteinVal_mulPi, ih, add_assoc]
    exact fun h => he (mulPiPow_injective a (by rw [h, map_zero]))

/-- The level `L_a = π^a O`. -/
def level (a : ℕ) : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup (ℤ × ℤ)).map (mulPiPow a)

theorem closure_one_pi : AddSubgroup.closure {((2 : ℤ), (-1 : ℤ)), ((1 : ℤ), (0 : ℤ))} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, c⟩ -
  have h1 : ((2 : ℤ), (-1 : ℤ)) ∈ AddSubgroup.closure {((2 : ℤ), (-1 : ℤ)), ((1 : ℤ), (0 : ℤ))} :=
    AddSubgroup.subset_closure (by simp)
  have h2 : ((1 : ℤ), (0 : ℤ)) ∈ AddSubgroup.closure {((2 : ℤ), (-1 : ℤ)), ((1 : ℤ), (0 : ℤ))} :=
    AddSubgroup.subset_closure (by simp)
  have : ((a, c) : ℤ × ℤ) = (a + 2 * c) • ((1 : ℤ), (0 : ℤ)) + (-c) • ((2 : ℤ), (-1 : ℤ)) := by
    ext <;> simp; ring
  rw [this]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h2 _) (AddSubgroup.zsmul_mem _ h1 _)

/-- Changing the second of two generators. -/
theorem closure_pair_eq {a b c : ℤ × ℤ} (hc : c ∈ AddSubgroup.closure {a, b})
    (hb : b ∈ AddSubgroup.closure {a, c}) :
    AddSubgroup.closure {a, b} = AddSubgroup.closure {a, c} := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro f hf
    rcases hf with rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact hb
  · rw [AddSubgroup.closure_le]
    intro f hf
    rcases hf with rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact hc

theorem mem_closure_pair_of_eq {a b c : ℤ × ℤ} (m n : ℤ) (h : c = m • a + n • b) :
    c ∈ AddSubgroup.closure {a, b} := by
  rw [h]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)

/-- `πO` has the basis `π, 3`. -/
theorem map_mulPi_top :
    (⊤ : AddSubgroup (ℤ × ℤ)).map mulPi =
      AddSubgroup.closure {((2 : ℤ), (-1 : ℤ)), ((3 : ℤ), (0 : ℤ))} := by
  rw [← closure_one_pi, AddMonoidHom.map_closure, Set.image_pair]
  simp only [mulPi_apply]
  norm_num
  rw [Set.pair_comm]
  exact closure_pair_eq (mem_closure_pair_of_eq 3 (-1) (by ext <;> simp))
    (mem_closure_pair_of_eq 3 (-1) (by ext <;> simp))

theorem level_eq (a : ℕ) :
    level a = AddSubgroup.closure {mulPiPow a (2, -1), mulPiPow a (1, 0)} := by
  rw [level, ← closure_one_pi, AddMonoidHom.map_closure, Set.image_pair]

theorem level_succ_eq (a : ℕ) :
    level (a + 1) = AddSubgroup.closure {mulPiPow a (2, -1), 3 • mulPiPow a (1, 0)} := by
  rw [level, mulPiPow, ← AddSubgroup.map_map, map_mulPi_top, AddMonoidHom.map_closure,
    Set.image_pair, ← map_nsmul]
  rfl

theorem level_succ_eq' (a : ℕ) :
    level (a + 1) = AddSubgroup.closure {mulPiPow (a + 1) (2, -1), mulPiPow a (2, -1)} := by
  rw [level_eq]; rfl

theorem branchOrder_succ_le_two_mul (a : ℕ) : branchOrder (a + 1) ≤ 2 * branchOrder a := by
  unfold branchOrder
  rcases Nat.even_or_odd a with h | h
  · have h' : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    have hd : (a + 1) / 2 = a / 2 := by obtain ⟨k, rfl⟩ := h; omega
    simp only [h, h', ↓reduceIte, hd, le_refl]
  · have h' : Even (a + 1) := h.add_one
    have h'' : ¬ Even a := Nat.not_even_iff_odd.2 h
    have hd : (a + 1) / 2 = a / 2 + 1 := by obtain ⟨k, rfl⟩ := h; omega
    simp only [h', h'', ↓reduceIte, hd, pow_succ]
    omega

theorem eisensteinVal_two_neg_one : eisensteinVal 2 (-1) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold eisensteinVal
  norm_num [Nat.Prime.multiplicity_self]

theorem eisensteinVal_one_zero : eisensteinVal 1 0 = 0 := by
  unfold eisensteinVal
  norm_num

/-- The step for `𝔹` from the level `a ≥ 1` to `a + 1`, given that `I'_a` is primary. -/
theorem step_level {a : ℕ} (ha : 1 ≤ a)
    (hI : maximalIdeal CurveRing ≤ (idealOf (level a)).radical) :
    maximalIdeal CurveRing ≤ (idealOf (level (a + 1))).radical ∧
      RingTheory.Sequence.IsWeaklyRegular CurveRing
        [xp (mulPiPow a (2, -1)), xp (3 • mulPiPow a (1, 0))] ∧
      (idealOf (level (a + 1))).colon ({3} : Set CurveRing) = idealOf (level a) := by
  have h₁ : mulPiPow a (2, -1) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have h₂ : mulPiPow a (1, 0) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have hv₁ := eisensteinVal_mulPiPow a (e := (2, -1)) (by simp)
  have hv₂ := eisensteinVal_mulPiPow a (e := (1, 0)) (by simp)
  simp only [eisensteinVal_two_neg_one, eisensteinVal_one_zero] at hv₁ hv₂
  rw [level_eq a, idealOf_closure_pair] at hI
  rw [level_succ_eq, level_eq a, idealOf_closure_pair, idealOf_closure_pair]
  refine colon_three_eq_xp h₁ h₂ (by omega) (by omega) ?_ hI
  rw [hv₁, hv₂, zero_add, add_comm]
  exact branchOrder_succ_le_two_mul a

/-- **The ideals of the levels `π^a O`, `a ≥ 1`, are primary to `𝔪`.** -/
theorem le_radical_idealOf_level (a : ℕ) (ha : 1 ≤ a) :
    maximalIdeal CurveRing ≤ (idealOf (level a)).radical := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, level_succ_eq, idealOf_closure_pair]
    exact le_radical_span_xp_pi
  | succ a ha ih => exact (step_level ha ih).1

/-- **The Theorem of torus §1 for `𝔹`**, in ideal form: for `a ≥ 1`, `(I'_(a+1) : 3) = I'_a`,
and `I'_(a+1)` is spanned by a regular pair. -/
theorem colon_three_idealOf_level (a : ℕ) (ha : 1 ≤ a) :
    RingTheory.Sequence.IsWeaklyRegular CurveRing
        [xp (mulPiPow a (2, -1)), xp (3 • mulPiPow a (1, 0))] ∧
      (idealOf (level (a + 1))).colon ({3} : Set CurveRing) = idealOf (level a) :=
  (step_level ha (le_radical_idealOf_level a ha)).2

end CurveRing

end Sandpile
