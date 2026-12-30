module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Classical
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum

/-!
# The roots of types `B_n` and `C_n` by their norms

In the lattice `ℤ ^ n` with its usual scalar product, the roots of type `B_n` are the vectors of
norm 1 or 2 (`mem_range_root_B_iff`), and the roots of type `C_n` are the vectors of norm 2 and the
doubles of the vectors of norm 1 (`mem_range_root_C_iff`). So `x ↦ x` for `x` of norm 2, `x ↦ 2 x`
for `x` of norm 1, is a bijection from the roots of type `B_n` to those of type `C_n`: up to a
factor, it takes a root to its coroot. Here the norm of `x` is `x ⬝ᵥ x`.

These are Plates II and III of N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer,
2002. Tau Ceti writes the roots in the basis of the fundamental weights; `toB` and `toC` are the
changes of coordinates.
-/

@[expose] public section

namespace TauCeti.DynkinType.TypeBC

open Set

variable {n : ℕ}

/-! ### Vectors of norm 1 and 2 -/

theorem dotProduct_self_nonneg (x : Fin n → ℤ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eq_zero_of_dotProduct_self {x : Fin n → ℤ} (h : x ⬝ᵥ x = 0) : x = 0 :=
  funext fun i => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).1 h i (Finset.mem_univ i))

theorem dotProduct_self_add (x y : Fin n → ℤ) :
    (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring

private theorem exists_sub_single {x : Fin n → ℤ} (h0 : 0 < x ⬝ᵥ x) (h2 : x ⬝ᵥ x ≤ 2) :
    ∃ (a : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ (x - Pi.single a s : Fin n → ℤ) a = 0 ∧
      (x - Pi.single a s : Fin n → ℤ) ⬝ᵥ (x - Pi.single a s) = x ⬝ᵥ x - 1 := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    rw [show x = 0 from funext h] at h0
    simp at h0
  have h1 : x a * x a ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ a)
  have hs : x a = 1 ∨ x a = -1 := by
    have h3 : x a ≤ 1 := by nlinarith
    have h4 : -1 ≤ x a := by nlinarith
    omega
  refine ⟨a, x a, hs, by simp, ?_⟩
  have h5 : x a * x a = 1 := by rcases hs with h | h <;> rw [h] <;> rfl
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp [h5]

theorem exists_single_of_norm_one {x : Fin n → ℤ} (h : x ⬝ᵥ x = 1) :
    ∃ a s, (s = 1 ∨ s = -1) ∧ x = Pi.single a s := by
  obtain ⟨a, s, hs, -, h1⟩ := exists_sub_single (x := x) (by omega) (by omega)
  exact ⟨a, s, hs, sub_eq_zero.1 (eq_zero_of_dotProduct_self (by omega))⟩

theorem exists_single_of_norm_two {x : Fin n → ℤ} (h : x ⬝ᵥ x = 2) :
    ∃ a s b t, a ≠ b ∧ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      x = Pi.single a s + Pi.single b t := by
  obtain ⟨a, s, hs, h0, h1⟩ := exists_sub_single (x := x) (by omega) (by omega)
  obtain ⟨b, t, ht, h2⟩ := exists_single_of_norm_one (h1.trans (by rw [h]; rfl))
  refine ⟨a, s, b, t, ?_, hs, ht, by rw [← h2]; abel⟩
  rintro rfl
  rw [h2, Pi.single_eq_same] at h0
  omega

theorem norm_single {a : Fin n} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (Pi.single a s : Fin n → ℤ) ⬝ᵥ Pi.single a s = 1 := by
  rcases hs with rfl | rfl <;> simp

theorem norm_single_add {a b : Fin n} (hab : a ≠ b) {s t : ℤ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    (Pi.single a s + Pi.single b t : Fin n → ℤ) ⬝ᵥ (Pi.single a s + Pi.single b t) = 2 := by
  rw [dotProduct_self_add, norm_single hs, norm_single ht]
  simp [hab]

/-! ### The two changes of coordinates -/

/-- The coordinates in the basis of the fundamental weights of type `C_n`. -/
noncomputable def toC (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  (TypeC.classicalWeightEquiv n).symm.toLinearMap

/-- The coordinates in the basis of the fundamental weights of type `B_n`. -/
noncomputable def toB (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  (LinearMap.pi fun k : Fin n => (if (k : ℕ) + 1 = n then (2 : ℤ) else 1) •
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => ℤ) k) ∘ₗ toC n

theorem toC_injective : Function.Injective (toC n) := (TypeC.classicalWeightEquiv n).symm.injective

theorem toB_injective : Function.Injective (toB n) := by
  intro x y h
  refine toC_injective (funext fun k => ?_)
  have h1 := congrFun h k
  simp only [toB, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul] at h1
  split_ifs at h1 <;> omega

theorem toC_single (a : Fin n) (s : ℤ) : toC n (Pi.single a s) = s • TypeC.weight n a := by
  have h : (Pi.single a s : Fin n → ℤ) = s • Pi.single a 1 := by simp [← Pi.single_smul]
  rw [h, map_smul]
  congr 1
  exact TypeC.classicalWeightEquiv_symm_single a

theorem toB_single (a : Fin n) (s : ℤ) : toB n (Pi.single a s) = s • TypeB.weight n a := by
  funext k
  have hk := k.isLt
  simp only [toB, LinearMap.comp_apply, toC_single, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, TypeC.weight_apply, TypeB.weight_apply]
  split_ifs <;> omega

/-! ### The roots -/

private theorem signedWeight_B (u : Fin (2 * n)) :
    TypeB.signedWeight u = toB n (Pi.single ⟨TypeB.axis u, TypeB.axis_lt u⟩ (TypeB.sgn u)) := by
  rw [toB_single, TypeB.signedWeight_def]

private theorem exists_signed_B (a : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ u : Fin (2 * n), TypeB.axis u = a ∧ TypeB.sgn u = s := by
  have ha := a.isLt
  rcases hs with rfl | rfl
  · exact ⟨⟨a, by omega⟩, by rw [TypeB.axis_def]; simp, by rw [TypeB.sgn_def]; simp⟩
  · exact ⟨⟨a + n, by omega⟩, by rw [TypeB.axis_def]; simp, by rw [TypeB.sgn_def]; simp⟩

/-- The roots of type `B_n` are the vectors of norm 1 or 2. -/
theorem mem_range_root_B_iff {x : Fin n → ℤ} :
    toB n x ∈ range (typeBSimplyConnectedRootDatum n).root ↔ x ⬝ᵥ x = 1 ∨ x ⬝ᵥ x = 2 := by
  rw [mem_range_root_typeBSimplyConnectedRootDatum_iff]
  constructor
  · rintro ⟨u, v, huv, h⟩
    by_cases h1 : u = v
    · subst h1
      rw [TypeB.rootOfPair_self, signedWeight_B] at h
      exact .inl (toB_injective h ▸ norm_single (TypeB.sgn_eq_one_or_neg_one u))
    · rw [TypeB.rootOfPair_of_ne h1, signedWeight_B, signedWeight_B, ← map_add] at h
      refine .inr (toB_injective h ▸ norm_single_add ?_ (TypeB.sgn_eq_one_or_neg_one u)
        (TypeB.sgn_eq_one_or_neg_one v))
      exact fun e => ((TypeB.isPair_iff u v).1 huv).resolve_left h1 (congrArg Fin.val e)
  · rintro (h | h)
    · obtain ⟨a, s, hs, rfl⟩ := exists_single_of_norm_one h
      obtain ⟨u, hu, hu'⟩ := exists_signed_B a hs
      refine ⟨u, u, (TypeB.isPair_iff u u).2 (.inl rfl), ?_⟩
      rw [TypeB.rootOfPair_self, signedWeight_B, hu']
      congr 2
      exact Fin.ext hu.symm
    · obtain ⟨a, s, b, t, hab, hs, ht, rfl⟩ := exists_single_of_norm_two h
      obtain ⟨u, hu, hu'⟩ := exists_signed_B a hs
      obtain ⟨v, hv, hv'⟩ := exists_signed_B b ht
      have huv : TypeB.axis u ≠ TypeB.axis v := by
        rw [hu, hv]; exact fun e => hab (Fin.ext e)
      refine ⟨u, v, (TypeB.isPair_iff u v).2 (.inr huv), ?_⟩
      rw [TypeB.rootOfPair_of_ne (TypeB.ne_of_axis_ne huv), signedWeight_B, signedWeight_B, hu',
        hv', ← map_add]
      congr 3
      · exact Fin.ext hu.symm
      · exact Fin.ext hv.symm

theorem exists_root_B_eq (k : Fin (2 * n ^ 2)) :
    ∃ x, (typeBSimplyConnectedRootDatum n).root k = toB n x := by
  obtain ⟨u, v, -, h⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.1 ⟨k, rfl⟩
  by_cases h1 : u = v
  · subst h1
    rw [TypeB.rootOfPair_self, signedWeight_B] at h
    exact ⟨_, h⟩
  · rw [TypeB.rootOfPair_of_ne h1, signedWeight_B, signedWeight_B, ← map_add] at h
    exact ⟨_, h⟩

/-- The sign of a Boolean. -/
private def bsgn (s : Bool) : ℤ := if s then -1 else 1

private theorem bsgn_eq (s : Bool) : bsgn s = 1 ∨ bsgn s = -1 := by cases s <;> simp [bsgn]

private theorem signedWeight_C (a : Fin n) (s : Bool) :
    TypeC.signedWeight (a, s) = toC n (Pi.single a (bsgn s)) := by
  cases s <;> simp [toC_single, bsgn]

/-- The roots of type `C_n` are the vectors of norm 2 and the doubles of the vectors of norm 1. -/
theorem mem_range_root_C_iff {y : Fin n → ℤ} :
    toC n y ∈ range (typeCSimplyConnectedRootDatum n).root ↔
      y ⬝ᵥ y = 2 ∨ ∃ x, x ⬝ᵥ x = 1 ∧ y = (2 : ℤ) • x := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨⟨a, b, s⟩, rfl⟩ := (typeCIndexEquiv n).surjective k
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [root_typeCIndexEquiv_of_lt hab, signedWeight_C, signedWeight_C, ← map_sub] at h
      refine .inl ?_
      rw [← toC_injective h, sub_eq_add_neg, ← Pi.single_neg]
      exact norm_single_add hab.ne (bsgn_eq s) (by rcases bsgn_eq s with h | h <;> simp [h])
    · rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl _), signedWeight_C, ← map_add] at h
      exact .inr ⟨_, norm_single (bsgn_eq s), by rw [← toC_injective h, two_smul]⟩
    · rw [root_typeCIndexEquiv_of_not_lt hab.not_gt, signedWeight_C, signedWeight_C,
        ← map_add] at h
      exact .inl (toC_injective h ▸ norm_single_add hab.ne' (bsgn_eq s) (bsgn_eq s))
  · have hb : ∀ {s : ℤ}, (s = 1 ∨ s = -1) → ∃ b, bsgn b = s := by
      rintro s (rfl | rfl)
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    rintro (h | ⟨x, h, rfl⟩)
    · obtain ⟨a, s, b, t, hab, hs, ht, rfl⟩ := exists_single_of_norm_two h
      wlog hlt : a < b generalizing a b s t
      · rw [add_comm]
        exact this b t a s hab.symm ht hs (by rwa [add_comm]) (by omega)
      by_cases hst : s = t
      · subst hst
        obtain ⟨b', hb'⟩ := hb hs
        refine ⟨typeCIndexEquiv n (b, a, b'), ?_⟩
        rw [root_typeCIndexEquiv_of_not_lt hlt.not_gt, signedWeight_C, signedWeight_C, hb',
          ← map_add, add_comm]
      · obtain ⟨b', hb'⟩ := hb hs
        refine ⟨typeCIndexEquiv n (a, b, b'), ?_⟩
        rw [root_typeCIndexEquiv_of_lt hlt, signedWeight_C, signedWeight_C, hb', ← map_sub,
          sub_eq_add_neg, ← Pi.single_neg, show -s = t by omega]
    · obtain ⟨a, s, hs, rfl⟩ := exists_single_of_norm_one h
      obtain ⟨b', hb'⟩ := hb hs
      refine ⟨typeCIndexEquiv n (a, a, b'), ?_⟩
      rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl _), signedWeight_C, hb', ← map_add, two_smul]

end TauCeti.DynkinType.TypeBC
