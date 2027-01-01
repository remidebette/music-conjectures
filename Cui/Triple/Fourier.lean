module

public import Cui.Triple.Targets
public import Mathlib.Data.Nat.Factorization.Basic

/-! A shared complement from the reflected mask conditions. -/

@[expose] public section

namespace TriplePriority
open Finset AddChar ZMod
variable {N : ℕ} [NeZero N]

noncomputable def mask (A : Finset (ZMod N)) (k : ZMod N) : ℂ :=
  ∑ x ∈ A, stdAddChar (x * k)

/-- Fourier uniformity at full cardinality forces each fibre to be a singleton.
The domain is an indexing type, so repetitions are allowed a priori. -/
theorem bijective_of_vanishing {I : Type} [Fintype I] (f : I → ZMod N)
    (hc : Fintype.card I = N)
    (hz : ∀ k : ZMod N, k ≠ 0 → (∑ i, stdAddChar (f i * k)) = 0) :
    Function.Bijective f := by
  refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, hc.trans (ZMod.card N).symm⟩
  intro x
  by_contra hn
  have hn' : ∀ i, f i - x ≠ 0 := fun i h ↦ hn ⟨i, sub_eq_zero.mp h⟩
  have hv : ∀ k : ZMod N, (∑ i, stdAddChar ((f i - x) * k)) =
      if k = 0 then (N : ℂ) else 0 := by
    intro k
    by_cases hk : k = 0
    · simp [hk, hc]
    simp only [ite_eq_right hk, sub_eq_add_neg, add_mul, map_add_eq_mul, ← Finset.sum_mul,
      hz k hk, zero_mul]
  have he : (∑ i, ∑ k : ZMod N, stdAddChar ((f i - x) * k)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (hn' i))
  rw [Finset.sum_comm] at he
  simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact (NeZero.ne (N : ℂ)) he

theorem tiles_of_mask {I : Type} [Fintype I] (A : Finset (ZMod N)) (t : I → ZMod N)
    (hc : A.card * Fintype.card I = N)
    (hz : ∀ k : ZMod N, k ≠ 0 → mask A k = 0 ∨ (∑ i, stdAddChar (t i * k)) = 0) :
    Tiles (A : Set (ZMod N)) (Set.range t) := by
  let f : A × I → ZMod N := fun a ↦ a.1.val + t a.2
  have hb : Function.Bijective f := by
    apply bijective_of_vanishing
    · rw [Fintype.card_prod, Fintype.card_coe, hc]
    intro k hk
    rw [Fintype.sum_prod_type]
    simp only [f, add_mul, map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort A (fun x ↦ stdAddChar (x * k))]
    exact mul_eq_zero.mpr (hz k hk)
  intro x
  obtain ⟨⟨a, i⟩, he⟩ := hb.2 x
  refine ⟨(a, t i), ⟨a.property, ⟨i, rfl⟩, he⟩, ?_⟩
  rintro ⟨b, c⟩ ⟨hb', hc', h⟩
  change c ∈ Set.range t at hc'
  obtain ⟨j, rfl⟩ := hc'
  have hh : ((⟨b, hb'⟩ : A), j) = (a, i) := hb.1 (h.trans he.symm)
  exact congrArg (fun z : A × I ↦ (z.1.val, t z.2)) hh

abbrev Digit (N : ℕ) := ℕ × ZMod N

def Cancels (d : Digit N) (k : ZMod N) : Prop :=
  d.2 * k ≠ 0 ∧ d.1 • (d.2 * k) = 0

theorem digit_sum_zero (d : Digit N) (k : ZMod N) (h : Cancels d k) :
    (∑ i : Fin d.1, stdAddChar ((i.val • d.2) * k)) = 0 := by
  simp only [smul_mul_assoc, map_nsmul_eq_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (stdAddChar (d.2 * k)) ^ j)]
  have hg := geom_sum_mul (stdAddChar (d.2 * k)) d.1
  rw [← map_nsmul_eq_pow, h.2, map_zero_eq_one, sub_self] at hg
  apply (mul_eq_zero.mp hg).resolve_right
  apply sub_ne_zero.mpr
  rw [← (stdAddChar (N := N)).map_zero_eq_one]
  exact fun he ↦ h.1 (ZMod.injective_stdAddChar he)

/-- The index type of a digit box is constructed recursively. There is no
assumption that its sums are distinct or that they tile. -/
theorem digit_box (ds : List (Digit N)) :
    ∃ (I : Type) (_ : Fintype I) (t : I → ZMod N),
      Fintype.card I = (ds.map Prod.fst).prod ∧
      ∀ k : ZMod N, (∃ d ∈ ds, Cancels d k) → (∑ i, stdAddChar (t i * k)) = 0 := by
  induction ds with
  | nil =>
    exact ⟨Unit, inferInstance, fun _ ↦ 0, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨I, fi, t, hc, ht⟩ := ih
    let _ : Fintype I := fi
    refine ⟨Fin d.1 × I, inferInstance, fun z ↦ z.1.val • d.2 + t z.2, by simp [hc], ?_⟩
    rintro k ⟨d', hd', h⟩
    rw [Fintype.sum_prod_type]
    simp only [add_mul, map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rcases List.mem_cons.mp hd' with rfl | hd'
    · rw [digit_sum_zero _ k h, zero_mul]
    · rw [ht k ⟨d', hd', h⟩, mul_zero]

/-- The digit at depth s on the ℓ-axis has step N/ℓ^t where s+t=vℓ(N)+1.
The ℓ-adic component of this step is a unit times ℓ^(s-1). -/
noncomputable def layers (N : ℕ) : List (Digit N) :=
  N.primeFactors.toList.flatMap fun l ↦
    (List.range (N.factorization l)).map fun j ↦ (l, (↑(N / l^(j+1)) : ZMod N))

noncomputable def freeDigits (B : Finset (ZMod N)) : List (Digit N) := by
  classical
  exact (layers N).filter fun d ↦ decide (mask B d.2 ≠ 0)

/-- The cardinal and mixed-zero identities used in the alternative structural
proof. Only the spectrum B enters the choice of digits. -/
def ReflectedMasks (A B : Finset (ZMod N)) : Prop :=
  A.card * ((freeDigits B).map Prod.fst).prod = N ∧
  ∀ k : ZMod N, k ≠ 0 → (∀ d ∈ layers N, Cancels d k → mask B d.2 = 0) → mask A k = 0

theorem commonAt_of_reflected (m : ℕ)
    (h : ∀ A B : Finset (ZMod N), B.card = m → SpectralPair A B → ReflectedMasks A B) :
    CommonAt N m := by
  classical
  intro B hB
  obtain ⟨I, fi, t, hc, ht⟩ := digit_box (freeDigits B)
  let _ : Fintype I := fi
  refine ⟨Set.range t, ?_⟩
  intro A _ hs
  obtain ⟨hsize, hv⟩ := h A B hB hs
  refine tiles_of_mask A t (by rw [hc, hsize]) ?_
  intro k hk
  by_cases hz : mask A k = 0
  · exact .inl hz
  right
  apply ht
  by_contra hn
  apply hz
  apply hv k hk
  intro d hd hdk
  by_contra he
  exact hn ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true he⟩, hdk⟩

end TriplePriority
