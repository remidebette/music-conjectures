module

public import Cui.A11.PrefixBase
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq

/-!
# Two independent substitutions in a single sum

The right-hand primitivity witness need not equal the left-hand one.
Normalize both kernels at the same endpoints. On the strip P × R the
p factor disappears, so the two kernels agree there. Evaluate a double
sum first by rows and then by columns. No deformation of a spectral
pair or extension of the ground field is required.
-/

@[expose] public section

namespace A11.Sync

open Classical Finset Prefix

variable {I J K : Type*} [Field K]

noncomputable def total [Fintype I] (P : Set I) (f : I → K) : K :=
  ∑ i, if i ∈ P then f i else 0

section Sums
variable [Fintype I] [Fintype J] {P U : Set I} {R V : Set J}
  {f g : I → K}

theorem agree (e : ∀ i ∈ P, f i = g i) : total P f = total P g := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P <;> simp [hi, e i]

theorem restrict (sub : U ⊆ P) (off : ∀ i ∈ P, i ∉ U → f i = 0) :
    total P f = total U f := by
  apply sum_congr rfl
  intro i _
  by_cases hu : i ∈ U
  · simp [hu, sub hu]
  by_cases hp : i ∈ P
  · simp [hu,hp,off i hp hu]
  simp [hu,hp]

theorem zero (h : ∀ i ∈ P, f i = 0) : total P f = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ P <;> simp [hi, h i]

theorem times (P : Set I) (f : I → K) (c : K) :
    total P (fun i => f i * c) = total P f * c := by
  simp [total, sum_mul, ite_mul]

theorem scale (P : Set I) (f : I → K) (c : K) :
    total P (fun i => c * f i) = c * total P f := by
  simp [total, mul_sum, mul_ite]

theorem exchange (P : Set I) (V : Set J) (f : I → J → K) :
    total P (fun i => total V (f i)) = total V (fun j => total P (fun i => f i j)) := by
  unfold total
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ P <;> simp [hi]

/-- X and Y are normalized at x,y. Only strip agreement, rectangle
flatness, and two *separate* local cancellation laws enter this argument. -/
theorem mixed (X Y : I → J → K) (w : I) (z : J)
    (sub : U ⊆ P)
    (strip : ∀ i ∈ P, ∀ j ∈ V, X i j = Y i j)
    (flat : ∀ i ∈ U, ∀ j ∈ V, X i j = 1)
    (cols : ∀ j ∈ V, total P (fun i => Y i z * (Y i j)⁻¹) = 0)
    (both : ∀ i ∈ P, i ∉ U → total V (fun j => X w j * (X i j)⁻¹) = 0) :
    total V (X w) = 0 ∨ total U (fun i => Y i z) = 0 := by
  apply mul_eq_zero.mp
  calc
    _ = total U (fun i => total V (X w) * Y i z) := (scale _ _ _).symm
    _ = total U (fun i => total V (fun j => X w j * (X i j)⁻¹) * Y i z) := by
      apply agree
      intro i hi
      congr 1
      apply agree
      intro j hj
      rw [flat i hi j hj, inv_one, mul_one]
    _ = total P (fun i => total V (fun j => X w j * (X i j)⁻¹) * Y i z) := by
      symm
      apply restrict sub
      intro i hi hn
      rw [both i hi hn, zero_mul]
    _ = total P (fun i => total V (fun j => X w j * (Y i z * (Y i j)⁻¹))) := by
      apply agree
      intro i hi
      rw [← times]
      apply agree
      intro j hj
      rw [strip i hi j hj, mul_assoc, mul_comm _ (Y i z)]
    _ = 0 := by
      rw [exchange P V (fun i j => X w j * (Y i z * (Y i j)⁻¹))]
      apply zero
      intro j hj
      rw [scale, cols j hj, mul_zero]

/-- If all exterior row pairings vanish, then the reverse exterior
pairings vanish, with exact (field-valued) rectangle area. -/
theorem reverse (X : I → J → K) (m : K) [DecidableEq J]
    (flat : ∀ i ∈ U, ∀ j ∈ V, X i j = 1)
    (orth : ∀ j z, (∑ i, X i j * (X i z)⁻¹) = if j = z then m else 0)
    (off : ∀ i, i ∉ U → total V (X i) = 0) (z : J) :
    total V (fun _ => (1:K)) * total U (fun i => (X i z)⁻¹) =
      if z ∈ V then m else 0 := by
  calc
    _ = total U (fun i => total V (X i) * (X i z)⁻¹) := by
      rw [← scale]
      apply agree
      intro i hi
      rw [agree (flat i hi)]
    _ = total Set.univ (fun i => total V (X i) * (X i z)⁻¹) := by
      symm
      apply restrict (Set.subset_univ U)
      intro i _ hn
      rw [off i hn,zero_mul]
    _ = total V (fun j => total Set.univ (fun i => X i j * (X i z)⁻¹)) := by
      rw [← exchange Set.univ V (fun i j => X i j * (X i z)⁻¹)]
      apply agree
      intro i _
      rw [times]
    _ = _ := by
      simp only [total, Set.mem_univ, ite_true, orth]
      rw [sum_eq_single z]
      · simp
      · intro j _ hj
        simp [hj]
      · simp

end Sums

end A11.Sync
