module

public import Cui.Triple.DigitPhase

/-!
# Column-digit projections

Each projection selects one column digit in the spectral matrix. Within
the row space the projectors preserve the reflected shorter prefixes.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset AddChar ZMod

variable {N p t s M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem digitProj_star (A B : Finset (ZMod N)) (p t j : ℕ) :
    (digitProj A B p t j)ᴴ = digitProj A B p t j :=
  colProj_hermitian _ _

theorem digitProj_mul (hs : SpectralPair A B) (p t : ℕ) (i j : Fin p) :
    digitProj A B p t i.val * digitProj A B p t j.val =
      if i = j then digitProj A B p t i.val else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h, h]
    exact colProj_idempotent hs (filter_subset _ _)
  rw [ite_eq_right h]
  apply colProj_disjoint hs (filter_subset _ _) (filter_subset _ _)
  exact disjoint_left.mpr fun _ hx hy =>
    h (Fin.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))

theorem digitProj_sum (hs : SpectralPair A B) (hp : 0 < p) (t : ℕ) :
    ∑ j : Fin p, digitProj A B p t j.val = 1 := by
  rw [← colProj_full hs, colProj_singletons A B]
  simp only [digitProj, colProj_singletons A (B.filter _), Finset.sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let d : Fin p := ⟨digit p t y, Nat.mod_lt _ hp⟩
  rw [sum_eq_single_of_mem d (mem_univ d)]
  · exact ite_eq_left rfl
  · intro j _ hn
    exact ite_eq_right fun he => hn (Fin.ext he.symm)

theorem digitProj_support (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬ p ∣ M)
    (x z : A) (j : Fin p) (hne : x.val.val % p^s ≠ z.val.val % p^s) :
    digitProj A B p t j.val x z = 0 := by
  have hd : p^s ∣ N := by rw [hN]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hne' : x.val ≠ z.val := fun h => hne (by rw [h])
  have hz : mask B (x.val-z.val) = 0 := hs.symm.2 _ x.property _ z.property hne'
  rw [digitProj, colProj_apply, digit_mask_split B hp.pos t j]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro b hb
  exact mask_complementary hp hN hM _ hz ((residue_dvd_iff hd _ _).not.mpr hne)
    _ (child_lt (mem_range.mp hb) j)

/-- Each column is an eigenvector, with eigenvalue given by its digit. -/
theorem digitProj_apply_column (hs : SpectralPair A B) (p t j : ℕ) (x : A) (y : B) :
    (∑ z : A, digitProj A B p t j x z * stdAddChar (z.val*y.val)) =
      if digit p t y.val = j then stdAddChar (x.val*y.val) else 0 := by
  let S := B.filter fun u => digit p t u = j
  have hc (u : ZMod N) (hu : u ∈ S) :
      (∑ z : A, colProj A {u} x z * stdAddChar (z.val*y.val)) =
        if y.val = u then stdAddChar (x.val*y.val) else 0 := by
    have ht (z : ZMod N) : u*(x.val-z) + z*y.val = x.val*u + z*(y.val-u) := by ring
    simp only [colProj_apply, mask, sum_singleton, mul_assoc, ← map_add_eq_mul, ht]
    simp only [map_add_eq_mul, ← Finset.mul_sum]
    rw [sum_coe_sort A (fun z => stdAddChar (z*(y.val-u)))]
    by_cases he : y.val = u
    · have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x.val,x.property⟩).ne'
      rw [ite_eq_left he, he, sub_self]
      simp only [mul_zero, map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one]
      rw [mul_left_comm, inv_mul_cancel₀ ha, mul_one]
    rw [ite_eq_right he, hs.2 _ y.property _ (mem_filter.mp hu).1 he, mul_zero, mul_zero]
  change (∑ z : A, colProj A S x z * stdAddChar (z.val*y.val)) = _
  rw [colProj_singletons A S]
  simp only [Matrix.sum_apply, Finset.sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl hc).trans (by simp [S,y.property])

end TriplePriority
