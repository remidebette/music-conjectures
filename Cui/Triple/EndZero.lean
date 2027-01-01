module

public import Cui.Triple.SparseCut
public import Cui.Triple.Projection
public import Cui.Triple.Middle

/-!
# Vanishing at an inactive end digit

A missing child on either side of the reflected cut forces separate
orthogonality on each exact column label. To reverse the direction we
commute a row projection with a diagonal column cut and expand a single
entry of the resulting zero matrix.
-/

@[expose] public section

namespace TriplePriority
open Finset Matrix ZMod AddChar

variable {N p d M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def EndZero (A B : Finset (ZMod N)) (p d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.val % p ≠ y.val % p →
    ∀ b < p^d, mask (prefixSet B (p^d) b) (x-y) = 0

/-- The two rank-one projections on either side of a diagonal cut
produce the character sum on that cut. -/
theorem singleton_cut_entry (B : Finset (ZMod N)) (x y : ZMod N) (D b : ℕ) (w : B) :
    (colProj B {y} * cutP (rowFibre B D b) * colProj B {x}) w w =
      ((B.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹ * stdAddChar (w.val * (y-x))) *
        mask (prefixSet B D b) (x-y) := by
  rw [Matrix.mul_apply]
  simp only [mul_cutP,ite_mul,zero_mul]
  rw [← Finset.sum_filter, ← rowFibre_sum, Finset.mul_sum]
  have he : univ.filter (fun z : B => z ∈ rowFibre B D b) = rowFibre B D b := by
    ext z
    rw [mem_filter, and_iff_right (mem_univ z)]
  rw [he]
  refine sum_congr rfl fun z _ => ?_
  simp only [colProj_apply,mask,sum_singleton]
  rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_assoc]
  rw [← map_add_eq_mul, ← map_add_eq_mul]
  congr 2
  ring

/-- Separate orthogonality for columns across a partition gives
separate orthogonality for rows across the corresponding cut. -/
theorem transpose_prefix_orthogonality (hs : SpectralPair A B)
    {S : Finset (ZMod N)} (hS : S ⊆ A) (D : ℕ)
    (hz : ∀ u ∈ B, ∀ v ∈ B, u.val % D ≠ v.val % D → mask S (u-v) = 0)
    {x y : ZMod N} (hx : x ∈ S) (hy : y ∈ A) (hn : y ∉ S) (b : ℕ) :
    mask (prefixSet B D b) (x-y) = 0 := by
  let P := cutP (rowFibre B D b)
  have hcomm : P * colProj B S = colProj B S * P := by
    ext u v
    simp only [P, cutP_mul, mul_cutP, mem_rowFibre]
    by_cases he : u.val.val % D = v.val.val % D
    · rw [he]
    · simp [colProj_apply,hz u.val u.property v.val v.property he]
  have hxx : colProj B S * colProj B {x} = colProj B {x} := by
    rw [colProj_mul hs.symm hS (singleton_subset_iff.mpr (hS hx)),
      inter_eq_right.mpr (singleton_subset_iff.mpr hx)]
  have hyy : colProj B {y} * colProj B S = 0 :=
    colProj_disjoint hs.symm (singleton_subset_iff.mpr hy) hS
      (disjoint_singleton_left.mpr hn)
  have heq : colProj B {y} * P * colProj B {x} = 0 := by
    calc
      _ = colProj B {y} * P * (colProj B S * colProj B {x}) := by rw [hxx]
      _ = 0 := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (colProj B {y}), hcomm,
          ← Matrix.mul_assoc (colProj B {y}), hyy, Matrix.zero_mul, Matrix.zero_mul]
  have hb : 0 < B.card := hs.1 ▸ card_pos.mpr ⟨y,hy⟩
  obtain ⟨w,hw⟩ := card_pos.mp hb
  have he := congrArg (fun T : Matrix B B ℂ => T ⟨w,hw⟩ ⟨w,hw⟩) heq
  change (colProj B {y} * cutP (rowFibre B D b) * colProj B {x}) ⟨w,hw⟩ ⟨w,hw⟩ = 0 at he
  rw [singleton_cut_entry] at he
  have hne : (B.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hb.ne')
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hne hne)
    ((primitive_value _).ne_zero (addOrderOf_pos _).ne'))

theorem endZero_of_sparse (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^d*M) (hM : ¬ p ∣ M) (hd : 0 < d)
    (h : ¬ FullFirst A p ∨ ¬ FullParent B p (d-1)) : EndZero A B p d := by
  cases d with
  | zero => omega
  | succ s =>
    intro x hx y hy hxy b hb
    rcases h with h | h
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hem : prefixSet A p i.val = ∅ :=
        card_eq_zero.mp (Nat.eq_zero_of_not_pos hi)
      let j : Fin p := ⟨x.val % p, Nat.mod_lt _ hp.pos⟩
      let S := prefixSet A p j.val
      have hxS : x ∈ S := mem_filter.mpr ⟨hx,rfl⟩
      have hyS : y ∉ S := fun h' => hxy (mem_filter.mp h').2.symm
      refine transpose_prefix_orthogonality hs (S := S) (filter_subset _ _) _ ?_ hxS hy hyS b
      intro u hu v hv huv
      have hfac : N = p^(0+1) * (p^s*M) := by rw [hN, pow_succ' p s, mul_assoc, pow_one]
      have he : prefixSet A (p^(0+1)) (0+i.val*p^0) = ∅ := by simpa using hem
      simpa only [S,pow_one,pow_zero,mul_one,zero_add] using empty_sibling_zero hs hp hfac hM hu hv huv (b := 0)
        (by simp) he j
    · let a := b % p^s
      have ha : a < p^s := Nat.mod_lt _ (pow_pos hp.pos _)
      have hnf : ¬ ∀ i : Fin p, 0 < (prefixSet B (p^(s+1)) (a+i.val*p^s)).card :=
        fun hh => h ⟨a,ha,hh⟩
      obtain ⟨i,hi⟩ := not_forall.mp hnf
      have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos hi)
      let j : Fin p := ⟨b / p^s, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
        (by rwa [← pow_succ'])⟩
      have hfac : N = p^(s+1) * (p^0*M) := by simpa using hN
      have hne : x.val % p^(0+1) ≠ y.val % p^(0+1) := by simpa using hxy
      have hz := empty_sibling_zero hs.symm hp hfac hM hx hy hne ha he j
      have hj : a + j.val * p^s = b := by rw [mul_comm j.val]; exact Nat.mod_add_div b _
      rwa [hj] at hz

end TriplePriority
