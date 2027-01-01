module

public import Cui.A11.BinaryMask
public import Cui.A11.Signs

/-!
# First-difference data from a genuine spectral pair

For N = 2^D M use the odd character stdAddChar (2^D x y), keeping
the original row and column indices. No assumption of injectivity
modulo M or of complex orthogonality after projection is made.
-/

@[expose] public section

noncomputable section
namespace A11.Binary

open Finset ZMod AddChar TriplePriority Matrix A11.Lift

variable {N D M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def oddMatrix (A B : Finset (ZMod N)) (D : ℕ) : Matrix A B ℂ :=
  Matrix.of fun x y ↦ stdAddChar (y.val * ((↑(2^D : ℕ) : ZMod N) * x.val))

def binaryRows (A : Finset (ZMod N)) (D : ℕ) (j : Fin D) : Finset A :=
  univ.filter fun x ↦ digit 2 (D - 1 - j.val) x.val = 1

def binaryCols (B : Finset (ZMod N)) (D : ℕ) (j : Fin D) : Finset B :=
  univ.filter fun y ↦ digit 2 j.val y.val = 1

theorem odd_roots (hN : N = 2^D * M) (x : A) (y : B) :
    oddMatrix A B D x y ^ M = 1 := by
  rw [oddMatrix, of_apply, ← map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm,
    ← mul_assoc (M : ZMod N), mul_comm (M : ZMod N), ← Nat.cast_mul, ← hN,
    natCast_self, zero_mul, mul_zero, map_zero_eq_one]

private theorem entry (x z : A) (y : B) :
    oddMatrix A B D x y * (oddMatrix A B D)ᴴ y z =
      stdAddChar (y.val * ((↑(2^D : ℕ) : ZMod N) * (x.val - z.val))) := by
  have hstar (v : ZMod N) : star (stdAddChar v) = stdAddChar (-v) := by
    rw [Complex.star_def, stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
      map_neg_eq_inv]
  rw [conjTranspose_apply, oddMatrix, of_apply, of_apply, hstar, ← map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub, ← mul_sub]

omit [NeZero N] in
private theorem row_eq (x z : A) (j : Fin D) :
    bit ℂ (binaryRows A D j) x = bit ℂ (binaryRows A D j) z ↔
      digit 2 (D - 1 - j.val) x.val = digit 2 (D - 1 - j.val) z.val := by
  have hx : digit 2 (D - 1 - j.val) x.val < 2 := Nat.mod_lt _ (by decide)
  have hz : digit 2 (D - 1 - j.val) z.val < 2 := Nat.mod_lt _ (by decide)
  simp only [bit, binaryRows, mem_filter, mem_univ, true_and]
  split <;> split <;> simp <;> omega

private theorem row_prefix (hN : N = 2^D * M) (x z : A) {s : ℕ} (hs : s ≤ D)
    (h : ∀ j : Fin D, D - 1 - j.val < s →
       bit ℂ (binaryRows A D j) x = bit ℂ (binaryRows A D j) z) :
    2^s ∣ (x.val - z.val).val := by
  have hd : 2^s ∣ N := by rw [hN]; exact (pow_dvd_pow 2 hs).trans (dvd_mul_right _ _)
  rw [residue_dvd_iff hd, prefix_eq_iff_digits (by decide : 0 < 2)]
  intro k hk
  let j : Fin D := ⟨D - 1 - k, by omega⟩
  have hj : D - 1 - j.val = k := by dsimp [j]; omega
  simpa only [hj] using (row_eq x z j).mp (h j (by omega))

private theorem row_zero (hs : SpectralPair A B) (x z : A) (hx : x ≠ z) :
    mask B (x.val - z.val) = 0 :=
  hs.symm.2 x.val x.property z.val z.property fun e ↦ hx (Subtype.ext e)

private theorem weighted_fibres {Y : Type*} [Fintype Y] (p : Y → ℕ) (n : ℕ)
    (f w : Y → ℂ) (hp : ∀ y, p y < n)
    (hc : ∀ y z, p y = p z → w y = w z)
    (hz : ∀ a, a < n → ∑ y ∈ univ.filter (fun y ↦ p y = a), f y = 0) :
    ∑ y, f y * w y = 0 := by
  have hmap : ∀ y ∈ (univ : Finset Y), p y ∈ range n := fun y _ ↦ mem_range.mpr (hp y)
  rw [← sum_fiberwise_of_maps_to (g := p) hmap]
  refine sum_eq_zero fun a ha ↦ ?_
  by_cases h : (univ.filter fun y ↦ p y = a).Nonempty
  · obtain ⟨z, hza⟩ := h
    calc
      _ = (∑ y ∈ univ.filter (fun y ↦ p y = a), f y) * w z := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun y hy ↦ congrArg (f y * ·)
          (hc y z ((mem_filter.mp hy).2.trans (mem_filter.mp hza).2.symm))
      _ = 0 := by rw [hz a (mem_range.mp ha), zero_mul]
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]

/-- The input to the signed reflection argument follows from the original
complex spectral pair. Weights are allowed to vary between distinct mothers. -/
theorem child_sums (hs : SpectralPair A B) (hN : N = 2^D * M) (hm : Odd M) :
    ChildSums (oddMatrix A B D) (oddMatrix A B D)ᴴ (binaryRows A D) (binaryCols B D) := by
  constructor
  · intro x z hx he
    have hd := row_prefix hN x z le_rfl (fun j _ ↦ he j)
    rw [Matrix.mul_apply]
    simp_rw [entry]
    rw [sum_coe_sort B (fun y ↦ stdAddChar (y * ((↑(2^D : ℕ) : ZMod N) * (x.val - z.val))))]
    exact same_mask hN hm _ (row_zero hs x z hx) hd
  · intro i x z hi hj w hw
    let s := D - 1 - i.val
    have hD : D = i.val + (s + 1) := by dsimp [s]; omega
    have hx : x ≠ z := fun e ↦ hi (congrArg _ e)
    have hlo : 2^s ∣ (x.val - z.val).val :=
      row_prefix hN x z (by omega) fun j h ↦ hj j (by omega)
    have hhi : ¬2^(s+1) ∣ (x.val - z.val).val := by
      have hd : 2^(s+1) ∣ N := by
        rw [hN]; exact (pow_dvd_pow 2 (by omega : s + 1 ≤ D)).trans (dvd_mul_right _ _)
      rw [residue_dvd_iff hd, prefix_eq_iff_digits (by decide : 0 < 2)]
      exact fun h ↦ hi ((row_eq x z i).mpr (h s (Nat.lt_succ_self _)))
    let p := fun y : B ↦ y.val.val % 2^i.val
    apply weighted_fibres p (2^i.val) _ w (fun y ↦ Nat.mod_lt _ (by positivity))
    · intro y t he
      have hdig := (prefix_eq_iff_digits (by decide : 0 < 2) y.val t.val i.val).mp he
      apply hw
      intro k hk
      simp only [binaryCols, mem_filter, mem_univ, true_and, hdig k.val hk]
    · intro a ha
      have h := mother_mask hN hm hD _ (row_zero hs x z hx) hlo hhi ha
      let f : ZMod N → ℂ := fun y ↦
        stdAddChar (y * ((↑(2^D : ℕ) : ZMod N) * (x.val - z.val))) *
          (1 - 2 * (if digit 2 i.val y = 1 then (1 : ℂ) else 0))
      change ∑ y ∈ B.filter (fun y ↦ y.val % 2^i.val = a), f y = 0 at h
      rw [Finset.sum_filter, ← sum_coe_sort B (fun y ↦ if y.val % 2^i.val = a then f y else 0)] at h
      rw [Finset.sum_filter]
      simpa only [p, f, entry, bit, binaryCols, mem_filter, mem_univ, true_and] using h

end A11.Binary
