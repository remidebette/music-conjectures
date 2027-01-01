module

public import Cui.A11.Routes

/-!
# Reciprocal digit phases on actual cyclic rectangles

The factor 2^D allows one argument to cover both the original complex
matrix (D = 0) and the odd-part matrix before orthogonality has been
established. The ratio is computed only when a column first enters the
larger piece. In particular it uses the *exact* reflected difference.
-/

@[expose] public section

namespace A11.Grow
open Finset ZMod AddChar TriplePriority Family Routes Binary

variable {N p q h u t v a b D : ℕ} {A B : Finset (ZMod N)}

def box (x : A) (p q h u : ℕ) : Finset A :=
  piece A (cell A x.val p q h u)

theorem mem_box {x z : A} :
    z ∈ box x p q h u ↔ z.val.val % p^h = x.val.val % p^h ∧
      z.val.val % q^u = x.val.val % q^u := by
  simp [box, piece, cell]

theorem center (x : A) (p q h u : ℕ) : x ∈ box x p q h u :=
  mem_box.mpr ⟨rfl,rfl⟩

theorem box_eq {x z : A} (hz : z ∈ box x p q h u) :
    box z p q h u = box x p q h u := by
  obtain ⟨h₁, h₂⟩ := mem_box.mp hz
  ext w
  rw [mem_box, mem_box, h₁, h₂]

theorem box_swap (x : A) (p q h u : ℕ) : box x q p u h = box x p q h u := by
  ext w
  rw [mem_box, mem_box, and_comm]

theorem box_zero (x : A) (p q : ℕ) : box x p q 0 0 = univ := by
  ext w
  simp [mem_box, Nat.mod_one]

def label (hp : p.Prime) (h : ℕ) (z : A) : Fin p :=
  ⟨digit p h z.val, Nat.mod_lt _ hp.pos⟩

theorem refine_box (hp : p.Prime) {x z : A} (hz : z ∈ box x p q h u) :
    box z p q (h+1) u =
      (box x p q h u).filter (fun w ↦ label hp h w = label hp h z) := by
  rw [← box_eq hz]
  ext w
  rw [mem_filter, mem_box, mem_box, Fin.ext_iff]
  have he := (child_residue_iff hp.pos (Nat.mod_lt z.val.val (pow_pos hp.pos h))
    z.val.val (label hp h z)).mpr ⟨rfl,rfl⟩
  rw [he, child_residue_iff hp.pos (Nat.mod_lt z.val.val (pow_pos hp.pos h))]
  exact ⟨fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem box_sub (hp : p.Prime) (x : A) (q h u : ℕ) :
    box x p q (h+1) u ⊆ box x p q h u := by
  rw [refine_box hp (center x p q h u)]
  exact filter_subset _ _

variable [NeZero N]

private theorem same_product (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hd : p^h * q^u ∣ N) {x z : A} (hz : z ∈ box x p q h u) :
    p^h * q^u ∣ (z.val - x.val).val := by
  rw [residue_dvd_iff hd]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    ((((Nat.coprime_primes hp hq).mpr ne).pow_left h).pow_right u)).mp (mem_box.mp hz)

/-- Knowing all retained digits singles out the point by injectivity
on the odd quotient only. No orthogonality of the quotient is used. -/
theorem box_full [NeZero (p^a * q^b)] (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hd : p^a * q^b ∣ N)
    (hi : Set.InjOn (ZMod.castHom hd (ZMod (p^a * q^b))) (A : Set (ZMod N)))
    (x : A) : box x p q a b = {x} := by
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    have he := same_product hp hq ne hd hz
    let π := ZMod.castHom hd (ZMod (p^a * q^b))
    have h : π (z.val - x.val) = 0 := by
      rw [← natCast_zmod_val (z.val - x.val), map_natCast, natCast_eq_zero_iff]
      exact he
    rw [map_sub, sub_eq_zero] at h
    exact Subtype.ext (hi z.property x.property h)
  · rintro rfl
    exact center _ _ _ _ _

private theorem pow_eq {ω : ℂ} (hw : ω^p = 1) {i j : ℕ}
    (h : (i : ZMod p) = (j : ZMod p)) : ω^i = ω^j := by
  have hr (n : ℕ) : ω^(n % p) = ω^n := by
    conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hw, one_pow, mul_one]
  rw [← hr i, ← hr j, (ZMod.natCast_eq_natCast_iff' _ _ _).mp h]

/-- Undo the fixed q-axis unit in the digit permutation. -/
private theorem root_untwist (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (u : ℕ)
    {θ : ℂ} (hne : θ ≠ 1) (ht : θ^p = 1) :
    ∃ ω : ℂ, ω ≠ 1 ∧ ω^p = 1 ∧ ω^(q^u) = θ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hc := (((Nat.coprime_primes hp hq).mpr ne).symm.pow_left u)
  obtain ⟨d,hd⟩ := ((ZMod.isUnit_iff_coprime (q^u) p).mpr hc).exists_right_inv
  have h : (θ ^ d.val) ^ (q^u) = θ := by
    rw [← pow_mul, Nat.mul_comm]
    refine (pow_eq ht (j := 1) ?_).trans (pow_one _)
    rw [Nat.cast_mul, natCast_zmod_val, Nat.cast_one]
    exact hd
  exact ⟨θ^d.val, fun e ↦ hne (by rw [← h, e, one_pow]),
    by rw [← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow], h⟩

theorem phase (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hN : N = 2^D * (p^(h+t+1) * q^(u+v))) (x : A) (y : B) :
    Tree.Phase (oddMatrix A B D) y (box x p q h u)
      (box y p q (t+1) v) (box y p q t v) (label hp h) := by
  intro z hz hn
  let m := p^h * q^u
  let k : ZMod N := ↑(2^D : ℕ)
  let r := k * (z.val - y.val)
  have he : N = (p^(t+1)*q^v) * ((2^D)*m) := by
    unfold m
    rw [hN, Nat.add_assoc, pow_add p, pow_add q]
    ac_rfl
  have he' : N = (p^t*q^v) * ((p*2^D)*m) := by
    rw [he, pow_succ]
    ac_rfl
  have hd : p^(t+1)*q^v ∣ N := by rw [he]; exact dvd_mul_right _ _
  have hd' : p^t*q^v ∣ N := by rw [he']; exact dvd_mul_right _ _
  have hm : p^h*q^u ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hh : p^(h+1) ∣ N := by
    rw [hN]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : h+1 ≤ h+t+1)) _) _
  have hdiff : ¬ p^(t+1)*q^v ∣ (z.val-y.val).val := by
    rw [residue_dvd_iff hd]
    intro e
    exact hn (mem_box.mpr ((Nat.modEq_and_modEq_iff_modEq_mul
      ((((Nat.coprime_primes hp hq).mpr ne).pow_left (t+1)).pow_right v)).mpr e))
  let θ := stdAddChar ((m : ZMod N) * r)
  have ht : θ^p = 1 := by
    unfold θ r k
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
      mul_right_comm (p : ZMod N) (m : ZMod N) (↑(2^D : ℕ) : ZMod N)]
    rw [← Nat.cast_mul, ← Nat.cast_mul,
      (step_mul_eq_zero_iff he' _).mpr (same_product hp hq ne hd' hz), map_zero_eq_one]
  have htne : θ ≠ 1 := by
    unfold θ r k
    rw [← map_zero_eq_one (stdAddChar (N := N)), Ne, ZMod.injective_stdAddChar.eq_iff,
      ← mul_assoc, mul_comm (m : ZMod N), ← Nat.cast_mul, step_mul_eq_zero_iff he]
    exact hdiff
  obtain ⟨ω,hne,hw,hω⟩ := root_untwist hp hq ne u htne ht
  refine ⟨stdAddChar (x.val * r) / ω^(digit p h x.val),ω,hne,hw,?_⟩
  intro w hwx
  obtain ⟨n,hn'⟩ := same_product hp hq ne hm hwx
  have delta : w.val - x.val = (↑(n*m) : ZMod N) := by
    rw [Nat.mul_comm n, ← natCast_zmod_val (w.val - x.val), hn']
  have dig := digit_shift_value hp hh x.val w.val n (q^u)
    (by rw [← show w.val - x.val = (↑(n * (p^h * q^u)) : ZMod N) from delta,
      sub_add_sub_cancel, sub_self, val_zero]; exact dvd_zero _)
  have hdig : ω^(digit p h w.val) = ω^(digit p h x.val) * θ^n := by
    have heq : (↑(digit p h w.val) : ZMod p) =
        ↑(digit p h x.val + (q^u)*n) := by
      rw [Nat.cast_add, Nat.cast_mul, mul_comm _ (n : ZMod p)]
      exact dig.symm
    rw [pow_eq hw heq, pow_add, pow_mul, hω]
  have hwne : ω ≠ 0 := (IsUnit.of_pow_eq_one hw hp.ne_zero).ne_zero
  have hv : w.val * r = x.val * r + n • ((m : ZMod N) * r) := by
    rw [nsmul_eq_mul, ← mul_assoc (n : ZMod N) (m : ZMod N), ← Nat.cast_mul, ← delta, sub_mul, add_sub_cancel]
  have heq : oddMatrix A B D w z = oddMatrix A B D w y * stdAddChar (w.val * r) := by
    rw [oddMatrix, Matrix.of_apply, Matrix.of_apply, ← map_add_eq_mul]
    congr 1
    unfold r k
    ring
  rw [heq, hv, map_add_eq_mul, map_nsmul_eq_pow]
  change _ = _ * (_ * ω^(digit p h w.val))
  rw [hdig, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hwne)]

end A11.Grow


