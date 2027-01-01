module

public import Cui.Triple.Projection
public import Cui.Triple.PrefixPhase
public import Cui.Triple.PureBound

/-!
# The phase across a reflected digit

For a fixed p-axis the root of order p is chosen once. It includes
the inverse of the coprime cofactor modulo p. Its phase is independent
of the two lower prefixes, the points, and the column digit.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar Matrix

variable {N p s t M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Digit positions start at 0, the least significant position. -/
def digit (p s : ℕ) (x : ZMod N) : ℕ := x.val / p^s % p

/-- Orthogonal projection corresponding to one column digit. -/
noncomputable def digitProj (A B : Finset (ZMod N)) (p t j : ℕ) :=
  colProj A (B.filter fun y => digit p t y = j)

omit [NeZero N] in
theorem digit_eq_mod (p s : ℕ) (x : ZMod N) :
    digit p s x = x.val % p^(s+1) / p^s := by
  rw [pow_succ, Nat.mod_mul_right_div_self]
  rfl

/-- A shift reaching the zero prefix determines the digit change. -/
theorem digit_shift_value (hp : p.Prime) (hd : p^(s+1) ∣ N)
    (x z : ZMod N) (k M : ℕ)
    (h : p^(s+1) ∣ (x-z + (↑(k*(p^s*M)) : ZMod N)).val) :
    (digit p s x : ZMod p) + k*(M : ZMod p) = ↑(digit p s z) := by
  rw [sub_add_eq_add_sub, residue_dvd_iff hd, ← ZMod.natCast_zmod_val x, ← Nat.cast_add,
    ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd] at h
  have he := congrArg (fun n => n / p^s) h
  change (x.val + k*(p^s*M)) % p^(s+1) / p^s = z.val % p^(s+1) / p^s at he
  rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
    mul_left_comm k (p^s), Nat.add_mul_div_left _ _ (pow_pos hp.pos _)] at he
  have e : (↑(x.val / p^s + k*M) : ZMod p) = ↑(z.val / p^s) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
  simp only [Nat.cast_add, Nat.cast_mul] at e
  simpa only [digit, ZMod.natCast_mod] using e

/-- Elementary phase identity after accounting for the cofactor M. -/
private theorem phase_inverse (hp : p.Prime) {η : ℂ} (hη : IsPrimitiveRoot η p)
    (v : ZMod p) (hv : (M : ZMod p) * v = 1)
    (d e j k : ℕ) (he : (d : ZMod p) + k*(M : ZMod p) = ↑e) :
    (η^(j*k))⁻¹ = (η^v.val)^(d*j) * ((η^v.val)^(e*j))⁻¹ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hh : (↑(j*k + v.val*(d*j)) : ZMod p) = ↑(v.val*(e*j)) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [← he]
    calc
      _ = (j : ZMod p)*k*(M*v) + v*(d*j) := by rw [hv, mul_one]
      _ = _ := by ring
  have hpow (u : ℕ) : η^(u % p) = η^u := by rw [hη.eq_orderOf, pow_mod_orderOf]
  have heq : η^(j*k) * η^(v.val*(d*j)) = η^(v.val*(e*j)) := by
    rw [← pow_add, ← hpow (j*k + v.val*(d*j)), ← hpow (v.val*(e*j)),
      (ZMod.natCast_eq_natCast_iff' _ _ p).mp hh]
  rw [← pow_mul, ← pow_mul]
  have hn := hη.ne_zero hp.ne_zero
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hn)).mpr
  rw [← heq, inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

/-- Express the digit mask as a sum over all its shorter parents. -/
theorem digit_mask_split (B : Finset (ZMod N)) (hp : 0 < p) (t : ℕ)
    (j : Fin p) (u : ZMod N) :
    mask (B.filter fun y => digit p t y = j.val) u =
      ∑ b ∈ range (p^t), mask (prefixSet B (p^(t+1)) (b+j.val*p^t)) u := by
  let S := B.filter fun y => digit p t y = j.val
  have hm : ∀ y ∈ S, y.val % p^t ∈ range (p^t) :=
    fun y _ => mem_range.mpr (Nat.mod_lt _ (pow_pos hp t))
  change mask S u = _
  unfold mask
  rw [← sum_fiberwise_of_maps_to (g := fun y : ZMod N => y.val % p^t) hm]
  apply sum_congr rfl
  intro b hb
  have he : (S.filter fun y => y.val % p^t = b) =
      prefixSet B (p^(t+1)) (b+j.val*p^t) := by
    ext y
    unfold S prefixSet
    rw [mem_filter, mem_filter, mem_filter, child_residue_iff hp (mem_range.mp hb)]
    simp only [digit, and_left_comm, and_comm]
  rw [he]

/-- For one reflected row difference, comparison of two children uses only
the shifts selected by the reflected support lemma. -/
private theorem digit_parent_phase (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M)
    (v : ZMod p) (hv : (M : ZMod p) * v = 1)
    (hη : IsPrimitiveRoot (stdAddChar (↑(p^t*(p^s*M)) : ZMod N)) p)
    {x z : ZMod N} (hzero : mask B (x-z) = 0)
    (hne : digit p s x ≠ digit p s z) {b : ℕ} (hb : b < p^t) (j : Fin p) :
    let ω := (stdAddChar (↑(p^t*(p^s*M)) : ZMod N)) ^ v.val
    mask (prefixSet B (p^(t+1)) (b+j.val*p^t)) (x-z) =
      ω^(digit p s x * j.val) * (ω^(digit p s z * j.val))⁻¹ *
        mask (prefixSet B (p^(t+1)) b) (x-z) := by
  intro ω
  have hd := reflected_step_dvd hN
  have hn : ¬ p^(s+1) ∣ (x-z).val := by
    intro h
    exact hne (by rw [digit_eq_mod, digit_eq_mod, (residue_dvd_iff hd _ _).mp h])
  apply mul_left_cancel₀ (show (↑(p^(t+1)) : ℂ) ≠ 0 by
    exact_mod_cast (pow_pos hp.pos (t+1)).ne')
  unfold prefixSet
  rw [mul_left_comm _ (_ * _⁻¹), residue_mask hN B _ _ (child_lt hb j),
    residue_mask hN B _ b (hb.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))),
    Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hz : mask B (x-z+↑(k*(p^s*M))) = 0
  · rw [hz,mul_zero,mul_zero,mul_zero]
  have hval := digit_shift_value hp hd x z k M
    (shift_supported hp hN hM hzero hn k hz)
  have hphase : stdAddChar (-(↑(j.val*p^t) : ZMod N)*(↑(k*(p^s*M)) : ZMod N)) =
      ω^(digit p s x*j.val) * (ω^(digit p s z*j.val))⁻¹ := by
    rw [neg_mul, map_neg_eq_inv, ← Nat.cast_mul,
      show j.val*p^t*(k*(p^s*M)) = j.val*k*(p^t*(p^s*M)) by ac_rfl,
      Nat.cast_mul (j.val*k), ← nsmul_eq_mul, map_nsmul_eq_pow]
    exact phase_inverse hp hη v hv _ _ _ _ hval
  rw [Nat.cast_add, neg_add, add_mul, map_add_eq_mul, hphase, mul_comm _ (_ * _⁻¹), mul_assoc]

/-- The same root works for all row pairs, column parents and digits.
The inverse cofactor used to construct it is taken modulo p. -/
theorem digit_phase (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^(t+1)*(p^s*M)) (hM : ¬p ∣ M) :
    ∃ ω : ℂ, IsPrimitiveRoot ω p ∧
      ∀ x z : A, digit p s x.val ≠ digit p s z.val → ∀ j : Fin p,
        digitProj A B p t j.val x z =
          ω^(digit p s x.val*j.val) * (ω^(digit p s z.val*j.val))⁻¹ *
            digitProj A B p t 0 x z := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨v,hv⟩ := ((ZMod.isUnit_iff_coprime M p).mpr
    (hp.coprime_iff_not_dvd.mpr hM).symm).exists_right_inv
  have hvp : v.val.Coprime p := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [natCast_zmod_val]
    exact IsUnit.of_mul_eq_one_right _ hv
  let η := stdAddChar (↑(p^t*(p^s*M)) : ZMod N)
  have hη : IsPrimitiveRoot η p := by
    have hN' : N = p * (p^t * (p^s*M)) := by rw [hN, pow_succ',mul_assoc]
    have hpN := (dvd_mul_right p _).trans hN'.symm.dvd
    have ho := order_of_step hpN
    rw [show N / p = p^t*(p^s*M) by rw [hN', Nat.mul_div_cancel_left _ hp.pos]] at ho
    exact ho ▸ primitive_value (↑(p^t*(p^s*M)) : ZMod N)
  let ω := η^v.val
  refine ⟨ω,hη.pow_of_coprime v.val hvp,?_⟩
  intro x z hne j
  have hzero : mask B (x.val-z.val) = 0 :=
    hs.symm.2 _ x.property _ z.property (fun h => hne (congrArg (digit p s) h))
  let zero : Fin p := ⟨0,hp.pos⟩
  change colProj A (B.filter fun y => digit p t y = j.val) x z =
    ω^(digit p s x.val*j.val) * (ω^(digit p s z.val*j.val))⁻¹ *
    colProj A (B.filter fun y => digit p t y = zero.val) x z
  rw [colProj_apply, colProj_apply, digit_mask_split B hp.pos t j,
    digit_mask_split B hp.pos t zero, mul_left_comm (_ * _⁻¹) _]
  apply congrArg ((A.card : ℂ)⁻¹ * ·)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  simpa only [zero,zero_mul,add_zero] using
    digit_parent_phase hp hN hM v hv hη hzero hne (mem_range.mp hb) j

end TriplePriority
