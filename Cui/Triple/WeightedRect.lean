module

public import Cui.Triple.SymmetricChildren

/-!
# A complex rectangular difference and opposite phases

The p-child equality is first applied with a varying unit on the r-axis.
Fourier inversion on that axis then makes the difference of two p-children
constant over the r-labels. In a rectangle with only the two diagonal
corners present, their weights must be opposite.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar

variable {N p q r a b c : ℕ} [NeZero N] {F : Finset (ZMod N)}

/-- Rows with the given exact p-label and r-label. -/
def axisRow (F : Finset (ZMod N)) (p a r w k s : ℕ) : Finset (ZMod N) :=
  F.filter fun x => x.val % p^a = w + k*p^(a-1) ∧ x.val % r = s

omit [NeZero N] in
theorem axisRow_eq (F : Finset (ZMod N)) (p a r w k s : ℕ) :
    axisRow F p a r w k s = prefixSet (prefixSet F (p^a) (w+k*p^(a-1))) r s := by
  ext x
  simp only [axisRow, prefixSet, mem_filter, and_assoc]

/-- Sum a shifted frequency by residue classes when the added character
factors through that residue. -/
theorem mask_group_shift {D : ℕ} [NeZero D] (F : Finset (ZMod N))
    (z v : ZMod N) (hv : stdAddChar v ^ D = 1) :
    (∑ s : ZMod D, mask (prefixSet F D s.val) z * stdAddChar v ^ s.val) =
      mask F (z+v) := by
  unfold mask
  rw [← sum_prefix_zmod (D := D) F (fun y => stdAddChar (y*(z+v)))]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have he : stdAddChar v ^ s.val = stdAddChar v ^ y.val := by
    rw [← (show y.val % D = s.val from (mem_filter.mp hy).2)]
    exact (pow_eq_pow_mod _ hv).symm
  rw [he, ← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_add, map_add_eq_mul]

/-- The p and r coordinates are removed by multiplication by p^a r.
All other phases are retained. The assertion is in the complex field. -/
theorem weighted_rect {E : ℕ} (hp : p.Prime) (hr : r.Prime) (ha : 0 < a)
    (hN : N = p^a*(E*r)) (hpE : ¬ p ∣ E*r) (hrE : r.Coprime E)
    {u : ZMod N} (hpu : ¬ p ∣ u.val) (hru : ¬ r ∣ u.val) (hz : mask F u = 0)
    {w : ℕ} (hw : w < p^(a-1)) (k k' : Fin p) (s s' : Fin r) :
    let z := (↑(p^a*r) : ZMod N)*u
    mask (axisRow F p a r w k.val s.val) z - mask (axisRow F p a r w k'.val s.val) z =
    mask (axisRow F p a r w k.val s'.val) z - mask (axisRow F p a r w k'.val s'.val) z := by
  intro z
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let v := (↑(p^a*E) : ZMod N)*u
  have hrN : N = r*(p^a*E) := by rw [hN]; ac_rfl
  have hD : r ∣ N := (dvd_mul_right _ _).trans hrN.symm.dvd
  have hω : IsPrimitiveRoot (stdAddChar v) r := by
    have ho := order_of_step hD
    rw [show N / r = p^a*E by rw [hrN, Nat.mul_div_cancel_left _ hr.pos]] at ho
    have h : IsPrimitiveRoot (stdAddChar (↑(p^a*E) : ZMod N)) r :=
      ho ▸ primitive_value (↑(p^a*E) : ZMod N)
    have he := h.pow_of_coprime u.val (hr.coprime_iff_not_dvd.mpr hru).symm
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at he
    exact he
  let C (i : Fin p) := prefixSet F (p^a) (w+i.val*p^(a-1))
  let f (t : ZMod r) := mask (prefixSet (C k) r t.val) z - mask (prefixSet (C k') r t.val) z
  have hsum (ξ : ℂ) (hξ : IsPrimitiveRoot ξ r) : ∑ t : ZMod r, f t * ξ^t.val = 0 := by
    obtain ⟨i, _, hi, rfl⟩ := hω.isPrimitiveRoot_iff.mp hξ
    have hc : (r+i*E).Coprime (E*r) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_add_mul_right_left, Nat.coprime_self_add_left]
      exact ⟨hrE, hi.mul_left hrE.symm⟩
    have he := dephased_children hp ha hN hpE hc hpu hz hw k k'
    have hfreq : (↑(p^a*(r+i*E)) : ZMod N)*u = z + i • v := by
      unfold z v
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [hfreq] at he
    rw [← map_nsmul_eq_pow] at hξ ⊢
    simp only [f, sub_mul, sum_sub_distrib, mask_group_shift _ z _ hξ.pow_eq_one]
    exact sub_eq_zero.mpr he
  have he := Children.siblings (s := 0) hr (by simp) (NeZero.ne (r : ℂ)) hω f hsum
    0 s.val s'.val
  simp only [zero_add, pow_zero, mul_one, f, ZMod.val_cast_of_lt s.isLt,
    ZMod.val_cast_of_lt s'.isLt] at he
  simp only [axisRow_eq]
  exact he

omit [NeZero N] in
private theorem axisRow_singleton (hinj : ∀ x ∈ F, ∀ u ∈ F,
    x.val % p^a = u.val % p^a → x.val % r = u.val % r → x = u)
    {x : ZMod N} (hx : x ∈ F) {w k : ℕ} (hk : x.val % p^a = w+k*p^(a-1)) :
    axisRow F p a r w k (x.val%r) = {x} := by
  ext y
  rw [axisRow, mem_filter, mem_singleton]
  exact ⟨fun h => hinj y h.1 x hx (h.2.1.trans hk.symm) h.2.2,
    fun h => h.symm ▸ ⟨hx,hk,rfl⟩⟩

omit [NeZero N] in
private theorem axisRow_missing {x u : ZMod N} {w k : ℕ}
    (hk : x.val % p^a = w+k*p^(a-1))
    (hempty : ∀ v ∈ F, v.val % p^a = x.val % p^a → v.val % r ≠ u.val % r) :
    axisRow F p a r w k (u.val%r) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hF, hpv, hrv⟩ := mem_filter.mp hv
  exact hempty v hF (hpv.trans hk.symm) hrv

set_option maxHeartbeats 650000 in
/-- A single fixed phase parameter works simultaneously for every tested
column pair. When the q-label is fixed on F, this parameter has only a
binary component. -/
theorem weighted_opposite (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (_hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r)))
    (hinj : ∀ x ∈ F, ∀ u ∈ F,
      x.val % p^a = u.val % p^a → x.val % r = u.val % r → x = u)
    {x u : ZMod N} (hx : x ∈ F) (hu : u ∈ F)
    (hw : x.val % p^(a-1) = u.val % p^(a-1))
    (_hpne : x.val % p^a ≠ u.val % p^a) (_hrne : x.val % r ≠ u.val % r)
    (hempty : ∀ v ∈ F, v.val % p^a = x.val % p^a → v.val % r ≠ u.val % r)
    (hempty' : ∀ v ∈ F, v.val % p^a = u.val % p^a → v.val % r ≠ x.val % r) :
    ∃ θ : ZMod N, ∀ y z : ZMod N, y.val % p ≠ z.val % p → y.val % r ≠ z.val % r →
      mask F (y-z) = 0 → stdAddChar (θ*(y-z)) = -1 := by
  let E := 2^c*q^b
  have he : N = p^a*(E*r) := by unfold E; rw [hN]; ac_rfl
  have hpE : ¬ p ∣ E*r := hp.coprime_iff_not_dvd.mp
    (((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
      (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b)).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  have hrE : r.Coprime E :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr ((hp2.trans hpq).trans hqr).ne').pow_right c).mul_right
      (((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b)
  have hpN : p ∣ N := (dvd_pow_self p (by omega : a ≠ 0)).trans
    ((dvd_mul_right _ _).trans he.symm.dvd)
  have hrN : r ∣ N := (dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans he.symm.dvd
  let w := x.val % p^(a-1)
  have hlt : w < p^(a-1) := Nat.mod_lt _ (pow_pos hp.pos _)
  let k (v : ZMod N) : Fin p := ⟨v.val / p^(a-1) % p, Nat.mod_lt _ hp.pos⟩
  have hlabel (v : ZMod N) (hv : v.val % p^(a-1) = w) :
      v.val % p^a = w+(k v).val*p^(a-1) := by
    have hd := (child_residue_iff hp.pos hlt v.val (k v)).mpr ⟨hv, rfl⟩
    rwa [Nat.sub_add_cancel (show 1 ≤ a by omega)] at hd
  have hx' := hlabel x rfl
  have hu' := hlabel u hw.symm
  let s (v : ZMod N) : Fin r := ⟨v.val % r, Nat.mod_lt _ hr.pos⟩
  refine ⟨(↑(p^a*r) : ZMod N)*(x-u), ?_⟩
  intro y z hyp hyr hzero
  have hpu := (residue_dvd_iff hpN y z).not.mpr hyp
  have hru := (residue_dvd_iff hrN y z).not.mpr hyr
  have hrect := weighted_rect hp hr (by omega : 0 < a) he hpE hrE hpu hru hzero hlt
    (k x) (k u) (s x) (s u)
  dsimp only [s] at hrect
  rw [axisRow_singleton hinj hx hx', axisRow_singleton hinj hu hu',
    axisRow_missing hx' hempty, axisRow_missing hu' hempty'] at hrect
  simp only [mask, sum_singleton, sum_empty, sub_zero, zero_sub] at hrect
  let v := (↑(p^a*r) : ZMod N)*(y-z)
  have harg : (↑(p^a*r) : ZMod N)*(x-u)*(y-z) = x*v - u*v := by unfold v; ring
  rw [harg, sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv]
  change stdAddChar (x*v) = -stdAddChar (u*v) at hrect
  rw [hrect, neg_mul, mul_inv_cancel₀ ((primitive_value _).ne_zero (addOrderOf_pos _).ne')]

end TriplePriority
