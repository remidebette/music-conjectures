module

public import Cui.Triple.LastCases

/-!
# Cross-block support on the largest-prime axis

Rows in distinct first q-classes are orthogonal on each first q-class of
the columns. Such a class misses at least one r-label when the column
r-label determines the first q-digit. Comparison with this empty child
forces separate orthogonality on every r-slice of the class.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- A single complex zero with nontrivial prime component vanishes on
each slice if one slice is empty. No spectral pair on S is assumed. -/
theorem missing_prime_slice_zero (hr : r.Prime) (hN : N = r*M) (hM : ¬ r ∣ M)
    (S : Finset (ZMod N)) {u : ZMod N} (hu : mask S u = 0) (hd : ¬ r ∣ u.val)
    {l : ℕ} (hl : l < r) (hem : prefixSet S r l = ∅) (k : ℕ) (hk : k < r) :
    mask (prefixSet S r k) u = 0 := by
  have hv : mask S (-u) = 0 := mask_eq_zero_of_order S hu (addOrderOf_neg _)
  have hrd := (dvd_mul_right r M).trans hN.symm.dvd
  have hv' : ¬r ∣ (-u).val := by
    rw [← natCast_eq_zero_iff, ← map_natCast (castHom hrd (ZMod r)), natCast_zmod_val,
      map_neg, neg_eq_zero]
    rw [← natCast_eq_zero_iff, ← map_natCast (castHom hrd (ZMod r)), natCast_zmod_val] at hd
    exact hd
  have h := mask_reflected_product (s := 0) (t := 0) hr
    (by simpa using hN : N = r^(0+1)*(r^0*M)) hM hu hv (by simpa using hd) (by simpa using hv')
    (by simp) (a := 0) (by simp) ⟨k,hk⟩ ⟨l,hl⟩
  simp only [zero_add,pow_one,pow_zero,mul_one,hem,
    show mask (∅ : Finset (ZMod N)) u = 0 by simp [mask],zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact h
  exact mask_eq_zero_of_order _ h (addOrderOf_neg _).symm

theorem r_support (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (_ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r)))
    (hpar : ∀ u ∈ B, ∀ v ∈ B, u.val%r = v.val%r → u.val%q^(b-1) = v.val%q^(b-1)) :
    ∀ k < r, ∀ x ∈ A, ∀ y ∈ A, x.val%q ≠ y.val%q → x.val%r ≠ y.val%r →
      mask (prefixSet B r k) (x-y) = 0 := by
  intro k hk x hx y hy hqxy hrxy
  by_cases hn : (prefixSet B r k).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn,mask]
  obtain ⟨u,hu⟩ := hn
  obtain ⟨hu,huk⟩ := mem_filter.mp hu
  have low (v) (hv : v ∈ B) (z) (hz : z ∈ B) (he : v.val%r = z.val%r) :
      v.val%q = z.val%q := by
    have hd := dvd_pow_self q (show b-1 ≠ 0 by omega)
    rw [← Nat.mod_mod_of_dvd v.val hd, hpar v hv z hz he, Nat.mod_mod_of_dvd z.val hd]
  let S := prefixSet B q (u.val % q)
  have heq : prefixSet B r k = prefixSet S r k := by
    ext z
    simp only [S,prefixSet,mem_filter]
    constructor
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,low z hz u hu (he.trans huk.symm)⟩,he⟩
    exact fun h => ⟨h.1.1,h.2⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin q, u.val%q ≠ j.val := by
    by_cases he : u.val%q = 0
    · exact ⟨⟨1,hq.one_lt⟩,he ▸ Nat.zero_ne_one⟩
    exact ⟨⟨0,hq.pos⟩,he⟩
  obtain ⟨v,hv⟩ := card_pos.mp (h.middle.first_right j)
  obtain ⟨hv,hjv⟩ := mem_filter.mp hv
  have hem : prefixSet S r (v.val%r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hzu⟩ := mem_filter.mp hz
    exact hj (hzu.symm.trans ((low z hz v hv he).trans hjv))
  let R := 2^c*(q^b*p^a)
  let Q := 2^c*(p^a*r)
  have hR : N = r*R := hN.trans (by unfold R; ac_rfl)
  have hQ : N = q^1*(q^(b-1)*Q) := by
    rw [← mul_assoc,← pow_add,show 1+(b-1)=b by omega]
    exact hN.trans (by unfold Q;ac_rfl)
  have hcR : ¬r ∣ R := hr.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hr Nat.prime_two).mpr ((hp2.trans hpq).trans hqr).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b).mul_right
        (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a)))
  have hcQ : ¬q ∣ Q := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have hrd := (dvd_mul_right r R).trans hR.symm.dvd
  have hqd : q^(b-1) ∣ N := (dvd_mul_of_dvd_right (dvd_mul_right _ Q) (q^1)).trans hQ.symm.dvd
  have hne : ¬q^(b-1) ∣ (x-y).val := by
    intro hd
    have hdq := dvd_pow_self q (show b-1 ≠ 0 by omega)
    exact hqxy ((residue_dvd_iff (hdq.trans hqd) x y).mp (hdq.trans hd))
  have hzero : mask B (x-y) = 0 := h.middle.pair.symm.2 _ hx _ hy
    (fun he => hqxy (by rw [he]))
  have hz : mask S (x-y) = 0 := by
    simpa only [S,pow_one] using mask_complementary hq hQ hcQ _ hzero hne (u.val%q)
      (by rw [pow_one]; exact Nat.mod_lt _ hq.pos)
  rw [heq]
  exact missing_prime_slice_zero hr hR hcR S hz ((residue_dvd_iff hrd _ _).not.mpr hrxy)
    (Nat.mod_lt v.val hr.pos) hem k hk

end TriplePriority
