module

public import Cui.Triple.Middle

/-!
# The largest prime for a whole family with fixed spectrum

The witnesses to full branching on the two sides need not be the same
spectral partner. A failed sparse choice on each side forces at least
one partner into one penultimate residue class, while the low classes
of the fixed spectrum all have size divisible by the largest prime.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q r d M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- If the first classes on A are full and r-divisible, a full last
parent on B already contains every column. No fullness of B at the
first digit is required. -/
theorem largest_concentrated (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = r^d*M) (hM : ¬ r ∣ M) (hd : 2 ≤ d)
    (hA : FullFirst A r) (hLast : FullParent B r (d-1))
    (ho : ∀ i : Fin r, r ∣ (prefixSet A r i.val).card) :
    ∃ z, B.card ≤ (prefixSet B (r^(d-1)) z).card := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin r, (prefixSet A r i.val).card ≤ p*q := by
    by_contra! h
    have hlt : (∑ _i : Fin r, p*q) < ∑ i : Fin r, (prefixSet A r i.val).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
    rw [prefix_card_total A hr.pos, hm, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm r] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨u,hu⟩ := ho i
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun he => (hA i).ne' (by rw [hu,he,mul_zero]))
  have hup : u < p := by
    rw [hu,mul_comm] at hi
    exact (Nat.mul_lt_mul_right hr.pos).mp (hi.trans_lt (Nat.mul_lt_mul_of_pos_left hqr hp.pos))
  have hcu : (p*q).Coprime u :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hup.not_ge (Nat.le_of_dvd hu0 h))).mul_left
      (hq.coprime_iff_not_dvd.mpr (fun h => (hup.trans hpq).not_ge (Nat.le_of_dvd hu0 h)))
  have hcr : (p*q).Coprime r :=
    ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_left
      ((Nat.coprime_primes hq hr).mpr hqr.ne)
  have hcop : (p*q).Coprime (prefixSet A r i.val).card := hu.symm ▸ hcr.mul_right hcu
  have hleaves (z : ℕ) : p*q ∣ (prefixSet B (r^d) z).card := by
    have h := spectral_leaf_first_dvd hs.symm hr (hq.two_le.trans_lt hqr) hN hM
      (by omega) z i
    rw [← hs.1,hm,mul_comm (p*q) r] at h
    exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hr.pos h)
  have hmin (z) (_ : z < r^(d-1+1)) (hz : 0 < (prefixSet B (r^(d-1+1)) z).card) :
      p*q ≤ (prefixSet B (r^(d-1+1)) z).card := by
    apply Nat.le_of_dvd hz
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hleaves z
  obtain ⟨z,_,hle⟩ := fullParent_lower hr.pos hLast hmin
  rw [mul_comm r (p*q), ← hm, hs.1] at hle
  exact ⟨z,hle⟩

/-- The choice of sparse cut is outside the quantifier over all partners.
In the third alternative the r-divisibility statement concerns B itself. -/
theorem spectral_largest_family (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hm : B.card = p*q*r)
    (hN : N = r^d*M) (hM : ¬ r ∣ M) (hd : 2 ≤ d) :
    (∀ A, SpectralPair A B → ¬ FullFirst A r ∨ ¬ FullParent B r (d-1)) ∨
    (∀ A, SpectralPair A B → ¬ FullFirst B r ∨ ¬ FullParent A r (d-1)) ∨
    (∃ A, SpectralPair A B ∧ (∃ z, A.card ≤ (prefixSet A (r^(d-1)) z).card) ∧
      ∀ i : Fin r, r ∣ (prefixSet B r i.val).card) := by
  by_cases hx : ∀ A, SpectralPair A B → ¬ FullFirst A r ∨ ¬ FullParent B r (d-1)
  · exact .inl hx
  by_cases hy : ∀ A, SpectralPair A B → ¬ FullFirst B r ∨ ¬ FullParent A r (d-1)
  · exact .inr (.inl hy)
  push Not at hx hy
  obtain ⟨X,hs,hX,hB'⟩ := hx
  obtain ⟨Y,ht,hB,hY'⟩ := hy
  have hc := Star.orient (p := p) (q := q) hr
    (fun i : Fin r => (prefixSet X r i.val).card)
    (fun j : Fin r => (prefixSet B r j.val).card)
    (fun i j => (hs.1.trans hm) ▸ spectral_first_dvd hs hr hN hM hd i j)
  rcases hc with hc | hc
  · obtain ⟨z,hz⟩ := largest_concentrated hs hp hq hr hpq hqr (hs.1.trans hm)
      hN hM hd hX hB' hc
    have hset : prefixSet B (r^(d-1)) z = B := eq_of_subset_of_card_le (filter_subset _ _) hz
    have he (i : Fin r) : z % r = i.val := by
      obtain ⟨x,hx⟩ := card_pos.mp (hB i)
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      have hz' : x.val % r^(d-1) = z := (mem_filter.mp (show x ∈ prefixSet B (r^(d-1)) z from hset.symm ▸ hx)).2
      rw [← hz', Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),hi]
    exact (Nat.zero_ne_one ((he ⟨0,hr.pos⟩).symm.trans (he ⟨1,hr.one_lt⟩))).elim
  · exact .inr (.inr ⟨Y, ht, largest_concentrated ht.symm hp hq hr hpq hqr hm
      hN hM hd hB hY' hc, hc⟩)

end TriplePriority
