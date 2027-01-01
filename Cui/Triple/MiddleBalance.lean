module

public import Cui.Triple.Middle
public import Cui.Triple.SparseCut
public import Cui.Triple.ModSibling
public import Cui.Triple.SameR

/-!
# The middle-prime balance argument

A single pair of columns with the same r-label and different q-labels
forces balance on the oriented side when there is no extra dyadic factor.
The argument permits p = 2 and any exponent on the p-axis.
-/

@[expose] public section

namespace TriplePriority

open Finset

variable {N p q r a b M : ℕ} {A B : Finset (ZMod N)}

/-- A common residue modulo p must be zero if q is coprime to p and
the sum of the q counts is divisible by p. -/
private theorem equal_mod_first (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (n : Fin q → ℕ) (hs : p ∣ ∑ i, n i) (he : ∀ i j, n i % p = n j % p) (i : Fin q) :
    p ∣ n i := by
  have hh : (∑ j, (n j : ZMod p)) = (q : ZMod p) * n i := by
    have heq : ∀ j, (n j : ZMod p) = (n i : ZMod p) :=
      fun j => (ZMod.natCast_eq_natCast_iff _ _ p).mpr (he j i)
    simp_rw [heq]
    simp
  apply ((Nat.coprime_primes hp hq).mpr hpq.ne).dvd_of_dvd_mul_left
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← hh, ← Nat.cast_sum,
    ZMod.natCast_eq_zero_iff]
  exact hs

/-- In a sparse first class, equal sibling residues at any deeper
level imply that the class size itself is divisible by p. -/
theorem sparse_first_dvd {h : ℕ} (hq : 0 < q) (hh : 1 ≤ h) (hlt : h < a)
    (he : ∀ z < q^h, ∀ i j : Fin q,
      (prefixSet A (q^(h+1)) (z+i.val*q^h)).card % p =
      (prefixSet A (q^(h+1)) (z+j.val*q^h)).card % p)
    (i : Fin q)
    (hsp : ((prefixSet A q i.val).image (fun x => x.val % q^a)).card < q) :
    p ∣ (prefixSet A q i.val).card := by
  have hd := dvd_pow_self q (show h ≠ 0 by omega)
  rw [prefix_card_refine A hd i.val]
  apply dvd_sum
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hz' := Nat.mod_lt x.val (pow_pos hq h)
  have hlow : x.val % q^h % q = i.val :=
    (Nat.mod_mod_of_dvd x.val hd).trans (mem_filter.mp hx).2
  obtain ⟨j,hj⟩ := sparse_missing_sibling A hq hh hlt hz' (by rwa [hlow])
  rw [prefix_card_children A hq hz']
  apply dvd_sum
  intro k _
  rw [Nat.dvd_iff_mod_eq_zero, he _ hz' k j, hj, card_empty, Nat.zero_mod]

/-- The arithmetic step. A single level of sibling congruences suffices,
and the endpoint divisibility is imposed only at the exact q-labels. -/
theorem balance_of_sibling_mod (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hm : A.card = p*q*r) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hLeaf : ∀ z, r ∣ (prefixSet A (q^a) z).card)
    (he : ∃ h < a, ∀ z < q^h, ∀ i j : Fin q,
      (prefixSet A (q^(h+1)) (z+i.val*q^h)).card % p =
      (prefixSet A (q^(h+1)) (z+j.val*q^h)).card % p) :
    (∀ i : Fin q, (prefixSet A q i.val).card = p*r ∧
      ((prefixSet A q i.val).image (fun x => x.val % q^a)).card < q) ∧
      ¬ FullParent A q (a-1) := by
  let n := fun i : Fin q => (prefixSet A q i.val).card
  have sn : ∑ i, n i = p*q*r := (prefix_card_total A hq.pos).trans hm
  have hdiv := dvd_pow_self q (show a ≠ 0 by omega)
  have lo (i : Fin q) : p*r ≤ n i := by
    have hri : r ∣ n i := prefix_dvd_of_leaf_dvd hdiv hLeaf i.val
    by_contra! hi
    have hpi : p ∣ n i := by
      obtain ⟨h,hlt,he⟩ := he
      by_cases hh : h = 0
      · subst h
        have heq : ∀ i j, n i % p = n j % p := by
          simpa [n] using he 0 (by simp)
        exact equal_mod_first hp hq hpq n (by rw [sn,mul_assoc]; exact dvd_mul_right _ _) heq i
      obtain ⟨u,hu⟩ := hri
      have hu' : u < p := by
        rw [hu, mul_comm r] at hi
        exact (Nat.mul_lt_mul_right hr.pos).mp hi
      exact sparse_first_dvd hq.pos (by omega : 1 ≤ h) hlt he i
        ((prefix_label_bound hdiv hr.pos hLeaf i.val hu).trans_lt (hu'.trans hpq))
    exact hi.not_ge (Nat.le_of_dvd (hA i)
      (((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_dvd_of_dvd_of_dvd hpi hri))
  have eq (i : Fin q) : n i = p*r := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (lo i)
    have hlt : (∑ _j : Fin q, p*r) < ∑ j, n j :=
      sum_lt_sum (fun j _ => lo j) ⟨i,mem_univ i,h⟩
    rw [sn,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc,mul_comm q p] at hlt
    exact lt_irrefl _ hlt
  have hsp (i : Fin q) : ((prefixSet A q i.val).image (fun x => x.val % q^a)).card < q :=
    (prefix_label_bound hdiv hr.pos hLeaf i.val ((eq i).trans (mul_comm p r))).trans_lt hpq
  refine ⟨fun i => ⟨eq i,hsp i⟩,?_⟩
  rintro ⟨z,hz,hf⟩
  obtain ⟨j,hj⟩ := sparse_missing_sibling A hq.pos (by omega : 1 ≤ a-1)
    (by omega : a-1+1 ≤ a) hz (hsp ⟨z%q,Nat.mod_lt z hq.pos⟩)
  exact (hf j).ne' (card_eq_zero.mpr hj)

variable [NeZero N]

/-- Exact leaf divisibility without assuming any branching past the first digit. -/
theorem oriented_middle_leaf_dvd (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hB : FullFirst B q)
    (ho : ∀ i : Fin q, r ∣ (prefixSet A q i.val).card) :
    ∀ z, r ∣ (prefixSet A (q^a) z).card := by
  let n := fun i : Fin q => (prefixSet A q i.val).card
  let k := fun j : Fin q => (prefixSet B q j.val).card
  have sn : ∑ i, n i = p*q*r := (prefix_card_total A hq.pos).trans hm
  have sk : ∑ i, k i = p*q*r := (prefix_card_total B hq.pos).trans (hs.1.symm.trans hm)
  refine Star.exact_multiple hq hr hpq hqr n k
    (fun z => (prefixSet A (q^a) z).card) hA hB sn sk ho ?_ ?_
  · intro i j
    exact hm ▸ spectral_first_dvd hs hq hN hM ha i j
  · intro z j
    exact hm ▸ spectral_leaf_first_dvd hs hq (hp.two_le.trans_lt hpq) hN hM
      (by omega) z j

/-- For a modulus with exactly the three possible prime axes, first
q-digits are balanced on the r-divisible side, and its last q-digit
has no full parent. This includes the even cardinality case p = 2. -/
theorem middle_balance (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = q^a*(p^b*r)) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hB : FullFirst B q)
    (ho : ∀ i : Fin q, r ∣ (prefixSet A q i.val).card) :
    (∀ i : Fin q, (prefixSet A q i.val).card = p*r ∧
      ((prefixSet A q i.val).image (fun x => x.val % q^a)).card < q) ∧
      ¬ FullParent A q (a-1) := by
  have hM : ¬ q ∣ p^b*r := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right b).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne))
  obtain ⟨u,hu,v,hv,he,hne⟩ := same_r_pair hs hp hq hr hpq hqr hm hN ha
  exact balance_of_sibling_mod hp hq hr hpq hqr hm ha hA
    (oriented_middle_leaf_dvd hs hp hq hr hpq hqr hm hN hM ha hA hB ho)
    (spectral_sibling_mod_of_same_r hs hp hq hr hpq hqr hN hu hv he hne)

end TriplePriority
