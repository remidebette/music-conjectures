module

public import Cui.Triple.EndpointLift
public import Cui.Triple.EqualGram
public import Cui.Triple.CapacityRows

/-! Unbounded dyadic part and repeated middle prime, with the smaller
and larger odd primes initially present to the first power. -/

@[expose] public section

namespace TriplePriority
open Finset
variable {N p q r a c L : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- A single complete parent in the odd projection bounds every first
row population. This is a complex rank conclusion from a modular test. -/
theorem complete_parent_bound (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (ho : 2 < q) (hN : N=2^c*(q^(a+1)*L)) (hL : Odd (q^(a+1)*L))
    (hM : ¬q ∣ 2^c*L) {b : ℕ} (hb : b < q^a) (hp : (prefixSet B (q^a) b).Nonempty)
    (hc : CompleteChildren B q a L b) (u : ℕ) :
    q * (prefixSet A q u).card ≤ A.card := by
  have he : N = q^(a+1)*(2^c*L) := hN.trans (mul_left_comm ..)
  let l : Fin q := ⟨0,hq.pos⟩
  apply equal_gram_bound hs hq he hM u hb l (card_pos.mpr (sparse_children_nonempty hc hp l))
  obtain ⟨w,hw⟩ := exists_binary_root hL
  intro i j
  apply end_child_lift hs hm hq ho he hM hN hL u hb i j hw
  intro x y hxy
  exact complete_child_rows hq hN hM hb hc w hw x.val y.val hxy i j

/-- With p and r single, the sparse class forces complete column
children at one parent. Equal compression then rules out the small class. -/
theorem no_bad_single_smallest (h : BadMiddle A B p q r (a+1))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N=2^c*(q^(a+1)*(p*r))) : False := by
  have h2 := hp2.trans hpq
  have hopp := hp.odd_of_ne_two hp2.ne'
  have hopq := hq.odd_of_ne_two h2.ne'
  have hopr := hr.odd_of_ne_two (h2.trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hopp.mul hopq).mul hopr
  have hL : Odd (q^(a+1)*(p*r)) := hopq.pow.mul (hopp.mul hopr)
  have hM : ¬q ∣ 2^c*(p*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr h2.ne').pow_right c).mul_right
      (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<B.card by
    rw [← h.pair.1,h.size];exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  let b := y.val % q^a
  have hb : b < q^a := Nat.mod_lt _ (pow_pos hq.pos a)
  have hn : (prefixSet B (q^a) b).Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have hc := bad_middle_children h hp hq hr hp2 hpq hqr hN hb
  have hsize : A.card = q*(p*r) := h.size.trans (by ring)
  have hle (i : Fin q) : (prefixSet A q i.val).card ≤ p*r := by
    have hh := complete_parent_bound h.pair hm hq h2 hN hL hM hb hn hc i.val
    rw [hsize] at hh
    exact Nat.le_of_mul_le_mul_left hh hq.pos
  obtain ⟨i,u,_,hup,hi,_,_⟩ := h.sparse.small
  have hsum : (∑ j : Fin q, (prefixSet A q j.val).card) < ∑ _j : Fin q, p*r := by
    apply Finset.sum_lt_sum (fun j _ ↦ hle j)
    refine ⟨i,mem_univ i,?_⟩
    rw [hi, mul_comm r u]
    exact Nat.mul_lt_mul_of_pos_right hup hr.pos
  rw [prefix_card_total A hq.pos, hsize, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact (lt_irrefl _ hsum)

/-- Unconditional family. The exponent c is independent of q, a, p and r. -/
theorem dyadic_middle (p q r c a : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2<p) (hpq : p<q) (hqr : q<r) (ha : 0<a) (N : ℕ) [NeZero N]
    (hN : N = 2^c * (q^a * (p*r))) : CommonAt N (p*q*r) := by
  induction a generalizing N with
  | zero => exact (lt_irrefl _ ha).elim
  | succ i ih =>
    by_cases hi : i=0
    · exact odd_triple_binary hp hq hr hp2 hpq hqr
        (show N=2^c*(p*q*r) by rw [hN,hi,pow_one];ring)
    let M := 2^c*(p*r)
    have hM : ¬q ∣ M := hq.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
        (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right
          ((Nat.coprime_primes hq hr).mpr hqr.ne)))
    have he : N=q^(i+1)*M := hN.trans (mul_left_comm ..)
    have hf : N=q*(q^i*M) := by rw [he,pow_succ',mul_assoc]
    let _ : NeZero (q^i*M) := ⟨fun hz ↦ NeZero.ne N (by rw [hf,hz,mul_zero])⟩
    have hc : CommonAt (q^i*M) (p*q*r) :=
      ih (Nat.pos_of_ne_zero hi) (q^i*M) (mul_left_comm ..)
    let _ : NeZero (q^(i+1-1)*M) := ⟨by simpa using (NeZero.ne (q^i*M))⟩
    intro B hB
    apply common_end_transfer hq hf he hM hB _ hc
    rcases odd_middle_family hp hq hr hpq hqr hB he hM (by omega) hc with
      h | h | ⟨X,Y,h⟩
    · exact .inl h
    · exact .inr h
    · exact (no_bad_single_smallest h hp hq hr hp2 hpq hqr hN).elim

end TriplePriority
