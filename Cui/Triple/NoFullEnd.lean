module

public import Cui.Triple.FullEndCount
public import Cui.Triple.SemiprimeFamily
public import Cui.Triple.OddSemiprime

/-!
# Neither side of a bad middle pair has complete last p-children

The small first-q class has size ru with 0 < u < p. Completing the row
side contradicts divisibility by p. On the column side a single selection
gives a common semiprime spectrum for all p row slices. The semiprime
dichotomy applies to this whole family at once.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem bad_no_full_end (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hb : 2 ≤ b)
    (hN : N = 2^c*(p^(a+1)*(q^b*r))) :
    (¬ ∀ k < p^a, CompleteChildren A p a (q^b*r) k) ∧
    (¬ ∀ k < p^a, CompleteChildren B p a (q^b*r) k) := by
  obtain ⟨i,u,hu,hup,hi,_,_⟩ := h.sparse.small
  have hqL : q ∣ q^b*r := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hnp : ¬p ∣ (prefixSet A q i.val).card := by
    rw [hi]
    intro hd
    have hpr := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)
    exact hup.not_ge (Nat.le_of_dvd hu ((hp.dvd_mul.mp hd).resolve_left hpr))
  have hnq : ¬q ∣ (prefixSet A q i.val).card := by
    rw [hi]
    intro hd
    have hqr' := hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hr).mpr hqr.ne)
    exact (hup.trans hpq).not_ge (Nat.le_of_dvd hu ((hq.dvd_mul.mp hd).resolve_left hqr'))
  constructor
  · intro hc
    exact hnp (full_end_prefix_dvd hp hc hqL i.val)
  intro hc
  let f : ℕ → Fin p := fun _ => ⟨0,hp.pos⟩
  let H := chosenChildren B p a f
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have hodd : Odd (p^(a+1)*(q^b*r)) := hpo.pow.mul (hqo.pow.mul hro)
  have hP : ¬p ∣ 2^c*(q^b*r) := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
        ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)))
  have hsize : H.card = q*r := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    calc
      _ = B.card := (full_end h.pair hm hp hN hodd hP hc f).1
      _ = p*q*r := h.pair.1.symm.trans h.size
      _ = _ := by ac_rfl
  have hfull : FullFirst H q := full_end_fullFirst hp hc hqL f h.first_right
  have hslice (j : Fin p) : SpectralPair (prefixSet A p j.val) H :=
    (full_end_pair h.pair hm hp hN hodd hP hc f j).symm
  let M := 2^c*(p^(a+1)*r)
  have hN' : N = q^b*M := by unfold M; rw [hN]; ac_rfl
  have hQ : ¬q ∣ M := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right (a+1)).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have hM : 0 < M := Nat.pos_of_ne_zero fun e => hQ (e ▸ dvd_zero q)
  let _ : NeZero (q^(b-1)*M) := ⟨(Nat.mul_pos (pow_pos hq.pos _) hM).ne'⟩
  have hsm : CommonAt (q^(b-1)*M) (q*r) := odd_semiprime hq hr (hp2.trans hpq) hqr
  rcases semiprime_family hq hr hqr hsize hN' hQ hb hfull hsm with hd | he
  · apply hnq
    rw [prefix_card_partition A hp.pos]
    exact dvd_sum fun j _ => hd _ (hslice j) i
  · apply hnp
    rw [prefix_card_partition A hp.pos]
    have heq (j : Fin p) : (prefixSet (prefixSet A p j.val) q i.val).card = r :=
      he _ (hslice j) i
    simp only [heq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact dvd_mul_right p r

end TriplePriority
