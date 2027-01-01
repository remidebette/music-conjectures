module

public import Cui.Triple.OddMiddleFamily
public import Cui.Triple.SparseCut
public import Cui.Triple.ModSibling
public import Cui.Triple.ShiftTransfer

/-!
# The largest prime is absent from the modulus

A sparse q-class contains a nonempty exact leaf of size rα with α < p.
Two columns differing in both low digits force equal child parities on
the p-axis of that leaf. Injectivity makes these actual equalities.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Polynomial

variable {N p q r a b c k M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem fullFirst_varies (hp : p.Prime) (h : FullFirst B p) :
    ∃ x y : B, x.val.val % p ≠ y.val.val % p := by
  obtain ⟨x,hx⟩ := card_pos.mp (h ⟨0,hp.pos⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (h ⟨1,hp.one_lt⟩)
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun e => Nat.zero_ne_one (hx'.symm.trans (e.trans hy'))⟩

/-- Remove the phase attached to a fixed residue class. -/
theorem fixed_prefix_zero {D : ℕ} (hN : N = D*M) (hc : D.Coprime M)
    (u : ZMod N) (hz : mask (prefixSet A D k) u = 0) :
    mask (prefixSet A D k) ((D : ZMod N)*u) = 0 := by
  have hunit : (D+M).Coprime N := by
    rw [hN, Nat.coprime_mul_iff_right, Nat.coprime_self_add_left, Nat.coprime_add_self_left]
    exact ⟨hc.symm,hc⟩
  have hw : (D : ZMod N) * ((M : ZMod N) * u) = 0 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← hN, natCast_self, zero_mul]
  have h := mask_eq_zero_of_order _ hz (shift_unit_order _ hunit u)
  rw [Nat.cast_add, add_mul] at h
  exact prefix_unshift _ _ _ _ _ hw h

theorem full_order_after_shift (hp : p.Prime) (ha : 1 ≤ a)
    (hN : N = M*(2^c*p^a)) (hM : ¬p ∣ M)
    {u : ZMod N} (hu : ¬p ∣ u.val) :
    ∃ l, addOrderOf ((M : ZMod N)*u) = 2^l * p^a := by
  let v := (M : ZMod N)*u
  have hd : p^a ∣ N :=
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) M).trans hN.symm.dvd
  have hpN := (dvd_pow_self p (show a ≠ 0 by omega)).trans hd
  have hv : ¬p ∣ v.val := by
    unfold v
    rw [val_mul,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpN,← Nat.dvd_iff_mod_eq_zero]
    apply fun he => hu ((hp.dvd_mul.mp he).resolve_left ?_)
    rw [val_natCast,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpN,← Nat.dvd_iff_mod_eq_zero]
    exact hM
  have hlow : p^a ∣ addOrderOf v :=
    pow_dvd_order_of_val (s := 0) hp (by simpa using hd) v (by simpa using hv)
  have hhigh : addOrderOf v ∣ 2^c * p^a := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
    unfold v
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm _ M, ← hN, natCast_self, zero_mul]
  obtain ⟨j,hj⟩ := hlow
  rw [hj, mul_comm (2^c)] at hhigh
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hhigh)
  exact ⟨l,hj.trans (by rw [hl,mul_comm])⟩

/-- Vanishing of a mask with simple p-labels forces divisibility by p.
The set in this lemma need not itself be spectral. -/
theorem simple_labels_dvd (hp : p.Prime) (hp2 : 2 < p) (F : Finset (ZMod N))
    (u : ZMod N) (hmask : mask F u = 0) (hord : addOrderOf u = 2^c*p^(a+1))
    (hsimple : ∀ z, (prefixSet F (p^(a+1)) z).card ≤ 1) : p ∣ F.card := by
  let D := p^(a+1)
  let _ : NeZero D := ⟨(pow_pos hp.pos _).ne'⟩
  have ho : Odd D := (hp.odd_of_ne_two hp2.ne').pow
  obtain ⟨w,hw⟩ := exists_binary_root ho
  let K := AlgebraicClosure (ZMod 2)
  let _ : NeZero (D : K) := ⟨fun h => Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 D).mp h))⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz (ζ : K) (hζ : IsPrimitiveRoot ζ D) :
      ∑ t : ZMod D, (residueCount F t : K) * ζ^t.val = 0 := by
    apply group_by_residue hζ
    apply integral_mask_at_root hmask
    rw [hord]
    exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hζ
  rw [← prefix_card_total F (pow_pos hp.pos a)]
  apply dvd_sum
  intro z _
  let l : Fin p := ⟨0,hp.pos⟩
  have he (i : Fin p) : (prefixSet F D (z.val+i.val*p^a)).card =
      (prefixSet F D (z.val+l.val*p^a)).card := by
    have h := Children.sibling_parity hp (show D = p^(a+1) from rfl)
      (NeZero.ne (D : K)) hw (residueCount F) hz z.val i.val l.val
    have hli : z.val+i.val*p^a < D := child_lt z.isLt i
    have hll : z.val+l.val*p^a < D := child_lt z.isLt l
    rw [← Nat.cast_add,← Nat.cast_add,residueCount_prefix F hli,
      residueCount_prefix F hll] at h
    rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hsimple _)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hsimple _))] at h
  rw [prefix_card_children F hp.pos z.isLt]
  change p ∣ ∑ i : Fin p, (prefixSet F D (z.val+i.val*p^a)).card
  rw [sum_congr rfl (fun i _ => he i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact dvd_mul_right _ _


/-- A fixed exact q-label leaves no repetitions on the p-axis. -/
theorem leaf_simple_labels (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c*(q^b*p^a)) (hcop : Nat.Coprime (q^b) (p^a)) (k z : ℕ) :
    (prefixSet (prefixSet A (q^b) k) (p^a) z).card ≤ 1 := by
  let _ : NeZero (q^b*p^a) := ⟨fun e => NeZero.ne N (by rw [hN,e,mul_zero])⟩
  have hd : q^b*p^a ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have h2 : ¬2 ∣ A.card := fun h => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)
  let π := ZMod.castHom hd (ZMod (q^b*p^a))
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx,hxp⟩ := mem_filter.mp hx
  obtain ⟨hxA,hxq⟩ := mem_filter.mp hx
  obtain ⟨hy,hyp⟩ := mem_filter.mp hy
  obtain ⟨hyA,hyq⟩ := mem_filter.mp hy
  have hdv := hcop.mul_dvd_of_dvd_of_dvd
    ((residue_dvd_iff ((dvd_mul_right _ _).trans hd) x y).mpr (hxq.trans hyq.symm))
    ((residue_dvd_iff ((dvd_mul_left _ _).trans hd) x y).mpr (hxp.trans hyp.symm))
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val,
    map_sub, sub_eq_zero] at hdv
  exact spectral_inj Nat.prime_two hN h2 hs hxA hyA hdv

theorem no_largest_full_first (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c * (q^b * p^a)) (hfull : FullFirst B p) : False := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hpo := hp.odd_of_ne_two hp2.ne'
      have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
      have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
      have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
      have hqp := (Nat.coprime_primes hq hp).mpr hpq.ne'
      have hcop := (hqp.pow_left (b+1)).pow_right (a+1)
      let M := 2^c * p^(a+1)
      have hfac : N = q^(b+1) * M := hN.trans (mul_left_comm ..)
      have hM : ¬ q ∣ M := hq.coprime_iff_not_dvd.mp
        ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
          (hqp.pow_right (a+1)))
      obtain ⟨i,u,_,hup,hi,_,hsp⟩ := h.sparse.small
      obtain ⟨x,hx⟩ := card_pos.mp (h.first_left i)
      obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
      let k := x.val % q^(b+1)
      have hk : k < q^(b+1) := Nat.mod_lt _ (pow_pos hq.pos _)
      have hki : k % q = i.val :=
        (Nat.mod_mod_of_dvd _ (dvd_pow_self q (Nat.succ_ne_zero b))).trans hxi
      let F := prefixSet A (q^(b+1)) k
      have hpos : 0 < F.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxA,rfl⟩⟩
      have hle : F.card ≤ r*u := by
        rw [← hi]
        apply card_le_card
        intro w hw
        obtain ⟨hwA,hwk⟩ := mem_filter.mp hw
        refine mem_filter.mpr ⟨hwA,?_⟩
        rw [← Nat.mod_mod_of_dvd w.val (dvd_pow_self q (Nat.succ_ne_zero b)),hwk,hki]
      obtain ⟨y,z,hp',hq'⟩ := Star.vary_together
        (fun y : B => y.val.val % p) (fun y : B => y.val.val % q)
        (fullFirst_varies hp hfull) (fullFirst_varies hq h.first_right)
      have hf : N = q^(b+1)*(q^0*M) := by simpa using hfac
      have hzero : mask F (y.val-z.val) = 0 :=
        sparse_cut_zero h.pair hq hf hM (by omega) hsp y.property z.property
          (by simpa using hq') hk hki
      have hmask := fixed_prefix_zero (k := k) (A := A) hfac
        ((hq.coprime_iff_not_dvd.mpr hM).pow_left (b+1)) (y.val-z.val) hzero
      have hpN : p ∣ N :=
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_pow_self p (Nat.succ_ne_zero a)) (2^c)) (q^(b+1))).trans hfac.symm.dvd
      have hn := (residue_dvd_iff hpN y.val z.val).not.mpr hp'
      obtain ⟨l,hl⟩ := full_order_after_shift hp ha hfac
        (hp.coprime_iff_not_dvd.mp (hqp.symm.pow_right (b+1))) hn
      have hd := simple_labels_dvd hp hp2 F _ hmask hl (leaf_simple_labels h.pair hm hN hcop k)
      have hdiv : p*r ∣ F.card :=
        ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_dvd_of_dvd_of_dvd
          hd (h.sparse.leaf_dvd k)
      have hlt : r*u < p*r := by rw [mul_comm r u]; exact Nat.mul_lt_mul_of_pos_right hup hr.pos
      exact hlt.not_ge ((Nat.le_of_dvd hpos hdiv).trans hle)

theorem no_largest_zero (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (_hb : 2 ≤ b) (hN : N = 2^c * q^b) : False := by
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have hM : ¬q ∣ 2^c*1 := by
    rw [mul_one]
    exact hq.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c)
  obtain ⟨i,u,_,_,_,_,hsp⟩ := h.sparse.small
  have hn := card_pos.mp (h.first_left i)
  have he : N = 2^c*(q^b*1) := by rwa [mul_one]
  have hc := (sparse_capacity h.pair hm hq he (hqo.pow.mul odd_one) hM i.val hn hsp 0).1
  have heq : prefixSet B 1 0 = B := by simp [prefixSet,Nat.mod_one]
  rw [heq, ← h.pair.1, h.size] at hc
  have hlt : q < p*q := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  exact hlt.not_ge ((Nat.le_mul_of_pos_right (p*q) hr.pos).trans hc)

end TriplePriority
