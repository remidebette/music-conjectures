module

public import Cui.Triple.Verified
public import Cui.Triple.KeepLabels
public import Cui.Triple.NoFullEnd

/-! Reduction of the doubly repeated family to one obstruction.
The extra hypotheses on the pair below are consequences of descent. -/

@[expose] public section

namespace TriplePriority

structure CriticalPair {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) (p q r a b : ℕ) : Prop where
  middle : BadMiddle A B p q r b
  firstP : FullFirst A p ∧ FullFirst B p
  lastP : FullParent A p (a-1) ∧ FullParent B p (a-1)
  firstR : FullFirst A r ∧ FullFirst B r
  gapA : ¬∀ i < p^(a-1), CompleteChildren A p (a-1) (q^b*r) i
  gapB : ¬∀ i < p^(a-1), CompleteChildren B p (a-1) (q^b*r) i

def NoCriticalPair : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ c a b : ℕ, 0 < c → 2 ≤ a → 2 ≤ b →
    ∀ (N : ℕ) [NeZero N], N = 2^c*(p^a*(q^b*r)) →
    ∀ A B : Finset (ZMod N), ¬CriticalPair A B p q r a b

variable {N p q r c a b : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem full_ends_of_nonzero (hs : SpectralPair A B) (hp : p.Prime)
    {M : ℕ} (hN : N=p^a*M) (hM : ¬p ∣ M) (ha : 0<a)
    (h : ¬(EndZero A B p a ∨ EndZero B A p a)) :
    (FullFirst A p ∧ FullFirst B p) ∧
    (FullParent A p (a-1) ∧ FullParent B p (a-1)) := by
  have hl : ¬(¬ FullFirst A p ∨ ¬ FullParent B p (a-1)) :=
    fun he ↦ h (.inl (endZero_of_sparse hs hp hN hM ha he))
  have hr : ¬(¬ FullFirst B p ∨ ¬ FullParent A p (a-1)) :=
    fun he ↦ h (.inr (endZero_of_sparse hs.symm hp hN hM ha he))
  push Not at hl hr
  exact ⟨⟨hl.1,hr.1⟩,hr.2,hl.2⟩

/-- Descent in the smallest exponent. The premise noR is discharged by
the missing-largest-prime lemma in the final reduction. -/
theorem no_middle_of_no_critical (hn : NoCriticalPair)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2<p) (hpq : p<q) (hqr : q<r)
    (hc : 0<c) (hb : 2≤b)
    (noR : ∀ k n : ℕ, ∀ [NeZero n], n = 2^c*(q^b*p^k) →
      ∀ X Y : Finset (ZMod n), ¬BadMiddle X Y p q r b)
    (ha : 1≤a) (hN : N=2^c*(p^a*(q^b*r))) (h : BadMiddle A B p q r b) : False := by
  induction a generalizing N with
  | zero => omega
  | succ i ih =>
    have hq2 := hp2.trans hpq
    have hr2 := hq2.trans hqr
    by_cases hi : i=0
    · subst i
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      subst b
      have he : N = 2^c*(q^(j+1)*(p*r)) := by rw [hN,pow_one,Nat.succ_eq_add_one];ring
      exact no_bad_single_smallest h hp hq hr hp2 hpq hqr he
    let M := 2^c*(q^b*r)
    have hM : ¬p ∣ M := hp.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
        ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
          ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)))
    have he : N = p^(i+1)*M := hN.trans (mul_left_comm ..)
    have hd : q^b ∣ M := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hm0 : M ≠ 0 := fun he' ↦ hM (he' ▸ dvd_zero _)
    let _ : NeZero (p^(i+1-1)*M) := ⟨Nat.mul_ne_zero (pow_pos hp.pos _).ne' hm0⟩
    have hpactive : ¬(EndZero A B p (i+1) ∨ EndZero B A p (i+1)) := by
      intro hz
      obtain ⟨X,Y,hxy⟩ := compress_bad_middle h hp he hM (Nat.succ_pos i) hd hb hz
      exact ih (N:=p^(i+1-1)*M) (Nat.pos_of_ne_zero hi) (by
        rw [Nat.add_sub_cancel]; unfold M; ring) hxy
    obtain ⟨hfirst,hlast⟩ := full_ends_of_nonzero h.pair hp he hM (Nat.succ_pos i) hpactive
    let L := 2^c*(q^b*p^(i+1))
    have hL : ¬r ∣ L := hr.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hr Nat.prime_two).mpr hr2.ne').pow_right c).mul_right
        ((((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b).mul_right
          (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right (i+1))))
    have hf : N = r^1*L := by rw [hN,pow_one];unfold L;ring
    have hractive : ¬(EndZero A B r 1 ∨ EndZero B A r 1) := by
      intro hz
      let _ : NeZero (r^(1-1)*L) := ⟨Nat.mul_ne_zero (pow_pos hr.pos _).ne'
        (fun he' ↦ hL (he' ▸ dvd_zero _))⟩
      obtain ⟨X,Y,hxy⟩ := compress_bad_middle h hr hf hL (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hb hz
      exact noR (i+1) _ (by simp [L]) X Y hxy
    have hrfirst := (full_ends_of_nonzero h.pair hr hf hL (by decide) hractive).1
    obtain ⟨h1,h2⟩ := bad_no_full_end h hp hq hr hp2 hpq hqr hb hN
    exact hn p q r hp hq hr hp2 hpq hqr c (i+1) b hc (by omega) hb N hN A B
      ⟨h,hfirst,hlast,hrfirst,h1,h2⟩

theorem triple_of_no_middle
    (hbad : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
      ∀ c a b : ℕ, 0 < c → 2 ≤ a → 2 ≤ b →
      ∀ (N : ℕ) [NeZero N], N = 2^c*(p^a*(q^b*r)) →
      ∀ A B : Finset (ZMod N), ¬ BadMiddle A B p q r b) : TripleGoal := by
  apply triple_iff_double_repeat.mpr
  intro p q r hp hq hr hp2 hpq hqr c a b hc ha hb N inst hN
  suffices allb : ∀ b : ℕ, 0 < b → ∀ (N : ℕ) [NeZero N], N=2^c*(p^a*(q^b*r)) →
      CommonAt N (p*q*r) from allb b (by omega) N (by rw [hN];ring)
  intro d hd
  induction d with
  | zero => omega
  | succ j ih =>
    intro D instD hD
    by_cases hj : j=0
    · subst j
      rw [pow_one] at hD
      have hl : ¬p ∣ q*r := hp.coprime_iff_not_dvd.mp
        (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
          ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
      have ho : Odd (p^a*(q*r)) := (hp.odd_of_ne_two hp2.ne').pow.mul
        ((hq.odd_of_ne_two (hp2.trans hpq).ne').mul (hr.odd_of_ne_two
          ((hp2.trans hpq).trans hqr).ne'))
      rw [mul_assoc p q r]
      exact common_one_odd_axis hp hp2 hD hl ho
    let M := 2^c*(p^a*r)
    have he : D=q^(j+1)*M := by rw [hD]; unfold M;ring
    have hm : ¬ q ∣ M := hq.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
        ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
          ((Nat.coprime_primes hq hr).mpr hqr.ne)))
    let _ : NeZero (q^(j+1-1)*M) := ⟨Nat.mul_ne_zero (pow_pos hq.pos _).ne'
        (fun h ↦ hm (h ▸ dvd_zero _))⟩
    have hprev : CommonAt (q^(j+1-1)*M) (p*q*r) :=
      ih (Nat.pos_of_ne_zero hj) _ (by rw [Nat.add_sub_cancel]; unfold M;ring)
    intro V hv
    have hstep : D = q * (q^(j+1-1)*M) := by rw [he, Nat.add_sub_cancel, pow_succ',mul_assoc]
    apply common_end_transfer hq hstep he hm hv _ hprev
    rcases odd_middle_family hp hq hr hpq hqr hv he hm (by omega) hprev with
      l | l | ⟨X,Y,h⟩
    · exact .inl l
    · exact .inr l
    · exact (hbad p q r hp hq hr hp2 hpq hqr c a (j+1) hc ha (by omega) D hD X Y h).elim

end TriplePriority
