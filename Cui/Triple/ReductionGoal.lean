module

public import Cui.Triple.Restrict
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Reduction to the supported primes

An odd prime outside the cardinality is removed only through the supplied
common-complement theorem. No assumption on divisibility of the original
modulus by the cardinality is used. A subgroup restriction then ensures
that the three named primes may be given positive exponents.
-/

@[expose] public section

namespace TriplePriority
open Finset

/-- The residual family, allowing any or all of p,q,r to be absent. -/
def TripleGeneralCoreGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    ∀ c a b n : ℕ, (p = 2 → c = 0) →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r^n → CommonAt N (p*q*r)

/-- Positive exponents for the three primes and an unrestricted extra
dyadic factor for odd cardinality. When p = 2 its exponent is a. -/
def TripleCoreGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    ∀ c a b n : ℕ, (p = 2 → c = 0) → 0 < a → 0 < b → 0 < n →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r^n → CommonAt N (p*q*r)

/-- The elementary induction on the modulus is independent of cardinality.
The input theorem must lift a single complement for the whole family. -/
theorem common_of_supported_primes
    (hremove : ∀ (N M l d m : ℕ) [NeZero N] [NeZero M],
      l.Prime → 2 < l → N = l^d * M → ¬ l ∣ M → ¬ l ∣ m → CommonAt M m → CommonAt N m)
    (m : ℕ)
    (hbase : ∀ (N : ℕ) [NeZero N],
      (∀ l : ℕ, l.Prime → 2 < l → l ∣ N → l ∣ m) → CommonAt N m) :
    ∀ (N : ℕ) [NeZero N], CommonAt N m := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN
    by_cases hs : ∀ l : ℕ, l.Prime → 2 < l → l ∣ N → l ∣ m
    · exact hbase N hs
    push Not at hs
    obtain ⟨l,hl,hl2,hlN,hlm⟩ := hs
    obtain ⟨d,M,hM,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) l hl.ne_one
    have hd : d ≠ 0 := by
      intro hz
      rw [hz, pow_zero, one_mul] at he
      exact hM (he ▸ hlN)
    have hMpos := Nat.pos_of_dvd_of_pos ((dvd_mul_left M _).trans he.symm.dvd) (NeZero.pos N)
    let _ : NeZero M := ⟨hMpos.ne'⟩
    have hlt : M < N := by
      have hlt' := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hd hl.one_lt) hMpos
      rwa [one_mul, ← he] at hlt'
    exact hremove N M l d m hl hl2 he hM hlm (ih M hlt)

/-- A modulus with no unused odd prime has the required power factorisation. -/
theorem triple_core_factorization {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : ∀ l : ℕ, l.Prime → 2 < l → l ∣ N → l ∣ p*q*r) :
    ∃ c a b n : ℕ, (p = 2 → c = 0) ∧ N = 2^c * p^a * q^b * r^n := by
  have hs : N.primeFactors ⊆ ({2,p,q,r} : Finset ℕ) := by
    intro l hl
    obtain ⟨hl,hlN,_⟩ := Nat.mem_primeFactors.mp hl
    simp only [mem_insert,mem_singleton]
    by_cases he : l = 2
    · exact Or.inl he
    have hm := h l hl (lt_of_le_of_ne hl.two_le (Ne.symm he)) hlN
    simp only [hl.dvd_mul, hp.dvd_iff_eq hl.ne_one, hq.dvd_iff_eq hl.ne_one,
      hr.dvd_iff_eq hl.ne_one] at hm
    exact Or.inr (hm.elim (fun h => h.elim (fun e => .inl e.symm)
      (fun e => .inr (.inl e.symm))) fun e => .inr (.inr e.symm))
  have he : N = ∏ l ∈ ({2,p,q,r} : Finset ℕ), l ^ N.factorization l := by
    refine (Nat.prod_primeFactors_pow_factorization (NeZero.ne N)).trans (prod_subset hs ?_)
    intro l _ hl
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hl
    rw [hl,pow_zero]
  have hpout : p ∉ ({q,r} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hqr).ne]
  by_cases h2 : p = 2
  · refine ⟨0, N.factorization p, N.factorization q, N.factorization r, fun _ => rfl, ?_⟩
    rw [← h2, insert_idem, prod_insert hpout, prod_pair hqr.ne] at he
    rw [pow_zero, one_mul, mul_assoc]
    exact he
  have hout : 2 ∉ ({p,q,r} : Finset ℕ) := by
    have hq2 := hp.two_le.trans_lt hpq
    simp [Ne.symm h2, hq2.ne, (hq2.trans hqr).ne]
  refine ⟨N.factorization 2, N.factorization p, N.factorization q, N.factorization r,
    fun e => (h2 e).elim, ?_⟩
  rw [prod_insert hout, prod_insert hpout, prod_pair hqr.ne] at he
  simpa only [mul_assoc] using he

theorem triple_of_remove_and_general_core
    (hremove : ∀ (N M l d m : ℕ) [NeZero N] [NeZero M],
      l.Prime → 2 < l → N = l^d * M → ¬ l ∣ M → ¬ l ∣ m → CommonAt M m → CommonAt N m)
    (hcore : TripleGeneralCoreGoal) : TripleGoal := by
  intro p q r hp hq hr hpq hqr
  apply common_of_supported_primes hremove
  intro N hN hs
  obtain ⟨c,a,b,n,hc,he⟩ := triple_core_factorization hp hq hr hpq hqr hs
  exact hcore p q r hp hq hr hpq hqr c a b n hc N he

/-- Padding the modulus by pqr gives positive exponents even if some
primes are absent. The same restriction works for every spectral partner. -/
theorem general_core_of_core
    (hcore : TripleCoreGoal) : TripleGeneralCoreGoal := by
  intro p q r hp hq hr hpq hqr c a b n hc N hN he
  let _ : NeZero (p*q*r*N) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) (NeZero.pos N)).ne'⟩
  apply common_of_multiple (N := p*q*r*N) (k := p*q*r) rfl
  apply hcore p q r hp hq hr hpq hqr c (a+1) (b+1) (n+1) hc
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
  rw [he, pow_succ, pow_succ, pow_succ]
  ac_rfl

/-- Positive exponents at the three primes suffice after odd-prime
removal. The binary exponent remains unrestricted for odd p. -/
theorem triple_of_remove_and_core
    (hremove : ∀ (N M l d m : ℕ) [NeZero N] [NeZero M],
      l.Prime → 2 < l → N = l^d * M → ¬ l ∣ M → ¬ l ∣ m → CommonAt M m → CommonAt N m)
    (hcore : TripleCoreGoal) : TripleGoal :=
  triple_of_remove_and_general_core hremove (general_core_of_core hcore)

end TriplePriority
