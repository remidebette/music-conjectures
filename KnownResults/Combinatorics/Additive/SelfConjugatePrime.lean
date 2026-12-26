module

public import KnownResults.Combinatorics.Additive.CyclicMultiplier

/-!
# Correlations divisible by a self-conjugate prime

Let `f : ZMod w → ℤ`, and let `p` be a prime with `p ^ j = -1` modulo `w` for some `j ≥ 1`. If `p`
divides all the *correlations* `∑ x, f (x + d) * f x` of `f`, it divides all the values of `f`
(`ZMod.dvd_of_dvd_correlations`).

Such a prime is called *self-conjugate* modulo `w`, after R. J. Turyn, *Character sums and
difference sets*, Pacific J. Math. 15 (1965), 319–346, pp. 321–322. The result is after the remark
that follows his Lemma 3, p. 326, for abelian groups, with characters. The proof here is in the
group ring `ℤ[ZMod w]`: modulo `p`, the power `p ^ j` of `f` is its image `f⁻` by `x ↦ -x`, so
`f ^ (p ^ j + 1) = f f⁻ = 0`, and the ring has no nilpotent element modulo `p`.
-/

@[expose] public section

namespace ZMod

open MultiplierAux AddMonoidAlgebra

variable {w : ℕ} [NeZero w]

/-- **A self-conjugate prime that divides all the correlations of `f` divides `f`.** -/
theorem dvd_of_dvd_correlations {f : ZMod w → ℤ} {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0)
    (hpj : (p : ZMod w) ^ j = -1) (h : ∀ d, (p : ℤ) ∣ ∑ x, f (x + d) * f x) (x : ZMod w) :
    (p : ℤ) ∣ f x := by
  set F := ofFun f with hF
  -- the ring maps of `p ^ j` and `p ^ (2 j)`
  have hdil : ∀ (N : ℕ) (t : ℤ), (p : ZMod w) ^ N = t → dil ((p ^ N : ℕ) : ℤ) F = dil t F := by
    intro N t ht
    rw [hF, ofFun, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dil_single, dil_single, zsmul_eq_mul, zsmul_eq_mul, ← ht]
    push_cast
    rfl
  have h1 : (p : ℤ[ZMod w]) ∣ F * dil (-1) F := by
    choose c hc using h
    refine ⟨ofFun c, ?_⟩
    ext d
    rw [hF, coeff_mul_dil_neg, hc, ← Int.cast_natCast (R := ℤ[ZMod w]), coeff_intCast_mul,
      coeff_ofFun]
  have h2 := dvd_dil_sub_pow hp j F
  rw [hdil j (-1) (by simpa using hpj)] at h2
  -- so `F ^ (p ^ j + 1)` is 0 modulo `p`
  have h3 : (p : ℤ[ZMod w]) ∣ F ^ (p ^ j + 1) := by
    have := h1.sub (h2.mul_left F)
    convert this using 1
    ring
  have h4 := dvd_dil_sub_pow hp (j + j) F
  rw [hdil (j + j) 1 (by rw [pow_add, hpj]; simp), dil_one] at h4
  have h5 : p ^ j + 1 ≤ p ^ (j + j) := by
    have : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow hj p)
    rw [pow_add]
    nlinarith
  obtain ⟨c, hc⟩ := (dvd_sub_left (h3.trans (pow_dvd_pow F h5))).1 h4
  have h6 := congrArg (fun z => z.coeff x) hc
  simp only [hF, coeff_ofFun] at h6
  rw [h6, ← Int.cast_natCast (R := ℤ[ZMod w]), coeff_intCast_mul]
  exact dvd_mul_right _ _

end ZMod
