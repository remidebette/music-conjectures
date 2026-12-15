module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.LinearCombination

/-!
# The 3-parts of the two sandpile groups on the note clocks of `3^a` notes: first steps

Lean companion of `notes/problems/sandpile-conjecture-h.md` (Theorem H: on the note clock of
`3^a` notes with offsets `0, t, t'`, `t ≡ 1`, `t' ≡ 2 (mod 3)`, the 3-part of the triads'
sandpile group is `(a + 1, a, a)` and that of the notes' group is `(a + 1, a, a − 1)`, writing
`(i, j, k)` for `Z/3^i × Z/3^j × Z/3^k`). The sandpile groups themselves are in
`MusicConjectures/Chords/Sandpile.lean`. A **note clock** of `n` notes is `Z/n` (pitch).

What is here:

* `Sandpile.exists_injective_zmod_prod_index`: for every `p ≥ 1` and `a ≥ 1`, the group
  `(a + 1, a, a − 1)` (base `p`) embeds in `(a + 1, a, a)` as a subgroup of index `p`. With
  Theorem H and pattern 2 (`Sandpile.sameAwayFromThree`) this is what `Sandpile.OneFactorTripled`
  asks for on these note clocks.
* `Sandpile.symbol_eq_X_sq_mul`: Step 1 of the note, as a statement about integer polynomials.
  With `y` the step of the note clock, `z = y − 1` (the variable `X` below) and
  `b = 1 + y^t + y^t'`, `b* = 1 + y^-t + y^-t'`, the Laplacian symbol satisfies
  `y^(t + t') (b b* − 9) = z² R(z)` with `R(0) ≡ 6 (mod 9)`, `3 ∣ R₁` and `R₂ ≡ 1 (mod 3)`
  (`R_i` the coefficient of `z^i`). These three congruences are all that Steps 2 to 4 use of the
  offsets: by the Weierstrass preparation theorem they make `R` a unit times an Eisenstein
  quadratic.

The proof of `symbol_eq_X_sq_mul` writes `t = 3u + 1`, `t' = 3v + 2` and works modulo the ideal
`(9 z², 3 z³, z⁵)` of `ℤ[z]`, in which `y³ = 1 + d` with `d² = 0`, so `y^(3u) = 1 + u d`; the
coefficients of the final `linear_combination` were found by exact polynomial division.

Both results are ours (no source was found for them); they are elementary.
-/

@[expose] public section

namespace Sandpile

/-! ### The abstract group step: one box less is a subgroup of index `p` -/

/-- Multiplication by `k` from `ZMod m` to `ZMod n`, `n = k * m`. -/
def zmodMulHom (k m n : ℕ) (hn : n = k * m) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨(k : ℤ) • Int.castAddHom (ZMod n), by
    subst hn
    simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, Int.cast_natCast, zsmul_eq_mul,
      Int.cast_natCast]
    exact_mod_cast ZMod.natCast_self (k * m)⟩

theorem zmodMulHom_injective (k m n : ℕ) [NeZero k] [NeZero m] (hn : n = k * m) :
    Function.Injective (zmodMulHom k m n hn) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxv : x = (((x.val : ℤ)) : ZMod m) := by simp
  rw [hxv, zmodMulHom, ZMod.lift_coe] at hx
  have hx' : ((k * x.val : ℕ) : ZMod n) = 0 := by
    push_cast
    simpa using hx
  rw [ZMod.natCast_eq_zero_iff, hn] at hx'
  have hdvd : m ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos k) hx'
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  exact hdvd

/-- **One box less.** For `p ≥ 1` and `b ≥ 0`, the group `Z/p^(b+2) × Z/p^(b+1) × Z/p^b` embeds
in `Z/p^(b+2) × Z/p^(b+1) × Z/p^(b+1)` with a quotient of order `p` (the shapes
`(a + 1, a, a − 1)` and `(a + 1, a, a)` with `a = b + 1`), in the form of
`Sandpile.OneFactorTripled`. -/
theorem exists_injective_zmod_prod_index (p b : ℕ) [NeZero p] :
    ∃ f : ZMod (p ^ (b + 2)) × ZMod (p ^ (b + 1)) × ZMod (p ^ b) →+
        ZMod (p ^ (b + 2)) × ZMod (p ^ (b + 1)) × ZMod (p ^ (b + 1)),
      Function.Injective f ∧
        Nat.card ((ZMod (p ^ (b + 2)) × ZMod (p ^ (b + 1)) × ZMod (p ^ (b + 1))) ⧸ f.range) =
          p := by
  have hn : p ^ (b + 1) = p * p ^ b := by rw [pow_succ, mul_comm]
  let g := zmodMulHom p (p ^ b) (p ^ (b + 1)) hn
  have hg : Function.Injective g := zmodMulHom_injective p (p ^ b) (p ^ (b + 1)) hn
  let f := AddMonoidHom.prodMap (AddMonoidHom.id (ZMod (p ^ (b + 2))))
    (AddMonoidHom.prodMap (AddMonoidHom.id (ZMod (p ^ (b + 1)))) g)
  have hf : Function.Injective f := by
    have hfun : ⇑f = Prod.map id (Prod.map id g) := rfl
    rw [hfun]
    exact Function.injective_id.prodMap (Function.injective_id.prodMap hg)
  refine ⟨f, hf, ?_⟩
  have hcard := f.range.index_mul_card
  have hrange : Nat.card f.range = Nat.card (ZMod (p ^ (b + 2)) × ZMod (p ^ (b + 1)) ×
      ZMod (p ^ b)) :=
    (Nat.card_congr (Equiv.ofInjective f hf)).symm
  rw [hrange] at hcard
  simp only [Nat.card_prod, Nat.card_zmod] at hcard
  change f.range.index = p
  have hpos : 0 < p ^ (b + 2) * (p ^ (b + 1) * p ^ b) := by
    have := NeZero.pos p
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hcard]
  ring

/-! ### Step 1: the Laplacian symbol is `z²` times an Eisenstein-shaped series -/

/-- The polynomial identity behind Step 1, in any commutative ring where `9 x² = 3 x³ = x⁵ = 0`:
with `d = 3x + 3x² + x³` (so that `(1 + x)³ = 1 + d`), `U = 1 + u d` and `V = 1 + v d`, the
symbol is `6 x² + x⁴`. -/
theorem symbol_identity {S : Type*} [CommRing S] (x u v : S) (h9 : 9 * x ^ 2 = 0)
    (h3 : 3 * x ^ 3 = 0) (h5 : x ^ 5 = 0) :
    let d := 3 * x + 3 * x ^ 2 + x ^ 3
    let U := 1 + u * d
    let V := 1 + v * d
    (1 + (x + 1) * U + (x + 1) ^ 2 * V) * ((x + 1) ^ 2 * V + (x + 1) * U + (x + 1) ^ 3 * U * V) -
        9 * ((x + 1) ^ 3 * U * V) = 6 * x ^ 2 + x ^ 4 := by
  intro d U V
  simp only [d, U, V]
  linear_combination
    (2*v + 2*v^2 + -2*u*v + 2*u^2) * h9 +
    (4 + 27*v + 39*v^2 + 6*u + -12*u*v + 9*u*v^2 + 30*u^2 + 9*u^2*v + 2*x + 49*x*v +
      112*x*v^2 + 18*x*u + 32*x*u*v + 72*x*u*v^2 + 67*x*u^2 + 63*x*u^2*v) * h3 +
    (1 + 138*v + 561*v^2 + 63*u + 438*u*v + 783*u*v^2 + 264*u^2 + 594*u^2*v + 71*x*v +
      602*x*v^2 + 36*x*u + 712*x*u*v + 1701*x*u*v^2 + 224*x*u^2 + 1107*x*u^2*v + 19*x^2*v +
      432*x^2*v^2 + 10*x^2*u + 648*x^2*u*v + 2466*x^2*u*v^2 + 126*x^2*u^2 + 1359*x^2*u^2*v +
      2*x^3*v + 208*x^3*v^2 + 1*x^3*u + 362*x^3*u*v + 2511*x^3*u*v^2 + 46*x^3*u^2 +
      1152*x^3*u^2*v + 65*x^4*v^2 + 124*x^4*u*v + 1837*x^4*u*v^2 + 10*x^4*u^2 +
      685*x^4*u^2*v + 12*x^5*v^2 + 24*x^5*u*v + 968*x^5*u*v^2 + 1*x^5*u^2 + 283*x^5*u^2*v +
      1*x^6*v^2 + 2*x^6*u*v + 361*x^6*u*v^2 + 78*x^6*u^2*v + 91*x^7*u*v^2 + 13*x^7*u^2*v +
      14*x^8*u*v^2 + 1*x^8*u^2*v + 1*x^9*u*v^2) * h5

open Polynomial

/-- **Step 1 of Theorem H.** For `t ≡ 1` and `t' ≡ 2 (mod 3)`, with `y = X + 1`:
`(1 + y^t + y^t') (y^t' + y^t + y^(t+t')) − 9 y^(t+t') = X² R` (the left side is
`y^(t+t') (b b* − 9)`), where `R(0) ≡ 6 (mod 9)`, the coefficient of `X` in `R` is divisible by
3 and that of `X²` is `≡ 1 (mod 3)`. -/
theorem symbol_eq_X_sq_mul (t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2) :
    ∃ R : ℤ[X],
      (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) -
          9 * (X + 1) ^ (t + t') = X ^ 2 * R ∧
        R.coeff 0 ≡ 6 [ZMOD 9] ∧ 3 ∣ R.coeff 1 ∧ R.coeff 2 ≡ 1 [ZMOD 3] := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 3 * u + 1 := ⟨t / 3, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, t' = 3 * v + 2 := ⟨t' / 3, by omega⟩
  have e1 : (X + 1 : ℤ[X]) ^ (3 * u + 1) = (X + 1) * ((X + 1) ^ 3) ^ u := by
    rw [pow_succ, pow_mul, mul_comm]
  have e2 : (X + 1 : ℤ[X]) ^ (3 * v + 2) = (X + 1) ^ 2 * ((X + 1) ^ 3) ^ v := by
    rw [pow_add, pow_mul, mul_comm]
  have e3 : (X + 1 : ℤ[X]) ^ (3 * u + 1 + (3 * v + 2)) =
      (X + 1) ^ 3 * ((X + 1) ^ 3) ^ u * ((X + 1) ^ 3) ^ v := by
    rw [show 3 * u + 1 + (3 * v + 2) = 3 * u + 3 * v + 3 by ring, pow_add, pow_add, pow_mul,
      pow_mul]
    ring
  rw [e1, e2, e3]
  -- Work modulo `J = (9 X², 3 X³, X⁵)`.
  let J : Ideal ℤ[X] := Ideal.span {C 9 * X ^ 2, C 3 * X ^ 3, X ^ 5}
  let q := Ideal.Quotient.mk J
  have h9 : 9 * q X ^ 2 = 0 := by
    have : q (C 9 * X ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    simpa [map_ofNat q 9] using this
  have h3 : 3 * q X ^ 3 = 0 := by
    have : q (C 3 * X ^ 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    simpa [map_ofNat q 3] using this
  have h5 : q X ^ 5 = 0 := by
    have : q (X ^ 5) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    simpa using this
  set x := q X
  set d := 3 * x + 3 * x ^ 2 + x ^ 3 with hd
  have hd2 : d ^ 2 = 0 := by
    linear_combination (1 + 2 * x) * h9 + (5 * x + 2 * x ^ 2) * h3 + x * h5
  have hpow : ∀ n : ℕ, ((x + 1) ^ 3) ^ n = 1 + (n : ℤ[X] ⧸ J) * d := by
    have h1 : (x + 1) ^ 3 = 1 + d := by rw [hd]; ring
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, h1]
      push_cast
      linear_combination (n : ℤ[X] ⧸ J) * hd2
  have hmem : (1 + (X + 1) * ((X + 1) ^ 3) ^ u + (X + 1) ^ 2 * ((X + 1) ^ 3) ^ v) *
        ((X + 1) ^ 2 * ((X + 1) ^ 3) ^ v + (X + 1) * ((X + 1) ^ 3) ^ u +
          (X + 1) ^ 3 * ((X + 1) ^ 3) ^ u * ((X + 1) ^ 3) ^ v) -
        9 * ((X + 1) ^ 3 * ((X + 1) ^ 3) ^ u * ((X + 1) ^ 3) ^ v) - (6 * X ^ 2 + X ^ 4) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    rw [hpow u, hpow v, sub_eq_zero]
    exact symbol_identity x u v h9 h3 h5
  obtain ⟨A, z₁, hz₁, hA⟩ := Ideal.mem_span_insert.1 hmem
  obtain ⟨B, z₂, hz₂, hB⟩ := Ideal.mem_span_insert.1 hz₁
  obtain ⟨Cc, hC⟩ := Ideal.mem_span_singleton'.1 hz₂
  refine ⟨6 + X ^ 2 + C 9 * A + X * (C 3 * B) + X ^ 3 * Cc, ?_, ?_, ?_, ?_⟩
  · linear_combination hA + hB - hC
  · simp [coeff_X_pow, Int.ModEq]
  · simp [coeff_X_pow, coeff_X_pow_mul']
    omega
  · simp [coeff_X_pow, coeff_X_pow_mul', Int.ModEq]
    omega

end Sandpile
