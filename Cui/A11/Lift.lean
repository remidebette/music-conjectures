module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Divisibility.Hom
public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.NoncommRing

/-!
# The ordered trace identity for reflected signs

Work in the target ring, typically matrices over a quotient modulo 2^(r+1).
The same-index estimate at precision 2^(r-1) gives 4[P,Q] = 0 there.
An induction on the ordered product avoids expanding two power sets.
We retain the single-commutator term, even when E and F do not commute.
-/

@[expose] public section

namespace A11.Lift

variable {R S : Type*} [Ring R] [AddCommGroup S]

/-- One pair of idempotents in the target ring. -/
structure Gate (R : Type*) [Ring R] where
  p : R
  q : R
  pp : p * p = p
  qq : q * q = q
  defect : 2 * (2 * (p * q - q * p)) = 0

/-- With n = r - 1 the modulus is 2^(n+2). No cancellation of 2 is used. -/
theorem defect_of_dvd (n : ℕ) (z : (2 : R) ^ (n + 2) = 0)
    {p q : R} (d : (2 : R) ^ n ∣ p * q - q * p) :
    2 * (2 * (p * q - q * p)) = 0 := by
  obtain ⟨a, ha⟩ := d
  rw [ha, ← mul_assoc 2, ← mul_assoc, ← pow_two, ← pow_add, Nat.add_comm 2 n, z, zero_mul]

namespace Gate

variable (g : Gate R)

/-- Actual reflected factor. -/
def u : R := 1 - 2 * (g.p * g.q)

/-- Factor in the reversed internal order. -/
def v : R := 1 - 2 * (g.q * g.p)

theorem square : g.u * g.u = 1 := by
  calc
    _ = 1 - 2 * (2 * (g.p * g.q)) + 2 * (2 * (g.p * g.q * g.p * g.q)) := by
      unfold u
      noncomm_ring
    _ = 1 - 2 * (2 * (g.p * g.p * (g.q * g.q))) +
        2 * (2 * (g.p * g.q * g.p * g.q)) := by rw [g.pp, g.qq]
    _ = 1 - g.p * (2 * (2 * (g.p * g.q - g.q * g.p))) * g.q := by noncomm_ring
    _ = 1 := by rw [g.defect, mul_zero, zero_mul, sub_zero]

theorem two_error : 2 * (g.u - g.v) = 0 := by
  calc
    _ = -(2 * (2 * (g.p * g.q - g.q * g.p))) := by
      unfold u v
      noncomm_ring
    _ = 0 := by rw [g.defect, neg_zero]

theorem commute_u {a : R} (hp : Commute a g.p) (hq : Commute a g.q) :
    Commute a g.u := by
  show a * g.u = g.u * a
  simp only [u, mul_sub, sub_mul, mul_one, one_mul, two_mul, mul_add, add_mul,
    (hp.mul_right hq).eq]

private theorem advance {E X : R} (hx : ∃ y, X = E + 2 * y) :
    ∃ y, g.u * X * g.u = E + 2 * y := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨y - (g.p * g.q * X + X * (g.p * g.q)) + 2 * (g.p * g.q * X * (g.p * g.q)), ?_⟩
  rw [hy]
  unfold u
  noncomm_ring

private theorem discard {E X : R} (hx : ∃ y, X = E + 2 * y) :
    (g.u - g.v) * X * g.u = (g.u - g.v) * E := by
  have h : (g.u - g.v) * 2 = 0 := by rw [mul_two, ← two_mul, g.two_error]
  have he : (g.u - g.v) * E * 2 = 0 := by
    rw [mul_two, ← add_mul, ← two_mul, g.two_error, zero_mul]
  obtain ⟨y, hy⟩ := hx
  rw [hy, mul_add, ← mul_assoc (g.u - g.v) 2, h, zero_mul, add_zero,
    show (g.u - g.v) * E * g.u = (g.u - g.v) * E - (g.u - g.v) * E * 2 * (g.p * g.q) by
      unfold u
      noncomm_ring,
    he, zero_mul, sub_zero]

variable (tr : R →+ S) (cyc : ∀ a b, tr (a * b) = tr (b * a))

include cyc in
private theorem ideal_trace {X F : R} (hx : Commute g.p X) (hf : Commute g.q F) :
    tr (g.v * X * g.u * F) = tr (X * F) := by
  have cycle (z : R) : tr (g.q * z * F) = tr (z * g.q * F) := by
    rw [mul_assoc, cyc g.q, mul_assoc z F, ← hf.eq, mul_assoc z g.q]
  have hdouble : tr (g.q * (g.p * X) * g.q * F) = tr (g.p * X * g.q * F) := by
    rw [mul_assoc g.q (g.p * X), cycle, mul_assoc (g.p * X) g.q, g.qq]
  have hpxp : g.p * X * g.p = g.p * X := by
    rw [mul_assoc, ← hx.eq, ← mul_assoc, g.pp]
  have hexp : g.v * X * g.u * F =
      X * F - 2 * (g.q * (g.p * X) * F) - 2 * (X * g.p * g.q * F) +
        2 * (2 * (g.q * (g.p * X * g.p) * g.q * F)) := by
    unfold u v
    noncomm_ring
  rw [hexp, hpxp, ← hx.eq]
  simp only [two_mul, map_sub, map_add, hdouble, cycle (g.p * X)]
  abel

include cyc in
private theorem error_trace {E F : R} (he : Commute g.p E) (hf : Commute g.q F) :
    tr ((g.u - g.v) * E * F) = -tr (2 * ((E * F - F * E) * (g.p * g.q))) := by
  have hpq : tr (g.p * g.q * E * F) = tr (E * F * (g.p * g.q)) := by
    rw [mul_assoc (g.p * g.q), cyc (g.p * g.q)]
  have hqp : tr (g.q * g.p * E * F) = tr (F * E * (g.p * g.q)) := by
    rw [mul_assoc g.q g.p, he.eq, cyc _ F, ← mul_assoc F g.q, ← hf.eq,
      mul_assoc g.q F, cyc g.q]
    simp only [mul_assoc]
  have hexp : (g.u - g.v) * E * F = -(2 * (g.p * g.q * E * F - g.q * g.p * E * F)) := by
    unfold u v
    noncomm_ring
  rw [hexp, sub_mul (E * F)]
  simp only [map_neg, two_mul, map_add, map_sub, hpq, hqp]

include cyc in
theorem step {E F X : R} (he : Commute g.p E) (hf : Commute g.q F)
    (hx : Commute g.p X) (hmod : ∃ y, X = E + 2 * y) :
    tr (g.u * X * g.u * F) = tr (X * F) - tr (2 * ((E * F - F * E) * (g.p * g.q))) := by
  have decomp : g.u * X * g.u * F =
      g.v * X * g.u * F + (g.u - g.v) * X * g.u * F := by noncomm_ring
  rw [decomp, g.discard hmod, map_add, g.ideal_trace tr cyc hx hf,
    g.error_trace tr cyc he hf, ← sub_eq_add_neg]

end Gate

/-- Increasing index order from left to right. -/
def forward (l : List (Gate R)) : R := (l.map Gate.u).prod

/-- The inverse must use the reversed list. -/
def backward (l : List (Gate R)) : R := (l.map Gate.u).reverse.prod

theorem forward_cons (g : Gate R) (l : List (Gate R)) :
    forward (g :: l) = g.u * forward l := by simp [forward]

theorem backward_cons (g : Gate R) (l : List (Gate R)) :
    backward (g :: l) = backward l * g.u := by simp [backward]

theorem forward_backward (l : List (Gate R)) : forward l * backward l = 1 := by
  induction l with
  | nil => simp [forward, backward]
  | cons g l ih =>
    rw [forward_cons, backward_cons, ← mul_assoc, mul_assoc g.u, ih, mul_one, g.square]

theorem backward_forward (l : List (Gate R)) : backward l * forward l = 1 := by
  induction l with
  | nil => simp [forward, backward]
  | cons g l ih =>
    rw [backward_cons, forward_cons, ← mul_assoc, mul_assoc (backward l), g.square, mul_one, ih]

/-- Each later row projection commutes with both projections of each earlier gate. -/
def Triangular (l : List (Gate R)) : Prop :=
  l.Pairwise fun i j => Commute j.p i.p ∧ Commute j.p i.q

variable (tr : R →+ S) (cyc : ∀ a b, tr (a * b) = tr (b * a))

include cyc in
private theorem iterate (E F X : R) (l : List (Gate R)) (ht : Triangular l)
    (he : ∀ g ∈ l, Commute g.p E) (hf : ∀ g ∈ l, Commute g.q F)
    (hx : ∀ g ∈ l, Commute g.p X) (hmod : ∃ y, X = E + 2 * y) :
    tr (backward l * X * forward l * F) =
      tr (X * F) - (l.map fun g => tr (2 * ((E * F - F * E) * (g.p * g.q)))).sum := by
  induction l generalizing X with
  | nil => simp [forward, backward]
  | cons g l ih =>
    obtain ⟨hgl, hl⟩ := List.pairwise_cons.mp ht
    have hnext : ∀ i ∈ l, Commute i.p (g.u * X * g.u) := by
      intro i hi
      have hu := g.commute_u (hgl i hi).1 (hgl i hi).2
      exact (hu.mul_right (hx i (List.mem_cons_of_mem g hi))).mul_right hu
    have hrec := ih (g.u * X * g.u) hl
      (fun i hi => he i (List.mem_cons_of_mem g hi)) (fun i hi => hf i (List.mem_cons_of_mem g hi))
      hnext (g.advance hmod)
    have hg : g ∈ g :: l := by simp
    rw [backward_cons, forward_cons,
      show backward l * g.u * X * (g.u * forward l) =
        backward l * (g.u * X * g.u) * forward l by simp only [mul_assoc],
      hrec, g.step tr cyc (he g hg) (hf g hg) (hx g hg) hmod,
      List.map_cons, List.sum_cons, sub_add_eq_sub_sub]

include cyc in
/-- Ordered trace formula, including the first-order correction with its sign. -/
theorem trace_formula (E F : R) (l : List (Gate R)) (ht : Triangular l)
    (he : ∀ g ∈ l, Commute g.p E) (hf : ∀ g ∈ l, Commute g.q F) :
    tr (E * forward l * F * backward l) =
      tr (E * F) - (l.map fun g => tr (2 * ((E * F - F * E) * (g.p * g.q)))).sum := by
  rw [cyc _ (backward l), ← mul_assoc, ← mul_assoc]
  exact iterate tr cyc E F E l ht he hf he ⟨0, by simp⟩

include cyc in
/-- To remove the correction one needs 2[E,F] = 0 in the target ring.
When the modulus is 2^(r+1), commutation modulo 2 alone does not generally suffice. -/
theorem trace_lift (E F : R) (l : List (Gate R)) (ht : Triangular l)
    (he : ∀ g ∈ l, Commute g.p E) (hf : ∀ g ∈ l, Commute g.q F)
    (hef : 2 * (E * F - F * E) = 0) :
    tr (E * forward l * F * backward l) = tr (E * F) := by
  have hz : (fun g : Gate R => tr (2 * ((E * F - F * E) * (g.p * g.q)))) = fun _ => 0 := by
    funext g
    rw [← mul_assoc, hef, zero_mul, map_zero]
  rw [trace_formula tr cyc E F l ht he hf, hz]
  simp

/-- Matrix form, using the given left inverse of the reflected product. -/
theorem matrix_trace_lift {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (E F Z : Matrix ι ι A) (l : List (Gate (Matrix ι ι A))) (ht : Triangular l)
    (he : ∀ g ∈ l, Commute g.p E) (hf : ∀ g ∈ l, Commute g.q F)
    (hef : 2 * (E * F - F * E) = 0) (hz : Z * forward l = 1) :
    Matrix.trace (E * forward l * F * Z) = Matrix.trace (E * F) := by
  have hz' : Z = backward l := by
    calc
      Z = Z * (forward l * backward l) := by rw [forward_backward, mul_one]
      _ = backward l := by rw [← mul_assoc, hz, one_mul]
  rw [hz']
  exact trace_lift (Matrix.traceAddMonoidHom ι A) Matrix.trace_mul_comm E F l ht he hf hef


/-- Source-ring product, leftmost digit first. -/
def reflected {ι : Type*} (P Q : ι → R) (l : List ι) : R :=
  (l.map fun i => 1 - 2 * (P i * Q i)).prod

/-- The dyadic trace implication in the original coefficient ring. For r = n + 1
the same-digit commutators need precision r - 1 and the rectangle commutator
needs precision r. The conclusion has precision r + 1. Matrix divisibility by
2^k means factoring out the scalar matrix 2^k I. -/
theorem trace_congr {ι κ A : Type*} [Fintype κ] [DecidableEq κ] [CommRing A]
    (n : ℕ) (P Q : ι → Matrix κ κ A) (l : List ι) (E F Z : Matrix κ κ A)
    (hp : ∀ i, P i * P i = P i) (hq : ∀ i, Q i * Q i = Q i)
    (ht : l.Pairwise fun i j => Commute (P j) (P i) ∧ Commute (P j) (Q i))
    (he : ∀ i, Commute (P i) E) (hf : ∀ i, Commute (Q i) F)
    (hd : ∀ i, (2 : Matrix κ κ A) ^ n ∣ P i * Q i - Q i * P i)
    (hef : (2 : Matrix κ κ A) ^ (n + 1) ∣ E * F - F * E)
    (hz : Z * reflected P Q l = 1) :
    (2 : A) ^ (n + 2) ∣ Matrix.trace (E * reflected P Q l * F * Z) - Matrix.trace (E * F) := by
  let J : Ideal A := Ideal.span {(2 : A) ^ (n + 2)}
  let φ := Ideal.Quotient.mk J
  let π : Matrix κ κ A →+* Matrix κ κ (A ⧸ J) := φ.mapMatrix
  have hzero : (2 : A ⧸ J) ^ (n + 2) = 0 := by
    have h : φ ((2 : A) ^ (n + 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
    simpa only [map_pow, map_ofNat] using h
  have hmat : (2 : Matrix κ κ (A ⧸ J)) ^ (n + 2) = 0 := by
    simpa only [map_pow, map_ofNat, map_zero] using congrArg (Matrix.scalar κ) hzero
  let gate : ι → Gate (Matrix κ κ (A ⧸ J)) := fun i => {
    p := π (P i)
    q := π (Q i)
    pp := by rw [← map_mul, hp]
    qq := by rw [← map_mul, hq]
    defect := defect_of_dvd n hmat (by
      simpa only [map_pow, map_ofNat, map_mul, map_sub] using map_dvd π (hd i)) }
  have hprod : forward (l.map gate) = π (reflected P Q l) := by
    simp only [forward, reflected, List.map_map, map_list_prod, Function.comp_def, Gate.u,
      gate, map_sub, map_one, map_mul, map_ofNat]
  have htri : Triangular (l.map gate) := by
    apply List.pairwise_map.mpr
    exact ht.imp fun {i j} h => ⟨h.1.map π, h.2.map π⟩
  have he' : ∀ g ∈ l.map gate, Commute g.p (π E) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact (he i).map π
  have hf' : ∀ g ∈ l.map gate, Commute g.q (π F) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact (hf i).map π
  have hef' : 2 * (π E * π F - π F * π E) = 0 := by
    obtain ⟨a, ha⟩ := hef
    rw [← map_mul, ← map_mul, ← map_sub, ha, map_mul, map_pow, map_ofNat,
      ← mul_assoc, ← pow_succ', hmat, zero_mul]
  have hz' : π Z * forward (l.map gate) = 1 := by rw [hprod, ← map_mul, hz, map_one]
  have hm := matrix_trace_lift (π E) (π F) (π Z) (l.map gate) htri he' hf' hef' hz'
  rw [hprod] at hm
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := J)).mp
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  change Matrix.trace (π (E * reflected P Q l * F * Z)) = Matrix.trace (π (E * F))
  simp only [map_mul]
  exact hm

end A11.Lift
