module

public import MusicConjectures.Paths.FairPolygons
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Existence of polygon webs for every large prime

For every prime `q ≥ 5`, there is a bound `P(q)` such that for every prime `p ≥ P(q)` and every
`s : ZMod p` with `s ≠ 1` and `s ^ q = 1`, there exist `τ : ZMod p` and `L : ℕ` satisfying
`PolygonChoice p q s τ L` and `L * (q + 1) ≤ 2 * p` (`exists_polygonChoice_of_large`). Combined
with `fair_order_pq_of_polygons`, this settles every generating set holding the whole line for all
`p ≥ P(q)` (`fair_order_pq_full_line_of_large`).

This formalizes the Existence theorem of `notes/problems/gillibert-fair-traversal.md`
("Polygons along a progression"). Rather than the Euclidean ball and Gram–Schmidt orthogonalization
used for the numerical bound `P(5) = 10⁸`, we apply Minkowski's theorem
(`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`) to the open box
`(-R, R) ^ (q - 1)` in `Fin (q - 1) → ℝ`: the lattice `Λ' = {x : xₘ ≡ sᵐ x₀ (mod p)}` is
spanned by a lower-triangular basis with diagonal `(1, p, …, p)` and covolume `p ^ (q - 2)`.
Extending a short nonzero vector by `v (q - 1) = -∑ vᵢ` yields `v ≠ 0` in the zero-sum lattice
`Λ ⊂ ZMod q → ℤ` with `|vₘ| ≤ (q - 1) R`. Its `q - 1` cyclic shifts are linearly independent over
`ℚ` (by irreducibility of `Φ_q`, `Polynomial.cyclotomic.irreducible_rat`), hence over `ℝ`; plain
coordinate rounding gives covering radius `ρ ≤ ((q - 1)² / 2) R = O_q(p ^ (1 - 1 / (q - 1)))`.

Ours (no source): the formalization and the box/rounding simplification.
-/

@[expose] public section

namespace FairOrderPQ

open Finset MeasureTheory Polynomial
open scoped Matrix

/-! ### The zero-sum congruence lattice `Λ` -/

section Lattice

variable {p q : ℕ}

/-- Membership in the zero-sum lattice `Λ = {x : ZMod q → ℤ | ∑ x = 0 ∧ ∀ m, xₘ ≡ sᵐ x₀ (mod p)}`. -/
def InPolyLattice (p q : ℕ) [NeZero q] (s : ZMod p) (x : ZMod q → ℤ) : Prop :=
  ∑ m, x m = 0 ∧ ∀ m : ZMod q, (x m : ZMod p) = s ^ m.val * (x 0 : ZMod p)

/-- Cyclic shift right by one coordinate on `ZMod q`. -/
def cycShift {α : Type*} (x : ZMod q → α) : ZMod q → α :=
  fun m => x (m - 1)

theorem cycShift_iter_apply {α : Type*} (j : ℕ) (x : ZMod q → α) (m : ZMod q) :
    cycShift^[j] x m = x (m - (j : ZMod q)) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', cycShift, ih]
    congr 1; push_cast; ring

variable [NeZero q]

theorem InPolyLattice.zero {s : ZMod p} : InPolyLattice p q s 0 :=
  ⟨by simp, fun _ => by simp⟩

theorem InPolyLattice.add {s : ZMod p} {x y : ZMod q → ℤ}
    (hx : InPolyLattice p q s x) (hy : InPolyLattice p q s y) :
    InPolyLattice p q s (x + y) := by
  refine ⟨?_, fun m => ?_⟩
  · change ∑ m : ZMod q, (x m + y m) = 0
    rw [Finset.sum_add_distrib, hx.1, hy.1, add_zero]
  · change ((x m + y m : ℤ) : ZMod p) = s ^ m.val * ((x 0 + y 0 : ℤ) : ZMod p)
    rw [Int.cast_add, Int.cast_add, hx.2 m, hy.2 m]; ring

theorem InPolyLattice.zsmul {s : ZMod p} {c : ℤ} {x : ZMod q → ℤ}
    (hx : InPolyLattice p q s x) : InPolyLattice p q s (c • x) := by
  refine ⟨?_, fun m => ?_⟩
  · change ∑ m : ZMod q, c * x m = 0
    rw [← Finset.mul_sum, hx.1, mul_zero]
  · change ((c * x m : ℤ) : ZMod p) = s ^ m.val * ((c * x 0 : ℤ) : ZMod p)
    rw [Int.cast_mul, Int.cast_mul, hx.2 m]; ring

theorem InPolyLattice.sum {ι : Type*} {s : ZMod p} (t : Finset ι) (f : ι → ZMod q → ℤ)
    (hf : ∀ i ∈ t, InPolyLattice p q s (f i)) : InPolyLattice p q s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using InPolyLattice.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem InPolyLattice.cycShift {s : ZMod p} (hs : s ^ q = 1) {x : ZMod q → ℤ}
    (hx : InPolyLattice p q s x) : InPolyLattice p q s (FairOrderPQ.cycShift x) := by
  refine ⟨?_, fun m => ?_⟩
  · change ∑ m : ZMod q, x (m - 1) = 0
    have h := Equiv.sum_comp (Equiv.subRight (1 : ZMod q)) x
    simpa [Equiv.subRight_apply] using h.trans hx.1
  · change (x (m - 1) : ZMod p) = s ^ m.val * (x (0 - 1) : ZMod p)
    rw [hx.2 (m - 1), hx.2 (0 - 1)]
    have hpow : ∀ k : ZMod q, s ^ (k - 1).val * s = s ^ k.val := by
      intro k
      rw [← pow_succ, pow_eq_pow_mod _ hs]
      congr 1
      have h1 : (((k - 1).val + 1 : ℕ) : ZMod q) = (k.val : ZMod q) := by
        push_cast; simp
      rw [← Nat.mod_eq_of_lt (ZMod.val_lt k)]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have hs0 : s ^ ((0 : ZMod q) - 1).val * s = 1 := by simpa using hpow 0
    have hkey : s ^ (m - 1).val = s ^ m.val * s ^ ((0 : ZMod q) - 1).val := by
      calc s ^ (m - 1).val
          = s ^ (m - 1).val * (s * s ^ ((0 : ZMod q) - 1).val) := by
              rw [mul_comm s, hs0, mul_one]
        _ = (s ^ (m - 1).val * s) * s ^ ((0 : ZMod q) - 1).val := by ring
        _ = s ^ m.val * s ^ ((0 : ZMod q) - 1).val := by rw [hpow m]
    rw [hkey]; ring

theorem InPolyLattice.cycShift_iter {s : ZMod p} (hs : s ^ q = 1) (j : ℕ) {x : ZMod q → ℤ}
    (hx : InPolyLattice p q s x) : InPolyLattice p q s (FairOrderPQ.cycShift^[j] x) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.cycShift hs

/-- Summing a function on `ZMod q` by splitting off the last element `q - 1`. -/
private theorem sum_zmod_split_last {α : Type*} [AddCommMonoid α] (hq : 0 < q)
    (f : ZMod q → α) :
    ∑ m : ZMod q, f m =
      (∑ i : Fin (q - 1), f (i.val : ZMod q)) + f ((q - 1 : ℕ) : ZMod q) := by
  have h1 : ∑ m : ZMod q, f m = ∑ k ∈ range q, f (k : ZMod q) := by
    have hinj : Set.InjOn (fun k : ℕ => (k : ZMod q)) (range q : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < q := mem_range.1 ha
      have hb' : b < q := mem_range.1 hb
      have := (ZMod.natCast_eq_natCast_iff' a b q).1 hab
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    rw [← Finset.sum_image hinj]
    have huniv : (range q).image (fun k : ℕ => (k : ZMod q)) = univ := by
      ext m; simp only [mem_image, mem_range, mem_univ, iff_true]
      exact ⟨m.val, ZMod.val_lt m, ZMod.natCast_zmod_val m⟩
    rw [huniv]
  rw [h1]
  have hsplit := Finset.sum_range_succ (fun k : ℕ => f (k : ZMod q)) (q - 1)
  rw [Nat.sub_add_cancel hq] at hsplit
  rw [hsplit, ← Fin.sum_univ_eq_sum_range]

end Lattice

/-! ### Linear independence of the `q - 1` cyclic shifts -/

section Independence

variable {q : ℕ} [hq : Fact q.Prime]

/-- For a nonzero zero-sum vector `v : ZMod q → ℤ` with `q` prime, the `q - 1` cyclic shifts
`v, σ v, …, σ ^ (q - 2) v` are linearly independent over `ℚ`. -/
theorem linearIndependent_cycShift_rat {v : ZMod q → ℤ} (hsum : ∑ m, v m = 0) (hv : v ≠ 0) :
    LinearIndependent ℚ (fun j : Fin (q - 1) => fun m : ZMod q =>
      ((cycShift^[j.val] v m : ℤ) : ℚ)) := by
  have : NeZero q := ⟨hq.1.ne_zero⟩
  have hqpos : 0 < q := hq.1.pos
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : ℚ[X] := ∑ m : ZMod q, Polynomial.C (v m : ℚ) * Polynomial.X ^ m.val
  let C : ℚ[X] := ∑ j : Fin (q - 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hv
    funext m
    have hcoeff : P.coeff m.val = 0 := by rw [hP0, coeff_zero]
    have heq : P.coeff m.val = (v m : ℚ) := by
      change (Polynomial.lcoeff ℚ m.val) P = (v m : ℚ)
      simp only [P, map_sum, Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        exact ite_eq_right (fun h => hkm (ZMod.val_injective q h.symm))
      · intro h; exact absurd (mem_univ m) h
    rw [heq] at hcoeff
    exact_mod_cast hcoeff
  have hP1 : P.eval 1 = 0 := by
    have hev : P.eval 1 = ∑ m : ZMod q, (v m : ℚ) := by
      change (Polynomial.evalRingHom (1 : ℚ)) P = _
      simp [P, map_sum]
    rw [hev]
    exact_mod_cast hsum
  have hXsub1_dvd : (Polynomial.X - 1 : ℚ[X]) ∣ P := by
    have h : Polynomial.IsRoot P 1 := hP1
    simpa using Polynomial.dvd_iff_isRoot.2 h
  let R : ℚ[X] := ∑ m : ZMod q,
    Polynomial.C (∑ j : Fin (q - 1), c j * (v (m - (j.val : ZMod q)) : ℚ)) *
      Polynomial.X ^ m.val
  have hR_zero : R = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm := congrFun hc m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cycShift_iter_apply] at hm
    simp [hm]
  have hdvd : (Polynomial.X ^ q - 1 : ℚ[X]) ∣ C * P := by
    have hCP : C * P = ∑ j : Fin (q - 1), ∑ k : ZMod q,
        Polynomial.C (c j * (v k : ℚ)) * Polynomial.X ^ (j.val + k.val) := by
      simp only [C, P, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, pow_add]; ring
    have hR' : R = ∑ j : Fin (q - 1), ∑ k : ZMod q,
        Polynomial.C (c j * (v k : ℚ)) * Polynomial.X ^ ((j.val + k.val) % q) := by
      have hsub : ∀ j : Fin (q - 1), ∑ m : ZMod q,
          Polynomial.C (c j * (v (m - (j.val : ZMod q)) : ℚ)) * Polynomial.X ^ m.val =
          ∑ k : ZMod q, Polynomial.C (c j * (v k : ℚ)) * Polynomial.X ^ ((j.val + k.val) % q) := by
        intro j
        have hcomp := Equiv.sum_comp (Equiv.addLeft (j.val : ZMod q))
          (fun m : ZMod q => Polynomial.C (c j * (v (m - (j.val : ZMod q)) : ℚ)) *
            Polynomial.X ^ m.val)
        rw [← hcomp]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (Equiv.addLeft (j.val : ZMod q)) k = (j.val : ZMod q) + k := rfl
        rw [h1, add_sub_cancel_left]
        congr 2
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
      calc R = ∑ m : ZMod q, ∑ j : Fin (q - 1),
              Polynomial.C (c j * (v (m - (j.val : ZMod q)) : ℚ)) * Polynomial.X ^ m.val := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [map_sum, Finset.sum_mul]
        _ = ∑ j : Fin (q - 1), ∑ m : ZMod q,
              Polynomial.C (c j * (v (m - (j.val : ZMod q)) : ℚ)) * Polynomial.X ^ m.val :=
                Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => hsub j
    have hdiff : C * P - R = ∑ j : Fin (q - 1), ∑ k : ZMod q,
        Polynomial.C (c j * (v k : ℚ)) *
          (Polynomial.X ^ (j.val + k.val) - Polynomial.X ^ ((j.val + k.val) % q)) := by
      rw [hCP, hR', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hR_zero, sub_zero] at hdiff
    rw [hdiff]
    refine Finset.dvd_sum fun j _ => Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    set n := j.val + k.val
    have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have hfac : (Polynomial.X : ℚ[X]) ^ n - Polynomial.X ^ (n % q) =
        Polynomial.X ^ (n % q) * ((Polynomial.X ^ q) ^ (n / q) - 1) := by
      calc (Polynomial.X : ℚ[X]) ^ n - Polynomial.X ^ (n % q)
          = Polynomial.X ^ (q * (n / q) + n % q) - Polynomial.X ^ (n % q) := by rw [← hn]
        _ = Polynomial.X ^ (n % q) * ((Polynomial.X ^ q) ^ (n / q) - 1) := by
              rw [pow_add, pow_mul]; ring
    rw [hfac]
    have hsub_dvd : (Polynomial.X ^ q - (1 : ℚ[X])) ∣ (Polynomial.X ^ q) ^ (n / q) - (1 : ℚ[X]) := by
      simpa using sub_dvd_pow_sub_pow (Polynomial.X ^ q : ℚ[X]) 1 (n / q)
    exact dvd_mul_of_dvd_right hsub_dvd _
  have hfactor : (Polynomial.X ^ q - 1 : ℚ[X]) =
      (Polynomial.X - 1) * Polynomial.cyclotomic q ℚ := by
    have h := mul_geom_sum (Polynomial.X : ℚ[X]) q
    rw [Polynomial.cyclotomic_prime ℚ q]
    exact h.symm
  obtain ⟨Q, hPQ⟩ := hXsub1_dvd
  have hQ_ne : Q ≠ 0 := by intro h; apply hP_ne; rw [hPQ, h, mul_zero]
  have hXsub1_ne : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hcyclo_dvd : Polynomial.cyclotomic q ℚ ∣ C * Q := by
    rw [hfactor, hPQ] at hdvd
    have h1 : (Polynomial.X - 1 : ℚ[X]) * Polynomial.cyclotomic q ℚ ∣
        (Polynomial.X - 1) * (C * Q) := by
      convert hdvd using 1; ring
    exact (mul_dvd_mul_iff_left hXsub1_ne).1 h1
  have hdeg_cyclo : (Polynomial.cyclotomic q ℚ).natDegree = q - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq.1]
  have hdeg_P : P.natDegree < q := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hqpos, fun m _ => ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (ZMod.val_lt m)
  have hdeg_Q : Q.natDegree < q - 1 := by
    have hmul : P.natDegree = (Polynomial.X - 1 : ℚ[X]).natDegree + Q.natDegree := by
      rw [hPQ, Polynomial.natDegree_mul hXsub1_ne hQ_ne]
    have hdeg1 : (Polynomial.X - 1 : ℚ[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
    rw [hdeg1] at hmul
    omega
  have hdeg_C : C.natDegree < q - 1 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by have := hq.1.two_le; omega, fun j _ => ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) j.isLt
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hqpos
  have hC0 : C = 0 := by
    rcases hirr.prime.dvd_or_dvd hcyclo_dvd with hC | hQ
    · by_contra hne
      have := Polynomial.natDegree_le_of_dvd hC hne
      omega
    · have := Polynomial.natDegree_le_of_dvd hQ hQ_ne
      omega
  intro j
  have hcoeff : C.coeff j.val = 0 := by rw [hC0, coeff_zero]
  have heq : C.coeff j.val = c j := by
    change (Polynomial.lcoeff ℚ j.val) C = c j
    simp only [C, map_sum, Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right (fun h => hkj (Fin.ext h.symm))
    · intro h; exact absurd (mem_univ j) h
  rwa [heq] at hcoeff

/-- The projections of the `q - 1` cyclic shifts onto the first `q - 1` coordinates are linearly
independent over `ℝ`. -/
theorem linearIndependent_dropLast_cycShift_real {v : ZMod q → ℤ} (hsum : ∑ m, v m = 0)
    (hv : v ≠ 0) :
    LinearIndependent ℝ (fun j : Fin (q - 1) => fun i : Fin (q - 1) =>
      ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℝ)) := by
  have : NeZero q := ⟨hq.1.ne_zero⟩
  have hqpos : 0 < q := hq.1.pos
  have hlinQ : LinearIndependent ℚ (fun j : Fin (q - 1) => fun i : Fin (q - 1) =>
      ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℚ)) := by
    have hbase := linearIndependent_cycShift_rat hsum hv
    rw [Fintype.linearIndependent_iff] at hbase ⊢
    intro c hc
    apply hbase c
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hm : m.val < q - 1
    · have hci := congrFun hc ⟨m.val, hm⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      have hm' : (m.val : ZMod q) = m := ZMod.natCast_zmod_val m
      simpa [hm'] using hci
    · have hmeq : m = ((q - 1 : ℕ) : ZMod q) := by
        apply ZMod.val_injective q
        have hlt := ZMod.val_lt m
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      have h0 : ∀ j : Fin (q - 1), ∑ k : ZMod q, ((cycShift^[j.val] v k : ℤ) : ℚ) = 0 := by
        intro j
        have hs : ∑ k : ZMod q, cycShift^[j.val] v k = 0 := by
          clear hbase hc
          induction j.val with
          | zero => exact hsum
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            change ∑ k : ZMod q, (cycShift^[n] v) (k - 1) = 0
            have h := Equiv.sum_comp (Equiv.subRight (1 : ZMod q)) (cycShift^[n] v)
            simpa [Equiv.subRight_apply] using h.trans ih
        exact_mod_cast hs
      have htot : ∑ k : ZMod q, ∑ j : Fin (q - 1),
          c j * ((cycShift^[j.val] v k : ℤ) : ℚ) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, h0 j, mul_zero]
      rw [sum_zmod_split_last hqpos] at htot
      have hfirst : ∑ i : Fin (q - 1), ∑ j : Fin (q - 1),
          c j * ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℚ) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hci := congrFun hc i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hci
      rw [hmeq]
      linarith
  let Mq : Matrix (Fin (q - 1)) (Fin (q - 1)) ℚ :=
    Matrix.of fun i j => ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℚ)
  have hdetQ : Mq.det ≠ 0 := by
    intro h0
    obtain ⟨c, hcne, hcm⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Fintype.linearIndependent_iff] at hlinQ
    apply hcne
    funext j
    exact hlinQ c (by
      funext i
      simpa [Mq, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using congrFun hcm i) j
  let Mr : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ :=
    Matrix.of fun i j => ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℝ)
  have hmap : Mr = (Rat.castHom ℝ).mapMatrix Mq := by
    ext i j; simp [Mr, Mq]
  have hdetR : Mr.det ≠ 0 := by
    rw [hmap, ← RingHom.map_det]
    exact (map_ne_zero_iff (Rat.castHom ℝ) (Rat.cast_injective)).2 hdetQ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcm : Mr.mulVec c = 0 := by
    funext i
    simpa [Mr, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using congrFun hc i
  intro j
  by_contra hcj
  exact hdetR (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, fun h => hcj (congrFun h j), hcm⟩)

end Independence

/-! ### Minkowski's theorem on the box `(-R, R) ^ (q - 1)` -/

section Minkowski

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- A short nonzero vector in `Λ` via Minkowski's theorem on `(-R, R) ^ (q - 1)`. -/
theorem exists_short_polyLattice {s : ZMod p} (hs1 : s ≠ 1) (hs : s ^ q = 1)
    {R : ℝ} (hRpos : 0 < R) (hR : (p : ℝ) ^ (q - 2) < R ^ (q - 1)) :
    ∃ v : ZMod q → ℤ, InPolyLattice p q s v ∧ v ≠ 0 ∧
      ∀ m : ZMod q, |(v m : ℝ)| ≤ if m.val < q - 1 then R else (q - 1 : ℝ) * R := by
  have : NeZero q := ⟨hq.1.ne_zero⟩
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have hq2 : 2 ≤ q := hq.1.two_le
  -- Lower-triangular matrix M: Mᵀ is upper-triangular (`BlockTriangular id`).
  let M : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ :=
    Matrix.of fun i j =>
      if j.val = 0 then (if i.val = 0 then 1 else ((s ^ i.val).val : ℝ))
      else if i = j then (p : ℝ) else 0
  have htri : Mᵀ.BlockTriangular id := by
    intro i j hij
    have hij' : j.val < i.val := hij
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    have hi0 : i.val ≠ 0 := by omega
    rw [ite_eq_right hi0, ite_eq_right (fun h : j = i => by omega)]
  have hdet : M.det = (p : ℝ) ^ (q - 2) := by
    rw [← Matrix.det_transpose M, Matrix.det_of_isUpperTriangular htri]
    have hcard : (univ.erase (⟨0, by omega⟩ : Fin (q - 1))).card = q - 2 := by
      rw [card_erase_of_mem (mem_univ _), card_fin]; omega
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨0, by omega⟩ : Fin (q - 1)))]
    have h0 : Mᵀ ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [M]
    have hprod : ∏ i ∈ univ.erase (⟨0, by omega⟩ : Fin (q - 1)), Mᵀ i i = (p : ℝ) ^ (q - 2) := by
      calc ∏ i ∈ univ.erase (⟨0, by omega⟩ : Fin (q - 1)), Mᵀ i i
          = ∏ _i ∈ univ.erase (⟨0, by omega⟩ : Fin (q - 1)), (p : ℝ) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hi0 : i.val ≠ 0 := fun h => (mem_erase.1 hi).1 (Fin.ext h)
              simp [M, hi0]
        _ = (p : ℝ) ^ (q - 2) := by rw [Finset.prod_const, hcard]
    rw [h0, one_mul, hprod]
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]; exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  let T : (Fin (q - 1) → ℝ) ≃ₗ[ℝ] (Fin (q - 1) → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin M) (Matrix.mulVecLin M⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet_ne),
            Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet_ne),
            Matrix.mulVecLin_one])
  let b : Module.Basis (Fin (q - 1)) ℝ (Fin (q - 1) → ℝ) := (Pi.basisFun ℝ (Fin (q - 1))).map T
  let L : Submodule ℤ (Fin (q - 1) → ℝ) := Submodule.span ℤ (Set.range b)
  let F : Set (Fin (q - 1) → ℝ) := ZSpan.fundamentalDomain b
  have hfund : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hvolF : volume F = ENNReal.ofReal ((p : ℝ) ^ (q - 2)) := by
    have hF : F = T.toLinearMap '' ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin (q - 1))) :=
      (ZSpan.map_fundamentalDomain (Pi.basisFun ℝ (Fin (q - 1))) T).symm
    rw [hF, Measure.addHaar_image_linearMap volume T.toLinearMap,
        ZSpan.fundamentalDomain_pi_basisFun,
        MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one]
    have hdetT : LinearMap.det T.toLinearMap = M.det := Matrix.det_mulVecLin M
    rw [hdetT, hdet, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)]
  let S : Set (Fin (q - 1) → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-R) R
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx i _
    have hi : -R < x i ∧ x i < R := hx i (Set.mem_univ i)
    exact ⟨by change -R < -(x i); linarith, by change -(x i) < R; linarith⟩
  have hconv : Convex ℝ S :=
    convex_pi fun _ _ => convex_Ioo (-R) R
  have hvolS : volume S = ENNReal.ofReal ((2 * R) ^ (q - 1)) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
  have hfinrank : Module.finrank ℝ (Fin (q - 1) → ℝ) = q - 1 := Module.finrank_fin_fun ℝ
  have hlt : volume F * 2 ^ Module.finrank ℝ (Fin (q - 1) → ℝ) < volume S := by
    rw [hvolF, hvolS, hfinrank, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg p) _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (pow_pos (by linarith) _)).2 ?_
    rw [mul_pow, mul_comm (2 ^ (q - 1) : ℝ)]
    exact mul_lt_mul_of_pos_right hR (by positivity)
  have hspan_z : ∀ x : Fin (q - 1) → ℝ, x ∈ L ↔ ∃ c : Fin (q - 1) → ℤ, ∑ j, c j • b j = x :=
    fun x => Submodule.mem_span_range_iff_exists_fun ℤ
  have : Countable L.toAddSubgroup := by
    have hinj : Function.Injective (fun x : L.toAddSubgroup => ((hspan_z x.1).1 x.2).choose) := by
      intro x y hxy
      apply Subtype.ext
      have hx := ((hspan_z x.1).1 x.2).choose_spec
      have hy := ((hspan_z y.1).1 y.2).choose_spec
      dsimp only at hxy
      rw [← hx, ← hy, hxy]
    exact hinj.countable
  obtain ⟨⟨w, hw⟩, hw_ne, hwS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv hlt
  have hw_ne' : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
  obtain ⟨c, hc⟩ := (hspan_z w).1 hw
  let v0 : Fin (q - 1) → ℤ := fun i =>
    if i.val = 0 then c ⟨0, by omega⟩
    else c ⟨0, by omega⟩ * ((s ^ i.val).val : ℤ) + c i * (p : ℤ)
  have hw_eq : ∀ i : Fin (q - 1), w i = (v0 i : ℝ) := by
    intro i
    have hbi : ∀ j : Fin (q - 1), b j i = M i j := by
      intro j
      change (Matrix.mulVecLin M (Pi.basisFun ℝ (Fin (q - 1)) j)) i = M i j
      rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single]
      simp [Matrix.col_apply]
    rw [← hc]
    simp only [Finset.sum_apply]
    have hterm : ∀ j : Fin (q - 1), (c j • b j) i = (c j : ℝ) * M i j := fun j => by
      change (c j • b j i) = (c j : ℝ) * M i j
      rw [zsmul_eq_mul, hbi j]
    simp_rw [hterm]
    by_cases hi0 : i.val = 0
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [v0, M, hi0]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hij : i ≠ j := fun h => hj (by ext; omega)
        simp [M, hj0, hij]
      · intro h; exact absurd (mem_univ _) h
    · have h0ne : (⟨0, by omega⟩ : Fin (q - 1)) ≠ i := fun h => hi0 (by rw [← h])
      rw [← Finset.add_sum_erase univ _ (mem_univ ⟨0, by omega⟩),
          ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨h0ne.symm, mem_univ i⟩)]
      have hrest : ∑ j ∈ (univ.erase ⟨0, by omega⟩).erase i, (c j : ℝ) * M i j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : i ≠ j := (mem_erase.1 hj).1.symm
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.1 (mem_erase.1 hj).2).1 (Fin.ext h)
        simp [M, hj0, hji]
      rw [hrest, add_zero]
      simp [v0, M, hi0]
  let v : ZMod q → ℤ := fun m =>
    if hm : m.val < q - 1 then v0 ⟨m.val, hm⟩ else -∑ i : Fin (q - 1), v0 i
  refine ⟨v, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sum_zmod_split_last hq.1.pos]
    have h1 : ∀ i : Fin (q - 1), v (i.val : ZMod q) = v0 i := fun i => by
      have hv : (i.val : ZMod q).val = i.val :=
        ZMod.val_natCast_of_lt (by have := i.isLt; omega)
      simp [v, hv, i.isLt]
    have h2 : v ((q - 1 : ℕ) : ZMod q) = -∑ i : Fin (q - 1), v0 i := by
      have hv : ((q - 1 : ℕ) : ZMod q).val = q - 1 := ZMod.val_natCast_of_lt (by omega)
      simp [v, hv]
    simp [h1, h2]
  · have h0_eq : v 0 = c ⟨0, by omega⟩ := by
      have h0lt : (0 : ZMod q).val < q - 1 := by rw [ZMod.val_zero]; omega
      change (if hm : (0 : ZMod q).val < q - 1 then v0 ⟨(0 : ZMod q).val, hm⟩ else _) = _
      rw [dite_eq_left h0lt]
      simp [v0]
    have hlt_eq : ∀ i : Fin (q - 1), (v0 i : ZMod p) = s ^ i.val * (v 0 : ZMod p) := by
      intro i
      rw [h0_eq]
      by_cases hi0 : i.val = 0
      · simp [v0, hi0]
      · simp [v0, hi0]; ring
    intro m
    by_cases hm : m.val < q - 1
    · simpa [v, hm] using hlt_eq ⟨m.val, hm⟩
    · have hmeq : m.val = q - 1 := by have := ZMod.val_lt m; omega
      simp only [v, dite_eq_right hm, Int.cast_neg, Int.cast_sum, hlt_eq, ← Finset.sum_mul, hmeq]
      have hgeom : ∑ i : ZMod q, s ^ i.val = 0 := by
        have h := mul_geom_sum s q
        rw [hs, sub_self] at h
        have h0 : ∑ i ∈ range q, s ^ i = 0 := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hs1)
        have hinj : Set.InjOn (fun k : ℕ => (k : ZMod q)) (range q : Set ℕ) := by
          intro a ha b hb hab
          have := (ZMod.natCast_eq_natCast_iff' a b q).1 hab
          rwa [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
        have huniv : (range q).image (fun k : ℕ => (k : ZMod q)) = univ := by
          ext x; simp only [mem_image, mem_range, mem_univ, iff_true]
          exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
        rw [← huniv, Finset.sum_image hinj]
        calc ∑ k ∈ range q, s ^ (k : ZMod q).val
            = ∑ k ∈ range q, s ^ k :=
                Finset.sum_congr rfl fun k hk => by rw [ZMod.val_natCast_of_lt (mem_range.1 hk)]
          _ = 0 := h0
      rw [sum_zmod_split_last hq.1.pos] at hgeom
      have hsplit : (∑ i : Fin (q - 1), s ^ i.val) + s ^ (q - 1) = 0 := by
        have h1 : ∀ i : Fin (q - 1), s ^ (i.val : ZMod q).val = s ^ i.val := fun i => by
          rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega)]
        have h2 : s ^ ((q - 1 : ℕ) : ZMod q).val = s ^ (q - 1) := by
          rw [ZMod.val_natCast_of_lt (by omega)]
        have h3 : ∑ i : Fin (q - 1), s ^ (i.val : ZMod q).val = ∑ i : Fin (q - 1), s ^ i.val :=
          Finset.sum_congr rfl fun i _ => h1 i
        rwa [h3, h2] at hgeom
      linear_combination (v 0 : ZMod p) * (-hsplit)
  · intro hv0
    apply hw_ne'
    funext i
    rw [hw_eq i]
    have hvi := congrFun hv0 (i.val : ZMod q)
    have hval : (i.val : ZMod q).val = i.val := ZMod.val_natCast_of_lt (by have := i.isLt; omega)
    simp [v, hval, i.isLt] at hvi
    simp [hvi]
  · have hlt_bd : ∀ i : Fin (q - 1), |(v0 i : ℝ)| < R := by
      intro i
      rw [← hw_eq i]
      exact abs_lt.2 (hwS i (Set.mem_univ i))
    intro m
    by_cases hm : m.val < q - 1
    · rw [ite_eq_left hm]
      exact (by simpa [v, hm] using hlt_bd ⟨m.val, hm⟩ : |(v m : ℝ)| < R).le
    · rw [ite_eq_right hm]
      simp only [v, dite_eq_right hm, Int.cast_neg, abs_neg, Int.cast_sum]
      calc |∑ i : Fin (q - 1), (v0 i : ℝ)|
          ≤ ∑ i : Fin (q - 1), |(v0 i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (q - 1), R := Finset.sum_le_sum fun i _ => (hlt_bd i).le
        _ = (q - 1 : ℝ) * R := by
            rw [Finset.sum_const, card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

/-- Covering radius of `Λ` by rounding coordinates along the `q - 1` cyclic shifts of `v`. -/
theorem exists_near_polyLattice {s : ZMod p} (hs1 : s ≠ 1) (hs : s ^ q = 1)
    {R : ℝ} (hRpos : 0 < R) (hR : (p : ℝ) ^ (q - 2) < R ^ (q - 1))
    (y : ZMod q → ℝ) (hy : ∑ m, y m = 0) :
    ∃ u : ZMod q → ℤ, InPolyLattice p q s u ∧
      ∀ m : ZMod q, |y m - (u m : ℝ)| ≤ ((2 * q - 3 : ℝ) / 2) * R := by
  have : NeZero q := ⟨hq.1.ne_zero⟩
  have hqpos : 0 < q := hq.1.pos
  have : Nonempty (Fin (q - 1)) := ⟨⟨0, by have := hq.1.two_le; omega⟩⟩
  obtain ⟨v, hvL, hvne, hvbd⟩ := exists_short_polyLattice hs1 hs hRpos hR
  let w : Fin (q - 1) → (Fin (q - 1) → ℝ) := fun j i =>
    ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℝ)
  have hlin : LinearIndependent ℝ w := linearIndependent_dropLast_cycShift_real hvL.1 hvne
  let bw : Module.Basis (Fin (q - 1)) ℝ (Fin (q - 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  let y0 : Fin (q - 1) → ℝ := fun i => y (i.val : ZMod q)
  let c : Fin (q - 1) → ℝ := bw.repr y0
  let n : Fin (q - 1) → ℤ := fun j => round (c j)
  let u : ZMod q → ℤ := ∑ j : Fin (q - 1), n j • cycShift^[j.val] v
  refine ⟨u, InPolyLattice.sum univ _ fun j _ => (InPolyLattice.cycShift_iter hs j.val hvL).zsmul,
    ?_⟩
  have hy_eq : ∀ m : ZMod q, y m = ∑ j : Fin (q - 1), c j * ((cycShift^[j.val] v m : ℤ) : ℝ) := by
    have hlt : ∀ i : Fin (q - 1),
        y (i.val : ZMod q) =
          ∑ j : Fin (q - 1), c j * ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℝ) := by
      intro i
      have h := congrFun (bw.sum_repr y0).symm i
      simpa [bw, w, y0, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    intro m
    by_cases hm : m.val < q - 1
    · have h := hlt ⟨m.val, hm⟩
      have hm' : (m.val : ZMod q) = m := ZMod.natCast_zmod_val m
      simpa [hm'] using h
    · have hmeq : m = ((q - 1 : ℕ) : ZMod q) := by
        apply ZMod.val_injective q
        have hltm := ZMod.val_lt m
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      have htot : ∑ k : ZMod q, ∑ j : Fin (q - 1),
          c j * ((cycShift^[j.val] v k : ℤ) : ℝ) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum]
        have h0 : (∑ k : ZMod q, ((cycShift^[j.val] v k : ℤ) : ℝ)) = 0 := by
          exact_mod_cast (InPolyLattice.cycShift_iter hs j.val hvL).1
        rw [h0, mul_zero]
      rw [sum_zmod_split_last hqpos] at hy htot
      have hfirst : ∑ i : Fin (q - 1), y (i.val : ZMod q) =
          ∑ i : Fin (q - 1), ∑ j : Fin (q - 1),
            c j * ((cycShift^[j.val] v (i.val : ZMod q) : ℤ) : ℝ) :=
        Finset.sum_congr rfl fun i _ => hlt i
      rw [hmeq]; linarith
  intro m
  have hu_eq : (u m : ℝ) = ∑ j : Fin (q - 1), (n j : ℝ) * ((cycShift^[j.val] v m : ℤ) : ℝ) := by
    simp [u]
  rw [hy_eq m, hu_eq, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin (q - 1),
        (c j * ((cycShift^[j.val] v m : ℤ) : ℝ) - (n j : ℝ) * ((cycShift^[j.val] v m : ℤ) : ℝ))|
      ≤ ∑ j : Fin (q - 1),
          |c j - (n j : ℝ)| * |((cycShift^[j.val] v m : ℤ) : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← sub_mul, abs_mul]
    _ ≤ ∑ j : Fin (q - 1), (1 / 2 : ℝ) * |((cycShift^[j.val] v m : ℤ) : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (abs_sub_round (c j)) (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ∑ j : Fin (q - 1), |((v (m - (j.val : ZMod q)) : ℤ) : ℝ)| := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [cycShift_iter_apply]
    _ ≤ (1 / 2 : ℝ) * ((2 * q - 3 : ℝ) * R) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hq2 : 2 ≤ q := hq.1.two_le
          let f : Fin (q - 1) → ℝ := fun j =>
            if (m - (j.val : ZMod q)).val < q - 1 then R else (q - 1 : ℝ) * R
          have hsum_le : ∑ j : Fin (q - 1), |((v (m - (j.val : ZMod q)) : ℤ) : ℝ)| ≤
              ∑ j : Fin (q - 1), f j :=
            Finset.sum_le_sum fun j _ => hvbd (m - (j.val : ZMod q))
          refine hsum_le.trans ?_
          let last : ZMod q := ((q - 1 : ℕ) : ZMod q)
          have hlast_val : last.val = q - 1 := ZMod.val_natCast_of_lt (by omega)
          have hq1_ge : (1 : ℝ) ≤ (q - 1 : ℝ) := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            linarith
          have hq2_nonneg : (0 : ℝ) ≤ (q - 2 : ℝ) := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            linarith
          have hf_sum : ∑ j : Fin (q - 1), f j ≤ (2 * q - 3 : ℝ) * R := by
            by_cases hex : ∃ j₀ : Fin (q - 1), m - (j₀.val : ZMod q) = last
            · obtain ⟨j₀, hj₀⟩ := hex
              rw [← Finset.add_sum_erase univ f (mem_univ j₀)]
              have hval0 : f j₀ = (q - 1 : ℝ) * R := by
                simp only [f, hj₀, hlast_val, lt_self_iff_false, ↓reduceIte]
              have hrest : ∑ j ∈ univ.erase j₀, f j = (q - 2 : ℝ) * R := by
                have hcongr : ∀ j ∈ univ.erase j₀, f j = R := fun j hj => by
                  have hjne : j ≠ j₀ := (mem_erase.1 hj).1
                  have hne_last : m - (j.val : ZMod q) ≠ last := by
                    intro heq
                    apply hjne
                    have h1 : (j.val : ZMod q) = (j₀.val : ZMod q) := by
                      linear_combination -heq + hj₀
                    have h2 := (ZMod.natCast_eq_natCast_iff' j.val j₀.val q).1 h1
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
                    exact Fin.ext h2
                  have hlt : (m - (j.val : ZMod q)).val < q - 1 := by
                    have hltq := ZMod.val_lt (m - (j.val : ZMod q))
                    have hne_val : (m - (j.val : ZMod q)).val ≠ q - 1 := fun h =>
                      hne_last (ZMod.val_injective q (h.trans hlast_val.symm))
                    omega
                  simp only [f, ite_eq_left hlt]
                rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
                    card_erase_of_mem (mem_univ j₀), card_fin, nsmul_eq_mul,
                    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
                push_cast; ring
              rw [hval0, hrest]; linarith
            · have hcongr : ∀ j ∈ univ, f j = R := fun j _ => by
                have hne_last : m - (j.val : ZMod q) ≠ last := fun h => hex ⟨j, h⟩
                have hlt : (m - (j.val : ZMod q)).val < q - 1 := by
                  have hltq := ZMod.val_lt (m - (j.val : ZMod q))
                  have hne_val : (m - (j.val : ZMod q)).val ≠ q - 1 := fun h =>
                    hne_last (ZMod.val_injective q (h.trans hlast_val.symm))
                  omega
                simp only [f, ite_eq_left hlt]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega), Nat.cast_one]
              nlinarith
          exact hf_sum
    _ = ((2 * q - 3 : ℝ) / 2) * R := by ring

end Minkowski

/-! ### Existence of `PolygonChoice` for all large primes `p` -/

set_option maxHeartbeats 1600000 in
/-- **Existence of polygon webs for every large prime.** For every prime `q ≥ 5`, there exists
`P : ℕ` such that for every prime `p ≥ P` and every `s : ZMod p` with `s ≠ 1` and `s ^ q = 1`,
there exist `τ : ZMod p` and `L : ℕ` satisfying `PolygonChoice p q s τ L` and
`L * (q + 1) ≤ 2 * p`. -/
theorem exists_polygonChoice_of_large {q : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 < q) :
    ∃ P : ℕ, ∀ {p : ℕ} [Fact p.Prime], P ≤ p → ∀ s : ZMod p, s ≠ 1 → s ^ q = 1 →
      ∃ (τ : ZMod p) (L : ℕ), PolygonChoice p q s τ L ∧ L * (q + 1) ≤ 2 * p := by
  have : Fact q.Prime := ⟨hq⟩
  have hq5 : 5 ≤ q := by
    by_contra h
    have : q = 4 := by omega
    subst this; exact (by decide : ¬ Nat.Prime 4) hq
  let δ : ℝ := 1 / (3 * (q + 1 : ℝ) * (q - 2 : ℝ))
  let α : ℝ := 1 / (q + 1 : ℝ) - 3 * δ
  let β : ℝ := 1 / (q + 1 : ℝ) - δ
  let B : ℝ := (1 - α - β) / (q - 2 : ℝ)
  have hq1p : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  have hq2p : (0 : ℝ) < (q - 2 : ℝ) := by
    have : (2 : ℝ) < q := by exact_mod_cast (by omega : 2 < q)
    linarith
  have hδp : 0 < δ := by positivity
  -- Place the two special gaps `α, β` at non-adjacent ranks `0` and `2` (`α, B, β, B, …, B`).
  let gapR : ℕ → ℝ := fun i => if i = 0 then α else if i = 2 then β else B
  have hsum_gap : ∑ i ∈ range q, gapR i = 1 := by
    have h0 : 0 ∈ range q := mem_range.2 (by omega)
    have h2 : 2 ∈ (range q).erase 0 := mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
    have hsplit : ∑ i ∈ range q, gapR i =
        gapR 0 + gapR 2 + ∑ i ∈ ((range q).erase 0).erase 2, gapR i := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h2, add_assoc]
    rw [hsplit]
    have hcard : (((range q).erase 0).erase 2).card = q - 2 := by
      rw [card_erase_of_mem h2, card_erase_of_mem h0, card_range]; omega
    have hrest : ∑ i ∈ ((range q).erase 0).erase 2, gapR i = (q - 2 : ℝ) * B := by
      calc ∑ i ∈ ((range q).erase 0).erase 2, gapR i
          = ∑ _i ∈ ((range q).erase 0).erase 2, B := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi2 : i ≠ 2 := (mem_erase.1 hi).1
              have hi0 : i ≠ 0 := (mem_erase.1 (mem_erase.1 hi).2).1
              simp [gapR, hi0, hi2]
        _ = (q - 2 : ℝ) * B := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]; norm_num
    rw [hrest]
    simp [gapR, B]
    field_simp; ring
  let rankPos : ℕ → ℝ := fun i => ∑ j ∈ range i, gapR j
  let inv2 : ZMod q := (2 : ZMod q)⁻¹
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h2_inv : (2 : ZMod q) * inv2 = 1 := mul_inv_cancel₀ h2_ne
  have hα_pos : 0 < α := by
    simp only [α, δ]
    have hq2g1 : (1 : ℝ) < (q : ℝ) - 2 := by
      have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
      linarith
    have hlt : 3 / (3 * (q + 1 : ℝ) * (q - 2 : ℝ)) < 1 / (q + 1 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hq1p]; nlinarith
    have h3 : 3 * (1 / (3 * (q + 1 : ℝ) * (q - 2 : ℝ))) =
        3 / (3 * (q + 1 : ℝ) * (q - 2 : ℝ)) := by ring
    linarith
  have hslack1 : 0 < β - α := by simp only [α, β]; linarith
  have hslack2 : 0 < 2 / (q + 1 : ℝ) - (α + β) := by
    have : 2 / (q + 1 : ℝ) - (α + β) = 4 * δ := by simp only [α, β]; ring
    rw [this]; positivity
  have hB_eq : B = (q - 1 : ℝ) / ((q + 1 : ℝ) * (q - 2 : ℝ)) + 4 * δ / (q - 2 : ℝ) := by
    simp only [B, α, β]; field_simp; ring
  have hq5r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hslack3 : 0 < 2 / (q + 1 : ℝ) - (B + (β - α)) := by
    rw [hB_eq, show β - α = 2 * δ by simp [α, β]; ring]
    have hval : 2 / (q + 1 : ℝ) -
        ((q - 1 : ℝ) / ((q + 1 : ℝ) * (q - 2 : ℝ)) + 4 * δ / (q - 2 : ℝ) + 2 * δ) =
        (3 * (q : ℝ) ^ 2 - 17 * (q : ℝ) + 18) / (3 * (q + 1 : ℝ) * (q - 2 : ℝ) ^ 2) := by
      simp only [δ]; field_simp; ring
    rw [hval]
    have hnum : (0 : ℝ) < 3 * (q : ℝ) ^ 2 - 17 * (q : ℝ) + 18 := by nlinarith
    positivity
  have hslack4 : 0 < (α + B) - 2 / (q + 1 : ℝ) := by
    rw [hB_eq]; simp only [α]
    have hval : 1 / (q + 1 : ℝ) - 3 * δ +
        ((q - 1 : ℝ) / ((q + 1 : ℝ) * (q - 2 : ℝ)) + 4 * δ / (q - 2 : ℝ)) - 2 / (q + 1 : ℝ) =
        4 / (3 * (q + 1 : ℝ) * (q - 2 : ℝ) ^ 2) := by
      simp only [δ]; field_simp; ring
    rw [hval]; positivity
  let M_slack : ℝ := min (min (β - α) (2 / (q + 1 : ℝ) - (α + β)))
    (min (2 / (q + 1 : ℝ) - (B + (β - α))) ((α + B) - 2 / (q + 1 : ℝ)))
  let ε : ℝ := min M_slack α / 4
  have hε_pos : 0 < ε := by
    have : 0 < M_slack := lt_min (lt_min hslack1 hslack2) (lt_min hslack3 hslack4)
    have := lt_min this hα_pos
    simp only [ε]; linarith
  have h4ε : 4 * ε ≤ M_slack := by
    have := min_le_left M_slack α; simp only [ε]; linarith
  have hε1 : 4 * ε ≤ β - α := h4ε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : 4 * ε ≤ 2 / (q + 1 : ℝ) - (α + β) :=
    h4ε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : 4 * ε ≤ 2 / (q + 1 : ℝ) - (B + (β - α)) :=
    h4ε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : 4 * ε ≤ (α + B) - 2 / (q + 1 : ℝ) :=
    h4ε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεα : 4 * ε ≤ α := by have := min_le_right M_slack α; simp only [ε]; linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let Cq : ℝ := 2 * (q : ℝ) - 3
  have hCq_pos : 0 < Cq := by simp only [Cq]; linarith
  refine ⟨Nat.ceil ((Cq / ε) ^ (q - 1) + 2 / ε + (q + 1 : ℝ)), ?_⟩
  intro p hp hP s hs1 hs
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have hp_real : (Cq / ε) ^ (q - 1) + 2 / ε + (q + 1 : ℝ) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hP)
  have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.1.pos
  have hinvp : 1 / (p : ℝ) < ε := by
    have h2e : 2 / ε ≤ (p : ℝ) := by linarith [pow_nonneg (show 0 ≤ Cq / ε by positivity) (q - 1)]
    rw [div_lt_iff₀ hpp]
    have h2 : 2 ≤ (p : ℝ) * ε := by rwa [div_le_iff₀ hε_pos] at h2e
    linarith
  let R : ℝ := (ε / Cq) * (p : ℝ)
  have hR_pos : 0 < R := mul_pos (div_pos hε_pos hCq_pos) hpp
  have hR_gt : (p : ℝ) ^ (q - 2) < R ^ (q - 1) := by
    have h1 : (Cq / ε) ^ (q - 1) < (p : ℝ) := by linarith [div_pos zero_lt_two hε_pos]
    have h2 : (p : ℝ) ^ (q - 1) = (p : ℝ) ^ (q - 2) * (p : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have h3 : R ^ (q - 1) = (ε / Cq) ^ (q - 1) * (p : ℝ) ^ (q - 1) := mul_pow _ _ _
    rw [h3, h2]
    have h4 : 1 < (ε / Cq) ^ (q - 1) * (p : ℝ) := by
      rw [show (ε / Cq) ^ (q - 1) = ((Cq / ε) ^ (q - 1))⁻¹ by
        rw [← inv_pow, inv_div]]
      exact (one_lt_inv_mul₀ (pow_pos (by positivity) _)).2 h1
    nlinarith [pow_pos hpp (q - 2)]
  let y0 : ZMod q → ℝ := fun m => (p : ℝ) * rankPos (inv2 * m).val
  let mean : ℝ := (∑ m : ZMod q, y0 m) / (q : ℝ)
  let y : ZMod q → ℝ := fun m => y0 m - mean
  have hy_sum : ∑ m : ZMod q, y m = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mean]
    have hcard : (univ : Finset (ZMod q)).card = q := ZMod.card q
    rw [hcard]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    field_simp; ring
  obtain ⟨u, huL, hu_near⟩ := exists_near_polyLattice hs1 hs hR_pos hR_gt y hy_sum
  have hρ_eq : ((2 * q - 3 : ℝ) / 2) * R = (ε / 2) * (p : ℝ) := by
    have hCq_ne : (2 * (q : ℝ) - 3) ≠ 0 := ne_of_gt hCq_pos
    simp only [R, Cq]; field_simp
  have hnear : ∀ m : ZMod q, |y m - (u m : ℝ)| ≤ (ε / 2) * (p : ℝ) := fun m => by
    rw [← hρ_eq]; exact hu_near m
  let τ : ZMod p := (u 0 : ZMod p)
  let L : ℕ := (2 * p) / (q + 1)
  have hL_le : L * (q + 1) ≤ 2 * p := Nat.div_mul_le_self _ _
  have hL_hi : (L : ℝ) ≤ (2 / (q + 1 : ℝ)) * (p : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1p]
    exact_mod_cast hL_le
  have hL_lo : (2 / (q + 1 : ℝ) - ε) * (p : ℝ) ≤ (L : ℝ) := by
    have h1 : 2 * p < (L + 1) * (q + 1) := by
      have hdiv : 2 * p < (2 * p / (q + 1)) * (q + 1) + (q + 1) :=
        Nat.lt_div_mul_add (a := 2 * p) (b := q + 1) (by omega)
      change 2 * p < L * (q + 1) + (q + 1) at hdiv
      linarith
    have h2 : (2 / (q + 1 : ℝ)) * (p : ℝ) - 1 < (L : ℝ) := by
      have h1r : (2 * p : ℝ) < ((L : ℝ) + 1) * (q + 1 : ℝ) := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, sub_lt_iff_lt_add, div_lt_iff₀ hq1p]
      linarith
    have h3 : 1 < ε * (p : ℝ) := by rwa [div_lt_iff₀ hpp] at hinvp
    linarith
  let rk : ZMod q → ℕ := fun m => (inv2 * m).val
  let corn : ℕ → ZMod q := fun i => (2 : ZMod q) * (i : ZMod q)
  have hcorn_rk : ∀ m : ZMod q, corn (rk m) = m := fun m => by
    simp only [corn, rk, ZMod.natCast_zmod_val, ← mul_assoc, h2_inv, one_mul]
  have hrk_corn : ∀ i < q, rk (corn i) = i := fun i hi => by
    simp only [corn, rk, ← mul_assoc, mul_comm inv2 2, h2_inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hstart : ∀ m : ZMod q, polygonStart q s τ m = (u m : ZMod p) := fun m => by
    simp only [polygonStart, τ]; rw [huL.2 m, mul_comm]
  have hα_lt_β : α < β := by simp [α, β]; linarith
  have hα_le_B : α ≤ B := by
    rw [hB_eq]; simp only [α]
    have : 1 / (q + 1 : ℝ) < (q - 1 : ℝ) / ((q + 1 : ℝ) * (q - 2 : ℝ)) := by
      rw [div_lt_div_iff₀ hq1p (by positivity)]; nlinarith
    linarith [show (0 : ℝ) < 4 * δ / (q - 2 : ℝ) by positivity]
  have hβ_le_B : β ≤ B := by
    rw [hB_eq]; simp only [β]
    have : 1 / (q + 1 : ℝ) < (q - 1 : ℝ) / ((q + 1 : ℝ) * (q - 2 : ℝ)) := by
      rw [div_lt_div_iff₀ hq1p (by positivity)]; nlinarith
    linarith [show (0 : ℝ) < 4 * δ / (q - 2 : ℝ) by positivity]
  have hG_near : ∀ i < q,
      |((polygonStart q s τ (corn ((i + 1) % q)) - polygonStart q s τ (corn i)).val : ℝ) -
        (p : ℝ) * gapR i| ≤ ε * (p : ℝ) := by
    intro i hi
    set m1 : ZMod q := corn i
    set m2 : ZMod q := corn ((i + 1) % q)
    have hr1 : rk m1 = i := hrk_corn i hi
    have hr2 : rk m2 = (i + 1) % q := hrk_corn _ (Nat.mod_lt _ (by omega))
    have hgap_lo : 2 * ε ≤ gapR i := by
      by_cases h0 : i = 0
      · dsimp only [gapR]; rw [ite_eq_left h0]; linarith
      · by_cases h2 : i = 2
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_left h2]; linarith
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_right h2]; linarith
    have hgap_hi : gapR i ≤ 1 - 2 * ε := by
      have h4 : 4 / (q + 1 : ℝ) ≤ 1 := by
        rw [div_le_one hq1p]; linarith [show (5 : ℝ) ≤ q by exact_mod_cast hq5]
      have h10 : 10 * ε ≤ 2 / (q + 1 : ℝ) := by
        have : α + β < 2 / (q + 1 : ℝ) := by linarith
        linarith
      have hB_lt : B < 2 / (q + 1 : ℝ) := by linarith [hε3, hε_pos, hε1]
      have hβ_lt : β < 2 / (q + 1 : ℝ) := hβ_le_B.trans_lt hB_lt
      have hα_lt : α < 2 / (q + 1 : ℝ) := hα_lt_β.trans hβ_lt
      have h2_le : 2 / (q + 1 : ℝ) + 2 / (q + 1 : ℝ) ≤ 1 := by
        rw [show 2 / (q + 1 : ℝ) + 2 / (q + 1 : ℝ) = 4 / (q + 1 : ℝ) by ring]; exact h4
      have h0_hi : α ≤ 1 - 2 * ε := by linarith only [hα_lt, h2_le, h10, hε_pos]
      have h2_hi : β ≤ 1 - 2 * ε := by linarith only [hβ_lt, h2_le, h10, hε_pos]
      have ho_hi : B ≤ 1 - 2 * ε := by linarith only [hB_lt, h2_le, h10, hε_pos]
      by_cases h0 : i = 0
      · dsimp only [gapR]; rw [ite_eq_left h0]; exact h0_hi
      · by_cases h2 : i = 2
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_left h2]; exact h2_hi
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_right h2]; exact ho_hi
    let d : ℤ := if i + 1 < q then u m2 - u m1 else u m2 - u m1 + p
    have hd_near : |(d : ℝ) - (p : ℝ) * gapR i| ≤ ε * (p : ℝ) := by
      have hdiff_y : y m2 - y m1 = (p : ℝ) * (rankPos ((i + 1) % q) - rankPos i) := by
        simp only [y, y0, sub_sub_sub_cancel_right]
        change (p : ℝ) * rankPos (rk m2) - (p : ℝ) * rankPos (rk m1) = _
        rw [hr1, hr2]; ring
      have hstep : rankPos ((i + 1) % q) - rankPos i =
          if i + 1 < q then gapR i else gapR i - 1 := by
        by_cases hlt : i + 1 < q
        · rw [Nat.mod_eq_of_lt hlt, ite_eq_left hlt]
          dsimp only [rankPos]; rw [sum_range_succ]; ring
        · have heq : i + 1 = q := by omega
          rw [ite_eq_right hlt, heq, Nat.mod_self]
          dsimp only [rankPos]; rw [range_zero, sum_empty, zero_sub]
          have : ∑ j ∈ range q, gapR j = (∑ j ∈ range i, gapR j) + gapR i := by
            rw [← heq, sum_range_succ]
          linarith [hsum_gap]
      have hd_eq : (d : ℝ) - (p : ℝ) * gapR i =
          ((u m2 : ℝ) - y m2) - ((u m1 : ℝ) - y m1) := by
        by_cases hlt : i + 1 < q
        · have hd_val : (d : ℝ) = (u m2 : ℝ) - (u m1 : ℝ) := by
            change ((if i + 1 < q then u m2 - u m1 else u m2 - u m1 + p : ℤ) : ℝ) = _
            rw [ite_eq_left hlt, Int.cast_sub]
          rw [hd_val]
          rw [ite_eq_left hlt] at hstep
          rw [hstep] at hdiff_y
          linarith
        · have hd_val : (d : ℝ) = (u m2 : ℝ) - (u m1 : ℝ) + (p : ℝ) := by
            change ((if i + 1 < q then u m2 - u m1 else u m2 - u m1 + p : ℤ) : ℝ) = _
            rw [ite_eq_right hlt, Int.cast_add, Int.cast_sub, Int.cast_natCast]
          rw [hd_val]
          rw [ite_eq_right hlt] at hstep
          rw [hstep] at hdiff_y
          linarith
      rw [hd_eq]
      calc |((u m2 : ℝ) - y m2) - ((u m1 : ℝ) - y m1)|
          ≤ |(u m2 : ℝ) - y m2| + |(u m1 : ℝ) - y m1| := abs_sub _ _
        _ = |y m2 - (u m2 : ℝ)| + |y m1 - (u m1 : ℝ)| := by rw [abs_sub_comm, abs_sub_comm ((u m1 : ℝ))]
        _ ≤ (ε / 2) * (p : ℝ) + (ε / 2) * (p : ℝ) := add_le_add (hnear m2) (hnear m1)
        _ = ε * (p : ℝ) := by ring
    have hd_pos : 0 < d := by
      have h1 : (p : ℝ) * gapR i - ε * (p : ℝ) ≤ (d : ℝ) := by linarith [(abs_le.1 hd_near).1]
      have h2 : (2 * ε) * (p : ℝ) ≤ gapR i * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hgap_lo hpp.le
      have h3 : 0 < ε * (p : ℝ) := mul_pos hε_pos hpp
      have : (0 : ℝ) < (d : ℝ) := by linarith
      exact_mod_cast this
    have hd_lt : d < p := by
      have h1 : (d : ℝ) ≤ (p : ℝ) * gapR i + ε * (p : ℝ) := by linarith [(abs_le.1 hd_near).2]
      have h2 : gapR i * (p : ℝ) ≤ (1 - 2 * ε) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hgap_hi hpp.le
      have h3 : 0 < ε * (p : ℝ) := mul_pos hε_pos hpp
      have : (d : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast this
    have hd_cast : (d.toNat : ZMod p) = polygonStart q s τ m2 - polygonStart q s τ m1 := by
      rw [hstart m1, hstart m2]
      have : (d.toNat : ZMod p) = (d : ZMod p) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hd_pos.le]
      rw [this]
      by_cases hlt : i + 1 < q <;> simp [d, hlt]
    rw [← hd_cast, ZMod.val_natCast_of_lt (by omega)]
    have hd_real : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd_pos.le
    rw [hd_real]
    exact hd_near
  have hτ_ne : τ ≠ 0 := by
    intro hτ0
    have h0 := hG_near 0 (by omega)
    have hs0 : ∀ m : ZMod q, polygonStart q s τ m = 0 := fun m => by simp [polygonStart, hτ0]
    simp only [hs0, sub_self, ZMod.val_zero, Nat.cast_zero, zero_sub, abs_neg, gapR, ↓reduceIte] at h0
    rw [abs_of_pos (mul_pos hpp hα_pos)] at h0
    nlinarith
  let G : ℕ → ℕ := fun i =>
    (polygonStart q s τ (corn ((i + 1) % q)) - polygonStart q s τ (corn i)).val
  have hG_pos : ∀ i < q, 0 < G i := fun i hi => by
    have hlo : 2 * ε ≤ gapR i := by
      by_cases h0 : i = 0
      · dsimp only [gapR]; rw [ite_eq_left h0]; linarith
      · by_cases h2 : i = 2
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_left h2]; linarith
        · dsimp only [gapR]; rw [ite_eq_right h0, ite_eq_right h2]; linarith
    have : (0 : ℝ) < (G i : ℝ) := by nlinarith [(abs_le.1 (hG_near i hi)).1]
    exact_mod_cast this
  have hB_hi : ∀ i, gapR i ≤ B := fun i => by
    by_cases h0 : i = 0
    · simp [gapR, h0]; exact hα_le_B
    · by_cases h2 : i = 2
      · simp [gapR, h2]; exact hβ_le_B
      · simp [gapR, h0, h2]
  have hL_le_sum : ∀ i < q, L ≤ G i + G ((i + 1) % q) := fun i hi => by
    have hpair : α + B ≤ gapR i + gapR ((i + 1) % q) := by
      by_cases h0 : i = 0
      · subst h0
        simp [gapR, Nat.mod_eq_of_lt (by omega : 1 < q)]
      · by_cases h1 : i = 1
        · subst h1
          simp [gapR, Nat.mod_eq_of_lt (by omega : 2 < q)]; linarith
        · by_cases h2 : i = 2
          · subst h2
            simp [gapR, Nat.mod_eq_of_lt (by omega : 3 < q)]; linarith
          · have hne2 : (i + 1) % q ≠ 2 := by
              by_cases hlt : i + 1 < q
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [show i + 1 = q by omega, Nat.mod_self]; omega
            simp only [gapR, ite_eq_right h0, ite_eq_right h2, ite_eq_right hne2]
            by_cases h0' : (i + 1) % q = 0 <;> simp [h0'] <;> linarith
    have : (L : ℝ) ≤ (G i : ℝ) + (G ((i + 1) % q) : ℝ) := by
      nlinarith [(abs_le.1 (hG_near i hi)).1,
        (abs_le.1 (hG_near ((i + 1) % q) (Nat.mod_lt _ (by omega)))).1]
    exact_mod_cast this
  have hsum_G : ∑ i ∈ range q, G i = p := by
    have hmod : ((∑ i ∈ range q, G i : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sum]
      simp only [G, ZMod.natCast_zmod_val]
      have htel : ∀ k ≤ q, ∑ i ∈ range k,
          (polygonStart q s τ (corn ((i + 1) % q)) - polygonStart q s τ (corn i)) =
          polygonStart q s τ (corn (k % q)) - polygonStart q s τ (corn 0) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ih (by omega), Nat.mod_eq_of_lt (by omega : k < q)]; ring
      rw [htel q le_rfl, Nat.mod_self, sub_self]
    have hdvd : p ∣ ∑ i ∈ range q, G i := (ZMod.natCast_eq_zero_iff _ _).1 hmod
    have hpos : 0 < ∑ i ∈ range q, G i :=
      Finset.sum_pos (fun i hi => hG_pos i (mem_range.1 hi)) ⟨0, mem_range.2 (by omega)⟩
    have hlt2p : ∑ i ∈ range q, G i < 2 * p := by
      have hsum_r : (∑ i ∈ range q, (G i : ℝ)) ≤ (p : ℝ) * (1 + q * ε) := by
        calc ∑ i ∈ range q, (G i : ℝ)
            ≤ ∑ i ∈ range q, ((p : ℝ) * gapR i + ε * (p : ℝ)) :=
                Finset.sum_le_sum fun i hi => by linarith [(abs_le.1 (hG_near i (mem_range.1 hi))).2]
          _ = (p : ℝ) * (∑ i ∈ range q, gapR i) + (q : ℝ) * (ε * (p : ℝ)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul]
          _ = (p : ℝ) * (1 + q * ε) := by rw [hsum_gap]; ring
      have hqε : (q : ℝ) * ε < 1 := by
        have h1 : (q : ℝ) * (10 * ε) ≤ (q : ℝ) * (2 / (q + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (q : ℝ) * (2 / (q + 1 : ℝ)) < 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hq1p]; linarith
        linarith
      have : (∑ i ∈ range q, (G i : ℝ)) < 2 * (p : ℝ) := by nlinarith
      exact_mod_cast this
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by nlinarith
    rw [ht, ht1, mul_one]
  have hdist_add : ∀ i k : ℕ, k < q → k ≠ 0 →
      (polygonStart q s τ (corn ((i + k) % q)) - polygonStart q s τ (corn i)).val =
      ∑ j ∈ range k, G ((i + j) % q) := by
    intro i k hk hk0
    have hsum_eq : (∑ j ∈ range k, G ((i + j) % q) : ZMod p) =
        polygonStart q s τ (corn ((i + k) % q)) - polygonStart q s τ (corn i) := by
      simp only [G, ZMod.natCast_zmod_val]
      have htel_k : ∀ m ≤ k, ∑ j ∈ range m,
          (polygonStart q s τ (corn (((i + j) % q + 1) % q)) -
            polygonStart q s τ (corn ((i + j) % q))) =
          polygonStart q s τ (corn ((i + m) % q)) - polygonStart q s τ (corn (i % q)) := by
        intro m _
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, ih (by omega),
              show ((i + m) % q + 1) % q = (i + (m + 1)) % q by rw [Nat.mod_add_mod, Nat.add_assoc]]
          ring
      exact (htel_k k le_rfl).trans (by simp [corn, ZMod.natCast_mod])
    have hltp : ∑ j ∈ range k, G ((i + j) % q) < p := by
      rw [← hsum_G]
      have hsub : (range k).image (fun j => (i + j) % q) ⊂ range q := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact mem_range.2 (Nat.mod_lt _ (by omega))
        · intro heq
          have hcard := congrArg Finset.card heq
          have hle := Finset.card_image_le (s := range k) (f := fun j => (i + j) % q)
          rw [card_range] at hcard hle; omega
      have hsum_im : ∑ j ∈ range k, G ((i + j) % q) =
          ∑ x ∈ (range k).image (fun j => (i + j) % q), G x := by
        refine (Finset.sum_image fun a ha b hb hab => ?_).symm
        have ha' : a < q := by have := mem_range.1 ha; omega
        have hb' : b < q := by have := mem_range.1 hb; omega
        have h1 : (a : ZMod q) = (b : ZMod q) := by
          have : ((i + a : ℕ) : ZMod q) = ((i + b : ℕ) : ZMod q) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).2 hab
          push_cast at this; linear_combination this
        rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
      rw [hsum_im]
      obtain ⟨x, hx1, hx2⟩ := Finset.exists_of_ssubset hsub
      exact Finset.sum_lt_sum_of_subset hsub.subset hx1 hx2 (hG_pos x (mem_range.1 hx1))
        (fun _ _ _ => Nat.zero_le _)
    rw [← hsum_eq, ← Nat.cast_sum, ZMod.val_natCast_of_lt hltp]
  have hstartGap_eq : ∀ i < q, startGap (polygonStart q s τ) (corn i) = G i := by
    intro i hi
    refine le_antisymm ?_ ?_
    · have hne : corn ((i + 1) % q) ≠ corn i := by
        intro h
        have h1 : (i + 1) % q = i :=
          (hrk_corn _ (Nat.mod_lt _ (by omega))).symm.trans (by rw [h, hrk_corn i hi])
        by_cases hlt : i + 1 < q
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · rw [show i + 1 = q by omega, Nat.mod_self] at h1; omega
      exact startGap_le hne
    · obtain ⟨n, hn, hval⟩ := exists_startGap (polygonStart q s τ) (corn i)
      rw [← hval]
      let k := (rk n + q - i) % q
      have hk_lt : k < q := Nat.mod_lt _ (by omega)
      have hrn : rk n < q := ZMod.val_lt _
      have hk_ne : k ≠ 0 := by
        intro hk0
        have : rk n = i := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hk0
          have ht_pos : 0 < t := by
            rcases Nat.eq_zero_or_pos t with rfl | h
            · omega
            · exact h
          have ht_lt : t < 2 := by
            by_contra h
            have : q * 2 ≤ q * t := Nat.mul_le_mul_left q (by omega)
            omega
          have ht1 : t = 1 := by omega
          rw [ht1, mul_one] at ht; omega
        exact hn (by rw [← hcorn_rk n, this])
      have hcorn_k : corn ((i + k) % q) = n := by
        rw [show (i + k) % q = rk n by
          simp only [k]
          rw [Nat.add_mod_mod, show i + (rk n + q - i) = rk n + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hrn]]
        exact hcorn_rk n
      rw [← hcorn_k, hdist_add i k hk_lt hk_ne]
      have h0mem : 0 ∈ range k := mem_range.2 (by omega)
      simpa [Nat.mod_eq_of_lt hi] using Finset.single_le_sum (f := fun j => G ((i + j) % q)) (fun _ _ => Nat.zero_le _) h0mem
  have hstep_only1 : ∀ m x : ZMod q, x ≠ m →
      (polygonStart q s τ x - polygonStart q s τ m).val < L → x = corn ((rk m + 1) % q) := by
    intro m x hxm hxL
    set i := rk m
    have hi : i < q := ZMod.val_lt _
    have hm : corn i = m := hcorn_rk m
    have hrx : rk x < q := ZMod.val_lt _
    let k := (rk x + q - i) % q
    have hk_lt : k < q := Nat.mod_lt _ (by omega)
    have hk_ne : k ≠ 0 := by
      intro hk0
      have : rk x = i := by
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hk0
        have ht_pos : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · omega
          · exact h
        have ht_lt : t < 2 := by
          by_contra h
          have : q * 2 ≤ q * t := Nat.mul_le_mul_left q (by omega)
          omega
        have ht1 : t = 1 := by omega
        rw [ht1, mul_one] at ht; omega
      exact hxm (by rw [← hcorn_rk x, this, hm])
    have hcx : corn ((i + k) % q) = x := by
      rw [show (i + k) % q = rk x by
        simp only [k]
        rw [Nat.add_mod_mod, show i + (rk x + q - i) = rk x + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hrx]]
      exact hcorn_rk x
    rw [← hm, ← hcx, hdist_add i k hk_lt hk_ne] at hxL
    by_cases hk1 : k = 1
    · rw [← hcx, hk1]
    · exfalso
      have hsub : ({0, 1} : Finset ℕ) ⊆ range k := fun j hj => by
        simp only [mem_insert, mem_singleton] at hj; exact mem_range.2 (by omega)
      have hpair : G i + G ((i + 1) % q) ≤ ∑ j ∈ range k, G ((i + j) % q) := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => G ((i + j) % q)) hsub
          fun _ _ _ => Nat.zero_le _
        rw [sum_pair (by omega)] at this; simpa [Nat.mod_eq_of_lt hi] using this
      have := hL_le_sum i hi
      omega
  refine ⟨τ, L, ⟨hτ_ne, ?_, ?_, ?_⟩, hL_le⟩
  · intro m n n' hnm hn'm hmn hmn'
    exact (hstep_only1 m n hnm hmn).trans (hstep_only1 m n' hn'm hmn').symm
  · intro m n hnm hmn
    have hn_eq := hstep_only1 m n hnm hmn
    rw [hn_eq]
    have hdiff : corn ((rk m + 1) % q) - m = (2 : ZMod q) := by
      calc corn ((rk m + 1) % q) - m
          = corn ((rk m + 1) % q) - corn (rk m) := by rw [hcorn_rk m]
        _ = (2 : ZMod q) := by
            simp only [corn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]; ring
    constructor
    · intro h
      have : (2 : ZMod q) = 1 := by rw [← hdiff, h]; ring
      have : (1 : ZMod q) = 0 := by linear_combination this
      exact one_ne_zero this
    · intro h
      have : (2 : ZMod q) = -1 := by rw [← hdiff]; linear_combination -h
      have : (3 : ZMod q) = 0 := by linear_combination this
      have : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 (by simpa using this)
      have := Nat.le_of_dvd (by norm_num) this; omega
  · refine ⟨corn 0, corn 2, ?_, ?_⟩
    · rw [hstartGap_eq 0 (by omega), hstartGap_eq 2 (by omega)]
      have h0 := (abs_le.1 (hG_near 0 (by omega))).2
      have h2 := (abs_le.1 (hG_near 2 (by omega))).2
      have : (G 0 : ℝ) + (G 2 : ℝ) ≤ (L : ℝ) := by
        simp only [gapR, ↓reduceIte, ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at h0 h2
        linarith only [h0, h2, hL_lo, mul_le_mul_of_nonneg_right hε2 hpp.le, mul_pos hε_pos hpp]
      have hle : G 0 + G 2 ≤ L := by exact_mod_cast this
      omega
    · intro m
      rw [hstartGap_eq 0 (by omega), hstartGap_eq 2 (by omega)]
      rw [(hcorn_rk m).symm, hstartGap_eq (rk m) (ZMod.val_lt _)]
      have h0 := (abs_le.1 (hG_near 0 (by omega))).1
      have h2hi := (abs_le.1 (hG_near 2 (by omega))).2
      have h2lo := (abs_le.1 (hG_near 2 (by omega))).1
      have hm_hi := (abs_le.1 (hG_near (rk m) (ZMod.val_lt _))).2
      have hlt02 : G 0 < G 2 := by
        simp only [gapR, ↓reduceIte, ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at h0 h2lo
        have h1 : (p : ℝ) * α - ε * (p : ℝ) ≤ (G 0 : ℝ) := by
          linarith only [h0]
        have h2 : (p : ℝ) * β - ε * (p : ℝ) ≤ (G 2 : ℝ) := by
          linarith only [h2lo]
        have h0hi := (abs_le.1 (hG_near 0 (by omega))).2
        simp only [gapR, ↓reduceIte] at h0hi
        have h3 : (G 0 : ℝ) ≤ (p : ℝ) * α + ε * (p : ℝ) := by
          linarith only [h0hi]
        have hgap : (2 * ε) * (p : ℝ) < (β - α) * (p : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith only [hε1, hε_pos]) hpp
        have : (G 0 : ℝ) < (G 2 : ℝ) := by linarith only [h2, h3, hgap]
        exact_mod_cast this
      have hd_le : (G 0).gcd (G 2) ≤ G 2 - G 0 :=
        Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hdiff_hi : ((G 2 - G 0 : ℕ) : ℝ) ≤ (β - α + 2 * ε) * (p : ℝ) := by
        rw [Nat.cast_sub hlt02.le]
        simp only [gapR, ↓reduceIte, ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at h0 h2hi
        linarith only [h0, h2hi]
      have hBm := hB_hi (rk m)
      have hm_le : (G (rk m) : ℝ) ≤ (p : ℝ) * B + ε * (p : ℝ) := by
        linarith only [hm_hi, mul_le_mul_of_nonneg_left hBm hpp.le]
      have htot : (G (rk m) : ℝ) + ((G 2 - G 0 : ℕ) : ℝ) ≤ (L : ℝ) := by
        linarith only [hm_le, hdiff_hi, hL_lo,
          mul_le_mul_of_nonneg_right hε3 hpp.le, mul_pos hε_pos hpp]
      have : G (rk m) + (G 2 - G 0) ≤ L := by exact_mod_cast htot
      omega

/-- **The whole line for every large prime.** For every prime `q ≥ 5`, there exists `P : ℕ` such
that for every non-abelian group `G` of order `p q` with `p ≥ P` prime and `q < p`, and every
generating set `S` whose elements of order `q` all lie in one subgroup `H` of order `q` and cover
`H \ {1}` up to inverses, `mulCayley S` has a fair traversal. -/
theorem fair_order_pq_full_line_of_large {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    ∃ P : ℕ, ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ},
      p.Prime → q < p → P ≤ p →
      Fintype.card G = p * q → (¬ ∀ a b : G, a * b = b * a) → ∀ S : Finset G,
      Subgroup.closure (S : Set G) = ⊤ →
      ∀ H : Subgroup G, Nat.card H = q → (∀ s ∈ S, orderOf s = q → s ∈ H) →
      (∀ g ∈ H, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
        (P' : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
        (∀ i, (P' i).IsHamiltonian) ∧
          ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
            (univ.filter fun i => e ∈ (P' i).edges).card = k := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨P, hP⟩ := exists_polygonChoice_of_large hq hq3
  refine ⟨P, fun {G} _ _ _ {p} hp hqp hPp hG hnc S hS H hH hSH hHS => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨φ, hφ⟩ := exists_isPQ hp hqp hG hnc
  obtain ⟨n, hn, hn1⟩ : ∃ n : G, φ n = 1 ∧ n ≠ 1 := by
    have hcard_gt : 1 < Fintype.card φ.ker := by
      rw [← Nat.card_eq_fintype_card, hφ.card_ker]; exact hp.one_lt
    obtain ⟨⟨n, hn⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt 1
    exact ⟨n, hn, fun h => hne (Subtype.ext h)⟩
  obtain ⟨c, hc⟩ : ∃ c : G, φ c ≠ 1 := by
    by_contra! h
    have htop : φ.ker = ⊤ := (Subgroup.eq_top_iff' φ.ker).2 fun g => h g
    have h1 := hφ.card_ker
    rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, hφ.card] at h1
    nlinarith [hp.pos, hq.one_lt]
  obtain ⟨s, hs1, hs, -⟩ := hφ.exists_conj hp hn hn1 hc
  obtain ⟨τ, L, hpoly, hL⟩ := hP hPp s hs1 hs
  exact fair_order_pq_of_polygons hp hq hqp hq3 hG hnc S hS H hH hSH hHS
    ⟨s, τ, L, hs1, hs, hpoly, hL⟩

end FairOrderPQ
