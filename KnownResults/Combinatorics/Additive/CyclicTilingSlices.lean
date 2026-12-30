module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Slices of a factorization of a cyclic group: the common complement

Let `A ⊕ B = ℤ/pM` with `p` prime, and let `B` meet the classes modulo `p` equally. Cut both sets by the lowest
digit in base `p`. The slices of `A`, each moved by a suitable amount, make together one complement in `ℤ/M` of
every slice of `B`. This is the step that gives the condition (T2) of Coven and Meyerowitz by induction on the
length (`CovenMeyerowitzT2.lean`, where the slices are defined). Here is its core, on polynomials with natural
coefficients and their values at the roots of unity (`M = R L`, `p ∤ R`):

* `CyclicTiling.sum_mul_eq_zero`: two families `E`, `D` of `p` polynomials satisfy conditions at the `M`-th
  roots of unity, which the slices do; then `∑ E r * D q` vanishes at each of them but 1, for each `q`.

**The proof.** The number of times `E r * D q` reaches a class `i` modulo `M` is a table `m r q i`. On each
diagonal `r + q = c` it adds up to 1, and it depends on `i` modulo `R` only (`eq_of_sum_mul_pow_eq`: a function
on `ℤ/M` is known from its sums at the roots of unity). For the row sums `T` and an entry `m`, the product `T (T
- p m)` vanishes at the `R`-th roots of unity, so `X ^ R - 1` divides `T ^ 2` modulo `p`; it has no square
factor there, so the row sums are multiples of `p`. The table has the sum `p`, so one row is not 0, and it is
`1, …, 1` (`sum_column_eq_one`).

## Sources

* W. Hu, C. Li, C. Wang, E. Wang, J. Wu, F. Zhu, *Integer tiles are spectral sets: a proof of the
  Coven-Meyerowitz conjecture*, https://arxiv.org/abs/2609.14026v2, Thm 1.3 p. 3, proof pp. 6-8 (preprint).
* P. Prajapati, *Coven-Meyerowitz T2 necessity through coprime stripe collapse*,
  https://arxiv.org/abs/2609.22280v1, Lemmas 4 and 5 pp. 4-5 (preprint).

Both articles cut the table into full rows and full columns and exclude the columns by a square that is 0 modulo
`p`. Here the square is that of the row sums, and no columns are needed. The argument is written out in
`notes/problems/coven-meyerowitz-t2.md`; the Lean was written from it, not from another Lean proof.
-/

@[expose] public section

open Finset Polynomial

namespace CyclicTiling

/-- The value of a polynomial with natural coefficients at a complex number. -/
noncomputable abbrev ev (z : ℂ) (a : ℕ[X]) : ℂ := aeval z a

/-! ### Functions on `ℤ/n` and their values at the roots of unity -/

/-- A function on `{0, …, n - 1}` is known from its sums at the `n`-th roots of unity. -/
theorem eq_of_sum_mul_pow_eq {n : ℕ} (hn : 0 < n) {u v : ℕ → ℂ}
    (h : ∀ z : ℂ, z ^ n = 1 → ∑ i ∈ range n, u i * z ^ i = ∑ i ∈ range n, v i * z ^ i) {i : ℕ}
    (hi : i < n) : u i = v i := by
  set P : ℂ[X] := ∑ j ∈ range n, C (u j - v j) * X ^ j with hP
  have hdeg : P.natDegree < n := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := n - 1) _ _ fun j hj => ?_) (by omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hj; omega)
  have h0 : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (nthRootsFinset n (1 : ℂ)) (fun z hz => ?_) ?_
    · have := h z ((mem_nthRootsFinset hn _).1 hz)
      simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
        sum_sub_distrib, this, sub_self]
    · rwa [(Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset]
  have hc : P.coeff i = u i - v i := by
    simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, hi, ite_true]
  rw [h0, coeff_zero] at hc
  exact (sub_eq_zero.1 hc.symm)

/-- How often `g`, a sum of powers of `X`, reaches the class of `i` modulo `n`. -/
def classSum (n : ℕ) (g : ℕ[X]) (i : ℕ) : ℕ := ∑ k ∈ g.support with k % n = i, g.coeff k

/-- The value of a polynomial as a sum over its exponents. -/
theorem ev_eq_sum_support (g : ℕ[X]) (z : ℂ) : ev z g = ∑ k ∈ g.support, (g.coeff k : ℂ) * z ^ k := by
  rw [ev, aeval_eq_sum_range' (n := g.natDegree + 1) (by omega)]
  simp only [nsmul_eq_mul]
  exact (sum_subset (fun k hk => mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk)))
    fun k _ hk => by simp [notMem_support_iff.1 hk]).symm

/-- The class sums of `g` have the values of `g` at the `n`-th roots of unity. -/
theorem sum_classSum {n : ℕ} (hn : 0 < n) (g : ℕ[X]) {z : ℂ} (hz : z ^ n = 1) :
    ∑ i ∈ range n, (classSum n g i : ℂ) * z ^ i = ev z g := by
  rw [ev_eq_sum_support, ← sum_fiberwise_of_maps_to (s := g.support) (g := fun k => k % n) (t := range n)
    fun k _ => mem_range.2 (Nat.mod_lt _ hn)]
  refine sum_congr rfl fun i _ => ?_
  rw [classSum, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← (mem_filter.1 hk).2, ← pow_eq_pow_mod k hz]

/-- The sum of the powers of an `n`-th root of unity other than 1. -/
theorem sum_pow_eq_zero {n : ℕ} {z : ℂ} (hz : z ^ n = 1) (h1 : z ≠ 1) : ∑ i ∈ range n, z ^ i = 0 := by
  rw [geom_sum_eq h1, hz, sub_self, zero_div]

/-- The degree of `X ^ n - 1`. -/
theorem natDegree_X_pow_sub_one' {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) :
    (X ^ n - 1 : S[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : S))

/-- A sum over `R L` terms whose coefficients repeat after `R`. -/
theorem sum_range_mul_mod (R L : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    ∑ i ∈ range (R * L), f (i % R) * z ^ i = (∑ i ∈ range R, f i * z ^ i) * ∑ j ∈ range L, (z ^ R) ^ j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hi), pow_add, pow_mul]
    ring

/-- A polynomial with integer coefficients that vanishes at the `n`-th roots of unity is a multiple
of `X ^ n - 1`. -/
theorem X_pow_sub_one_dvd {n : ℕ} (hn : 0 < n) {P : ℤ[X]} (h : ∀ z : ℂ, z ^ n = 1 → aeval z P = 0) :
    (X ^ n - 1 : ℤ[X]) ∣ P := by
  have hm : (X ^ n - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hn.ne'
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set Q := P %ₘ (X ^ n - 1) with hQ
  have hdeg : Q.natDegree < n := by
    have := natDegree_modByMonic_lt P hm (fun h => by
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_one', natDegree_one] at this
      omega)
    rwa [natDegree_X_pow_sub_one'] at this
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine (Polynomial.map_eq_zero_iff hinj).1 ?_
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (nthRootsFinset n (1 : ℂ)) (fun z hz => ?_) ?_
  · have hz := (mem_nthRootsFinset hn _).1 hz
    have h2 : aeval z Q = 0 := by
      have h3 := congrArg (aeval z) (modByMonic_add_div P (X ^ n - 1))
      simpa [hz, h z hz] using h3
    rwa [eval_map, ← algebraMap_int_eq, ← aeval_def]
  · rw [(Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset, natDegree_map_eq_of_injective hinj]
    exact hdeg

/-! ### The counting step -/

/-- A square table of natural numbers whose rows have sums divisible by `p` and whose `p` diagonals have the
sum 1 has columns of sum 1. -/
theorem sum_column_eq_one {p : ℕ} [Fact p.Prime] {f : ZMod p → ZMod p → ℕ}
    (hrow : ∀ r, p ∣ ∑ q, f r q) (hdiag : ∀ c, ∑ r, f r (c - r) = 1) (q : ZMod p) :
    ∑ r, f r q = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htot : ∑ r, ∑ q, f r q = p := by
    have h1 : ∀ r, ∑ q, f r q = ∑ c, f r (c - r) := fun r =>
      (Equiv.sum_comp (Equiv.subRight r) (f r)).symm
    rw [sum_congr rfl fun r _ => h1 r, sum_comm]
    rw [sum_congr rfl fun c _ => hdiag c]
    simp [ZMod.card]
  obtain ⟨r₀, -, hr₀⟩ : ∃ r ∈ univ, f r (0 - r) ≠ 0 := by
    by_contra! h
    have := hdiag 0
    rw [sum_eq_zero h] at this
    omega
  have hpos : 0 < ∑ q, f r₀ q :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hr₀) (single_le_sum (f := f r₀) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hle := Nat.le_of_dvd hpos (hrow r₀)
  have hz : ∀ r ≠ r₀, ∀ q, f r q = 0 := by
    intro r hr q
    have h2 := add_sum_erase univ (fun r => ∑ q, f r q) (mem_univ r₀)
    have h3 : ∑ q, f r q ≤ ∑ r ∈ univ.erase r₀, ∑ q, f r q :=
      single_le_sum (f := fun r => ∑ q, f r q) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hr, mem_univ r⟩)
    have h4 : f r q ≤ ∑ q, f r q := single_le_sum (f := f r) (fun _ _ => Nat.zero_le _) (mem_univ q)
    omega
  have h5 := hdiag (q + r₀)
  rw [sum_eq_single r₀ (fun r _ hr => hz r hr _) (by simp), add_sub_cancel_right] at h5
  rw [sum_eq_single r₀ (fun r _ hr => hz r hr _) (by simp), h5]

/-! ### The sum of the slices of one factor completes each slice of the other -/

variable {p R L : ℕ} [hp : Fact p.Prime]

/-- **The sum of one family completes each member of the other.** `E` and `D` are families of `p` polynomials.
At a root of unity `w` of order dividing `R L`: if `w ^ R ≠ 1`, all products `E r * D q` are 0 (`h1`); if `w ^ R
= 1` and `w ≠ 1`, all the `E r` agree or all the `D q` do (`h2`), and the product of the two sums is 0 (`h2'`);
at 1 the `D q` agree (`h3`) and the product of the sums is `p R L` (`h4`). Then `(∑ E r) * D q` is 0 at each `w
≠ 1`, for each `q`. -/
theorem sum_mul_eq_zero (hR : 0 < R) (hpR : ¬ p ∣ R) (hL : 0 < L) {E D : ZMod p → ℕ[X]}
    (h1 : ∀ w : ℂ, w ^ (R * L) = 1 → w ^ R ≠ 1 → ∀ r q, ev w (E r) * ev w (D q) = 0)
    (h2 : ∀ w : ℂ, w ^ R = 1 → w ≠ 1 →
      (∀ r r', ev w (E r) = ev w (E r')) ∨ (∀ q q', ev w (D q) = ev w (D q')))
    (h2' : ∀ w : ℂ, w ^ R = 1 → w ≠ 1 → (∑ r, ev w (E r)) * ∑ q, ev w (D q) = 0)
    (h3 : ∀ q q', ev 1 (D q) = ev 1 (D q'))
    (h4 : (∑ r, ev 1 (E r)) * ∑ q, ev 1 (D q) = p * (R * L)) (q : ZMod p) {w : ℂ}
    (hw : w ^ (R * L) = 1) (hw1 : w ≠ 1) : (∑ r, ev w (E r)) * ev w (D q) = 0 := by
  have hRL : 0 < R * L := Nat.mul_pos hR hL
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  -- the values at the roots of order prime to `p`
  have hE0 {w : ℂ} (hw : w ^ R = 1) (hw1 : w ≠ 1) (h : ∀ r r', ev w (E r) = ev w (E r')) (r) :
      ev w (E r) * ∑ q, ev w (D q) = 0 := by
    have := h2' w hw hw1
    rw [sum_congr rfl fun r' _ => h r' r, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_assoc] at this
    exact (mul_eq_zero.1 this).resolve_left hp0
  have hD0 {w : ℂ} (hw : w ^ R = 1) (hw1 : w ≠ 1) (h : ∀ q q', ev w (D q) = ev w (D q')) (q) :
      (∑ r, ev w (E r)) * ev w (D q) = 0 := by
    have := h2' w hw hw1
    rw [sum_congr rfl fun q' _ => h q' q, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_left_comm] at this
    exact (mul_eq_zero.1 this).resolve_left hp0
  set m : ZMod p → ZMod p → ℕ → ℕ := fun r q i => classSum (R * L) (E r * D q) i with hm
  have hmev (r q) {w : ℂ} (hw : w ^ (R * L) = 1) :
      ∑ i ∈ range (R * L), (m r q i : ℂ) * w ^ i = ev w (E r) * ev w (D q) := by
    rw [hm, sum_classSum hRL _ hw, ev, map_mul]
  -- (a) the diagonals
  have hdiag : ∀ i < R * L, ∀ c, ∑ r, m r (c - r) i = 1 := by
    intro i hi c
    have key := eq_of_sum_mul_pow_eq hRL (u := fun i => ((∑ r, m r (c - r) i : ℕ) : ℂ)) (v := fun _ => 1)
      (fun w hw => ?_) hi
    · exact_mod_cast key
    have hswap : ∑ i ∈ range (R * L), ((∑ r, m r (c - r) i : ℕ) : ℂ) * w ^ i =
        ∑ r, ev w (E r) * ev w (D (c - r)) := by
      simp only [Nat.cast_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => hmev r _ hw
    have hre : ∑ r, ev w (D (c - r)) = ∑ q, ev w (D q) :=
      Equiv.sum_comp (Equiv.subLeft c) fun q => ev w (D q)
    simp only [one_mul]
    rw [hswap]
    by_cases hw1 : w = 1
    · subst hw1
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [sum_congr rfl fun r _ => by rw [h3 (c - r) 0], ← sum_mul]
      rw [sum_congr rfl fun q' _ => h3 q' 0, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_left_comm] at h4
      rw [mul_left_cancel₀ hp0 h4]
      push_cast; ring
    rw [sum_pow_eq_zero hw hw1]
    by_cases hwR : w ^ R = 1
    · rcases h2 w hwR hw1 with h | h
      · rw [sum_congr rfl fun r _ => by rw [h r 0], ← mul_sum, hre, hE0 hwR hw1 h]
      · rw [sum_congr rfl fun r _ => by rw [h (c - r) 0], ← sum_mul, hD0 hwR hw1 h]
    · exact sum_eq_zero fun r _ => h1 w hw hwR _ _
  -- (b) the table depends on `i` modulo `R`
  have hper : ∀ r q, ∀ i < R * L, L * m r q i = classSum R (E r * D q) (i % R) := by
    intro r q i hi
    have key := eq_of_sum_mul_pow_eq hRL (u := fun i => (L : ℂ) * m r q i)
      (v := fun i => (classSum R (E r * D q) (i % R) : ℂ)) (fun w hw => ?_) hi
    · exact_mod_cast key
    rw [sum_range_mul_mod R L (fun i => (classSum R (E r * D q) i : ℂ))]
    simp only [mul_assoc]
    rw [← mul_sum, hmev r q hw]
    by_cases hwR : w ^ R = 1
    · rw [sum_classSum hR _ hwR, show ev w (E r * D q) = ev w (E r) * ev w (D q) from map_mul _ _ _]
      simp [hwR, mul_comm]
    · rw [h1 w hw hwR, mul_zero, sum_pow_eq_zero (by rwa [← pow_mul]) hwR, mul_zero]
  have hmod : ∀ r q, ∀ i < R * L, m r q i = m r q (i % R) := by
    intro r q i hi
    have hi' : i % R < R * L := lt_of_lt_of_le (Nat.mod_lt _ hR) (Nat.le_mul_of_pos_right _ hL)
    refine Nat.eq_of_mul_eq_mul_left hL ?_
    rw [hper r q i hi, hper r q _ hi', Nat.mod_mod]
  -- the rows are divisible by `p`
  have hrow : ∀ i < R * L, ∀ r, p ∣ ∑ q, m r q i := by
    intro i hi r
    simp only [hmod r _ i hi]
    have hiR : i % R < R := Nat.mod_lt _ hR
    generalize i % R = j at hiR
    let P : ZMod p → ℤ[X] := fun q => ∑ i ∈ range R, C (m r q i : ℤ) * X ^ i
    let T : ℤ[X] := ∑ q, P q
    have hPev (q) {w : ℂ} (hw : w ^ R = 1) : (L : ℂ) * aeval w (P q) = ev w (E r) * ev w (D q) := by
      rw [ev, ev, ← map_mul, ← ev, ← sum_classSum hR _ hw, map_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have h5 := hper r q i (lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ hL))
      rw [Nat.mod_eq_of_lt hi] at h5
      rw [← h5]
      simp [mul_assoc]
    have hTev {w : ℂ} (hw : w ^ R = 1) : (L : ℂ) * aeval w T = ev w (E r) * ∑ q, ev w (D q) := by
      rw [map_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun q _ => hPev q hw
    have hdvd : (X ^ R - 1 : ℤ[X]) ∣ T * (T - C (p : ℤ) * P 0) := by
      refine X_pow_sub_one_dvd hR fun w hw => ?_
      have hD (h : ∀ q q', ev w (D q) = ev w (D q')) : aeval w (T - C (p : ℤ) * P 0) = 0 := by
        refine (mul_eq_zero.1 (?_ : (L : ℂ) * _ = 0)).resolve_left hL0
        rw [map_sub, mul_sub, hTev hw, map_mul, mul_left_comm, hPev 0 hw, sum_congr rfl fun q _ => h q 0]
        simp [ZMod.card]
        ring
      rw [map_mul]
      by_cases hw1 : w = 1
      · subst hw1; rw [hD h3, mul_zero]
      rcases h2 w hw hw1 with h | h
      · have : aeval w T = 0 := (mul_eq_zero.1 ((hTev hw).trans (hE0 hw hw1 h r))).resolve_left hL0
        rw [this, zero_mul]
      · rw [hD h, mul_zero]
    -- modulo `p`
    let φ := Int.castRingHom (ZMod p)
    have hφ : (X ^ R - 1 : (ZMod p)[X]) ∣ T.map φ ^ 2 := by
      have := Polynomial.map_dvd φ hdvd
      simpa [φ, sq] using this
    have hR0 : (R : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hT : (X ^ R - 1 : (ZMod p)[X]) ∣ T.map φ :=
      (X_pow_sub_one_separable_iff.2 hR0).squarefree.isRadical 2 _ hφ
    have hcoef (i) (hi : i < R) : T.coeff i = ∑ q, (m r q i : ℤ) := by
      simp only [T, P, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, hi, ite_true]
    have hT0 : T.map φ = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hT ?_
      rw [natDegree_X_pow_sub_one']
      refine lt_of_le_of_lt natDegree_map_le (lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := R - 1) _ _
        fun q _ => natDegree_sum_le_of_forall_le _ _ fun i hi => ?_) (by omega))
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
    have h6 := congrArg (fun P => P.coeff j) hT0
    simp only [coeff_map, hcoef j hiR, coeff_zero, φ] at h6
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h6
  -- the columns
  have hcol : ∀ i < R * L, ∑ r, m r q i = 1 := fun i hi =>
    sum_column_eq_one (f := fun r q => m r q i) (hrow i hi) (hdiag i hi) q
  calc (∑ r, ev w (E r)) * ev w (D q) = ∑ i ∈ range (R * L), ((∑ r, m r q i : ℕ) : ℂ) * w ^ i := by
        simp only [Nat.cast_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun r _ => (hmev r q hw).symm
    _ = ∑ i ∈ range (R * L), w ^ i := sum_congr rfl fun i hi => by rw [hcol i (mem_range.1 hi)]; simp
    _ = 0 := sum_pow_eq_zero hw hw1

end CyclicTiling
