module

public import KnownResults.Combinatorics.Additive.CyclicTilingSlices
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# The condition (T2) of Coven and Meyerowitz, for every length

Let `A ⊕ B = ℤ/N`. If `Φ_s` divides the mask of `A` for some powers `s` of different primes, then `Φ_d` divides
it for their product `d`: this is (T2), conjectured for all tiles. Here it is proved, on polynomials with
natural coefficients:

* `CyclicTiling.IsPair N a b`: `a(1) b(1) = N`, and `a b` vanishes at the other `N`-th roots of unity, as the
  masks of a factorization of `ℤ/N` do;
* `CyclicTiling.IsPair.hasT2`: then `a` vanishes at each order `d ∣ N`, `d ≠ 1`, as soon as it does at the exact
  prime powers of `d`;
* `CyclicTiling.IsPair.joined_turned`: the slices of `a` in base `p`, shifted in any way by multiples of the
  part `R` of `N` prime to `p`, make with each slice of `b` a pair of length `N / p`, if `b` vanishes at the
  order `p`;
* `CyclicTiling.IsPair.not_both`: an order that is a prime power belongs to one of `a`, `b` only.

The form on sets of `ℤ/N`, with PaperLib's statement of the conjecture and tile ⇒ spectral, is in
`KnownResultsPaperLib/Combinatorics/Additive/CovenMeyerowitzConjecture.lean`.

**The proof** is by induction on `N`, one prime `p` of `d` at a time; `d' = d / p`. If `a` vanishes at the order
`p`, its slices do at the order `d'` by induction, and so does `a` at `d`. If `b` does, the joined slices of `a`
vanish at `d'` for all shifts; two shifts that differ for one slice show that each slice does. It is written out
in `notes/problems/coven-meyerowitz-t2.md`; the Lean was written from it, not from another Lean proof.

## Sources

* The conditions: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*, J.
  Algebra 212 (1999) 161–174, https://arxiv.org/abs/math/9802122, p. 2; an order belongs to one factor: Lemma
  2.1 p. 5.
* The theorem, two preprints: W. Hu, C. Li, C. Wang, E. Wang, J. Wu, F. Zhu, *Integer tiles are spectral sets: a
  proof of the Coven-Meyerowitz conjecture*, https://arxiv.org/abs/2609.14026v2, Thm 1.1 p. 2, whose plan is
  followed (Thm 1.3 p. 3, Prop. 4.1 p. 8, the induction p. 9); P. Prajapati, *Coven-Meyerowitz T2 necessity
  through coprime stripe collapse*, https://arxiv.org/abs/2609.22280v1, Thm 6 p. 6, for the shift `κ` in place
  of coordinates (§3 p. 4) and the comparison of two shifts (p. 6). Prajapati's preprint comes with a Lean proof
  of its own (`infinityscroll/coven-meyerowitz-t2`), not used here.
-/

@[expose] public section

open Finset Polynomial

namespace CyclicTiling

/-! ### Pairs and orders -/

/-- Two polynomials with natural coefficients are a *pair of length `n`* when their product is `n` at 1 and 0 at
the other `n`-th roots of unity. The masks of a factorization of `ℤ/n` are one. -/
structure IsPair (n : ℕ) (a b : ℕ[X]) : Prop where
  one : ev 1 a * ev 1 b = n
  zero : ∀ z : ℂ, z ^ n = 1 → z ≠ 1 → ev z a * ev z b = 0

/-- The two factors can be exchanged. -/
theorem IsPair.symm {n : ℕ} {a b : ℕ[X]} (h : IsPair n a b) : IsPair n b a :=
  ⟨by rw [mul_comm, h.one], fun z hz hz1 => by rw [mul_comm, h.zero z hz hz1]⟩

/-- `a` vanishes at the primitive `n`-th roots of unity. -/
def Vanishes (a : ℕ[X]) (n : ℕ) : Prop := ∀ z : ℂ, IsPrimitiveRoot z n → ev z a = 0

/-- `a` is 0 at one primitive `n`-th root of unity exactly when `Φ_n` divides it. -/
theorem vanishes_iff {a : ℕ[X]} {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    ev z a = 0 ↔ cyclotomic n ℤ ∣ a.map (Nat.castRingHom ℤ) := by
  have h1 : ev z a = aeval z (a.map (Nat.castRingHom ℤ)) := by
    rw [ev, aeval_def, aeval_def, eval₂_map]
    congr 1
  rw [h1, cyclotomic_eq_minpoly hz hn, minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral hn)]

/-- One primitive root is enough. -/
theorem Vanishes.of_eq_zero {a : ℕ[X]} {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (h : ev z a = 0) : Vanishes a n := fun _ hw =>
  (vanishes_iff hn hw).2 ((vanishes_iff hn hz).1 h)

/-- Vanishing at an order, by divisibility. -/
theorem vanishes_iff_dvd {a : ℕ[X]} {n : ℕ} (hn : 0 < n) :
    Vanishes a n ↔ cyclotomic n ℤ ∣ a.map (Nat.castRingHom ℤ) :=
  ⟨fun h => (vanishes_iff hn (Complex.isPrimitiveRoot_exp n hn.ne')).1 (h _ (Complex.isPrimitiveRoot_exp n hn.ne')),
    fun h _ hz => (vanishes_iff hn hz).2 h⟩

/-- Each order `n ≠ 1` that divides the length belongs to one of the factors at least. -/
theorem IsPair.vanishes_or {N n : ℕ} {a b : ℕ[X]} (h : IsPair N a b) (hN : 0 < N) (hn : n ∣ N) (hn1 : n ≠ 1) :
    Vanishes a n ∨ Vanishes b n := by
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn hN
  have hz := Complex.isPrimitiveRoot_exp n hn0.ne'
  have := h.zero _ ((hz.pow_eq_one_iff_dvd N).2 hn) (hz.ne_one (by omega))
  exact (mul_eq_zero.1 this).imp (.of_eq_zero hn0 hz) (.of_eq_zero hn0 hz)

/-- As many powers of `q` as orders `q ^ j` at which `a` vanishes divide `a(1)`. -/
theorem pow_card_dvd {q : ℕ} (hq : q.Prime) (a : ℕ[X]) (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≠ 0)
    (h : ∀ j ∈ J, Vanishes a (q ^ j)) : q ^ J.card ∣ a.eval 1 := by
  have h1 : ∏ j ∈ J, cyclotomic (q ^ j) ℤ ∣ a.map (Nat.castRingHom ℤ) := by
    refine Finset.prod_dvd_of_isRelPrime (fun i _ j _ hij => ?_) fun j hj =>
      (vanishes_iff_dvd (pow_pos hq.pos _)).1 (h j hj)
    refine (cyclotomic.irreducible (pow_pos hq.pos _)).isRelPrime_iff_not_dvd.2 fun hd => hij ?_
    have := eq_of_monic_of_associated (cyclotomic.monic _ ℤ) (cyclotomic.monic _ ℤ)
      ((cyclotomic.irreducible (pow_pos hq.pos i)).associated_of_dvd (cyclotomic.irreducible (pow_pos hq.pos j)) hd)
    exact Nat.pow_right_injective hq.two_le (cyclotomic_injective this)
  have h2 := eval_dvd (x := (1 : ℤ)) h1
  have hq1 : ∀ j ∈ J, eval 1 (cyclotomic (q ^ j) ℤ) = q := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hJ j hj)
    have := Fact.mk hq
    exact eval_one_cyclotomic_prime_pow k
  rw [eval_prod, prod_congr rfl hq1, prod_const] at h2
  have h3 : (a.map (Nat.castRingHom ℤ)).eval 1 = (a.eval 1 : ℕ) := by
    rw [eval_one_map]; rfl
  rw [h3] at h2
  exact_mod_cast h2

/-- The value at 1 is a natural number. -/
theorem ev_one (a : ℕ[X]) : ev 1 a = (a.eval 1 : ℕ) := by
  rw [ev, aeval_def, ← map_one (algebraMap ℕ ℂ), eval₂_at_apply]; rfl

/-- **An order that is a prime power belongs to one factor only** (Coven, Meyerowitz, Lemma 2.1). -/
theorem IsPair.not_both {N : ℕ} {a b : ℕ[X]} (h : IsPair N a b) (hN : 0 < N) {q j : ℕ} (hq : q.Prime)
    (hj : j ≠ 0) (hd : q ^ j ∣ N) (ha : Vanishes a (q ^ j)) (hb : Vanishes b (q ^ j)) : False := by
  classical
  set K := N.factorization q with hK
  set Ja := (Icc 1 K).filter fun j => Vanishes a (q ^ j) with hJa
  set Jb := (Icc 1 K).filter fun j => Vanishes b (q ^ j) with hJb
  have hle {i : ℕ} : q ^ i ∣ N ↔ i ≤ K := hq.pow_dvd_iff_le_factorization hN.ne'
  have hjK : j ∈ Icc 1 K := mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hj, hle.1 hd⟩
  have hun : Ja ∪ Jb = Icc 1 K := by
    rw [hJa, hJb, ← filter_or]
    refine filter_true_of_mem fun i hi => ?_
    have := mem_Icc.1 hi
    exact h.vanishes_or hN (hle.2 this.2) (Nat.one_lt_pow (by omega) hq.one_lt).ne'
  have hin : 0 < (Ja ∩ Jb).card :=
    card_pos.2 ⟨j, mem_inter.2 ⟨mem_filter.2 ⟨hjK, ha⟩, mem_filter.2 ⟨hjK, hb⟩⟩⟩
  have hcard := card_union_add_card_inter Ja Jb
  rw [hun, Nat.card_Icc] at hcard
  have h1 := pow_card_dvd hq a Ja (fun j hj => by have := mem_Icc.1 (mem_filter.1 hj).1; omega)
    fun j hj => (mem_filter.1 hj).2
  have h2 := pow_card_dvd hq b Jb (fun j hj => by have := mem_Icc.1 (mem_filter.1 hj).1; omega)
    fun j hj => (mem_filter.1 hj).2
  have h3 : a.eval 1 * b.eval 1 = N := by
    have := h.one
    rw [ev_one, ev_one] at this
    exact_mod_cast this
  have h4 := Nat.mul_dvd_mul h1 h2
  rw [h3, ← pow_add, hle] at h4
  omega

/-! ### Slices -/

section Slices

variable {p : ℕ} [hp : Fact p.Prime]

/-- The coefficients of `a` at the exponents `r` modulo `p`: `a = ∑ X ^ r * (slice a r)(X ^ p)`. -/
noncomputable def slice (a : ℕ[X]) (r : ZMod p) : ℕ[X] :=
  ∑ k ∈ a.support with ((k : ℕ) : ZMod p) = r, monomial (k / p) (a.coeff k)

/-- The value at `z` from the slices at `z ^ p`. -/
theorem ev_eq_sum_slice (a : ℕ[X]) (z : ℂ) :
    ev z a = ∑ r : ZMod p, z ^ r.val * ev (z ^ p) (slice a r) := by
  rw [ev_eq_sum_support, ← sum_fiberwise a.support (fun k => ((k : ℕ) : ZMod p))]
  refine sum_congr rfl fun r _ => ?_
  rw [slice, ev, map_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← (mem_filter.1 hk).2, ZMod.val_natCast, aeval_monomial, ← pow_mul]
  have h2 : z ^ k = z ^ (k % p) * z ^ (p * (k / p)) := by rw [← pow_add, Nat.mod_add_div]
  rw [h2, show algebraMap ℕ ℂ (a.coeff k) = (a.coeff k : ℂ) from rfl]
  ring

/-- `X ^ (κ r) * (slice a r)`: with `p κ ≡ 1` modulo `R`, the part of the shift that is prime to `p` is undone.
-/
noncomputable def turned (κ : ℕ) (a : ℕ[X]) (r : ZMod p) : ℕ[X] := X ^ (κ * r.val) * slice a r

/-- The value of a turned slice. -/
theorem ev_turned (κ : ℕ) (a : ℕ[X]) (r : ZMod p) (w : ℂ) :
    ev w (turned κ a r) = w ^ (κ * r.val) * ev w (slice a r) := by
  rw [turned, ev, map_mul, map_pow, aeval_X]

/-- Sums over the residues modulo `p`, with the `p`-th roots of unity: equal sums give equal functions. -/
theorem eq_of_sum_zmod {u v : ZMod p → ℂ}
    (h : ∀ z : ℂ, z ^ p = 1 → ∑ r, u r * z ^ r.val = ∑ r, v r * z ^ r.val) : u = v := by
  have hre (f : ZMod p → ℂ) (z : ℂ) :
      ∑ r, f r * z ^ r.val = ∑ i ∈ range p, f (i : ZMod p) * z ^ i := by
    refine sum_nbij' (fun r => r.val) (fun i => (i : ZMod p)) (fun r _ => mem_range.2 (ZMod.val_lt r))
      (fun _ _ => mem_univ _) (fun r _ => ZMod.natCast_zmod_val r)
      (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) fun r _ => by rw [ZMod.natCast_zmod_val]
  funext r
  have := eq_of_sum_mul_pow_eq hp.out.pos (u := fun i => u (i : ZMod p)) (v := fun i => v (i : ZMod p))
    (fun z hz => by rw [← hre, ← hre, h z hz]) (ZMod.val_lt r)
  simpa using this

/-- A polynomial that is 0 at all the `p`-th roots of `w` has its slices 0 at `w`. -/
theorem ev_slice_eq_zero {a : ℕ[X]} {w : ℂ} (hw : w ≠ 0) (h : ∀ z : ℂ, z ^ p = w → ev z a = 0) (r : ZMod p) :
    ev w (slice a r) = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hp.out.pos
  have hz0 : z ≠ 0 := by rintro rfl; exact hw (by rw [← hz, zero_pow hp.out.ne_zero])
  have := congrFun (eq_of_sum_zmod (p := p) (u := fun r => z ^ r.val * ev w (slice a r)) (v := 0) fun ω hω => ?_) r
  · exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hz0)
  · have h1 := h (z * ω) (by rw [mul_pow, hz, hω, mul_one])
    rw [ev_eq_sum_slice (p := p), mul_pow, hz, hω, mul_one] at h1
    simp only [Pi.zero_apply, zero_mul, sum_const_zero]
    rw [← h1]
    exact sum_congr rfl fun r _ => by rw [mul_pow]; ring

/-- The value at `ξ ω`, `ω` a `p`-th root of unity, from the turned slices. -/
theorem ev_mul_root {κ : ℕ} (a : ℕ[X]) {w : ℂ} (hw : w ^ (p * κ) = w) {ω : ℂ} (hω : ω ^ p = 1) :
    ev (w ^ κ * ω) a = ∑ r : ZMod p, ev w (turned κ a r) * ω ^ r.val := by
  rw [ev_eq_sum_slice (p := p), mul_pow, hω, mul_one, ← pow_mul, mul_comm κ p, hw]
  refine sum_congr rfl fun r _ => ?_
  rw [ev_turned, mul_pow, ← pow_mul]; ring

/-- A polynomial that is 0 at `ξ ω` for each `p`-th root of unity `ω ≠ 1` has equal turned slices. -/
theorem ev_turned_eq {κ : ℕ} {a : ℕ[X]} {w : ℂ} (hw : w ^ (p * κ) = w)
    (h : ∀ ω : ℂ, ω ^ p = 1 → ω ≠ 1 → ev (w ^ κ * ω) a = 0) (r r' : ZMod p) :
    ev w (turned κ a r) = ev w (turned κ a r') := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have key := eq_of_sum_zmod (p := p) (u := fun r => ev w (turned κ a r))
    (v := fun _ => (∑ r : ZMod p, ev w (turned κ a r)) / p) fun ω hω => ?_
  · rw [congrFun key r, congrFun key r']
  · have hs : ∑ r : ZMod p, ω ^ r.val = ∑ i ∈ range p, ω ^ i :=
      sum_nbij' (fun r => r.val) (fun i => (i : ZMod p)) (fun r _ => mem_range.2 (ZMod.val_lt r))
        (fun _ _ => mem_univ _) (fun r _ => ZMod.natCast_zmod_val r)
        (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) fun r _ => rfl
    rw [← mul_sum, hs]
    by_cases h1 : ω = 1
    · subst h1
      simp only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul]
      field_simp
    · rw [← ev_mul_root a hw hω, h ω hω h1, sum_pow_eq_zero hω h1, mul_zero]

/-- The order of a `p`-th root of `w`, when `p` divides the order of `w`. -/
theorem orderOf_of_pow_eq {z w : ℂ} (h : z ^ p = w) (hp' : p ∣ orderOf w) : orderOf z = p * orderOf w := by
  have h1 : p ∣ orderOf z := hp'.trans (h ▸ orderOf_pow_dvd p)
  rw [← h, orderOf_pow_of_dvd hp.out.ne_zero h1, Nat.mul_div_cancel' h1]

/-! ### The smaller pairs -/

/-- The slices of `a`, each shifted by a multiple of `R`, together. -/
noncomputable def joined (κ R : ℕ) (s : ZMod p → ℕ) (a : ℕ[X]) : ℕ[X] :=
  ∑ r : ZMod p, X ^ (R * s r) * turned κ a r

/-- The value of the joined slices. -/
theorem ev_joined (κ R : ℕ) (s : ZMod p → ℕ) (a : ℕ[X]) (w : ℂ) :
    ev w (joined κ R s a) = ∑ r : ZMod p, (w ^ R) ^ s r * ev w (turned κ a r) := by
  rw [joined, ev, map_sum]
  exact sum_congr rfl fun r _ => by rw [map_mul, map_pow, aeval_X, pow_mul]

/-- At an `R`-th root of unity `w` the shifts are not seen: the joined slices have the value of `a` at `w ^ κ`.
-/
theorem ev_joined_of_pow_eq_one {κ R : ℕ} (s : ZMod p → ℕ) (a : ℕ[X]) {w : ℂ} (hw : w ^ (p * κ) = w)
    (hR : w ^ R = 1) : ev w (joined κ R s a) = ev (w ^ κ) a := by
  have := ev_mul_root (p := p) a hw (one_pow p)
  simp only [mul_one, one_pow] at this
  rw [ev_joined, this]
  simp [hR]

variable {R k κ : ℕ}

/-- A root of unity of order dividing `R p ^ k` and not `R` has an order divisible by `p`. -/
theorem dvd_orderOf {w : ℂ} (hw : w ^ (R * p ^ k) = 1) (hwR : w ^ R ≠ 1) : p ∣ orderOf w := by
  by_contra h
  have h1 := orderOf_dvd_of_pow_eq_one hw
  have h2 : (orderOf w).Coprime (p ^ k) := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm.pow_right k
  exact hwR (orderOf_dvd_iff_pow_eq_one.1 (h2.dvd_of_dvd_mul_right h1))

/-- **Slices of a pair.** If `b` vanishes at the order `p`, the slices of `a`, shifted in any way by multiples
of `R`, make with each slice of `b` a pair of length `R p ^ k`. -/
theorem IsPair.joined_turned {a b : ℕ[X]} (h : IsPair (p * (R * p ^ k)) a b) (hR : 0 < R) (hpR : ¬ p ∣ R)
    (hκ : ∀ w : ℂ, w ^ R = 1 → w ^ (p * κ) = w) (hb : Vanishes b p) (s : ZMod p → ℕ) (q : ZMod p) :
    IsPair (R * p ^ k) (joined κ R s a) (turned κ b q) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hL : 0 < p ^ k := pow_pos hp.out.pos k
  have hM : 0 < R * p ^ k := Nat.mul_pos hR hL
  have hroot {ω : ℂ} (h1 : ω ^ p = 1) (h2 : ω ≠ 1) : IsPrimitiveRoot ω p :=
    orderOf_eq_prime h1 h2 ▸ IsPrimitiveRoot.orderOf ω
  -- the three cases of step 2
  have h1 : ∀ w : ℂ, w ^ (R * p ^ k) = 1 → w ^ R ≠ 1 →
      ∀ r q : ZMod p, ev w (turned κ a r) * ev w (turned κ b q) = 0 := by
    intro w hw hwR r q
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hM.ne'] at hw; exact zero_ne_one hw
    have hord : p ∣ orderOf w := dvd_orderOf (p := p) (k := k) hw hwR
    have hpos : 0 < p * orderOf w :=
      Nat.mul_pos hp.out.pos (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hM, hw⟩))
    have hprim {z : ℂ} (hz : z ^ p = w) : IsPrimitiveRoot z (p * orderOf w) :=
      orderOf_of_pow_eq hz hord ▸ IsPrimitiveRoot.orderOf z
    have hor := h.vanishes_or (n := p * orderOf w) (Nat.mul_pos hp.out.pos hM)
      (Nat.mul_dvd_mul_left p (orderOf_dvd_of_pow_eq_one hw))
      (fun h => hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h))
    rw [ev_turned, ev_turned]
    rcases hor with ha | hb
    · rw [ev_slice_eq_zero hw0 fun z hz => ha z (hprim hz)]; simp
    · rw [ev_slice_eq_zero hw0 fun z hz => hb z (hprim hz)]; simp
  have hb1 (q q' : ZMod p) : ev 1 (turned κ b q) = ev 1 (turned κ b q') :=
    ev_turned_eq (one_pow _) (fun ω h1 h2 => by rw [one_pow, one_mul]; exact hb _ (hroot h1 h2)) q q'
  have hval {w : ℂ} (hwR : w ^ R = 1) (c : ℕ[X]) : ∑ r : ZMod p, ev w (turned κ c r) = ev (w ^ κ) c := by
    have := ev_mul_root (p := p) c (hκ w hwR) (one_pow p)
    simpa using this.symm
  have h2 : ∀ w : ℂ, w ^ R = 1 → w ≠ 1 →
      (∀ r r' : ZMod p, ev w (turned κ a r) = ev w (turned κ a r')) ∨
        ∀ q q' : ZMod p, ev w (turned κ b q) = ev w (turned κ b q') := by
    intro w hwR hw1
    have hξR : (w ^ κ) ^ R = 1 := by rw [← pow_mul, mul_comm, pow_mul, hwR, one_pow]
    have hpos : 0 < orderOf (w ^ κ) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨R, hR, hξR⟩)
    have hcop : (orderOf (w ^ κ)).Coprime p :=
      (((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpR).symm).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hξR)
    have hprim {ω : ℂ} (h1 : ω ^ p = 1) (h2 : ω ≠ 1) : IsPrimitiveRoot (w ^ κ * ω) (orderOf (w ^ κ) * p) := by
      have h3 := (Commute.all (w ^ κ) ω).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rwa [orderOf_eq_prime h1 h2])
      rw [orderOf_eq_prime h1 h2] at h3
      exact h3 ▸ IsPrimitiveRoot.orderOf _
    have hor := h.vanishes_or (n := orderOf (w ^ κ) * p) (Nat.mul_pos hp.out.pos hM)
      (by
        rw [mul_comm]
        exact Nat.mul_dvd_mul_left p ((orderOf_dvd_of_pow_eq_one hξR).trans (dvd_mul_right _ _)))
      (fun h => hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left h))
    exact hor.imp (fun ha => ev_turned_eq (hκ w hwR) fun ω h1 h2 => ha _ (hprim h1 h2))
      fun hb => ev_turned_eq (hκ w hwR) fun ω h1 h2 => hb _ (hprim h1 h2)
  have h2' : ∀ w : ℂ, w ^ R = 1 → w ≠ 1 →
      (∑ r : ZMod p, ev w (turned κ a r)) * ∑ q : ZMod p, ev w (turned κ b q) = 0 := by
    intro w hwR hw1
    rw [hval hwR, hval hwR]
    refine h.zero _ ?_ fun h => hw1 ?_
    · rw [show (w ^ κ) ^ (p * (R * p ^ k)) = (w ^ R) ^ (κ * p * p ^ k) by ring, hwR, one_pow]
    · rw [← hκ w hwR, mul_comm, pow_mul, h, one_pow]
  have h4 : (∑ r : ZMod p, ev 1 (turned κ a r)) * ∑ q : ZMod p, ev 1 (turned κ b q) = p * (R * (p ^ k : ℕ)) := by
    rw [hval (one_pow _), hval (one_pow _), one_pow, h.one]
    push_cast; ring
  refine ⟨?_, fun w hw hw1 => ?_⟩
  · rw [ev_joined]
    simp only [one_pow, one_mul]
    rw [sum_congr rfl fun q' (_ : q' ∈ univ) => hb1 q' q, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_left_comm] at h4
    rw [mul_left_cancel₀ hp0 h4]
    push_cast; ring
  · by_cases hwR : w ^ R = 1
    · rw [ev_joined]
      simp only [hwR, one_pow, one_mul]
      exact sum_mul_eq_zero hR hpR hL h1 h2 h2' hb1 h4 q hw hw1
    · rw [ev_joined, sum_mul]
      exact sum_eq_zero fun r _ => by rw [mul_assoc, h1 w hw hwR r q, mul_zero]

/-- If `a` vanishes at the order `p u` and `p ∣ u`, its slices vanish at the order `u`. -/
theorem ev_slice_eq_zero_of_vanishes {a : ℕ[X]} {u : ℕ} (hu : 0 < u) (hpu : p ∣ u) (ha : Vanishes a (p * u))
    {w : ℂ} (hw : IsPrimitiveRoot w u) (r : ZMod p) : ev w (slice a r) = 0 :=
  ev_slice_eq_zero (hw.ne_zero hu.ne') (fun z hz => ha z <| by
    have := orderOf_of_pow_eq hz (hw.eq_orderOf ▸ hpu)
    rw [← hw.eq_orderOf] at this
    exact this ▸ IsPrimitiveRoot.orderOf z) r

/-- If the slices of `a` vanish at the order `u`, `a` does at the order `p u`. -/
theorem vanishes_of_ev_slice {a : ℕ[X]} {u : ℕ} (hu : 0 < u)
    (h : ∀ w : ℂ, IsPrimitiveRoot w u → ∀ r : ZMod p, ev w (slice a r) = 0) : Vanishes a (p * u) := by
  intro z hz
  rw [ev_eq_sum_slice (p := p)]
  exact sum_eq_zero fun r _ => by rw [h _ (hz.pow (Nat.mul_pos hp.out.pos hu) rfl) r, mul_zero]

omit hp in
/-- The power `w ^ κ` that undoes the `p`-th power has the order of `w`. -/
theorem isPrimitiveRoot_pow {w : ℂ} {u : ℕ} (hw : IsPrimitiveRoot w u) (h : w ^ (p * κ) = w) :
    IsPrimitiveRoot (w ^ κ) u := by
  have h1 : orderOf (w ^ κ) = orderOf w := by
    refine Nat.dvd_antisymm (orderOf_pow_dvd κ) ?_
    have := orderOf_pow_dvd (x := w ^ κ) p
    rwa [← pow_mul, mul_comm, h] at this
  rw [hw.eq_orderOf, ← h1]
  exact IsPrimitiveRoot.orderOf _

end Slices

/-! ### The induction -/

/-- `a` vanishes at each order `d ∣ N` when it does at the exact prime powers of `d`: the condition (T2). -/
def HasT2 (N : ℕ) (a : ℕ[X]) : Prop :=
  ∀ d, d ∣ N → d ≠ 1 → (∀ q : ℕ, q.Prime → q ∣ d → Vanishes a (q ^ d.factorization q)) → Vanishes a d

/-- **(T2) for every length.** -/
theorem IsPair.hasT2 {N : ℕ} (hN : 0 < N) {a b : ℕ[X]} (h : IsPair N a b) : HasT2 N a := by
  induction N using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
  intro d hd hd1 hv
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, rfl⟩ := hpd.trans hd
  obtain ⟨d', rfl⟩ := hpd
  have hM : 0 < M := Nat.pos_of_mul_pos_left hN
  have hd' : d' ∣ M := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hd'0 : 0 < d' := Nat.pos_of_dvd_of_pos hd' hM
  obtain ⟨k, R, hpR, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' p hp.ne_one
  rw [mul_comm (p ^ k) R] at *
  have hR : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at hpR)
  have hlt : R * p ^ k < p * (R * p ^ k) := lt_mul_of_one_lt_left hM hp.one_lt
  have hcop : p.Coprime R := (Nat.Prime.coprime_iff_not_dvd hp).2 hpR
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ w : ℂ, w ^ R = 1 → w ^ (p * κ) = w := by
    rcases Nat.lt_or_ge 1 R with h1 | h1
    · obtain ⟨κ, -, hκ⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
      exact ⟨κ, fun w hw => by rw [pow_eq_pow_mod _ hw, hκ, pow_one]⟩
    · obtain rfl : R = 1 := by omega
      exact ⟨1, fun w hw => by rw [pow_one] at hw; rw [hw, one_pow]⟩
  -- the exact prime powers of `d = p d'`
  have hfp : (p * d').factorization p = d'.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hd'0.ne', add_apply, hp.factorization_self, add_comm]
  have hfq {q : ℕ} (hqp : q ≠ p) : (p * d').factorization q = d'.factorization q := by
    rw [Nat.factorization_mul hp.ne_zero hd'0.ne', add_apply,
      hp.factorization, Finsupp.single_eq_of_ne hqp, zero_add]
  have hvp (hpd' : p ∣ d') {c : ℕ[X]} (hc : Vanishes c (p ^ (p * d').factorization p)) {w : ℂ}
      (hw : IsPrimitiveRoot w (p ^ d'.factorization p)) (r : ZMod p) : ev w (slice c r) = 0 := by
    rw [hfp, pow_succ'] at hc
    exact ev_slice_eq_zero_of_vanishes (pow_pos hp.pos _)
      (dvd_pow_self p (hp.factorization_pos_of_dvd hd'0.ne' hpd').ne') hc hw r
  have hwq {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) {w : ℂ}
      (hw : IsPrimitiveRoot w (q ^ d'.factorization q)) : w ^ R = 1 := by
    refine (hw.pow_eq_one_iff_dvd R).2 ?_
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).2 hqp))
      ((Nat.ordProj_dvd d' q).trans hd')
  rcases h.vanishes_or hN (dvd_mul_right p _) hp.ne_one with ha | hb
  · -- `a` vanishes at the order `p`
    by_cases hd'1 : d' = 1
    · rwa [hd'1, mul_one]
    have key (r : ZMod p) : Vanishes (turned κ a r) d' := by
      have hP := (h.symm.joined_turned hR hpR hκ ha 0 r).symm
      refine ih _ hlt hM hP d' hd' hd'1 fun q hq hqd' w hw => ?_
      by_cases hqp : q = p
      · subst hqp
        rw [ev_turned, hvp hqd' (hv q hq (dvd_mul_right _ _)) hw, mul_zero]
      · have hwR := hwq hq hqp hw
        have hj : d'.factorization q ≠ 0 := (hq.factorization_pos_of_dvd hd'0.ne' hqd').ne'
        have hqd := hv q hq (hqd'.mul_left p)
        rw [hfq hqp] at hqd
        have h1 := hP.zero w ((hw.pow_eq_one_iff_dvd _).2 ((Nat.ordProj_dvd d' q).trans hd'))
          (hw.ne_one (Nat.one_lt_pow hj hq.one_lt))
        rw [ev_joined_of_pow_eq_one _ _ (hκ w hwR) hwR] at h1
        refine (mul_eq_zero.1 h1).resolve_right fun h2 => ?_
        exact h.not_both hN hq hj (((Nat.ordProj_dvd d' q).trans hd').mul_left p) hqd
          (.of_eq_zero (pow_pos hq.pos _) (isPrimitiveRoot_pow hw (hκ w hwR)) h2)
    refine vanishes_of_ev_slice hd'0 fun w hw r => ?_
    have h1 := key r w hw
    rw [ev_turned] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (hw.ne_zero hd'0.ne'))
  · -- `b` does
    have hpd' : p ∣ d' := by
      by_contra hpd'
      have h1 := hv p hp (dvd_mul_right _ _)
      rw [hfp, Nat.factorization_eq_zero_of_not_dvd hpd', zero_add] at h1
      exact h.not_both hN hp one_ne_zero (by rw [pow_one]; exact dvd_mul_right _ _) h1 (by rwa [pow_one])
    have hd'1 : d' ≠ 1 := by rintro rfl; exact hp.one_lt.ne' (Nat.dvd_one.1 hpd')
    have key (s : ZMod p → ℕ) : Vanishes (joined κ R s a) d' := by
      refine ih _ hlt hM (h.joined_turned hR hpR hκ hb s 0) d' hd' hd'1 fun q hq hqd' w hw => ?_
      by_cases hqp : q = p
      · subst hqp
        rw [ev_joined]
        exact sum_eq_zero fun r _ => by
          rw [ev_turned, hvp hqd' (hv q hq (dvd_mul_right _ _)) hw, mul_zero, mul_zero]
      · have hwR := hwq hq hqp hw
        have hqd := hv q hq (hqd'.mul_left p)
        rw [hfq hqp] at hqd
        rw [ev_joined_of_pow_eq_one _ _ (hκ w hwR) hwR]
        exact hqd _ (isPrimitiveRoot_pow hw (hκ w hwR))
    refine vanishes_of_ev_slice hd'0 fun w hw r => ?_
    have hwR : w ^ R ≠ 1 := fun h1 => hpR (hpd'.trans ((hw.pow_eq_one_iff_dvd R).1 h1))
    have h1 := key (Pi.single r 1) w hw
    have h0 := key 0 w hw
    rw [ev_joined] at h1 h0
    have h2 : (w ^ R - 1) * ev w (turned κ a r) = 0 := by
      rw [← sub_eq_zero.2 (h1.trans h0.symm), ← sum_sub_distrib, sum_eq_single r]
      · simp [sub_mul]
      · intro r' _ hr'; simp [Pi.single_eq_of_ne hr']
      · simp
    have h3 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hwR)
    rw [ev_turned] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (hw.ne_zero hd'0.ne'))

end CyclicTiling
