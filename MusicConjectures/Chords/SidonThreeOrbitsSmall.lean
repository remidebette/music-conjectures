module

public import MusicConjectures.Chords.SidonThreeOrbitsAll
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Three orbits + `{0}` in `(ℤ / 8) ^ d` for `d = 4, 5, 6, 7` and all `d ≥ 4`

Completes `SidonThreeOrbitsAll.lean` (which proved the result for every `d ≥ 8` via Hasse's bound)
by supplying explicit `(α, b)` witnesses for `d = 4, 5, 6, 7` over `AdjoinRoot p` with
`p ∈ {X⁴ + X + 1, X⁵ + X² + 1, X⁶ + X + 1, X⁷ + X³ + 1}` in `(ZMod 2)[X]`.

To prove `∀ y : F, y ^ 3 + y ≠ v` without enumerating all `2 ^ d` elements in the kernel, we use
the Frobenius step `frobStep v (a, b, c) = (a ^ 2, c ^ 2 * v, b ^ 2 + c ^ 2)` representing
`(a + b X + c X ^ 2) ^ 2 mod (X ^ 3 + X + v)` in characteristic `2`: after `d` iterations from
`(0, 1, 0)`, every root `y ∈ F` of `y ^ 3 + y = v` satisfies `ca + (cb + 1) y + cc y ^ 2 = 0`.
For all four witnesses we have `ca = 0` and `cc ≠ 0`, leaving only `y = 0` and
`y = (cb + 1) / cc`, both of which fail `y ^ 3 + y = v`.

## Main statements

* `SidonThreeOrbitsAll.exists_isBabaiSosSidon_pi_zmod_eight_three_orbits`: for every `d ≥ 4`
  (even or odd), `(ℤ / 8) ^ d` contains a Babai–Sós Sidon set of size `3 * 2 ^ d - 2`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114 (Definition 1.1, p. 102).
* Companion to `MusicConjectures/Chords/SidonThreeOrbitsAll.lean` (PR #285) and
  `notes/problems/green31-exotic-directions.md` §12.
-/

@[expose] public section

open Finset Polynomial

namespace SidonThreeOrbitsAll

/-! ### Part 1: Fast Frobenius certificate for `∀ y : F, y ^ 3 + y ≠ v` -/

/-- One Frobenius squaring step in `F[X] / (X ^ 3 + X + v)` in characteristic `2`:
`(a + b X + c X ^ 2) ^ 2 ≡ a ^ 2 + (c ^ 2 * v) X + (b ^ 2 + c ^ 2) X ^ 2`. -/
def frobStep {F : Type*} [CommRing F] (v : F) (p : F × F × F) : F × F × F :=
  (p.1 ^ 2, p.2.2 ^ 2 * v, p.2.1 ^ 2 + p.2.2 ^ 2)

theorem eval_frobStep {F : Type*} [CommRing F] [CharP F 2] {v y : F}
    (hy : y ^ 3 + y = v) (p : F × F × F) :
    (frobStep v p).1 + (frobStep v p).2.1 * y + (frobStep v p).2.2 * y ^ 2 =
      (p.1 + p.2.1 * y + p.2.2 * y ^ 2) ^ 2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hy4 : y ^ 4 = y ^ 2 + v * y := by
    have : y ^ 4 + y ^ 2 = v * y := by linear_combination y * hy
    calc y ^ 4 = (y ^ 4 + y ^ 2) + y ^ 2 := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = v * y + y ^ 2 := by rw [this]
      _ = y ^ 2 + v * y := add_comm _ _
  dsimp [frobStep]
  have hsq : (p.1 + p.2.1 * y + p.2.2 * y ^ 2) ^ 2 =
      p.1 ^ 2 + p.2.1 ^ 2 * y ^ 2 + p.2.2 ^ 2 * y ^ 4 := by
    rw [add_sq, add_sq]; ring_nf; simp [h2]
  rw [hsq, hy4]; ring

theorem eval_frobStep_iterate {F : Type*} [CommRing F] [CharP F 2] {v y : F}
    (hy : y ^ 3 + y = v) (k : ℕ) :
    ((frobStep v)^[k] (0, 1, 0)).1 +
      ((frobStep v)^[k] (0, 1, 0)).2.1 * y +
      ((frobStep v)^[k] (0, 1, 0)).2.2 * y ^ 2 = y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', eval_frobStep hy, ih, ← pow_mul, pow_succ]

theorem no_cubic_root_of_frob {F : Type*} [Field F] [CharP F 2] [Fintype F]
    {d : ℕ} (hcard : Fintype.card F = 2 ^ d) {v : F} (hv : v ≠ 0)
    (hca : ((frobStep v)^[d] (0, 1, 0)).1 = 0)
    (hcc : ((frobStep v)^[d] (0, 1, 0)).2.2 ≠ 0)
    (hy0 : ((((frobStep v)^[d] (0, 1, 0)).2.1 + 1) /
        ((frobStep v)^[d] (0, 1, 0)).2.2) ^ 3 +
        (((frobStep v)^[d] (0, 1, 0)).2.1 + 1) /
        ((frobStep v)^[d] (0, 1, 0)).2.2 ≠ v) :
    ∀ y : F, y ^ 3 + y ≠ v := by
  intro y hy
  set r := (frobStep v)^[d] (0, 1, 0)
  have hev := eval_frobStep_iterate hy d
  have hpow : y ^ (2 ^ d) = y := by
    rw [← hcard]; exact FiniteField.pow_card y
  rw [hpow, hca, zero_add] at hev
  have hfac : y * (r.2.2 * y + (r.2.1 + 1)) = 0 := by
    have : r.2.1 * y + r.2.2 * y ^ 2 + y = 0 := by
      rw [hev, CharTwo.add_self_eq_zero]
    calc y * (r.2.2 * y + (r.2.1 + 1))
        = r.2.1 * y + r.2.2 * y ^ 2 + y := by ring
      _ = 0 := this
  rcases mul_eq_zero.1 hfac with h0 | h1
  · rw [h0] at hy; simp at hy; exact hv hy.symm
  · have hy_eq : y = (r.2.1 + 1) / r.2.2 := by
      have : r.2.2 * y = r.2.1 + 1 := CharTwo.add_eq_zero.1 h1
      calc y = (r.2.2 * y) / r.2.2 := by field_simp [hcc]
        _ = (r.2.1 + 1) / r.2.2 := by rw [this]
    rw [hy_eq] at hy
    exact hy0 hy

/-! ### Part 2: Tiny `ℕ`-backed arithmetic helper for `AdjoinRoot p` over `ZMod 2` -/

/-- Interpret a natural number `n` as a polynomial over `ZMod 2` via its binary digits. -/
private noncomputable def bitsToPoly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
    Polynomial.C (((n + 1) % 2 : ℕ) : ZMod 2) + Polynomial.X * bitsToPoly ((n + 1) / 2)

/-- Add two bit-encoded polynomials (`xor`). -/
private lemma bitsToPoly_xor (a b : ℕ) :
    bitsToPoly (a ^^^ b) = bitsToPoly a + bitsToPoly b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [bitsToPoly]
    by_cases hb : b = 0
    · subst hb; simp [bitsToPoly]
    have hx : a ^^^ b ≠ 0 → bitsToPoly (a ^^^ b) =
        C (((a ^^^ b) % 2 : ℕ) : ZMod 2) + X * bitsToPoly ((a ^^^ b) / 2) := by
      intro hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hk]; simp [bitsToPoly]
    have ha_eq : bitsToPoly a = C ((a % 2 : ℕ) : ZMod 2) + X * bitsToPoly (a / 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [hk]; simp [bitsToPoly]
    have hb_eq : bitsToPoly b = C ((b % 2 : ℕ) : ZMod 2) + X * bitsToPoly (b / 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb
      rw [hk]; simp [bitsToPoly]
    have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)
    have hbit : (((a ^^^ b) % 2 : ℕ) : ZMod 2) =
        ((a % 2 : ℕ) : ZMod 2) + ((b % 2 : ℕ) : ZMod 2) := by
      have hmod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have htb : ∀ n : ℕ, n.testBit 0 = decide (n % 2 = 1) := fun n => by
          rw [Nat.testBit_zero]
        have := Nat.testBit_xor a b 0
        rw [htb, htb, htb] at this
        have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h3 : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> interval_cases ((a ^^^ b) % 2) <;>
          simp_all
      rw [hmod]
      have h1 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) :=
      Nat.eq_of_testBit_eq fun i => by
        have htb : ∀ n : ℕ, (n / 2).testBit i = n.testBit (i + 1) := fun n => by
          rw [Nat.testBit_add_one]
        rw [htb, Nat.testBit_xor, Nat.testBit_xor, htb, htb]
    by_cases h0 : a ^^^ b = 0
    · have hab : a = b := Nat.eq_of_testBit_eq fun i => by
        have := congrArg (fun n => n.testBit i) h0
        rw [Nat.testBit_xor, Nat.zero_testBit] at this
        cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
      subst hab
      rw [h0, bitsToPoly, CharTwo.add_self_eq_zero]
    · rw [hx h0, ha_eq, hb_eq, hbit, hdiv, ih (a / 2) hlt (b / 2), map_add, mul_add]
      ring

private lemma char2_poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [← two_mul, h2, zero_mul]

private lemma xor_eq_zero_iff' {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by
    have := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at this
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all,
   fun h => by subst h; exact Nat.xor_self a⟩

private lemma bitsToPoly_natDegree_lt (n d : ℕ) (hd : 1 ≤ d) (hn : n < 2 ^ d) :
    (bitsToPoly n).natDegree < d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp only [bitsToPoly, Polynomial.natDegree_zero]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hk_eq : bitsToPoly n = C ((n % 2 : ℕ) : ZMod 2) + X * bitsToPoly (n / 2) := by
      rw [hk]; simp [bitsToPoly]
    rw [hk_eq]
    by_cases hd1 : d = 1
    · subst hd1
      have : n / 2 = 0 := by omega
      rw [this, bitsToPoly, mul_zero, add_zero]
      simp only [Polynomial.natDegree_C]; omega
    · have hlt : n / 2 < 2 ^ (d - 1) := by
        have : 2 ^ d = 2 ^ (d - 1) * 2 := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        omega
      have hih := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num))
        (d - 1) (by omega) hlt
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · simp only [Polynomial.natDegree_C]; omega
      · refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hX : (X : Polynomial (ZMod 2)).natDegree ≤ 1 := Polynomial.natDegree_X_le
        omega

/-- Bit-encoded polynomial multiplication modulo `prim` (degree `d`, leading bit `2 ^ d`). -/
private def mulModBits (prim d : ℕ) (a b : ℕ) : ℕ :=
  let rec go (fuel acc cur : ℕ) : ℕ :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      let acc' := if b.testBit (d - 1 - fuel) then acc ^^^ cur else acc
      let cur' := cur <<< 1
      let cur'' := if cur'.testBit d then cur' ^^^ prim else cur'
      go fuel acc' cur''
  go d 0 a

/-- Square `k` times in bit-encoded `𝔽_{2 ^ d}`. -/
private def sqModBits (prim d : ℕ) (a : ℕ) : ℕ := mulModBits prim d a a

private def traceBits (prim d : ℕ) (a : ℕ) : ℕ :=
  let rec go (k acc cur : ℕ) : ℕ :=
    match k with
    | 0 => acc
    | k + 1 => go k (acc ^^^ cur) (sqModBits prim d cur)
  go d 0 a

private def frobCheckBits (prim d : ℕ) (v : ℕ) : ℕ × ℕ × ℕ :=
  let rec go (k : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    match k with
    | 0 => p
    | k + 1 =>
      let c2 := sqModBits prim d p.2.2
      go k (sqModBits prim d p.1, mulModBits prim d c2 v, sqModBits prim d p.2.1 ^^^ c2)
  go d (0, 1, 0)

/-- Bridge `mulModBits` to `AdjoinRoot (bitsToPoly prim)`. -/
private lemma mk_mulModBits (prim d : ℕ) (hprim : prim < 2 ^ (d + 1))
    (hbit : prim.testBit d = true)
    (a b : ℕ) (ha : a < 2 ^ d) (hb : b < 2 ^ d) :
    AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly (mulModBits prim d a b)) =
      AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly a) *
      AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly b) := by
  let p := bitsToPoly prim
  let φ := AdjoinRoot.mk p
  let stepCur (cur : ℕ) : ℕ :=
    let cur' := cur <<< 1
    if cur'.testBit d then cur' ^^^ prim else cur'
  have hprim_ne : ∀ cur : ℕ, cur < 2 ^ d →
      φ (bitsToPoly (stepCur cur)) = AdjoinRoot.root p * φ (bitsToPoly cur) := by
    intro cur _
    dsimp [stepCur]
    have hshift : φ (bitsToPoly (cur <<< 1)) = AdjoinRoot.root p * φ (bitsToPoly cur) := by
      rw [Nat.shiftLeft_eq, pow_one]
      by_cases hc : cur = 0
      · subst hc; simp [bitsToPoly]
      · have hm : cur * 2 ≠ 0 := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
        have hpoly : bitsToPoly (cur * 2) = X * bitsToPoly cur := by
          rw [hk]; simp only [bitsToPoly]
          have h1 : (k + 1) % 2 = 0 := by
            change k.succ % 2 = 0; rw [← hk]; omega
          have h2 : (k + 1) / 2 = cur := by
            change k.succ / 2 = cur; rw [← hk]; omega
          rw [h1, h2]; simp
        rw [hpoly, map_mul, AdjoinRoot.mk_X]
    split_ifs
    · rw [bitsToPoly_xor, map_add, AdjoinRoot.mk_self, add_zero]
      exact hshift
    · exact hshift
  have hlt_bit : ∀ x : ℕ, x < 2 ^ (d + 1) → x.testBit d = false → x < 2 ^ d := by
    intro x hx hf
    rw [Nat.testBit_eq_decide_div_mod_eq] at hf
    have h1 : x / 2 ^ d < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) d)]
      calc x < 2 ^ (d + 1) := hx
        _ = 2 * 2 ^ d := by rw [pow_succ']
    have h0 : x / 2 ^ d = 0 := by
      have hne : x / 2 ^ d % 2 ≠ 1 := by simpa using hf
      rcases (Nat.lt_succ_iff_lt_or_eq.1 h1) with hlt1 | heq1
      · exact Nat.lt_one_iff.1 hlt1
      · exact absurd (by rw [heq1]) hne
    exact (Nat.div_eq_zero_iff_lt (pow_pos (by norm_num) d)).1 h0
  have hlt_step : ∀ cur : ℕ, cur < 2 ^ d → stepCur cur < 2 ^ d := by
    intro cur hc
    dsimp [stepCur]
    have hs : cur <<< 1 < 2 ^ (d + 1) := by
      rw [Nat.shiftLeft_eq, pow_one, pow_succ]; omega
    split_ifs with ht
    · apply hlt_bit
      · exact Nat.xor_lt_two_pow hs hprim
      · rw [Nat.testBit_xor, ht, hbit]; rfl
    · apply hlt_bit _ hs
      exact Bool.eq_false_iff.2 ht
  have hbits : ∀ (k n : ℕ),
      ∑ i ∈ range k, (if n.testBit i then (AdjoinRoot.root p) ^ i else 0) =
        φ (bitsToPoly (n % 2 ^ k)) := by
    intro k
    induction k with
    | zero => intro n; simp [bitsToPoly, Nat.mod_one]
    | succ k ih =>
      intro n
      rw [Finset.sum_range_succ']
      have hb_div : ∀ i, n.testBit (i + 1) = (n / 2).testBit i := fun i => by
        rw [Nat.testBit_add_one]
      simp_rw [hb_div]
      have hsplit : ∑ i ∈ range k, (if (n / 2).testBit i then AdjoinRoot.root p ^ (i + 1) else 0) =
          AdjoinRoot.root p * ∑ i ∈ range k, (if (n / 2).testBit i then AdjoinRoot.root p ^ i else 0) := by
        rw [mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [pow_succ']
      rw [hsplit, ih (n / 2)]
      have hmod_eq : n % 2 ^ (k + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
        rw [pow_succ', Nat.mod_mul]
      by_cases hz : n % 2 ^ (k + 1) = 0
      · have hm0 : n % 2 = 0 := by omega
        have hd0 : (n / 2) % 2 ^ k = 0 := by omega
        rw [hz, hd0]; simp [bitsToPoly, Nat.testBit_zero, hm0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
        have hpoly : bitsToPoly (n % 2 ^ (k + 1)) =
            C (((n % 2 : ℕ) : ZMod 2)) + X * bitsToPoly ((n / 2) % 2 ^ k) := by
          rw [hm]; simp only [bitsToPoly]
          have h1 : (m + 1) % 2 = n % 2 := by
            have : m + 1 = n % 2 ^ (k + 1) := hm.symm
            rw [this, hmod_eq]; omega
          have h2 : (m + 1) / 2 = (n / 2) % 2 ^ k := by
            have : m + 1 = n % 2 ^ (k + 1) := hm.symm
            rw [this, hmod_eq]; omega
          rw [h1, h2]
        rw [hpoly, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        have h0 : n.testBit 0 = decide (n % 2 = 1) := by
          rw [Nat.testBit_zero]
        have hblt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
        interval_cases (n % 2) <;> simp [h0, add_comm]
  have hgo : ∀ (fuel acc cur : ℕ) (hfuel : fuel ≤ d), cur < 2 ^ d →
      φ (bitsToPoly (mulModBits.go prim d b fuel acc cur)) =
        φ (bitsToPoly acc) +
        φ (bitsToPoly cur) * ∑ i ∈ range fuel,
          (if b.testBit (d - 1 - (fuel - 1) + i) then (AdjoinRoot.root p) ^ i else 0) := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc cur _ _
      simp [mulModBits.go]
    | succ fuel ih =>
      intro acc cur hfuel hcur
      simp only [mulModBits.go]
      have hcur' := hlt_step cur hcur
      rw [ih _ _ (by omega) hcur', hprim_ne cur hcur]
      have hacc : φ (bitsToPoly (if b.testBit (d - 1 - fuel) then acc ^^^ cur else acc)) =
          φ (bitsToPoly acc) + if b.testBit (d - 1 - fuel) then φ (bitsToPoly cur) else 0 := by
        split_ifs
        · rw [bitsToPoly_xor, map_add]
        · simp
      rw [hacc]
      have hsum :
          ∑ i ∈ range (fuel + 1),
              (if b.testBit (d - 1 - fuel + i) then (AdjoinRoot.root p) ^ i else 0) =
            (if b.testBit (d - 1 - fuel) then 1 else 0) +
            AdjoinRoot.root p * ∑ i ∈ range fuel,
              (if b.testBit (d - 1 - (fuel - 1) + i) then (AdjoinRoot.root p) ^ i else 0) := by
        rw [Finset.sum_range_succ', mul_sum]
        have hidx : ∀ i ∈ range fuel, d - 1 - fuel + (i + 1) = d - 1 - (fuel - 1) + i := by
          intro i hi; have := mem_range.1 hi; omega
        have h0 : d - 1 - fuel + 0 = d - 1 - fuel := by omega
        rw [h0, pow_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hidx i hi]
        split_ifs <;> simp [pow_succ']
      have heq_sub : fuel + 1 - 1 = fuel := by omega
      rw [heq_sub, hsum]
      split_ifs <;> ring
  dsimp [mulModBits]
  rw [hgo d 0 a le_rfl ha]
  simp only [bitsToPoly, map_zero, zero_add]
  have hd_sub : ∀ i, d - 1 - (d - 1) + i = i := fun i => by omega
  simp_rw [hd_sub]
  rw [hbits d b, Nat.mod_eq_of_lt hb]

private lemma mk_sqModBits (prim d : ℕ) (hprim : prim < 2 ^ (d + 1))
    (hbit : prim.testBit d = true) (a : ℕ) (ha : a < 2 ^ d) :
    AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly (sqModBits prim d a)) =
      (AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly a)) ^ 2 := by
  dsimp [sqModBits]; rw [mk_mulModBits prim d hprim hbit a a ha ha, sq]

private lemma lt_mulModBits (prim d : ℕ) (hprim : prim < 2 ^ (d + 1))
    (hbit : prim.testBit d = true) (a b : ℕ) (ha : a < 2 ^ d) :
    mulModBits prim d a b < 2 ^ d := by
  have hlt_bit : ∀ x : ℕ, x < 2 ^ (d + 1) → x.testBit d = false → x < 2 ^ d := by
    intro x hx hf
    rw [Nat.testBit_eq_decide_div_mod_eq] at hf
    have h1 : x / 2 ^ d < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) d)]
      calc x < 2 ^ (d + 1) := hx
        _ = 2 * 2 ^ d := by rw [pow_succ']
    have h0 : x / 2 ^ d = 0 := by
      have hne : x / 2 ^ d % 2 ≠ 1 := by simpa using hf
      rcases (Nat.lt_succ_iff_lt_or_eq.1 h1) with hlt1 | heq1
      · exact Nat.lt_one_iff.1 hlt1
      · exact absurd (by rw [heq1]) hne
    exact (Nat.div_eq_zero_iff_lt (pow_pos (by norm_num) d)).1 h0
  have hgo : ∀ (fuel acc cur : ℕ), acc < 2 ^ d → cur < 2 ^ d →
      mulModBits.go prim d b fuel acc cur < 2 ^ d := by
    intro fuel
    induction fuel with
    | zero => intro acc cur hacc _; exact hacc
    | succ fuel ih =>
      intro acc cur hacc hcur
      simp only [mulModBits.go]
      refine ih _ _ (by split_ifs; exact Nat.xor_lt_two_pow hacc hcur; exact hacc) ?_
      have hs : cur <<< 1 < 2 ^ (d + 1) := by
        rw [Nat.shiftLeft_eq, pow_one, pow_succ]; omega
      split_ifs with ht
      · exact hlt_bit _ (Nat.xor_lt_two_pow hs hprim) (by rw [Nat.testBit_xor, ht, hbit]; rfl)
      · exact hlt_bit _ hs (Bool.eq_false_iff.2 ht)
  exact hgo d 0 a (pow_pos (by norm_num) d) ha

private lemma mk_traceBits (prim d : ℕ) (hprim : prim < 2 ^ (d + 1))
    (hbit : prim.testBit d = true) [Fact (Irreducible (bitsToPoly prim))]
    (a : ℕ) (ha : a < 2 ^ d) :
    AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly (traceBits prim d a)) =
      tr2 d (AdjoinRoot.mk (bitsToPoly prim) (bitsToPoly a)) := by
  let φ := AdjoinRoot.mk (bitsToPoly prim)
  have hgo : ∀ (k acc cur : ℕ), cur < 2 ^ d →
      φ (bitsToPoly (traceBits.go prim d k acc cur)) =
        φ (bitsToPoly acc) + ∑ i ∈ range k, (φ (bitsToPoly cur)) ^ (2 ^ i) := by
    intro k
    induction k with
    | zero => intro acc cur _; simp [traceBits.go]
    | succ k ih =>
      intro acc cur hcur
      simp only [traceBits.go]
      have hsq_lt : sqModBits prim d cur < 2 ^ d := lt_mulModBits prim d hprim hbit cur cur hcur
      rw [ih _ _ hsq_lt, bitsToPoly_xor, map_add, mk_sqModBits prim d hprim hbit cur hcur,
        Finset.sum_range_succ', pow_zero, pow_one, add_assoc]
      congr 1; rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, pow_succ']
  dsimp [traceBits]
  rw [hgo d 0 a ha]
  simp only [bitsToPoly, map_zero, zero_add]
  rfl

private lemma mk_frobCheckBits (prim d : ℕ) (hd : 1 ≤ d) (hprim : prim < 2 ^ (d + 1))
    (hbit : prim.testBit d = true) (v : ℕ) (hv : v < 2 ^ d) :
    let φ := AdjoinRoot.mk (bitsToPoly prim)
    let r := frobCheckBits prim d v
    (φ (bitsToPoly r.1), φ (bitsToPoly r.2.1), φ (bitsToPoly r.2.2)) =
      (frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0) := by
  let φ := AdjoinRoot.mk (bitsToPoly prim)
  have hgo : ∀ (k : ℕ) (p : ℕ × ℕ × ℕ), p.1 < 2 ^ d → p.2.1 < 2 ^ d → p.2.2 < 2 ^ d →
      let r := frobCheckBits.go prim d v k p
      (φ (bitsToPoly r.1), φ (bitsToPoly r.2.1), φ (bitsToPoly r.2.2)) =
        (frobStep (φ (bitsToPoly v)))^[k]
          (φ (bitsToPoly p.1), φ (bitsToPoly p.2.1), φ (bitsToPoly p.2.2)) := by
    intro k
    induction k with
    | zero => intro p _ _ _; rfl
    | succ k ih =>
      intro p h1 h2 h3
      simp only [frobCheckBits.go, Function.iterate_succ_apply]
      have hc2_lt : sqModBits prim d p.2.2 < 2 ^ d := lt_mulModBits prim d hprim hbit _ _ h3
      have h1' : sqModBits prim d p.1 < 2 ^ d := lt_mulModBits prim d hprim hbit _ _ h1
      have h2' : mulModBits prim d (sqModBits prim d p.2.2) v < 2 ^ d :=
        lt_mulModBits prim d hprim hbit _ _ hc2_lt
      have h3' : sqModBits prim d p.2.1 ^^^ sqModBits prim d p.2.2 < 2 ^ d :=
        Nat.xor_lt_two_pow (lt_mulModBits prim d hprim hbit _ _ h2) hc2_lt
      rw [ih _ h1' h2' h3']
      congr 1
      dsimp [frobStep]
      refine Prod.ext (mk_sqModBits prim d hprim hbit _ h1) (Prod.ext ?_ ?_)
      · rw [mk_mulModBits prim d hprim hbit _ _ hc2_lt hv, mk_sqModBits prim d hprim hbit _ h3]
      · rw [bitsToPoly_xor, map_add, mk_sqModBits prim d hprim hbit _ h2,
          mk_sqModBits prim d hprim hbit _ h3]
  have hd_pos : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
  have h0_pos : 0 < 2 ^ d := pow_pos (by norm_num) d
  have := hgo d (0, 1, 0) h0_pos hd_pos h0_pos
  simpa [frobCheckBits, bitsToPoly] using this

/-- Generic witness constructor for `(ℤ / 8) ^ d` from a bit-encoded irreducible binary
polynomial `prim` of degree `d` and explicit `(α, b, α⁻¹, v, y₀)` integers verified by `decide`. -/
private theorem exists_small_of_bits (prim d a b ainv v y0 : ℕ)
    (hd : 1 ≤ d)
    (hprim_lt : prim < 2 ^ (d + 1)) (hprim_bit : prim.testBit d = true)
    (hdeg : (bitsToPoly prim).natDegree = d)
    (hirr : Irreducible (bitsToPoly prim))
    (ha_lt : a < 2 ^ d) (hb_lt : b < 2 ^ d) (hainv_lt : ainv < 2 ^ d)
    (hv_lt : v < 2 ^ d) (hy0_lt : y0 < 2 ^ d)
    (ha_ne1 : a ≠ 1) (hv_ne0 : v ≠ 0)
    (hinv : mulModBits prim d a ainv = 1)
    (htr_a : traceBits prim d a = 1)
    (htr_b : traceBits prim d b = 0)
    (htr_ainv : traceBits prim d ainv = 1)
    (htr_ab : traceBits prim d (mulModBits prim d a b) = 1)
    (hv_eq : mulModBits prim d v (mulModBits prim d (a ^^^ 1) (sqModBits prim d (a ^^^ 1))) = a ^^^ b)
    (hfrob_ca : (frobCheckBits prim d v).1 = 0)
    (hfrob_cc_ne : (frobCheckBits prim d v).2.2 ≠ 0)
    (hy0_eq : mulModBits prim d y0 (frobCheckBits prim d v).2.2 = (frobCheckBits prim d v).2.1 ^^^ 1)
    (hy0_bad : (mulModBits prim d y0 (sqModBits prim d y0)) ^^^ y0 ≠ v) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ d - 2 := by
  classical
  have : Fact (Irreducible (bitsToPoly prim)) := ⟨hirr⟩
  let p := bitsToPoly prim
  let F := AdjoinRoot p
  let φ := AdjoinRoot.mk p
  let pb : PowerBasis (ZMod 2) F := AdjoinRoot.powerBasis hirr.ne_zero
  have hrank : Module.finrank (ZMod 2) F = d := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have : Module.Finite (ZMod 2) F := Module.Finite.of_basis pb.basis
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), hrank]
    simp
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  -- Injectivity of `φ ∘ bitsToPoly` on `{n | n < 2 ^ d}`.
  have hbits_deg : ∀ n : ℕ, n < 2 ^ d → (bitsToPoly n).natDegree < d := fun n hn =>
    bitsToPoly_natDegree_lt n d hd hn
  have hbits_inj : ∀ x y : ℕ, x < 2 ^ d → y < 2 ^ d →
      φ (bitsToPoly x) = φ (bitsToPoly y) → x = y := by
    intro x y hx hy heq
    have hdvd : p ∣ bitsToPoly (x ^^^ y) := by
      rw [bitsToPoly_xor]
      exact (AdjoinRoot.mk_eq_zero).1 (by rw [map_add, heq, CharTwo.add_self_eq_zero])
    have hlt_xy : x ^^^ y < 2 ^ d := Nat.xor_lt_two_pow hx hy
    have hzero : bitsToPoly (x ^^^ y) = 0 := by
      by_contra hne
      have h1 : p.natDegree ≤ (bitsToPoly (x ^^^ y)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
      have h2 : (bitsToPoly (x ^^^ y)).natDegree < d := hbits_deg (x ^^^ y) hlt_xy
      have h3 : p.natDegree = d := hdeg
      omega
    have hbits_eq0 : ∀ n : ℕ, bitsToPoly n = 0 → n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hz
        by_cases h0 : n = 0; · exact h0
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk] at hz; simp only [bitsToPoly] at hz
        have hc0 := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 0) hz
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero, Polynomial.coeff_zero] at hc0
        have hm0 : (k + 1) % 2 = 0 := by
          have : (k + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          interval_cases ((k + 1) % 2)
          · rfl
          · exfalso; simp at hc0
        have htail : bitsToPoly ((k + 1) / 2) = 0 := by
          rw [hm0] at hz; simp only [Nat.cast_zero, map_zero, zero_add] at hz
          exact (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
        have hd0 := ih ((k + 1) / 2) (by
          rw [hk]; exact Nat.div_lt_self (Nat.succ_pos k) (by norm_num)) htail
        omega
    exact xor_eq_zero_iff'.1 (hbits_eq0 _ hzero)
  have h1_lt : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
  have h0_lt : 0 < 2 ^ d := pow_pos (by norm_num) d
  have hmk1 : φ (bitsToPoly 1) = 1 := by simp [bitsToPoly]
  have hmk0 : φ (bitsToPoly 0) = 0 := by simp [bitsToPoly]
  have hα_ne1 : φ (bitsToPoly a) ≠ 1 := fun h => ha_ne1 (hbits_inj a 1 ha_lt h1_lt (h.trans hmk1.symm))
  have hv_ne : φ (bitsToPoly v) ≠ 0 := fun h => hv_ne0 (hbits_inj v 0 hv_lt h0_lt (h.trans hmk0.symm))
  have hα_inv : (φ (bitsToPoly a))⁻¹ = φ (bitsToPoly ainv) := by
    have hmul : φ (bitsToPoly a) * φ (bitsToPoly ainv) = 1 := by
      rw [← mk_mulModBits prim d hprim_lt hprim_bit a ainv ha_lt hainv_lt, hinv, hmk1]
    exact (inv_eq_of_mul_eq_one_right hmul)
  have htrα : tr2 d (φ (bitsToPoly a)) = 1 := by
    rw [← mk_traceBits prim d hprim_lt hprim_bit a ha_lt, htr_a, hmk1]
  have htrb : tr2 d (φ (bitsToPoly b)) = 0 := by
    rw [← mk_traceBits prim d hprim_lt hprim_bit b hb_lt, htr_b, hmk0]
  have htrαinv : tr2 d (φ (bitsToPoly a))⁻¹ = 1 := by
    rw [hα_inv, ← mk_traceBits prim d hprim_lt hprim_bit ainv hainv_lt, htr_ainv, hmk1]
  have htrαb : tr2 d (φ (bitsToPoly a) * φ (bitsToPoly b)) = 1 := by
    have hab_lt := lt_mulModBits prim d hprim_lt hprim_bit a b ha_lt
    rw [← mk_mulModBits prim d hprim_lt hprim_bit a b ha_lt hb_lt,
      ← mk_traceBits prim d hprim_lt hprim_bit _ hab_lt, htr_ab, hmk1]
  have hv_def : (φ (bitsToPoly a) + φ (bitsToPoly b)) / (φ (bitsToPoly a) + 1) ^ 3 =
      φ (bitsToPoly v) := by
    have hap1_lt : a ^^^ 1 < 2 ^ d := Nat.xor_lt_two_pow ha_lt h1_lt
    have hmul_eq : φ (bitsToPoly v) * (φ (bitsToPoly a) + 1) ^ 3 =
        φ (bitsToPoly a) + φ (bitsToPoly b) := by
      have hsq_lt : sqModBits prim d (a ^^^ 1) < 2 ^ d :=
        lt_mulModBits prim d hprim_lt hprim_bit (a ^^^ 1) (a ^^^ 1) hap1_lt
      have hap1_3_lt := lt_mulModBits prim d hprim_lt hprim_bit (a ^^^ 1) (sqModBits prim d (a ^^^ 1)) hap1_lt
      have : φ (bitsToPoly (mulModBits prim d v (mulModBits prim d (a ^^^ 1) (sqModBits prim d (a ^^^ 1))))) =
          φ (bitsToPoly (a ^^^ b)) := by rw [hv_eq]
      rw [mk_mulModBits prim d hprim_lt hprim_bit _ _ hv_lt hap1_3_lt,
        mk_mulModBits prim d hprim_lt hprim_bit _ _ hap1_lt hsq_lt,
        mk_sqModBits prim d hprim_lt hprim_bit _ hap1_lt,
        bitsToPoly_xor, bitsToPoly_xor, map_add, map_add, hmk1] at this
      simpa [pow_succ, pow_zero, mul_assoc] using this
    have hap1_ne : φ (bitsToPoly a) + 1 ≠ 0 := fun h => hα_ne1 (CharTwo.add_eq_zero.1 h)
    calc (φ (bitsToPoly a) + φ (bitsToPoly b)) / (φ (bitsToPoly a) + 1) ^ 3
        = (φ (bitsToPoly v) * (φ (bitsToPoly a) + 1) ^ 3) / (φ (bitsToPoly a) + 1) ^ 3 := by
            rw [hmul_eq]
      _ = φ (bitsToPoly v) := mul_div_cancel_right₀ _ (pow_ne_zero 3 hap1_ne)
  have hcub : ∀ y : F, y ^ 3 + y ≠ (φ (bitsToPoly a) + φ (bitsToPoly b)) /
      (φ (bitsToPoly a) + 1) ^ 3 := by
    rw [hv_def]
    have hfrob := mk_frobCheckBits prim d hd hprim_lt hprim_bit v hv_lt
    set r := frobCheckBits prim d v
    have hca : ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).1 = 0 := by
      have := congrArg Prod.fst hfrob.symm; simpa [hfrob_ca, bitsToPoly] using this
    have hr_lt : r.2.1 < 2 ^ d ∧ r.2.2 < 2 ^ d := by
      have hgo : ∀ (k : ℕ) (q : ℕ × ℕ × ℕ), q.1 < 2 ^ d → q.2.1 < 2 ^ d → q.2.2 < 2 ^ d →
          (frobCheckBits.go prim d v k q).2.1 < 2 ^ d ∧
          (frobCheckBits.go prim d v k q).2.2 < 2 ^ d := by
        intro k
        induction k with
        | zero => intro q _ h2 h3; exact ⟨h2, h3⟩
        | succ k ih =>
          intro q h1 h2 h3
          simp only [frobCheckBits.go]
          have hc2 : sqModBits prim d q.2.2 < 2 ^ d :=
            lt_mulModBits prim d hprim_lt hprim_bit q.2.2 q.2.2 h3
          have hq1 : sqModBits prim d q.1 < 2 ^ d :=
            lt_mulModBits prim d hprim_lt hprim_bit q.1 q.1 h1
          have hq2 : mulModBits prim d (sqModBits prim d q.2.2) v < 2 ^ d :=
            lt_mulModBits prim d hprim_lt hprim_bit (sqModBits prim d q.2.2) v hc2
          have hq3 : sqModBits prim d q.2.1 ^^^ sqModBits prim d q.2.2 < 2 ^ d :=
            Nat.xor_lt_two_pow (lt_mulModBits prim d hprim_lt hprim_bit q.2.1 q.2.1 h2) hc2
          exact ih _ hq1 hq2 hq3
      exact hgo d (0, 1, 0) h0_lt h1_lt h0_lt
    have hcb_lt : r.2.1 < 2 ^ d := hr_lt.1
    have hcc_lt : r.2.2 < 2 ^ d := hr_lt.2
    have hcc_eq : ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.2 = φ (bitsToPoly r.2.2) :=
      (congrArg (fun t => t.2.2) hfrob).symm
    have hcb_eq : ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.1 = φ (bitsToPoly r.2.1) :=
      (congrArg (fun t => t.2.1) hfrob).symm
    have hcc_ne : ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.2 ≠ 0 := by
      rw [hcc_eq]; intro h; exact hfrob_cc_ne (hbits_inj r.2.2 0 hcc_lt h0_lt (h.trans hmk0.symm))
    have hy0_eqF : (((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.1 + 1) /
        ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.2 = φ (bitsToPoly y0) := by
      rw [hcb_eq, hcc_eq]
      have hm : φ (bitsToPoly y0) * φ (bitsToPoly r.2.2) = φ (bitsToPoly r.2.1) + 1 := by
        rw [← mk_mulModBits prim d hprim_lt hprim_bit y0 r.2.2 hy0_lt hcc_lt, hy0_eq,
          bitsToPoly_xor, map_add, hmk1]
      have hc0 : φ (bitsToPoly r.2.2) ≠ 0 := by rwa [← hcc_eq]
      rw [← hm, mul_div_cancel_right₀ _ hc0]
    have hy0_ne : ((((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.1 + 1) /
        ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.2) ^ 3 +
        (((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.1 + 1) /
        ((frobStep (φ (bitsToPoly v)))^[d] (0, 1, 0)).2.2 ≠ φ (bitsToPoly v) := by
      rw [hy0_eqF]
      have hsq_y0 : sqModBits prim d y0 < 2 ^ d :=
        lt_mulModBits prim d hprim_lt hprim_bit y0 y0 hy0_lt
      have hlhs_lt : mulModBits prim d y0 (sqModBits prim d y0) ^^^ y0 < 2 ^ d :=
        Nat.xor_lt_two_pow (lt_mulModBits prim d hprim_lt hprim_bit _ _ hy0_lt) hy0_lt
      have hlhs : φ (bitsToPoly (mulModBits prim d y0 (sqModBits prim d y0) ^^^ y0)) =
          φ (bitsToPoly y0) ^ 3 + φ (bitsToPoly y0) := by
        rw [bitsToPoly_xor, map_add, mk_mulModBits prim d hprim_lt hprim_bit _ _ hy0_lt hsq_y0,
          mk_sqModBits prim d hprim_lt hprim_bit _ hy0_lt]
        ring
      rw [← hlhs]
      intro h
      exact hy0_bad (hbits_inj _ _ hlhs_lt hv_lt h)
    exact no_cubic_root_of_frob hcard hv_ne hca hcc_ne hy0_ne
  have hb0 : φ (bitsToPoly b) ≠ 0 := fun h => by
    rw [h, mul_zero, tr2_zero] at htrαb; exact one_ne_zero htrαb.symm
  let e := (SidonTwoOrbits.WittEight.addEquivPiZModEight hrank).symm
  refine ⟨(threeOrbitZeroFinset (φ (bitsToPoly b)) (φ (bitsToPoly a))).image e,
    (isBabaiSosSidon_threeOrbitZeroFinset hcard hα_ne1 htrα htrb htrαinv htrαb
      hcub).image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_threeOrbitZeroFinset hb0, hcard]

private lemma not_dvd_of_eq_mul_add {p q k r : Polynomial (ZMod 2)}
    (heq : p = q * k + r) (hr0 : r ≠ 0) (hdeg : r.natDegree < q.natDegree) : ¬ q ∣ p := by
  rintro ⟨s, hs⟩
  have hqr : q ∣ r := ⟨s + k, by
    calc r = (q * k + r) + q * k := by
          rw [add_comm (q * k) r, add_assoc, char2_poly_add_self, add_zero]
      _ = q * s + q * k := by rw [← heq, hs]
      _ = q * (s + k) := by ring⟩
  have := Polynomial.natDegree_le_of_dvd hqr hr0
  omega

/-! ### Part 3: Irreducibility of degree-4..7 binary polynomials over `ZMod 2` -/

/-- A polynomial of degree `d ≤ 7` over `ZMod 2` with no factor among the 5 irreducible
polynomials of degree `≤ 3` (`X`, `X + 1`, `X² + X + 1`, `X³ + X + 1`, `X³ + X² + 1`) is
irreducible. -/
private theorem irreducible_zmod2_of_le_seven {p : Polynomial (ZMod 2)}
    (hd2 : 2 ≤ p.natDegree) (hd7 : p.natDegree ≤ 7)
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0)
    (h2 : ¬ (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ p)
    (h3a : ¬ (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ∣ p)
    (h3b : ¬ (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)) ∣ p) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hd2; omega
  have hnotunit : ¬ IsUnit p := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = p.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  by_contra h
  push Not at h
  have ha1 : 1 ≤ a.natDegree := by
    by_contra hlt; push Not at hlt
    exact h.1 (Polynomial.isUnit_iff_degree_eq_zero.2 (by
      rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (by omega : a.natDegree = 0)))
  have hb1 : 1 ≤ b.natDegree := by
    by_contra hlt; push Not at hlt
    exact h.2 (Polynomial.isUnit_iff_degree_eq_zero.2 (by
      rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (by omega : b.natDegree = 0)))
  -- Pick the factor `q` of degree `≤ 3`.
  have hex : ∃ q : Polynomial (ZMod 2), q ∣ p ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ 3 := by
    by_cases hle : a.natDegree ≤ 3
    · exact ⟨a, ⟨b, hab⟩, ha1, hle⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hb1, by omega⟩
  obtain ⟨q, hq_dvd, hq1, hq3⟩ := hex
  have hq0 : q ≠ 0 := fun hz => hp0 (by rw [hz] at hq_dvd; exact zero_dvd_iff.1 hq_dvd)
  have hq_monic : q.Monic := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
    have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact this _ hlc
  have hno_root : ∀ x : ZMod 2, q.eval x ≠ 0 := fun x hx => by
    obtain ⟨r, hr⟩ := hq_dvd
    have : p.eval x = 0 := by rw [hr, eval_mul, hx, zero_mul]
    fin_cases x
    · exact h0 this
    · exact h1 this
  have hnr0 := hno_root 0
  have hnr1 := hno_root 1
  have hdeg_cases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  rcases hdeg_cases with hdeg | hdeg | hdeg
  · have hqeq : q = X + C (q.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 =>
        have h1 : q.coeff 1 = 1 := by rw [← hdeg]; exact hq_monic.coeff_natDegree
        rw [h1]; simp
      | n + 2 =>
        have hlt : q.natDegree < n + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1),
          Polynomial.coeff_C_of_ne_zero (by omega : n + 2 ≠ 0)]
    have hc0 : q.coeff 0 = 0 ∨ q.coeff 0 = 1 := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this _
    rcases hc0 with hc | hc
    · rw [hqeq, hc] at hnr0; simp at hnr0
    · rw [hqeq, hc] at hnr1; simp at hnr1; exact hnr1 (by decide)
  · have hqeq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 =>
        have h2' : q.coeff 2 = 1 := by
          have := hq_monic.coeff_natDegree; rwa [hdeg] at this
        simp [h2']
      | n + 3 =>
        have hlt : q.natDegree < n + 3 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X_pow,
          Polynomial.coeff_C_of_ne_zero (by omega : n + 3 ≠ 0),
          show n + 3 ≠ 2 by omega]
    have hall : ∀ c0 c1 : ZMod 2,
        (X ^ 2 + C c1 * X + C c0 : Polynomial (ZMod 2)).eval 0 ≠ 0 →
        (X ^ 2 + C c1 * X + C c0 : Polynomial (ZMod 2)).eval 1 ≠ 0 →
        X ^ 2 + C c1 * X + C c0 = X ^ 2 + X + 1 := by
      intro c0 c1 h0' h1'
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at h0' h1'
      fin_cases c0 <;> fin_cases c1
      · exfalso; exact h0' (by decide)
      · exfalso; exact h0' (by decide)
      · exfalso; exact h1' (by decide)
      · change X ^ 2 + C 1 * X + C 1 = X ^ 2 + X + 1; simp [map_one]
    rw [hqeq] at hnr0 hnr1 hq_dvd
    rw [hall _ _ hnr0 hnr1] at hq_dvd
    exact h2 hq_dvd
  · have hqeq : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 =>
        have h3' : q.coeff 3 = 1 := by
          have := hq_monic.coeff_natDegree; rwa [hdeg] at this
        simp [h3']
      | n + 4 =>
        have hlt : q.natDegree < n + 4 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X_pow,
          Polynomial.coeff_C_of_ne_zero (by omega : n + 4 ≠ 0),
          show n + 4 ≠ 3 by omega]
    have hall : ∀ c0 c1 c2 : ZMod 2,
        (X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : Polynomial (ZMod 2)).eval 0 ≠ 0 →
        (X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : Polynomial (ZMod 2)).eval 1 ≠ 0 →
        X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = X ^ 3 + X + 1 ∨
        X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = X ^ 3 + X ^ 2 + 1 := by
      intro c0 c1 c2 h0' h1'
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at h0' h1'
      fin_cases c0 <;> fin_cases c1 <;> fin_cases c2
      · exfalso; exact h0' (by decide)
      · exfalso; exact h0' (by decide)
      · exfalso; exact h0' (by decide)
      · exfalso; exact h0' (by decide)
      · exfalso; exact h1' (by decide)
      · exact .inr (by change X ^ 3 + C 1 * X ^ 2 + C 0 * X + C 1 = X ^ 3 + X ^ 2 + 1; simp [map_one, map_zero])
      · exact .inl (by change X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 1 = X ^ 3 + X + 1; simp [map_one, map_zero])
      · exfalso; exact h1' (by decide)
    rw [hqeq] at hnr0 hnr1 hq_dvd
    rcases hall _ _ _ hnr0 hnr1 with he | he <;> rw [he] at hq_dvd
    · exact h3a hq_dvd
    · exact h3b hq_dvd

/-! ### Part 4: Explicit witnesses for `d = 4, 5, 6, 7` and unified theorem for all `d ≥ 4` -/

private lemma two_poly_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma not_dvd_zmod2 {p q k r : Polynomial (ZMod 2)}
    (hsum : p + q * k + r = 0) (hr0 : r ≠ 0) (hdeg : r.natDegree < q.natDegree) : ¬ q ∣ p :=
  not_dvd_of_eq_mul_add (by
    have h1 := congrArg (· + (q * k + r)) hsum
    calc p = p + ((q * k + r) + (q * k + r)) := by rw [char2_poly_add_self, add_zero]
      _ = (p + q * k + r) + (q * k + r) := by ring
      _ = 0 + (q * k + r) := by rw [hsum]
      _ = q * k + r := zero_add _) hr0 hdeg

private lemma natDegree_q2 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow]
  exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)

private lemma natDegree_q3a : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow]
  exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)

private lemma natDegree_q3b : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_X_pow]
  exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp)

private lemma natDegree_X_pow_add_lt {d : ℕ} {r : Polynomial (ZMod 2)} (hr : r.natDegree < d) :
    ((X : Polynomial (ZMod 2)) ^ d + r).natDegree = d := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_four :
    ∃ S : Finset (Fin 4 → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ 4 - 2 := by
  have hbits : bitsToPoly 19 = X ^ 4 + (X + 1) := by
    simp [bitsToPoly]; ring
  have hdeg : (bitsToPoly 19).natDegree = 4 := by
    rw [hbits]
    exact natDegree_X_pow_add_lt ((Polynomial.natDegree_add_le _ _).trans_lt (by simp))
  have hirr : Irreducible (bitsToPoly 19) := by
    have h2p := two_poly_eq_zero
    refine irreducible_zmod2_of_le_seven (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [hbits]; simp
    · rw [hbits]; simp; decide
    · rw [hbits]; exact not_dvd_zmod2 (k := X + X ^ 2) (r := 1)
        (by ring_nf; simp [h2p]) one_ne_zero (by rw [natDegree_q2]; simp)
    · rw [hbits]; exact not_dvd_zmod2 (k := X) (r := X ^ 2 + 1)
        (by ring_nf; simp [h2p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this)
        (by rw [natDegree_q3a, natDegree_X_pow_add_lt (by simp)]; omega)
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X) (r := X ^ 2)
        (by ring_nf; simp [h2p])
        (pow_ne_zero 2 X_ne_zero) (by rw [natDegree_q3b, Polynomial.natDegree_X_pow]; omega)
  exact exists_small_of_bits 19 4 8 7 15 1 1 (by omega) (by decide) (by decide) hdeg hirr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_five :
    ∃ S : Finset (Fin 5 → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ 5 - 2 := by
  have hbits : bitsToPoly 37 = X ^ 5 + (X ^ 2 + 1) := by
    simp [bitsToPoly]; ring
  have hdeg : (bitsToPoly 37).natDegree = 5 := by
    rw [hbits]
    exact natDegree_X_pow_add_lt ((Polynomial.natDegree_add_le _ _).trans_lt (by simp))
  have hirr : Irreducible (bitsToPoly 37) := by
    have h2p := two_poly_eq_zero
    have h4p : (4 : Polynomial (ZMod 2)) = 0 := by rw [show (4 : Polynomial (ZMod 2)) = 2 * 2 by norm_num, h2p, zero_mul]
    refine irreducible_zmod2_of_le_seven (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [hbits]; simp
    · rw [hbits]; simp; decide
    · rw [hbits]; exact not_dvd_zmod2 (k := X ^ 2 + X ^ 3) (r := 1)
        (by ring_nf; simp [h2p]) one_ne_zero (by rw [natDegree_q2]; simp)
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X ^ 2) (r := X)
        (by ring_nf; simp [h2p]) X_ne_zero (by rw [natDegree_q3a, Polynomial.natDegree_X]; omega)
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X + X ^ 2) (r := X ^ 2 + X)
        (by ring_nf; simp [h2p, h4p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h; simp at this)
        (by rw [natDegree_q3b, natDegree_X_pow_add_lt (by simp [Polynomial.natDegree_X])]; omega)
  exact exists_small_of_bits 37 5 3 18 28 20 3 (by omega) (by decide) (by decide) hdeg hirr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_six :
    ∃ S : Finset (Fin 6 → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ 6 - 2 := by
  have hbits : bitsToPoly 67 = X ^ 6 + (X + 1) := by
    simp [bitsToPoly]; ring
  have hdeg : (bitsToPoly 67).natDegree = 6 := by
    rw [hbits]
    exact natDegree_X_pow_add_lt ((Polynomial.natDegree_add_le _ _).trans_lt (by simp))
  have hirr : Irreducible (bitsToPoly 67) := by
    have h2p := two_poly_eq_zero
    have h4p : (4 : Polynomial (ZMod 2)) = 0 := by rw [show (4 : Polynomial (ZMod 2)) = 2 * 2 by norm_num, h2p, zero_mul]
    refine irreducible_zmod2_of_le_seven (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [hbits]; simp
    · rw [hbits]; simp; decide
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X + X ^ 3 + X ^ 4) (r := X)
        (by ring_nf; simp [h2p, h4p]) X_ne_zero (by rw [natDegree_q2, Polynomial.natDegree_X]; omega)
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X + X ^ 3) (r := X ^ 2 + X)
        (by ring_nf; simp [h2p, h4p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h; simp at this)
        (by rw [natDegree_q3a, natDegree_X_pow_add_lt (by simp [Polynomial.natDegree_X])]; omega)
    · rw [hbits]; exact not_dvd_zmod2 (k := X + X ^ 2 + X ^ 3) (r := X ^ 2 + 1)
        (by ring_nf; simp [h2p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this)
        (by rw [natDegree_q3b, natDegree_X_pow_add_lt (by simp)]; omega)
  exact exists_small_of_bits 67 6 32 3 63 20 57 (by omega) (by decide) (by decide) hdeg hirr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_seven :
    ∃ S : Finset (Fin 7 → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ 7 - 2 := by
  have hbits : bitsToPoly 137 = X ^ 7 + (X ^ 3 + 1) := by
    simp [bitsToPoly]; ring
  have hdeg : (bitsToPoly 137).natDegree = 7 := by
    rw [hbits]
    exact natDegree_X_pow_add_lt ((Polynomial.natDegree_add_le _ _).trans_lt (by simp))
  have hirr : Irreducible (bitsToPoly 137) := by
    have h2p := two_poly_eq_zero
    refine irreducible_zmod2_of_le_seven (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [hbits]; simp
    · rw [hbits]; simp; decide
    · rw [hbits]; exact not_dvd_zmod2 (k := 1 + X ^ 2 + X ^ 4 + X ^ 5) (r := X)
        (by ring_nf; simp [h2p]) X_ne_zero (by rw [natDegree_q2, Polynomial.natDegree_X]; omega)
    · rw [hbits]; exact not_dvd_zmod2 (k := X + X ^ 2 + X ^ 4) (r := X + 1)
        (by ring_nf; simp [h2p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this)
        (by rw [natDegree_q3a]; exact (Polynomial.natDegree_add_le _ _).trans_lt (by simp))
    · rw [hbits]; exact not_dvd_zmod2 (k := X ^ 2 + X ^ 3 + X ^ 4) (r := X ^ 2 + 1)
        (by ring_nf; simp [h2p])
        (by intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this)
        (by rw [natDegree_q3b, natDegree_X_pow_add_lt (by simp)]; omega)
  exact exists_small_of_bits 137 7 9 122 77 40 124 (by omega) (by decide) (by decide) hdeg hirr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **Universal three-orbit + `{0}` theorem in `(ℤ / 8) ^ d` for all `d ≥ 4`:**
for every `d ≥ 4` (even or odd), `(ℤ / 8) ^ d` contains a Babai–Sós Sidon set of size
`3 * 2 ^ d - 2 = 3 * (2 ^ d - 1) + 1`. -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits (d : ℕ) (hd : 4 ≤ d) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ d - 2 := by
  by_cases h8 : 8 ≤ d
  · exact exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_of_eight_le d h8
  · interval_cases d
    · exact exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_four
    · exact exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_five
    · exact exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_six
    · exact exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_seven

end SidonThreeOrbitsAll
