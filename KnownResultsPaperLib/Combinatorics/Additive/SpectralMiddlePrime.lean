module

public import Mathlib.Algebra.BigOperators.ModEq
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneDigit

/-!
# One linked place for the middle prime

Let `q < p < r` be primes and `n = p ^ a * (q ^ e * r)`. A spectral pair of size `p q r` on `n` pulses
has at most one linked place in base `p` (`Linked.eq_of_middle`; linked places are defined in
`SpectralLinks.lean`). So a set of `p q r` frequencies has a common complement when those on
`p * (q ^ e * r)` pulses have one (`hasCommonComplement_of_middle_prime`).

The condition of `SpectralLinks.lean` on the prime factors of `c = q r` fails here: `q r > p q`.

**The proof.** Let `j` be the largest linked place and `j'` the smallest, and suppose `j' < j`.

1. Exchanging rows and columns if needed, `p` divides the size of every class of rows modulo
   `p ^ (n + 2 - j)`, in the notation of `SpectralDigits.lean`. Then `r` divides the size of every class
   of columns modulo `p ^ j`, and one class modulo `p ^ (j - 1)` has more than `q r` columns
   (`Linked.dvd_and_exists_lt`).
2. Let `j' ≤ d < j`. The sizes of the classes modulo `p ^ d` in a class modulo `p ^ (d - 1)` are not
   always congruent modulo `q` (`false_of_modEq`). If they were, `q r` would divide the number of
   columns with a given digit at the place `d`; the large class of 1 has one digit there, so by the
   total `p q r` some digit is missing. Then `q r` divides the size of every class modulo `p ^ d`, so of
   those modulo `p ^ j'`, some digit is missing at the place `j'` too, and `j'` is not linked.
3. Take the rows with a given digit at the place `n + 2 - j`. Two of them that agree modulo `r` are
   orthogonal over the columns for the coordinate modulo `q ^ e * r` alone (`sum_cc_eq_zero_of_dig_eq`):
   otherwise their difference has the order of a linked place `d < j`, the sums over the classes of 2
   are equal, they are sums of `q ^ e`-th roots of unity, and equal sums of such roots have numbers of
   terms congruent modulo `q` (`card_modEq_of_sum_eq`).
4. As `q ^ 2` does not divide `p q r`, there are at most `q` such rows for each residue modulo `r`, so
   at most `q r` rows with a given digit (`card_le_of_sum_cc_eq_zero`). Their number is a multiple of
   `p`, so it is less than `q r`, and there are fewer than `p q r` rows.

**Source.** The Lean project `Er1c0v0/fuglede-cyclic-lean`, `compact/Fuglede/MiddleCount.lean`,
`MiddleGap.lean` (`deep`, `gap`), `MiddleOrth.lean` (`count_from_equal`, `selected_orth`),
`MiddleCap.lean` (`capacity`, `first_forbidden`) and `MiddleUnique.lean` (`unique_place`,
`transfer_middle`). The proofs follow it, on the coordinates of this repository.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

/-! ### Equal sums of roots of unity -/

section Roots

variable {κ : Type*} {N : ℕ} [NeZero N]

/-- Two equal sums of `N`-th roots of unity: `Φ_N` divides the difference of the polynomials of the
exponents. -/
theorem cyclotomic_dvd_sub_of_sum_eq {U V : Finset κ} {f : κ → ZMod N}
    (h : ∑ β ∈ U, stdAddChar (f β) = ∑ β ∈ V, stdAddChar (f β)) :
    cyclotomic N ℤ ∣ ∑ β ∈ U, X ^ (f β).val - ∑ β ∈ V, X ^ (f β).val := by
  have hprim := isPrimitiveRoot_zeta (N := N)
  rw [cyclotomic_eq_minpoly hprim (NeZero.pos N)]
  refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (NeZero.pos N)) ?_
  simp only [stdAddChar_eq_zeta_pow] at h
  simp [h]

/-- A vanishing sum of `N`-th roots of unity vanishes after multiplying the exponents by a unit. -/
theorem sum_stdAddChar_natCast_mul_eq_zero {U : Finset κ} {f : κ → ZMod N}
    (h : ∑ β ∈ U, stdAddChar (f β) = 0) {u : ℕ} (hu : u.Coprime N) :
    ∑ β ∈ U, stdAddChar ((u : ZMod N) * f β) = 0 := by
  have h1 := cyclotomic_dvd_sub_of_sum_eq (U := U) (V := ∅) (f := f) (by rw [h, Finset.sum_empty])
  rw [Finset.sum_empty, sub_zero] at h1
  obtain ⟨g, hg⟩ := h1
  have hprim := (isPrimitiveRoot_zeta (N := N)).pow_of_coprime u hu
  have h2 := congrArg (aeval (zeta N ^ u)) hg
  rw [map_mul, cyclotomic_eq_minpoly hprim (NeZero.pos N), minpoly.aeval, zero_mul, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_pow, aeval_X, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, stdAddChar_eq_zeta_pow, ← pow_mul,
    ← pow_mul, mul_comm]

/-- **Equal sums of `q ^ e`-th roots of unity** have numbers of terms congruent modulo `q`. -/
theorem card_modEq_of_sum_eq {q e : ℕ} [hq : Fact q.Prime] {U V : Finset κ} {f : κ → ZMod (q ^ e)}
    (h : ∑ β ∈ U, stdAddChar (f β) = ∑ β ∈ V, stdAddChar (f β)) : U.card ≡ V.card [MOD q] := by
  have h1 := eval_dvd (x := 1) (cyclotomic_dvd_sub_of_sum_eq h)
  simp only [eval_sub, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h1
  refine (Nat.modEq_iff_dvd.2 ?_).symm
  obtain _ | e := e
  · rw [pow_zero, cyclotomic_one, eval_sub, eval_X, eval_one, sub_self, zero_dvd_iff] at h1
    rw [h1]
    exact dvd_zero _
  · rwa [eval_one_cyclotomic_prime_pow] at h1

end Roots

/-! ### Columns with a given digit -/

variable {ι κ : Type*} {p n : ℕ} [hp : Fact p.Prime]

section Part

variable {B : Finset κ} {w : κ → ZMod (p ^ (n + 1))} {d : ℕ}

theorem sum_card_dig (B : Finset κ) (w : κ → ZMod (p ^ (n + 1))) (d : ℕ) :
    ∑ s : ZMod (p ^ 1), (B.filter fun β => dig d (w β) = s).card = B.card :=
  (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm

theorem card_zmod_pow_one : (Finset.univ : Finset (ZMod (p ^ 1))).card = p := by
  rw [Finset.card_univ, ZMod.card, pow_one]

/-- Every digit is the digit of a child. -/
theorem exists_child_dig (hd1 : 1 ≤ d) (hdn : d ≤ n + 1) (s : ZMod (p ^ 1))
    (w₀ : ZMod (p ^ (n + 1))) : (child d w₀ s.val).val % p ^ (d - 1) = w₀.val % p ^ (d - 1) ∧
      dig d (child d w₀ s.val) = s := by
  have hs : s.val < p := s.val_lt.trans_eq (pow_one p)
  exact ⟨child_mod hd1 hdn w₀ hs, by rw [dig_child hd1 hdn w₀ hs, ZMod.natCast_zmod_val]⟩

/-- The number of columns with digit `s` at the place `d`, by classes modulo `p ^ (d - 1)`. -/
theorem card_filter_dig (hd1 : 1 ≤ d) (hdn : d ≤ n + 1) (s : ZMod (p ^ 1)) :
    (B.filter fun β => dig d (w β) = s).card = ∑ u ∈ Finset.range (p ^ (d - 1)),
      (cl B w d (child d (u : ZMod (p ^ (n + 1))) s.val)).card := by
  have hpp : 0 < p ^ (d - 1) := pow_pos hp.out.pos _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun β => (w β).val % p ^ (d - 1))
    (t := Finset.range (p ^ (d - 1))) fun β _ => Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.mod_lt _ hpp))]
  refine Finset.sum_congr rfl fun u hu => congrArg _ ?_
  obtain ⟨h1, h2⟩ := exists_child_dig hd1 hdn s (u : ZMod (p ^ (n + 1)))
  rw [ZMod.val_natCast_of_lt ((Finset.mem_range.1 hu).trans_le
    (Nat.pow_le_pow_right hp.out.pos (by lia))), Nat.mod_eq_of_lt (Finset.mem_range.1 hu)] at h1
  ext β
  simp only [cl, Finset.mem_filter, mod_pow_eq_iff hd1, h1, h2, and_assoc]
  exact and_congr_right fun _ => and_comm

/-- When the sizes of the children are congruent modulo `q`, for every class, `q` divides the number
of columns with a given digit, if it divides the number of columns. -/
theorem dvd_card_filter_dig {q : ℕ} (hqp : q.Coprime p) (hB : q ∣ B.card) (hd1 : 1 ≤ d)
    (hdn : d ≤ n + 1) (hs : ∀ t t' : ZMod (p ^ (n + 1)),
      t.val % p ^ (d - 1) = t'.val % p ^ (d - 1) → (cl B w d t).card ≡ (cl B w d t').card [MOD q])
    (s : ZMod (p ^ 1)) : q ∣ (B.filter fun β => dig d (w β) = s).card := by
  have h1 : ∀ s' : ZMod (p ^ 1), (B.filter fun β => dig d (w β) = s').card ≡
      (B.filter fun β => dig d (w β) = s).card [MOD q] := fun s' => by
    rw [card_filter_dig hd1 hdn, card_filter_dig hd1 hdn]
    exact Nat.ModEq.sum fun u _ => hs _ _ ((exists_child_dig hd1 hdn s' _).1.trans
      (exists_child_dig hd1 hdn s _).1.symm)
  have h2 : B.card ≡ p * (B.filter fun β => dig d (w β) = s).card [MOD q] := by
    rw [← sum_card_dig B w d]
    refine (Nat.ModEq.sum fun s' _ => h1 s').trans ?_
    rw [Finset.sum_const, card_zmod_pow_one, smul_eq_mul]
  exact hqp.dvd_of_dvd_mul_left ((h2.dvd_iff dvd_rfl).1 hB)

/-- **A missing digit.** Let there be `c p` columns, with `c` dividing the number of those with each
digit at the place `d`. If a class modulo `p ^ h`, `d ≤ h`, has more than `c` columns, some digit is
missing at the place `d`. -/
theorem exists_filter_dig_eq_empty {c h : ℕ} (hB : B.card = c * p) (hd1 : 1 ≤ d) (hdh : d ≤ h)
    (hc : ∀ s, c ∣ (B.filter fun β => dig d (w β) = s).card) {w₀ : ZMod (p ^ (n + 1))}
    (hw₀ : c < (cl B w h w₀).card) : ∃ s, B.filter (fun β => dig d (w β) = s) = ∅ := by
  by_contra! hne
  have hsub : cl B w h w₀ ⊆ B.filter fun β => dig d (w β) = dig d w₀ := fun β hβ =>
    Finset.mem_filter.2 ⟨(mem_cl.1 hβ).1,
      ((mod_pow_eq_iff hd1 _ _).1 (mod_pow_of_le hdh (mem_cl.1 hβ).2)).2⟩
  have h1 := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : ZMod (p ^ 1) => c)
    (g := fun s => (B.filter fun β => dig d (w β) = s).card)
    (fun s _ => Nat.le_of_dvd (hne s).card_pos (hc s))
    ⟨_, Finset.mem_univ _, hw₀.trans_le (Finset.card_le_card hsub)⟩
  rw [sum_card_dig, hB, Finset.sum_const, card_zmod_pow_one, smul_eq_mul, mul_comm] at h1
  exact lt_irrefl _ h1

end Part

/-! ### The middle prime -/

section Middle

variable {q r e : ℕ} [hq : Fact q.Prime] [hr : Fact r.Prime] {A : Finset ι} {B : Finset κ}
  {x : ι → ZMod (q ^ e * r)} {y : κ → ZMod (q ^ e * r)} {z : ι → ZMod (p ^ (n + 1))}
  {w : κ → ZMod (p ^ (n + 1))} {j j' d : ℕ}

/-- **Step 1.** -/
theorem Linked.dvd_and_exists_lt (hqp : q < p) (hpr : p < r)
    (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card) (hA : A.card = q * r * p)
    (h : Linked A B x y z w j) (hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card) :
    (∀ t, r ∣ (cl B w j t).card) ∧ ∃ w₀, q * r < (cl B w (j - 1) w₀).card := by
  have hj1 := h.one_le
  have hjn := h.le
  have hr0 := hr.out.pos
  have hq0 := hq.out.pos
  have hp2 : p ≠ 2 := by have := hq.out.two_le; lia
  have hcpr : p.Coprime r := (Nat.coprime_primes hp.out hr.out).2 hpr.ne
  have hlt : q * r < p * r := Nat.mul_lt_mul_of_pos_right hqp hr0
  obtain ⟨t₀, ht₀⟩ := h.exists_nonempty_left hrow hAB
  obtain ⟨w₀, hw₀⟩ := h.exists_nonempty hrow
  obtain ⟨t, ht, hle⟩ := exists_card_cl_le (B := A) (w := z) (j := n + 1 - j + 1) (w₀ := t₀)
    (C := q * r) (by lia) (by lia) (by
      rw [mul_comm, ← hA]
      exact Finset.card_le_card (cl_subset _ _ _ _))
  rw [Nat.add_sub_cancel] at ht
  have hnr : ¬ r ∣ (cl A z (n + 1 - j + 1) t).card := fun h0 => by
    have := Nat.le_of_dvd (ht₀ t ht).card_pos (hcpr.mul_dvd_of_dvd_of_dvd (hd t) h0)
    lia
  have hdiv : ∀ s, r ∣ (cl B w j s).card := fun s =>
    (hr.out.coprime_iff_not_dvd.2 hnr).dvd_of_dvd_mul_left ((dvd_mul_left r q).trans
      (dvd_card_mul_card_child hrow hAB hp2 hA (by positivity) hj1 hjn t s))
  exact ⟨hdiv, w₀, hlt.trans_le (mul_le_card_cl hj1 hjn fun s hs =>
    Nat.le_of_dvd (hw₀ s hs).card_pos (hdiv s))⟩

/-- **Step 2.** -/
theorem false_of_modEq (hqp : q < p) (hpr : p < r) (hrow : RowOrth A B x y (n + 1) z w)
    (hAB : A.card = B.card) (hA : A.card = q * r * p) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') (hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card) (hj'd : j' ≤ d)
    (hdj : d < j) (hs : ∀ t t' : ZMod (p ^ (n + 1)), t.val % p ^ (d - 1) = t'.val % p ^ (d - 1) →
      (cl B w d t).card ≡ (cl B w d t').card [MOD q]) : False := by
  have hj1' := h'.one_le
  have hjn := h.le
  have hB := hAB ▸ hA
  have hqr : q.Coprime r := (Nat.coprime_primes hq.out hr.out).2 (hqp.trans hpr).ne
  obtain ⟨hr1, w₀, hw₀⟩ := h.dvd_and_exists_lt hqp hpr hrow hAB hA hd
  have hr2 := dvd_card_cl_of_le (by lia : d ≤ j) hjn hr1
  have hcl : ∀ {d}, 1 ≤ d → ∀ (s : ZMod (p ^ 1)) (β β' : κ),
      (w β).val % p ^ d = (w β').val % p ^ d → (dig d (w β) = s ↔ dig d (w β') = s) :=
    fun hd1 s β β' h0 => by rw [((mod_pow_eq_iff hd1 _ _).1 h0).2]
  obtain ⟨s, hs0⟩ := exists_filter_dig_eq_empty (d := d) hB (by lia) (by lia) (fun s =>
    hqr.mul_dvd_of_dvd_of_dvd
      (dvd_card_filter_dig ((Nat.coprime_primes hq.out hp.out).2 hqp.ne)
        (hB ▸ (dvd_mul_right q r).mul_right p) (by lia) (by lia) hs s)
      (dvd_card_filter_of_cl hr2 _ (hcl (by lia) s))) hw₀
  -- a digit is missing at the place `d`, so `q r` divides the sizes of the classes
  have hq2 : ∀ t, q ∣ (cl B w d t).card := fun t => by
    obtain ⟨h1, h2⟩ := exists_child_dig (d := d) (by lia) (by lia) s t
    have h3 : cl B w d (child d t s.val) = ∅ := Finset.subset_empty.1 fun β hβ => hs0 ▸
      Finset.mem_filter.2 ⟨(mem_cl.1 hβ).1,
        ((mod_pow_eq_iff (by lia) _ _).1 (mem_cl.1 hβ).2).2.trans h2⟩
    have h4 := hs t _ h1.symm
    rw [h3, Finset.card_empty] at h4
    exact (Nat.modEq_zero_iff_dvd).1 h4
  have hqr2 := dvd_card_cl_of_le hj'd (by lia) fun t =>
    hqr.mul_dvd_of_dvd_of_dvd (hq2 t) (hr2 t)
  obtain ⟨s', hs'⟩ := exists_filter_dig_eq_empty (d := j') hB hj1' (by lia)
    (fun s => dvd_card_filter_of_cl hqr2 _ (hcl hj1' s)) hw₀
  -- but every digit is there at a linked place
  obtain ⟨w₁, hw₁⟩ := h'.exists_nonempty hrow
  obtain ⟨h1, h2⟩ := exists_child_dig (d := j') hj1' h'.le s' w₁
  obtain ⟨β, hβ⟩ := hw₁ _ h1
  exact Finset.notMem_empty β (hs' ▸ Finset.mem_filter.2 ⟨(mem_cl.1 hβ).1,
    ((mod_pow_eq_iff hj1' _ _).1 (mem_cl.1 hβ).2).2.trans h2⟩)

omit hp in
/-- For two rows that agree modulo `r`, only the coordinate modulo `q ^ e` is left in `C`. -/
theorem cc_eq_of_modB_eq (hqr : q.Coprime r) {a a' : ι}
    (hx : modB (q ^ e) r (x a) = modB (q ^ e) r (x a')) (β : κ) :
    cc x y a a' β = stdAddChar ((modP (q ^ e) r (x a) - modP (q ^ e) r (x a')) *
      (modP (q ^ e) r (y β) * (invB q e r : ZMod (q ^ e)))) := by
  rw [cc, stdAddChar_eq_mul hqr, map_mul (modB _ _), map_sub (modB _ _), hx, sub_self, zero_mul,
    zero_mul, AddChar.map_zero_eq_one, mul_one, map_mul (modP _ _), map_sub (modP _ _), mul_assoc]

/-- **Step 3.** Let `j` be the largest linked place and `j'` the smallest. Two rows with the same
digit at the place `n + 2 - j` that agree modulo `r` are orthogonal for the coordinate modulo
`q ^ e * r`. -/
theorem sum_cc_eq_zero_of_dig_eq (hqp : q < p) (hpr : p < r) (hrow : RowOrth A B x y (n + 1) z w)
    (hAB : A.card = B.card) (hA : A.card = q * r * p) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') (hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card)
    (hmin : ∀ d, Linked A B x y z w d → j' ≤ d ∧ d ≤ j) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (haa : a ≠ a') (hdig : dig (n + 1 - j + 1) (z a) = dig (n + 1 - j + 1) (z a'))
    (hx : modB (q ^ e) r (x a) = modB (q ^ e) r (x a')) : ∑ β ∈ B, cc x y a a' β = 0 := by
  by_cases hz : z a = z a'
  · simpa [hz] using hrow.twist ha ha' haa 1 hp.out.not_dvd_one
  obtain ⟨d, hdo⟩ := exists_hasOrder (sub_ne_zero.2 hz)
  by_cases hl : Linked A B x y z w d
  · exfalso
    obtain ⟨h1, h2⟩ := hmin d hl
    have hdj : d ≠ j := by
      rintro rfl
      refine hdo.mod_ne ((mod_pow_eq_iff (by lia) _ _).2 ⟨?_, hdig⟩)
      rw [Nat.add_sub_cancel]
      exact hdo.mod_eq
    refine false_of_modEq hqp hpr hrow hAB hA h h' hd h1 (by lia) fun t t' htt => ?_
    have h3 : Qj B x y w d t a a' = Qj B x y w d t' a a' := by
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℂ) ≠ 0) ?_
      rw [mul_Qj_eq_of_mod hrow hdo.1 hdo.2.1 ha ha' hdo.mod_eq hdo.mod_ne,
        mul_Qj_eq_of_mod hrow hdo.1 hdo.2.1 ha ha' hdo.mod_eq hdo.mod_ne, Qj_congr htt]
    simp only [Qj, cc_eq_of_modB_eq ((Nat.coprime_primes hq.out hr.out).2 (hqp.trans hpr).ne) hx]
      at h3
    exact card_modEq_of_sum_eq h3
  · have h1 := sum_filter_eq_zero_of_cl (A := B) (z := w) (h := d - 1) (f := cc x y a a')
      (fun w₀ => by
        by_contra h0
        exact hl ⟨a, ha, a', ha', hdo, w₀, h0⟩) (fun _ => True) fun _ _ _ => Iff.rfl
    simpa using h1

omit hp hr in
/-- If `q ^ 2` does not divide the number of columns, there are at most `q` pairwise orthogonal rows
modulo `q ^ e`. -/
theorem card_le_of_sum_eq_zero (hB : ¬ q ^ 2 ∣ B.card) {S : Finset ι} {z : ι → ZMod (q ^ e)}
    {w : κ → ZMod (q ^ e)} (h : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
      ∑ β ∈ B, stdAddChar ((z a - z a') * w β) = 0) : S.card ≤ q := by
  have hB0 : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hB (h0 ▸ dvd_zero _)
  have hne : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → z a - z a' ≠ 0 := fun a ha a' ha' haa h0 =>
    hB0 (by simpa [h0] using h a ha a' ha' haa)
  obtain _ | m := e
  · refine (Finset.card_le_one.2 fun a ha a' ha' => ?_).trans hq.out.one_le
    by_contra haa
    exact hne a ha a' ha' haa ((ZMod.subsingleton_iff.2 (pow_zero q)).elim _ _)
  refine (card_le_pow_of_hasOrder (z := z) (T := pl B w) fun a ha a' ha' haa => ?_).trans
    ((Nat.pow_le_pow_right hq.out.pos (card_pl_le (v := 1) hB)).trans_eq (pow_one q))
  obtain ⟨j, hj⟩ := exists_hasOrder (hne a ha a' ha' haa)
  refine ⟨j, mem_pl.2 ⟨⟨hj.1, hj.2.1⟩, fun u hu => ?_⟩, hj⟩
  obtain ⟨c, hc⟩ := hj.2.2.1
  have hcq : ¬ q ∣ c := fun h0 => hj.2.2.2 (by
    rw [hc, pow_succ]
    exact Nat.mul_dvd_mul_left _ h0)
  have hcu : IsUnit (c : ZMod (q ^ (m + 1))) := (ZMod.isUnit_iff_coprime _ _).2
    ((hq.out.coprime_iff_not_dvd.2 hcq).symm.pow_right _)
  have huu : IsUnit (u : ZMod (q ^ (m + 1))) := (ZMod.isUnit_iff_coprime _ _).2
    ((hq.out.coprime_iff_not_dvd.2 hu).symm.pow_right _)
  obtain ⟨c', hc'⟩ := hcu
  have hv := sum_stdAddChar_natCast_mul_eq_zero (h a ha a' ha' haa)
    (u := ((u : ZMod (q ^ (m + 1))) * ↑c'⁻¹).val)
    ((ZMod.isUnit_iff_coprime _ _).1 (by
      rw [ZMod.natCast_zmod_val]
      exact huu.mul (Units.isUnit _)))
  rw [← hv]
  refine Finset.sum_congr rfl fun β _ => congrArg _ ?_
  rw [ZMod.natCast_zmod_val, ← ZMod.natCast_zmod_val (z a - z a'), hc, Nat.cast_mul, ← hc']
  linear_combination -(u : ZMod (q ^ (m + 1))) * ((q ^ (m + 1 - j) : ℕ) : ZMod (q ^ (m + 1))) *
    w β * c'.inv_mul

omit hp in
/-- **Step 4.** If `q ^ 2` does not divide the number of columns, there are at most `q r` rows among
which two rows that agree modulo `r` are orthogonal. -/
theorem card_le_of_sum_cc_eq_zero (hqr : q.Coprime r) (hB : ¬ q ^ 2 ∣ B.card) {S : Finset ι}
    (h : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → modB (q ^ e) r (x a) = modB (q ^ e) r (x a') →
      ∑ β ∈ B, cc x y a a' β = 0) : S.card ≤ q * r := by
  classical
  have hfib : ∀ s : ZMod r, (S.filter fun a => modB (q ^ e) r (x a) = s).card ≤ q := by
    refine fun s => card_le_of_sum_eq_zero (z := fun a => modP (q ^ e) r (x a))
      (w := fun β => modP (q ^ e) r (y β) * (invB q e r : ZMod (q ^ e))) hB
      fun a ha a' ha' haa => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha'
    rw [← h a h1 a' h3 haa (h2.trans h4.symm)]
    exact Finset.sum_congr rfl fun β _ => (cc_eq_of_modB_eq hqr (h2.trans h4.symm) β).symm
  calc S.card = ∑ s : ZMod r, (S.filter fun a => modB (q ^ e) r (x a) = s).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    _ ≤ ∑ _s : ZMod r, q := Finset.sum_le_sum fun s _ => hfib s
    _ = q * r := by simp [ZMod.card, mul_comm]

/-- With the largest linked place `j` larger than the smallest `j'`, `p` does not divide the sizes of
all the classes of rows modulo `p ^ (n + 2 - j)`. -/
theorem false_of_linked (hqp : q < p) (hpr : p < r) (hrow : RowOrth A B x y (n + 1) z w)
    (hAB : A.card = B.card) (hA : A.card = q * r * p) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') (hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card)
    (hmin : ∀ d, Linked A B x y z w d → j' ≤ d ∧ d ≤ j) : False := by
  have hqr : q.Coprime r := (Nat.coprime_primes hq.out hr.out).2 (hqp.trans hpr).ne
  have hq_p : q.Coprime p := (Nat.coprime_primes hq.out hp.out).2 hqp.ne
  have hpc : ¬ p ∣ q * r := (hp.out.coprime_iff_not_dvd).1
    (hq_p.symm.mul_right ((Nat.coprime_primes hp.out hr.out).2 hpr.ne))
  have hq2 : ¬ q ^ 2 ∣ B.card := fun h0 => by
    rw [← hAB, hA, mul_assoc, sq] at h0
    exact (hq.out.coprime_iff_not_dvd).1 (hqr.mul_right hq_p)
      (Nat.dvd_of_mul_dvd_mul_left hq.out.pos h0)
  have hlt : ∀ s : ZMod (p ^ 1), (A.filter fun a => dig (n + 1 - j + 1) (z a) = s).card < q * r :=
    fun s => by
    refine lt_of_le_of_ne (card_le_of_sum_cc_eq_zero (x := x) (y := y) hqr hq2
      fun a ha a' ha' haa hx => ?_) fun h0 => hpc (h0 ▸ dvd_card_filter_of_cl hd _ fun a a' h1 => by
        rw [((mod_pow_eq_iff (by lia) _ _).1 h1).2])
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha'
    exact sum_cc_eq_zero_of_dig_eq hqp hpr hrow hAB hA h h' hd hmin h1 h3 haa (h2.trans h4.symm) hx
  have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (ZMod (p ^ 1))))
    Finset.univ_nonempty fun s _ => hlt s
  rw [sum_card_dig, hA, Finset.sum_const, card_zmod_pow_one, smul_eq_mul, mul_comm] at h1
  exact lt_irrefl _ h1

/-- **One linked place for the middle prime.** On `p ^ (n + 1) * (q ^ e * r)` pulses with primes
`q < p < r`, a spectral pair of size `p q r` has at most one linked place in base `p`. -/
theorem Linked.eq_of_middle (hqp : q < p) (hpr : p < r) (hrow : RowOrth A B x y (n + 1) z w)
    (hAB : A.card = B.card) (hA : A.card = q * r * p) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') : j = j' := by
  classical
  -- the largest and the smallest linked places
  let W := (Finset.range (n + 2)).filter fun d => Linked A B x y z w d
  have hW : ∀ {d}, Linked A B x y z w d → d ∈ W := fun h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := h0.le; lia), h0⟩
  have hne : W.Nonempty := ⟨j, hW h⟩
  have h1 := (Finset.mem_filter.1 (W.max'_mem hne)).2
  have h2 := (Finset.mem_filter.1 (W.min'_mem hne)).2
  have hb : ∀ d, Linked A B x y z w d → W.min' hne ≤ d ∧ d ≤ W.max' hne := fun d hd =>
    ⟨W.min'_le _ (hW hd), W.le_max' _ (hW hd)⟩
  generalize W.max' hne = k at h1 hb
  generalize W.min' hne = k' at h2 hb
  suffices h3 : ¬ k' < k by
    have := hb j h
    have := hb j' h'
    lia
  intro hlt
  have hk1 := h2.one_le
  have hkn := h1.le
  by_cases hd : ∀ t, p ∣ (cl A z (n + 1 - k + 1) t).card
  · exact false_of_linked hqp hpr hrow hAB hA h1 h2 hd hb
  -- otherwise the same with rows and columns exchanged
  obtain ⟨t, ht⟩ := not_forall.1 hd
  have hdB : ∀ w₀, p ∣ (cl B w (k - 1) w₀).card := fun w₀ => by
    have h3 := card_dvd_card_mul_card hrow hAB
      (hA ▸ Nat.mul_ne_zero (Nat.mul_ne_zero hq.out.ne_zero hr.out.ne_zero) hp.out.ne_zero)
      (h := n + 1 - k + 1) (by lia) t w₀
    rw [show n + 1 - (n + 1 - k + 1) = k - 1 by lia, hA] at h3
    exact (hp.out.coprime_iff_not_dvd.2 ht).dvd_of_dvd_mul_left ((dvd_mul_left p _).trans h3)
  have hcol := rowOrth_swap hAB hrow
  refine false_of_linked hqp hpr hcol hAB.symm (hAB ▸ hA) (h2.swap hrow hAB) (h1.swap hrow hAB)
    (fun t => ?_) fun d hd => ?_
  · rw [show n + 1 - (n + 1 - k' + 1) + 1 = k' by lia]
    exact dvd_card_cl_of_le (by lia) (by lia) hdB t
  · have h3 := hb _ (hd.swap hcol hAB.symm)
    have := hd.one_le
    have := hd.le
    lia

end Middle

end Digits

open UnusedPrime UnusedPrimePow in
/-- **Removing the digits of the middle prime.** On `n = p ^ a * (q ^ e * r)` pulses with primes
`q < p < r` and `a ≠ 0`, a set of `p q r` frequencies has a common complement if the sets of `p q r`
frequencies on `p * (q ^ e * r)` pulses have one. -/
theorem hasCommonComplement_of_middle_prime {n p q r a e : ℕ} [NeZero n]
    (hn : n = p ^ a * (q ^ e * r)) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hqp : q < p)
    (hpr : p < r) (ha : a ≠ 0)
    (hF : ∀ [NeZero (p * (q ^ e * r))] (Λ : Finset (ZMod (p * (q ^ e * r)))),
      Λ.card = q * r * p → HasCommonComplement Λ)
    {Λ : Finset (ZMod n)} (hΛ : Λ.card = q * r * p) : HasCommonComplement Λ := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := Fact.mk hr
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  subst hn
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hqp.ne'
  have hpr' : p.Coprime r := (Nat.coprime_primes hp hr).2 hpr.ne
  have hF' : ∀ Λ : Finset (ZMod (p ^ 1 * (q ^ e * r))), Λ.card = q * r * p →
      HasCommonComplement Λ := by
    have : NeZero (p * (q ^ e * r)) :=
      ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne (q ^ e * r))⟩
    have h1 : ∀ N, N = p * (q ^ e * r) → ∀ [NeZero N] (Λ : Finset (ZMod N)), Λ.card = q * r * p →
        HasCommonComplement Λ := fun N hN => by
      subst hN
      exact hF
    exact h1 _ (by rw [pow_one])
  exact Digits.hasCommonComplement_of_linked ((hpq.pow_right e).mul_right hpr')
    ((hp.coprime_iff_not_dvd).1 (hpq.mul_right hpr')) hF' hΛ fun A x y z w hA hrow d d' h h' =>
      h.eq_of_middle hqp hpr hrow (hA.trans hΛ.symm) hA h'

end TilingCanons
