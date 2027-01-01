module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLinks
public import MusicConjectures.Metre.BlockProjections
public import MusicConjectures.Metre.SpectralMirror

/-!
# The classes of a spectral pair modulo a prime that occurs once in the length

A pulse cycle of `N = p M` pulses, `p` an odd prime that does not divide `M`, and a rhythm `A` of `p c` onsets with
spectrum `L`. Write `A_i` and `L_j` for the classes modulo `p`, read modulo `M` (`residueClass`).

For each `j`, take the matrix with rows and columns the onsets `a`, `a'` and entries the sums of `e((a - a') l / M)` over
`l` in `L_j`, divided by `p c`. These `p` matrices are projections. Outside the diagonal blocks (`a`, `a'` in one class)
they are the same for all `j`, and their diagonal blocks add up to the identity. So `BlockProjections.lean` applies.

* `exists_card_residueClass_mul`: there are one number `m` and numbers `r i j` with
  `|A_i| |L_j| = c m + p c r_ij`. The number `r i j` counts the independent functions on `A_i` whose transform lives on
  `L_j` alone (the eigenvalue 1 of a block), and all are `0` exactly when every `A_i` and every `L_j` are a spectral
  pair. If `m = 0`, the whole of `A` and the whole of `L`, read modulo `M`, are a spectral pair.
* `isSpectralPair_residueClass_of_injective`: every `A_i` and every `L_j` are a spectral pair when no function on an `A_i`,
  except `0`, has the transform `0` on an `L_j`.
* `isSpectralPair_residueClass_of_lt`: all the `A_i` and `L_j` are spectral pairs when `|A_i| |L_j| < |A|` for all `i`
  and `j`.
* `exists_card_residueClass_mul_of_hasCommonComplements`: `m ≠ 0` when the rhythms of `M` pulses with one spectrum tile
  with one complement. Then no class is empty (`residueClass_nonempty`).
* `card_residueClass_eq_of_modB_eq`: if two frequencies of `L` agree modulo `M`, the classes of `A` have equal sizes. So
  they have when `|A| > M` (`card_residueClass_eq_of_lt_card`). If also `|A| ≤ p²`, all the `A_i` and `L_j` are spectral
  pairs, for `M` as in the item before (`isSpectralPair_residueClass_of_lt_card`).
* `classesShareSpectrum_iff_forall`: the open pieces of `SpectralSinglePrime.lean`, `EqualClasses` and
  `OrthogonalClasses` together, say that for every spectral pair with `p` dividing the size, every `A_i` and every `L_j`
  are a spectral pair.

* `card_residueClass_eq_add_sum`, `exists_card_residueClass_eq_add_sum`: `|A_i|` is `m` plus the row `i` of `r`, and `|L_j|`
  is `m` plus the column `j`, for one choice of `m` and `r`.
* `card_residueClass_eq_of_row_eq_zero`: a row of `r` that is `0`, for a class that is not empty, makes all the classes of
  `L` equal in size. `eq_add_mul_of_card_residueClass_eq`: equal classes on both sides make `r` constant.

It is known in two cases: `M` a power of a prime, and some pairs that come from a shorter pulse cycle
(`SpectralRepeating.lean`, `SpectralDropPrime.lean`).

So one statement is left open: for a spectral pair on `p M` pulses, no function on a class `A_i` has its transform on
one class `L_j`. The equations give only `|A_i| |L_j| ≥ |A|` for such a function. That the
pulses form a cycle must be used: in the group `ℤ/3 × (ℤ/2)^12`, a real Hadamard matrix of order 12 gives a spectral pair
with all its 12 elements in one class modulo 3, and there `m = 0`.

**Sources.** The matrices and the congruence between their traces: A. Uyar, *Fuglede's conjecture on cyclic groups of
orders p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 5 p. 6. The equations are, with
`p` in place of `p²`, those of `SevenTwenty/SpectralPrimeClasses.lean`; not found in the sources checked.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow LevelMatching Digits

open scoped Pointwise

/-! ### In coordinates -/

section Coordinates

variable {ι κ : Type*} {p b c : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι} {B : Finset κ}
  {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (0 + 1))} {w : κ → ZMod (p ^ (0 + 1))}

private theorem Qj_one (t : ZMod (p ^ (0 + 1))) (a a' : ι) :
    Qj B x y w 1 t a a' = ∑ β ∈ B with w β = t, cc x y a a' β := by
  rw [Qj]
  refine Finset.sum_congr (Finset.filter_congr fun β _ => ?_) fun _ _ => rfl
  have h : ∀ s : ZMod (p ^ (0 + 1)), s.val % p ^ 1 = s.val := fun s => Nat.mod_eq_of_lt s.val_lt
  rw [h, h]
  exact (ZMod.val_injective _).eq_iff

private theorem exists_card_mul_card [DecidableEq ι] (hp2 : p ≠ 2) (hrow : RowOrth A B x y (0 + 1) z w)
    (hAB : A.card = B.card) (hA : A.card = p * c) (hc : c ≠ 0)
    (hdiag : ∀ a ∈ A, ∀ a' ∈ A, z a = z a' → ∑ β ∈ B, cc x y a a' β = if a = a' then (A.card : ℂ) else 0) :
    ∃ m : ℕ, ∃ r : ZMod (p ^ (0 + 1)) → ZMod (p ^ (0 + 1)) → ℕ,
      (∀ u t, (A.filter fun a => z a = u).card * (B.filter fun β => w β = t).card = c * m + p * c * r u t) ∧
      (∀ u, (∀ t, r u t = 0) ↔ ∀ t, ∀ a ∈ A, ∀ a' ∈ A, z a = u → z a' = u →
        ∑ β ∈ B with w β = t, cc x y a a' β = if a = a' then (c : ℂ) else 0) ∧
      (m = 0 → ∀ t, ∀ a ∈ A, ∀ a' ∈ A, z a ≠ z a' → ∑ β ∈ B with w β = t, cc x y a a' β = 0) ∧
      ((∀ u t, ∀ f : ι → ℂ, (∀ β ∈ B, w β = t → ∑ a ∈ A with z a = u, f a * stdAddChar (x a * y β) = 0) →
        ∀ a ∈ A, z a = u → f a = 0) → ∀ u t, r u t = 0) := by
  have hp0 := hp.out.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have hAC : (A.card : ℂ) = p * c := by rw [hA, Nat.cast_mul]
  have hkτ : Fintype.card (ZMod (p ^ (0 + 1))) = p := by rw [ZMod.card, zero_add, pow_one]
  have hk : 3 ≤ Fintype.card (ZMod (p ^ (0 + 1))) := by
    have := hp.out.two_le
    lia
  let grp : A → ZMod (p ^ (0 + 1)) := fun a => z a
  let Q : ZMod (p ^ (0 + 1)) → Matrix A A ℂ := fun t =>
    Matrix.of fun a a' => ((p : ℂ) * c)⁻¹ * ∑ β ∈ B with w β = t, cc x y a a' β
  have hQa : ∀ t (a a' : A), Q t a a' = ((p : ℂ) * c)⁻¹ * ∑ β ∈ B with w β = t, cc x y a a' β :=
    fun _ _ _ => rfl
  have hQH : ∀ t, (Q t).IsHermitian := fun t => by
    ext a a'
    rw [Matrix.conjTranspose_apply, hQa, hQa, ← Qj_one, ← Qj_one, Complex.star_def, map_mul, conj_Qj]
    simp
  have hQ2 : ∀ t, Q t * Q t = Q t := fun t => by
    ext a a'
    have hcl : ∀ a : A, (a : ι) ∈ cl A z 0 0 := fun a => by rw [cl_zero]; exact a.2
    have h := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (Nat.zero_le _) t 0 (hcl a) (hcl a')
    rw [cl_zero, ← Finset.sum_coe_sort A, hAC] at h
    simp only [show 0 + 1 - 0 = 1 from rfl, Qj_one] at h
    rw [Matrix.mul_apply, hQa]
    simp only [hQa]
    rw [Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, h]
    field_simp
  have hoff : ∀ s t a a', grp a ≠ grp a' → Q s a a' = Q t a a' := fun s t a a' haa => by
    have h1 : ∀ s, (p : ℂ) * Qj B x y w 1 s a a' = Qj B x y w 0 0 a a' := fun s => by
      refine (mul_Qj_eq_of_mod hrow le_rfl le_rfl a.2 a'.2 (by simp [Nat.mod_one]) ?_ s).trans
        (Qj_congr (by simp [Nat.mod_one]) _ _)
      intro h
      refine haa (ZMod.val_injective _ ?_)
      have h4 : ∀ s : ZMod (p ^ (0 + 1)), s.val % p ^ (0 + 1 - 1 + 1) = s.val := fun s =>
        Nat.mod_eq_of_lt s.val_lt
      rwa [h4, h4] at h
    rw [hQa, hQa, ← Qj_one, ← Qj_one, mul_left_cancel₀ hpC ((h1 s).trans (h1 t).symm)]
  have hsum : ∀ a a', grp a = grp a' → ∑ t, Q t a a' = if a = a' then 1 else 0 := fun a a' haa => by
    simp only [hQa]
    rw [← Finset.mul_sum, Finset.sum_fiberwise, hdiag a a.2 a' a'.2 haa, hAC]
    simp only [Subtype.ext_iff]
    split_ifs
    · field_simp
    · simp
  obtain ⟨m, r, h1, h2⟩ := Matrix.KProjections.exists_re_trace_block hk hQH hQ2 hoff hsum
  have hQd : ∀ t a, (Q t a a).re = ((p : ℝ) * c)⁻¹ * (B.filter fun β => w β = t).card := fun t a => by
    have h : Q t a a = ((((p : ℝ) * c)⁻¹ * (B.filter fun β => w β = t).card : ℝ) : ℂ) := by
      rw [hQa]
      simp [cc]
    rw [h, Complex.ofReal_re]
  have hcard : ∀ u, (Finset.univ.filter fun a => grp a = u).card = (A.filter fun a => z a = u).card := fun u => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext a
    simp [grp, and_comm]
  refine ⟨m, r, fun u t => ?_, fun u => ?_, fun hm t a ha a' ha' haa => ?_, fun hinj u => ?_⟩
  · have h := h1 u t
    rw [Finset.sum_congr rfl fun a _ => hQd t a, Finset.sum_const, nsmul_eq_mul, hcard, hkτ] at h
    have h3 : ((A.filter fun a => z a = u).card * (B.filter fun β => w β = t).card : ℝ) =
        c * m + p * c * r u t := by
      field_simp at h
      linear_combination h
    exact_mod_cast h3
  · rw [Matrix.KProjections.forall_eq_zero_iff hk hsum (h1 u) (h2 u)]
    refine forall_congr' fun t => ⟨fun h a ha a' ha' hu hu' => ?_, fun h a a' hu hu' => ?_⟩
    · have h3 := h ⟨a, ha⟩ ⟨a', ha'⟩ hu hu'
      rw [hQa, hkτ] at h3
      simp only [Subtype.mk.injEq] at h3
      split_ifs at h3 ⊢ <;> field_simp at h3
      · exact h3
      · simpa [hpC, hcC] using h3
    · rw [hQa, h a a.2 a' a'.2 hu hu', hkτ]
      simp only [Subtype.ext_iff]
      split_ifs
      · field_simp
      · simp
  · have h := Matrix.KProjections.apply_eq_zero_of_eq_zero hQH hQ2 (t := t) (u := z a) (i := ⟨a, ha⟩)
      (j := ⟨a', ha'⟩) (grp := grp) (by rw [h2, hm]; simp) rfl (Ne.symm haa)
    rw [hQa] at h
    exact (mul_eq_zero.1 h).resolve_left (by simp [hpC, hcC])
  · refine (Matrix.KProjections.forall_eq_zero_iff hk hsum (h1 u) (h2 u)).2 fun t a a' ha ha' => ?_
    have h := congrFun (congrFun (Matrix.KProjections.blockPart_eq_of_injective hk hQH hQ2 hoff hsum
      (fun t v hv => ?_) t) a) a'
    · rw [Matrix.KProjections.blockPart_apply_of_eq (ha.trans ha'.symm), Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      exact h
    -- a vector that a block sends to `0` has the transform `0` on the class `t`
    ext a₀
    let f : ι → ℂ := fun a => if ha : a ∈ A then star (v ⟨a, ha⟩) else 0
    have hf : ∀ a : A, f a = star (v a) := fun a => by simp [f]
    suffices h : f a₀ = 0 by simpa [hf] using h
    refine hinj (z a₀) t f (fun β hβ hβt => ?_) a₀ a₀.2 rfl
    have h3 : ∑ β ∈ B with w β = t, ((Complex.normSq (∑ a ∈ A with z a = z a₀, f a * stdAddChar (x a * y β)) : ℝ) : ℂ)
        = 0 := by
      have h4 : ∀ β, ((Complex.normSq (∑ a ∈ A with z a = z a₀, f a * stdAddChar (x a * y β)) : ℝ) : ℂ) =
          ∑ a : A, if grp a = z a₀ then star (v a) * ∑ a' : A, (if grp a = grp a' then cc x y a a' β else 0) * v a'
            else 0 := fun β => by
        rw [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : z a = z a₀
        · rw [ite_eq_left ha, ite_eq_left (show grp a = z a₀ from ha), mul_assoc, hf]
          congr 1
          rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun a' _ => ?_
          by_cases ha' : z a' = z a₀
          · rw [ite_eq_left ha', ite_eq_left (show grp a = grp a' from ha.trans ha'.symm), map_mul (starRingEnd ℂ), hf,
              ← AddChar.map_neg_eq_conj, cc, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, Complex.star_def,
              Complex.conj_conj]
            ring
          · rw [ite_eq_right ha', ite_eq_right fun h : grp a = grp a' => ha' (h.symm.trans ha), zero_mul]
        · rw [ite_eq_right ha, ite_eq_right (show ¬ grp a = z a₀ from ha)]
      rw [Finset.sum_congr rfl fun β _ => h4 β, Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · rw [← Finset.mul_sum, Finset.sum_comm]
        have h5 := congrFun hv a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h5
        have h6 : ((p : ℂ) * c)⁻¹ * ∑ a' : A, ∑ β ∈ B with w β = t,
            (if grp a = grp a' then cc x y a a' β else 0) * v a' = 0 := by
          refine Eq.trans ?_ h5
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [← Finset.sum_mul, ← mul_assoc]
          congr 1
          by_cases haa : grp a = grp a'
          · simp only [ite_eq_left haa, Matrix.KProjections.blockPart_apply_of_eq haa, hQa]
          · simp only [ite_eq_right haa, Matrix.KProjections.blockPart_apply_of_ne haa, Finset.sum_const_zero, mul_zero]
        rw [(mul_eq_zero.1 h6).resolve_left (by simp [hpC, hcC]), mul_zero]
      · exact Finset.sum_const_zero
    have h5 : ∑ β ∈ B with w β = t, Complex.normSq (∑ a ∈ A with z a = z a₀, f a * stdAddChar (x a * y β)) = 0 := by
      exact_mod_cast h3
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h5 β
      (Finset.mem_filter.2 ⟨hβ, hβt⟩))

end Coordinates

/-! ### On `p M` pulses -/

section Pair

variable {p M c : ℕ}

/-- A sum over a set at a frequency times a unit. -/
private theorem sum_mul_unit_iff [NeZero M] {S : Finset (ZMod M)} {u v : ℕ} (huv : (u : ZMod M) * v = 1)
    (ξ : ZMod M) (d : ℂ) :
    (∑ l ∈ S, stdAddChar (l * ((u : ZMod M) * ξ)) = if ξ = 0 then d else 0) ↔
      ∑ l ∈ S, stdAddChar (l * ξ) = if ξ = 0 then d else 0 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hu : u.Coprime M := (ZMod.isUnit_iff_coprime _ _).1 (IsUnit.of_mul_eq_one _ huv)
  have hv : v.Coprime M := (ZMod.isUnit_iff_coprime _ _).1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans huv))
  rw [ite_eq_right hξ]
  refine ⟨fun h => ?_, fun h => sum_stdAddChar_mul_natCast_mul hu h⟩
  have h1 := sum_stdAddChar_mul_natCast_mul hv h
  simpa only [← mul_assoc (v : ZMod M), mul_comm (v : ZMod M), huv, one_mul] using h1

private theorem sum_residueClass {q : ℕ} (hq : q.Coprime M) [NeZero (q * M)] (j : ZMod q)
    (L : Finset (ZMod (q * M))) (f : ZMod M → ℂ) :
    ∑ l ∈ residueClass q M j L, f l = ∑ l ∈ L with modP q M l = j, f (modB q M l) :=
  Finset.sum_image fun _ hx _ hy h => (eq_iff_modP_modB hq).2
    ⟨(Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm, h⟩

private theorem exists_card_residueClass_mul_aux {q : ℕ} [Fact p.Prime] [NeZero M] [NeZero (q * M)]
    (hq : q = p ^ (0 + 1)) (hp2 : p ≠ 2) (hpM : p.Coprime M) {A L : Finset (ZMod (q * M))}
    (h : IsSpectralPair A L) (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : ℕ, ∃ r : ZMod q → ZMod q → ℕ,
      (∀ i j, (residueClass q M i A).card * (residueClass q M j L).card = c * m + p * c * r i j) ∧
      (∀ i, (∀ j, r i j = 0) ↔ ∀ j, ∀ y ∈ residueClass q M i A, ∀ y' ∈ residueClass q M i A,
        ∑ l ∈ residueClass q M j L, stdAddChar (l * (y - y')) = if y = y' then (c : ℂ) else 0) ∧
      (m = 0 → ∀ j, ∀ a ∈ A, ∀ a' ∈ A, modP q M a ≠ modP q M a' →
        ∑ l ∈ residueClass q M j L, stdAddChar (l * (modB q M a - modB q M a')) = 0) ∧
      ((∀ i j, ∀ f : ZMod M → ℂ, (∀ l ∈ residueClass q M j L, ∑ y ∈ residueClass q M i A,
        f y * stdAddChar (y * (l * (invP q M : ZMod M))) = 0) →
        ∀ y ∈ residueClass q M i A, f y = 0) → ∀ i j, r i j = 0) := by
  subst hq
  have hqM : (p ^ (0 + 1)).Coprime M := hpM.pow_left _
  have hrow := (rowOrth_of_isSpectralPair (e := 0 + 1) hpM h).1
  obtain ⟨m, r, h1, h2, h0, h7⟩ := exists_card_mul_card hp2 hrow h.card_eq hA hc fun a ha a' ha' hz => by
    by_cases haa : a = a'
    · subst haa
      simp [cc, h.card_eq]
    · rw [ite_eq_right haa]
      have h1 := hrow 1 (Fact.out : p.Prime).not_dvd_one a ha a' ha' haa
      simpa only [hz, sub_self, mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] using h1
  set v : ZMod (p ^ (0 + 1)) := (invB p (0 + 1) M : ZMod (p ^ (0 + 1)))
  have hv : (M : ZMod (p ^ (0 + 1))) * v = 1 := by
    simp only [v, invB]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one M hqM.symm
  have hvj : ∀ s j : ZMod (p ^ (0 + 1)), s * v = j * v ↔ s = j := fun s j =>
    ⟨fun h => by linear_combination (M : ZMod (p ^ (0 + 1))) * h - (s - j) * hv, fun h => h ▸ rfl⟩
  have hu : ((p ^ (0 + 1) : ℕ) : ZMod M) * (invP (p ^ (0 + 1)) M : ZMod M) = 1 := by
    rw [invP, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one _ hqM
  refine ⟨m, fun i j => r i (j * v), fun i j => ?_, fun i => ?_, fun hm j a ha a' ha' haa => ?_,
    fun hinj i j => h7 (fun i t f hf a ha hai => ?_) i _⟩
  · rw [← h1, card_residueClass hqM, card_residueClass hqM]
    simp only [hvj]
  · have h3 : (∀ j, r i (j * v) = 0) ↔ ∀ t, r i t = 0 :=
      ⟨fun h t => by simpa [mul_assoc, hv] using h (t * M), fun h j => h _⟩
    rw [h3, h2 i]
    have h4 : (∀ t, ∀ a ∈ A, ∀ a' ∈ A, modP (p ^ (0 + 1)) M a = i → modP (p ^ (0 + 1)) M a' = i →
        ∑ β ∈ L with modP (p ^ (0 + 1)) M β * v = t, cc (modB (p ^ (0 + 1)) M)
          (fun t => modB (p ^ (0 + 1)) M t * (invP (p ^ (0 + 1)) M : ZMod M)) a a' β =
            if a = a' then (c : ℂ) else 0) ↔ ∀ j, ∀ a ∈ A, ∀ a' ∈ A, modP (p ^ (0 + 1)) M a = i →
        modP (p ^ (0 + 1)) M a' = i → ∑ l ∈ residueClass (p ^ (0 + 1)) M j L, stdAddChar
          (l * (modB (p ^ (0 + 1)) M a - modB (p ^ (0 + 1)) M a')) = if a = a' then (c : ℂ) else 0 := by
      have h5 : ∀ j, ∀ a a', modP (p ^ (0 + 1)) M a = i → modP (p ^ (0 + 1)) M a' = i →
          ((∑ β ∈ L with modP (p ^ (0 + 1)) M β * v = j * v, cc (modB (p ^ (0 + 1)) M)
            (fun t => modB (p ^ (0 + 1)) M t * (invP (p ^ (0 + 1)) M : ZMod M)) a a' β =
              if a = a' then (c : ℂ) else 0) ↔ ∑ l ∈ residueClass (p ^ (0 + 1)) M j L, stdAddChar
            (l * (modB (p ^ (0 + 1)) M a - modB (p ^ (0 + 1)) M a')) = if a = a' then (c : ℂ) else 0) := by
        intro j a a' ha ha'
        have h6 : a = a' ↔ modB (p ^ (0 + 1)) M a - modB (p ^ (0 + 1)) M a' = 0 := by
          rw [eq_iff_modP_modB hqM, sub_eq_zero]
          exact and_iff_right (ha.trans ha'.symm)
        simp only [h6]
        rw [← sum_mul_unit_iff ((mul_comm _ _).trans hu), sum_residueClass hqM]
        simp only [hvj, cc]
        refine Eq.congr_left (Finset.sum_congr rfl fun β _ => ?_)
        congr 1
        ring
      exact ⟨fun h j a ha a' ha' hi hi' => (h5 j a a' hi hi').1 (h _ a ha a' ha' hi hi'),
        fun h t a ha a' ha' hi hi' => by
          have := (h5 (t * M) a a' hi hi').2 (h _ a ha a' ha' hi hi')
          simpa only [mul_assoc, hv, mul_one] using this⟩
    rw [h4]
    refine forall_congr' fun j => ⟨fun h y hy y' hy' => ?_, fun h a ha a' ha' hi hi' => ?_⟩
    · obtain ⟨a, ha, hi, rfl⟩ := mem_residueClass.1 hy
      obtain ⟨a', ha', hi', rfl⟩ := mem_residueClass.1 hy'
      rw [h a ha a' ha' hi hi']
      simp only [eq_iff_modP_modB hqM (x := a), hi, hi', true_and]
    · rw [h _ (mem_residueClass.2 ⟨a, ha, hi, rfl⟩) _ (mem_residueClass.2 ⟨a', ha', hi', rfl⟩)]
      simp only [eq_iff_modP_modB hqM (x := a), hi, hi', true_and]
  · have h3 := sum_mul_unit_iff (S := residueClass (p ^ (0 + 1)) M j L) ((mul_comm _ _).trans hu)
      (modB (p ^ (0 + 1)) M a - modB (p ^ (0 + 1)) M a') 0
    simp only [ite_self] at h3
    rw [← h3, sum_residueClass hqM, ← h0 hm (j * v) a ha a' ha' haa]
    simp only [hvj, cc]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    ring
  · -- a function on the class of `ℤ/q M`, read modulo `M`
    let g : ZMod M → ℂ := fun y => f (Function.invFunOn (modB (p ^ (0 + 1)) M)
      {a | a ∈ A ∧ modP (p ^ (0 + 1)) M a = i} y)
    have hg : ∀ a ∈ A, modP (p ^ (0 + 1)) M a = i → g (modB (p ^ (0 + 1)) M a) = f a := fun a ha hai => by
      have h8 := Function.invFunOn_pos (f := modB (p ^ (0 + 1)) M) (s := {a | a ∈ A ∧ modP (p ^ (0 + 1)) M a = i})
        ⟨a, ⟨ha, hai⟩, rfl⟩
      exact congrArg f ((eq_iff_modP_modB hqM).2 ⟨h8.1.2.trans hai.symm, h8.2⟩)
    rw [← hg a ha hai]
    refine hinj i (t * M) g (fun l hl => ?_) _ (mem_residueClass.2 ⟨a, ha, hai, rfl⟩)
    obtain ⟨β, hβ, hβt, rfl⟩ := mem_residueClass.1 hl
    rw [sum_residueClass hqM, ← hf β hβ (by rw [hβt, mul_assoc, hv, mul_one])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hg a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2]

variable [NeZero M] [NeZero (p * M)] {A L : Finset (ZMod (p * M))}

/-- If the onsets of different classes are orthogonal over each class of the spectrum, the whole rhythm and the whole
spectrum, read modulo `M`, are a spectral pair. -/
private theorem isSpectralPair_image_of_forall [Fact p.Prime] (hpM : p.Coprime M) (h : IsSpectralPair A L)
    (hA : A.Nonempty) (h0 : ∀ j, ∀ a ∈ A, ∀ a' ∈ A, modP p M a ≠ modP p M a' →
      ∑ l ∈ residueClass p M j L, stdAddChar (l * (modB p M a - modB p M a')) = 0) :
    (A.image (modB p M)).card = A.card ∧ IsSpectralPair (A.image (modB p M)) (L.image (modB p M)) := by
  -- different onsets are orthogonal over the whole spectrum, read modulo `M`
  have key : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∑ l ∈ L, stdAddChar (modB p M l * (modB p M a - modB p M a')) = 0 := by
    intro a ha a' ha' hne
    by_cases hP : modP p M a = modP p M a'
    · obtain ⟨u, hu1, huM⟩ := Nat.chineseRemainder hpM 1 p
      have huM' : (u : ZMod M) = p := (ZMod.natCast_eq_natCast_iff _ _ _).2 huM
      have hu : u.Coprime (p * M) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.Coprime, hu1.gcd_eq, Nat.gcd_one_left]
        · rw [Nat.Coprime, huM.gcd_eq]
          exact hpM
      have h1 := sum_stdAddChar_mul_natCast_mul hu (h.symm.sum_stdAddChar_sub_eq_zero ha ha' hne)
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h2 : (u : ZMod (p * M)) * (a - a') = ((p * (modB p M a - modB p M a').val : ℕ) : ZMod (p * M)) := by
        rw [eq_iff_modP_modB hpM]
        constructor
        · rw [map_mul, map_sub, hP, sub_self, mul_zero, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        · rw [map_mul, map_sub, map_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, huM']
      have h3 := stdAddChar_mul_mul (N := p * M) (M := M) (l := p) rfl (dvd_mul_left M p) l
        ((modB p M a - modB p M a').val : ℤ)
      rw [h2]
      push_cast at h3 ⊢
      rw [ZMod.natCast_zmod_val] at h3
      exact h3.symm
    · rw [← Finset.sum_fiberwise _ (fun l => modP p M l)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← sum_residueClass hpM j L fun l => stdAddChar (l * (modB p M a - modB p M a'))]
      exact h0 j a ha a' ha' hP
  -- the matrix is square: different frequencies are orthogonal too
  have key' : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ∑ a ∈ A, stdAddChar (modB p M a * (modB p M l - modB p M l')) = 0 := by
    have hrow : RowOrth (p := p) A L (modB p M) (modB p M) 1 (fun _ => 0) (fun _ => 0) := fun u _ a ha a' ha' hne => by
      simpa [cc, mul_comm] using key a ha a' ha' hne
    intro l hl l' hl' hne
    simpa using colOrth_of_rowOrth h.card_eq hrow l hl l' hl' hne
  have hinj : ∀ {X Y : Finset (ZMod (p * M))}, Y.Nonempty → (∀ a ∈ X, ∀ a' ∈ X, a ≠ a' →
      ∑ l ∈ Y, stdAddChar (modB p M l * (modB p M a - modB p M a')) = 0) → Set.InjOn (modB p M) X := by
    intro X Y hY hX a ha a' ha' haa
    by_contra hne
    have h1 := hX a ha a' ha' hne
    rw [haa, sub_self] at h1
    simp [hY.ne_empty] at h1
  have hL : L.Nonempty := Finset.card_pos.1 (h.card_eq ▸ Finset.card_pos.2 hA)
  have hA' := hinj hL key
  have hL' := hinj hA key'
  refine ⟨Finset.card_image_of_injOn hA', isSpectralPair_iff.2 ⟨?_, fun y hy y' hy' hne => ?_⟩⟩
  · rw [Finset.card_image_of_injOn hA', Finset.card_image_of_injOn hL', h.card_eq]
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hy'
    rw [Finset.sum_image hA']
    exact key' l hl l' hl' fun h => hne (h ▸ rfl)

private theorem exists_card_residueClass_mul' (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M) (h : IsSpectralPair A L)
    (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : ℕ, ∃ r : ZMod p → ZMod p → ℕ,
      (∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) ∧
      ((∀ i j, r i j = 0) ↔ ∀ i j, IsSpectralPair (residueClass p M i A) (residueClass p M j L)) ∧
      (m = 0 → (A.image (modB p M)).card = A.card ∧ IsSpectralPair (A.image (modB p M)) (L.image (modB p M))) ∧
      ((∀ i j, ∀ f : ZMod M → ℂ, (∀ l ∈ residueClass p M j L, ∑ y ∈ residueClass p M i A,
        f y * stdAddChar (y * (l * (invP p M : ZMod M))) = 0) → ∀ y ∈ residueClass p M i A, f y = 0) →
          ∀ i j, r i j = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, r, h1, h2, h0, h7⟩ := exists_card_residueClass_mul_aux (by simp) hp2 hpM h hA hc
  refine ⟨m, r, h1, ⟨fun hr => ?_, fun hs i => (h2 i).2 fun j y hy y' hy' => ?_⟩, fun hm => ?_, h7⟩
  · have h3 := fun i => (h2 i).1 (hr i)
    -- a class that is not empty gives the sizes of the classes of `L`
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (hA ▸ Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hc))
    have hL : ∀ j, (residueClass p M j L).card = c := fun j => by
      have h4 := h3 (modP p M a) j _ (mem_residueClass.2 ⟨a, ha, rfl, rfl⟩) _ (mem_residueClass.2 ⟨a, ha, rfl, rfl⟩)
      simpa using h4
    have hm : ∀ i, (residueClass p M i A).card = m := fun i => by
      have h4 := h1 i 0
      rw [hL, hr, mul_zero, add_zero, mul_comm] at h4
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) h4
    have hmc : m = c := by
      have h4 := sum_card_residueClass hpM A
      simp only [hm, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hA] at h4
      exact Nat.eq_of_mul_eq_mul_left hp.pos h4
    intro i j
    refine (isSpectralPair_iff.2 ⟨by rw [hL, hm, hmc], fun y hy y' hy' hne => ?_⟩ :
      IsSpectralPair (residueClass p M j L) (residueClass p M i A)).symm
    rw [h3 i j y hy y' hy', ite_eq_right hne]
  · have hL : (residueClass p M j L).card = c := by
      have h4 := sum_card_residueClass hpM L
      have h5 : ∀ j', (residueClass p M j' L).card = (residueClass p M j L).card := fun j' =>
        (hs i j').card_eq.symm.trans (hs i j).card_eq
      simp only [h5, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← h.card_eq, hA] at h4
      exact Nat.eq_of_mul_eq_mul_left hp.pos h4
    split_ifs with hyy
    · subst hyy
      simp [hL]
    · exact (isSpectralPair_iff.1 (hs i j).symm).2 y hy y' hy' hyy
  · exact isSpectralPair_image_of_forall hpM h
      (Finset.card_pos.1 (hA ▸ Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hc))) (h0 hm)

/-- **The sizes of the classes, and when the classes are spectral.** Let `p` be an odd prime that does not divide `M`,
and `(A, L)` a spectral pair of `p c` elements on `p M` pulses, `c ≠ 0`. There are one number `m` and numbers `r i j`
with `|A_i| |L_j| = c m + p c r_ij` for the classes modulo `p`. All the `r i j` are `0` exactly when every class of
`A` and every class of `L`, read modulo `M`, are a spectral pair. -/
theorem exists_card_residueClass_mul (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M) (h : IsSpectralPair A L)
    (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : ℕ, ∃ r : ZMod p → ZMod p → ℕ,
      (∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) ∧
      ((∀ i j, r i j = 0) ↔ ∀ i j, IsSpectralPair (residueClass p M i A) (residueClass p M j L)) ∧
      (m = 0 → (A.image (modB p M)).card = A.card ∧ IsSpectralPair (A.image (modB p M)) (L.image (modB p M))) := by
  obtain ⟨m, r, h1, h2, h3, -⟩ := exists_card_residueClass_mul' hp hp2 hpM h hA hc
  exact ⟨m, r, h1, h2, h3⟩

/-- **One function for each number.** If `p` divides `|A|`, and no function on a class `A_i`, except `0`, has the transform
`0` on a class `L_j`, then every class of `A` and every class of `L` are a spectral pair. The frequencies are multiplied
by the inverse of `p` modulo `M`, `invP p M`. -/
theorem isSpectralPair_residueClass_of_injective (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (h : IsSpectralPair A L) (hA : p ∣ A.card) (hne : A.Nonempty)
    (hinj : ∀ i j, ∀ f : ZMod M → ℂ, (∀ l ∈ residueClass p M j L, ∑ y ∈ residueClass p M i A,
      f y * stdAddChar (y * (l * (invP p M : ZMod M))) = 0) → ∀ y ∈ residueClass p M i A, f y = 0) (i j : ZMod p) :
    IsSpectralPair (residueClass p M i A) (residueClass p M j L) := by
  obtain ⟨c, hc⟩ := hA
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne.card_ne_zero hc
  obtain ⟨m, r, -, h2, -, h4⟩ := exists_card_residueClass_mul' hp hp2 hpM h hc hc0
  exact h2.1 (h4 hinj) i j

/-- **Small classes are spectral.** If `|A_i| |L_j| < |A|` for all the classes modulo `p`, then every class of `A` and
every class of `L` are a spectral pair. -/
theorem isSpectralPair_residueClass_of_lt (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M) (h : IsSpectralPair A L)
    (hA : p ∣ A.card) (hlt : ∀ i j, (residueClass p M i A).card * (residueClass p M j L).card < A.card)
    (i j : ZMod p) : IsSpectralPair (residueClass p M i A) (residueClass p M j L) := by
  obtain ⟨c, hc⟩ := hA
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa [hc] using hlt i j
  obtain ⟨m, r, h1, h2, -⟩ := exists_card_residueClass_mul hp hp2 hpM h hc hc0
  refine h2.1 (fun i j => ?_) i j
  by_contra hr
  have h3 := hlt i j
  rw [h1, hc] at h3
  have := Nat.le_mul_of_pos_right (p * c) (Nat.pos_of_ne_zero hr)
  lia

/-- **The number `m` is not `0`**, when the spectral rhythms of `M` pulses with one spectrum tile with one complement:
otherwise the rhythm read modulo `M` is spectral, with a size that `p` divides, and does not tile. -/
theorem exists_card_residueClass_mul_of_hasCommonComplements (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (hM : HasCommonComplements M) (h : IsSpectralPair A L) (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ r : ZMod p → ZMod p → ℕ,
      (∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) ∧
      ((∀ i j, r i j = 0) ↔ ∀ i j, IsSpectralPair (residueClass p M i A) (residueClass p M j L)) := by
  obtain ⟨m, r, h1, h2, h0⟩ := exists_card_residueClass_mul hp hp2 hpM h hA hc
  refine ⟨m, fun hm => ?_, r, h1, h2⟩
  obtain ⟨hcard, hs⟩ := h0 hm
  have hne : A.Nonempty := Finset.card_pos.1 (hA ▸ Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hc))
  obtain ⟨C, hC⟩ := (hM _).exists_isTiling (hne.image _) hs
  have h3 := hC.card_mul_card
  rw [hcard, hA] at h3
  exact hp.coprime_iff_not_dvd.1 hpM ⟨c * C.card, h3.symm.trans (mul_assoc _ _ _)⟩

/-- Then no class of the rhythm is empty. -/
theorem residueClass_nonempty (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M) (hM : HasCommonComplements M)
    (h : IsSpectralPair A L) (hA : p ∣ A.card) (hne : A.Nonempty) (i : ZMod p) : (residueClass p M i A).Nonempty := by
  obtain ⟨c, hc⟩ := hA
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne.card_ne_zero hc
  obtain ⟨m, hm, r, h1, -⟩ := exists_card_residueClass_mul_of_hasCommonComplements hp hp2 hpM hM h hc hc0
  refine Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => ?_)
  have h2 := h1 i 0
  rw [h0, zero_mul] at h2
  have := Nat.mul_pos (Nat.pos_of_ne_zero hc0) (Nat.pos_of_ne_zero hm)
  lia

omit [NeZero M] in
/-- **Two frequencies that agree modulo `M`** make the classes of the rhythm equal in size. -/
theorem card_residueClass_eq_of_modB_eq (hp : p.Prime) (hpM : p.Coprime M) (h : IsSpectralPair A L)
    {l l' : ZMod (p * M)} (hl : l ∈ L) (hl' : l' ∈ L) (hne : l ≠ l') (hll : modB p M l = modB p M l') (i j : ZMod p) :
    (residueClass p M i A).card = (residueClass p M j A).card := by
  have h1 := h.sum_stdAddChar_sub_eq_zero hl' hl hne.symm
  have h2 : ∑ a ∈ A, stdAddChar (-(a * (l - l'))) = 0 := by simpa [mul_sub] using h1
  rw [sum_stdAddChar_neg_eq_zero_iff] at h2
  have hM0 : 0 < M := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (p * M)))
  obtain ⟨t, ht⟩ := (dvd_val_iff (dvd_mul_left M p) (l - l')).2 (by rw [map_sub, hll, sub_self])
  have htp : t.Coprime p := by
    refine ((hp.coprime_iff_not_dvd.2 fun hd => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 ?_)))).symm
    refine Nat.eq_zero_of_dvd_of_lt ?_ (ZMod.val_lt (l - l'))
    rw [ht, mul_comm p]
    exact Nat.mul_dvd_mul_left M hd
  have hgcd : p * M / Nat.gcd (l - l').val (p * M) = p := by
    rw [ht, mul_comm p, Nat.gcd_mul_left, htp.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hM0]
  rw [hgcd] at h2
  exact Nat.eq_of_mul_eq_mul_left hp.pos ((card_residueClass_of_cyclotomic_dvd hp hpM h2 i).trans
    (card_residueClass_of_cyclotomic_dvd hp hpM h2 j).symm)

/-- **The first open piece for large rhythms**: the classes have equal sizes when there are more than `M` onsets. -/
theorem card_residueClass_eq_of_lt_card (hp : p.Prime) (hpM : p.Coprime M) (h : IsSpectralPair A L)
    (hlt : M < A.card) (i j : ZMod p) : (residueClass p M i A).card = (residueClass p M j A).card := by
  obtain ⟨l, hl, l', hl', hne, hll⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := L) (t := Finset.univ) (f := modB p M) (by rwa [Finset.card_univ, ZMod.card, ← h.card_eq])
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  exact card_residueClass_eq_of_modB_eq hp hpM h hl hl' hne hll i j

/-- **A range where nothing is left open.** If `|A| = p c > M` with `c ≤ p`, and the rhythms of `M` pulses with one
spectrum tile with one complement, then every class of `A` and every class of `L` are a spectral pair. -/
theorem isSpectralPair_residueClass_of_lt_card (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (hM : HasCommonComplements M) (h : IsSpectralPair A L) (hA : A.card = p * c) (hcp : c ≤ p) (hlt : M < A.card)
    (i j : ZMod p) : IsSpectralPair (residueClass p M i A) (residueClass p M j L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hA] at hlt
  have hsize : ∀ {X Y : Finset (ZMod (p * M))}, IsSpectralPair X Y → X.card = p * c → ∀ i,
      (residueClass p M i X).card = c := fun {X Y} hXY hX i => by
    have h1 := sum_card_residueClass hpM X
    simp only [card_residueClass_eq_of_lt_card hp hpM hXY (by rwa [hX, ← hA]) _ i, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul, hX] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  obtain ⟨m, hm, r, h1, h2⟩ := exists_card_residueClass_mul_of_hasCommonComplements hp hp2 hpM hM h hA hc
  refine h2.1 (fun i j => ?_) i j
  have h3 := h1 i j
  rw [hsize h hA, hsize h.symm (h.card_eq ▸ hA), show c * m + p * c * r i j = c * (m + p * r i j) by ring] at h3
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) h3
  by_contra hr
  have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hr)
  lia

/-- **The two open pieces as one statement on all the classes.** `ClassesShareSpectrum p M`, which speaks of the class
`0` of the spectrum, says that every class of a spectral rhythm and every class of its spectrum are a spectral pair:
by `exists_card_residueClass_mul`, that all the numbers `r i j` are `0`. -/
theorem classesShareSpectrum_iff_forall (hp : p.Prime) (hpM : p.Coprime M) :
    ClassesShareSpectrum p M ↔ ∀ A L : Finset (ZMod (p * M)), p ∣ A.card → IsSpectralPair A L →
      ∀ i j, IsSpectralPair (residueClass p M i A) (residueClass p M j L) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hu : (p : ZMod M) * (((p : ZMod M)⁻¹).val : ℕ) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one p hpM
  constructor
  · intro h A L hA hAL i j
    obtain ⟨h1, h2⟩ := (classesShareSpectrum_iff hp hpM).1 h
    refine isSpectralPair_iff.2 ⟨?_, fun y hy y' hy' hne => ?_⟩
    · have key (X Y : Finset (ZMod (p * M))) (hX : p ∣ X.card) (hXY : IsSpectralPair X Y) (i : ZMod p) :
          X.card = p * (residueClass p M i X).card := by
        rw [← sum_card_residueClass hpM X, Finset.sum_congr rfl fun j _ => h1 X Y hX hXY j i]
        simp [ZMod.card]
      refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
      rw [← key A L hA hAL, ← key L A (hAL.card_eq ▸ hA) hAL.symm, hAL.card_eq]
    · obtain ⟨l, hl, hlj, rfl⟩ := mem_residueClass.1 hy
      obtain ⟨l', hl', hlj', rfl⟩ := mem_residueClass.1 hy'
      -- move `l'` to `0`
      have hL' := hAL.vadd_right (-l')
      set Y : ZMod M := (((p : ZMod M)⁻¹).val : ℕ) * (modB p M l - modB p M l')
      have hpY : (p : ZMod M) * Y = modB p M l - modB p M l' := by rw [← mul_assoc, hu, one_mul]
      have h0 : (0 : ZMod M) ∈ spectrumClass p M (-l' +ᵥ L) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simpa using Finset.vadd_mem_vadd_finset (a := -l') hl'
      have hY : Y ∈ spectrumClass p M (-l' +ᵥ L) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        convert Finset.vadd_mem_vadd_finset (a := -l') hl using 1
        rw [vadd_eq_add, eq_iff_modP_modB hpM]
        constructor
        · rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, map_add, map_neg, hlj, hlj', neg_add_cancel]
        · rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, hpY, map_add, map_neg]
          ring
      have h3 := h2 A _ hA hL' i Y hY 0 h0 fun h => hne (sub_eq_zero.1 (by rw [← hpY, h, mul_zero]))
      rw [sub_zero] at h3
      rw [← hpY]
      exact sum_stdAddChar_mul_natCast_mul hpM h3
  · intro h A L hA hAL i
    have h1 := h A L hA hAL i 0
    refine isSpectralPair_iff.2 ⟨h1.card_eq.trans (card_spectrumClass hpM L).symm, fun y hy y' hy' hne => ?_⟩
    have hmem : ∀ y ∈ spectrumClass p M L, (p : ZMod M) * y ∈ residueClass p M 0 L := fun y hy =>
      mem_residueClass.2 ⟨_, (Finset.mem_filter.1 hy).2, by simp, by
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]⟩
    have h2 := (isSpectralPair_iff.1 h1).2 _ (hmem y hy) _ (hmem y' hy') fun h => hne (by
      linear_combination (((p : ZMod M)⁻¹).val : ZMod M) * h - (y - y') * hu)
    rw [← mul_sub] at h2
    have h3 := sum_mul_unit_iff (S := residueClass p M i A) hu (y - y') 0
    simp only [ite_self] at h3
    exact h3.1 h2

end Pair

/-! ### The sizes from the numbers `m` and `r i j` -/

section Sizes

variable {p M c m : ℕ} [NeZero (p * M)] {A L : Finset (ZMod (p * M))} {r : ZMod p → ZMod p → ℕ}

/-- **The size of a class** is `m` plus a row of `r`: `|A_i| = m + ∑ j, r i j`. -/
theorem card_residueClass_eq_add_sum (hp : p.Prime) (hpM : p.Coprime M) (hc : c ≠ 0) (hL : L.card = p * c)
    [NeZero p] (h : ∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j)
    (i : ZMod p) : (residueClass p M i A).card = m + ∑ j, r i j := by
  have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod p)) = _) fun j _ => h i j
  rw [← Finset.mul_sum, sum_card_residueClass hpM, hL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at h1
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hc)) ?_
  rw [mul_add, Finset.mul_sum]
  linear_combination h1

/-- If the row `i` of `r` is `0` and `A_i` is not empty, every class of `L` has `c` elements. -/
theorem card_residueClass_eq_of_row_eq_zero (hp : p.Prime) (hpM : p.Coprime M) (hc : c ≠ 0) (hL : L.card = p * c)
    (h : ∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) {i : ZMod p}
    (hi : (residueClass p M i A).Nonempty) (hr : ∀ j, r i j = 0) (j : ZMod p) : (residueClass p M j L).card = c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := card_residueClass_eq_add_sum hp hpM hc hL h i
  rw [Finset.sum_eq_zero fun j _ => hr j, add_zero] at h1
  refine Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 hi) ?_
  rw [h, hr, ← h1]
  ring

omit [NeZero (p * M)] in
/-- **Equal classes on both sides** make `r` constant: `c = m + p r i j` for all `i` and `j`. -/
theorem eq_add_mul_of_card_residueClass_eq (hc : c ≠ 0)
    (h : ∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) {i j : ZMod p}
    (hA : (residueClass p M i A).card = c) (hL : (residueClass p M j L).card = c) : c = m + p * r i j := by
  have h1 := h i j
  rw [hA, hL] at h1
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) ?_
  linear_combination h1

/-- **One choice of `m` and `r` for both orders of the sides**: `|A_i|` is `m` plus a row of `r`, `|L_j|` is `m` plus a
column. -/
theorem exists_card_residueClass_eq_add_sum [NeZero M] [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (h : IsSpectralPair A L) (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : ℕ, ∃ r : ZMod p → ZMod p → ℕ,
      (∀ i j, (residueClass p M i A).card * (residueClass p M j L).card = c * m + p * c * r i j) ∧
      (∀ i, (residueClass p M i A).card = m + ∑ j, r i j) ∧ (∀ j, (residueClass p M j L).card = m + ∑ i, r i j) ∧
      ((∀ i j, r i j = 0) ↔ ∀ i j, IsSpectralPair (residueClass p M i A) (residueClass p M j L)) := by
  obtain ⟨m, r, h1, h2, -⟩ := exists_card_residueClass_mul hp hp2 hpM h hA hc
  exact ⟨m, r, h1, card_residueClass_eq_add_sum hp hpM hc (h.card_eq ▸ hA) h1,
    card_residueClass_eq_add_sum (r := fun j i => r i j) hp hpM hc hA fun j i => by rw [mul_comm, h1], h2⟩

end Sizes

end TilingCanons
