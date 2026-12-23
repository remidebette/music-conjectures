module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# H₂: the ring `𝔹 = ℤ₃⟦u, v⟧/(uv − 6)` and its two branches modulo 3

The proof of H₂ (`notes/problems/sandpile-h2-torus.md`, §1–§2) works in the ring
`𝔹 = ℤ₃⟦u, v⟧/(uv − 6)`, where the notes' curve becomes rational (`sandpile-tonnetz.md`, §6,
"The curve is rational"). Here `ℤ₃⟦u, v⟧` is built as Mathlib's power series in `v` over the
power series in `u`, `(PowerSeries (PowerSeries ℤ_[3]))`, so that setting `v = 0` is
`PowerSeries.constantCoeff` and setting `u = 0` is `PowerSeries.map` of it.

* `Sandpile.CurveRing` (`𝔹`), with `Sandpile.CurveRing.u`, `.v` and `u v = 6`;
  `IsLocalRing` and `IsNoetherianRing`.
* `Sandpile.CurveRing.isUnit_iff`, `Sandpile.CurveRing.maximalIdeal_eq`: `𝔹` is local with
  maximal ideal `(u, v)`, and `3 = u v / 2` (`Sandpile.CurveRing.three_eq`).
* `Sandpile.CurveRing.branchU`, `.branchV : 𝔹 →+* (ZMod 3)⟦X⟧`: modulo 3, the branch `v = 0`
  (a series in `u`) and the branch `u = 0` (a series in `v`).
* `Sandpile.CurveRing.branchU_eq_zero_and_branchV_eq_zero_iff`: an element vanishes on both
  branches exactly when it is a multiple of 3. So `𝔹/3` embeds in `F₃⟦u⟧ × F₃⟦v⟧`;
  `Sandpile.CurveRing.exists_branch_eq` gives the image, the pairs with equal constant terms:
  torus §2, "a function is a pair of power series … with the same constant term".

Ours (elementary). Mathlib's pieces: `PowerSeries`, `PadicInt.toZMod` and its kernel
`PadicInt.ker_toZMod`, `PadicInt.maximalIdeal_eq_span_p`, the local and Noetherian instances
of power series rings.
-/

@[expose] public section

open PowerSeries

namespace Sandpile

/-- `ℤ₃⟦u, v⟧`, as series in `v` whose coefficients are series in `u`. -/
abbrev BiSeries : Type := PowerSeries (PowerSeries ℤ_[3])

/-- `u` in `ℤ₃⟦u, v⟧`. -/
noncomputable abbrev BiSeries.u : BiSeries := C (X : PowerSeries ℤ_[3])

/-- `v` in `ℤ₃⟦u, v⟧`. -/
noncomputable abbrev BiSeries.v : BiSeries := X

/-- **The ring `𝔹 = ℤ₃⟦u, v⟧/(uv − 6)`** of `notes/problems/sandpile-h2-torus.md`. -/
abbrev CurveRing : Type := BiSeries ⧸ Ideal.span {BiSeries.u * BiSeries.v - 6}

namespace CurveRing

/-- The quotient map `ℤ₃⟦u, v⟧ → 𝔹`. -/
noncomputable abbrev mk : BiSeries →+* CurveRing := Ideal.Quotient.mk _

/-- `u ∈ 𝔹`. -/
noncomputable abbrev u : CurveRing := mk BiSeries.u

/-- `v ∈ 𝔹`. -/
noncomputable abbrev v : CurveRing := mk BiSeries.v

theorem u_mul_v : u * v = 6 := by
  rw [← map_mul, ← map_ofNat mk 6, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Reduction of the coefficients modulo 3. -/
noncomputable abbrev red : ℤ_[3] →+* ZMod 3 := PadicInt.toZMod

/-- The branch `v = 0`, modulo 3, on `ℤ₃⟦u, v⟧`. -/
noncomputable def BiSeries.branchU : BiSeries →+* (ZMod 3)⟦X⟧ :=
  (map red).comp constantCoeff

/-- The branch `u = 0`, modulo 3, on `ℤ₃⟦u, v⟧`. -/
noncomputable def BiSeries.branchV : BiSeries →+* (ZMod 3)⟦X⟧ :=
  map (red.comp constantCoeff)

@[simp] theorem six_eq_zero : (6 : (ZMod 3)⟦X⟧) = 0 := by
  rw [← map_ofNat (C (R := ZMod 3)) 6, show (6 : ZMod 3) = 0 by decide, map_zero]

@[simp] theorem three_eq_zero : (3 : (ZMod 3)⟦X⟧) = 0 := by
  rw [← map_ofNat (C (R := ZMod 3)) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

theorem BiSeries.branchU_gen : BiSeries.branchU (BiSeries.u * BiSeries.v - 6) = 0 := by
  simp [BiSeries.branchU, map_ofNat]

theorem BiSeries.branchV_gen : BiSeries.branchV (BiSeries.u * BiSeries.v - 6) = 0 := by
  simp [BiSeries.branchV, map_ofNat]

/-- **The branch `v = 0`** of `𝔹` modulo 3: a power series in `u` over `F₃`. -/
noncomputable def branchU : CurveRing →+* (ZMod 3)⟦X⟧ :=
  Ideal.Quotient.lift _ BiSeries.branchU fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, BiSeries.branchU_gen, mul_zero]

/-- **The branch `u = 0`** of `𝔹` modulo 3: a power series in `v` over `F₃`. -/
noncomputable def branchV : CurveRing →+* (ZMod 3)⟦X⟧ :=
  Ideal.Quotient.lift _ BiSeries.branchV fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, BiSeries.branchV_gen, mul_zero]

@[simp] theorem branchU_mk (f : BiSeries) : branchU (mk f) = BiSeries.branchU f := rfl

@[simp] theorem branchV_mk (f : BiSeries) : branchV (mk f) = BiSeries.branchV f := rfl

@[simp] theorem branchU_u : branchU u = X := by simp [BiSeries.branchU]

@[simp] theorem branchU_v : branchU v = 0 := by simp [BiSeries.branchU]

@[simp] theorem branchV_u : branchV u = 0 := by simp [BiSeries.branchV]

@[simp] theorem branchV_v : branchV v = X := by simp [BiSeries.branchV]

/-- An element of `ℤ₃` that vanishes modulo 3 is a multiple of 3. -/
theorem exists_eq_three_mul {x : ℤ_[3]} (hx : red x = 0) : ∃ y, x = 3 * y := by
  have : x ∈ Ideal.span {((3 : ℕ) : ℤ_[3])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨y, by rw [← hy]; push_cast; ring⟩

/-- A series over `ℤ₃` that vanishes modulo 3 is 3 times a series. -/
theorem exists_eq_three_mul_series {φ : PowerSeries ℤ_[3]} (hφ : map red φ = 0) :
    ∃ ψ, φ = 3 * ψ := by
  have h (n : ℕ) : ∃ y, coeff n φ = 3 * y :=
    exists_eq_three_mul (by rw [← coeff_map, hφ, map_zero])
  refine ⟨PowerSeries.mk fun n => (h n).choose, ?_⟩
  refine PowerSeries.ext fun n => ?_
  rw [show (3 : PowerSeries ℤ_[3]) = C 3 from (map_ofNat C 3).symm, coeff_C_mul, coeff_mk]
  exact (h n).choose_spec

/-- **Multiples of 3 are what both branches kill.** -/
theorem branchU_eq_zero_and_branchV_eq_zero_iff (f : CurveRing) :
    branchU f = 0 ∧ branchV f = 0 ↔ ∃ g, f = 3 * g := by
  constructor
  · rintro ⟨hU, hV⟩
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
    rw [branchU_mk, BiSeries.branchU, RingHom.comp_apply] at hU
    rw [branchV_mk] at hV
    -- `F = F₀(u) + v (G₀ + u T)`, with `G₀` constant in `u`.
    set F' : BiSeries := PowerSeries.mk fun p => coeff (p + 1) F
    set G₀ : BiSeries := PowerSeries.mk fun k => C (constantCoeff (coeff k F'))
    set T : BiSeries := PowerSeries.mk fun k => PowerSeries.mk fun p => coeff (p + 1) (coeff k F')
    have hF' : F' = G₀ + BiSeries.u * T := by
      refine PowerSeries.ext fun k => ?_
      simp only [G₀, T, BiSeries.u, map_add, coeff_mk, coeff_C_mul]
      exact (eq_X_mul_shift_add_const (coeff k F')).trans (add_comm _ _)
    have hF : F = C (constantCoeff F) + BiSeries.v * (G₀ + BiSeries.u * T) := by
      rw [← hF', add_comm, BiSeries.v]; exact eq_X_mul_shift_add_const F
    -- `F₀ ≡ 0` and `G₀ ≡ 0` modulo 3.
    obtain ⟨a, ha⟩ := exists_eq_three_mul_series hU
    have hG (k : ℕ) : ∃ y, constantCoeff (coeff k F') = 3 * y := by
      apply exists_eq_three_mul
      have := congrArg (coeff (k + 1)) hV
      simpa [BiSeries.branchV, F', coeff_map] using this
    set b : BiSeries := PowerSeries.mk fun k => C (hG k).choose
    have hb : G₀ = 3 * b := by
      refine PowerSeries.ext fun k => ?_
      rw [show (3 : BiSeries) = C 3 from (map_ofNat C 3).symm, coeff_C_mul]
      simp only [G₀, b, coeff_mk]
      exact (congrArg C (hG k).choose_spec).trans (by rw [map_mul, map_ofNat])
    refine ⟨mk (C a) + v * mk b + 2 * mk T, ?_⟩
    rw [hF, ha, hb]
    simp only [map_add, map_mul, map_ofNat]
    have huv := u_mul_v
    change mk BiSeries.u * mk BiSeries.v = 6 at huv
    linear_combination (mk T) * huv
  · rintro ⟨g, rfl⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [← map_ofNat mk 3, ← map_mul]
    refine ⟨?_, ?_⟩
    · rw [branchU_mk]; simp [BiSeries.branchU, map_ofNat]
    · rw [branchV_mk]; simp [BiSeries.branchV, map_ofNat]

/-- **The image of `𝔹/3`**: every pair of series over `F₃` with equal constant terms is the
pair of branches of an element of `𝔹`. -/
theorem exists_branch_eq (p q : (ZMod 3)⟦X⟧) (h : constantCoeff p = constantCoeff q) :
    ∃ f : CurveRing, branchU f = p ∧ branchV f = q := by
  have hs (r : (ZMod 3)⟦X⟧) : ∃ R : PowerSeries ℤ_[3], map red R = r := by
    refine ⟨PowerSeries.mk fun n => ((coeff n r).val : ℤ_[3]), ?_⟩
    refine PowerSeries.ext fun n => ?_
    rw [coeff_map, coeff_mk, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨P, hP⟩ := hs p
  obtain ⟨Q, hQ⟩ := hs (PowerSeries.mk fun k => coeff (k + 1) q)
  refine ⟨mk (C P + BiSeries.v * map C Q), ?_, ?_⟩
  · simp [BiSeries.branchU, hP]
  · rw [branchV_mk]
    refine PowerSeries.ext fun n => ?_
    rcases n with _ | n
    · have := congrArg (coeff 0) hP
      simp only [coeff_map, coeff_zero_eq_constantCoeff_apply] at this
      simp [BiSeries.branchV, this, h]
    · have := congrArg (coeff n) hQ
      simp only [coeff_map, coeff_mk] at this
      simp [BiSeries.branchV, coeff_map, coeff_succ_X_mul, this]

instance : IsLocalRing CurveRing := by
  have : Nontrivial CurveRing := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg branchU h
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  exact IsLocalRing.of_surjective' mk Ideal.Quotient.mk_surjective

theorem constantCoeff_branchU_mk (F : BiSeries) :
    constantCoeff (branchU (mk F)) = red (constantCoeff (constantCoeff F)) := by
  rw [branchU_mk, BiSeries.branchU, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- **Units of `𝔹`**: those whose value at `u = v = 0` is not divisible by 3. -/
theorem isUnit_iff (f : CurveRing) : IsUnit f ↔ constantCoeff (branchU f) ≠ 0 := by
  constructor
  · intro hf
    have := (hf.map branchU).map (constantCoeff (R := ZMod 3))
    exact this.ne_zero
  · intro hf
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
    have h0 : red (constantCoeff (constantCoeff F)) ≠ 0 := by
      rwa [constantCoeff_branchU_mk] at hf
    have h1 : IsUnit (constantCoeff (constantCoeff F)) := by
      by_contra h
      have : constantCoeff (constantCoeff F) ∈ IsLocalRing.maximalIdeal ℤ_[3] := h
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at this
      exact h0 this
    exact (isUnit_iff_constantCoeff.2 (isUnit_iff_constantCoeff.2 h1)).map _

/-- `2` is a unit of `𝔹`. -/
theorem isUnit_two' : IsUnit (2 : CurveRing) := by
  rw [isUnit_iff, ← map_ofNat mk 2, constantCoeff_branchU_mk, map_ofNat, map_ofNat, map_ofNat]
  decide

/-- `3 = u v / 2` in `𝔹`. -/
theorem three_eq : (3 : CurveRing) = u * (v * isUnit_two'.unit⁻¹.1) := by
  rw [← mul_assoc, u_mul_v, show (6 : CurveRing) = 3 * 2 by norm_num, mul_assoc,
    IsUnit.mul_val_inv, mul_one]

/-- **The maximal ideal of `𝔹` is `(u, v)`**; in particular `3 ∈ (u, v)`. -/
theorem maximalIdeal_eq : IsLocalRing.maximalIdeal CurveRing = Ideal.span {u, v} := by
  apply le_antisymm
  · intro f hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_not] at hf
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
    have h0 : red (constantCoeff (constantCoeff F)) = 0 := by
      rwa [constantCoeff_branchU_mk] at hf
    obtain ⟨y, hy⟩ := exists_eq_three_mul h0
    -- `F = c + u A + v B` with `c = 3 y`.
    set A : PowerSeries ℤ_[3] := PowerSeries.mk fun p => coeff (p + 1) (constantCoeff F)
    set B : BiSeries := PowerSeries.mk fun p => coeff (p + 1) F
    have hF : F = C (C (constantCoeff (constantCoeff F))) + BiSeries.u * C A + BiSeries.v * B := by
      conv_lhs => rw [eq_X_mul_shift_add_const F, eq_X_mul_shift_add_const (constantCoeff F)]
      rw [map_add, map_mul]; ring
    rw [hF, hy, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat C 3,
      map_ofNat C 3, map_ofNat mk 3, three_eq]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (s := ({u, v} : Set CurveRing))
        (Set.mem_insert_of_mem _ (Set.mem_singleton v)))
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, branchU_u]
      simp
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, branchU_v]
      simp

instance : IsNoetherianRing CurveRing := inferInstance

end CurveRing

end Sandpile
