module

public import MusicConjectures.Chords.SandpileCurveChain
public import MusicConjectures.Chords.SandpileNoteCount
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# H₂: `Q_L(N)` is `ℤ₃` plus a finite group

Row G2 of `notes/problems/sandpile-h2-lean.md`. The graph side (G1, G3, G4) compares the
sandpile groups with `Q_L(N) = N / I_L N` modulo `3^J` only, on finite rings. This file shows
that such counts give the torsion: the value at `z = 0` of an element `l n₀ + z t` of the line
`N` (`N = 𝔸` for `n₀ = 1`, `N = M` for `n₀ = v`) is a map onto `ℤ₃` with a section, and its
kernel on `Q_L(N)` is killed by a power of 3, hence finite once `Q_L(N)/3^J` is. So
`|Q_L(N)[3^j]| · 3^j = |Q_L(N)/3^j|` (`Sandpile.CurveRing.card_torsionBy_quot_mul_eq_index`).

On the way:

* `Sandpile.CurveRing.exists_sum`, `eq_zero_of_forall_three_pow`: `𝔹` is 3-adically complete
  (sums `∑ 3^i y_i` are taken coefficientwise in `ℤ₃`, `PadicInt.summable_pow_mul`) and
  separated (Krull's intersection theorem, Mathlib's `Ideal.iInf_pow_eq_bot_of_isLocalRing`;
  M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley 1969,
  Cor. 10.20 p. 110).
* `Sandpile.CurveRing.exists_eq_const_add`: `O = 𝔹/z𝔹` is `ℤ₃ ⊕ ℤ₃ ū`, first modulo 3 on the
  two branches (`exists_eq_mod_three`), then by completeness.
* `Sandpile.CurveRing.xp_sub_mem`: `(g^a h^c − 1)/z ≡ a(u − 1) + c` modulo `z`.
* `Sandpile.CurveRing.three_pow_mul_z_mem`: `3^(c + n + 1) z𝔹 ⊂ I_L N` when `3^n ℤ² ⊂ L` and
  `3^c ∈ I′_L`.

Ours (elementary), apart from the theorems cited.
-/

@[expose] public section

open PowerSeries AddCommGroup

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

theorem summable_pow_mul (c : ℕ → ℤ_[p]) : Summable fun i => (p : ℤ_[p]) ^ i * c i := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun i => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) (by
      rw [norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)))
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one _)

theorem tsum_pow_mul_eq (c : ℕ → ℤ_[p]) (J : ℕ) :
    ∑' i, (p : ℤ_[p]) ^ i * c i = ∑ i ∈ Finset.range J, (p : ℤ_[p]) ^ i * c i +
      (p : ℤ_[p]) ^ J * ∑' i, (p : ℤ_[p]) ^ i * c (i + J) := by
  rw [← (summable_pow_mul c).sum_add_tsum_nat_add J, ← (summable_pow_mul _).tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  ring

end PadicInt

namespace Sandpile

theorem BiSeries.exists_sum (y : ℕ → BiSeries) :
    ∃ S : BiSeries, ∀ J, ∃ T : BiSeries,
      S = ∑ i ∈ Finset.range J, (3 : BiSeries) ^ i * y i + (3 : BiSeries) ^ J * T := by
  have h3 (i : ℕ) (f : BiSeries) (n m : ℕ) :
      coeff m (coeff n ((3 : BiSeries) ^ i * f)) = (3 : ℤ_[3]) ^ i * coeff m (coeff n f) := by
    rw [show (3 : BiSeries) ^ i = C (C ((3 : ℤ_[3]) ^ i)) by simp [map_ofNat], coeff_C_mul, coeff_C_mul]
  refine ⟨PowerSeries.mk fun n => PowerSeries.mk fun m =>
    ∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * coeff m (coeff n (y i)), fun J => ?_⟩
  refine ⟨PowerSeries.mk fun n => PowerSeries.mk fun m =>
    ∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * coeff m (coeff n (y (i + J))), ?_⟩
  ext n m
  rw [coeff_mk, coeff_mk, PadicInt.tsum_pow_mul_eq _ J, map_add, map_add, h3, coeff_mk, coeff_mk,
    map_sum, map_sum]
  simp only [h3, Nat.cast_ofNat]



/-! ### A group that is `ℤ₃` plus a finite group -/

section Split

variable {A : Type*} [AddCommGroup A]

theorem index_nsmulSubgroup_padicInt (j : ℕ) : (nsmulSubgroup ℤ_[3] (3 ^ j)).index = 3 ^ j :=
  index_nsmulSubgroup_of_ker (3 ^ j) (PadicInt.toZModPow j) (by
    rw [PadicInt.ker_toZModPow, Nat.cast_pow, Nat.cast_ofNat])

/-- **Counts of a group that is `ℤ₃` plus a finite group**: if `ε : A → ℤ₃` has a section and a
finite kernel, `|A[3^j]| · 3^j = |A/3^j A|`. -/
theorem card_torsionBy_mul_eq_index (ε : A →+ ℤ_[3]) (σ : ℤ_[3] →+ A) (hσ : ∀ l, ε (σ l) = l)
    [Finite ε.ker] (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy A ((3 ^ j : ℕ) : ℤ)) * 3 ^ j =
      (nsmulSubgroup A (3 ^ j)).index := by
  let e : A ≃+ ε.ker × ℤ_[3] :=
    { toFun := fun x => (⟨x - σ (ε x), by simp [hσ]⟩, ε x)
      invFun := fun p => p.1 + σ p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨⟨k, hk⟩, l⟩ := p
        rw [AddMonoidHom.mem_ker] at hk
        ext <;> simp [hk, hσ]
      map_add' := fun x y => by ext <;> simp; abel }
  have ht : Nat.card (AddSubgroup.torsionBy A ((3 ^ j : ℕ) : ℤ)) =
      Nat.card (AddSubgroup.torsionBy ε.ker ((3 ^ j : ℕ) : ℤ)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, ?_⟩, ?_⟩
        invFun := fun x => ⟨x.1.1, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    · have h := (AddSubgroup.torsionBy.nsmul_iff).1 x.2
      rw [AddMonoidHom.mem_ker]
      have h' := congrArg ε h
      rw [map_nsmul, map_zero, nsmul_eq_mul] at h'
      exact (mul_eq_zero.1 h').resolve_left (by norm_num)
    · rw [AddSubgroup.torsionBy.nsmul_iff]
      exact Subtype.ext ((AddSubgroup.torsionBy.nsmul_iff).1 x.2)
    · rw [AddSubgroup.torsionBy.nsmul_iff]
      exact congrArg Subtype.val ((AddSubgroup.torsionBy.nsmul_iff).1 x.2)
  rw [ht, index_nsmulSubgroup_congr e, index_nsmulSubgroup_prod, index_nsmulSubgroup_padicInt,
    index_nsmulSubgroup_of_finite]

/-- The kernel is finite as soon as a power of 3 kills it and `A/3^E A` is finite. -/
theorem finite_ker_of_nsmul (ε : A →+ ℤ_[3]) (σ : ℤ_[3] →+ A) (hσ : ∀ l, ε (σ l) = l) (E : ℕ)
    (hE : ∀ x ∈ ε.ker, 3 ^ E • x = 0) (hA : (nsmulSubgroup A (3 ^ E)).index ≠ 0) :
    Finite ε.ker := by
  let e : A ≃+ ε.ker × ℤ_[3] :=
    { toFun := fun x => (⟨x - σ (ε x), by simp [hσ]⟩, ε x)
      invFun := fun p => p.1 + σ p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨⟨k, hk⟩, l⟩ := p
        rw [AddMonoidHom.mem_ker] at hk
        ext <;> simp [hk, hσ]
      map_add' := fun x y => by ext <;> simp; abel }
  rw [index_nsmulSubgroup_congr e, index_nsmulSubgroup_prod] at hA
  have hbot : nsmulSubgroup ε.ker (3 ^ E) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := mem_nsmulSubgroup_iff.1 hy
    exact Subtype.ext (hE x.1 x.2)
  rw [hbot, AddSubgroup.index_bot] at hA
  exact (Nat.card_ne_zero.1 (left_ne_zero_of_mul hA)).2

end Split

namespace CurveRing

open IsLocalRing

/-- The constants `ℤ₃ → 𝔹`. -/
noncomputable abbrev constHom : ℤ_[3] →+* CurveRing := mk.comp (C.comp C)

theorem constHom_apply (l : ℤ_[3]) : constHom l = mk (const l) := rfl

/-- **`𝔹` is 3-adically complete**: `∑ 3^i y_i` exists. -/
theorem exists_sum (y : ℕ → CurveRing) :
    ∃ S : CurveRing, ∀ J, ∃ T : CurveRing,
      S = ∑ i ∈ Finset.range J, 3 ^ i * y i + 3 ^ J * T := by
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (y i)
  obtain ⟨S, hS⟩ := BiSeries.exists_sum Y
  refine ⟨mk S, fun J => ?_⟩
  obtain ⟨T, hT⟩ := hS J
  refine ⟨mk T, ?_⟩
  rw [hT, map_add, map_sum]
  simp only [map_mul, map_pow, map_ofNat, hY]

/-- **`𝔹` is 3-adically separated** (Krull's intersection theorem). -/
theorem eq_zero_of_forall_three_pow {x : CurveRing} (h : ∀ J, ∃ T, x = 3 ^ J * T) : x = 0 := by
  have h3 : Ideal.span {(3 : CurveRing)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have := (isUnit_iff _).1 hu
    rw [show (3 : CurveRing) = mk 3 from (map_ofNat mk 3).symm, constantCoeff_branchU_mk] at this
    exact this (by rw [map_ofNat, map_ofNat, map_ofNat]; rfl)
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing _ h3
  rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
  intro J
  obtain ⟨T, rfl⟩ := h J
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton'.2 ⟨T, mul_comm _ _⟩

/-- Modulo 3, every element of `𝔹` is `l₁ + l₂ u` modulo `z` (read on the branches). -/
theorem exists_eq_mod_three (y : CurveRing) :
    ∃ l₁ l₂ : ℤ_[3], ∃ t w : CurveRing, y = constHom l₁ + constHom l₂ * u + z * t + 3 * w := by
  set p := branchU y
  set q := branchV y
  set c := constantCoeff p
  set l₂' : ZMod 3 := coeff 1 p + coeff 1 q
  set r : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) p
  set TV : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) q
  set TU : (ZMod 3)⟦X⟧ := -(1 - X) * (r - C l₂')
  have hp : p - C c = X * r := sub_const_eq_X_mul_shift p
  have hq : q - C c = X * TV := by
    rw [show c = constantCoeff q from constantCoeff_branchU_eq_branchV y]
    exact sub_const_eq_X_mul_shift q
  have hc : constantCoeff TU = constantCoeff TV := by
    simp [TU, TV, r, l₂']
  obtain ⟨t, htU, htV⟩ := exists_branch_eq TU TV hc
  have hred (a : ZMod 3) : red (a.val : ℤ_[3]) = a := by simp
  set l₁ : ℤ_[3] := (c.val : ℤ_[3])
  set l₂ : ℤ_[3] := (l₂'.val : ℤ_[3])
  have hU : branchU (y - (constHom l₁ + constHom l₂ * u + z * t)) = 0 := by
    rw [map_sub, map_add, map_add, map_mul, map_mul, constHom_apply, constHom_apply, branchU_const,
      branchU_const, hred, hred, branchU_u, htU]
    have hz := branchU_z_mul
    simp only [TU]
    linear_combination hp + (r - C l₂') * hz
  have hV : branchV (y - (constHom l₁ + constHom l₂ * u + z * t)) = 0 := by
    rw [map_sub, map_add, map_add, map_mul, map_mul, constHom_apply, constHom_apply, branchV_const,
      branchV_const, hred, hred, branchV_u, htV, branchV_z]
    linear_combination hq
  obtain ⟨w, hw⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff _).1 ⟨hU, hV⟩
  exact ⟨l₁, l₂, t, w, by rw [← hw]; ring⟩

theorem constHom_tsum (c : ℕ → ℤ_[3]) (J : ℕ) :
    ∃ τ : ℤ_[3], constHom (∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * c i) =
      ∑ i ∈ Finset.range J, 3 ^ i * constHom (c i) + 3 ^ J * constHom τ := by
  refine ⟨∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * c (i + J), ?_⟩
  rw [PadicInt.tsum_pow_mul_eq c J, map_add, map_sum, map_mul, map_pow]
  simp only [map_mul, map_pow, map_ofNat, Nat.cast_ofNat]

/-- **`O = 𝔹/z𝔹` is `ℤ₃ ⊕ ℤ₃ ū`**: every element of `𝔹` is `l₁ + l₂ u` modulo `z`. -/
theorem exists_eq_const_add (y : CurveRing) :
    ∃ l₁ l₂ : ℤ_[3], ∃ t : CurveRing, y = constHom l₁ + constHom l₂ * u + z * t := by
  choose a b t w hdec using exists_eq_mod_three
  set s : ℕ → CurveRing := fun i => w^[i] y
  have hs (i : ℕ) : s (i + 1) = w (s i) := Function.iterate_succ_apply' w i y
  have hinv (J : ℕ) : y = ∑ i ∈ Finset.range J, 3 ^ i * constHom (a (s i)) +
      (∑ i ∈ Finset.range J, 3 ^ i * constHom (b (s i))) * u +
      z * ∑ i ∈ Finset.range J, 3 ^ i * t (s i) + 3 ^ J * s J := by
    induction J with
    | zero => simp [s]
    | succ J ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hs, ih]
      conv_lhs => rw [hdec (s J)]
      ring
  obtain ⟨T, hT⟩ := exists_sum fun i => t (s i)
  refine ⟨∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * a (s i), ∑' i, ((3 : ℕ) : ℤ_[3]) ^ i * b (s i), T, ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_three_pow
  intro J
  obtain ⟨τ₁, h₁⟩ := constHom_tsum (fun i => a (s i)) J
  obtain ⟨τ₂, h₂⟩ := constHom_tsum (fun i => b (s i)) J
  obtain ⟨T', hT'⟩ := hT J
  refine ⟨s J - constHom τ₁ - constHom τ₂ * u - z * T', ?_⟩
  rw [h₁, h₂, hT']
  conv_lhs => rw [hinv J]
  ring


/-! ### The values modulo `z` -/

theorem xp_one_zero : xp (1, 0) = u - 1 :=
  xp_eq_of_z_mul (by simp [gpow, g_eq])

theorem xp_zero_one : xp (0, 1) = 1 :=
  xp_eq_of_z_mul (by simp [gpow, z])

/-- `x̄p (a, c) = a (ū − 1) + c`. -/
theorem xp_sub_mem (φ : ℤ × ℤ) :
    xp φ - ((φ.1 : CurveRing) * (u - 1) + φ.2) ∈ Ideal.span {z} := by
  let q := Ideal.Quotient.mk (Ideal.span {z})
  let ψ : ℤ × ℤ →+ CurveRing ⧸ Ideal.span {z} :=
    { toFun := fun φ => q (xp φ)
      map_zero' := by simp [xp_zero]
      map_add' := fun φ ψ => by
        rw [xp_add, map_add, map_add, mul_assoc, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self z)]
        simp only [add_eq_left]
        exact zero_mul (q (xp φ) * q (xp ψ)) }
  have hφ : φ = φ.1 • ((1 : ℤ), (0 : ℤ)) + φ.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change ψ φ = _
  have hψ : ψ φ = ψ (φ.1 • ((1 : ℤ), (0 : ℤ)) + φ.2 • ((0 : ℤ), (1 : ℤ))) := by rw [← hφ]
  rw [hψ, map_add, map_zsmul, map_zsmul]
  simp only [ψ, xp_one_zero, xp_zero_one, q, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub,
    map_one, map_add, map_mul, map_intCast]
  have key (n : ℤ) (x : CurveRing ⧸ Ideal.span {z}) : n • x = (n : CurveRing ⧸ Ideal.span {z}) * x :=
    zsmul_eq_mul x n
  rw [key, key]
  exact congrArg _ (mul_one (φ.2 : CurveRing ⧸ Ideal.span {z}))

/-! ### The value at `z = 0` -/

theorem constHom_mul_mem_span_z {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) {l : ℤ_[3]}
    (h : constHom l * n₀ ∈ Ideal.span {z}) : l = 0 := by
  by_contra hl
  have hP := isPrime_span_z
  have hl' := PadicInt.unitCoeff_spec hl
  rw [hl', map_mul, map_pow, mul_assoc] at h
  rcases hP.mem_or_mem h with h | h
  · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((Units.isUnit _).map constHom))
  rcases hP.mem_or_mem h with h | h
  · exact three_notMem_span_z (by simpa [map_ofNat] using hP.mem_of_pow_mem _ h)
  · rcases hn₀ with rfl | rfl
    · exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · exact v_notMem_span_z h

theorem existsUnique_value {n₀ b : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) (hb : b ∈ lineSub n₀) :
    ∃! l : ℤ_[3], b - constHom l * n₀ ∈ Ideal.span {z} := by
  obtain ⟨l, hl⟩ := mem_lineSub.1 hb
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have := constHom_mul_mem_span_z hn₀ (l := l' - l) (by
    convert (Ideal.span {z}).sub_mem hl hl' using 1; simp only [map_sub, constHom_apply]; ring)
  exact (sub_eq_zero.1 this)


/-! ### The value at `z = 0`, on the lines and on `Q_L` -/

section Value

variable {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v)

theorem levelSub_le_span (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) :
    levelSub n₀ L ≤ (Ideal.span {z}).toAddSubgroup := by
  rw [levelSub, AddSubgroup.closure_le]
  rintro _ ⟨e, -, a, -, rfl⟩
  rw [← z_mul_xp]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z))

/-- The value at `z = 0` of an element `l n₀ + z t` of the line: `l`. -/
noncomputable def value : lineSub n₀ →+ ℤ_[3] where
  toFun b := (existsUnique_value hn₀ b.2).exists.choose
  map_zero' := (existsUnique_value hn₀ (lineSub n₀).zero_mem).unique
    (existsUnique_value hn₀ (lineSub n₀).zero_mem).exists.choose_spec (by simp)
  map_add' b b' := (existsUnique_value hn₀ (b + b').2).unique
    (existsUnique_value hn₀ (b + b').2).exists.choose_spec (by
      have := (Ideal.span {z}).add_mem (existsUnique_value hn₀ b.2).exists.choose_spec
        (existsUnique_value hn₀ b'.2).exists.choose_spec
      convert this using 1
      simp only [AddSubgroup.coe_add, map_add]
      ring)

theorem value_spec (b : lineSub n₀) : (b : CurveRing) - constHom (value hn₀ b) * n₀ ∈ Ideal.span {z} :=
  (existsUnique_value hn₀ b.2).exists.choose_spec

theorem value_eq {b : lineSub n₀} {l : ℤ_[3]} (h : (b : CurveRing) - constHom l * n₀ ∈ Ideal.span {z}) :
    value hn₀ b = l :=
  (existsUnique_value hn₀ b.2).unique (value_spec hn₀ b) h

/-- `l ↦ l n₀`. -/
noncomputable def lineConst (n₀ : CurveRing) : ℤ_[3] →+ lineSub n₀ where
  toFun l := ⟨constHom l * n₀, mem_lineSub.2 ⟨l, by simp [constHom_apply]⟩⟩
  map_zero' := by ext; simp
  map_add' l l' := by ext; simp [add_mul]

theorem value_lineConst (l : ℤ_[3]) : value hn₀ (lineConst n₀ l) = l :=
  value_eq hn₀ (by simp [lineConst])

/-- The value at `z = 0` on `Q_L(N)`. -/
noncomputable def valueQ (L : AddSubgroup (ℤ × ℤ)) : Quot n₀ L →+ ℤ_[3] :=
  QuotientAddGroup.lift _ (value hn₀) (by
    intro b hb
    rw [AddMonoidHom.mem_ker]
    refine value_eq hn₀ ?_
    simpa using levelSub_le_span n₀ L (AddSubgroup.mem_addSubgroupOf.1 hb))

/-- The section `l ↦ [l n₀]`. -/
noncomputable def constQ (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) : ℤ_[3] →+ Quot n₀ L :=
  (QuotientAddGroup.mk' _).comp (lineConst n₀)

theorem valueQ_constQ (L : AddSubgroup (ℤ × ℤ)) (l : ℤ_[3]) :
    valueQ hn₀ L (constQ n₀ L l) = l :=
  value_lineConst hn₀ l

end Value


/-! ### `3^E` kills the kernel of the value -/

section Exponent

variable {n₀ : CurveRing} {L : AddSubgroup (ℤ × ℤ)}

/-- The elements `w` with `3^c z w ∈ I_L N`. -/
noncomputable def killSub (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) (c : ℕ) :
    AddSubgroup CurveRing where
  carrier := {w | (3 : CurveRing) ^ c * (z * w) ∈ levelSub n₀ L}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mul_add] at ha hb ⊢
    exact (levelSub n₀ L).add_mem ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have : (3 : CurveRing) ^ c * (z * -a) = -((3 : CurveRing) ^ c * (z * a)) := by ring
    rw [this]
    exact (levelSub n₀ L).neg_mem ha

theorem z_mul_mem_killSub {c : ℕ} (hc : (3 : CurveRing) ^ c ∈ idealOf L) (t : CurveRing) :
    z * t ∈ killSub n₀ L c := by
  change (3 : CurveRing) ^ c * (z * (z * t)) ∈ levelSub n₀ L
  suffices H : ∀ r ∈ idealOf L, ∀ t, r * (z * (z * t)) ∈ levelSub n₀ L from H _ hc t
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    intro t
    refine AddSubgroup.subset_closure ⟨e, he, z * t, z_mul_mem_lineSub n₀ t, ?_⟩
    rw [← z_mul_xp]; ring
  | zero => intro t; simp
  | add x y _ _ hx hy => intro t; rw [add_mul]; exact (levelSub n₀ L).add_mem (hx t) (hy t)
  | smul a x _ hx =>
    intro t
    have := hx (a * t)
    rw [smul_eq_mul]
    convert this using 1; ring

theorem mem_killSub_of_sub_mem {c : ℕ} (hc : (3 : CurveRing) ^ c ∈ idealOf L) {w w' : CurveRing}
    (h : w - w' ∈ Ideal.span {z}) (hw' : w' ∈ killSub n₀ L c) : w ∈ killSub n₀ L c := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h
  have := (killSub n₀ L c).add_mem hw' (z_mul_mem_killSub hc t)
  convert this using 1
  rw [mul_comm z t, ht]; ring

theorem xp_mul_mem_killSub (c : ℕ) {e : ℤ × ℤ} (he : e ∈ L) (l : ℤ_[3]) :
    xp e * (constHom l * n₀) ∈ killSub n₀ L c := by
  change (3 : CurveRing) ^ c * (z * (xp e * (constHom l * n₀))) ∈ levelSub n₀ L
  refine AddSubgroup.subset_closure ⟨e, he, constHom (3 ^ c * l) * n₀,
    mem_lineSub.2 ⟨3 ^ c * l, by simp [constHom_apply]⟩, ?_⟩
  rw [← z_mul_xp, map_mul, map_pow, map_ofNat]; ring

/-- **`3^(c + n + 1) z𝔹 ⊂ I_L N`** when `3^n ℤ² ⊂ L` and `3^c ∈ I′_L`. -/
theorem three_pow_mul_z_mem (hn₀ : n₀ = 1 ∨ n₀ = v) {n c : ℕ}
    (hL : ∀ x : ℤ × ℤ, 3 ^ n • x ∈ L) (hc : (3 : CurveRing) ^ c ∈ idealOf L) (y : CurveRing) :
    3 ^ c * (z * (3 ^ (n + 1) * y)) ∈ levelSub n₀ L := by
  change 3 ^ (n + 1) * y ∈ killSub n₀ L c
  obtain ⟨l₁, l₂, t, rfl⟩ := exists_eq_const_add y
  have h1 : ((3 ^ n : ℤ), (0 : ℤ)) ∈ L := by simpa using hL (1, 0)
  have h2 : ((0 : ℤ), (3 ^ n : ℤ)) ∈ L := by simpa using hL (0, 1)
  have hX : Ideal.Quotient.mk (Ideal.span {z}) (xp (0, 3 ^ n)) = 3 ^ n := by
    have := xp_sub_mem ((0 : ℤ), (3 ^ n : ℤ))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at this
    rw [this]; simp [map_ofNat]
  have hY : Ideal.Quotient.mk (Ideal.span {z}) (xp (3 ^ n, 0)) =
      3 ^ n * (Ideal.Quotient.mk (Ideal.span {z}) u - 1) := by
    have := xp_sub_mem ((3 ^ n : ℤ), (0 : ℤ))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at this
    rw [this]; simp [map_ofNat]
  have hz (x : CurveRing) : Ideal.Quotient.mk (Ideal.span {z}) (z * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z))
  have hK := fun l l' => (killSub n₀ L c).add_mem (xp_mul_mem_killSub (n₀ := n₀) c h2 l)
    (xp_mul_mem_killSub (n₀ := n₀) c h1 l')
  rcases hn₀ with rfl | rfl
  · refine mem_killSub_of_sub_mem hc ?_ (hK (3 * (l₁ + l₂)) (3 * l₂))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, hX, hY, hz]
    ring
  · have hV : Ideal.Quotient.mk (Ideal.span {z}) v = 6 - 2 * Ideal.Quotient.mk (Ideal.span {z}) u := by
      have := congrArg (Ideal.Quotient.mk (Ideal.span {z})) z_mul_one_sub_u
      rw [hz] at this
      simp only [map_add, map_sub, map_mul, map_ofNat] at this
      linear_combination -this
    have hU : Ideal.Quotient.mk (Ideal.span {z}) u ^ 2 =
        3 * Ideal.Quotient.mk (Ideal.span {z}) u - 3 := by
      have := u_sq_sub_mem
      rw [← Ideal.Quotient.eq_zero_iff_mem] at this
      simp only [map_sub, map_pow, map_mul, map_ofNat] at this
      linear_combination this
    have hH : Ideal.Quotient.mk (Ideal.span {z}) (constHom half) * 2 = 1 := by
      have := congrArg (Ideal.Quotient.mk (Ideal.span {z})) mk_const_half_mul_two
      simpa [map_ofNat, constHom_apply] using this
    refine mem_killSub_of_sub_mem hc ?_ (hK (half * l₁) (half * l₁ + 3 * half * l₂))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, hX, hY, hz, hV]
    linear_combination (-(3 * 3 ^ n * Ideal.Quotient.mk (Ideal.span {z}) (constHom l₁) +
      3 * 3 ^ n * Ideal.Quotient.mk (Ideal.span {z}) (constHom l₂) *
        Ideal.Quotient.mk (Ideal.span {z}) u)) * hH +
      (2 * Ideal.Quotient.mk (Ideal.span {z}) (constHom l₁) *
        Ideal.Quotient.mk (Ideal.span {z}) (constHom half) * 3 ^ n +
       6 * Ideal.Quotient.mk (Ideal.span {z}) (constHom half) *
        Ideal.Quotient.mk (Ideal.span {z}) (constHom l₂) * 3 ^ n) * hU


/-! ### `Q_L(N)` is `ℤ₃` plus a finite group -/

theorem mem_level_two_mul {k : ℕ} {x : ℤ × ℤ} (hx : x ∈ level (2 * k)) : ∃ y, x = 3 ^ k • y := by
  obtain ⟨e, rfl⟩ := mem_level_iff.1 hx
  induction k generalizing e with
  | zero => exact ⟨e, by simp [mulPiPow]⟩
  | succ k ih =>
    have h2 : mulPi (mulPi e) = 3 • (e.1 + e.2, -e.1) := by
      ext <;> simp <;> ring
    obtain ⟨y, hy⟩ := ih (mem_level_iff.2 ⟨_, rfl⟩) (e := (e.1 + e.2, -e.1))
    refine ⟨y, ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, mulPiPow_succ_apply, mulPiPow_succ_apply, h2,
      map_nsmul, hy, smul_smul, pow_succ, mul_comm]

theorem three_mem_maximalIdeal : (3 : CurveRing) ∈ IsLocalRing.maximalIdeal CurveRing := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff,
    show (3 : CurveRing) = mk 3 from (map_ofNat mk 3).symm, constantCoeff_branchU_mk]
  rw [map_ofNat, map_ofNat, map_ofNat]
  exact fun h => h rfl

theorem exists_three_pow_mem_idealOf {n : ℕ} (hL : ∀ x : ℤ × ℤ, 3 ^ n • x ∈ L) :
    ∃ c, (3 : CurveRing) ^ c ∈ idealOf L := by
  have hle : level (2 * (n + 1)) ≤ L := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_level_two_mul hx
    rw [pow_succ, mul_smul]
    exact hL _
  have := le_radical_idealOf_level (2 * (n + 1)) (by omega) three_mem_maximalIdeal
  obtain ⟨c, hc⟩ := this
  exact ⟨c, Ideal.span_mono (Set.image_mono hle) hc⟩

/-- **`Q_L(N)` is `ℤ₃` plus a finite group, so its counts are read modulo `3^j`**: when
`3^n ℤ² ⊂ L` and every `Q_L(N)/3^J Q_L(N)` is finite, `|Q_L(N)[3^j]| · 3^j = |Q_L(N)/3^j|`. -/
theorem card_torsionBy_quot_mul_eq_index (hn₀ : n₀ = 1 ∨ n₀ = v) {n : ℕ}
    (hL : ∀ x : ℤ × ℤ, 3 ^ n • x ∈ L)
    (hfin : ∀ J, (nsmulSubgroup (Quot n₀ L) (3 ^ J)).index ≠ 0) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot n₀ L) ((3 ^ j : ℕ) : ℤ)) * 3 ^ j =
      (nsmulSubgroup (Quot n₀ L) (3 ^ j)).index := by
  obtain ⟨c, hc⟩ := exists_three_pow_mem_idealOf hL
  have hE : ∀ x ∈ (valueQ hn₀ L).ker, 3 ^ (c + (n + 1)) • x = 0 := by
    intro x hx
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [AddMonoidHom.mem_ker] at hx
    change value hn₀ b = 0 at hx
    have hb := value_spec hn₀ b
    rw [hx, map_zero, zero_mul, sub_zero] at hb
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hb
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul, nsmul_eq_mul, ← ha]
    have := three_pow_mul_z_mem hn₀ hL hc a
    convert this using 1
    push_cast; ring
  have := finite_ker_of_nsmul (valueQ hn₀ L) (constQ n₀ L) (valueQ_constQ hn₀ L) _ hE (hfin _)
  exact card_torsionBy_mul_eq_index _ _ (valueQ_constQ hn₀ L) j

end Exponent

end CurveRing

end Sandpile
