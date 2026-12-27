module

public import KnownResults.GroupTheory.SpecificGroups.PSLTwoAutomorphisms
public import KnownResults.LinearAlgebra.Matrix.ProjectiveOrderTwo
public import MusicConjectures.Chords.BCIIndexBound
public import MusicConjectures.Chords.BCISporadic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.Basic
public import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy

/-!
# The statement on one simple group: `PSL(2, q)`

`BCISporadic` leaves the simple groups of Lie type. Here the statement `SimplePrimeOnce T n` is
proved for `T = PSL(2, q)`, for every `q` and with no hypothesis (`simplePrimeOnce_pslTwo`), and so
for the groups `A₁(q)` of the classification (`simplePrimeOnce_lie_A_one`).

*Proof.* Let `q = p ^ f`, and let `G` be 2-transitive on `n` points, with a full cycle `c` and `T`
as normal subgroup with trivial centraliser. So `G` is a group of automorphisms of `T`. Each one is
the product of the conjugation by a matrix `g` and of an automorphism `σ` of the field
(`exists_eq_conjGL_mul_mapAut`), and the order of `G` divides `q (q ^ 2 - 1) f`.

* *Many points* (`card_squares_lt`). The upper transvections form a group `E` with `q` elements. The
  diagonal matrices permute its characters, as the products by the nonzero squares. As the number of
  points is at least the number of characters of `E` trivial on some stabiliser, `n` is larger than
  the number of nonzero squares: `n ≥ (q + 1) / 2`, and `n ≥ q` for `q` even.
* *Few points* (`exists_pow_eq_one`). Let `e` be the order of `σ` for the automorphism `c`, and
  `q = k ^ e`. Then `c ^ e` is the conjugation by a matrix `B` with `g σ(B) g⁻¹ = B`, so the trace
  and the determinant of `B` are in the field with `k` elements, and one of the first `k + 1` powers
  of `B` is a scalar matrix. So `n ≤ e (k + 1)`.
* For `e ≥ 2` this leaves `q` = 4, 8 and 9 (`arith_mapAut`): only `n = 6` is a number of the
  conjecture. For `q = 4`, 9 does not divide the order 120 of the group of automorphisms. For
  `q = 9`, `G` has at least 360 elements, and contains the even permutations.
* For `e = 1`, `n` divides `q + 1`, `q - 1` or `p` (`arith_conjGL`). If `n` divides `q + 1`, it is
  `q + 1` or half of it. A prime `r` for which `p` has order `2 f` divides `q + 1`, and none of `q`,
  `q - 1`, `f`; so `r` divides `n`, and `r ^ 2` does not divide the order of `G`. The two exceptions
  of the theorem of Bang and Zsigmondy give `n` a power of 2, or `n = 9`. If `n = q - 1`, then
  `n (n - 1)` divides `q (q ^ 2 - 1) f`, so `q - 2` divides `3 f`: this is too large.

The exact bound is `n ≥ q + 1`, but for `q` = 5, 7, 9 and 11; the weaker one above is enough. The
result is a part of the list of G. A. Jones, *Primitive permutation
groups containing a cycle*, Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Matrix Matrix.ProjectiveSpecialLinearGroup Equiv.Perm
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-! ### Orders of the automorphisms -/

theorem conjGL_eq_one_of_eq_smul {B : GL (Fin 2) F} {l : F} (h : B.val = l • 1) : conjGL B = 1 := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact B.isUnit.ne_zero (by rw [h, zero_smul])
  have : B = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 l hl) := by
    ext i j
    rw [h]
    fin_cases i <;> fin_cases j <;> simp
  rw [this, conjGL_scalar]

/-- The power of an automorphism whose exponent is the order of its action on the field. -/
theorem exists_pow_orderOf_eq (g : GL (Fin 2) F) (σ : F ≃+* F) :
    ∃ B : GL (Fin 2) F, (conjGL g * mapAut σ) ^ orderOf σ = conjGL B ∧
      g * GeneralLinearGroup.map σ.toRingHom B * g⁻¹ = B := by
  have key : ∀ m : ℕ, ∃ B : GL (Fin 2) F, (conjGL g * mapAut σ) ^ m = conjGL B * mapAut (σ ^ m) ∧
      g * GeneralLinearGroup.map σ.toRingHom B =
        B * GeneralLinearGroup.map (σ ^ m).toRingHom g := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp, by simp; ext; rfl⟩
    | succ m ih =>
      obtain ⟨B, h1, h2⟩ := ih
      refine ⟨g * GeneralLinearGroup.map σ.toRingHom B, ?_, ?_⟩
      · rw [pow_succ', h1, mul_assoc, ← mul_assoc (mapAut σ), mapAut_mul_conjGL, map_mul, pow_succ',
          map_mul]
        simp only [mul_assoc]
      · rw [mul_assoc]
        congr 1
        conv_lhs => rw [h2]
        rw [map_mul]
        congr 1
        ext i j
        simp [pow_succ']
  obtain ⟨B, h1, h2⟩ := key (orderOf σ)
  rw [pow_orderOf_eq_one] at h1 h2
  refine ⟨B, by rw [h1, map_one, mul_one], ?_⟩
  rw [h2, mul_assoc, mul_eq_left]
  exact mul_inv_eq_one.2 (by ext; rfl)

variable [Finite F]

/-- **The order of an automorphism of `PSL(2, F)`** that acts on `F` with order `e`: it is at most
`e (k + 1)`, for `k ^ e` the number of elements of `F`. -/
theorem exists_pow_eq_one (g : GL (Fin 2) F) (σ : F ≃+* F) :
    ∃ k j, Nat.card F = k ^ orderOf σ ∧ 0 < j ∧ j ≤ k + 1 ∧
      (conjGL g * mapAut σ) ^ (orderOf σ * j) = 1 := by
  classical
  obtain ⟨B, h1, h2⟩ := exists_pow_orderOf_eq g σ
  have : Finite (F ≃+* F) := Finite.of_injective _ (DFunLike.coe_injective (F := F ≃+* F))
  have := Fintype.ofFinite (Subgroup.zpowers σ)
  let K := FixedPoints.subfield (Subgroup.zpowers σ) F
  have hK : ∀ x, σ x = x → x ∈ K := by
    rintro x hx ⟨_, m, rfl⟩
    exact (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer (F ≃+* F) x from hx)) ⟨m, rfl⟩
  have hB : B.val = g.val * (B.val.map σ) * (g⁻¹).val := (congrArg Units.val h2).symm
  have hgg : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have ht : σ B.val.trace = B.val.trace := by
    conv_rhs => rw [hB, trace_mul_comm, ← mul_assoc, hgg, one_mul]
    simp [trace_fin_two]
  have hd : σ B.val.det = B.val.det := by
    conv_rhs => rw [hB, det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, det_one, one_mul]
    simp [det_fin_two]
  obtain ⟨j, hj0, hj, l, hl⟩ := exists_pow_eq_smul_one_of_mem_subfield (K := K) (B := B.val)
    ((isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero (hK _ ht) (hK _ hd)
  refine ⟨Nat.card K, j, ?_, hj0, hj, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := K), FixedPoints.finrank_eq_card,
      ← Nat.card_eq_fintype_card, Nat.card_zpowers]
  · rw [pow_mul, h1, ← map_pow]
    exact conjGL_eq_one_of_eq_smul (by simpa using hl)

/-- The orders of the elements of `PGL(2, F)`. -/
theorem conjGL_pow_eq_one (p : ℕ) [Fact p.Prime] [CharP F p] (g : GL (Fin 2) F) :
    conjGL g ^ (Nat.card F + 1) = 1 ∨ conjGL g ^ (Nat.card F - 1) = 1 ∨ conjGL g ^ p = 1 := by
  simp only [← map_pow]
  rcases exists_pow_eq_smul_one p ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero with
    ⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
  · exact .inl (conjGL_eq_one_of_eq_smul (by simpa using h))
  · exact .inr (.inl (conjGL_eq_one_of_eq_smul (by simpa using h)))
  · exact .inr (.inr (conjGL_eq_one_of_eq_smul (by simpa using h)))

/-! ### The least number of points -/

omit [Finite F] in
theorem diag2_mul_upper {t : F} (ht : t ≠ 0) (x : F) :
    Matrix.SpecialLinearGroup.diag2 t ht * upper x =
      upper (t ^ 2 * x) * Matrix.SpecialLinearGroup.diag2 t ht := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, Matrix.SpecialLinearGroup.diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp

/-- If `PSL(2, F)` acts faithfully on `X`, the number of points is larger than the number of
nonzero squares of `F`. -/
theorem card_squares_lt {X : Type*} [Finite X] {τ : PSL(2, F) →* Equiv.Perm X}
    (hτ : Function.Injective τ) :
    Nat.card (Set.range fun t : Fˣ => t ^ 2) < Nat.card X := by
  classical
  let E := Multiplicative F
  let u : E →* Equiv.Perm X := MonoidHom.mk' (fun x => τ (upper x.toAdd)) fun a b => by
    rw [← map_mul, ← QuotientGroup.mk_mul]
    exact congrArg (fun A : SL(2, F) => τ A)
      (Matrix.SpecialLinearGroup.transvection_add _ a.toAdd b.toAdd)
  let := MulAction.compHom X u
  have hu : ∀ (a : E) (y : X), a • y = τ (upper a.toAdd) y := fun _ _ => rfl
  -- a point that moves, and a character
  obtain ⟨x, hx⟩ : ∃ x : X, (Multiplicative.ofAdd (1 : F)) • x ≠ x := by
    by_contra! h
    have h1 : τ (upper (1 : F)) = τ (upper (0 : F)) := Equiv.ext fun y => (h y).trans (by simp)
    exact one_ne_zero (upper_injective (hτ h1))
  obtain ⟨χ, hχ, hχe⟩ : ∃ χ : E →* ℂˣ, (∀ a ∈ MulAction.stabilizer E x, χ a = 1) ∧
      χ (.ofAdd 1) ≠ 1 := by
    have h1 := (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ (MulAction.stabilizer E x)
      (Multiplicative.ofAdd (1 : F))).not.2 hx
    push Not at h1
    exact h1
  let m : F → E →* E := fun a => AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a)
  have hm : ∀ a (y : E), m a y = .ofAdd (a * y.toAdd) := fun _ _ => rfl
  let S := {ψ : E →* ℂˣ // ∃ y : X, MulAction.stabilizer E y ≤ ψ.ker}
  let f : Option (Set.range fun t : Fˣ => t ^ 2) → S := fun o => match o with
    | none => ⟨1, x, fun _ _ => rfl⟩
    | some s => ⟨χ.comp (m (s : Fˣ)), by
      obtain ⟨_, t, rfl⟩ := s
      refine ⟨(τ (Matrix.SpecialLinearGroup.diag2 (t : F) t.ne_zero : SL(2, F)))⁻¹ x,
        fun a ha => hχ _ ?_⟩
      rw [MulAction.mem_stabilizer_iff, hu, Equiv.Perm.eq_inv_iff_eq] at ha
      rw [MulAction.mem_stabilizer_iff, hu, hm]
      have h1 := congrArg (fun A : SL(2, F) => τ A) (diag2_mul_upper t.ne_zero a.toAdd)
      simp only [QuotientGroup.mk_mul, map_mul] at h1
      have h2 := Equiv.congr_fun h1 ((τ (Matrix.SpecialLinearGroup.diag2 (t : F) t.ne_zero :
        SL(2, F)))⁻¹ x)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha] at h2
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).symm.trans h2.symm⟩
  have hf : Function.Injective f := by
    have h0 : ∀ a b : F, χ.comp (m a) = χ.comp (m b) → a = b := fun a b h => by
      by_contra hab
      refine hχe ?_
      have h1 := DFunLike.congr_fun h (.ofAdd (a - b)⁻¹)
      simp only [MonoidHom.comp_apply, hm, toAdd_ofAdd] at h1
      rw [show (Multiplicative.ofAdd (1 : F)) =
          .ofAdd (a * (a - b)⁻¹) * (.ofAdd (b * (a - b)⁻¹))⁻¹ by
        rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, ← sub_mul,
          mul_inv_cancel₀ (sub_ne_zero.2 hab)], map_mul, map_inv, h1, mul_inv_cancel]
    have h1 : ∀ a : F, χ.comp (m a) = 1 → a = 0 := fun a h => h0 a 0 (by
      rw [h]; ext y; simp [hm])
    rintro (_ | s) (_ | s') h
    · rfl
    · exact absurd (h1 _ (congrArg Subtype.val h).symm) (Units.ne_zero _)
    · exact absurd (h1 _ (congrArg Subtype.val h)) (Units.ne_zero _)
    · exact congrArg some (Subtype.ext (Units.ext (h0 _ _ (congrArg Subtype.val h))))
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option] at h1
  exact h1.trans (MulAction.card_characters_le (E := E) (X := X) (M := ℂ))

/-- At least about half of the elements of `F` are squares, and all of them if `F` has an even
number of elements. -/
theorem card_le_card_squares :
    Nat.card F ≤ 2 * Nat.card (Set.range fun t : Fˣ => t ^ 2) + 1 ∧
      (Even (Nat.card F) → Nat.card F ≤ Nat.card (Set.range fun t : Fˣ => t ^ 2) + 1) := by
  classical
  have := Fintype.ofFinite F
  have h1 := Subgroup.card_mul_index (powMonoidHom 2 : Fˣ →* Fˣ).ker
  rw [Subgroup.index_ker, Nat.card_units] at h1
  have h2 : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).ker ≤ 2 := by
    have := IsCyclic.card_pow_eq_one_le (α := Fˣ) (n := 2) two_pos
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at this
    exact this
  have h3 : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).range = Nat.card (Set.range fun t : Fˣ => t ^ 2) :=
    rfl
  rw [h3] at h1
  refine ⟨?_, fun he => ?_⟩
  · have := Nat.mul_le_mul_right (Nat.card (Set.range fun t : Fˣ => t ^ 2)) h2
    omega
  · have h4 : (powMonoidHom 2 : Fˣ →* Fˣ).ker = ⊥ := by
      have hc : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.2
        (Nat.even_iff.1 (by rwa [Nat.card_eq_fintype_card] at he)))
      refine (Subgroup.eq_bot_iff_forall _).2 fun t ht => Units.ext ?_
      have h5 : (t : F) ^ 2 = 1 := by simpa using congrArg Units.val (MonoidHom.mem_ker.1 ht)
      have h6 : ((t : F) - 1) ^ 2 = 0 := by rw [sub_pow_char, h5, one_pow, sub_self]
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
    rw [h4, Subgroup.card_bot] at h1
    omega

/-! ### The arithmetic -/

/-- No full cycle of `n` points in `PGL(2, q)`, `q = p ^ f`, if each prime of `n` divides twice
`q (q ^ 2 - 1) f`. -/
theorem arith_conjGL {p f q n : ℕ} (hp : p.Prime) (hf : 0 < f) (hq : q = p ^ f)
    (hn : AlmostSquarefree n) (hnp : ¬ n.Prime) (h4 : 4 < n)
    (hsq : ∀ r, r.Prime → r ∣ n → r ^ 2 ∣ q * (q ^ 2 - 1) * f)
    (hnn : n * (n - 1) ∣ q * (q ^ 2 - 1) * f) (hlow : q + 1 ≤ 2 * n) (hlow' : Even q → q ≤ n)
    (h : n ∣ q + 1 ∨ n ∣ q - 1 ∨ n ∣ p) : False := by
  have hq2 : 2 ≤ q := hq ▸ hp.two_le.trans (Nat.le_self_pow hf.ne' p)
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ | h
  · -- `n` is `q + 1` or half of it: a primitive prime divisor
    have hk2 : k = 1 ∨ k = 2 := by
      have h1 : k ≤ 2 := by
        by_contra h3
        have := Nat.mul_le_mul_left n (by omega : 3 ≤ k)
        omega
      have h2 : k ≠ 0 := by rintro rfl; omega
      omega
    have h2n : ∀ m : ℕ, n * k = 2 ^ m → False := fun m hm => by
      obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hm)
      have hi : 3 ≤ i := by
        by_contra h3
        have := Nat.pow_le_pow_right two_pos (by omega : i ≤ 2)
        omega
      exact hn.1 (pow_dvd_pow 2 hi)
    by_cases h2 : 2 * f = 2 ∧ ∃ m, p + 1 = 2 ^ m
    · obtain ⟨h3, m, hm⟩ := h2
      obtain rfl : f = 1 := by omega
      exact h2n m (by rw [← hk, hq, pow_one, hm])
    by_cases h6 : p = 2 ∧ 2 * f = 6
    · obtain ⟨rfl, h6⟩ := h6
      obtain rfl : f = 3 := by omega
      subst hq
      have h8 := hlow' (by decide)
      have : n = 9 := by rcases hk2 with rfl | rfl <;> omega
      subst this
      exact hn.2 3 Nat.prime_three (by norm_num) (by norm_num)
    obtain ⟨r, hr, hr'⟩ := (TauCeti.exists_prime_orderOf_eq_iff hp.two_le (by omega : 2 ≤ 2 * f)).2
      ⟨h2, h6⟩
    have : Fact r.Prime := ⟨hr⟩
    have hd : ∀ i, r ∣ p ^ i - 1 ↔ 2 * f ∣ i := fun i => by
      rw [← hr', orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),
        ← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact eq_comm
    have hq1 : ¬ r ∣ q - 1 := by
      rw [hq, hd]
      exact fun h => by have := Nat.le_of_dvd hf h; omega
    have hr1 : r ∣ q + 1 := by
      have : r ∣ q ^ 2 - 1 := by rw [hq, ← pow_mul, hd, mul_comm]
      rw [hfac] at this
      exact (hr.dvd_mul.1 this).resolve_left hq1
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have hrq : ¬ r ∣ q := fun h => by
      have := (Nat.dvd_add_right h).1 hr1
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    have hrf : ¬ r ∣ f := fun h => by
      have h1 : 2 * f ∣ r - 1 := hr' ▸ ZMod.orderOf_dvd_card_sub_one (fun h0 => by
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact hrq (hq ▸ dvd_pow h0 hf.ne'))
      have := Nat.le_of_dvd hf h
      have := Nat.le_of_dvd (by have := hr.two_le; omega) h1
      omega
    have hrk : r.Coprime k := by
      rcases hk2 with rfl | rfl
      · exact Nat.coprime_one_right r
      · exact (Nat.coprime_primes hr Nat.prime_two).2 hr2
    have hrn : r ∣ n := hrk.dvd_of_dvd_mul_right (hk ▸ hr1)
    have h5 := hsq r hr hrn
    have hc : ∀ {m}, ¬ r ∣ m → (r ^ 2).Coprime m := fun h =>
      ((Nat.Prime.coprime_iff_not_dvd hr).2 h).pow_left 2
    rw [hfac] at h5
    have h7 := (hc hq1).dvd_of_dvd_mul_left ((hc hrq).dvd_of_dvd_mul_left
      ((hc hrf).dvd_of_dvd_mul_right h5))
    rw [hk] at h7
    exact hn.2 r hr hr2 (sq r ▸ (hrk.pow_left 2).dvd_of_dvd_mul_right h7)
  · -- `n = q - 1`
    have hk1 : k = 1 := by
      have h1 : k < 2 := by
        by_contra h3
        have := Nat.mul_le_mul_left n (by omega : 2 ≤ k)
        omega
      have h2 : k ≠ 0 := by rintro rfl; omega
      omega
    rw [hk1, mul_one] at hk
    have hodd : ¬ Even q := fun h => by have := hlow' h; omega
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
    have h1 : t ∣ 3 * f := by
      have h2 : (t + 1) * t ∣ (t + 1) * ((t + 2) * ((t + 3) * f)) := by
        rw [← hk, hfac] at hnn
        convert hnn using 1
        · simp
        · simp only [show t + 2 - 1 = t + 1 by omega]; ring
      have h3 := Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos t) h2
      have h4 : t.Coprime (t + 2) := by
        rw [Nat.coprime_self_add_right, Nat.coprime_two_right, ← Nat.not_even_iff_odd]
        exact fun h => hodd (h.add even_two)
      have h5 := h4.dvd_of_dvd_mul_left h3
      rw [add_mul] at h5
      exact (Nat.dvd_add_right (dvd_mul_right t f)).1 h5
    have h2 := Nat.le_of_dvd (by omega) h1
    have hp3 : 3 ≤ p := by
      by_contra h3
      obtain rfl : p = 2 := by have := hp.two_le; omega
      exact hodd (hq ▸ (even_two.pow_of_ne_zero hf.ne'))
    have h3 : ∀ m, 2 ≤ m → 3 * m + 2 < 3 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m _ ih => rw [pow_succ]; omega
    have h5 : 3 ^ f ≤ t + 2 := hq ▸ Nat.pow_le_pow_left hp3 f
    rcases (by omega : f = 1 ∨ 2 ≤ f) with rfl | h6
    · omega
    · have := h3 f h6; omega
  · rcases (Nat.dvd_prime hp).1 h with h | h
    · omega
    · exact hnp (h ▸ hp)

/-- The fields with an automorphism of order at least 2 that leave a small number of points. -/
theorem arith_mapAut {k e n : ℕ} (hk : 2 ≤ k) (he : 2 ≤ e) (hn : n ≤ e * (k + 1))
    (hlow : k ^ e + 1 ≤ 2 * n) (hlow' : Even (k ^ e) → k ^ e ≤ n) :
    (k = 2 ∧ e = 2 ∧ n ≤ 6) ∨ (k = 3 ∧ e = 2 ∧ n ≤ 8) ∨ (n = 8 ∨ n = 9) := by
  have h5 : e < 5 := by
    by_contra! h
    have h0 : ∀ m, 4 ≤ m → 3 * (m + 1) < 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m _ ih => rw [pow_succ]; omega
    have h1 : 3 * e < 2 ^ (e - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ e)] using h0 (e - 1) (by omega)
    have h2 : k * 2 ^ (e - 1) ≤ k ^ e := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ', Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left hk _)
    nlinarith [Nat.mul_le_mul_left k h1.le, Nat.mul_le_mul_left e hk]
  interval_cases e
  · have : k ≤ 4 := by nlinarith
    interval_cases k
    · omega
    · omega
    · have := hlow' (by decide); omega
  · have : k ≤ 2 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul h h) (le_refl k)]
    interval_cases k
    have := hlow' (by decide); omega
  · have : k ≤ 2 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) (le_refl k)]
    interval_cases k
    have := hlow' (by decide); omega

/-! ### The statement -/

/-- The group `PSL(2, 9)` has at least 360 elements. -/
theorem card_le_of_card_eq_nine (h : Nat.card F = 9) : 360 ≤ Nat.card PSL(2, F) := by
  have := Fintype.ofFinite F
  have h1 := (Subgroup.center SL(2, F)).card_eq_card_quotient_mul_card_subgroup
  rw [card_SL_field, Fin.prod_univ_two, ← Nat.card_eq_fintype_card, h] at h1
  have h2 : Nat.card (Subgroup.center SL(2, F)) ≤ 2 :=
    (Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' 0).toEquiv).trans_le
      (card_rootsOfUnity F 2)
  rw [show (9 ^ 2 - 9 ^ ((0 : Fin 2) : ℕ)) * (9 ^ 2 - 9 ^ ((1 : Fin 2) : ℕ)) / (9 - 1) = 720
    from rfl] at h1
  have h3 : Nat.card (SL(2, F) ⧸ Subgroup.center SL(2, F)) = Nat.card PSL(2, F) := rfl
  rw [h3] at h1
  have := Nat.mul_le_mul_left (Nat.card PSL(2, F)) h2
  omega

/-- **The statement on `PSL(2, F)`**, for each finite field `F`, with no hypothesis. -/
theorem simplePrimeOnce_pslTwo {F : Type} [Field F] [Finite F] {n : ℕ} (hn : AlmostSquarefree n)
    (hnp : ¬ n.Prime) (h4 : 4 < n) : SimplePrimeOnce PSL(2, F) n := by
  intro X _ _ G S h2 ⟨c, hc, h⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hcard : Nat.card X = n := h.card_eq
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  by_contra! hcon
  obtain ⟨hA, hsq⟩ := hcon
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hpp : p.Prime := Fact.out
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card F = p ^ f := by
    have := Fintype.ofFinite F
    obtain ⟨m, -, hm⟩ := FiniteField.card F p
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  -- the order of `G`
  obtain ⟨φ, hφ, -⟩ := exists_hom_mulAut S hcent e
  have : Finite (MulAut PSL(2, F)) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := MulAut PSL(2, F)))
  have hG : Nat.card G ∣ Nat.card F * (Nat.card F ^ 2 - 1) * f := by
    rw [← card_ringAut hq]
    exact ((Nat.card_congr (φ.ofInjective hφ).toEquiv) ▸ φ.range.card_subgroup_dvd_card).trans
      card_mulAut_dvd
  have hsq' : ∀ r, r.Prime → r ∣ n → r ^ 2 ∣ Nat.card F * (Nat.card F ^ 2 - 1) * f :=
    fun r hr hrn => (hsq r hr hrn).trans hG
  have hnn := mul_pred_dvd_card h2
  rw [hcard] at hnn
  -- the least number of points
  have hlow := card_squares_lt (X := X)
    (τ := (G.subtype.comp S.subtype).comp e.symm.toMonoidHom)
    ((Subtype.val_injective.comp Subtype.val_injective).comp e.symm.injective)
  rw [hcard] at hlow
  obtain ⟨hs1, hs2⟩ := card_le_card_squares (F := F)
  have hlow1 : Nat.card F + 1 ≤ 2 * n := by omega
  have hlow2 : Even (Nat.card F) → Nat.card F ≤ n := fun he => by have := hs2 he; omega
  -- the full cycle
  obtain ⟨g, σ, hgσ⟩ := exists_eq_conjGL_mul_mapAut (φ ⟨c, hc⟩)
  have hord : orderOf (conjGL g * mapAut σ) = n := by
    rw [← hgσ, orderOf_injective φ hφ, ← Subgroup.orderOf_coe]
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h.pow_eq_one)
      ((h.free (Classical.arbitrary X) _).1 (by rw [pow_orderOf_eq_one]; rfl))
  have : Finite (F ≃+* F) := Finite.of_injective _ (DFunLike.coe_injective (F := F ≃+* F))
  by_cases hσ : σ = 1
  · rw [hσ, map_one, mul_one] at hord
    refine arith_conjGL hpp hf hq hn hnp h4 hsq' (hnn.trans hG) hlow1 hlow2 ?_
    rw [← hord]
    exact (conjGL_pow_eq_one p g).imp orderOf_dvd_of_pow_eq_one
      (Or.imp orderOf_dvd_of_pow_eq_one orderOf_dvd_of_pow_eq_one)
  obtain ⟨k, j, hk, hj0, hj, h1⟩ := exists_pow_eq_one g σ
  have he : 2 ≤ orderOf σ := by
    have := orderOf_pos σ
    have := orderOf_eq_one_iff.not.2 hσ
    omega
  have hle : n ≤ orderOf σ * (k + 1) := by
    rw [← hord]
    exact (Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one h1)).trans
      (Nat.mul_le_mul_left _ hj)
  have hk2 : 2 ≤ k := by
    by_contra h3
    have h5 : k ^ orderOf σ ≤ 1 := Nat.pow_le_one_iff (by omega) |>.2 (by omega)
    have := Finite.one_lt_card (α := F)
    omega
  rw [hk] at hlow1 hlow2
  rcases arith_mapAut hk2 he hle hlow1 hlow2 with ⟨rfl, he, hn6⟩ | ⟨rfl, he, hn8⟩ | rfl | rfl
  · -- 6 points and `F` of 4 elements
    rw [he] at hk
    obtain rfl : n = 6 := by
      have : n ≠ 5 := by rintro rfl; exact hnp (by norm_num)
      omega
    have h5 : f = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [← card_ringAut hq, card_ringAut hk]
    have := hsq' 3 Nat.prime_three (by norm_num)
    rw [hk, h5] at this
    norm_num at this
  · -- 6 points and `F` of 9 elements
    rw [he] at hk
    obtain rfl : n = 6 := by
      have : n ≠ 5 := by rintro rfl; exact hnp (by norm_num)
      have : n ≠ 7 := by rintro rfl; exact hnp (by norm_num)
      have : n ≠ 8 := by rintro rfl; exact hn.1 (by norm_num)
      omega
    refine hA (alternatingGroup_le_of_factorial_le G ?_)
    have h5 := card_le_of_card_eq_nine (F := F) (by rw [hk]; norm_num)
    rw [← Nat.card_congr e.toEquiv] at h5
    have h6 := Nat.le_of_dvd Nat.card_pos S.card_subgroup_dvd_card
    rw [hcard, show Nat.factorial 6 = 720 from rfl]
    omega
  · exact hn.1 (by norm_num)
  · exact hn.2 3 Nat.prime_three (by norm_num) (by norm_num)

/-- The statement depends on the simple group only up to isomorphism. -/
theorem SimplePrimeOnce.congr {T T' : Type} [Group T] [Group T'] {n : ℕ} (h : SimplePrimeOnce T n)
    (e : T ≃* T') : SimplePrimeOnce T' n :=
  fun X _ _ G S h2 hc hS hcent ⟨e'⟩ => h X G S h2 hc hS hcent ⟨e'.trans e.symm⟩

/-- **The statement on the simple groups `A₁(q)` of the classification**, with no hypothesis. -/
theorem simplePrimeOnce_lie_A_one {n : ℕ} (hn : AlmostSquarefree n) (hnp : ¬ n.Prime) (h4 : 4 < n)
    {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.A 1 q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have h := simplePrimeOnce_pslTwo
    (F := GaloisField (TauCeti.TypeALieIndex.ofA 1 q hv).val.characteristic
      (TauCeti.TypeALieIndex.ofA 1 q hv).val.fieldExponent) hn hnp h4
  unfold TauCeti.ValidLieTypeIndex.Group
  rw [TauCeti.ValidLieTypeIndex.steinberg_A, TauCeti.GraphTwistedIndex.steinberg_A]
  exact h.congr (TauCeti.TypeALieIndex.projectiveSpecialLinearEquivGroup 1 q hv)

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type** other
than the groups `A₁(q)`, that is, `PSL(2, q)`. -/
theorem bciNoteClockConjecture_of_lie_ne_A_one (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ q, i.1 ≠ .A 1 q) → SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie hC hO hB fun n hn hp h4 i => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ q, i = .A 1 q
    · obtain ⟨q, rfl⟩ := h
      exact simplePrimeOnce_lie_A_one hn hp h4 hv
    · exact hL n hn hp h4 ⟨i, hv⟩ fun q hq => h ⟨q, hq⟩

end OrbitCover.Squarefree
