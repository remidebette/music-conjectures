module

public import MusicConjectures.Chords.SidonUnitSeries
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Sidon sets in `(𝔽_q[X] / (g))ˣ` for arbitrary moduli `g`

Generalises `SidonUnitSeries.lean` from `g = X ^ (2 k + 1)` to **arbitrary** polynomials
`g ∈ F[X]` over any finite field `F` of order `q = p ^ m`:

1. **General Sidon theorem in `(F[X] / (g))ˣ` (`exists_isBabaiSosSidon_polyMod_units`):**
   For any `k ≥ 1` and any `g ∈ F[X]` with `2 * k ≤ g.natDegree`, the monic irreducible
   degree-`k` polynomials coprime to `g` embed into `Additive (F[X] / (g))ˣ` as an exact
   Babai–Sós Sidon set (since `f₁ f₂ - f₃ f₄` has degree `< 2 k ≤ g.natDegree`, congruence mod `g`
   forces equality in `F[X]`, and unique factorisation forces `{f₁, f₂} = {f₃, f₄}`).
   At most `g.natDegree / k` elements fail coprimality; **none** fail if `g` splits into linear
   factors and `k ≥ 2` (`card_monicIrred_filter_isCoprime_ge`).

2. **Kernel of `ev₀` for `g = X ^ (a + 1) * h` (`exists_isBabaiSosSidon_kerEvZero`):**
   When `a + h.natDegree = 2 * k` and `IsCoprime X h`, the reversed monic irreducible degree-`k`
   polynomials (whose `recip` is coprime to `h`) embed into
   `ker(ev₀ : (F[X] / (X^(a+1) * h))ˣ → Fˣ) ≃* U_a(F) × (F[X] / (h))ˣ` as an exact Babai–Sós
   Sidon set of size `≥ N_q(k) - h.natDegree / k` (losing `0` elements whenever `h.natDegree < k`!).

3. **Three structural building blocks:**
   * `polyModUnitsEquivProd`: Chinese Remainder Theorem
     `(F[X] / (g₁ * g₂))ˣ ≃* (F[X] / (g₁))ˣ × (F[X] / (g₂))ˣ` for coprime `g₁, g₂`.
   * `polyModPowSubUnitsEquiv`: translation `X ↦ X + c` gives
     `(F[X] / ((X - C c) ^ (n + 1)))ˣ ≃* Fˣ × U_n(F)`.
   * `polyModIrredUnitsEquiv`: for irreducible `h`,
     `(F[X] / (h))ˣ ≃* Multiplicative (ZMod (q ^ h.natDegree - 1))`.

4. **Mixed-exponent & mixed-prime showcase families (all `m ≥ 1`, unbounded rank):**
   * `g = X³ (X - 1)³` over `𝔽_{2^m}` (`k = 3`): `(ℤ / 4)^{2m} × (ℤ / (2^m - 1))²`, `8^m ≤ 12 |S|`;
   * `g = X⁵ · h₂` over `𝔽_{2^m}` (`k = 3`, `ev₀ = 1`): `(ℤ / 8)^m × (ℤ / 2)^m × ℤ / (4^m - 1)`,
     `8^m ≤ 12 |S|`;
   * `g = X⁵ · h₂` over `𝔽_{3^m}` (`k = 3`, `ev₀ = 1`):
     `(ℤ / 9)^m × (ℤ / 3)^{2m} × ℤ / (9^m - 1)`, `27^m ≤ 12 |S|`;
   * `g = X⁴` over `𝔽_{3^m}` (`k = 2`): `(ℤ / 9)^m × (ℤ / 3)^m × ℤ / (3^m - 1)`,
     `9^m - 3^m ≤ 2 |S|`;
   * `g = X⁶` over `𝔽_{5^m}` (`k = 3`): `(ℤ / 25)^m × (ℤ / 5)^{3m} × ℤ / (5^m - 1)`,
     `125^m ≤ 100 |S|`.

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Lemma 5 p. 5 and pp. 5–6: the
  generalised Jacobians of the projective line with a modulus of degree 3 (units of
  `F[X] / (g)` modulo constants, for `g` of degree 3).
* H. Derksen, *Error correcting codes and `B_h`-sequences*, IEEE Trans. Inform. Theory 50 (2004),
  [arXiv:math/0311385](https://arxiv.org/abs/math/0311385), Theorem 5 p. 3: for a modulus `P` of
  degree `h`, the polynomials `X - a` with `P(a) ≠ 0` form a `B_h`-sequence in the units of
  `F_q[X] / (P)`.
* J. Cilleruelo, *Infinite Sidon sequences*,
  [arXiv:1209.0326](https://arxiv.org/abs/1209.0326), p. 3: irreducible polynomials of degree
  below `n / 2` over `F₂`, modulo an irreducible polynomial of degree `n`.
-/

@[expose] public section

open Polynomial Finset SidonUnitSeries

namespace SidonPolyMod

section BuildingBlocks

variable {F : Type*} [Field F]

/-- Quotient ring `F[X] / (g)`. -/
abbrev PolyMod (F : Type*) [Field F] (g : F[X]) := F[X] ⧸ Ideal.span {g}

/-- Quotient map `F[X] →+* F[X] / (g)`. -/
noncomputable def mkMod (g : F[X]) : F[X] →+* PolyMod F g :=
  Ideal.Quotient.mk (Ideal.span {g})

lemma mkMod_eq_iff {g f₁ f₂ : F[X]} :
    mkMod g f₁ = mkMod g f₂ ↔ g ∣ f₁ - f₂ := by
  rw [mkMod, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma isUnit_mkMod_of_isCoprime {g f : F[X]} (hcop : IsCoprime f g) :
    IsUnit (mkMod g f) := by
  obtain ⟨u, v, huv⟩ := hcop
  refine isUnit_iff_exists_inv.2 ⟨mkMod g u, ?_⟩
  rw [← map_mul, show f * u = 1 - g * v by linear_combination huv,
    map_sub, map_one, map_mul,
    show mkMod g g = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self g),
    zero_mul, sub_zero]

/-- **Chinese Remainder Theorem for `(F[X] / (g₁ * g₂))ˣ`.** -/
noncomputable def polyModUnitsEquivProd {g₁ g₂ : F[X]} (hcop : IsCoprime g₁ g₂) :
    (PolyMod F (g₁ * g₂))ˣ ≃* (PolyMod F g₁)ˣ × (PolyMod F g₂)ˣ := by
  have hI : IsCoprime (Ideal.span {g₁}) (Ideal.span {g₂}) := by
    obtain ⟨u, v, huv⟩ := hcop
    exact Ideal.isCoprime_iff_exists.2
      ⟨g₁ * u, Ideal.mem_span_singleton.2 ⟨u, rfl⟩,
       g₂ * v, Ideal.mem_span_singleton.2 ⟨v, rfl⟩,
       by linear_combination huv⟩
  have hspan : Ideal.span {g₁ * g₂} = Ideal.span {g₁} ⊓ Ideal.span {g₂} := by
    ext p
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ => ⟨⟨g₂ * q, by rw [hq]; ring⟩, ⟨g₁ * q, by rw [hq]; ring⟩⟩,
      fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
  let eRing : PolyMod F (g₁ * g₂) ≃+* PolyMod F g₁ × PolyMod F g₂ :=
    (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfEquivQuotientProd _ _ hI)
  exact (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits

@[simp]
lemma polyModUnitsEquivProd_fst_mk {g₁ g₂ : F[X]} (hcop : IsCoprime g₁ g₂)
    (u : (PolyMod F (g₁ * g₂))ˣ) (f : F[X]) (hf : (u : PolyMod F (g₁ * g₂)) = mkMod (g₁ * g₂) f) :
    ((polyModUnitsEquivProd hcop u).1 : PolyMod F g₁) = mkMod g₁ f := by
  have h1 : ∀ (e : PolyMod F (g₁ * g₂) ≃+* PolyMod F g₁ × PolyMod F g₂),
      (((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits u).1 : PolyMod F g₁) = (e u).1 :=
    fun _ => rfl
  dsimp only [polyModUnitsEquivProd]
  rw [h1, hf]
  rfl

@[simp]
lemma polyModUnitsEquivProd_snd_mk {g₁ g₂ : F[X]} (hcop : IsCoprime g₁ g₂)
    (u : (PolyMod F (g₁ * g₂))ˣ) (f : F[X]) (hf : (u : PolyMod F (g₁ * g₂)) = mkMod (g₁ * g₂) f) :
    ((polyModUnitsEquivProd hcop u).2 : PolyMod F g₂) = mkMod g₂ f := by
  have h2 : ∀ (e : PolyMod F (g₁ * g₂) ≃+* PolyMod F g₁ × PolyMod F g₂),
      (((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits u).2 : PolyMod F g₂) = (e u).2 :=
    fun _ => rfl
  dsimp only [polyModUnitsEquivProd]
  rw [h2, hf]
  rfl

/-- Evaluation at `c` on `F[X] / ((X - C c) ^ (n + 1))`. -/
noncomputable def evAt (c : F) (n : ℕ) : PolyMod F ((X - C c) ^ (n + 1)) →+* F :=
  Ideal.Quotient.lift _ (evalRingHom c) fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [map_mul, map_pow]

/-- **Translation isomorphism:** `(F[X] / ((X - C c) ^ (n + 1)))ˣ ≃* Fˣ × UnitSeries F n`. -/
noncomputable def polyModPowSubUnitsEquiv (c : F) (n : ℕ) :
    (PolyMod F ((X - C c) ^ (n + 1)))ˣ ≃* Fˣ × UnitSeries F n := by
  let shiftFwd : F[X] →+* TruncRing F n :=
    (mkTrunc F n).comp (eval₂RingHom C (X + C c))
  let shiftBwd : F[X] →+* PolyMod F ((X - C c) ^ (n + 1)) :=
    (mkMod ((X - C c) ^ (n + 1))).comp (eval₂RingHom C (X - C c))
  have hcomp1 : ∀ f : F[X], eval₂RingHom C (X - C c) (eval₂RingHom C (X + C c) f) = f := by
    intro f
    have h : (eval₂RingHom C (X - C c)).comp (eval₂RingHom C (X + C c)) = RingHom.id F[X] := by
      apply ringHom_ext'
      · ext a; simp [eval₂RingHom]
      · simp [eval₂RingHom]
    exact RingHom.congr_fun h f
  have hcomp2 : ∀ f : F[X], eval₂RingHom C (X + C c) (eval₂RingHom C (X - C c) f) = f := by
    intro f
    have h : (eval₂RingHom C (X + C c)).comp (eval₂RingHom C (X - C c)) = RingHom.id F[X] := by
      apply ringHom_ext'
      · ext a; simp [eval₂RingHom]
      · simp [eval₂RingHom]
    exact RingHom.congr_fun h f
  let fwd : PolyMod F ((X - C c) ^ (n + 1)) →+* TruncRing F n :=
    Ideal.Quotient.lift _ shiftFwd fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
      simp only [shiftFwd, RingHom.comp_apply, coe_eval₂RingHom, map_mul, map_pow, map_sub,
        eval₂_X, eval₂_C]
      rw [← map_sub, show X + C c - C c = (X : F[X]) by ring, ← map_pow]
      rw [show mkTrunc F n (X ^ (n + 1)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  let bwd : TruncRing F n →+* PolyMod F ((X - C c) ^ (n + 1)) :=
    Ideal.Quotient.lift _ shiftBwd fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
      simp only [shiftBwd, RingHom.comp_apply, coe_eval₂RingHom, map_mul, map_pow, eval₂_X]
      rw [← map_pow]
      rw [show mkMod ((X - C c) ^ (n + 1)) ((X - C c) ^ (n + 1)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  let eRing : PolyMod F ((X - C c) ^ (n + 1)) ≃+* TruncRing F n :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        change mkMod ((X - C c) ^ (n + 1)) (eval₂RingHom C (X - C c) (eval₂RingHom C (X + C c) f)) = _
        rw [hcomp1]; rfl
      right_inv := fun y => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        change mkTrunc F n (eval₂RingHom C (X + C c) (eval₂RingHom C (X - C c) f)) = _
        rw [hcomp2]; rfl
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }
  -- Now split `(TruncRing F n)ˣ ≃* Fˣ × UnitSeries F n` via `evZero` and `C`.
  let sC : F →+* TruncRing F n := (mkTrunc F n).comp C
  let eSplit : (TruncRing F n)ˣ ≃* Fˣ × UnitSeries F n :=
    { toFun := fun u =>
        let a : Fˣ := Units.map (evZero F n).toMonoidHom u
        let cInv : (TruncRing F n)ˣ := Units.map sC.toMonoidHom a⁻¹
        (a, ⟨cInv * u, by
          rw [mem_unitSeries_iff]
          change evZero F n (mkTrunc F n (C ((a⁻¹ : Fˣ) : F)) * (u : TruncRing F n)) = 1
          rw [map_mul, evZero_mkTrunc, coeff_C_zero]
          exact Units.inv_mul a⟩)
      invFun := fun ⟨a, v⟩ =>
        Units.map sC.toMonoidHom a * v.1
      left_inv := fun u => by
        apply Units.ext
        change mkTrunc F n (C ((Units.map (evZero F n).toMonoidHom u : Fˣ) : F)) *
          (mkTrunc F n (C (((Units.map (evZero F n).toMonoidHom u)⁻¹ : Fˣ) : F)) * (u : TruncRing F n)) = _
        rw [← mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, one_mul]
      right_inv := fun ⟨a, v⟩ => by
        have hv : evZero F n (v.1 : TruncRing F n) = 1 := (mem_unitSeries_iff F).1 v.2
        have h1 : Units.map (evZero F n).toMonoidHom (Units.map sC.toMonoidHom a * v.1) = a := by
          apply Units.ext
          change evZero F n (mkTrunc F n (C (a : F)) * (v.1 : TruncRing F n)) = (a : F)
          rw [map_mul, evZero_mkTrunc, coeff_C_zero, hv, mul_one]
        refine Prod.ext h1 (Subtype.ext (Units.ext ?_))
        dsimp only
        rw [h1]
        change mkTrunc F n (C ((a⁻¹ : Fˣ) : F)) * (mkTrunc F n (C (a : F)) * (v.1 : TruncRing F n)) = _
        rw [← mul_assoc, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, one_mul]
      map_mul' := fun u₁ u₂ => by
        have h1 : Units.map (evZero F n).toMonoidHom (u₁ * u₂) =
            Units.map (evZero F n).toMonoidHom u₁ * Units.map (evZero F n).toMonoidHom u₂ :=
          map_mul _ _ _
        refine Prod.ext h1 (Subtype.ext (Units.ext ?_))
        dsimp only [Prod.snd_mul, Subgroup.coe_mul, Units.val_mul]
        rw [h1, mul_inv]
        simp only [Units.val_mul, Units.coe_map, map_mul]
        ring }
  exact (Units.mapEquiv eRing.toMulEquiv).trans eSplit

/-- Any finite cyclic multiplicative group `H` of order `n` is isomorphic to
`Multiplicative (ZMod n)` (equivalently `Additive H ≃+ ZMod n`). -/
private lemma additiveEquivZMod_of_isCyclic {H : Type*} [CommGroup H] [Fintype H] [IsCyclic H]
    {n : ℕ} (hn : Fintype.card H = n) : Nonempty (Additive H ≃+ ZMod n) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hn]
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  let φ : ZMod (orderOf g) →+ Additive H :=
    ZMod.lift (orderOf g)
      ⟨{ toFun := fun k : ℤ => Additive.ofMul (g ^ k)
         map_zero' := by simp
         map_add' := fun k l => by rw [zpow_add]; rfl },
       by
         change Additive.ofMul (g ^ (orderOf g : ℤ)) = Additive.ofMul 1
         rw [zpow_natCast, pow_orderOf_eq_one]⟩
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_surjective_and_card φ).2 ⟨?_, ?_⟩
    · intro x
      obtain ⟨k, hk⟩ := hg (Additive.toMul x)
      refine ⟨(k : ZMod (orderOf g)), ?_⟩
      change ZMod.lift (orderOf g) _ ((k : ℤ) : ZMod (orderOf g)) = x
      rw [ZMod.lift_coe]; dsimp only at hk; change Additive.ofMul (g ^ k) = x; rw [hk]; rfl
    · rw [ZMod.card, Fintype.card_congr Additive.toMul, hn, hord]
  exact ⟨(AddEquiv.ofBijective φ hbij).symm.trans (hord ▸ AddEquiv.refl _)⟩

/-- **Irreducible-modulus isomorphism:** for any irreducible polynomial `h ∈ F[X]` over a finite
field `F` of cardinality `q`, `Additive (F[X] / (h))ˣ ≃+ ZMod (q ^ h.natDegree - 1)`. -/
lemma polyModIrredUnitsEquiv [Fintype F] {h : F[X]} (hirr : Irreducible h) :
    Nonempty (Additive (PolyMod F h)ˣ ≃+ ZMod ((Fintype.card F) ^ h.natDegree - 1)) := by
  have : Fact (Irreducible h) := ⟨hirr⟩
  let eR : PolyMod F h ≃+* AdjoinRoot h :=
    Ideal.quotEquivOfEq rfl
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional F (AdjoinRoot h) := pb.finite
  have : Finite (AdjoinRoot h) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot h) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot h) = (Fintype.card F) ^ h.natDegree := by
    have hfr : Module.finrank F (AdjoinRoot h) = h.natDegree := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim]
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot h), hfr]
  have hucard : Fintype.card (AdjoinRoot h)ˣ = (Fintype.card F) ^ h.natDegree - 1 := by
    rw [Fintype.card_units, hcard]
  obtain ⟨eC⟩ := additiveEquivZMod_of_isCyclic hucard
  exact ⟨(Units.mapEquiv eR.toMulEquiv).toAdditive.trans eC⟩

/-- Kernel of `ev₀ : (F[X] / (X ^ (a + 1) * h))ˣ → Fˣ` when `IsCoprime X h`. -/
noncomputable def evZeroMod (a : ℕ) (h : F[X]) : PolyMod F (X ^ (a + 1) * h) →+* F :=
  Ideal.Quotient.lift _ (evalRingHom 0) fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [map_mul, map_pow]

@[simp]
lemma evZeroMod_mkMod (a : ℕ) (h f : F[X]) :
    evZeroMod a h (mkMod (X ^ (a + 1) * h) f) = f.coeff 0 := by
  simp [evZeroMod, mkMod, ← coeff_zero_eq_eval_zero]

/-- The subgroup `ker(ev₀ : (F[X] / (X ^ (a + 1) * h))ˣ → Fˣ)`. -/
noncomputable def KerEvZero (a : ℕ) (h : F[X]) : Subgroup (PolyMod F (X ^ (a + 1) * h))ˣ :=
  (Units.map (evZeroMod a h).toMonoidHom).ker

lemma mem_kerEvZero_iff {a : ℕ} {h : F[X]} {u : (PolyMod F (X ^ (a + 1) * h))ˣ} :
    u ∈ KerEvZero a h ↔ evZeroMod a h (u : PolyMod F (X ^ (a + 1) * h)) = 1 := by
  simp [KerEvZero, MonoidHom.mem_ker, Units.ext_iff]

/-- **CRT decomposition of `KerEvZero a h`:** when `IsCoprime X h`,
`KerEvZero a h ≃* UnitSeries F a × (F[X] / (h))ˣ`. -/
noncomputable def kerEvZeroEquivProd (a : ℕ) {h : F[X]} (hcop : IsCoprime (X : F[X]) h) :
    KerEvZero a h ≃* UnitSeries F a × (PolyMod F h)ˣ := by
  let eCRT := polyModUnitsEquivProd (hcop.pow_left : IsCoprime ((X : F[X]) ^ (a + 1)) h)
  refine
    { toFun := fun u =>
        let p := eCRT u.1
        (⟨p.1, by
          rw [mem_unitSeries_iff]
          have hu := (mem_kerEvZero_iff.1 u.2)
          have : evZero F a (p.1 : TruncRing F a) =
              evZeroMod a h (u.1 : PolyMod F (X ^ (a + 1) * h)) := by
            obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u.1 : PolyMod F (X ^ (a + 1) * h))
            have h1 : (p.1 : TruncRing F a) = mkTrunc F a f :=
              polyModUnitsEquivProd_fst_mk (hcop.pow_left : IsCoprime ((X : F[X]) ^ (a + 1)) h)
                u.1 f hf.symm
            rw [h1, evZero_mkTrunc, ← hf]; exact (evZeroMod_mkMod a h f).symm
          rw [this, hu]⟩, p.2)
      invFun := fun ⟨v, w⟩ =>
        ⟨eCRT.symm (v.1, w), by
          rw [mem_kerEvZero_iff]
          have hv := (mem_unitSeries_iff F).1 v.2
          obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
            ((eCRT.symm (v.1, w) : (PolyMod F (X ^ (a + 1) * h))ˣ) : PolyMod F (X ^ (a + 1) * h))
          have h1 : (v.1 : TruncRing F a) = mkTrunc F a f := by
            have := congrArg (fun p : (PolyMod F (X ^ (a + 1)))ˣ × (PolyMod F h)ˣ => (p.1 : TruncRing F a))
              (eCRT.apply_symm_apply (v.1, w))
            rw [← this]
            exact polyModUnitsEquivProd_fst_mk (hcop.pow_left : IsCoprime ((X : F[X]) ^ (a + 1)) h)
              (eCRT.symm (v.1, w)) f hf.symm
          rw [← hf, show Ideal.Quotient.mk _ f = mkMod (X ^ (a + 1) * h) f from rfl,
            evZeroMod_mkMod, ← evZero_mkTrunc F a, ← h1, hv]⟩
      left_inv := fun u => Subtype.ext (eCRT.symm_apply_apply u.1)
      right_inv := fun ⟨v, w⟩ => by
        have h := Prod.ext_iff.1 (eCRT.apply_symm_apply (v.1, w))
        exact Prod.ext (Subtype.ext h.1) h.2
      map_mul' := fun u₁ u₂ => by
        have h := Prod.ext_iff.1 (eCRT.map_mul u₁.1 u₂.1)
        exact Prod.ext (Subtype.ext h.1) h.2 }

end BuildingBlocks

/-! ## General Babai–Sós Sidon theorems for `(F[X] / (g))ˣ` and `KerEvZero a h` -/

section Sidon

variable (F : Type*) [Field F] [Fintype F]

/-- At most `g.natDegree / k` monic irreducible degree-`k` polynomials divide a nonzero `g`. -/
lemma card_monicIrred_filter_isCoprime_ge {k : ℕ} (hk : 1 ≤ k) {g : F[X]} (hg : g ≠ 0) :
    #(monicIrredFinset F k) ≤
      haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
      #((monicIrredFinset F k).filter (fun f => IsCoprime f g)) + g.natDegree / k := by
  classical
  set S := monicIrredFinset F k
  set bad := S.filter (fun f => ¬ IsCoprime f g)
  have hbad_dvd : ∀ f ∈ bad, f ∣ g := fun f hf => by
    have hmem := (mem_monicIrredFinset_iff F).1 (mem_filter.1 hf).1
    have hnc := (mem_filter.1 hf).2
    by_contra hndvd
    exact hnc (hmem.2.2.coprime_iff_not_dvd.2 hndvd)
  have hprod_dvd : (∏ f ∈ bad, f) ∣ g := by
    have hpair : (bad : Set F[X]).Pairwise (fun f₁ f₂ => IsCoprime f₁ f₂) := by
      intro f₁ hf₁ f₂ hf₂ hne
      have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 hf₁).1
      have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 hf₂).1
      refine h1.2.2.coprime_iff_not_dvd.2 fun hd => hne ?_
      exact eq_of_monic_of_associated h1.1 h2.1 (h1.2.2.associated_of_dvd h2.2.2 hd)
    exact Finset.prod_dvd_of_coprime hpair hbad_dvd
  have hprod_deg : (∏ f ∈ bad, f).natDegree = #bad * k := by
    have hind : ∀ s : Finset F[X], (∀ f ∈ s, f.Monic ∧ f.natDegree = k) →
        (∏ f ∈ s, f).natDegree = #s * k := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons f s hf ih =>
        intro hs
        rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm]
        have hf' := hs f (by simp)
        have hsm : (∏ l ∈ s, l).Monic :=
          Polynomial.monic_prod_of_monic s id fun l hl => (hs l (by simp [hl])).1
        rw [Polynomial.natDegree_mul hf'.1.ne_zero hsm.ne_zero, hf'.2,
          ih fun l hl => hs l (by simp [hl])]
    exact hind bad fun f hf =>
      let h := (mem_monicIrredFinset_iff F).1 (mem_filter.1 hf).1
      ⟨h.1, h.2.1⟩
  have hbad_le : #bad * k ≤ g.natDegree := by
    rw [← hprod_deg]; exact natDegree_le_of_dvd hprod_dvd hg
  have hbad_div : #bad ≤ g.natDegree / k := (Nat.le_div_iff_mul_le (by omega)).2 hbad_le
  have hsplit : #(S.filter (fun f => IsCoprime f g)) + #bad = #S :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun f => IsCoprime f g)
  omega

/-- If `g` has no irreducible factor of degree `k`, then **every** monic irreducible degree-`k`
polynomial is coprime to `g`. -/
lemma filter_isCoprime_eq_self_of_no_factor {k : ℕ} {g : F[X]}
    [DecidablePred fun f : F[X] => IsCoprime f g]
    (hno : ∀ f ∈ monicIrredFinset F k, ¬ f ∣ g) :
    (monicIrredFinset F k).filter (fun f => IsCoprime f g) = monicIrredFinset F k := by
  ext f
  simp only [mem_filter, and_iff_left_iff_imp]
  intro hf
  exact ((mem_monicIrredFinset_iff F).1 hf).2.2.coprime_iff_not_dvd.2 (hno f hf)

/-- **Master Sidon theorem in `Additive (F[X] / (g))ˣ`:** for any `k ≥ 1` and any `g ∈ F[X]`
with `2 * k ≤ g.natDegree`, the monic irreducible degree-`k` polynomials coprime to `g` embed as
an exact Babai–Sós Sidon set. -/
theorem exists_isBabaiSosSidon_polyMod_units {k : ℕ} {g : F[X]} (hg : 2 * k ≤ g.natDegree) :
    ∃ S : Finset (Additive (PolyMod F g)ˣ),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
            #((monicIrredFinset F k).filter (fun f => IsCoprime f g))) := by
  classical
  set T := (monicIrredFinset F k).filter (fun f => IsCoprime f g)
  let emb : T → Additive (PolyMod F g)ˣ := fun f =>
    Additive.ofMul (isUnit_mkMod_of_isCoprime (mem_filter.1 f.2).2).unit
  have hmul_eq : ∀ {f₁ f₂ f₃ f₄ : T},
      emb f₁ + emb f₂ = emb f₃ + emb f₄ → f₁.1 * f₂.1 = f₃.1 * f₄.1 := by
    intro f₁ f₂ f₃ f₄ heq
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have h3 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₃.2).1
    have h4 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₄.2).1
    have hmk : mkMod g (f₁.1 * f₂.1) = mkMod g (f₃.1 * f₄.1) := by
      have h := congrArg (fun x : Additive (PolyMod F g)ˣ =>
        ((Additive.toMul x : (PolyMod F g)ˣ) : PolyMod F g)) heq
      simpa [emb, map_mul, IsUnit.unit_spec] using h
    have hdvd : g ∣ f₁.1 * f₂.1 - f₃.1 * f₄.1 := mkMod_eq_iff.1 hmk
    by_contra hne
    have hlo : g.natDegree ≤ (f₁.1 * f₂.1 - f₃.1 * f₄.1).natDegree :=
      natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
    have h12m : (f₁.1 * f₂.1).Monic := h1.1.mul h2.1
    have h34m : (f₃.1 * f₄.1).Monic := h3.1.mul h4.1
    have h12d : (f₁.1 * f₂.1).natDegree = 2 * k := by
      rw [natDegree_mul h1.1.ne_zero h2.1.ne_zero, h1.2.1, h2.2.1]; ring
    have h34d : (f₃.1 * f₄.1).natDegree = 2 * k := by
      rw [natDegree_mul h3.1.ne_zero h4.1.ne_zero, h3.2.1, h4.2.1]; ring
    have hlt : (f₁.1 * f₂.1 - f₃.1 * f₄.1).natDegree < 2 * k := by
      have hlc : (f₁.1 * f₂.1).coeff (2 * k) = (f₃.1 * f₄.1).coeff (2 * k) := by
        calc (f₁.1 * f₂.1).coeff (2 * k)
            = (f₁.1 * f₂.1).leadingCoeff := by rw [← h12d, leadingCoeff]
          _ = 1 := h12m.leadingCoeff
          _ = (f₃.1 * f₄.1).leadingCoeff := h34m.leadingCoeff.symm
          _ = (f₃.1 * f₄.1).coeff (2 * k) := by rw [← h34d, leadingCoeff]
      have hle : (f₁.1 * f₂.1 - f₃.1 * f₄.1).natDegree ≤ 2 * k :=
        (natDegree_sub_le _ _).trans (max_le h12d.le h34d.le)
      refine lt_of_le_of_ne hle fun heqd => ?_
      have hne0 := leadingCoeff_ne_zero.2 (sub_ne_zero.2 hne)
      rw [leadingCoeff, heqd, coeff_sub, hlc, sub_self] at hne0
      exact hne0 rfl
    omega
  have hinj : Function.Injective emb := by
    intro f₁ f₂ heq
    apply Subtype.ext
    have hmul : f₁.1 * f₁.1 = f₂.1 * f₂.1 := hmul_eq (by rw [heq])
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have hd : f₁.1 ∣ f₂.1 := (h1.2.2.prime.dvd_or_dvd ⟨f₁.1, hmul.symm⟩).elim id id
    exact eq_of_monic_of_associated h1.1 h2.1 (h1.2.2.associated_of_dvd h2.2.2 hd)
  let S : Finset (Additive (PolyMod F g)ˣ) := (univ : Finset T).image emb
  refine ⟨S, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
    obtain ⟨f₁, -, rfl⟩ := mem_image.1 hx₁
    obtain ⟨f₂, -, rfl⟩ := mem_image.1 hx₂
    obtain ⟨f₃, -, rfl⟩ := mem_image.1 hx₃
    obtain ⟨f₄, -, rfl⟩ := mem_image.1 hx₄
    have hmul : f₁.1 * f₂.1 = f₃.1 * f₄.1 := hmul_eq hsum
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have h3 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₃.2).1
    have h4 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₄.2).1
    rcases h1.2.2.prime.dvd_or_dvd ⟨f₂.1, hmul.symm⟩ with hd3 | hd4
    · have hf13 : f₁.1 = f₃.1 :=
        eq_of_monic_of_associated h1.1 h3.1 (h1.2.2.associated_of_dvd h3.2.2 hd3)
      have hf24 : f₂.1 = f₄.1 := mul_left_cancel₀ h3.1.ne_zero (by rwa [hf13] at hmul)
      left; exact ⟨congrArg emb (Subtype.ext hf13), congrArg emb (Subtype.ext hf24)⟩
    · have hf14 : f₁.1 = f₄.1 :=
        eq_of_monic_of_associated h1.1 h4.1 (h1.2.2.associated_of_dvd h4.2.2 hd4)
      have hf23 : f₂.1 = f₃.1 :=
        mul_left_cancel₀ h4.1.ne_zero (by rw [mul_comm f₃.1 f₄.1, hf14] at hmul; exact hmul)
      right; left; exact ⟨congrArg emb (Subtype.ext hf14), congrArg emb (Subtype.ext hf23)⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]

/-- **Master Sidon theorem in `Additive (KerEvZero a h)`:** when `a + h.natDegree = 2 * k`
(`k ≥ 2`) and `IsCoprime X h`, the reversed monic irreducible degree-`k` polynomials whose
reversal is coprime to `h` embed into `Additive (KerEvZero a h)` as a Babai–Sós Sidon set. -/
theorem exists_isBabaiSosSidon_kerEvZero {a k : ℕ} (hk : 2 ≤ k) {h : F[X]}
    (hdeg : a + h.natDegree = 2 * k) :
    ∃ S : Finset (Additive (KerEvZero a h)),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun f : F[X] => IsCoprime f.reverse h)
            #((monicIrredFinset F k).filter (fun f => IsCoprime f.reverse h))) := by
  classical
  set g : F[X] := X ^ (a + 1) * h
  set T := (monicIrredFinset F k).filter (fun f => IsCoprime f.reverse h)
  have hcop_rev : ∀ f : T, IsCoprime f.1.reverse g := fun f => by
    have hm := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f.2).1
    have h0 : f.1.reverse.coeff 0 = 1 := normRecip_coeff_zero F hm.1
    have hX : IsCoprime f.1.reverse (X : F[X]) := by
      rw [isCoprime_comm]
      exact (irreducible_X (R := F)).coprime_iff_not_dvd.2 fun hd => by
        have := X_dvd_iff.1 hd; rw [h0] at this; exact one_ne_zero this
    exact hX.pow_right.mul_right (mem_filter.1 f.2).2
  let emb : T → Additive (KerEvZero a h) := fun f =>
    Additive.ofMul ⟨(isUnit_mkMod_of_isCoprime (hcop_rev f)).unit, by
      rw [mem_kerEvZero_iff, IsUnit.unit_spec, evZeroMod_mkMod]
      exact normRecip_coeff_zero F ((mem_monicIrredFinset_iff F).1 (mem_filter.1 f.2).1).1⟩
  have hmul_eq : ∀ {f₁ f₂ f₃ f₄ : T},
      emb f₁ + emb f₂ = emb f₃ + emb f₄ → f₁.1 * f₂.1 = f₃.1 * f₄.1 := by
    intro f₁ f₂ f₃ f₄ heq
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have h3 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₃.2).1
    have h4 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₄.2).1
    have c1 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h1.2.2 (by omega)
    have c2 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h2.2.2 (by omega)
    have c3 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h3.2.2 (by omega)
    have c4 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h4.2.2 (by omega)
    have hmk : mkMod g (f₁.1.reverse * f₂.1.reverse) = mkMod g (f₃.1.reverse * f₄.1.reverse) := by
      have hh := congrArg (fun x : Additive (KerEvZero a h) =>
        (((Additive.toMul x).1 : (PolyMod F g)ˣ) : PolyMod F g)) heq
      simpa [emb, map_mul, IsUnit.unit_spec] using hh
    have hdvd : g ∣ f₁.1.reverse * f₂.1.reverse - f₃.1.reverse * f₄.1.reverse :=
      mkMod_eq_iff.1 hmk
    have hh_ne : h ≠ 0 := by
      intro h0
      have := hcop_rev f₁
      rw [show g = 0 by simp [g, h0]] at this
      exact not_isUnit_of_natDegree_pos _ (by
        have h1d : f₁.1.reverse.natDegree = k := by
          refine le_antisymm ((reverse_natDegree_le f₁.1).trans h1.2.1.le) (le_natDegree_of_ne_zero ?_)
          rw [← h1.2.1, coeff_reverse, revAt_le le_rfl, Nat.sub_self]; exact c1
        omega) (isCoprime_zero_right.1 this)
    have hg_deg : g.natDegree = 2 * k + 1 := by
      rw [show g = X ^ (a + 1) * h from rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) hh_ne,
        natDegree_X_pow]
      omega
    have hpoly : f₁.1.reverse * f₂.1.reverse = f₃.1.reverse * f₄.1.reverse := by
      by_contra hne
      have hlo : 2 * k + 1 ≤ (f₁.1.reverse * f₂.1.reverse - f₃.1.reverse * f₄.1.reverse).natDegree := by
        rw [← hg_deg]; exact natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
      have hhi : (f₁.1.reverse * f₂.1.reverse - f₃.1.reverse * f₄.1.reverse).natDegree ≤ 2 * k := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans (by
            have d1 := (reverse_natDegree_le f₁.1).trans h1.2.1.le
            have d2 := (reverse_natDegree_le f₂.1).trans h2.2.1.le
            omega)
        · exact natDegree_mul_le.trans (by
            have d3 := (reverse_natDegree_le f₃.1).trans h3.2.1.le
            have d4 := (reverse_natDegree_le f₄.1).trans h4.2.1.le
            omega)
      omega
    have hrev := congrArg Polynomial.reverse hpoly
    rw [reverse_mul_of_domain, reverse_mul_of_domain,
      show f₁.1.reverse.reverse = f₁.1 from normRecip_reverse F c1,
      show f₂.1.reverse.reverse = f₂.1 from normRecip_reverse F c2,
      show f₃.1.reverse.reverse = f₃.1 from normRecip_reverse F c3,
      show f₄.1.reverse.reverse = f₄.1 from normRecip_reverse F c4] at hrev
    exact hrev
  have hinj : Function.Injective emb := by
    intro f₁ f₂ heq
    apply Subtype.ext
    have hmul : f₁.1 * f₁.1 = f₂.1 * f₂.1 := hmul_eq (by rw [heq])
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have hd : f₁.1 ∣ f₂.1 := (h1.2.2.prime.dvd_or_dvd ⟨f₁.1, hmul.symm⟩).elim id id
    exact eq_of_monic_of_associated h1.1 h2.1 (h1.2.2.associated_of_dvd h2.2.2 hd)
  let S : Finset (Additive (KerEvZero a h)) := (univ : Finset T).image emb
  refine ⟨S, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
    obtain ⟨f₁, -, rfl⟩ := mem_image.1 hx₁
    obtain ⟨f₂, -, rfl⟩ := mem_image.1 hx₂
    obtain ⟨f₃, -, rfl⟩ := mem_image.1 hx₃
    obtain ⟨f₄, -, rfl⟩ := mem_image.1 hx₄
    have hmul : f₁.1 * f₂.1 = f₃.1 * f₄.1 := hmul_eq hsum
    have h1 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₁.2).1
    have h2 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₂.2).1
    have h3 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₃.2).1
    have h4 := (mem_monicIrredFinset_iff F).1 (mem_filter.1 f₄.2).1
    rcases h1.2.2.prime.dvd_or_dvd ⟨f₂.1, hmul.symm⟩ with hd3 | hd4
    · have hf13 : f₁.1 = f₃.1 :=
        eq_of_monic_of_associated h1.1 h3.1 (h1.2.2.associated_of_dvd h3.2.2 hd3)
      have hf24 : f₂.1 = f₄.1 := mul_left_cancel₀ h3.1.ne_zero (by rwa [hf13] at hmul)
      left; exact ⟨congrArg emb (Subtype.ext hf13), congrArg emb (Subtype.ext hf24)⟩
    · have hf14 : f₁.1 = f₄.1 :=
        eq_of_monic_of_associated h1.1 h4.1 (h1.2.2.associated_of_dvd h4.2.2 hd4)
      have hf23 : f₂.1 = f₃.1 :=
        mul_left_cancel₀ h4.1.ne_zero (by rw [mul_comm f₃.1 f₄.1, hf14] at hmul; exact hmul)
      right; left; exact ⟨congrArg emb (Subtype.ext hf14), congrArg emb (Subtype.ext hf23)⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]

end Sidon

/-! ## Mixed-exponent and mixed-prime showcase families -/

section Showcases

/-- Helper: transport `ZMod a` to `ZMod b` along `a = b` as an additive equivalence. -/
private def zmodCastEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl _

private lemma zmodCastEquiv_comp {a b : ℕ} (h : a = b) (h' : b = a) (x : ZMod a) :
    zmodCastEquiv h' (zmodCastEquiv h x) = x := by subst h; rfl

private lemma zmodCastEquiv_map_add {a b : ℕ} (h : a = b) (x y : ZMod a) :
    zmodCastEquiv h (x + y) = zmodCastEquiv h x + zmodCastEquiv h y := by subst h; rfl

/-- Helper: an irreducible polynomial of degree `2` exists over every finite field `F`. -/
lemma exists_monic_irred_deg_two (F : Type*) [Field F] [Fintype F] :
    ∃ h : F[X], h.Monic ∧ h.natDegree = 2 ∧ Irreducible h := by
  have hb := card_monicIrred_two_ge F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < #(monicIrredFinset F 2) := by
    have : 2 ≤ Fintype.card F * (Fintype.card F - 1) := by
      have : 1 ≤ Fintype.card F - 1 := by omega
      exact Nat.mul_le_mul hq this
    omega
  obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
  exact ⟨h, (mem_monicIrredFinset_iff F).1 hh⟩

/-- Helper: no irreducible polynomial of degree `k` divides a nonzero polynomial `h` with
`h.natDegree < k`. -/
lemma not_dvd_of_natDegree_lt {F : Type*} [Field F] {f h : F[X]} (_hf : f ≠ 0) (hh : h ≠ 0)
    (hlt : h.natDegree < f.natDegree) : ¬ f ∣ h := fun hd =>
  not_le_of_gt hlt (natDegree_le_of_dvd hd hh)

/-- Helper: if `f` is irreducible of degree `k ≥ 2` and `h` is irreducible with
`0 < h.natDegree < k` and `h.coeff 0 ≠ 0`, then `IsCoprime f.reverse h`. -/
lemma isCoprime_reverse_of_irred_of_lt {F : Type*} [Field F] {f h : F[X]}
    (hf : Irreducible f) (hh : Irreducible h) (hf2 : 2 ≤ f.natDegree)
    (hh0 : h.coeff 0 ≠ 0) (hhpos : 0 < h.natDegree) (hlt : h.natDegree < f.natDegree) :
    IsCoprime f.reverse h := by
  have hfc0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hd : X ∣ f := X_dvd_iff.2 h0
    obtain ⟨q, hq⟩ := hd
    rcases hf.isUnit_or_isUnit hq with hXu | hqu
    · exact not_isUnit_X hXu
    · have hqd : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
      have : f.natDegree ≤ 1 := by
        rw [hq]; exact natDegree_mul_le.trans (by simp [hqd])
      omega
  refine (hh.coprime_iff_not_dvd.2 fun hd => ?_).symm
  obtain ⟨q, hq⟩ := hd
  have hrev := congrArg Polynomial.reverse hq
  rw [show f.reverse.reverse = f from normRecip_reverse F hfc0, reverse_mul_of_domain] at hrev
  have hhr_deg : h.reverse.natDegree = h.natDegree := by
    refine le_antisymm (reverse_natDegree_le h) (le_natDegree_of_ne_zero ?_)
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]; exact hh0
  rcases hf.isUnit_or_isUnit hrev with hhu | hqu
  · have : h.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hhu
    omega
  · have hqd : q.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
    have : f.natDegree ≤ h.natDegree := by
      rw [hrev]; exact natDegree_mul_le.trans (by rw [hhr_deg, hqd, add_zero])
    omega

/-- **Showcase 1 (`g = X³ · (X - 1)³` over `𝔽_{2^m}`, `k = 3`):**
for every `m ≥ 1`, `(ℤ / 4)^{2m} × (ℤ / (2^m - 1))²` (order `< 64 ^ m`) has a Babai–Sós Sidon set
`S` with `8 ^ m ≤ 12 * |S|` (in fact `8 ^ m - 2 · 2 ^ m ≤ 3 · |S|`, zero elements lost). -/
theorem exists_isBabaiSosSidon_pi_zmod_four_sq_prod_pred_sq (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (((Fin m → ZMod 4) × (Fin m → ZMod 4)) ×
        (ZMod (2 ^ m - 1) × ZMod (2 ^ m - 1))),
      S.IsBabaiSosSidon ∧ 8 ^ m ≤ 12 * #S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  set g₁ : F[X] := (X - C 0) ^ 3
  set g₂ : F[X] := (X - C 1) ^ 3
  set g : F[X] := g₁ * g₂
  have hcop01 : IsCoprime (X - C (0 : F)) (X - C 1) :=
    ⟨1, -1, by simp⟩
  have hcop : IsCoprime g₁ g₂ := hcop01.pow_left.pow_right
  have hg_deg : 2 * 3 ≤ g.natDegree := by
    have h1 : g₁.natDegree = 3 := by simp [g₁, natDegree_pow]
    have h2 : g₂.natDegree = 3 := by
      show ((X - C (1 : F)) ^ 3).natDegree = 3
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [show g = g₁ * g₂ from rfl, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)), h1, h2]
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_polyMod_units F (k := 3) hg_deg
  -- No degree-3 irreducible divides `g₁ * g₂` (its irreducible factors are linear).
  have hno_div : ∀ f ∈ monicIrredFinset F 3, ¬ f ∣ g := fun f hf hd => by
    have hm := (mem_monicIrredFinset_iff F).1 hf
    rcases hm.2.2.prime.dvd_or_dvd hd with h1 | h2
    · have hl : f ∣ X - C 0 := hm.2.2.prime.dvd_of_dvd_pow h1
      exact not_dvd_of_natDegree_lt hm.1.ne_zero (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C, hm.2.1]; omega) hl
    · have hl : f ∣ X - C 1 := hm.2.2.prime.dvd_of_dvd_pow h2
      exact not_dvd_of_natDegree_lt hm.1.ne_zero (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C, hm.2.1]; omega) hl
  have hfilt : (haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
      #((monicIrredFinset F 3).filter (fun f => IsCoprime f g))) = #(monicIrredFinset F 3) := by
    let := Classical.decPred (fun f : F[X] => IsCoprime f g)
    exact congrArg Finset.card (filter_isCoprime_eq_self_of_no_factor F hno_div)
  rw [hfilt] at hScard
  -- Decompose `Additive (PolyMod F g)ˣ ≃+ ((Fin m → ZMod 4)²) × (ZMod (2^m - 1))²`.
  obtain ⟨eU2⟩ : Nonempty (Additive (UnitSeries F 2) ≃+ (Fin m → ZMod 4)) := by
    obtain ⟨eu⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_two hFcard 2
    let T := (Icc 1 2).filter (fun i => ¬ 2 ∣ i)
    have h1 : (1 : ℕ) ∈ T := by decide
    have hmem : ∀ i : T, i.val = 1 := fun ⟨i, hi⟩ => by
      have : i ∈ ({1} : Finset ℕ) := by
        have heq : T = {1} := by decide
        rwa [← heq]
      simpa using this
    have hlog1 : 2 ^ (Nat.log 2 (2 / 1) + 1) = 4 := by decide
    exact ⟨eu.trans
      { toFun := fun f j => zmodCastEquiv hlog1 (f ⟨1, h1⟩ j)
        invFun := fun p i j => zmodCastEquiv (by rw [hmem i]; exact hlog1.symm) (p j)
        left_inv := fun f => funext fun i => funext fun j => by
          have heq : i = ⟨1, h1⟩ := Subtype.ext (hmem i); subst heq
          exact zmodCastEquiv_comp hlog1 _ _
        right_inv := fun p => funext fun j => zmodCastEquiv_comp _ hlog1 _
        map_add' := fun f g => funext fun j => by
          simp only [Pi.add_apply]; convert zmodCastEquiv_map_add hlog1 _ _ }⟩
  classical
  obtain ⟨eF⟩ := additiveEquivZMod_of_isCyclic (H := Fˣ) (by rw [Fintype.card_units, hFcard])
  let e1 : (PolyMod F g₁)ˣ ≃* Fˣ × UnitSeries F 2 := polyModPowSubUnitsEquiv 0 2
  let e2 : (PolyMod F g₂)ˣ ≃* Fˣ × UnitSeries F 2 := polyModPowSubUnitsEquiv 1 2
  let eAll : Additive (PolyMod F g)ˣ ≃+
      (((Fin m → ZMod 4) × (Fin m → ZMod 4)) × (ZMod (2 ^ m - 1) × ZMod (2 ^ m - 1))) :=
    { toFun := fun x =>
        let p := polyModUnitsEquivProd hcop (Additive.toMul x)
        let a := e1 p.1
        let b := e2 p.2
        ((eU2 (Additive.ofMul a.2), eU2 (Additive.ofMul b.2)),
         (eF (Additive.ofMul a.1), eF (Additive.ofMul b.1)))
      invFun := fun ⟨⟨u₁, u₂⟩, ⟨c₁, c₂⟩⟩ =>
        Additive.ofMul ((polyModUnitsEquivProd hcop).symm
          (e1.symm (Additive.toMul (eF.symm c₁), Additive.toMul (eU2.symm u₁)),
           e2.symm (Additive.toMul (eF.symm c₂), Additive.toMul (eU2.symm u₂))))
      left_inv := fun x => by
        simp [Prod.mk.eta]
      right_inv := fun ⟨⟨u₁, u₂⟩, ⟨c₁, c₂⟩⟩ => by
        simp
      map_add' := fun x y => by
        dsimp only [toMul_add, map_mul, Prod.fst_mul, Prod.snd_mul]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
          simp [map_add, ofMul_mul] }
  refine ⟨S.image eAll, hS.image_of_injective _ eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hScard]
  have hbnd := card_monicIrred_ge F (k := 3) (by norm_num)
  rw [hFcard, show 3 / 2 = 1 by norm_num, pow_one, ← pow_mul, mul_comm m 3, pow_mul] at hbnd
  have h2le : 2 * 2 ^ m ≤ 8 ^ m / 2 + 2 ^ m := by
    have h4 : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
    have hmul : 2 ^ m * 2 ^ m ≤ 4 ^ m := by rw [← mul_pow]; norm_num
    have : 2 * 2 ^ m ≤ 4 ^ m := by nlinarith
    have : 4 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
    omega
  have h3 : 2 * 2 ^ m ≤ (8 ^ m) * 3 / 4 := by
    have h1 : 2 ^ m * 4 ≤ 8 ^ m := by
      have : 4 ^ m * 2 ^ m = 8 ^ m := by rw [← mul_pow]; norm_num
      have h4m : 4 ≤ 4 ^ m := Nat.le_self_pow hm.ne' 4
      nlinarith
    omega
  rw [show (2 ^ 3 : ℕ) = 8 by norm_num] at hbnd
  omega

/-- **Showcase 2 (`g = X⁵ · h₂` over `𝔽_{2^m}`, `k = 3`, `ev₀ = 1`):**
for every `m ≥ 1`, `(ℤ / 8)^m × (ℤ / 2)^m × ℤ / (4^m - 1)` (order `16 ^ m · (4 ^ m - 1) < 64 ^ m`)
has a Babai–Sós Sidon set `S` with `8 ^ m ≤ 12 * |S|` (zero elements lost since `deg h₂ = 2 < 3`). -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_two_prod_four_pred (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (((Fin m → ZMod 8) × (Fin m → ZMod 2)) × ZMod (4 ^ m - 1)),
      S.IsBabaiSosSidon ∧ 8 ^ m ≤ 12 * #S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  obtain ⟨h₂, h₂m, h₂d, h₂i⟩ := exists_monic_irred_deg_two F
  have h₂_c0 : h₂.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h₂i (by omega)
  have hcop : IsCoprime (X : F[X]) h₂ :=
    (irreducible_X (R := F)).coprime_iff_not_dvd.2 fun hd => h₂_c0 (X_dvd_iff.1 hd)
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_kerEvZero F (a := 4) (k := 3) (h := h₂) (by norm_num) (by omega)
  have hfilt : (haveI := Classical.decPred (fun f : F[X] => IsCoprime f.reverse h₂)
      #((monicIrredFinset F 3).filter (fun f => IsCoprime f.reverse h₂))) =
      #(monicIrredFinset F 3) := by
    let := Classical.decPred (fun f : F[X] => IsCoprime f.reverse h₂)
    refine congrArg Finset.card ?_
    ext f
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hf
    have hf' := (mem_monicIrredFinset_iff F).1 hf
    exact isCoprime_reverse_of_irred_of_lt hf'.2.2 h₂i (by omega) h₂_c0 (by omega) (by omega)
  rw [hfilt] at hScard
  -- Decompose `KerEvZero 4 h₂ ≃* UnitSeries F 4 × (PolyMod F h₂)ˣ`
  obtain ⟨eU4⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_two hFcard 4
  let T4 := (Icc 1 4).filter (fun i => ¬ 2 ∣ i)
  have h1 : (1 : ℕ) ∈ T4 := by decide
  have h3 : (3 : ℕ) ∈ T4 := by decide
  have hlog1 : 2 ^ (Nat.log 2 (4 / 1) + 1) = 8 := by decide
  have hlog3 : 2 ^ (Nat.log 2 (4 / 3) + 1) = 2 := by decide
  have hmem : ∀ i : T4, i.val = 1 ∨ i.val = 3 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 3} : Finset ℕ) := by
      have heq : T4 = {1, 3} := by decide
      rwa [← heq]
    simpa using this
  let eOut4 : ((i : T4) → Fin m → ZMod (2 ^ (Nat.log 2 (4 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 8) × (Fin m → ZMod 2)) :=
    { toFun := fun f =>
        (fun j => zmodCastEquiv hlog1 (f ⟨1, h1⟩ j),
         fun j => zmodCastEquiv hlog3 (f ⟨3, h3⟩ j))
      invFun := fun p i j =>
        if hi : i.val = 1 then
          zmodCastEquiv (by rw [hi]; exact hlog1.symm) (p.1 j)
        else
          have hi3 : i.val = 3 := (hmem i).resolve_left hi
          zmodCastEquiv (by rw [hi3]; exact hlog3.symm) (p.2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastEquiv_comp hlog1 _ _
        · have heq : i = ⟨3, h3⟩ := Subtype.ext hi; subst heq
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastEquiv_comp hlog3 _ _
      right_inv := fun ⟨a, b⟩ =>
        Prod.ext (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastEquiv_comp _ hlog1 _)
          (funext fun _ => by dsimp only; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte]; exact zmodCastEquiv_comp _ hlog3 _)
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog3 _ _ }
  obtain ⟨eH⟩ := polyModIrredUnitsEquiv h₂i
  have hpow4 : (Fintype.card F) ^ h₂.natDegree = 4 ^ m := by
    rw [hFcard, h₂d, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  let eH' : Additive (PolyMod F h₂)ˣ ≃+ ZMod (4 ^ m - 1) :=
    eH.trans (zmodCastEquiv (by rw [hpow4]))
  let eAll : Additive (KerEvZero 4 h₂) ≃+
      (((Fin m → ZMod 8) × (Fin m → ZMod 2)) × ZMod (4 ^ m - 1)) :=
    (kerEvZeroEquivProd 4 hcop).toAdditive.trans
      (AddEquiv.prodCongr (eU4.trans eOut4) eH')
  refine ⟨S.image eAll, hS.image_of_injective _ eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hScard]
  have hbnd := card_monicIrred_ge F (k := 3) (by norm_num)
  rw [hFcard, show 3 / 2 = 1 by norm_num, pow_one, ← pow_mul, mul_comm m 3, pow_mul] at hbnd
  have h3 : 2 * 2 ^ m ≤ (8 ^ m) * 3 / 4 := by
    have h1 : 2 ^ m * 4 ≤ 8 ^ m := by
      have : 4 ^ m * 2 ^ m = 8 ^ m := by rw [← mul_pow]; norm_num
      have h4m : 4 ≤ 4 ^ m := Nat.le_self_pow hm.ne' 4
      nlinarith
    omega
  rw [show (2 ^ 3 : ℕ) = 8 by norm_num] at hbnd
  omega

/-- **Showcase 3 (`g = X⁵ · h₂` over `𝔽_{3^m}`, `k = 3`, `ev₀ = 1`):**
for every `m ≥ 1`, `(ℤ / 9)^m × (ℤ / 3)^{2m} × ℤ / (9^m - 1)` (order `< 27 ^ (2 m)`) has a
Babai–Sós Sidon set `S` with `27 ^ m ≤ 12 * |S|`. -/
theorem exists_isBabaiSosSidon_pi_zmod_nine_three_prod_nine_pred (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) × ZMod (9 ^ m - 1)),
      S.IsBabaiSosSidon ∧ 27 ^ m ≤ 12 * #S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 3 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 m hm.ne')
  obtain ⟨h₂, h₂m, h₂d, h₂i⟩ := exists_monic_irred_deg_two F
  have h₂_c0 : h₂.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h₂i (by omega)
  have hcop : IsCoprime (X : F[X]) h₂ :=
    (irreducible_X (R := F)).coprime_iff_not_dvd.2 fun hd => h₂_c0 (X_dvd_iff.1 hd)
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_kerEvZero F (a := 4) (k := 3) (h := h₂) (by norm_num) (by omega)
  have hfilt : (haveI := Classical.decPred (fun f : F[X] => IsCoprime f.reverse h₂)
      #((monicIrredFinset F 3).filter (fun f => IsCoprime f.reverse h₂))) =
      #(monicIrredFinset F 3) := by
    let := Classical.decPred (fun f : F[X] => IsCoprime f.reverse h₂)
    refine congrArg Finset.card ?_
    ext f
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hf
    have hf' := (mem_monicIrredFinset_iff F).1 hf
    exact isCoprime_reverse_of_irred_of_lt hf'.2.2 h₂i (by omega) h₂_c0 (by omega) (by omega)
  rw [hfilt] at hScard
  obtain ⟨eU4⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_three hFcard 4
  let T4 := (Icc 1 4).filter (fun i => ¬ 3 ∣ i)
  have h1 : (1 : ℕ) ∈ T4 := by decide
  have h2 : (2 : ℕ) ∈ T4 := by decide
  have h4 : (4 : ℕ) ∈ T4 := by decide
  have hlog1 : 3 ^ (Nat.log 3 (4 / 1) + 1) = 9 := by decide
  have hlog2 : 3 ^ (Nat.log 3 (4 / 2) + 1) = 3 := by decide
  have hlog4 : 3 ^ (Nat.log 3 (4 / 4) + 1) = 3 := by decide
  have hmem : ∀ i : T4, i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 2, 4} : Finset ℕ) := by
      have heq : T4 = {1, 2, 4} := by decide
      rwa [← heq]
    simpa using this
  let eOut4 : ((i : T4) → Fin m → ZMod (3 ^ (Nat.log 3 (4 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) :=
    { toFun := fun f =>
        (fun j => zmodCastEquiv hlog1 (f ⟨1, h1⟩ j),
         fun j => zmodCastEquiv hlog2 (f ⟨2, h2⟩ j),
         fun j => zmodCastEquiv hlog4 (f ⟨4, h4⟩ j))
      invFun := fun p i j =>
        if hi1 : i.val = 1 then
          zmodCastEquiv (by rw [hi1]; exact hlog1.symm) (p.1 j)
        else if hi2 : i.val = 2 then
          zmodCastEquiv (by rw [hi2]; exact hlog2.symm) (p.2.1 j)
        else
          have hi4 : i.val = 4 := ((hmem i).resolve_left hi1).resolve_left hi2
          zmodCastEquiv (by rw [hi4]; exact hlog4.symm) (p.2.2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastEquiv_comp hlog1 _ _
        · have heq : i = ⟨2, h2⟩ := Subtype.ext hi; subst heq
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastEquiv_comp hlog2 _ _
        · have heq : i = ⟨4, h4⟩ := Subtype.ext hi; subst heq
          simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceDIte]
          exact zmodCastEquiv_comp hlog4 _ _
      right_inv := fun ⟨a, b, c⟩ =>
        Prod.ext (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastEquiv_comp _ hlog1 _)
          (Prod.ext
            (funext fun _ => by dsimp only; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]; exact zmodCastEquiv_comp _ hlog2 _)
            (funext fun _ => by dsimp only; simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceDIte]; exact zmodCastEquiv_comp _ hlog4 _))
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_)
          (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog2 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog4 _ _ }
  obtain ⟨eH⟩ := polyModIrredUnitsEquiv h₂i
  have hpow9 : (Fintype.card F) ^ h₂.natDegree = 9 ^ m := by
    rw [hFcard, h₂d, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  let eH' : Additive (PolyMod F h₂)ˣ ≃+ ZMod (9 ^ m - 1) :=
    eH.trans (zmodCastEquiv (by rw [hpow9]))
  let eAll : Additive (KerEvZero 4 h₂) ≃+
      (((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) × ZMod (9 ^ m - 1)) :=
    (kerEvZeroEquivProd 4 hcop).toAdditive.trans
      (AddEquiv.prodCongr (eU4.trans eOut4) eH')
  refine ⟨S.image eAll, hS.image_of_injective _ eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hScard]
  have hbnd := card_monicIrred_ge F (k := 3) (by norm_num)
  rw [hFcard, show 3 / 2 = 1 by norm_num, pow_one, ← pow_mul, mul_comm m 3, pow_mul] at hbnd
  have h3 : 2 * 3 ^ m ≤ (27 ^ m) * 3 / 4 := by
    have h1 : 3 ^ m * 9 ≤ 27 ^ m := by
      have : 9 ^ m * 3 ^ m = 27 ^ m := by rw [← mul_pow]; norm_num
      have h9m : 9 ≤ 9 ^ m := Nat.le_self_pow hm.ne' 9
      nlinarith
    omega
  rw [show (3 ^ 3 : ℕ) = 27 by norm_num] at hbnd
  omega

/-- **Showcase 4 (`g = X⁴` over `𝔽_{3^m}`, `k = 2`):**
for every `m ≥ 1`, `(ℤ / 9)^m × (ℤ / 3)^m × ℤ / (3^m - 1)` (order `< 81 ^ m`) has a Babai–Sós
Sidon set `S` with `9 ^ m - 3 ^ m ≤ 2 * |S|` (zero elements lost). -/
theorem exists_isBabaiSosSidon_pi_zmod_nine_three_prod_three_pred (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (((Fin m → ZMod 9) × (Fin m → ZMod 3)) × ZMod (3 ^ m - 1)),
      S.IsBabaiSosSidon ∧ 9 ^ m - 3 ^ m ≤ 2 * #S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 3 ^ m :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 m hm.ne')
  set g : F[X] := (X - C 0) ^ 4
  have hg_deg : 2 * 2 ≤ g.natDegree := by
    simp [g, natDegree_pow]
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_polyMod_units F (k := 2) hg_deg
  have hno_div : ∀ f ∈ monicIrredFinset F 2, ¬ f ∣ g := fun f hf hd => by
    have hm := (mem_monicIrredFinset_iff F).1 hf
    have hl : f ∣ X - C 0 := hm.2.2.prime.dvd_of_dvd_pow hd
    exact not_dvd_of_natDegree_lt hm.1.ne_zero (X_sub_C_ne_zero _)
      (by rw [natDegree_X_sub_C, hm.2.1]; omega) hl
  have hfilt : (haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
      #((monicIrredFinset F 2).filter (fun f => IsCoprime f g))) = #(monicIrredFinset F 2) := by
    let := Classical.decPred (fun f : F[X] => IsCoprime f g)
    exact congrArg Finset.card (filter_isCoprime_eq_self_of_no_factor F hno_div)
  rw [hfilt] at hScard
  obtain ⟨eU3⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_three hFcard 3
  let T3 := (Icc 1 3).filter (fun i => ¬ 3 ∣ i)
  have h1 : (1 : ℕ) ∈ T3 := by decide
  have h2 : (2 : ℕ) ∈ T3 := by decide
  have hlog1 : 3 ^ (Nat.log 3 (3 / 1) + 1) = 9 := by decide
  have hlog2 : 3 ^ (Nat.log 3 (3 / 2) + 1) = 3 := by decide
  have hmem : ∀ i : T3, i.val = 1 ∨ i.val = 2 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 2} : Finset ℕ) := by
      have heq : T3 = {1, 2} := by decide
      rwa [← heq]
    simpa using this
  let eOut3 : ((i : T3) → Fin m → ZMod (3 ^ (Nat.log 3 (3 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 9) × (Fin m → ZMod 3)) :=
    { toFun := fun f =>
        (fun j => zmodCastEquiv hlog1 (f ⟨1, h1⟩ j),
         fun j => zmodCastEquiv hlog2 (f ⟨2, h2⟩ j))
      invFun := fun p i j =>
        if hi : i.val = 1 then
          zmodCastEquiv (by rw [hi]; exact hlog1.symm) (p.1 j)
        else
          have hi2 : i.val = 2 := (hmem i).resolve_left hi
          zmodCastEquiv (by rw [hi2]; exact hlog2.symm) (p.2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastEquiv_comp hlog1 _ _
        · have heq : i = ⟨2, h2⟩ := Subtype.ext hi; subst heq
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastEquiv_comp hlog2 _ _
      right_inv := fun ⟨a, b⟩ =>
        Prod.ext (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastEquiv_comp _ hlog1 _)
          (funext fun _ => by dsimp only; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]; exact zmodCastEquiv_comp _ hlog2 _)
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog2 _ _ }
  classical
  obtain ⟨eF⟩ := additiveEquivZMod_of_isCyclic (H := Fˣ) (by rw [Fintype.card_units, hFcard])
  let e1 : (PolyMod F g)ˣ ≃* Fˣ × UnitSeries F 3 := polyModPowSubUnitsEquiv 0 3
  let eAll : Additive (PolyMod F g)ˣ ≃+
      (((Fin m → ZMod 9) × (Fin m → ZMod 3)) × ZMod (3 ^ m - 1)) :=
    e1.toAdditive.trans (AddEquiv.prodComm.trans
      (AddEquiv.prodCongr (eU3.trans eOut3) eF))
  refine ⟨S.image eAll, hS.image_of_injective _ eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hScard]
  have hbnd := card_monicIrred_two_ge F
  rw [hFcard] at hbnd
  have hsq : 3 ^ m * 3 ^ m = 9 ^ m := by rw [← mul_pow]; norm_num
  have hsub : 3 ^ m * (3 ^ m - 1) = 9 ^ m - 3 ^ m := by
    rw [Nat.mul_sub, hsq, mul_one]
  rwa [hsub] at hbnd

/-- **Showcase 5 (`g = X⁶` over `𝔽_{5^m}`, `k = 3`):**
for every `m ≥ 1`, `(ℤ / 25)^m × ((ℤ / 5)^m)³ × ℤ / (5^m - 1)` (order `< 125 ^ (2 m)`) has a
Babai–Sós Sidon set `S` with `125 ^ m ≤ 100 * |S|` (zero elements lost). -/
theorem exists_isBabaiSosSidon_pi_zmod_25_five_prod_five_pred (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (((Fin m → ZMod 25) × (Fin 3 → Fin m → ZMod 5)) × ZMod (5 ^ m - 1)),
      S.IsBabaiSosSidon ∧ 125 ^ m ≤ 100 * #S := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let F := GaloisField 5 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 5 ^ m :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 5 m hm.ne')
  set g : F[X] := (X - C 0) ^ 6
  have hg_deg : 2 * 3 ≤ g.natDegree := by
    simp [g, natDegree_pow]
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_polyMod_units F (k := 3) hg_deg
  have hno_div : ∀ f ∈ monicIrredFinset F 3, ¬ f ∣ g := fun f hf hd => by
    have hm := (mem_monicIrredFinset_iff F).1 hf
    have hl : f ∣ X - C 0 := hm.2.2.prime.dvd_of_dvd_pow hd
    exact not_dvd_of_natDegree_lt hm.1.ne_zero (X_sub_C_ne_zero _)
      (by rw [natDegree_X_sub_C, hm.2.1]; omega) hl
  have hfilt : (haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
      #((monicIrredFinset F 3).filter (fun f => IsCoprime f g))) = #(monicIrredFinset F 3) := by
    let := Classical.decPred (fun f : F[X] => IsCoprime f g)
    exact congrArg Finset.card (filter_isCoprime_eq_self_of_no_factor F hno_div)
  rw [hfilt] at hScard
  obtain ⟨eU5⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_five hFcard 5
  let T5 := (Icc 1 5).filter (fun i => ¬ 5 ∣ i)
  have h1 : (1 : ℕ) ∈ T5 := by decide
  have h2 : (2 : ℕ) ∈ T5 := by decide
  have h3 : (3 : ℕ) ∈ T5 := by decide
  have h4 : (4 : ℕ) ∈ T5 := by decide
  have hlog1 : 5 ^ (Nat.log 5 (5 / 1) + 1) = 25 := by decide
  have hlog2 : 5 ^ (Nat.log 5 (5 / 2) + 1) = 5 := by decide
  have hlog3 : 5 ^ (Nat.log 5 (5 / 3) + 1) = 5 := by decide
  have hlog4 : 5 ^ (Nat.log 5 (5 / 4) + 1) = 5 := by decide
  have hmem : ∀ i : T5, i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 2, 3, 4} : Finset ℕ) := by
      have heq : T5 = {1, 2, 3, 4} := by decide
      rwa [← heq]
    simpa using this
  let idx : Fin 3 → T5 := fun
    | ⟨0, _⟩ => ⟨2, h2⟩
    | ⟨1, _⟩ => ⟨3, h3⟩
    | ⟨2, _⟩ => ⟨4, h4⟩
  have hidx_eq : ∀ r : Fin 3, 5 ^ (Nat.log 5 (5 / (idx r : ℕ)) + 1) = 5 := by
    intro r; fin_cases r <;> first | exact hlog2 | exact hlog3 | exact hlog4
  let eOut5 : ((i : T5) → Fin m → ZMod (5 ^ (Nat.log 5 (5 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 25) × (Fin 3 → Fin m → ZMod 5)) :=
    { toFun := fun f =>
        (fun j => zmodCastEquiv hlog1 (f ⟨1, h1⟩ j),
         fun r j => zmodCastEquiv (hidx_eq r) (f (idx r) j))
      invFun := fun p i j =>
        if hi1 : i.val = 1 then
          zmodCastEquiv (by rw [hi1]; exact hlog1.symm) (p.1 j)
        else if hi2 : i.val = 2 then
          zmodCastEquiv (by rw [hi2]; exact hlog2.symm) (p.2 0 j)
        else if hi3 : i.val = 3 then
          zmodCastEquiv (by rw [hi3]; exact hlog3.symm) (p.2 1 j)
        else
          have hi4 : i.val = 4 := (((hmem i).resolve_left hi1).resolve_left hi2).resolve_left hi3
          zmodCastEquiv (by rw [hi4]; exact hlog4.symm) (p.2 2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi | hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastEquiv_comp hlog1 _ _
        · have heq : i = ⟨2, h2⟩ := Subtype.ext hi; subst heq
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          convert zmodCastEquiv_comp hlog2 _ _
        · have heq : i = ⟨3, h3⟩ := Subtype.ext hi; subst heq
          simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
          convert zmodCastEquiv_comp hlog3 _ _
        · have heq : i = ⟨4, h4⟩ := Subtype.ext hi; subst heq
          simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
          convert zmodCastEquiv_comp hlog4 _ _
      right_inv := fun ⟨a, b⟩ =>
        Prod.ext
          (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastEquiv_comp _ hlog1 _)
          (funext fun r => funext fun _ => by
            fin_cases r <;> dsimp only [idx]
            · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]; convert zmodCastEquiv_comp _ hlog2 _; rfl
            · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
              convert zmodCastEquiv_comp _ hlog3 _; rfl
            · simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
                show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
              convert zmodCastEquiv_comp _ hlog4 _; rfl)
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_) (funext fun r => funext fun j => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastEquiv_map_add (hidx_eq r) _ _ }
  classical
  obtain ⟨eF⟩ := additiveEquivZMod_of_isCyclic (H := Fˣ) (by rw [Fintype.card_units, hFcard])
  let e1 : (PolyMod F g)ˣ ≃* Fˣ × UnitSeries F 5 := polyModPowSubUnitsEquiv 0 5
  let eAll : Additive (PolyMod F g)ˣ ≃+
      (((Fin m → ZMod 25) × (Fin 3 → Fin m → ZMod 5)) × ZMod (5 ^ m - 1)) :=
    e1.toAdditive.trans (AddEquiv.prodComm.trans
      (AddEquiv.prodCongr (eU5.trans eOut5) eF))
  refine ⟨S.image eAll, hS.image_of_injective _ eAll.injective, ?_⟩
  rw [card_image_of_injective _ eAll.injective, hScard]
  have hbnd := card_monicIrred_ge_one_percent F (k := 3) (by norm_num) (by norm_num)
  rw [hFcard, ← pow_mul, mul_comm m 3, pow_mul, show (5 ^ 3 : ℕ) = 125 by norm_num] at hbnd
  exact hbnd

end Showcases

/-! ## General 1% bounds and arbitrary-degree `U_a(F) × ℤ / (q^d - 1)` corollaries -/

section GeneralCorollaries

variable (F : Type*) [Field F] [Fintype F]

omit [Fintype F] in
/-- Surjection `(Fin g.natDegree → F) → PolyMod F g` for any nonzero `g ∈ F[X]`. -/
private lemma surj_polyMod_of_fin {g : F[X]} (hg : g ≠ 0) :
    Function.Surjective (fun c : Fin g.natDegree → F =>
      mkMod g (∑ i : Fin g.natDegree, C (c i) * X ^ (i : ℕ))) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let r : F[X] := p %ₘ (g * C g.leadingCoeff⁻¹)
  have hgm : (g * C g.leadingCoeff⁻¹).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hg)]
  have hgdeg : (g * C g.leadingCoeff⁻¹).natDegree = g.natDegree := by
    rw [natDegree_mul hg (C_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg))),
      natDegree_C, add_zero]
  refine ⟨fun i => r.coeff i, ?_⟩
  have hr_eq : (∑ i : Fin g.natDegree, C (r.coeff i) * X ^ (i : ℕ)) = r := by
    ext n
    change lcoeff F n (∑ i : Fin g.natDegree, C (r.coeff i) * X ^ (i : ℕ)) = r.coeff n
    rw [map_sum]
    simp only [lcoeff_apply]
    by_cases hn : n < g.natDegree
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i _ hi
        have hne : n ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hdeg0 : g.natDegree = 0
        · have : r = 0 := by
            rw [show r = p %ₘ (g * C g.leadingCoeff⁻¹) from rfl,
              modByMonic_eq_zero_iff_dvd hgm]
            have h1 : g * C g.leadingCoeff⁻¹ = 1 :=
              eq_one_of_monic_natDegree_zero hgm (by rw [hgdeg, hdeg0])
            rw [h1]; exact one_dvd p
          rw [this]; rfl
        · refine coeff_eq_zero_of_natDegree_lt ?_
          have hlt : r.degree < (g * C g.leadingCoeff⁻¹).degree :=
            degree_modByMonic_lt p hgm
          have h1 : r.natDegree < g.natDegree := by
            by_cases hr0 : r = 0
            · rw [hr0, natDegree_zero]; omega
            · rw [← hgdeg]
              rw [degree_eq_natDegree hr0, degree_eq_natDegree hgm.ne_zero] at hlt
              exact_mod_cast hlt
          omega
      · intro i _
        have hne : n ≠ (i : ℕ) := by omega
        simp [coeff_C_mul, coeff_X_pow, hne]
  dsimp only
  rw [hr_eq]
  symm
  change mkMod g p = mkMod g r
  rw [mkMod_eq_iff]
  have hdiv := modByMonic_add_div p (g * C g.leadingCoeff⁻¹)
  have : p - r = (g * C g.leadingCoeff⁻¹) * (p /ₘ (g * C g.leadingCoeff⁻¹)) := by
    linear_combination hdiv.symm
  rw [this]
  exact ⟨C g.leadingCoeff⁻¹ * (p /ₘ (g * C g.leadingCoeff⁻¹)), by ring⟩

/-- Upper bound `|PolyMod F g| ≤ q ^ g.natDegree` for any nonzero `g ∈ F[X]`. -/
lemma natCard_polyMod_le {g : F[X]} (hg : g ≠ 0) :
    Nat.card (PolyMod F g) ≤ (Fintype.card F) ^ g.natDegree := by
  calc Nat.card (PolyMod F g)
      ≤ Nat.card (Fin g.natDegree → F) := Nat.card_le_card_of_surjective _ (surj_polyMod_of_fin F hg)
    _ = (Fintype.card F) ^ g.natDegree := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Finiteness of `PolyMod F g` for any nonzero `g ∈ F[X]`. -/
lemma finite_polyMod {g : F[X]} (hg : g ≠ 0) : Finite (PolyMod F g) :=
  Finite.of_surjective _ (surj_polyMod_of_fin F hg)

/-- Upper bound `|(F[X] / (g))ˣ| ≤ q ^ g.natDegree` for any nonzero `g ∈ F[X]`. -/
lemma natCard_polyModUnits_le {g : F[X]} (hg : g ≠ 0) :
    Nat.card (PolyMod F g)ˣ ≤ (Fintype.card F) ^ g.natDegree := by
  have : Finite (PolyMod F g) := finite_polyMod F hg
  exact (Nat.card_le_card_of_injective (Units.val : (PolyMod F g)ˣ → PolyMod F g)
    Units.val_injective).trans (natCard_polyMod_le F hg)

/-- Upper bound `|KerEvZero a h| ≤ q ^ (a + h.natDegree)` when `IsCoprime X h`. -/
lemma natCard_kerEvZero_le {a : ℕ} {h : F[X]} (hcop : IsCoprime (X : F[X]) h) (hh : h ≠ 0) :
    Nat.card (KerEvZero a h) ≤ (Fintype.card F) ^ (a + h.natDegree) := by
  have e := kerEvZeroEquivProd a hcop
  have hU : Nat.card (UnitSeries F a) = (Fintype.card F) ^ a := by
    rw [Nat.card_congr (unitSeriesEquivFun F a), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin]
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]
  exact (Nat.mul_le_mul (le_of_eq hU) (natCard_polyModUnits_le F hh)).trans_eq (pow_add _ _ _).symm

/-- For `2 ≤ k ≤ 50`, `400 ≤ q ^ k`, and any nonzero `g ∈ F[X]` with `g.natDegree ≤ 2 * k + 1`,
at least `q ^ k / 100` monic irreducible degree-`k` polynomials are coprime to `g`. -/
lemma card_monicIrred_filter_isCoprime_ge_one_percent {k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50)
    (hqk : 400 ≤ (Fintype.card F) ^ k) {g : F[X]} (hg : g ≠ 0) (hdeg : g.natDegree ≤ 2 * k + 1) :
    (Fintype.card F) ^ k ≤
      100 * (haveI := Classical.decPred (fun f : F[X] => IsCoprime f g)
             #((monicIrredFinset F k).filter (fun f => IsCoprime f g))) := by
  classical
  have hloss := card_monicIrred_filter_isCoprime_ge F (by omega : 1 ≤ k) hg
  have hdiv2 : g.natDegree / k ≤ 2 := by
    have : g.natDegree < k * 3 := by omega
    have := Nat.div_lt_of_lt_mul this
    omega
  have hbnd := card_monicIrred_ge F (k := k) (by omega)
  set q := Fintype.card F
  have hsq : 20 * q ^ (k / 2) ≤ q ^ k := by
    have hpow : (q ^ (k / 2)) ^ 2 ≤ q ^ k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    nlinarith
  have hN : q ^ k + 200 ≤ 100 * #(monicIrredFinset F k) := by
    have hkN : k * (q ^ k + 200) ≤ k * (100 * #(monicIrredFinset F k)) := by
      calc k * (q ^ k + 200)
          = k * q ^ k + 200 * k := by ring
        _ ≤ k * q ^ k + 10000 := by omega
        _ ≤ k * q ^ k + 25 * q ^ k := by nlinarith
        _ = (k + 25) * q ^ k := by ring
        _ ≤ 75 * q ^ k := by nlinarith
        _ ≤ 100 * q ^ k - 200 * q ^ (k / 2) := by omega
        _ = 100 * (q ^ k - 2 * q ^ (k / 2)) := by omega
        _ ≤ 100 * (k * #(monicIrredFinset F k)) := by omega
        _ = k * (100 * #(monicIrredFinset F k)) := by ring
    exact Nat.le_of_mul_le_mul_left hkN (by omega)
  omega

/-- **General 1% Sidon theorem for `(F[X] / (g))ˣ`:** for `2 ≤ k ≤ 50`, `400 ≤ q ^ k`, and any
`g ∈ F[X]` with `2 * k ≤ g.natDegree ≤ 2 * k + 1`, `Additive (PolyMod F g)ˣ` has a Babai–Sós
Sidon set `S` with `q ^ k ≤ 100 * |S|`. -/
theorem exists_isBabaiSosSidon_polyMod_units_one_percent {k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50)
    (hqk : 400 ≤ (Fintype.card F) ^ k) {g : F[X]} (hlo : 2 * k ≤ g.natDegree)
    (hhi : g.natDegree ≤ 2 * k + 1) :
    ∃ S : Finset (Additive (PolyMod F g)ˣ),
      S.IsBabaiSosSidon ∧ (Fintype.card F) ^ k ≤ 100 * #S := by
  have hg : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hlo; omega
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_polyMod_units F hlo
  refine ⟨S, hS, ?_⟩
  rw [hcard]
  exact card_monicIrred_filter_isCoprime_ge_one_percent F hk2 hk50 hqk hg hhi

/-- **General 1% Sidon theorem for `KerEvZero a h`:** for `2 ≤ k ≤ 50`, `400 ≤ q ^ k`, and any
nonzero `h ∈ F[X]` with `a + h.natDegree = 2 * k`, `Additive (KerEvZero a h)` has a Babai–Sós
Sidon set `S` with `q ^ k ≤ 100 * |S|`. -/
theorem exists_isBabaiSosSidon_kerEvZero_one_percent {a k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50)
    (hqk : 400 ≤ (Fintype.card F) ^ k) {h : F[X]} (hh : h ≠ 0) (hdeg : a + h.natDegree = 2 * k) :
    ∃ S : Finset (Additive (KerEvZero a h)),
      S.IsBabaiSosSidon ∧ (Fintype.card F) ^ k ≤ 100 * #S := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_kerEvZero F hk2 hdeg
  refine ⟨S, hS, ?_⟩
  rw [hcard]
  have hhrev_ne : h.reverse ≠ 0 := fun h0 => by
    have := reverse_eq_zero.1 h0; exact hh this
  have hhrev_deg : h.reverse.natDegree ≤ 2 * k + 1 :=
    (reverse_natDegree_le h).trans (by omega)
  have hsub : (monicIrredFinset F k).filter (fun f => IsCoprime f h.reverse) ⊆
      (monicIrredFinset F k).filter (fun f => IsCoprime f.reverse h) := by
    intro f hf
    rw [mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    have hf' := (mem_monicIrredFinset_iff F).1 hf.1
    have hc0 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F hf'.2.2 (by omega)
    have hfr_irred : Irreducible f.reverse := by
      refine ⟨fun hu => ?_, fun u v huv => ?_⟩
      · have hfrd : f.reverse.natDegree = k := by
          refine le_antisymm ((reverse_natDegree_le f).trans hf'.2.1.le) (le_natDegree_of_ne_zero ?_)
          rw [← hf'.2.1, coeff_reverse, revAt_le le_rfl, Nat.sub_self]; exact hc0
        have := natDegree_eq_zero_of_isUnit hu; omega
      · have hrev := congrArg Polynomial.reverse huv
        rw [show f.reverse.reverse = f from normRecip_reverse F hc0, reverse_mul_of_domain] at hrev
        rcases hf'.2.2.isUnit_or_isUnit hrev with hur | hvr
        · left
          have hu0 : u.coeff 0 ≠ 0 := by
            intro h0
            have : f.reverse.coeff 0 = 0 := by rw [huv, mul_coeff_zero, h0, zero_mul]
            rw [show f.reverse.coeff 0 = 1 from normRecip_coeff_zero F hf'.1] at this
            exact one_ne_zero this
          exact isUnit_iff_degree_eq_zero.2 (by
            have h0 : u.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hur
            have h1 : u.natDegree = u.reverse.natDegree := by
              refine le_antisymm ?_ (reverse_natDegree_le u)
              have hre : u.reverse.reverse = u := normRecip_reverse F hu0
              calc u.natDegree = u.reverse.reverse.natDegree := by rw [hre]
                _ ≤ u.reverse.natDegree := reverse_natDegree_le u.reverse
            have hu_ne : u ≠ 0 := fun hz => by simp [hz] at hu0
            rw [degree_eq_natDegree hu_ne, h1, h0]; rfl)
        · right
          have hv0 : v.coeff 0 ≠ 0 := by
            intro h0
            have : f.reverse.coeff 0 = 0 := by rw [huv, mul_coeff_zero, h0, mul_zero]
            rw [show f.reverse.coeff 0 = 1 from normRecip_coeff_zero F hf'.1] at this
            exact one_ne_zero this
          exact isUnit_iff_degree_eq_zero.2 (by
            have h0 : v.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hvr
            have h1 : v.natDegree = v.reverse.natDegree := by
              refine le_antisymm ?_ (reverse_natDegree_le v)
              have hre : v.reverse.reverse = v := normRecip_reverse F hv0
              calc v.natDegree = v.reverse.reverse.natDegree := by rw [hre]
                _ ≤ v.reverse.natDegree := reverse_natDegree_le v.reverse
            have hv_ne : v ≠ 0 := fun hz => by simp [hz] at hv0
            rw [degree_eq_natDegree hv_ne, h1, h0]; rfl)
    exact hfr_irred.coprime_iff_not_dvd.2 fun hd => by
      obtain ⟨q, hq⟩ := hd
      have hrev := congrArg Polynomial.reverse hq
      rw [reverse_mul_of_domain, show f.reverse.reverse = f from normRecip_reverse F hc0] at hrev
      have hf_dvd : f ∣ h.reverse := ⟨q.reverse, hrev⟩
      exact (hf'.2.2.coprime_iff_not_dvd.1 hf.2) hf_dvd
  have hle : #((monicIrredFinset F k).filter (fun f => IsCoprime f h.reverse)) ≤
      #((monicIrredFinset F k).filter (fun f => IsCoprime f.reverse h)) :=
    Finset.card_le_card hsub
  have hbnd := card_monicIrred_filter_isCoprime_ge_one_percent F hk2 hk50 hqk hhrev_ne hhrev_deg
  omega

/-- Every finite field `F` admits a monic irreducible polynomial of any positive degree `d ≥ 1`. -/
lemma exists_monic_irred_of_pos {d : ℕ} (hd : 0 < d) :
    ∃ h : F[X], h.Monic ∧ h.natDegree = d ∧ Irreducible h := by
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨X - 1, monic_X_sub_C 1, natDegree_X_sub_C 1, irreducible_X_sub_C 1⟩
  · by_cases hd2 : d = 2
    · subst hd2; exact exists_monic_irred_deg_two F
    · have hd3 : 3 ≤ d := by omega
      have hbnd := card_monicIrred_ge F (k := d) (by omega)
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hlt : 2 * (Fintype.card F) ^ (d / 2) < (Fintype.card F) ^ d := by
        have hpow : (Fintype.card F) ^ 2 * (Fintype.card F) ^ (d / 2) ≤ (Fintype.card F) ^ d := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
        have h4 : 4 ≤ (Fintype.card F) ^ 2 := by nlinarith
        have hpos : 0 < (Fintype.card F) ^ (d / 2) := pow_pos Fintype.card_pos _
        nlinarith
      have hpos : 0 < #(monicIrredFinset F d) := by
        by_contra h0
        push Not at h0
        have : #(monicIrredFinset F d) = 0 := by omega
        rw [this, mul_zero, zero_add] at hbnd
        omega
      obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
      exact ⟨h, (mem_monicIrredFinset_iff F).1 hh⟩

/-- Every finite field `F` admits a monic irreducible polynomial `h` of any positive degree `d ≥ 1`
with `IsCoprime X h` (for `d = 1` we take `X - 1`; for `d ≥ 2`, `h.coeff 0 ≠ 0` by irreducibility). -/
lemma exists_monic_irred_coprime_X {d : ℕ} (hd : 0 < d) :
    ∃ h : F[X], h.Monic ∧ h.natDegree = d ∧ Irreducible h ∧ IsCoprime (X : F[X]) h := by
  obtain ⟨h, hm, hdeg, hirr⟩ := exists_monic_irred_of_pos F hd
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨X - 1, monic_X_sub_C 1, natDegree_X_sub_C 1, irreducible_X_sub_C 1, ?_⟩
    exact ⟨1, -1, by ring⟩
  · have hc0 : h.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F hirr (by omega)
    exact ⟨h, hm, hdeg, hirr,
      (irreducible_X (R := F)).coprime_iff_not_dvd.2 fun hX => hc0 (X_dvd_iff.1 hX)⟩

end GeneralCorollaries

end SidonPolyMod
