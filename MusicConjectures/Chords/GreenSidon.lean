/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import KnownResults.Combinatorics.Additive.SidonBox
public import KnownResults.Combinatorics.Additive.SidonClocksOfFour
public import KnownResults.Combinatorics.Additive.SidonCubeRoot
public import KnownResults.Combinatorics.Additive.SidonLargeSubgroup
public import KnownResults.Combinatorics.Additive.SidonNoteClock
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary
public import MusicConjectures.Chords.SidonClocksOfNine
public import MusicConjectures.Chords.SidonClocksOfTwentyFiveCone
public import MusicConjectures.Chords.SidonClocksOfTwentyFiveProd
public import MusicConjectures.Chords.SidonElliptic
public import MusicConjectures.Chords.SidonEllipticOdd
public import MusicConjectures.Chords.SidonGenusTwo
public import MusicConjectures.Chords.SidonGenusTwoChar2
public import MusicConjectures.Chords.SidonGenusTwoChar2Gen
public import MusicConjectures.Chords.SidonPolyMod
public import MusicConjectures.Chords.SidonTorus
public import MusicConjectures.Chords.SidonUnitSeries

/-!
# Green's problem 31 for abelian groups: the cases proved here

formal-conjectures states the question as `Green31.green_31.variants.abelian`
(`FormalConjectures/GreensOpenProblems/31.lean`): does every finite abelian group `G` have a Sidon
set `S` in the sense of Babai and Sós with `0.01 √|G| ≤ |S|`? The definition `IsGroupSidon` below is
taken from that file, which is under the Apache License 2.0 (header above). formal-conjectures is
not a dependency of this repository, so it is copied here.

`AbelianStatement G` is the statement for one group `G`, in the shape of formal-conjectures. The
question is whether it holds for every `G`, and that is open (B. Green, *100 open problems*, problem
31). Here it is proved for `G` when one of these holds:

* `|G| ≤ 562500000000` (`abelianStatement_of_card_le`);
* `|G|` is at most `1250` times the exponent of `G`, so every cyclic group
  (`abelianStatement_of_card_le_exponent`, `abelianStatement_zmod`);
* `G` is a product of at most `11` cyclic groups (`abelianStatement_of_addEquiv_pi_zmod`);
* `p x = 0` for every `x`, with `p ≤ 10000` prime (`abelianStatement_of_prime_nsmul`);
* `G` is `F × F` for a finite field `F` (`abelianStatement_of_addEquiv_prod_self`);
* `G` is a product `(ℤ / 4) ^ m` of clocks of four notes, through the Teichmüller set of Witt
  vectors of length two (`abelianStatement_of_addEquiv_pi_zmod_four`);
* `G` is a product `(ℤ / 9) ^ m` of clocks of nine notes, through half of the Teichmüller set in
  characteristic three (`abelianStatement_of_addEquiv_pi_zmod_nine`). This construction was not
  found in the literature;
* `G` maps onto `(ℤ / 4) ^ a` with `|G| ≤ 10000 · 4 ^ a`, so `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for
  `b ≤ 13` (`abelianStatement_of_surjective_pi_zmod_four`,
  `abelianStatement_of_addEquiv_pi_zmod_four_prod_two`);
* `G` maps onto `(ℤ / 9) ^ a` with `|G| ≤ 2500 · 9 ^ a`, so `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for
  `b ≤ 7` (`abelianStatement_of_surjective_pi_zmod_nine`,
  `abelianStatement_of_addEquiv_pi_zmod_nine_prod_three`);
* `G` has a subgroup isomorphic to `F × F` of index at most `10000`
  (`abelianStatement_of_addSubgroup_prod_self`);
* `G` has a subgroup `H` with `p x = 0` for all `x ∈ H` (for a prime `p`) and `p · |G| ≤ 10000 · |H|`,
  so `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for `a ≤ 12` and `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for `a ≤ 7`
  (`abelianStatement_of_addSubgroup_prime_nsmul`,
  `abelianStatement_of_addEquiv_pi_zmod_four_prod_two_of_le_twelve`,
  `abelianStatement_of_addEquiv_pi_zmod_nine_prod_three_of_le_seven`);
* `G` maps onto `ℤ / (p ^ m - 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) with
  `|G| ≤ 10000 · (p ^ m - 1) ^ 2` (split torus / hyperbola,
  `abelianStatement_of_surjective_zmod_pred_prod_pi`,
  `abelianStatement_of_addEquiv_zmod_pred_prod_pi`);
* `G` maps onto `ℤ / (p ^ m + 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) with
  `|G| ≤ 2500 · (p ^ m) ^ 2` (nonsplit torus / Cayley circle,
  `abelianStatement_of_surjective_zmod_succ_prod_pi`,
  `abelianStatement_of_addEquiv_zmod_succ_prod_pi`);
* `G` maps onto the elliptic generalised Jacobian `GenJacTwo W` (for any affine Weierstrass curve
  `W` over a finite field `F`) with `|G| ≤ 2500 · (|W.Point| - 1) ^ 2`
  (`abelianStatement_of_surjective_genJacTwo`, `abelianStatement_of_addEquiv_genJacTwo`);
* `G` maps onto the untwisted product `W.Point × F` (when `(|W.Point| : F) ≠ 0`) with
  `|G| ≤ 2500 · (|W.Point| - 1) ^ 2`
  (`abelianStatement_of_surjective_point_prod_field`,
  `abelianStatement_of_addEquiv_point_prod_field`);
* `G` maps onto `(ℤ / 25) ^ m` (`m ≥ 1`) with `|G| ≤ 144 · 25 ^ m`, so `(ℤ / 25) ^ m` and
  `(ℤ / 25) ^ m × (ℤ / 5) ^ b` for `b ≤ 3`
  (`abelianStatement_of_surjective_pi_zmod_twentyfive`,
  `abelianStatement_of_addEquiv_pi_zmod_twentyfive_prod_five`);
* `G` maps onto `(ℤ / 25) ^ m × (ℤ / 5) ^ 3` (`m ≥ 1`) with `|G| ≤ 4 · 25 ^ m · 125`, so
  `(ℤ / 25) ^ m × (ℤ / 5) ^ 3 × K` for `|K| ≤ 4`
  (`abelianStatement_of_surjective_pi_zmod_twentyfive_prod_five_cube`).

Cases 8, 9, 12, 13, 14, 15, 16 and 17 lift the Sidon set of the quotient along the map (Babai–Sós,
Corollary 5.7 p. 107). Cases 10 and 11 transfer a Sidon set from a subgroup (Babai–Sós, Corollary
5.7 p. 107). `abelianStatement_of` gathers the seventeen cases.

## Sources

* B. Green, *100 open problems*, problem 31.
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Definition 1.1 p. 102.
-/

@[expose] public section

namespace GreenSidon

open Finset

/-- A subset `S` of an abelian group is a Sidon set in the sense of Babai and Sós if
`a + b = c + d` with `a, b, c, d ∈ S` forces `(a, b) = (c, d)`, `(a, b) = (d, c)`, or `a = b` and
`c = d`. Taken from formal-conjectures (`Green31.IsGroupSidon`). -/
def IsGroupSidon {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ ⦃a b c d : G⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d)

/-- On finite sets, formal-conjectures' notion is `Finset.IsBabaiSosSidon`. -/
theorem isGroupSidon_coe_iff {G : Type*} [AddCommGroup G] {S : Finset G} :
    IsGroupSidon (S : Set G) ↔ S.IsBabaiSosSidon :=
  ⟨fun h _ ha _ hb _ hc _ hd e => h ha hb hc hd e,
    fun h _ _ _ _ ha hb hc hd e => h _ ha _ hb _ hc _ hd e⟩

/-- The statement of formal-conjectures' `green_31.variants.abelian` for one group `G`. -/
def AbelianStatement (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∃ S : Finset G, IsGroupSidon (S : Set G) ∧ 0.01 * Real.sqrt (Fintype.card G) ≤ S.card

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem abelianStatement_of_exists
    (h : ∃ S : Finset G, S.IsBabaiSosSidon ∧ 0.01 * √(Nat.card G : ℝ) ≤ #S) :
    AbelianStatement G := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, isGroupSidon_coe_iff.2 hS, by rwa [Nat.card_eq_fintype_card] at h⟩

/-- Every finite abelian group of order at most `562500000000`. -/
theorem abelianStatement_of_card_le (h : Fintype.card G ≤ 562500000000) : AbelianStatement G :=
  abelianStatement_of_exists (exists_isBabaiSosSidon_sqrt_le (by rwa [Nat.card_eq_fintype_card]))

/-- Every finite abelian group whose order is at most `1250` times its exponent. -/
theorem abelianStatement_of_card_le_exponent (h : Fintype.card G ≤ 1250 * AddMonoid.exponent G) :
    AbelianStatement G :=
  abelianStatement_of_exists
    (exists_isBabaiSosSidon_sqrt_le_of_exponent (by rwa [Nat.card_eq_fintype_card]))

/-- Every note clock. -/
theorem abelianStatement_zmod (n : ℕ) [NeZero n] : AbelianStatement (ZMod n) :=
  abelianStatement_of_exists (by simpa using ZMod.exists_isBabaiSosSidon_sqrt_le n)

/-- Every product of at most `11` cyclic groups. -/
theorem abelianStatement_of_addEquiv_pi_zmod {k : ℕ} (hk : k ≤ 11) (m : Fin k → ℕ)
    (e : G ≃+ ((i : Fin k) → ZMod (m i))) : AbelianStatement G :=
  abelianStatement_of_exists (exists_isBabaiSosSidon_sqrt_le_of_addEquiv_pi_zmod hk m e)

/-- Every finite abelian group with `p x = 0` for every `x`, for a prime `p ≤ 10000`. -/
theorem abelianStatement_of_prime_nsmul {p : ℕ} (hp : p.Prime) (hp' : p ≤ 10000)
    (hG : ∀ x : G, p • x = 0) : AbelianStatement G :=
  abelianStatement_of_exists (exists_isBabaiSosSidon_sqrt_le_of_prime_nsmul hp hp' hG)

/-- Every group `F × F` for a finite field `F`. -/
theorem abelianStatement_of_addEquiv_prod_self (F : Type*) [Field F] [Finite F] (e : G ≃+ F × F) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_prod_self_sqrt_le F
  have he : Function.Injective e.symm := e.symm.injective
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, Nat.card_congr e.toEquiv]
  have : 0 ≤ √(Nat.card (F × F) : ℝ) := Real.sqrt_nonneg _
  linarith

/-- Every product of clocks of four notes, `(ℤ / 4) ^ m`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_four {m : ℕ} (e : G ≃+ (Fin m → ZMod 4)) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_pi_zmod_four m
  have he : Function.Injective e.symm := e.symm.injective
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  have hc : Nat.card G = (2 ^ m) ^ 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ he, h, hc, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at this ⊢
  linarith

/-- Every product of clocks of nine notes, `(ℤ / 9) ^ m`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine {m : ℕ} (e : G ≃+ (Fin m → ZMod 9)) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_pi_zmod_nine m
  have he : Function.Injective e.symm := e.symm.injective
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  have hc : Nat.card G = (3 ^ m) ^ 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_image_of_injective _ he, hc, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have h' : (2 : ℝ) * #S = (3 : ℝ) ^ m + 1 := by exact_mod_cast h
  have : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  push_cast
  linarith

/-- A group that maps onto `(ℤ / 4) ^ a`, with at most `10000` elements over each element: the
Sidon set of `2 ^ a` elements lifts. -/
theorem abelianStatement_of_surjective_pi_zmod_four {a : ℕ} (f : G →+ (Fin a → ZMod 4))
    (hf : Function.Surjective f) (hG : Fintype.card G ≤ 10000 * 4 ^ a) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_pi_zmod_four a
  obtain ⟨T, hT, hcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hcard, h, Nat.card_eq_fintype_card]
  have h4 : ((10000 * 4 ^ a : ℕ) : ℝ) = (100 * 2 ^ a : ℝ) ^ 2 := by
    push_cast; rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]; norm_num
  have hle : √(Fintype.card G : ℝ) ≤ 100 * 2 ^ a := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * 2 ^ a), ← h4]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hG)
  push_cast
  linarith

/-- A group that maps onto `(ℤ / 9) ^ a`, with at most `2500` elements over each element: the
Sidon set of `(3 ^ a + 1) / 2` elements lifts. -/
theorem abelianStatement_of_surjective_pi_zmod_nine {a : ℕ} (f : G →+ (Fin a → ZMod 9))
    (hf : Function.Surjective f) (hG : Fintype.card G ≤ 2500 * 9 ^ a) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_pi_zmod_nine a
  obtain ⟨T, hT, hcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hcard, Nat.card_eq_fintype_card]
  have h9 : ((2500 * 9 ^ a : ℕ) : ℝ) = (50 * 3 ^ a : ℝ) ^ 2 := by
    push_cast; rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]; norm_num
  have hle : √(Fintype.card G : ℝ) ≤ 50 * 3 ^ a := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 50 * 3 ^ a), ← h9]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hG)
  have h' : (2 : ℝ) * #S = (3 : ℝ) ^ a + 1 := by exact_mod_cast h
  linarith

/-- Every group `(ℤ / 4) ^ a × (ℤ / 2) ^ b` with `b ≤ 13`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_four_prod_two {a b : ℕ} (hb : b ≤ 13)
    (e : G ≃+ (Fin a → ZMod 4) × (Fin b → ZMod 2)) : AbelianStatement G := by
  refine abelianStatement_of_surjective_pi_zmod_four ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
    (Prod.fst_surjective.comp e.surjective) ?_
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin, mul_comm]
  gcongr
  calc 2 ^ b ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) hb
    _ ≤ 10000 := by norm_num

/-- Every group `(ℤ / 9) ^ a × (ℤ / 3) ^ b` with `b ≤ 7`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine_prod_three {a b : ℕ} (hb : b ≤ 7)
    (e : G ≃+ (Fin a → ZMod 9) × (Fin b → ZMod 3)) : AbelianStatement G := by
  refine abelianStatement_of_surjective_pi_zmod_nine ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
    (Prod.fst_surjective.comp e.surjective) ?_
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin, mul_comm]
  gcongr
  calc 3 ^ b ≤ 3 ^ 7 := Nat.pow_le_pow_right (by norm_num) hb
    _ ≤ 2500 := by norm_num

/-- A group containing a subgroup isomorphic to `F × F` (for a finite field `F`) of index at most
`10000`. -/
theorem abelianStatement_of_addSubgroup_prod_self (F : Type*) [Field F] [Finite F]
    (H : AddSubgroup G) (e : H ≃+ F × F) (hG : Fintype.card G ≤ 10000 * Nat.card H) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_prod_self_sqrt_le F
  have he : Function.Injective e.symm := e.symm.injective
  have hc : (1 : ℝ) * √(Nat.card H : ℝ) ≤ #(S.image e.symm) := by
    rw [one_mul, card_image_of_injective _ he, Nat.card_congr e.toEquiv]
    exact h
  obtain ⟨T, hT, -, hbound⟩ :=
    exists_isBabaiSosSidon_of_addSubgroup H (hS.image_of_injective e.symm he) hc
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  have hidx : H.index ≤ 10000 := by
    have hm : Nat.card H * H.index = Fintype.card G := by
      rw [H.card_mul_index, Nat.card_eq_fintype_card]
    have hpos : 0 < Nat.card H := Nat.card_pos
    nlinarith
  have hsq : √(H.index : ℝ) ≤ 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hidx)
  have hpos : 0 < √(H.index : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero H.index_ne_zero_of_finite))
  have hcoef : (0.01 : ℝ) ≤ 1 / √(H.index : ℝ) := by
    rw [le_div_iff₀ hpos]; linarith
  calc (0.01 : ℝ) * √(Nat.card G : ℝ)
      ≤ (1 / √(H.index : ℝ)) * √(Nat.card G : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ ≤ #T := hbound

/-- A group containing a subgroup `H` with `p x = 0` for every `x ∈ H` (for a prime `p`) such that
`p · |G| ≤ 10000 · |H|`. -/
theorem abelianStatement_of_addSubgroup_prime_nsmul {p : ℕ} (hp : p.Prime) (H : AddSubgroup G)
    (hH : ∀ x : H, p • x = 0) (hG : p * Fintype.card G ≤ 10000 * Nat.card H) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_of_prime_nsmul hp hH
  refine abelianStatement_of_exists
    ⟨S.image H.subtype, hS.image_of_injective _ H.subtype_injective, ?_⟩
  rw [card_image_of_injective _ H.subtype_injective, Nat.card_eq_fintype_card]
  have hle : Fintype.card G ≤ (100 * #S) ^ 2 := by
    have : p * Fintype.card G ≤ p * (100 * #S) ^ 2 := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hsqrt : √(Fintype.card G : ℝ) ≤ 100 * #S :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  linarith

/-- Every group `(ℤ / 4) ^ a × (ℤ / 2) ^ b` with `a ≤ 12` (for any `b`): the `2`-torsion
subgroup `(ℤ / 2) ^ (a + b)` has index `2 ^ a`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_four_prod_two_of_le_twelve {a b : ℕ} (ha : a ≤ 12)
    (e : G ≃+ (Fin a → ZMod 4) × (Fin b → ZMod 2)) : AbelianStatement G := by
  let ι : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩
  have hι : Function.Injective ι := by
    intro x y h; revert x y h; decide
  let g : (Fin a → ZMod 2) × (Fin b → ZMod 2) →+ (Fin a → ZMod 4) × (Fin b → ZMod 2) :=
    AddMonoidHom.mk' (fun x => (fun i => ι (x.1 i), x.2)) (by intro x y; ext i <;> simp)
  let f : (Fin a → ZMod 2) × (Fin b → ZMod 2) →+ G := e.symm.toAddMonoidHom.comp g
  have hf : Function.Injective f := by
    intro x y h
    have h' : (fun i => ι (x.1 i), x.2) = (fun i => ι (y.1 i), y.2) := e.symm.injective h
    rcases Prod.mk.inj h' with ⟨h1, h2⟩
    exact Prod.ext (funext fun i => hι (congrFun h1 i)) h2
  refine abelianStatement_of_addSubgroup_prime_nsmul Nat.prime_two f.range ?_ ?_
  · rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    change 2 • f x = 0
    rw [← map_nsmul]
    have hx : 2 • x = 0 := by
      ext i
      · change (2 : ℕ) • x.1 i = 0; simp [nsmul_eq_mul, (by decide : (2 : ZMod 2) = 0)]
      · change (2 : ℕ) • x.2 i = 0; simp [nsmul_eq_mul, (by decide : (2 : ZMod 2) = 0)]
    rw [hx, map_zero]
  · have hcard : Nat.card f.range = 2 ^ a * 2 ^ b := by
      rw [Nat.card_congr
        (Equiv.ofBijective (AddMonoidHom.rangeRestrict f) ⟨fun _ _ h => hf (congrArg Subtype.val h),
          AddMonoidHom.rangeRestrict_surjective f⟩).symm,
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Fintype.card_fin]
    rw [hcard, Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    have h12 : 2 * 2 ^ a ≤ 10000 :=
      calc 2 * 2 ^ a ≤ 2 * 2 ^ 12 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) ha)
        _ ≤ 10000 := by norm_num
    have h4 : 4 ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
    calc 2 * (4 ^ a * 2 ^ b) = (2 * 2 ^ a) * (2 ^ a * 2 ^ b) := by rw [h4]; ring
      _ ≤ 10000 * (2 ^ a * 2 ^ b) := Nat.mul_le_mul_right _ h12

/-- Every group `(ℤ / 9) ^ a × (ℤ / 3) ^ b` with `a ≤ 7` (for any `b`): the `3`-torsion
subgroup `(ℤ / 3) ^ (a + b)` has index `3 ^ a`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine_prod_three_of_le_seven {a b : ℕ} (ha : a ≤ 7)
    (e : G ≃+ (Fin a → ZMod 9) × (Fin b → ZMod 3)) : AbelianStatement G := by
  let ι : ZMod 3 →+ ZMod 9 := ZMod.lift 3 ⟨zmultiplesHom (ZMod 9) 3, by decide⟩
  have hι : Function.Injective ι := by
    intro x y h; revert x y h; decide
  let g : (Fin a → ZMod 3) × (Fin b → ZMod 3) →+ (Fin a → ZMod 9) × (Fin b → ZMod 3) :=
    AddMonoidHom.mk' (fun x => (fun i => ι (x.1 i), x.2)) (by intro x y; ext i <;> simp)
  let f : (Fin a → ZMod 3) × (Fin b → ZMod 3) →+ G := e.symm.toAddMonoidHom.comp g
  have hf : Function.Injective f := by
    intro x y h
    have h' : (fun i => ι (x.1 i), x.2) = (fun i => ι (y.1 i), y.2) := e.symm.injective h
    rcases Prod.mk.inj h' with ⟨h1, h2⟩
    exact Prod.ext (funext fun i => hι (congrFun h1 i)) h2
  refine abelianStatement_of_addSubgroup_prime_nsmul Nat.prime_three f.range ?_ ?_
  · rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    change 3 • f x = 0
    rw [← map_nsmul]
    have hx : 3 • x = 0 := by
      ext i
      · change (3 : ℕ) • x.1 i = 0; simp [nsmul_eq_mul, (by decide : (3 : ZMod 3) = 0)]
      · change (3 : ℕ) • x.2 i = 0; simp [nsmul_eq_mul, (by decide : (3 : ZMod 3) = 0)]
    rw [hx, map_zero]
  · have hcard : Nat.card f.range = 3 ^ a * 3 ^ b := by
      rw [Nat.card_congr
        (Equiv.ofBijective (AddMonoidHom.rangeRestrict f) ⟨fun _ _ h => hf (congrArg Subtype.val h),
          AddMonoidHom.rangeRestrict_surjective f⟩).symm,
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Fintype.card_fin]
    rw [hcard, Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    have h7 : 3 * 3 ^ a ≤ 10000 :=
      calc 3 * 3 ^ a ≤ 3 * 3 ^ 7 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) ha)
        _ ≤ 10000 := by norm_num
    have h9 : 9 ^ a = 3 ^ a * 3 ^ a := by rw [← mul_pow]; norm_num
    calc 3 * (9 ^ a * 3 ^ b) = (3 * 3 ^ a) * (3 ^ a * 3 ^ b) := by rw [h9]; ring
      _ ≤ 10000 * (3 ^ a * 3 ^ b) := Nat.mul_le_mul_right _ h7

/-- A group that maps onto `ℤ / (p ^ m - 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`), with
`|G| ≤ 10000 · (p ^ m - 1) ^ 2`: the hyperbola Sidon set of `p ^ m - 1` elements lifts. -/
theorem abelianStatement_of_surjective_zmod_pred_prod_pi {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (f : G →+ ZMod (p ^ m - 1) × (Fin m → ZMod p)) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 10000 * (p ^ m - 1) ^ 2) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_zmod_pred_prod_pi p m hp hm
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, hcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 100 * ((p ^ m - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      exact_mod_cast (show Fintype.card G ≤ (100 * (p ^ m - 1)) ^ 2 by nlinarith)⟩
  linarith

/-- Every group `ℤ / (p ^ m - 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`). -/
theorem abelianStatement_of_addEquiv_zmod_pred_prod_pi {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (e : G ≃+ ZMod (p ^ m - 1) × (Fin m → ZMod p)) : AbelianStatement G := by
  have : NeZero (p ^ m - 1) := ⟨by
    have := one_lt_pow₀ hp.one_lt hm.ne'; omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine abelianStatement_of_surjective_zmod_pred_prod_pi hp hm e.toAddMonoidHom e.surjective ?_
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  have hq : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp.two_le
      _ ≤ p ^ m := le_self_pow₀ hp.one_lt.le hm.ne'
  have h1 : p ^ m ≤ 2 * (p ^ m - 1) := by omega
  nlinarith

/-- A group that maps onto `ℤ / (p ^ m + 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`), with
`|G| ≤ 2500 · (p ^ m) ^ 2`: the Cayley-circle Sidon set of at least `p ^ m / 2` elements lifts. -/
theorem abelianStatement_of_surjective_zmod_succ_prod_pi {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (f : G →+ ZMod (p ^ m + 1) × (Fin m → ZMod p)) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 2500 * (p ^ m) ^ 2) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_zmod_succ_prod_pi p m hp hm
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 50 * ((p ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      exact_mod_cast (show Fintype.card G ≤ (50 * p ^ m) ^ 2 by nlinarith)⟩
  have h' : ((p ^ m : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `ℤ / (p ^ m + 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`). -/
theorem abelianStatement_of_addEquiv_zmod_succ_prod_pi {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (e : G ≃+ ZMod (p ^ m + 1) × (Fin m → ZMod p)) : AbelianStatement G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine abelianStatement_of_surjective_zmod_succ_prod_pi hp hm e.toAddMonoidHom e.surjective ?_
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  have hq : 1 ≤ p ^ m := pow_pos hp.pos m
  nlinarith

/-- A group that maps onto the elliptic generalised Jacobian `GenJacTwo W` (for any affine
Weierstrass curve `W` over a finite field `F`), with `|G| ≤ 2500 · (|W.Point| - 1) ^ 2`. -/
theorem abelianStatement_of_surjective_genJacTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    (f : G →+ WeierstrassCurve.Affine.GenJacTwo W)
    (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := WeierstrassCurve.Affine.exists_isBabaiSosSidon_genJacTwo W
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 50 * ((Fintype.card W.Point - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      exact_mod_cast (show Fintype.card G ≤ (50 * (Fintype.card W.Point - 1)) ^ 2 by nlinarith)⟩
  have h' : ((Fintype.card W.Point - 1 : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group isomorphic to `GenJacTwo W` with `|F| · |W.Point| ≤ 2500 · (|W.Point| - 1) ^ 2`
(holds for every nonsingular curve over `𝔽_q` with `q ≥ 3` by Hasse's bound). -/
theorem abelianStatement_of_addEquiv_genJacTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    (e : G ≃+ WeierstrassCurve.Affine.GenJacTwo W)
    (hG : Fintype.card F * Fintype.card W.Point ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) :
    AbelianStatement G := by
  refine abelianStatement_of_surjective_genJacTwo W e.toAddMonoidHom e.surjective ?_
  rwa [Fintype.card_congr e.toEquiv, WeierstrassCurve.Affine.GenJacTwo.card, mul_comm]

/-- A group that maps onto the untwisted product `W.Point × F` (for any affine Weierstrass curve `W`
over a finite field `F` with `(|W.Point| : F) ≠ 0`), with `|G| ≤ 2500 · (|W.Point| - 1) ^ 2`. -/
theorem abelianStatement_of_surjective_point_prod_field {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    (hcard : (Fintype.card W.Point : F) ≠ 0) (f : G →+ W.Point × F)
    (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hScard⟩ :=
    WeierstrassCurve.Affine.exists_isBabaiSosSidon_point_prod_field W hcard
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 50 * ((Fintype.card W.Point - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      exact_mod_cast (show Fintype.card G ≤ (50 * (Fintype.card W.Point - 1)) ^ 2 by nlinarith)⟩
  have h' : ((Fintype.card W.Point - 1 : ℕ) : ℝ) ≤ 2 * (#S : ℝ) := by exact_mod_cast hScard
  linarith

/-- Every group isomorphic to `W.Point × F` (`(|W.Point| : F) ≠ 0`) with
`|F| · |W.Point| ≤ 2500 · (|W.Point| - 1) ^ 2`. -/
theorem abelianStatement_of_addEquiv_point_prod_field {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    (hcard : (Fintype.card W.Point : F) ≠ 0) (e : G ≃+ W.Point × F)
    (hG : Fintype.card F * Fintype.card W.Point ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) :
    AbelianStatement G := by
  refine abelianStatement_of_surjective_point_prod_field W hcard e.toAddMonoidHom e.surjective ?_
  rwa [Fintype.card_congr e.toEquiv, Fintype.card_prod, mul_comm]

/-- A non-split mixed-exponent elliptic corollary (all primes `p`): under the hypotheses of
`WeierstrassCurve.Affine.genJacTwo_addEquiv_of_unique_p_torsion`, there is a subgroup
`B ≤ W.Point` of order `M` such that any group mapping onto `B × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)`
with `|G| ≤ 2500 · (p ^ r * M - 1) ^ 2` satisfies `AbelianStatement G`. -/
theorem abelianStatement_of_surjective_genJacTwo_prime {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    {p m r M : ℕ} (hp : p.Prime) [CharP F p]
    (hFcard : Fintype.card F = p ^ m) (hcard : Fintype.card W.Point = p ^ r * M)
    (hndvd : ¬ p ∣ M) {P₀ : W.Point} (hP0_ne : P₀ ≠ 0) (hpP0 : p • P₀ = 0)
    (huniq : ∀ P : W.Point, p • P = 0 → P ∈ AddSubgroup.zmultiples P₀)
    (hlift : (p • (⟨P₀, 0⟩ : WeierstrassCurve.Affine.GenJacTwo W)).val ≠ 0)
    (hG : Fintype.card G ≤ 2500 * (p ^ r * M - 1) ^ 2) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      ∀ (f : G →+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)),
        Function.Surjective f → AbelianStatement G := by
  obtain ⟨B, hB, hr, ⟨e⟩⟩ :=
    WeierstrassCurve.Affine.genJacTwo_addEquiv_of_unique_p_torsion W hp hFcard hcard hndvd
      hP0_ne hpP0 huniq hlift
  refine ⟨B, hB, hr, fun f hf => abelianStatement_of_surjective_genJacTwo W
    (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf) (by rwa [hcard])⟩

/-- An ordinary characteristic-`2` elliptic corollary: for any curve
`y² + a₁ x y = x³ + a₂ x² + a₆` (`a₁ ≠ 0`, `a₆ ≠ 0`) over `𝔽_{2^m}` with
`|W.Point| = 2 ^ r * M` (`M` odd), there is an odd-order subgroup `B ≤ W.Point` of order `M`
such that any group mapping onto `B × ℤ / 2 ^ (r + 1) × (ℤ / 2) ^ (m - 1)` with
`|G| ≤ 2500 · (2 ^ r * M - 1) ^ 2` satisfies `AbelianStatement G`. -/
theorem abelianStatement_of_char2_ordinary {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    [CharP F 2] {m r M : ℕ} (hFcard : Fintype.card F = 2 ^ m)
    (ha₁ : W.a₁ ≠ 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ ≠ 0)
    (hcard : Fintype.card W.Point = 2 ^ r * M) (hM : Odd M)
    (hG : Fintype.card G ≤ 2500 * (2 ^ r * M - 1) ^ 2) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      ∀ (f : G →+ B × ZMod (2 ^ (r + 1)) × (Fin (m - 1) → ZMod 2)),
        Function.Surjective f → AbelianStatement G := by
  obtain ⟨B, hB, hr, ⟨e⟩⟩ :=
    WeierstrassCurve.Affine.char2_ordinary_genJacTwo_addEquiv W hFcard ha₁ ha₃ ha₄ ha₆ hcard hM
  refine ⟨B, hB, hr, fun f hf => abelianStatement_of_surjective_genJacTwo W
    (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf) (by rwa [hcard])⟩

/-- An ordinary characteristic-`3` elliptic corollary: for any curve with `W.b₂ ≠ 0` over `𝔽_{3^m}`
and `|W.Point| = 3 ^ r * M` (`1 ≤ r`, `¬ 3 ∣ M`), there is a subgroup `B ≤ W.Point` of order `M`
such that any group mapping onto `B × ℤ / 3 ^ (r + 1) × (ℤ / 3) ^ (m - 1)` with
`|G| ≤ 2500 · (3 ^ r * M - 1) ^ 2` satisfies `AbelianStatement G`. -/
theorem abelianStatement_of_char3_ordinary {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [Fintype W.Point] [DecidableEq W.Point]
    [CharP F 3] {m r M : ℕ} (hFcard : Fintype.card F = 3 ^ m)
    (hb₂ : W.b₂ ≠ 0) (hcard : Fintype.card W.Point = 3 ^ r * M) (hr : 1 ≤ r)
    (hndvd : ¬ 3 ∣ M) (hG : Fintype.card G ≤ 2500 * (3 ^ r * M - 1) ^ 2) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      ∀ (f : G →+ B × ZMod (3 ^ (r + 1)) × (Fin (m - 1) → ZMod 3)),
        Function.Surjective f → AbelianStatement G := by
  obtain ⟨B, hB, hr', ⟨e⟩⟩ :=
    WeierstrassCurve.Affine.char3_ordinary_genJacTwo_addEquiv W hFcard hb₂ hcard hr hndvd
  refine ⟨B, hB, hr', fun f hf => abelianStatement_of_surjective_genJacTwo W
    (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf) (by rwa [hcard])⟩

/-- An odd-characteristic elliptic corollary (every odd prime `p ≥ 3`): for any elliptic curve
`W` (`[W.IsElliptic]`) over `𝔽_{p^m}` with `|W.Point| = p ^ r * M` (`1 ≤ r`, `¬ p ∣ M`), there is
a subgroup `B ≤ W.Point` of order `M` such that any group mapping onto
`B × ℤ / p ^ (r + 1) × (ℤ / p) ^ (m - 1)` with `|G| ≤ 2500 · (p ^ r * M - 1) ^ 2` satisfies
`AbelianStatement G`. -/
theorem abelianStatement_of_odd_prime {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    [Fintype W.Point] [DecidableEq W.Point] {p m r M : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    [CharP F p] (hFcard : Fintype.card F = p ^ m) (hcard : Fintype.card W.Point = p ^ r * M)
    (hr : 1 ≤ r) (hndvd : ¬ p ∣ M) (hG : Fintype.card G ≤ 2500 * (p ^ r * M - 1) ^ 2) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      ∀ (f : G →+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)),
        Function.Surjective f → AbelianStatement G := by
  obtain ⟨B, hB, hr', ⟨e⟩⟩ :=
    WeierstrassCurve.Affine.odd_prime_genJacTwo_addEquiv W hp hp_odd hFcard hcard hr hndvd
  refine ⟨B, hB, hr', fun f hf => abelianStatement_of_surjective_genJacTwo W
    (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf) (by rwa [hcard])⟩

/-- Mixed-exponent truncated-power-series corollary (`SidonUnitSeries`): for every prime `p`,
every `m : ℕ`, and every `2 ≤ k ≤ 50`, any group `G` that maps onto
`∏_{1 ≤ i ≤ 2k, p ∤ i} (ℤ / p ^ (Nat.log p (2k / i) + 1)) ^ m` with `|G| ≤ p ^ (2 * k * m)`
(in particular the group itself!) satisfies `AbelianStatement G`. -/
theorem abelianStatement_of_surjective_unitSeries_pi {p m k : ℕ} (hp : p.Prime)
    (hk2 : 2 ≤ k) (hk50 : k ≤ 50)
    (f : G →+ ((i : (Finset.Icc 1 (2 * k)).filter (fun i => ¬ p ∣ i)) →
      Fin m → ZMod (p ^ (Nat.log p (2 * k / (i : ℕ)) + 1))))
    (hf : Function.Surjective f) (hG : Fintype.card G ≤ p ^ (2 * k * m)) :
    AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_unitSeries_pi hp hk2 hk50
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ ((p ^ (k * m) : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : Fintype.card G ≤ (p ^ (k * m)) ^ 2 := by
        calc Fintype.card G ≤ p ^ (2 * k * m) := hG
          _ = (p ^ (k * m)) ^ 2 := by rw [← pow_mul]; ring_nf
      exact_mod_cast this⟩
  have h' : ((p ^ (k * m) : ℕ) : ℝ) ≤ 100 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 8)^m × (ℤ / 2)^m` (`m ≥ 1`) satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_eight_prod_two {m : ℕ} (hm : 0 < m)
    (e : G ≃+ (Fin m → ZMod 8) × (Fin m → ZMod 2)) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_pi_zmod_eight_prod_two m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ZMod.card, Fintype.card_fin]
  have hcardG : (8 ^ m * 2 ^ m : ℕ) = (4 ^ m) ^ 2 := by
    rw [← mul_pow, ← pow_mul]; norm_num
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hsq : √((8 ^ m * 2 ^ m : ℕ) : ℝ) = ((4 ^ m : ℕ) : ℝ) := by
    rw [hcardG, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hsq]
  have h4 : 2 * 2 ^ m ≤ 4 ^ m := by
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
    calc 2 * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h2
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  have h' : ((4 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by
    exact_mod_cast (by omega : 4 ^ m ≤ 4 * #S)
  linarith

/-- Every group `(ℤ / 9)^m × (ℤ / 3)^m × (ℤ / 3)^m` (`m ≥ 1`) satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine_prod_three_unitSeries {m : ℕ} (hm : 0 < m)
    (e : G ≃+ (Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_pi_zmod_nine_prod_three m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  have hcardG : (9 ^ m * (3 ^ m * 3 ^ m) : ℕ) = (9 ^ m) ^ 2 := by
    rw [← mul_pow, show (3 * 3 : ℕ) = 9 by norm_num, sq]
  have hsq : √((9 ^ m * (3 ^ m * 3 ^ m) : ℕ) : ℝ) = ((9 ^ m : ℕ) : ℝ) := by
    rw [hcardG, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hsq]
  have h9 : 2 * 3 ^ m ≤ 9 ^ m := by
    have h3 : 2 ≤ 3 ^ m := le_trans (by norm_num) (Nat.le_self_pow hm.ne' 3)
    calc 2 * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h3
      _ = 9 ^ m := by rw [← mul_pow]; norm_num
  have h' : ((9 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by
    exact_mod_cast (by omega : 9 ^ m ≤ 4 * #S)
  linarith

/-- Every group `(ℤ / 25)^m × ((ℤ / 5)^m)^4` (`m ≥ 1`) satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_pi_zmod_25_prod_five {m : ℕ} (hm : 0 < m)
    (e : G ≃+ (Fin m → ZMod 25) × (Fin 4 → Fin m → ZMod 5)) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := SidonUnitSeries.exists_isBabaiSosSidon_pi_zmod_25_prod_five m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have hcardG : (25 ^ m * (5 ^ m) ^ 4 : ℕ) = (125 ^ m) ^ 2 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, show (125 : ℕ) = 5 ^ 3 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have hsq : √((25 ^ m * (5 ^ m) ^ 4 : ℕ) : ℝ) = ((125 ^ m : ℕ) : ℝ) := by
    rw [hcardG, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hsq]
  have h' : ((125 ^ m : ℕ) : ℝ) ≤ 100 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 4)^{2m} × (ℤ / (2^m - 1))²` (`m ≥ 1`) satisfies `AbelianStatement`
(`g = X³ (X - 1)³` over `𝔽_{2^m}`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_four_sq_prod_pred_sq {m : ℕ} (hm : 0 < m)
    (e : G ≃+ ((Fin m → ZMod 4) × (Fin m → ZMod 4)) ×
      (ZMod (2 ^ m - 1) × ZMod (2 ^ m - 1))) : AbelianStatement G := by
  classical
  have : NeZero (2 ^ m - 1) := ⟨by have := one_lt_pow₀ (by norm_num : 1 < 2) hm.ne'; omega⟩
  obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_four_sq_prod_pred_sq m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  have hle : (4 ^ m * 4 ^ m) * ((2 ^ m - 1) * (2 ^ m - 1)) ≤ (8 ^ m) ^ 2 := by
    have h1 : 4 ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
    have h2 : (2 ^ m - 1) * (2 ^ m - 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h3 : 16 ^ m * (2 ^ m * 2 ^ m) = (8 ^ m) ^ 2 := by
      rw [← mul_pow, ← mul_pow, sq, ← mul_pow]; norm_num
    calc (4 ^ m * 4 ^ m) * ((2 ^ m - 1) * (2 ^ m - 1))
        ≤ 16 ^ m * (2 ^ m * 2 ^ m) := by rw [h1]; exact Nat.mul_le_mul_left _ h2
      _ = (8 ^ m) ^ 2 := h3
  have hsq : √(((4 ^ m * 4 ^ m) * ((2 ^ m - 1) * (2 ^ m - 1)) : ℕ) : ℝ) ≤ ((8 ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  have h' : ((8 ^ m : ℕ) : ℝ) ≤ 12 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 8)^m × (ℤ / 2)^m × ℤ / (4^m - 1)` (`m ≥ 1`) satisfies `AbelianStatement`
(`g = X⁵ · h₂` over `𝔽_{2^m}`, `ev₀ = 1`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_eight_two_prod_four_pred {m : ℕ} (hm : 0 < m)
    (e : G ≃+ ((Fin m → ZMod 8) × (Fin m → ZMod 2)) × ZMod (4 ^ m - 1)) : AbelianStatement G := by
  classical
  have : NeZero (4 ^ m - 1) := ⟨by have := one_lt_pow₀ (by norm_num : 1 < 4) hm.ne'; omega⟩
  obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_eight_two_prod_four_pred m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
  have hle : (8 ^ m * 2 ^ m) * (4 ^ m - 1) ≤ (8 ^ m) ^ 2 := by
    have h1 : (8 ^ m * 2 ^ m) * 4 ^ m = (8 ^ m) ^ 2 := by
      rw [← mul_pow, ← mul_pow, sq, ← mul_pow]; norm_num
    calc (8 ^ m * 2 ^ m) * (4 ^ m - 1)
        ≤ (8 ^ m * 2 ^ m) * 4 ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (8 ^ m) ^ 2 := h1
  have hsq : √(((8 ^ m * 2 ^ m) * (4 ^ m - 1) : ℕ) : ℝ) ≤ ((8 ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  have h' : ((8 ^ m : ℕ) : ℝ) ≤ 12 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 9)^m × (ℤ / 3)^m × (ℤ / 3)^m × ℤ / (9^m - 1)` (`m ≥ 1`) satisfies
`AbelianStatement` (`g = X⁵ · h₂` over `𝔽_{3^m}`, `ev₀ = 1`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine_three_prod_nine_pred {m : ℕ} (hm : 0 < m)
    (e : G ≃+ ((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) × ZMod (9 ^ m - 1)) :
    AbelianStatement G := by
  classical
  have : NeZero (9 ^ m - 1) := ⟨by have := one_lt_pow₀ (by norm_num : 1 < 9) hm.ne'; omega⟩
  obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_nine_three_prod_nine_pred m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
  have hle : (9 ^ m * (3 ^ m * 3 ^ m)) * (9 ^ m - 1) ≤ (27 ^ m) ^ 2 := by
    have h1 : (9 ^ m * (3 ^ m * 3 ^ m)) * 9 ^ m = (27 ^ m) ^ 2 := by
      rw [← mul_pow, ← mul_pow, ← mul_pow, sq, ← mul_pow]; norm_num
    calc (9 ^ m * (3 ^ m * 3 ^ m)) * (9 ^ m - 1)
        ≤ (9 ^ m * (3 ^ m * 3 ^ m)) * 9 ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (27 ^ m) ^ 2 := h1
  have hsq : √(((9 ^ m * (3 ^ m * 3 ^ m)) * (9 ^ m - 1) : ℕ) : ℝ) ≤ ((27 ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  have h' : ((27 ^ m : ℕ) : ℝ) ≤ 12 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 9)^m × (ℤ / 3)^m × ℤ / (3^m - 1)` (`m ≥ 1`) satisfies `AbelianStatement`
(`g = X⁴` over `𝔽_{3^m}`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_nine_three_prod_three_pred {m : ℕ} (hm : 0 < m)
    (e : G ≃+ ((Fin m → ZMod 9) × (Fin m → ZMod 3)) × ZMod (3 ^ m - 1)) : AbelianStatement G := by
  classical
  have : NeZero (3 ^ m - 1) := ⟨by have := one_lt_pow₀ (by norm_num : 1 < 3) hm.ne'; omega⟩
  obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_nine_three_prod_three_pred m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
  have hle : (9 ^ m * 3 ^ m) * (3 ^ m - 1) ≤ (9 ^ m) ^ 2 := by
    have h1 : (9 ^ m * 3 ^ m) * 3 ^ m = (9 ^ m) ^ 2 := by
      rw [← mul_pow, ← mul_pow, sq, ← mul_pow]; norm_num
    calc (9 ^ m * 3 ^ m) * (3 ^ m - 1)
        ≤ (9 ^ m * 3 ^ m) * 3 ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (9 ^ m) ^ 2 := h1
  have hsq : √(((9 ^ m * 3 ^ m) * (3 ^ m - 1) : ℕ) : ℝ) ≤ ((9 ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  have h9 : 2 * 3 ^ m ≤ 9 ^ m := by
    have h3 : 2 ≤ 3 ^ m := le_trans (by norm_num) (Nat.le_self_pow hm.ne' 3)
    calc 2 * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h3
      _ = 9 ^ m := by rw [← mul_pow]; norm_num
  have h' : ((9 ^ m : ℕ) : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast (by omega : 9 ^ m ≤ 4 * #S)
  linarith

/-- Every group `(ℤ / 25)^m × ((ℤ / 5)^m)³ × ℤ / (5^m - 1)` (`m ≥ 1`) satisfies `AbelianStatement`
(`g = X⁶` over `𝔽_{5^m}`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_25_five_prod_five_pred {m : ℕ} (hm : 0 < m)
    (e : G ≃+ ((Fin m → ZMod 25) × (Fin 3 → Fin m → ZMod 5)) × ZMod (5 ^ m - 1)) :
    AbelianStatement G := by
  classical
  have : NeZero (5 ^ m - 1) := ⟨by have := one_lt_pow₀ (by norm_num : 1 < 5) hm.ne'; omega⟩
  obtain ⟨S, hS, hcard⟩ := SidonPolyMod.exists_isBabaiSosSidon_pi_zmod_25_five_prod_five_pred m hm
  refine abelianStatement_of_exists ⟨S.image e.symm, hS.image_of_injective _ e.symm.injective, ?_⟩
  rw [Finset.card_image_of_injective _ e.symm.injective, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ZMod.card,
    Fintype.card_fin, Fintype.card_fin]
  have hle : (25 ^ m * (5 ^ m) ^ 3) * (5 ^ m - 1) ≤ (125 ^ m) ^ 2 := by
    have h1 : (25 ^ m * (5 ^ m) ^ 3) * 5 ^ m = (125 ^ m) ^ 2 := by
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num, show (125 : ℕ) = 5 ^ 3 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    calc (25 ^ m * (5 ^ m) ^ 3) * (5 ^ m - 1)
        ≤ (25 ^ m * (5 ^ m) ^ 3) * 5 ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (125 ^ m) ^ 2 := h1
  have hsq : √(((25 ^ m * (5 ^ m) ^ 3) * (5 ^ m - 1) : ℕ) : ℝ) ≤ ((125 ^ m : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hle⟩
  have h' : ((125 ^ m : ℕ) : ℝ) ≤ 100 * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Any finite abelian group `G` surjecting onto `Additive (F[X] / (g))ˣ` (for any finite field
`F`, any `2 ≤ k ≤ 50`, and any `g ∈ F[X]` with `2 * k ≤ g.natDegree ≤ 2 * k + 1`) with
`|G| ≤ |F| ^ (2 * k)` satisfies `AbelianStatement G`. Small cases `|F| ^ k < 400` are discharged
automatically by `abelianStatement_of_card_le`. -/
theorem abelianStatement_of_surjective_polyMod_units {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50) {g : Polynomial F}
    (hlo : 2 * k ≤ g.natDegree) (hhi : g.natDegree ≤ 2 * k + 1)
    (f : G →+ Additive (SidonPolyMod.PolyMod F g)ˣ) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ (Fintype.card F) ^ (2 * k)) : AbelianStatement G := by
  by_cases hqk : 400 ≤ (Fintype.card F) ^ k
  · classical
    obtain ⟨S, hS, hcard⟩ :=
      SidonPolyMod.exists_isBabaiSosSidon_polyMod_units_one_percent F hk2 hk50 hqk hlo hhi
    obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
    refine abelianStatement_of_exists ⟨T, hT, ?_⟩
    rw [hTcard, Nat.card_eq_fintype_card]
    have hle : √(Fintype.card G : ℝ) ≤ ((Fintype.card F) ^ k : ℕ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        exact_mod_cast (by rwa [← pow_mul, mul_comm k 2] :
          Fintype.card G ≤ ((Fintype.card F) ^ k) ^ 2)⟩
    have h' : (((Fintype.card F) ^ k : ℕ) : ℝ) ≤ 100 * (#S : ℝ) := by exact_mod_cast hcard
    linarith
  · refine abelianStatement_of_card_le ?_
    have hlt : (Fintype.card F) ^ k < 400 := by omega
    have hsq : (Fintype.card F) ^ (2 * k) = ((Fintype.card F) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2]
    rw [hsq] at hG
    have : ((Fintype.card F) ^ k) ^ 2 ≤ 400 ^ 2 := Nat.pow_le_pow_left hlt.le 2
    omega

/-- Every group isomorphic to `Additive (F[X] / (g))ˣ` with `g.natDegree = 2 * k` and `2 ≤ k ≤ 50`
satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_polyMod_units {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50) {g : Polynomial F} (hdeg : g.natDegree = 2 * k)
    (e : G ≃+ Additive (SidonPolyMod.PolyMod F g)ˣ) : AbelianStatement G := by
  have hg : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine abelianStatement_of_surjective_polyMod_units hk2 hk50 hdeg.ge (by omega)
    e.toAddMonoidHom e.surjective ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul, ← hdeg]
  exact SidonPolyMod.natCard_polyModUnits_le F hg

/-- Any finite abelian group `G` surjecting onto `Additive (KerEvZero a h)` (for any finite field
`F`, any `2 ≤ k ≤ 50`, and any `h ∈ F[X]` with `a + h.natDegree = 2 * k` and `IsCoprime X h`)
with `|G| ≤ |F| ^ (2 * k)` satisfies `AbelianStatement G`. Small cases `|F| ^ k < 400` are
discharged automatically by `abelianStatement_of_card_le`. -/
theorem abelianStatement_of_surjective_kerEvZero {F : Type*} [Field F] [Fintype F]
    {a k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50) {h : Polynomial F} (hh : h ≠ 0)
    (hdeg : a + h.natDegree = 2 * k)
    (f : G →+ Additive (SidonPolyMod.KerEvZero a h)) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ (Fintype.card F) ^ (2 * k)) : AbelianStatement G := by
  by_cases hqk : 400 ≤ (Fintype.card F) ^ k
  · classical
    obtain ⟨S, hS, hcard⟩ :=
      SidonPolyMod.exists_isBabaiSosSidon_kerEvZero_one_percent F hk2 hk50 hqk hh hdeg
    obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
    refine abelianStatement_of_exists ⟨T, hT, ?_⟩
    rw [hTcard, Nat.card_eq_fintype_card]
    have hle : √(Fintype.card G : ℝ) ≤ ((Fintype.card F) ^ k : ℕ) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        exact_mod_cast (by rwa [← pow_mul, mul_comm k 2] :
          Fintype.card G ≤ ((Fintype.card F) ^ k) ^ 2)⟩
    have h' : (((Fintype.card F) ^ k : ℕ) : ℝ) ≤ 100 * (#S : ℝ) := by exact_mod_cast hcard
    linarith
  · refine abelianStatement_of_card_le ?_
    have hlt : (Fintype.card F) ^ k < 400 := by omega
    have hsq : (Fintype.card F) ^ (2 * k) = ((Fintype.card F) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2]
    rw [hsq] at hG
    have : ((Fintype.card F) ^ k) ^ 2 ≤ 400 ^ 2 := Nat.pow_le_pow_left hlt.le 2
    omega

/-- Every group isomorphic to `Additive (UnitSeries F a) × Additive (F[X] / (h))ˣ` with
`a + h.natDegree = 2 * k`, `2 ≤ k ≤ 50`, and `IsCoprime X h` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_unitSeries_prod_polyMod {F : Type*} [Field F] [Fintype F]
    {a k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50) {h : Polynomial F} (hh : h ≠ 0)
    (hcop : IsCoprime (Polynomial.X : Polynomial F) h) (hdeg : a + h.natDegree = 2 * k)
    (e : G ≃+ Additive (SidonUnitSeries.UnitSeries F a) × Additive (SidonPolyMod.PolyMod F h)ˣ) :
    AbelianStatement G := by
  let eAll : G ≃+ Additive (SidonPolyMod.KerEvZero a h) :=
    e.trans (SidonPolyMod.kerEvZeroEquivProd a hcop).toAdditive.symm
  refine abelianStatement_of_surjective_kerEvZero hk2 hk50 hh hdeg
    eAll.toAddMonoidHom eAll.surjective ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr eAll.toEquiv, Nat.card_congr Additive.toMul, ← hdeg]
  exact SidonPolyMod.natCard_kerEvZero_le F hcop hh

/-- Every group isomorphic to `Additive (UnitSeries F a) × ZMod (|F| ^ d - 1)` with
`a + d = 2 * k`, `2 ≤ k ≤ 50`, and `1 ≤ d` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_unitSeries_prod_zmod_pred {F : Type*} [Field F] [Fintype F]
    {a d k : ℕ} (hd : 0 < d) (hk2 : 2 ≤ k) (hk50 : k ≤ 50) (hdeg : a + d = 2 * k)
    (e : G ≃+ Additive (SidonUnitSeries.UnitSeries F a) × ZMod ((Fintype.card F) ^ d - 1)) :
    AbelianStatement G := by
  obtain ⟨h, hm, hhd, hirr, hcop⟩ := SidonPolyMod.exists_monic_irred_coprime_X F hd
  obtain ⟨eH⟩ := SidonPolyMod.polyModIrredUnitsEquiv hirr
  let eCast : ZMod ((Fintype.card F) ^ d - 1) ≃+ ZMod ((Fintype.card F) ^ h.natDegree - 1) :=
    (congrArg (fun n => (Fintype.card F) ^ n - 1) hhd.symm) ▸ AddEquiv.refl _
  let eH' : ZMod ((Fintype.card F) ^ d - 1) ≃+ Additive (SidonPolyMod.PolyMod F h)ˣ :=
    eCast.trans eH.symm
  exact abelianStatement_of_addEquiv_unitSeries_prod_polyMod hk2 hk50 hm.ne_zero hcop
    (by rw [hhd]; exact hdeg) (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) eH'))

/-- Any finite abelian group `G` surjecting onto the genus-2 Jacobian
`Additive (ClassGroup (SidonGenusTwo.HypRing f))` (`char F ≠ 2`, `f` monic squarefree of degree
`5`) with `|G| ≤ 4 * |F| ^ 2` and `|F| ≤ 50 * #{x ∈ F | IsSquare (f.eval x)}` satisfies
`AbelianStatement G`. -/
theorem abelianStatement_of_surjective_genusTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f)
    [IsDomain (SidonGenusTwo.HypRing f)]
    (g : G →+ Additive (ClassGroup (SidonGenusTwo.HypRing f)))
    (hg : Function.Surjective g)
    (hG : Fintype.card G ≤ 4 * (Fintype.card F) ^ 2)
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
            #(univ.filter fun x : F => IsSquare (f.eval x)))) :
    AbelianStatement G := by
  classical
  have : IsDedekindDomain (SidonGenusTwo.HypRing f) :=
    SidonGenusTwo.HypRing.isDedekindDomain_of_squarefree h2 hf hsqf
  obtain ⟨S, hS, hcard⟩ := SidonGenusTwo.HypRing.exists_isBabaiSosSidon_classGroup h2 hf hsqf
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift g hg
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, hcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (Fintype.card G : ℝ) ≤ (2 * (Fintype.card F : ℝ)) ^ 2 := by
        have h' : (Fintype.card G : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hG
        linarith
      exact this⟩
  have hpts' : (Fintype.card F : ℝ) ≤ 50 *
      ((haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
        #(univ.filter fun x : F => IsSquare (f.eval x)) : ℕ) : ℝ) := by
    exact_mod_cast hpts
  linarith

/-- Every group isomorphic to the genus-2 Jacobian `Additive (ClassGroup (SidonGenusTwo.HypRing f))`
(`char F ≠ 2`, `f` monic squarefree of degree `5`) with `|F| ≤ 50 * #{x ∈ F | IsSquare (f.eval x)}`
satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (h2 : (2 : F) ≠ 0) (hf : f.natDegree = 5)
    (hsqf : Squarefree f)
    [IsDomain (SidonGenusTwo.HypRing f)]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwo.HypRing f)))
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => IsSquare (f.eval x))
            #(univ.filter fun x : F => IsSquare (f.eval x)))) :
    AbelianStatement G := by
  have : IsDedekindDomain (SidonGenusTwo.HypRing f) :=
    SidonGenusTwo.HypRing.isDedekindDomain_of_squarefree h2 hf hsqf
  refine abelianStatement_of_surjective_genusTwo h2 hf hsqf e.toAddMonoidHom e.surjective ?_ hpts
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
  exact (SidonGenusTwo.HypRing.finite_and_natCard_classGroup_le h2 hf hsqf).2

/-- **Unconditional genus-2 family `y² = x⁵ - c`:** for every finite field `F` with
`char F ≠ 2, 5` and `gcd(5, |F| - 1) = 1`, and every `c ∈ Fˣ`, `x ↦ x⁵ - c` is bijective on `F`,
so `|S| = (|F| + 1) / 2 ≥ |F| / 50` and every group isomorphic to
`Additive (ClassGroup (SidonGenusTwo.HypRing (X ^ 5 - C c)))` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwo_pow5_sub {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {c : F} (h2 : (2 : F) ≠ 0) (h5 : (5 : F) ≠ 0)
    (hcop : Nat.Coprime 5 (Fintype.card F - 1)) (hc : c ≠ 0)
    [IsDomain (SidonGenusTwo.HypRing (Polynomial.X ^ 5 - Polynomial.C c))]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwo.HypRing (Polynomial.X ^ 5 - Polynomial.C c)))) :
    AbelianStatement G := by
  have hf : (Polynomial.X ^ 5 - Polynomial.C c).natDegree = 5 := by
    have h1 : (Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
      simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hsqf : Squarefree (Polynomial.X ^ 5 - Polynomial.C c) :=
    SidonGenusTwo.HypRing.squarefree_X_pow_five_sub_C h5 hc
  refine abelianStatement_of_addEquiv_genusTwo h2 hf hsqf e ?_
  have hcnt := SidonGenusTwo.HypRing.card_filter_isSquare_X_pow_five_sub_C h2 hcop c
  omega

/-- **Unconditional 2-parameter genus-2 family `y² = x⁵ + a x³ + b x`:** for every finite field `F`
with `|F| ≡ 3 (mod 4)` (expressed as `¬ IsSquare (-1 : F)`), every `a, b ∈ F` with `b ≠ 0` and
`a² - 4b ≠ 0`, `|S| ≥ (|F| + 1) / 2` and every group isomorphic to
`Additive (ClassGroup (SidonGenusTwo.HypRing (X⁵ + a X³ + b X)))` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwo_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a b : F} (h2 : (2 : F) ≠ 0) (hm1 : ¬ IsSquare (-1 : F))
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    [IsDomain (SidonGenusTwo.HypRing
      (Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X))]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwo.HypRing
      (Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X)))) :
    AbelianStatement G := by
  let f : Polynomial F :=
    Polynomial.X ^ 5 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X
  have hf : f.natDegree = 5 := by
    have hlt : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).natDegree <
        (Polynomial.X ^ 5 : Polynomial F).natDegree := by
      have h1 : (Polynomial.C a * Polynomial.X ^ 3 : Polynomial F).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h2' : (Polynomial.C b * Polynomial.X : Polynomial F).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h3 : (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X).natDegree ≤ 3 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2'.trans (by decide)))
      simp only [Polynomial.natDegree_X_pow]; omega
    rw [show f = Polynomial.X ^ 5 + (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X)
      by dsimp [f]; ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hsqf : Squarefree f := SidonGenusTwo.HypRing.squarefree_X_pow_five_add_odd h2 hb hdisc
  have hodd : ∀ x : F, f.eval (-x) = -f.eval x := fun x => by
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  refine abelianStatement_of_addEquiv_genusTwo h2 hf hsqf e ?_
  have hcnt := SidonGenusTwo.HypRing.card_filter_isSquare_of_odd_of_not_isSquare_neg_one h2 hm1 hodd
  omega

/-- Any finite abelian group `G` surjecting onto the characteristic-2 genus-2 Jacobian
`Additive (ClassGroup (SidonGenusTwoChar2.HypRing f))` (`char F = 2`, `deg f = 5`, no squarefree
hypothesis needed) with `|G| ≤ 4 * |F| ^ 2` and `|F| ≤ 50 * #{x ∈ F | ∃ y, y² + y = f(x)}`
satisfies `AbelianStatement G`. -/
theorem abelianStatement_of_surjective_genusTwoChar2 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (h2 : (2 : F) = 0) (hf : f.natDegree = 5)
    [IsDomain (SidonGenusTwoChar2.HypRing f)]
    (g : G →+ Additive (ClassGroup (SidonGenusTwoChar2.HypRing f)))
    (hg : Function.Surjective g)
    (hG : Fintype.card G ≤ 4 * (Fintype.card F) ^ 2)
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x))) :
    AbelianStatement G := by
  classical
  have : IsDedekindDomain (SidonGenusTwoChar2.HypRing f) :=
    SidonGenusTwoChar2.HypRing.isDedekindDomain h2 hf
  obtain ⟨S, hS, hcard⟩ := SidonGenusTwoChar2.HypRing.exists_isBabaiSosSidon_classGroup h2 hf
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift g hg
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, hcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (Fintype.card G : ℝ) ≤ (2 * (Fintype.card F : ℝ)) ^ 2 := by
        have h' : (Fintype.card G : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hG
        linarith
      exact this⟩
  have hpts' : (Fintype.card F : ℝ) ≤ 50 *
      ((haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
        #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x) : ℕ) : ℝ) := by
    exact_mod_cast hpts
  linarith

/-- Every group isomorphic to the characteristic-2 genus-2 Jacobian
`Additive (ClassGroup (SidonGenusTwoChar2.HypRing f))` (`char F = 2`, `deg f = 5`) with
`|F| ≤ 50 * #{x ∈ F | ∃ y, y² + y = f(x)}` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwoChar2 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} (h2 : (2 : F) = 0) (hf : f.natDegree = 5)
    [IsDomain (SidonGenusTwoChar2.HypRing f)]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwoChar2.HypRing f)))
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x))) :
    AbelianStatement G := by
  have : IsDedekindDomain (SidonGenusTwoChar2.HypRing f) :=
    SidonGenusTwoChar2.HypRing.isDedekindDomain h2 hf
  refine abelianStatement_of_surjective_genusTwoChar2 h2 hf e.toAddMonoidHom e.surjective ?_ hpts
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
  exact (SidonGenusTwoChar2.HypRing.finite_and_natCard_classGroup_le h2 hf).2

/-- **Unconditional characteristic-2 genus-2 family `y² + y = x⁵ + c`:** for every finite field
`F` of characteristic `2` with `gcd(5, |F| - 1) = 1` (i.e., `𝔽_{2^m}` with `4 ∤ m`) and every
`c ∈ F` (including `c = 0`), `2 * |S| = |F|` and every group isomorphic to
`Additive (ClassGroup (SidonGenusTwoChar2.HypRing (X ^ 5 + C c)))` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwoChar2_pow5_add {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {c : F} (h2 : (2 : F) = 0) (hcop : Nat.Coprime 5 (Fintype.card F - 1))
    [IsDomain (SidonGenusTwoChar2.HypRing (Polynomial.X ^ 5 + Polynomial.C c))]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwoChar2.HypRing (Polynomial.X ^ 5 + Polynomial.C c)))) :
    AbelianStatement G := by
  have hf : (Polynomial.X ^ 5 + Polynomial.C c).natDegree = 5 := by
    have h1 : (Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
      simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  refine abelianStatement_of_addEquiv_genusTwoChar2 h2 hf e ?_
  have hcnt := SidonGenusTwoChar2.HypRing.card_filter_artinSchreier_X_pow_five_add_C h2 hcop c
  omega

/-- Any finite abelian group `G` surjecting onto the Jacobian
`Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing h f))` of a smooth characteristic-2 genus-2
curve `y² + h(x) y = f(x)` (`h ≠ 0`, `deg h ≤ 2`, `deg f = 5`,
`IsCoprime h (h'² f + f'²)`, covering ordinary curves with nontrivial `2`-torsion) with
`|G| ≤ 4 * |F| ^ 2` and `|F| ≤ 50 * #{x ∈ F | ∃ y, y² + h(x) y = f(x)}` satisfies
`AbelianStatement G`. -/
theorem abelianStatement_of_surjective_genusTwoChar2Gen {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {h f : Polynomial F} (h2 : (2 : F) = 0) (hh_ne : h ≠ 0)
    (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    [IsDomain (SidonGenusTwoChar2Gen.HypRing h f)]
    (g : G →+ Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing h f)))
    (hg : Function.Surjective g)
    (hG : Fintype.card G ≤ 4 * (Fintype.card F) ^ 2)
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x))) :
    AbelianStatement G := by
  classical
  have : IsDedekindDomain (SidonGenusTwoChar2Gen.HypRing h f) :=
    SidonGenusTwoChar2Gen.HypRing.isDedekindDomain h2 hh_ne hh hf hsm
  obtain ⟨S, hS, hcard⟩ :=
    SidonGenusTwoChar2Gen.HypRing.exists_isBabaiSosSidon_classGroup h2 hh_ne hh hf hsm
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift g hg
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, hcard, Nat.card_eq_fintype_card]
  have hle : √(Fintype.card G : ℝ) ≤ 2 * (Fintype.card F : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have : (Fintype.card G : ℝ) ≤ (2 * (Fintype.card F : ℝ)) ^ 2 := by
        have h' : (Fintype.card G : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hG
        linarith
      exact this⟩
  have hpts' : (Fintype.card F : ℝ) ≤ 50 *
      ((haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
        #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x) : ℕ) : ℝ) := by
    exact_mod_cast hpts
  linarith

/-- Every group isomorphic to `Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing h f))` of a
smooth characteristic-2 genus-2 curve `y² + h(x) y = f(x)` with
`|F| ≤ 50 * #{x ∈ F | ∃ y, y² + h(x) y = f(x)}` satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwoChar2Gen {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {h f : Polynomial F} (h2 : (2 : F) = 0) (hh_ne : h ≠ 0)
    (hh : h.natDegree ≤ 2) (hf : f.natDegree = 5)
    (hsm : IsCoprime h (h.derivative ^ 2 * f + f.derivative ^ 2))
    [IsDomain (SidonGenusTwoChar2Gen.HypRing h f)]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing h f)))
    (hpts : Fintype.card F ≤
      50 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + h.eval x * y = f.eval x))) :
    AbelianStatement G := by
  have : IsDedekindDomain (SidonGenusTwoChar2Gen.HypRing h f) :=
    SidonGenusTwoChar2Gen.HypRing.isDedekindDomain h2 hh_ne hh hf hsm
  refine abelianStatement_of_surjective_genusTwoChar2Gen h2 hh_ne hh hf hsm
    e.toAddMonoidHom e.surjective ?_ hpts
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul]
  exact (SidonGenusTwoChar2Gen.HypRing.finite_and_natCard_classGroup_le h2 hh_ne hh hf hsm).2

/-- **Unconditional 2-parameter ordinary characteristic-2 genus-2 family
`y² + (x² + x) y = x⁵ + x³ + a (x⁴ + x²) + c`:** over every finite field `F` of characteristic
`2` with `¬ ∃ z : F, z² + z = 1` (i.e., `𝔽_{2^m}` with `m` odd), every `a ∈ F`, and every
`c ∈ F \ {0}`, the curve is smooth with a Klein four-group `(ℤ / 2)²` in its Jacobian, satisfies
`2 * |S| = |F| + 2`, and every group isomorphic to its Jacobian satisfies `AbelianStatement`. -/
theorem abelianStatement_of_addEquiv_genusTwoChar2Gen_ordinary {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a c : F} (h2 : (2 : F) = 0) (hodd : ¬ ∃ z : F, z ^ 2 + z = 1) (hc : c ≠ 0)
    [IsDomain (SidonGenusTwoChar2Gen.HypRing (Polynomial.X ^ 2 + Polynomial.X)
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 +
        Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c))]
    (e : G ≃+ Additive (ClassGroup (SidonGenusTwoChar2Gen.HypRing
      (Polynomial.X ^ 2 + Polynomial.X)
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 +
        Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c)))) :
    AbelianStatement G := by
  let h : Polynomial F := Polynomial.X ^ 2 + Polynomial.X
  let f : Polynomial F := Polynomial.X ^ 5 + Polynomial.X ^ 3 +
    Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c
  have hh_ne : h ≠ 0 := fun h0 => by
    have := congrArg (fun p : Polynomial F => p.coeff 1) h0
    simp [h] at this
  have hh : h.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;> simp
  have hf : f.natDegree = 5 := by
    have hlt : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) +
        Polynomial.C c : Polynomial F).natDegree < (Polynomial.X ^ 5 : Polynomial F).natDegree := by
      have h1 : (Polynomial.X ^ 3 : Polynomial F).natDegree ≤ 4 := by simp
      have h2' : (Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) : Polynomial F).natDegree ≤ 4 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
      have h3 : (Polynomial.C c : Polynomial F).natDegree ≤ 4 := by simp
      have h12 : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) :
          Polynomial F).natDegree ≤ 4 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2')
      have h123 : (Polynomial.X ^ 3 + Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) +
          Polynomial.C c : Polynomial F).natDegree ≤ 4 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h12 h3)
      simp only [Polynomial.natDegree_X_pow]; omega
    rw [show f = Polynomial.X ^ 5 + (Polynomial.X ^ 3 +
        Polynomial.C a * (Polynomial.X ^ 4 + Polynomial.X ^ 2) + Polynomial.C c)
      by dsimp [f]; ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hsm := SidonGenusTwoChar2Gen.HypRing.isCoprime_ordinary_split h2 a c hc
  refine abelianStatement_of_addEquiv_genusTwoChar2Gen h2 hh_ne hh hf hsm e ?_
  have hcnt := SidonGenusTwoChar2Gen.HypRing.card_filter_ordinary_split_eq h2 hodd a c
  dsimp only [h, f] at hcnt ⊢
  omega

/-- A group that maps onto `(ℤ / 25) ^ m` (`m ≥ 1`), with `|G| ≤ 144 · 25 ^ m`: the 4-sum-free
Teichmüller slice in `WittFive` of size at least `(3 / 25) · 5 ^ m` lifts. -/
theorem abelianStatement_of_surjective_pi_zmod_twentyfive {m : ℕ} (hm : 1 ≤ m)
    (f : G →+ (Fin m → ZMod 25)) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 144 * 25 ^ m) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_cone m hm
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have h25 : 25 ^ m = (5 ^ m) ^ 2 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hle : √(Fintype.card G : ℝ) ≤ 12 * (5 ^ m : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      exact_mod_cast (show Fintype.card G ≤ (12 * 5 ^ m) ^ 2 by rw [h25] at hG; nlinarith)⟩
  have h' : (3 : ℝ) * (5 : ℝ) ^ m ≤ (25 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
  linarith

/-- Every group `(ℤ / 25) ^ m × (ℤ / 5) ^ b` (`m ≥ 1`, `b ≤ 3`). -/
theorem abelianStatement_of_addEquiv_pi_zmod_twentyfive_prod_five {m b : ℕ} (hm : 1 ≤ m)
    (hb : b ≤ 3) (e : G ≃+ (Fin m → ZMod 25) × (Fin b → ZMod 5)) : AbelianStatement G := by
  let f : G →+ (Fin m → ZMod 25) := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  have hf : Function.Surjective f := fun x => ⟨e.symm (x, 0), by simp [f]⟩
  refine abelianStatement_of_surjective_pi_zmod_twentyfive hm f hf ?_
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
  have h5 : 5 ^ b ≤ 144 := by
    calc 5 ^ b ≤ 5 ^ 3 := Nat.pow_le_pow_right (by norm_num) hb
      _ ≤ 144 := by norm_num
  exact Nat.mul_le_mul_right _ h5

/-- A group that maps onto `(ℤ / 25) ^ m × (ℤ / 5) ^ 3` (`m ≥ 1`), with
`|G| ≤ 4 · 25 ^ m · 125`: the paired `WittFive` Sidon set of size at least `(31 / 125) · 5 ^ m`
lifts. -/
theorem abelianStatement_of_surjective_pi_zmod_twentyfive_prod_five_cube {m : ℕ} (hm : 1 ≤ m)
    (f : G →+ (Fin m → ZMod 25) × (Fin 3 → ZMod 5)) (hf : Function.Surjective f)
    (hG : Fintype.card G ≤ 4 * (25 ^ m * 125)) : AbelianStatement G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_isBabaiSosSidon_pi_zmod_twentyfive_prod_five_cube m hm
  obtain ⟨T, hT, hTcard, -⟩ := hS.exists_lift f hf
  refine abelianStatement_of_exists ⟨T, hT, ?_⟩
  rw [hTcard, Nat.card_eq_fintype_card]
  have h25 : 25 ^ m = (5 ^ m) ^ 2 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hcard_r : (31 : ℝ) * (5 : ℝ) ^ m ≤ (125 : ℝ) * (#S : ℝ) := by exact_mod_cast hcard
  have hG_r : (Fintype.card G : ℝ) ≤ 500 * ((5 : ℝ) ^ m) ^ 2 := by
    exact_mod_cast (show Fintype.card G ≤ 500 * (5 ^ m) ^ 2 by rw [h25] at hG; linarith)
  have hsq : (0.01 * √(Fintype.card G : ℝ)) ^ 2 ≤ (#S : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 5 by norm_num) m]
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

/-- **The cases proved here, together.** -/
theorem abelianStatement_of (h : Fintype.card G ≤ 562500000000 ∨
    Fintype.card G ≤ 1250 * AddMonoid.exponent G ∨
    (∃ k ≤ 11, ∃ m : Fin k → ℕ, Nonempty (G ≃+ ((i : Fin k) → ZMod (m i)))) ∨
    (∃ p, p.Prime ∧ p ≤ 10000 ∧ ∀ x : G, p • x = 0) ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (G ≃+ F × F)) ∨
    (∃ m, Nonempty (G ≃+ (Fin m → ZMod 4))) ∨
    (∃ m, Nonempty (G ≃+ (Fin m → ZMod 9))) ∨
    (∃ a, ∃ f : G →+ (Fin a → ZMod 4), Function.Surjective f ∧
      Fintype.card G ≤ 10000 * 4 ^ a) ∨
    (∃ a, ∃ f : G →+ (Fin a → ZMod 9), Function.Surjective f ∧
      Fintype.card G ≤ 2500 * 9 ^ a) ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (H : AddSubgroup G),
      Nonempty (H ≃+ F × F) ∧ Fintype.card G ≤ 10000 * Nat.card H) ∨
    (∃ p, p.Prime ∧ ∃ H : AddSubgroup G, (∀ x : H, p • x = 0) ∧
      p * Fintype.card G ≤ 10000 * Nat.card H) ∨
    (∃ p m, p.Prime ∧ 0 < m ∧
      ∃ f : G →+ ZMod (p ^ m - 1) × (Fin m → ZMod p), Function.Surjective f ∧
        Fintype.card G ≤ 10000 * (p ^ m - 1) ^ 2) ∨
    (∃ p m, p.Prime ∧ 0 < m ∧
      ∃ f : G →+ ZMod (p ^ m + 1) × (Fin m → ZMod p), Function.Surjective f ∧
        Fintype.card G ≤ 2500 * (p ^ m) ^ 2) ∨
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (W : WeierstrassCurve.Affine F) (_ : Fintype W.Point) (_ : DecidableEq W.Point)
      (f : G →+ WeierstrassCurve.Affine.GenJacTwo W),
      Function.Surjective f ∧ Fintype.card G ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) ∨
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (W : WeierstrassCurve.Affine F) (_ : Fintype W.Point) (_ : DecidableEq W.Point),
      (Fintype.card W.Point : F) ≠ 0 ∧
      ∃ f : G →+ W.Point × F, Function.Surjective f ∧
        Fintype.card G ≤ 2500 * (Fintype.card W.Point - 1) ^ 2) ∨
    (∃ m, 1 ≤ m ∧ ∃ f : G →+ (Fin m → ZMod 25), Function.Surjective f ∧
      Fintype.card G ≤ 144 * 25 ^ m) ∨
    ∃ m, 1 ≤ m ∧ ∃ f : G →+ (Fin m → ZMod 25) × (Fin 3 → ZMod 5), Function.Surjective f ∧
      Fintype.card G ≤ 4 * (25 ^ m * 125)) :
    AbelianStatement G := by
  rcases h with h | h | ⟨k, hk, m, ⟨e⟩⟩ | ⟨p, hp, hp', hG⟩ | ⟨F, _, _, ⟨e⟩⟩ | ⟨m, ⟨e⟩⟩ |
    ⟨m, ⟨e⟩⟩ | ⟨a, f, hf, hG⟩ | ⟨a, f, hf, hG⟩ | ⟨F, _, _, H, ⟨e⟩, hG⟩ | ⟨p, hp, H, hH, hG⟩ |
    ⟨p, m, hp, hm, f, hf, hG⟩ | ⟨p, m, hp, hm, f, hf, hG⟩ |
    ⟨F, _, _, _, W, _, _, f, hf, hG⟩ |
    ⟨F, _, _, _, W, _, _, hcard, f, hf, hG⟩ |
    ⟨m, hm, f, hf, hG⟩ |
    ⟨m, hm, f, hf, hG⟩
  · exact abelianStatement_of_card_le h
  · exact abelianStatement_of_card_le_exponent h
  · exact abelianStatement_of_addEquiv_pi_zmod hk m e
  · exact abelianStatement_of_prime_nsmul hp hp' hG
  · exact abelianStatement_of_addEquiv_prod_self F e
  · exact abelianStatement_of_addEquiv_pi_zmod_four e
  · exact abelianStatement_of_addEquiv_pi_zmod_nine e
  · exact abelianStatement_of_surjective_pi_zmod_four f hf hG
  · exact abelianStatement_of_surjective_pi_zmod_nine f hf hG
  · exact abelianStatement_of_addSubgroup_prod_self F H e hG
  · exact abelianStatement_of_addSubgroup_prime_nsmul hp H hH hG
  · exact abelianStatement_of_surjective_zmod_pred_prod_pi hp hm f hf hG
  · exact abelianStatement_of_surjective_zmod_succ_prod_pi hp hm f hf hG
  · exact abelianStatement_of_surjective_genJacTwo W f hf hG
  · exact abelianStatement_of_surjective_point_prod_field W hcard f hf hG
  · exact abelianStatement_of_surjective_pi_zmod_twentyfive hm f hf hG
  · exact abelianStatement_of_surjective_pi_zmod_twentyfive_prod_five_cube hm f hf hG

end GreenSidon
