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
  found in the literature.

`abelianStatement_of` gathers the seven cases.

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

/-- **The cases proved here, together.** -/
theorem abelianStatement_of (h : Fintype.card G ≤ 562500000000 ∨
    Fintype.card G ≤ 1250 * AddMonoid.exponent G ∨
    (∃ k ≤ 11, ∃ m : Fin k → ℕ, Nonempty (G ≃+ ((i : Fin k) → ZMod (m i)))) ∨
    (∃ p, p.Prime ∧ p ≤ 10000 ∧ ∀ x : G, p • x = 0) ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (G ≃+ F × F)) ∨
    (∃ m, Nonempty (G ≃+ (Fin m → ZMod 4))) ∨
    ∃ m, Nonempty (G ≃+ (Fin m → ZMod 9))) :
    AbelianStatement G := by
  rcases h with h | h | ⟨k, hk, m, ⟨e⟩⟩ | ⟨p, hp, hp', hG⟩ | ⟨F, _, _, ⟨e⟩⟩ | ⟨m, ⟨e⟩⟩ |
    ⟨m, ⟨e⟩⟩
  · exact abelianStatement_of_card_le h
  · exact abelianStatement_of_card_le_exponent h
  · exact abelianStatement_of_addEquiv_pi_zmod hk m e
  · exact abelianStatement_of_prime_nsmul hp hp' hG
  · exact abelianStatement_of_addEquiv_prod_self F e
  · exact abelianStatement_of_addEquiv_pi_zmod_four e
  · exact abelianStatement_of_addEquiv_pi_zmod_nine e

end GreenSidon
