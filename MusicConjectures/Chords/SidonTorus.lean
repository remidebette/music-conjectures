module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Sidon sets from the split and nonsplit tori: `ℤ / (q ∓ 1) × (ℤ / p) ^ m`

For every prime power `q = p ^ m` (`p` prime, `m ≥ 1`), two infinite families of mixed cyclic and
elementary abelian groups have Sidon sets in the sense of Babai and Sós (in fact, strict Sidon sets)
of square-root order, coming from generalised Jacobians of `ℙ¹` with moduli of degree three
(Forey–Fresán–Kowalski, *IMRN* 2024):

* **Split torus (hyperbola), `Finset.exists_isBabaiSosSidon_units_prod_self` and
  `Finset.exists_isBabaiSosSidon_zmod_pred_prod_pi`:** over any finite field `F` of size `q`, the
  hyperbola `{(x, x⁻¹) : x ∈ Fˣ}` in `Additive Fˣ × F ≃+ ZMod (q - 1) × (Fin m → ZMod p)` is a
  strict Sidon set of `q - 1` elements (in a group of order `q (q - 1) < q ^ 2`).
* **Nonsplit torus (Cayley circle), `Finset.exists_isBabaiSosSidon_zmod_succ_prod_pi`:** inside
  `K = F_{q ^ 2}`, let `T₁ = {u ∈ Kˣ | u ^ (q + 1) = 1}` (cyclic of order `q + 1`) and
  `V = {v ∈ K | v ^ q + v = 0}` (an elementary abelian `p`-group of order `q`). Picking one
  element from each pair `{u, u⁻¹}` in `T₁ \ {1}` gives a half-set `H` of size `⌈q / 2⌉` such that
  `u ↦ (u, (u - 1)⁻¹ - (u₀ - 1)⁻¹)` is a strict Sidon set in
  `Additive T₁ × V ≃+ ZMod (q + 1) × (Fin m → ZMod p)`.

Unlike `SidonBox.lean`, neither construction loses a factor per cyclic summand, so both cover
groups of arbitrarily high `p`-rank in the open region of `GreenSidon.abelianStatement_of`
(for example `ℤ / (2 ^ m - 1) × (ℤ / 2) ^ m` and `ℤ / (2 ^ m + 1) × (ℤ / 2) ^ m` for `m ≥ 20`).

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878) (generalised Jacobians of curves).
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Definition 1.1 p. 102.
-/

@[expose] public section

open Finset

namespace SidonTorus

/-- Additive isomorphism `ZMod n ≃+ ZMod m` from `n = m`. -/
private def zmodAddEquivOfEq {n m : ℕ} (h : n = m) : ZMod n ≃+ ZMod m :=
  h ▸ AddEquiv.refl (ZMod n)

/-- A finite cyclic multiplicative group `T` gives an additive isomorphism `ZMod (Nat.card T) ≃+
Additive T`. -/
private noncomputable def zmodAddEquivAdditiveOfIsCyclic (T : Type*) [CommGroup T] [Finite T]
    [IsCyclic T] : ZMod (Nat.card T) ≃+ Additive T := by
  have := Fintype.ofFinite T
  let g : T := (IsCyclic.exists_generator (α := T)).choose
  have hg : ∀ x : T, x ∈ Subgroup.zpowers g := (IsCyclic.exists_generator (α := T)).choose_spec
  have hord : orderOf g = Nat.card T := orderOf_eq_card_of_forall_mem_zpowers hg
  have haddOrd : addOrderOf (Additive.ofMul g) = Nat.card T := by
    rw [addOrderOf_ofMul_eq_orderOf, hord]
  have : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
  let f : ZMod (Nat.card T) →+ Additive T :=
    ZMod.lift (Nat.card T) ⟨zmultiplesHom (Additive T) (Additive.ofMul g), by
      change (Nat.card T : ℤ) • Additive.ofMul g = 0
      rw [← haddOrd]; exact addOrderOf_dvd_iff_zsmul_eq_zero.1 (by norm_cast)⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := hg (Additive.toMul y)
    refine ⟨(k : ZMod (Nat.card T)), ?_⟩
    have hf : f (k : ZMod (Nat.card T)) = k • Additive.ofMul g := by
      simp [f, zmultiplesHom]
    rw [hf]
    change Additive.ofMul (g ^ k) = y
    change g ^ k = Additive.toMul y at hk
    rw [hk, ofMul_toMul]
  have hcard : Fintype.card (ZMod (Nat.card T)) = Fintype.card (Additive T) := by
    rw [ZMod.card, Nat.card_eq_fintype_card, Fintype.card_congr Additive.toMul]
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard⟩)

/-- An elementary abelian `p`-group `V` of order `p ^ m` is isomorphic to `Fin m → ZMod p`. -/
private noncomputable def addEquivPiZModOfModule (p m : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hcard : Nat.card V = p ^ m) :
    V ≃+ (Fin m → ZMod p) := by
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hfin : Module.finrank (ZMod p) V = m := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [← Nat.card_eq_fintype_card, hcard, ZMod.card] at hc
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hc).symm
  exact (Module.finBasisOfFinrankEq (ZMod p) V hfin).equivFun.toAddEquiv

private noncomputable def addEquivPiZMod (p m : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] (hVp : ∀ v : V, p • v = 0) (hcard : Nat.card V = p ^ m) :
    V ≃+ (Fin m → ZMod p) :=
  letI : Module (ZMod p) V := AddCommGroup.zmodModule hVp
  addEquivPiZModOfModule p m V hcard

/-- In a finite group, a subset `H` of `S` containing one element from each pair `{u, u⁻¹}` has
`#S ≤ 2 * #H`. -/
private theorem exists_half_set_inv {T : Type*} [CommGroup T] [DecidableEq T] (S : Finset T) :
    ∃ H ⊆ S, (∀ u ∈ H, ∀ v ∈ H, u * v = 1 → u = v) ∧ #S ≤ 2 * #H := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S = ∅
    · exact ⟨∅, empty_subset _, by simp, by simp [hS]⟩
    obtain ⟨u, hu⟩ := (Finset.ne_empty_iff_nonempty).1 hS
    set S' := (S.erase u).erase u⁻¹
    have hlt : S' ⊂ S :=
      (erase_subset _ _).trans_ssubset (erase_ssubset hu)
    obtain ⟨H', hH'sub, hH'inv, hH'card⟩ := ih S' hlt
    refine ⟨insert u H', insert_subset hu (hH'sub.trans ((erase_subset _ _).trans
      (erase_subset _ _))), ?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso
        have hyinv : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
        have hyS' : y ∈ S' := hH'sub hy
        rw [hyinv] at hyS'
        exact (notMem_erase _ _) hyS'
      · exfalso
        have hxinv : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy
        have hxS' : x ∈ S' := hH'sub hx
        rw [hxinv] at hxS'
        exact (notMem_erase _ _) hxS'
      · exact hH'inv x hx y hy hxy
    · have hu_not : u ∉ H' := fun h => (notMem_erase u S) (erase_subset u⁻¹ _ (hH'sub h))
      have hcard_ins : #(insert u H') = #H' + 1 := card_insert_of_notMem hu_not
      have hcard_S' : #S ≤ #S' + 2 := by
        have h1 : #(S.erase u) = #S - 1 := card_erase_of_mem hu
        have h2 : #S' ≥ #(S.erase u) - 1 := by
          by_cases hmem : u⁻¹ ∈ S.erase u
          · rw [show S' = (S.erase u).erase u⁻¹ from rfl, card_erase_of_mem hmem]
          · rw [show S' = (S.erase u).erase u⁻¹ from rfl, erase_eq_of_notMem hmem]; omega
        have hpos : 1 ≤ #S := card_pos.2 ⟨u, hu⟩
        omega
      omega

end SidonTorus

namespace Finset

/-- **Split torus (hyperbola).** For any finite field `F`, the set `{(x, x⁻¹) : x ∈ Fˣ}` in
`Additive Fˣ × F` is a strict Sidon set (hence a Babai–Sós Sidon set) of `|F| - 1` elements. -/
theorem exists_isBabaiSosSidon_units_prod_self (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ S : Finset (Additive Fˣ × F), S.IsSidon ∧ S.IsBabaiSosSidon ∧ #S = Fintype.card F - 1 := by
  let f : Fˣ → Additive Fˣ × F := fun x => (Additive.ofMul x, ((x⁻¹ : Fˣ) : F))
  have hf : Function.Injective f := fun _ _ h =>
    congrArg (fun p : Additive Fˣ × F => Additive.toMul p.1) h
  let S : Finset (Additive Fˣ × F) := univ.image f
  have hstrict : S.IsSidon := by
    rw [isSidon_iff]
    simp only [S, forall_mem_image]
    intro a _ b _ c _ d _ heq
    have hm : a * b = c * d := congrArg (fun p : Additive Fˣ × F => Additive.toMul p.1) heq
    have hmF : (a : F) * b = (c : F) * d := by exact_mod_cast hm
    have haF : ((a⁻¹ : Fˣ) : F) + ((b⁻¹ : Fˣ) : F) = ((c⁻¹ : Fˣ) : F) + ((d⁻¹ : Fˣ) : F) :=
      congrArg Prod.snd heq
    have ha_ne : (a : F) ≠ 0 := Units.ne_zero a
    have hb_ne : (b : F) ≠ 0 := Units.ne_zero b
    have hc_ne : (c : F) ≠ 0 := Units.ne_zero c
    have hd_ne : (d : F) ≠ 0 := Units.ne_zero d
    have hsum : (a : F) + b = c + d := by
      have h1 : (a : F)⁻¹ + (b : F)⁻¹ = (c : F)⁻¹ + (d : F)⁻¹ := by
        simpa [Units.val_inv_eq_inv_val] using haF
      have h2 := congrArg (· * ((a : F) * b)) h1
      have lhs : ((a : F)⁻¹ + (b : F)⁻¹) * ((a : F) * b) = (a : F) + b := by
        field_simp [ha_ne, hb_ne]; ring
      have rhs : ((c : F)⁻¹ + (d : F)⁻¹) * ((a : F) * b) = (c : F) + d := by
        rw [hmF]; field_simp [hc_ne, hd_ne]; ring
      rw [lhs, rhs] at h2
      exact h2
    have hfac : ((a : F) - c) * ((a : F) - d) = 0 := by
      linear_combination (a : F) * hsum - hmF
    rcases mul_eq_zero.1 hfac with h | h
    · have hac : a = c := Units.ext (sub_eq_zero.1 h)
      have hbd : b = d := mul_left_cancel (by rwa [hac] at hm)
      exact .inl ⟨congrArg f hac, congrArg f hbd⟩
    · have had : a = d := Units.ext (sub_eq_zero.1 h)
      have hbc : b = c := mul_left_cancel (by rwa [had, mul_comm c d] at hm)
      exact .inr ⟨congrArg f had, congrArg f hbc⟩
  refine ⟨S, hstrict, hstrict.isBabaiSosSidon, ?_⟩
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_units]

/-- **Split torus for `ZMod (p ^ m - 1) × (Fin m → ZMod p)`.** For every prime `p` and `m ≥ 1`,
the group `ZMod (p ^ m - 1) × (Fin m → ZMod p)` has a Babai–Sós Sidon set of `p ^ m - 1`
elements. -/
theorem exists_isBabaiSosSidon_zmod_pred_prod_pi (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ S : Finset (ZMod (p ^ m - 1) × (Fin m → ZMod p)),
      S.IsBabaiSosSidon ∧ #S = p ^ m - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  have := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne']
  have hcardU : Nat.card Fˣ = p ^ m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  let e1 : Additive Fˣ ≃+ ZMod (p ^ m - 1) :=
    (SidonTorus.zmodAddEquivAdditiveOfIsCyclic Fˣ).symm.trans (SidonTorus.zmodAddEquivOfEq hcardU)
  let e2 : F ≃+ (Fin m → ZMod p) :=
    SidonTorus.addEquivPiZMod p m F (fun x => by
      change (p : ℕ) • x = 0; rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul])
      (by rw [Nat.card_eq_fintype_card, hcardF])
  let e : Additive Fˣ × F ≃+ ZMod (p ^ m - 1) × (Fin m → ZMod p) := e1.prodCongr e2
  obtain ⟨S, -, hS, hcard⟩ := exists_isBabaiSosSidon_units_prod_self F
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, hcard, hcardF]

/-- **Nonsplit torus (Cayley circle) for `ZMod (p ^ m + 1) × (Fin m → ZMod p)`.** For every prime
`p` and `m ≥ 1`, the group `ZMod (p ^ m + 1) × (Fin m → ZMod p)` has a Babai–Sós Sidon set `S`
with `p ^ m ≤ 2 * #S`. -/
theorem exists_isBabaiSosSidon_zmod_succ_prod_pi (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ S : Finset (ZMod (p ^ m + 1) × (Fin m → ZMod p)),
      S.IsBabaiSosSidon ∧ p ^ m ≤ 2 * #S := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ m with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos m
  have hq_gt1 : 1 < q := one_lt_pow₀ hp.one_lt hm.ne'
  let K := GaloisField p (2 * m)
  have := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * m) (by omega), hq_def,
      ← pow_mul, mul_comm]
  have hcardU : Fintype.card Kˣ = (q - 1) * (q + 1) := by
    rw [Fintype.card_units, hcardK]
    have h1 : 1 ≤ q := hq_pos
    have h2 : 1 ≤ q ^ 2 := by nlinarith
    exact_mod_cast (show ((q ^ 2 - 1 : ℕ) : ℤ) = ((q - 1) * (q + 1) : ℤ) by
      rw [Nat.cast_sub h2, Nat.cast_pow, Nat.cast_one]
      ring)
  -- The norm-1 subgroup T₁ = {u ∈ Kˣ | u^(q+1) = 1}, cyclic of order q + 1
  let T1 : Subgroup Kˣ :=
    { carrier := { u : Kˣ | u ^ (q + 1) = 1 }
      one_mem' := one_pow _
      mul_mem' := fun ha hb => by change (_ * _) ^ _ = 1; rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun ha => by change _⁻¹ ^ _ = 1; rw [inv_pow, ha, inv_one] }
  have hcardT1 : Nat.card T1 = q + 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf g = (q - 1) * (q + 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
    have hprod_pos : 0 < (q - 1) * (q + 1) := Nat.mul_pos (by omega) (by omega)
    have hT1_eq : ∀ u : Kˣ, u ∈ T1 ↔ ∃ k : ℕ, k < q + 1 ∧ u = g ^ ((q - 1) * k) := by
      intro u
      constructor
      · intro hu
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
        set r := (n % (orderOf g : ℤ)).toNat
        have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by rw [hord]; exact_mod_cast hprod_pos
        have hu_r : u = g ^ r := by
          rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n hord_pos.ne')]
          exact (zpow_mod_orderOf g n).symm
        have hr_lt : r < (q - 1) * (q + 1) := by
          have := Int.emod_lt_of_pos n hord_pos
          have hr_eq : (r : ℤ) = n % (orderOf g : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n hord_pos.ne')
          have : (r : ℤ) < (orderOf g : ℤ) := hr_eq ▸ this
          rw [hord] at this
          exact_mod_cast this
        have hpow : g ^ (r * (q + 1)) = 1 := by rw [pow_mul, ← hu_r]; exact hu
        have hdiv : (q - 1) * (q + 1) ∣ r * (q + 1) := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow
        obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_right (by omega : 0 < q + 1)).1 hdiv
        have hk_lt : k < q + 1 := Nat.lt_of_mul_lt_mul_left (by omega : (q - 1) * k < (q - 1) * (q + 1))
        exact ⟨k, hk_lt, by rw [hu_r, hk]⟩
      · rintro ⟨k, -, rfl⟩
        change (g ^ ((q - 1) * k)) ^ (q + 1) = 1
        rw [← pow_mul, show (q - 1) * k * (q + 1) = ((q - 1) * (q + 1)) * k by ring,
          pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    have hinj : Function.Injective (fun k : Fin (q + 1) => g ^ ((q - 1) * k.val)) := by
      have hmain : ∀ i j : Fin (q + 1), j.val ≤ i.val →
          g ^ ((q - 1) * i.val) = g ^ ((q - 1) * j.val) → i = j := by
        intro i j hle hij
        have hsub : g ^ ((q - 1) * i.val) * (g ^ ((q - 1) * j.val))⁻¹ = 1 := by
          rw [hij, mul_inv_cancel]
        have hpow : g ^ ((q - 1) * (i.val - j.val)) = 1 := by
          have : (q - 1) * i.val = (q - 1) * j.val + (q - 1) * (i.val - j.val) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hle]
          rw [this, pow_add] at hsub
          simpa [mul_assoc, mul_left_comm, mul_comm] using hsub
        have hdiv : (q - 1) * (q + 1) ∣ (q - 1) * (i.val - j.val) := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow
        have hd : q + 1 ∣ i.val - j.val :=
          (Nat.mul_dvd_mul_iff_left (by omega : 0 < q - 1)).1 hdiv
        have : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        exact Fin.ext (by omega)
      intro i j hij
      dsimp only at hij
      rcases le_total j.val i.val with hle | hle
      · exact hmain i j hle hij
      · exact (hmain j i hle hij.symm).symm
    have heq_card : Fintype.card T1 = Fintype.card (Fin (q + 1)) := by
      refine Fintype.card_congr (Equiv.ofBijective
        (fun k : Fin (q + 1) => (⟨g ^ ((q - 1) * k.val), (hT1_eq _).2 ⟨k.val, k.isLt, rfl⟩⟩ : T1))
        ⟨fun i j h => hinj (congrArg Subtype.val h), fun u => by
          obtain ⟨k, hk, hu⟩ := (hT1_eq u.1).1 u.2
          exact ⟨⟨k, hk⟩, Subtype.ext hu.symm⟩⟩).symm
    rw [Nat.card_eq_fintype_card, heq_card, Fintype.card_fin]
  -- Pick a half-set H of T₁ \ {1}
  let S_all : Finset T1 := univ.erase 1
  obtain ⟨H, hHsub, hHinv, hHcard⟩ := SidonTorus.exists_half_set_inv S_all
  have hS_all_card : #S_all = q := by
    rw [card_erase_of_mem (mem_univ 1), card_univ, ← Nat.card_eq_fintype_card, hcardT1]
    omega
  have hq_le : q ≤ 2 * #H := by omega
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hq_le
    omega
  obtain ⟨u0, hu0⟩ := hHne
  -- The additive subgroup V = {v ∈ K | v^q + v = 0} of order q
  let V : AddSubgroup K :=
    { carrier := { v : K | v ^ q + v = 0 }
      zero_mem' := by change (0 : K) ^ q + 0 = 0; rw [zero_pow hq_pos.ne', add_zero]
      add_mem' := by
        intro a b ha hb
        change (a + b) ^ q + (a + b) = 0
        have hadd : (a + b) ^ q = a ^ q + b ^ q := by rw [hq_def]; exact add_pow_char_pow a b p m
        rw [hadd]
        calc (a ^ q + b ^ q) + (a + b) = (a ^ q + a) + (b ^ q + b) := by abel
          _ = 0 := by rw [ha, hb, add_zero]
      neg_mem' := by
        intro a ha
        change (-a) ^ q + (-a) = 0
        by_cases hp2 : p = 2
        · have h2 : (2 : K) = 0 := by
            have := CharP.cast_eq_zero K p
            have hcast : ((p : ℕ) : K) = (2 : K) := by
              rw [show (2 : K) = ((2 : ℕ) : K) by norm_num]
              exact congrArg (Nat.cast : ℕ → K) hp2
            exact hcast ▸ this
          have hneg : ∀ x : K, -x = x := fun x => by
            calc -x = -x + 0 := (add_zero _).symm
              _ = -x + (x + x) := by rw [show x + x = (2 : K) * x by ring, h2, zero_mul]
              _ = (-x + x) + x := (add_assoc _ _ _).symm
              _ = x := by rw [neg_add_cancel, zero_add]
          rw [hneg]; exact ha
        · have hodd : Odd q := (hp.odd_of_ne_two hp2).pow
          rw [hodd.neg_pow]
          calc -(a ^ q) + -a = -(a ^ q + a) := by abel
            _ = 0 := by rw [ha, neg_zero] }
  -- Map ψ(u) = (u - 1)⁻¹ - (u0 - 1)⁻¹ maps T₁ \ {1} injectively into V
  let ψ : T1 → K := fun u => (((u.1 : K) - 1)⁻¹)
  have hψ_frob : ∀ u : T1, u ≠ 1 → (ψ u) ^ q + ψ u = -1 := by
    intro u hu
    have hu_ne : (u.1 : K) - 1 ≠ 0 := by
      intro h0
      exact hu (Subtype.ext (Units.ext (sub_eq_zero.1 h0)))
    have hu_q : (u.1 : K) ^ q = ((u.1 : K))⁻¹ := by
      have h1 : (u.1 : K) ^ (q + 1) = 1 := by
        have := congrArg (fun t : Kˣ => (t : K)) u.2
        simpa using this
      rw [pow_succ] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have hsub_pow : ((u.1 : K) - 1) ^ q = (u.1 : K) ^ q - 1 := by
      rw [hq_def, sub_pow_char_pow, one_pow]
    have h1 : (ψ u) ^ q = (((u.1 : K)⁻¹ - 1))⁻¹ := by
      simp only [ψ, inv_pow, hsub_pow, hu_q]
    have hinv_ne : (u.1 : K)⁻¹ - 1 ≠ 0 := by
      intro h0
      have : (u.1 : K) = 1 := inv_eq_one.1 (sub_eq_zero.1 h0)
      exact hu_ne (by rw [this, sub_self])
    have hu0_ne : (u.1 : K) ≠ 0 := Units.ne_zero u.1
    have hsimp : (((u.1 : K)⁻¹ - 1))⁻¹ = -((u.1 : K)) * (((u.1 : K) - 1))⁻¹ := by
      have h1u : (1 : K) - (u.1 : K) ≠ 0 := sub_ne_zero.2 fun h => hu_ne (by rw [h, sub_self])
      have hstep : ((u.1 : K)⁻¹ - 1) = (1 - (u.1 : K)) / (u.1 : K) := by
        field_simp [hu0_ne]
      rw [hstep, inv_div, div_eq_mul_inv]
      have : (1 - (u.1 : K))⁻¹ = -(((u.1 : K) - 1)⁻¹) := by
        rw [show (1 : K) - (u.1 : K) = -((u.1 : K) - 1) by ring, inv_neg]
      rw [this]; ring
    rw [h1, hsimp]
    have : -((u.1 : K)) * (((u.1 : K) - 1))⁻¹ + (((u.1 : K) - 1))⁻¹ =
        -((u.1 : K) - 1) * (((u.1 : K) - 1))⁻¹ := by ring
    change -((u.1 : K)) * (((u.1 : K) - 1))⁻¹ + (((u.1 : K) - 1))⁻¹ = -1
    rw [this, neg_mul, mul_inv_cancel₀ hu_ne]
  have hψ_mem : ∀ u : T1, u ≠ 1 → ψ u - ψ u0 ∈ V := by
    intro u hu
    have hu0_ne1 : u0 ≠ 1 := (mem_erase.1 (hHsub hu0)).1
    change (ψ u - ψ u0) ^ q + (ψ u - ψ u0) = 0
    have hsub_pow : (ψ u - ψ u0) ^ q = (ψ u) ^ q - (ψ u0) ^ q := by
      rw [hq_def, sub_pow_char_pow]
    rw [hsub_pow]
    calc (ψ u) ^ q - (ψ u0) ^ q + (ψ u - ψ u0)
        = ((ψ u) ^ q + ψ u) - ((ψ u0) ^ q + ψ u0) := by abel
      _ = (-1) - (-1) := by rw [hψ_frob u hu, hψ_frob u0 hu0_ne1]
      _ = 0 := sub_self _
  have hψ_inj : Set.InjOn (fun u : T1 => ψ u - ψ u0) (S_all : Set T1) := by
    intro u _ v _ heq
    have h1 : ((u.1 : K) - 1)⁻¹ = ((v.1 : K) - 1)⁻¹ := sub_left_inj.1 heq
    have h2 : (u.1 : K) - 1 = (v.1 : K) - 1 := inv_injective h1
    exact Subtype.ext (Units.ext (sub_left_inj.1 h2))
  have hcardV : Nat.card V = q := by
    apply le_antisymm
    · let P : Polynomial K := Polynomial.X ^ q + Polynomial.X
      have hP_ne : P ≠ 0 := by
        intro h0
        have := congrArg (fun f : Polynomial K => f.coeff q) h0
        have hq1 : q ≠ 1 := by omega
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, hq1] at this
      have hP_deg : P.natDegree ≤ q := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        exact max_le le_rfl hq_pos
      have hsub : (univ.filter (fun v : K => v ∈ V)) ⊆ P.roots.toFinset := by
        intro v hv
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        have hv' : v ^ q + v = 0 := (mem_filter.1 hv).2
        simpa [P] using hv'
      calc Nat.card V = #(univ.filter (fun v : K => v ∈ V)) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ #P.roots.toFinset := card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q := hP_deg
    · have hmaps : ∀ u ∈ S_all, ψ u - ψ u0 ∈ V := fun u hu => hψ_mem u (mem_erase.1 hu).1
      calc q = #S_all := hS_all_card.symm
        _ = #(S_all.image (fun u => ψ u - ψ u0)) := (card_image_of_injOn hψ_inj).symm
        _ ≤ #(univ.filter (fun v : K => v ∈ V)) :=
            card_le_card (fun v hv => by
              obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
              exact mem_filter.2 ⟨mem_univ _, hmaps u hu⟩)
        _ = Nat.card V := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Define the Sidon set inside Additive T1 × V
  let fH : { u // u ∈ H } → Additive T1 × V := fun u =>
    (Additive.ofMul u.1, ⟨ψ u.1 - ψ u0, hψ_mem u.1 (mem_erase.1 (hHsub u.2)).1⟩)
  have hfH_inj : Function.Injective fH := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Additive T1 × V => Additive.toMul p.1) h)
  let S₀ : Finset (Additive T1 × V) := H.attach.image fH
  have hS₀_card : #S₀ = #H := by
    rw [card_image_of_injective _ hfH_inj, card_attach]
  have hS₀_sidon : S₀.IsBabaiSosSidon := by
    intro x hx y hy z hz w hw heq
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨b, hb⟩, -, rfl⟩ := mem_image.1 hy
    obtain ⟨⟨c, hc⟩, -, rfl⟩ := mem_image.1 hz
    obtain ⟨⟨d, hd⟩, -, rfl⟩ := mem_image.1 hw
    have hmul : a * b = c * d := congrArg (fun p : Additive T1 × V => Additive.toMul p.1) heq
    have hmulK : (a.1 : K) * b.1 = (c.1 : K) * d.1 := by exact_mod_cast hmul
    have haddV : (ψ a - ψ u0) + (ψ b - ψ u0) = (ψ c - ψ u0) + (ψ d - ψ u0) :=
      congrArg (fun p : Additive T1 × V => p.2.1) heq
    have haddK : ψ a + ψ b = ψ c + ψ d := by linear_combination haddV
    by_cases hab1 : a * b = 1
    · have hcd1 : c * d = 1 := by rwa [← hmul]
      have hab_eq : a = b := hHinv a ha b hb hab1
      have hcd_eq : c = d := hHinv c hc d hd hcd1
      exact .inr (.inr ⟨congrArg fH (Subtype.ext hab_eq), congrArg fH (Subtype.ext hcd_eq)⟩)
    · have hne1 : ∀ u ∈ H, (u.1 : K) - 1 ≠ 0 := fun u hu h0 =>
        (mem_erase.1 (hHsub hu)).1 (Subtype.ext (Units.ext (sub_eq_zero.1 h0)))
      have ha1 := hne1 a ha
      have hb1 := hne1 b hb
      have hc1 := hne1 c hc
      have hd1 := hne1 d hd
      set P : K := (a.1 : K) * b.1
      set s1 : K := (a.1 : K) + b.1
      set s2 : K := (c.1 : K) + d.1
      set ψsum : K := ψ a + ψ b
      have hP_ne1 : P ≠ 1 := fun h1 => hab1 (Subtype.ext (Units.ext h1))
      have heq1 : (1 + ψsum) * s1 = ψsum * (P + 1) + 2 := by
        simp only [ψsum, ψ, s1, P]
        field_simp [ha1, hb1]; ring
      have heq2 : (1 + ψsum) * s2 = ψsum * (P + 1) + 2 := by
        rw [haddK]
        simp only [ψ, s2, P, hmulK]
        field_simp [hc1, hd1]; ring
      have h1ψ_ne : 1 + ψsum ≠ 0 := by
        intro h0
        have hψ1 : ψsum = -1 := by linear_combination h0
        have h0P : (-1 : K) * (P + 1) + 2 = 0 := by
          rw [← hψ1, ← heq1, h0, zero_mul]
        have : P = 1 := by linear_combination -h0P
        exact hP_ne1 this
      have hs_eq : s1 = s2 := mul_left_cancel₀ h1ψ_ne (heq1.trans heq2.symm)
      have hfac : ((a.1 : K) - c.1) * ((a.1 : K) - d.1) = 0 := by
        linear_combination (a.1 : K) * hs_eq - hmulK
      rcases mul_eq_zero.1 hfac with h | h
      · have hac : a = c := Subtype.ext (Units.ext (sub_eq_zero.1 h))
        have hbd : b = d := mul_left_cancel (by rwa [hac] at hmul)
        exact .inl ⟨congrArg fH (Subtype.ext hac), congrArg fH (Subtype.ext hbd)⟩
      · have had : a = d := Subtype.ext (Units.ext (sub_eq_zero.1 h))
        have hbc : b = c := mul_left_cancel (by rwa [had, mul_comm c d] at hmul)
        exact .inr (.inl ⟨congrArg fH (Subtype.ext had), congrArg fH (Subtype.ext hbc)⟩)
  -- Transport to ZMod (q + 1) × (Fin m → ZMod p)
  let e1 : Additive T1 ≃+ ZMod (q + 1) :=
    (SidonTorus.zmodAddEquivAdditiveOfIsCyclic T1).symm.trans (SidonTorus.zmodAddEquivOfEq hcardT1)
  let e2 : V ≃+ (Fin m → ZMod p) :=
    SidonTorus.addEquivPiZMod p m V (fun v => by
      apply Subtype.ext
      change (p : ℕ) • v.1 = 0
      rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]) hcardV
  let e : Additive T1 × V ≃+ ZMod (q + 1) × (Fin m → ZMod p) := e1.prodCongr e2
  refine ⟨S₀.image e, hS₀_sidon.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, hS₀_card]
  exact hq_le

end Finset
