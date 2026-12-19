module

public import KnownResults.RingTheory.ZMod.DifferencesUpToMultipliers
public import KnownResultsPaperLib.Combinatorics.ArcTransitiveCirculant

/-!
# Kovács's classification of arc-transitive circulants

A Cayley digraph of a group `G` is *normal* when the left translations form a normal subgroup of its
automorphism group (`Digraph.IsNormalCayley`): the automorphisms that fix `1` are then automorphisms
of the group `G`.

Let `G` be a finite cyclic group and `S` a generating set of `G` without `1`. The Cayley digraph of
`S` is arc-transitive exactly in four cases (`Digraph.isArcTransitive_cayley_iff_kovacs`):

* it is complete;
* it is normal, and `S` is the orbit of a generator under a group of automorphisms of `G`;
* it is the tensor product of a complete digraph on `d > 3` vertices and a smaller connected
  arc-transitive circulant of order coprime to `d`;
* it is the lexicographic product of a smaller connected arc-transitive circulant and an empty
  digraph.

The proof is by induction on the order of `G`, with the classification of the Schur rings over `G`.
When the Schur ring is a tensor product, an automorphism that fixes `1` splits into one for each
factor. When it is an orbit ring, an automorphism that fixes `1` respects the differences up to
multipliers, and `ZMod.eq_self_of_sub_eq_mul_sub` says when it is a multiplication.

**Sources.** I. Kovács, "Classifying arc-transitive circulants", J. Algebraic Combin. 20 (2004)
353–358, Theorem 1, p. 354; the third case is written there as a lexicographic product with `d`
copies of a digraph removed, and as a tensor product in Theorem 4, p. 355. Also C. H. Li,
"Permutation groups with a cyclic regular subgroup and arc transitive circulants", J. Algebraic
Combin. 21 (2005) 131–136. Kovács takes the normal case from S. Evdokimov and I. Ponomarenko,
"Characterization of cyclotomic schemes and normal Schur rings over a cyclic group", Algebra i
Analiz 14 (2002), no. 2, 11–55; the proof here is direct. The Lean rests on PaperLib's Schur rings
and digraphs (`PaperLib/Algebra/SchurRing/`, `PaperLib/Combinatorics/Digraph/`, release v4.36.0;
PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Algebra.SchurRing
open _root_.SchurRing (cayleyDigraphAut leftMulSubgroup leftMulPermHom mem_cayleyDigraphAut_iff
  leftMulSubgroup_le_cayleyDigraphAut)

namespace Digraph

/-! ### Normal Cayley digraphs -/

section Normal

variable {G : Type*} [Group G]

/-- The Cayley digraph of `S` is **normal** when the left translations form a normal subgroup of its
automorphism group. -/
def IsNormalCayley (S : Set G) : Prop :=
  ((leftMulSubgroup G).subgroupOf (cayleyDigraphAut S)).Normal

/-- A Cayley digraph is normal if and only if its automorphisms that fix `1` are automorphisms of
the group. -/
theorem isNormalCayley_iff {S : Set G} : IsNormalCayley S ↔
    ∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y := by
  have hle := leftMulSubgroup_le_cayleyDigraphAut S
  constructor
  · intro hN σ hσ h1 x y
    obtain ⟨h, hh⟩ := Subgroup.mem_subgroupOf.mp (hN.conj_mem ⟨Equiv.mulLeft x, mulLeft_mem hle x⟩
      (Subgroup.mem_subgroupOf.mpr (mulLeft_mem le_rfl x)) ⟨σ, hσ⟩)
    have h2 : ∀ z, h * σ z = σ (x * z) := fun z => by
      have h3 := Equiv.congr_fun hh (σ z)
      change h * σ z = σ (x * σ⁻¹ (σ z)) at h3
      rwa [show σ⁻¹ (σ z) = z from σ.symm_apply_apply z] at h3
    have h3 := h2 1
    rw [h1, mul_one, mul_one] at h3
    rw [← h2, h3]
  · intro h
    refine ⟨fun n hn σ => ?_⟩
    obtain ⟨g, hg⟩ := Subgroup.mem_subgroupOf.mp hn
    have hτ := h (Equiv.mulLeft (σ.1 1)⁻¹ * σ.1)
      ((cayleyDigraphAut S).mul_mem (mulLeft_mem hle _) σ.2) (inv_mul_cancel _)
    refine Subgroup.mem_subgroupOf.mpr ⟨σ.1 g * (σ.1 1)⁻¹, Equiv.ext fun y => ?_⟩
    change σ.1 g * (σ.1 1)⁻¹ * y = σ.1 (n.1 (σ.1⁻¹ y))
    have h2 := hτ g (σ.1⁻¹ y)
    change (σ.1 1)⁻¹ * σ.1 (g * σ.1⁻¹ y) =
      (σ.1 1)⁻¹ * σ.1 g * ((σ.1 1)⁻¹ * σ.1 (σ.1⁻¹ y)) at h2
    rw [show σ.1 (σ.1⁻¹ y) = y from σ.1.apply_symm_apply y, mul_assoc, mul_right_inj] at h2
    rw [← hg]
    change _ = σ.1 (g * σ.1⁻¹ y)
    rw [h2, mul_assoc]

end Normal

/-! ### The cases, inside the group -/

section Cases

variable {G : Type*} [CommGroup G]

/-- `S` is a union of cosets of a subgroup other than `1`. -/
def IsPeriodicSet (S : Set G) : Prop := ∃ L : Subgroup G, L ≠ ⊥ ∧ ∀ x ∈ S, ∀ l ∈ L, x * l ∈ S

/-- `G` is the direct product of `D`, of order more than `3`, and `E ≠ 1`, and `S` is the product of
the elements of `D` other than `1` and a subset of `E`. -/
def IsDecomposedSet (S : Set G) : Prop :=
  ∃ D E : Subgroup G, D ⊓ E = ⊥ ∧ D ⊔ E = ⊤ ∧ 3 < Nat.card D ∧ E ≠ ⊥ ∧
    (∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x ∈ D, σ x ∈ D) ∧ (∀ e ∈ E, e ∉ S) ∧
    ∀ d ∈ D, d ≠ 1 → ∀ d' ∈ D, d' ≠ 1 → ∀ e ∈ E, d * e ∈ S → d' * e ∈ S

variable [Finite G] [IsCyclic G]

/-- A permutation that fixes `1` of a cyclic group of order at most `3` is an automorphism. -/
theorem map_mul_of_card_le_three (h3 : Nat.card G ≤ 3) {σ : G → G} (hσ : Function.Injective σ)
    (h1 : σ 1 = 1) (x y : G) : σ (x * y) = σ x * σ y := by
  have key : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ f : ZMod n → ZMod n, Function.Injective f → f 0 = 0 →
      ∀ a b, f (a + b) = f a + f b := by
    intro n hn hn3
    interval_cases n <;> decide
  let φ := zmodCyclicMulEquiv (G := G) inferInstance
  have h := key _ Nat.card_pos h3 (fun a => (φ.symm (σ (φ (Multiplicative.ofAdd a)))).toAdd)
    (fun a b hab => by simpa using hσ (φ.symm.injective hab)) (by simp [h1])
    (φ.symm x).toAdd (φ.symm y).toAdd
  apply φ.symm.injective
  rw [map_mul]
  exact Multiplicative.toAdd.injective (by simpa using h)

/-- The orbit case. -/
theorem cases_of_orbit {S : Set G} (h1S : 1 ∉ S) (K : Subgroup (MulAut G)) {g : G}
    (hg : Subgroup.zpowers g = ⊤) (hSK : S = {h | ∃ κ ∈ K, κ g = h})
    (hP : ∀ σ ∈ cayleyDigraphAut S, ∀ x y, ∃ κ ∈ K, κ (x⁻¹ * y) = (σ x)⁻¹ * σ y) :
    S = {1}ᶜ ∨ (∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y) ∨
      IsPeriodicSet S ∨ IsDecomposedSet S := by
  -- the group as `ZMod n`
  have hgm : ∀ x, x ∈ Subgroup.zpowers g := fun x => hg ▸ Subgroup.mem_top x
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := hn ▸ Nat.card_pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hog : orderOf g = n := by rw [← hn, ← Nat.card_zpowers, hg, Subgroup.card_top]
  let φ := zmodMulEquivOfGenerator hgm hn
  let w : ZMod n → G := fun a => φ (Multiplicative.ofAdd a)
  have hw1 : w 1 = g := zmodMulEquivOfGenerator_apply_ofAdd_one hgm hn
  have hw0 : w 0 = 1 := map_one φ
  have hwadd : ∀ a b, w (a + b) = w a * w b := fun a b => map_mul φ _ _
  have hwsub : ∀ a b, (w b)⁻¹ * w a = w (a - b) := fun a b => by
    rw [inv_mul_eq_iff_eq_mul, ← hwadd, add_sub_cancel]
  have hwinj : Function.Injective w := fun a b h => φ.injective h
  have hwsurj : ∀ x, ∃ a, w a = x := fun x => ⟨(φ.symm x).toAdd, φ.apply_symm_apply x⟩
  have hwz : ∀ (i : ℤ) a, w a ^ i = w (i * a) := fun i a => by
    change φ _ ^ i = φ _
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]
  have hwk : ∀ (κ : MulAut G) u, κ g = w u → ∀ a, κ (w a) = w (u * a) := fun κ u hu a => by
    have h2 : w a = g ^ (a.val : ℤ) := by
      rw [← hw1, hwz, mul_one, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
    rw [h2, map_zpow, hu, hwz, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id, mul_comm]
  -- the multipliers
  let U : Subgroup (ZMod n)ˣ :=
    { carrier := {u | ∃ κ ∈ K, κ g = w u}
      one_mem' := ⟨1, K.one_mem, by rw [Units.val_one, hw1]; rfl⟩
      mul_mem' := by
        rintro a b ⟨κ, hκ, ha⟩ ⟨κ', hκ', hb⟩
        refine ⟨κ * κ', K.mul_mem hκ hκ', ?_⟩
        change κ (κ' g) = _
        rw [hb, hwk κ _ ha, Units.val_mul]
      inv_mem' := by
        rintro a ⟨κ, hκ, ha⟩
        refine ⟨κ⁻¹, K.inv_mem hκ, κ.injective ?_⟩
        rw [hwk κ _ ha, Units.mul_inv, hw1]
        exact κ.apply_symm_apply g }
  have hKU : ∀ κ ∈ K, ∃ u ∈ U, κ g = w u := by
    intro κ hκ
    obtain ⟨u, hu⟩ := hwsurj (κ g)
    obtain ⟨v, hv⟩ := hwsurj (κ⁻¹ g)
    have huv : u * v = 1 := hwinj (by
      rw [← hwk κ u hu.symm, hv, hw1]
      exact κ.apply_symm_apply g)
    exact ⟨Units.mkOfMulEqOne u v huv, ⟨κ, hκ, hu.symm⟩, hu.symm⟩
  have hSU : ∀ a, w a ∈ S ↔ ∃ u ∈ U, (u : ZMod n) = a := by
    intro a
    rw [hSK]
    constructor
    · rintro ⟨κ, hκ, h⟩
      obtain ⟨u, hu, h2⟩ := hKU κ hκ
      exact ⟨u, hu, hwinj (h2.symm.trans h)⟩
    · rintro ⟨u, ⟨κ, hκ, h⟩, rfl⟩
      exact ⟨κ, hκ, h⟩
  have hSo : ∀ x ∈ S, orderOf x = n := by
    rw [hSK]
    rintro _ ⟨κ, -, rfl⟩
    rw [MulEquiv.orderOf_eq, hog]
  by_cases hU1 : ∀ u ∈ U, ((u : ZMod n) - 1) * (u - 1) = 0 → u = 1
  swap
  · -- the set is periodic
    push Not at hU1
    obtain ⟨u, hu, hu2, hu1⟩ := hU1
    refine Or.inr (Or.inr (Or.inl ⟨Subgroup.zpowers (w (u - 1)), fun h => hu1 ?_, ?_⟩))
    · rw [Subgroup.zpowers_eq_bot, ← hw0] at h
      exact Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp (hwinj h))
    · rintro x hx _ ⟨i, rfl⟩
      obtain ⟨a, rfl⟩ := hwsurj x
      obtain ⟨v, hv, rfl⟩ := (hSU a).mp hx
      change w v * w (u - 1) ^ i ∈ S
      rw [hwz, ← hwadd, hSU]
      refine ⟨v * u ^ (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * i).val, U.mul_mem hv (U.pow_mem hu _), ?_⟩
      have h2 := ZMod.one_add_pow_of_mul_self hu2 (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * i).val
      rw [add_sub_cancel, ZMod.natCast_val, ZMod.cast_id] at h2
      rw [Units.val_mul, Units.val_pow_eq_pow_val, h2]
      linear_combination (i : ZMod n) * (u - 1) * v.mul_inv
  by_cases hU2 : ∀ p, p.Prime → 3 < p → ∀ hpn : p ∣ n, ¬ p ∣ n / p →
      ∃ u : (ZMod n)ˣ, ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) u = 1 ∧ u ∉ U
  · -- the digraph is normal
    refine Or.inr (Or.inl fun σ hσ h1 => ?_)
    obtain ⟨κ, hκ, hκg⟩ := hP σ hσ 1 g
    rw [h1, inv_one, one_mul, one_mul] at hκg
    have hwi : ∀ x, w (φ.symm x).toAdd = x := fun x => φ.apply_symm_apply x
    let f : ZMod n → ZMod n := fun a => (φ.symm (κ⁻¹ (σ (w a)))).toAdd
    have hf : ∀ a, w (f a) = κ⁻¹ (σ (w a)) := fun a => hwi _
    have hid := ZMod.eq_self_of_sub_eq_mul_sub hn0 hU1 hU2 (f := f)
      (hwinj (by rw [hf, hw0, h1, map_one]))
      (hwinj (by rw [hf, hw1, ← hκg]; exact κ.symm_apply_apply g))
      (fun a b => by
        obtain ⟨κ', hκ', h2⟩ := hP σ hσ (w b) (w a)
        obtain ⟨u, hu, h3⟩ := hKU (κ⁻¹ * κ') (K.mul_mem (K.inv_mem hκ) hκ')
        refine ⟨u, hu, hwinj ?_⟩
        rw [← hwsub, hf, hf, ← map_inv, ← map_mul, ← h2, hwsub, ← hwk _ _ h3]
        rfl)
    have hσκ : ∀ x, σ x = κ x := fun x => by
      obtain ⟨a, rfl⟩ := hwsurj x
      have h2 := hf a
      rw [hid] at h2
      exact ((congrArg κ h2).trans (κ.apply_symm_apply _)).symm
    intro x y
    rw [hσκ, hσκ, hσκ, map_mul]
  · -- the set is decomposed
    push Not at hU2
    obtain ⟨p, hp, hp3, hpn, hpp, hU⟩ := hU2
    have hnp : n / p * p = n := Nat.div_mul_cancel hpn
    have hnp0 : n / p ≠ 0 := fun h => hn0 (by rw [← hnp, h, zero_mul])
    let D := Subgroup.zpowers (g ^ (n / p))
    let E := Subgroup.zpowers (g ^ p)
    have hD : Nat.card D = p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hnp0 (by rw [hog]; exact Nat.div_dvd_of_dvd hpn),
        hog, Nat.div_div_self hpn hn0]
    have hE : Nat.card E = n / p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (hog ▸ hpn), hog]
    have hcop : (Nat.card D).Coprime (Nat.card E) := by
      rw [hD, hE]
      exact hp.coprime_iff_not_dvd.mpr hpp
    have hC := Subgroup.isComplement'_of_coprime (by rw [hD, hE, hn, mul_comm, hnp]) hcop
    have hDo : ∀ d ∈ D, d ≠ 1 → orderOf d = p := fun d hd hd1 =>
      ((Nat.dvd_prime hp).mp (hD ▸ Subgroup.orderOf_dvd_natCard D hd)).resolve_left
        fun h => hd1 (orderOf_eq_one_iff.mp h)
    have hDEo : ∀ d ∈ D, d ≠ 1 → ∀ e ∈ E, orderOf (d * e) = p * orderOf e := by
      intro d hd hd1 e he
      rw [(Commute.all d e).orderOf_mul_eq_mul_orderOf_of_coprime, hDo d hd hd1]
      rw [hDo d hd hd1]
      exact (hp.coprime_iff_not_dvd.mpr hpp).coprime_dvd_right
        (hE ▸ Subgroup.orderOf_dvd_natCard E he)
    have hES : ∀ e ∈ E, e ∉ S := fun e he heS => by
      have h2 := Subgroup.orderOf_dvd_natCard E he
      rw [hSo e heS, hE] at h2
      exact hpp (hpn.trans h2)
    have hex : ∀ d ∈ D, d ≠ 1 → ∀ d' ∈ D, d' ≠ 1 → ∀ e ∈ E, d * e ∈ S → d' * e ∈ S := by
      intro d hd hd1 d' hd' hd1' e he hde
      obtain ⟨a, ha⟩ := hwsurj (d * e)
      obtain ⟨b, hb⟩ := hwsurj (d' * e)
      rw [← ha] at hde
      obtain ⟨v, hv, rfl⟩ := (hSU a).mp hde
      -- `b` is a unit
      have hgb : g ∈ Subgroup.zpowers (d' * e) := by
        rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hDEo d' hd' hd1' e he, ← hDEo d hd hd1 e he,
          ← ha, hSo _ hde, hog]
      obtain ⟨i, hi⟩ := hgb
      change (d' * e) ^ i = g at hi
      rw [← hb, hwz, ← hw1] at hi
      let b' := Units.mkOfMulEqOne b (i : ZMod n) (by rw [mul_comm]; exact hwinj hi)
      have hdd : d * d'⁻¹ ∈ D := D.mul_mem hd (D.inv_mem hd')
      obtain ⟨j, hj⟩ := hdd
      change (g ^ (n / p)) ^ j = d * d'⁻¹ at hj
      have hvb : (v : ZMod n) - b = j * ((n / p : ℕ) : ZMod n) := by
        apply hwinj
        rw [← hwsub, ha, hb, ← hwz]
        have h2 : w ((n / p : ℕ) : ZMod n) = g ^ (n / p) := by
          rw [← zpow_natCast, ← hw1, hwz, mul_one, Int.cast_natCast]
        rw [h2, hj]
        rw [mul_inv_rev, mul_comm d e, mul_assoc, mul_left_comm d'⁻¹, inv_mul_cancel_left,
          mul_comm]
      have hcast : ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) (v : ZMod n) =
          ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) b := by
        rw [← sub_eq_zero, ← map_sub, hvb, map_mul, map_natCast, ZMod.natCast_self, mul_zero]
      have h2 := hU (v⁻¹ * b') (by
        rw [Units.val_mul, map_mul]
        change _ * ZMod.castHom _ _ b = 1
        rw [← hcast, ← map_mul, Units.inv_mul, map_one])
      rw [← hb, hSU]
      exact ⟨v * (v⁻¹ * b'), U.mul_mem hv h2, by rw [mul_inv_cancel_left]; rfl⟩
    by_cases hE1 : E = ⊥
    · left
      have hDtop : D = ⊤ := by
        have h2 := hC.sup_eq_top
        change D ⊔ E = ⊤ at h2
        rwa [hE1, sup_bot_eq] at h2
      have hg1 : g ≠ 1 := fun h => by
        rw [h, orderOf_one] at hog
        rw [← hog] at hpn
        exact hp.one_lt.ne' (Nat.dvd_one.mp hpn)
      ext x
      refine ⟨fun hx h => h1S (h ▸ hx), fun hx => ?_⟩
      have h2 := hex g (hDtop ▸ Subgroup.mem_top g) hg1 x (hDtop ▸ Subgroup.mem_top x) hx 1
        E.one_mem (by
          rw [mul_one, ← hw1, hSU]
          exact ⟨1, U.one_mem, Units.val_one⟩)
      rwa [mul_one] at h2
    · refine Or.inr (Or.inr (Or.inr ⟨D, E, hC.disjoint.eq_bot, hC.sup_eq_top, by rwa [hD], hE1,
        fun σ hσ h1 x hx => ?_, hES, hex⟩))
      obtain ⟨κ, -, h2⟩ := hP σ hσ 1 x
      rw [h1, inv_one, one_mul, one_mul] at h2
      rw [← h2, IsCyclic.mem_zpowers_iff_orderOf_dvd, MulEquiv.orderOf_eq,
        ← IsCyclic.mem_zpowers_iff_orderOf_dvd]
      exact hx

omit [IsCyclic G] in
/-- The automorphisms of a Cayley digraph that fix `1` preserve a union of basic sets. -/
theorem apply_mem_of_isASet {S T : Set G} (hT : (cayleySchurRing S).IsASet T) {σ : Equiv.Perm G}
    (hσ : σ ∈ cayleyDigraphAut S) (h1 : σ 1 = 1) {x : G} (hx : x ∈ T) : σ x ∈ T :=
  hT x hx (mem_ofPermGroup_basicSet.mpr ⟨σ, hσ, h1, rfl⟩)

/-- From a factor `S₁` of `S` on a subgroup `H` to `S`. -/
theorem cases_of_factor {S : Set G} {H K : Subgroup G} (hHK : H ⊓ K = ⊥) (hHK' : H ⊔ K = ⊤)
    (hK1 : K ≠ ⊥) (hHA : (cayleySchurRing S).IsASubgroup H) {S₁ : Set H} {S₂ : Set K}
    (hS : ∀ (a : H) (b : K), (a * b : G) ∈ S ↔ a ∈ S₁ ∧ b ∈ S₂)
    (hset : (cayleySchurRing S).IsASet (Subtype.val '' S₁)) (h1 : 1 ∉ S₁)
    (h : S₁ = {1}ᶜ ∨
      (∀ σ ∈ cayleyDigraphAut S₁, σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y) ∨
      IsPeriodicSet S₁ ∨ IsDecomposedSet S₁) :
    (∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x ∈ H, ∀ y ∈ H, σ (x * y) = σ x * σ y) ∨
      IsPeriodicSet S ∨ IsDecomposedSet S := by
  have hex : ∀ x : G, ∃ (a : H) (b : K), x = a * b := fun x => by
    obtain ⟨a, ha, b, hb, h⟩ := Subgroup.mem_sup.mp (hHK' ▸ Subgroup.mem_top x)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩
  -- an automorphism that fixes `1` restricts to `H`
  have hres : ∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∃ τ ∈ cayleyDigraphAut S₁, τ 1 = 1 ∧
      ∀ x : H, (τ x : G) = σ x := by
    intro σ hσ hσ1
    have hiff : ∀ x, σ x ∈ H ↔ x ∈ H := fun x => by
      have h2 := inv_mul_mem_iff (S := (H : Set G)) hHA hσ 1 x
      rwa [hσ1, inv_one, one_mul, one_mul] at h2
    refine ⟨σ.subtypePerm hiff, mem_cayleyDigraphAut_iff.mpr fun u v => ?_, Subtype.ext hσ1,
      fun _ => rfl⟩
    have h2 := inv_mul_mem_iff hset hσ (u : G) v
    have h3 : ∀ z : H, (z : G) ∈ Subtype.val '' S₁ ↔ z ∈ S₁ := fun z =>
      Subtype.val_injective.mem_set_image
    exact (h3 ((σ.subtypePerm hiff u)⁻¹ * σ.subtypePerm hiff v)).symm.trans
      (h2.trans (h3 (u⁻¹ * v)))
  have hhom : (∀ σ ∈ cayleyDigraphAut S₁, σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y) →
      ∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x ∈ H, ∀ y ∈ H, σ (x * y) = σ x * σ y := by
    intro hN σ hσ hσ1 x hx y hy
    obtain ⟨τ, hτ, hτ1, hτσ⟩ := hres σ hσ hσ1
    have h2 := congrArg Subtype.val (hN τ hτ hτ1 ⟨x, hx⟩ ⟨y, hy⟩)
    rw [Subgroup.coe_mul, hτσ, hτσ, hτσ] at h2
    exact h2
  rcases h with h | h | ⟨L, hL, h⟩ | ⟨D, E, hDE, hDE', hD3, hE1, hDσ, hES, hexch⟩
  · rcases Nat.lt_or_ge 3 (Nat.card H) with h3 | h3
    · refine Or.inr (Or.inr ⟨H, K, hHK, hHK', h3, hK1,
        fun σ hσ hσ1 x hx => apply_mem_of_isASet hHA hσ hσ1 hx, fun e he heS => ?_,
        fun d hd hd1 d' hd' hd1' e he hde => ?_⟩)
      · exact h1 ((hS 1 ⟨e, he⟩).mp (by simpa using heS)).1
      · refine (hS ⟨d', hd'⟩ ⟨e, he⟩).mpr ⟨?_, ((hS ⟨d, hd⟩ ⟨e, he⟩).mp hde).2⟩
        rw [h]
        exact fun h2 => hd1' (congrArg Subtype.val h2)
    · exact Or.inl (hhom fun σ _ hσ1 => map_mul_of_card_le_three h3 σ.injective hσ1)
  · exact Or.inl (hhom h)
  · refine Or.inr (Or.inl ⟨L.map H.subtype, ?_, ?_⟩)
    · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective]
    · rintro x hx _ ⟨l, hl, rfl⟩
      obtain ⟨a, b, rfl⟩ := hex x
      obtain ⟨ha, hb⟩ := (hS a b).mp hx
      have h2 := (hS (a * l) b).mpr ⟨h a ha l hl, hb⟩
      rwa [Subgroup.coe_mul, mul_right_comm] at h2
  · have hsplit : ∀ x ∈ E.map H.subtype ⊔ K, ∃ e ∈ E, ∃ b : K, x = e * b := fun x hx => by
      obtain ⟨_, ⟨e, he, rfl⟩, b, hb, h⟩ := Subgroup.mem_sup.mp hx
      exact ⟨e, he, ⟨b, hb⟩, h.symm⟩
    refine Or.inr (Or.inr ⟨D.map H.subtype, E.map H.subtype ⊔ K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · refine (Subgroup.eq_bot_iff_forall _).mpr ?_
      rintro _ ⟨⟨d, hd, rfl⟩, hd2⟩
      obtain ⟨e, he, b, h⟩ := hsplit _ hd2
      change (d : G) = e * b at h
      have hb : (b : G) = 1 := by
        refine Subgroup.mem_bot.mp (hHK ▸ ⟨?_, b.2⟩)
        have h2 : (b : G) = (e⁻¹ * d : H) := by
          rw [Subgroup.coe_mul, h, Subgroup.coe_inv, inv_mul_cancel_left]
        rw [h2]
        exact SetLike.coe_mem _
      rw [hb, mul_one] at h
      have h3 : d ∈ D ⊓ E := ⟨hd, by rw [Subtype.ext h]; exact he⟩
      rw [hDE, Subgroup.mem_bot] at h3
      rw [h3, map_one]
    · rw [← sup_assoc, ← Subgroup.map_sup, hDE', ← MonoidHom.range_eq_map, Subgroup.range_subtype,
        hHK']
    · rwa [Subgroup.card_map_of_injective H.subtype_injective]
    · exact fun h => hK1 (le_bot_iff.mp (h ▸ le_sup_right))
    · rintro σ hσ hσ1 _ ⟨d, hd, rfl⟩
      obtain ⟨τ, hτ, hτ1, hτσ⟩ := hres σ hσ hσ1
      exact ⟨τ d, hDσ τ hτ hτ1 d hd, hτσ d⟩
    · intro x hx hxS
      obtain ⟨e, he, b, rfl⟩ := hsplit x hx
      exact hES e he ((hS e b).mp hxS).1
    · rintro _ ⟨d, hd, rfl⟩ hd1 _ ⟨d', hd', rfl⟩ hd1' x hx hdx
      obtain ⟨e, he, b, rfl⟩ := hsplit x hx
      change (d : G) * (e * b) ∈ S at hdx
      change (d' : G) * (e * b) ∈ S
      rw [← mul_assoc] at hdx ⊢
      obtain ⟨h2, hb⟩ := (hS (d * e) b).mp hdx
      exact (hS (d' * e) b).mpr ⟨hexch d hd (fun h => hd1 (by rw [h, map_one])) d' hd'
        (fun h => hd1' (by rw [h, map_one])) e he h2, hb⟩

end Cases

/-- The four cases, inside the group: a generating set without `1` whose Cayley digraph is
arc-transitive is `{1}ᶜ`, or its Cayley digraph is normal, or it is a union of cosets, or it is
decomposed. -/
theorem cases_of_isArcTransitive {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (h1 : 1 ∉ S) (hS : (cayley G S).IsArcTransitive) :
    S = {1}ᶜ ∨ (∀ σ ∈ cayleyDigraphAut S, σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y) ∨
      IsPeriodicSet S ∨ IsDecomposedSet S := by
  obtain ⟨N, hN⟩ : ∃ N, Nat.card G = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing G with
  | _ N ih => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · left
    rw [Subgroup.closure_empty] at hgen
    have h2 : ∀ x : G, x = 1 := fun x => Subgroup.mem_bot.mp (hgen ▸ Subgroup.mem_top x)
    ext x
    simp [h2 x]
  have hmem := mem_cayleySchurRing_basicSet hS hs
  have hs1 : s ≠ 1 := fun h => h1 (h ▸ hs)
  rcases isTraditional_of_isCyclic (cayleySchurRing S) with h | ⟨K, hK, h⟩ | h | h
  · left
    ext x
    rw [← hmem, ((isTrivial_iff _).mp h).2 s hs1 x]
    rfl
  · have hSK : S = {h | ∃ σ ∈ K, σ s = h} := by
      ext x
      rw [← hmem, h, mem_orbit_basicSet_iff]
      rfl
    refine cases_of_orbit h1 K (top_le_iff.mp (hgen ▸ (Subgroup.closure_le _).mpr ?_)) hSK
      fun σ hσ x y => ?_
    · have h2 := (inv_mul_mem_iff ((cayleySchurRing S).isASet_basicSet (x⁻¹ * y)) hσ x y).mpr
        ((cayleySchurRing S).mem_basicSet_self _)
      rw [SetLike.mem_coe, h, mem_orbit_basicSet_iff] at h2
      exact h2
    · rw [hSK]
      rintro _ ⟨σ, -, rfl⟩
      exact IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (MulEquiv.orderOf_eq σ s).dvd
  · obtain ⟨H, K, S₁, S₂, e, hH1, hK1, hHA, hKA, he, hSe, ⟨hset1, hg1, h11, ha1⟩,
      ⟨hset2, hg2, h12, ha2⟩⟩ := exists_factors hgen hS hs h
    have hinf : H ⊓ K = ⊥ := by
      refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
      have h2 : e (⟨x, hx.1⟩, 1) = e (1, ⟨x, hx.2⟩) := by rw [he, he]; simp
      exact congrArg Subtype.val (Prod.ext_iff.mp (e.injective h2)).1
    have hsup : H ⊔ K = ⊤ := by
      refine _root_.eq_top_iff.mpr fun x _ => ?_
      obtain ⟨p, rfl⟩ := e.surjective x
      rw [he]
      exact Subgroup.mul_mem_sup p.1.2 p.2.2
    have hcard : ∀ {L M : Subgroup G}, L ⊓ M = ⊥ → M ≠ ⊥ → Nat.card L < N := by
      intro L M hLM hM
      rw [← hN]
      refine lt_of_le_of_ne (Subgroup.card_le_card_group L) fun h2 => hM ?_
      rw [L.eq_top_of_card_eq h2, top_inf_eq] at hLM
      exact hLM
    have h2 := cases_of_factor hinf hsup hK1 hHA (fun a b => by rw [← he (a, b), hSe]) hset1 h11
      (ih _ (hcard hinf hK1) hg1 h11 ha1 rfl)
    have h3 := cases_of_factor (inf_comm H K ▸ hinf) (sup_comm H K ▸ hsup) hH1 hKA
      (fun b a => by rw [mul_comm, ← he (a, b), hSe, and_comm]) hset2 h12
      (ih _ (hcard (inf_comm H K ▸ hinf) hH1) hg2 h12 ha2 rfl)
    rcases h2 with h2 | h2
    swap
    · exact Or.inr (Or.inr h2)
    rcases h3 with h3 | h3
    swap
    · exact Or.inr (Or.inr h3)
    refine Or.inr (Or.inl fun σ hσ hσ1 => ?_)
    -- an automorphism that fixes `1` splits into its restrictions to the factors
    have hsplit : ∀ a ∈ H, ∀ b ∈ K, σ (a * b) = σ a * σ b := by
      intro a ha b hb
      have h4 : (σ a)⁻¹ * σ (a * b) ∈ K :=
        (inv_mul_mem_iff (S := (K : Set G)) hKA hσ a (a * b)).mpr (by simpa using hb)
      have h5 : (σ b)⁻¹ * σ (a * b) ∈ H :=
        (inv_mul_mem_iff (S := (H : Set G)) hHA hσ b (a * b)).mpr (by
          simpa [mul_comm a b] using ha)
      have h6 : (σ a * σ b)⁻¹ * σ (a * b) ∈ H ⊓ K := by
        constructor
        · rw [mul_inv, mul_assoc]
          exact H.mul_mem (H.inv_mem (apply_mem_of_isASet hHA hσ hσ1 ha)) h5
        · rw [mul_inv, mul_comm (σ a)⁻¹, mul_assoc]
          exact K.mul_mem (K.inv_mem (apply_mem_of_isASet hKA hσ hσ1 hb)) h4
      rw [hinf, Subgroup.mem_bot, inv_mul_eq_one] at h6
      exact h6.symm
    intro x y
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective y
    rw [he, he]
    change σ (a * b * (c * d)) = σ (a * b) * σ (c * d)
    rw [mul_mul_mul_comm, hsplit _ (H.mul_mem a.2 c.2) _ (K.mul_mem b.2 d.2), hsplit _ a.2 _ b.2,
      hsplit _ c.2 _ d.2, h2 σ hσ hσ1 _ a.2 _ c.2, h3 σ hσ hσ1 _ b.2 _ d.2, mul_mul_mul_comm]
  · obtain ⟨H, L, hH1, hHL, hL, -, hHA, hLA, hper⟩ := h
    refine Or.inr (Or.inr (Or.inl ⟨H, hH1, fun x hx l hl => ?_⟩))
    have hxL : x ∉ L := fun hxL => by
      refine hL (top_le_iff.mp (hgen ▸ (Subgroup.closure_le L).mpr fun y hy => ?_))
      refine hLA x hxL ?_
      rw [SetLike.mem_coe, Algebra.SchurRing.basicSet_eq_of_mem _
        (Algebra.SchurRing.basicSet_mem _ s) ((hmem x).mpr hx)]
      exact (hmem y).mpr hy
    have h2 := hper x hxL l hl
    rwa [Algebra.SchurRing.basicSet_eq_of_mem _ (Algebra.SchurRing.basicSet_mem _ s)
      ((hmem x).mpr hx), hmem] at h2

/-! ### The classification -/

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- If the connection set of an arc-transitive circulant is a union of cosets of some subgroup other
than `1`, the circulant is the lexicographic product of a smaller one and an empty digraph. -/
theorem exists_lexProd_of_isPeriodicSet {S : Set G} (hgen : Subgroup.closure S = ⊤) (h1 : 1 ∉ S)
    (hS : (cayley G S).IsArcTransitive) {s : G} (hs : s ∈ S) (hper : IsPeriodicSet S) :
    ∃ (H : Subgroup G) (T : Set (G ⧸ H)), H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ H) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley (G ⧸ H) T).lexProd (⊥ : Digraph H))) := by
  obtain ⟨L, hL1, hL⟩ := hper
  -- the subgroup of all the periods of `S`
  let R : Subgroup G :=
    { carrier := {l | ∀ x, x * l ∈ S ↔ x ∈ S}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha x => by rw [← ha, inv_mul_cancel_right] }
  have hLR : L ≤ R := fun l hl x =>
    ⟨fun hx => by simpa using hL _ hx _ (L.inv_mem hl), fun hx => hL x hx l hl⟩
  have hRA : (cayleySchurRing S).IsASubgroup R := by
    intro l hl y hy x
    obtain ⟨σ, hσ, hσ1, rfl⟩ := mem_ofPermGroup_basicSet.mp hy
    have hσ' := mem_cayleyDigraphAut_iff.mp hσ (σ⁻¹ x⁻¹)
    have h2 : σ (σ⁻¹ x⁻¹) = x⁻¹ := σ.apply_symm_apply _
    rw [h2, inv_inv] at hσ'
    rw [hσ', hl, ← mul_one (σ⁻¹ x⁻¹)⁻¹, ← hσ', hσ1, mul_one]
  obtain ⟨T, hT⟩ := exists_lexProd hgen h1 hS hs hRA fun x hx l hl => (hl x).mpr hx
  exact ⟨R, T, fun h => hL1 (le_bot_iff.mp (h ▸ hLR)), hT⟩

/-- **Kovács's classification of arc-transitive circulants.** A connected Cayley digraph without
loops of a finite cyclic group is arc-transitive if and only if it is complete, it is normal and its
connection set is the orbit of a generator under a group of automorphisms, it is the tensor product
of a complete digraph on more than `3` vertices and a smaller connected arc-transitive circulant of
coprime order, or it is the lexicographic product of a smaller connected arc-transitive circulant
and an empty digraph. -/
theorem isArcTransitive_cayley_iff_kovacs {S : Set G} (hgen : Subgroup.closure S = ⊤) (h1 : 1 ∉ S) :
    (cayley G S).IsArcTransitive ↔
    S = {1}ᶜ ∨
    (IsNormalCayley S ∧
      ∃ (K : Subgroup (MulAut G)) (g : G), Subgroup.zpowers g = ⊤ ∧ S = {h | ∃ σ ∈ K, σ g = h}) ∨
    (∃ (D : Subgroup G) (T : Set (G ⧸ D)), 3 < Nat.card D ∧ D ≠ ⊤ ∧
      (Nat.card D).Coprime (Nat.card (G ⧸ D)) ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ D) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley D ({1}ᶜ : Set D)).tensorProd (cayley (G ⧸ D) T)))) ∨
    ∃ (H : Subgroup G) (T : Set (G ⧸ H)), H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ H) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley (G ⧸ H) T).lexProd (⊥ : Digraph H))) := by
  constructor
  swap
  · rintro (rfl | ⟨-, K, g, -, rfl⟩ | ⟨D, T, -, -, -, ⟨-, -, h2⟩, ⟨e⟩⟩ |
      ⟨H, T, -, -, ⟨-, h2, h3⟩, ⟨e⟩⟩)
    · exact isArcTransitive_cayley_compl_one
    · exact isArcTransitive_cayley_orbit K g
    · exact (isArcTransitive_cayley_compl_one.tensorProd h2).of_iso e
    · exact (h3.lexProd_bot fun v => by rwa [cayley_adj, inv_mul_cancel]).of_iso e
  intro hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · left
    rw [Subgroup.closure_empty] at hgen
    have h2 : ∀ x : G, x = 1 := fun x => Subgroup.mem_bot.mp (hgen ▸ Subgroup.mem_top x)
    ext x
    simp [h2 x]
  rcases cases_of_isArcTransitive hgen h1 hS with h | h | h |
    ⟨D, E, hDE, hDE', hD3, hE1, hDσ, hES, hexch⟩
  · exact Or.inl h
  · -- the automorphisms that fix `1` form a group of automorphisms of `G`
    refine Or.inr (Or.inl ⟨isNormalCayley_iff.mpr h,
      (cayleyDigraphAut S).comap (MulAut.toPerm G), s, ?_, ?_⟩)
    all_goals
      have hSK : S = {h | ∃ σ ∈ (cayleyDigraphAut S).comap (MulAut.toPerm G), σ s = h} := by
        ext x
        rw [← mem_cayleySchurRing_basicSet hS hs, mem_ofPermGroup_basicSet]
        constructor
        · rintro ⟨σ, hσ, hσ1, rfl⟩
          exact ⟨MulEquiv.mk' σ (h σ hσ hσ1), hσ, rfl⟩
        · rintro ⟨σ, hσ, rfl⟩
          exact ⟨MulAut.toPerm G σ, hσ, map_one σ, rfl⟩
    · refine top_le_iff.mp (hgen ▸ (Subgroup.closure_le _).mpr ?_)
      intro x hx
      rw [hSK] at hx
      obtain ⟨σ, -, rfl⟩ := hx
      exact IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (MulEquiv.orderOf_eq σ s).dvd
    · exact hSK
  · exact Or.inr (Or.inr (Or.inr (exists_lexProd_of_isPeriodicSet hgen h1 hS hs h)))
  · have hDA : (cayleySchurRing S).IsASubgroup D := by
      intro x hx y hy
      obtain ⟨σ, hσ, hσ1, rfl⟩ := mem_ofPermGroup_basicSet.mp hy
      exact hDσ σ hσ hσ1 x hx
    have hDtop : D ≠ ⊤ := fun h => hE1 (by rwa [h, top_inf_eq] at hDE)
    have hC : Subgroup.IsComplement' D E :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hDE)
        (by rw [← Subgroup.mul_normal, hDE', Subgroup.coe_top])
    have hdec : ∀ x : G, ∃ d ∈ D, ∃ e ∈ E, x = d * e := fun x =>
      ⟨_, (hC.equiv x).1.2, _, (hC.equiv x).2.2, (hC.equiv_fst_mul_equiv_snd x).symm⟩
    -- membership in `S` in terms of the two components
    have hSiff : ∀ d ∈ D, ∀ e ∈ E, d * e ∈ S ↔
        d ≠ 1 ∧ (QuotientGroup.mk (d * e) : G ⧸ D) ∈ (QuotientGroup.mk '' S : Set (G ⧸ D)) := by
      intro d hd e he
      constructor
      · exact fun h => ⟨fun hd1 => hES e he (by rwa [hd1, one_mul] at h), _, h, rfl⟩
      · rintro ⟨hd1, x, hx, hxe⟩
        obtain ⟨d', hd', e', he', rfl⟩ := hdec x
        have hd1' : d' ≠ 1 := fun h => hES e' he' (by rwa [h, one_mul] at hx)
        have hee : e'⁻¹ * e ∈ D ⊓ E := by
          refine ⟨?_, E.mul_mem (E.inv_mem he') he⟩
          have h2 := D.mul_mem (D.mul_mem hd' (QuotientGroup.eq.mp hxe)) (D.inv_mem hd)
          have h3 : d' * ((d' * e')⁻¹ * (d * e)) * d⁻¹ = e'⁻¹ * e := by
            rw [mul_inv_rev, mul_comm e'⁻¹, mul_assoc d'⁻¹, mul_inv_cancel_left, mul_left_comm,
              mul_comm d, mul_inv_cancel_right]
          rwa [h3] at h2
        rw [hDE, Subgroup.mem_bot, inv_mul_eq_one] at hee
        exact hexch d' hd' hd1' d hd hd1 e he (hee ▸ hx)
    have hequiv : ∀ d (hd : d ∈ D), ∀ e ∈ E, (hC.equiv (d * e)).1 = ⟨d, hd⟩ := fun d hd e he =>
      congrArg Prod.fst (hC.equiv.apply_symm_apply (⟨d, hd⟩, ⟨e, he⟩))
    have hbij : Function.Bijective fun x : G => ((hC.equiv x).1, (QuotientGroup.mk x : G ⧸ D)) := by
      constructor
      · intro x y hxy
        obtain ⟨d, hd, e, he, rfl⟩ := hdec x
        obtain ⟨d', hd', e', he', rfl⟩ := hdec y
        obtain ⟨h2, h3⟩ := Prod.ext_iff.mp hxy
        simp only [hequiv d hd e he, hequiv d' hd' e' he', Subtype.mk.injEq] at h2
        subst h2
        have h4 : e⁻¹ * e' ∈ D ⊓ E :=
          ⟨by simpa [mul_assoc] using QuotientGroup.eq.mp h3, E.mul_mem (E.inv_mem he) he'⟩
        rw [hDE, Subgroup.mem_bot, inv_mul_eq_one] at h4
        rw [h4]
      · rintro ⟨⟨d, hd⟩, q⟩
        induction q using QuotientGroup.induction_on with | H z => ?_
        obtain ⟨d', hd', e, he, rfl⟩ := hdec z
        refine ⟨d * e, Prod.ext (by simp only [hequiv d hd e he]) (QuotientGroup.eq.mpr ?_)⟩
        have h2 : (d * e)⁻¹ * (d' * e) = d⁻¹ * d' := by
          rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one]
        rw [h2]
        exact D.mul_mem (D.inv_mem hd) hd'
    refine Or.inr (Or.inr (Or.inl ⟨D, QuotientGroup.mk '' S, hD3, hDtop, ?_, ⟨?_, ?_, ?_⟩,
      ⟨⟨Equiv.ofBijective _ hbij, fun {a b} => ?_⟩⟩⟩))
    · have h2 := hC.symm.index_eq_card
      rw [Subgroup.index] at h2
      rw [h2]
      exact IsCyclic.coprime_card_of_inf_eq_bot hDE
    · have h2 := (QuotientGroup.mk' D).map_closure S
      rw [hgen, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective D)] at h2
      exact h2.symm
    · rintro ⟨x, hx, hx1⟩
      have hxD := (QuotientGroup.eq_one_iff x).mp hx1
      refine hDtop (top_le_iff.mp (hgen ▸ (Subgroup.closure_le D).mpr fun y hy => ?_))
      refine hDA x hxD ?_
      rw [SetLike.mem_coe, mem_cayleySchurRing_basicSet hS hx]
      exact hy
    · rw [← basicSet_ofPermGroup_eq (F := ℚ) hS hs]
      exact isArcTransitive_cayley_quotient hDA s
    · obtain ⟨d, hd, e, he, rfl⟩ := hdec a
      obtain ⟨d', hd', e', he', rfl⟩ := hdec b
      have h2 : (d * e)⁻¹ * (d' * e') = d⁻¹ * d' * (e⁻¹ * e') := by
        rw [mul_inv, mul_mul_mul_comm]
      rw [cayley_adj, h2, hSiff _ (D.mul_mem (D.inv_mem hd) hd') _ (E.mul_mem (E.inv_mem he) he'),
        ← h2]
      refine and_congr ?_ Iff.rfl
      change (hC.equiv (d * e)).1⁻¹ * (hC.equiv (d' * e')).1 ≠ 1 ↔ _
      rw [hequiv d hd e he, hequiv d' hd' e' he', Ne, Subtype.ext_iff]
      rfl

end Digraph
