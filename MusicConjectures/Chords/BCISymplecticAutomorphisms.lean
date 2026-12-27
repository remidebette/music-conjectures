module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.SymplecticGeneration
public import MusicConjectures.Chords.BCISymplecticSets

/-!
# Elements that permute the groups of symplectic transvections

Let `ω` be a nondegenerate alternating form on a space `V` of dimension `N ≥ 3` over a field of
`q = p ^ f` elements, `p ≠ 2`, and let `π` be a homomorphism from its isometry group to a group `G`,
with only scalars in its kernel. For `u ≠ 0` let `P u` be the image of the group of the
transvections with centre `u` (`transvectionImage`).

Let `r` be a prime, not `p`, that divides no `p ^ i - 1` with `0 < i < f N`, and let `y` be an
element of `G` with `y ^ r = 1`, for which conjugation permutes the groups `P u`. If it keeps one of
them, then `y` commutes with the image of `π` (`commute_of_map_conj_eq`).

*Proof.* If `y` keeps `P u`, it commutes with its `q` elements, as `r` is too large
(`commute_of_card_eq_prime_pow`). Let `S` be the set of these `u`. A set of vectors that `y` keeps,
closed under multiples, has an element of `S` if `r` does not divide its number of elements
(`exists_map_conj_eq`). So no vector of `S` is orthogonal to all of `S`. Let `X` be a class of
linked vectors of `S` (`BCISymplecticSets.lean`), `W` the space orthogonal to `X`, and `W'` the
space orthogonal to `W`. If `W` is not 0, then `W ∩ W'` without 0, or else the complement of
`W ∪ W'`, has an element of `S`, which is impossible. So `W = 0`, and `S` has all the vectors.
-/

@[expose] public section

/-- An element whose order is a prime `r` or 1, and that normalises a group of order `p ^ f`,
commutes with it if `r` divides neither `p` nor any `p ^ i - 1`, `0 < i ≤ f`. -/
theorem commute_of_card_eq_prime_pow {G : Type*} [Group G] {p f r : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hrp : ¬ r ∣ p) (h : ∀ i, 0 < i → i ≤ f → ¬ r ∣ p ^ i - 1) {y : G}
    (hy : y ^ r = 1) {N : Subgroup G} (hN : Nat.card N = p ^ f)
    (hyN : N.map (MulAut.conj y).toMonoidHom = N) {x : G} (hx : x ∈ N) : Commute y x := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; exact (pow_pos hp.pos f).ne')
  have := Fintype.ofFinite N
  let F : N → N := fun x => ⟨y * x * y⁻¹, hyN.le ⟨x, x.2, rfl⟩⟩
  have hF : ∀ (m : ℕ) (x : N), (F^[m] x).1 = y ^ m * x * (y ^ m)⁻¹ := fun m => by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ', Function.comp_apply]
      change y * (F^[m] x).1 * y⁻¹ = _
      rw [ih, pow_succ']
      group
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := F) (p := r) (n := 1)
    (funext fun x => Subtype.ext (by rw [hF, pow_one, hy]; simp))
  let C : Subgroup N := (Subgroup.centralizer {y}).subgroupOf N
  have hC : ∀ x : N, x ∈ C ↔ F x = x := fun x => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, Subtype.ext_iff]
    exact ⟨fun h => mul_inv_eq_iff_eq_mul.2 h.symm, fun h => (mul_inv_eq_iff_eq_mul.1 h).symm⟩
  have h2 : Fintype.card (Function.fixedPoints F) = Nat.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (hC x).symm)
  obtain ⟨j, hj, h3⟩ := (Nat.dvd_prime_pow hp).1 (C.card_subgroup_dvd_card.trans hN.dvd)
  rw [h2, h3, ← Nat.card_eq_fintype_card, hN] at h1
  have h4 : j = f := by
    by_contra hjf
    have h5 := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.pos hj)).1 h1.symm
    have h6 : p ^ f - p ^ j = p ^ j * (p ^ (f - j) - 1) := by
      rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hj, mul_one]
    rw [h6] at h5
    exact h (f - j) (by omega) (by omega) ((hr.dvd_mul.1 h5).resolve_left fun h7 =>
      hrp (hr.dvd_of_dvd_pow h7))
  have h5 : C = ⊤ := Subgroup.eq_top_of_card_eq C (by rw [h3, h4, hN])
  have h6 := (hC ⟨x, hx⟩).1 (by rw [h5]; trivial)
  exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val h6)

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V}
  (hω : ω.IsAlt) {G : Type*} [Group G] (π : ω.isometryGroup →* G)

/-- The image of the group of the transvections with centre `u`. -/
noncomputable def transvectionImage (u : V) : Subgroup G :=
  (π.comp (hω.symplecticTransvectionHom u)).range

theorem mem_transvectionImage {u : V} {x : G} :
    x ∈ hω.transvectionImage π u ↔ ∃ s, π (hω.symplecticTransvection u s) = x :=
  ⟨fun ⟨s, hs⟩ => ⟨s.toAdd, by rw [← hs, MonoidHom.comp_apply, symplecticTransvectionHom_apply]⟩,
    fun ⟨s, hs⟩ => ⟨Multiplicative.ofAdd s, by
      rw [← hs, MonoidHom.comp_apply, symplecticTransvectionHom_apply, toAdd_ofAdd]⟩⟩

theorem map_conj_transvectionImage (g : ω.isometryGroup) (u : V) :
    (hω.transvectionImage π u).map (MulAut.conj (π g)).toMonoidHom =
      hω.transvectionImage π (g.1 u) := by
  have h1 : ∀ s, π g * π (hω.symplecticTransvection u s) * (π g)⁻¹ =
      π (hω.symplecticTransvection (g.1 u) s) := fun s => by
    rw [← map_mul, ← map_inv, ← map_mul, hω.mul_symplecticTransvection_mul_inv]
  ext x
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 hx
    exact (hω.mem_transvectionImage π).2 ⟨s, (h1 s).symm⟩
  · intro hx
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 hx
    exact ⟨_, (hω.mem_transvectionImage π).2 ⟨s, rfl⟩, h1 s⟩

theorem transvectionImage_smul {a : K} (ha : a ≠ 0) (u : V) :
    hω.transvectionImage π (a • u) = hω.transvectionImage π u := by
  ext x
  simp only [mem_transvectionImage, hω.symplecticTransvection_smul]
  exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨s, hs⟩ => ⟨(a ^ 2)⁻¹ * s, by
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha), hs]⟩⟩

variable [FiniteDimensional K V] (hnd : ω.Nondegenerate)
  (hdim : 3 ≤ Module.finrank K V) (hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x)

include hnd in
theorem exists_apply_ne_zero {u : V} (hu : u ≠ 0) : ∃ x, ω u x ≠ 0 := by
  by_contra! h
  exact hu ((LinearMap.BilinForm.toDual ω hnd).injective (by
    rw [map_zero]; exact LinearMap.ext h))

include hnd hdim hπ

/-- Two transvections with the same image have proportional centres. -/
theorem exists_eq_smul_of_map_eq {u w : V} (hw : w ≠ 0) {s t : K} (ht : t ≠ 0)
    (h : π (hω.symplecticTransvection w t) = π (hω.symplecticTransvection u s)) :
    ∃ a : K, w = a • u := by
  obtain ⟨c, hc⟩ := hπ (hω.symplecticTransvection w t * (hω.symplecticTransvection u s)⁻¹)
    (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel])
  have h1 : ∀ x, x + (t * ω w x) • w = c • (x + (s * ω u x) • u) := fun x => by
    rw [← hω.symplecticTransvection_apply, ← hω.symplecticTransvection_apply, ← hc]
    have : hω.symplecticTransvection w t = hω.symplecticTransvection w t *
        (hω.symplecticTransvection u s)⁻¹ * hω.symplecticTransvection u s := by group
    exact congrArg (fun g : ω.isometryGroup => g.1 x) this
  -- a vector orthogonal to both
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ LinearMap.ker ((ω w).prod (ω u)), x ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have h2 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h0)
    rw [Module.finrank_prod, Module.finrank_self] at h2
    omega
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hx)
  have h2 : ω w x = 0 := h2
  have h3 : ω u x = 0 := h3
  have h4 := h1 x
  rw [h2, h3, mul_zero, mul_zero, zero_smul, zero_smul, add_zero] at h4
  have hc1 : c = 1 := by
    have : (c - 1) • x = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hx0)
  obtain ⟨z, hz⟩ := exists_apply_ne_zero hnd hw
  have h5 := h1 z
  rw [hc1, one_smul, add_right_inj] at h5
  refine ⟨(t * ω w z)⁻¹ * (s * ω u z), ?_⟩
  rw [mul_smul, ← h5, inv_smul_smul₀ (mul_ne_zero ht hz)]

theorem exists_eq_smul_of_transvectionImage_eq {u w : V} (hw : w ≠ 0)
    (h : hω.transvectionImage π w = hω.transvectionImage π u) : ∃ a : K, a ≠ 0 ∧ w = a • u := by
  obtain ⟨s, hs⟩ := (hω.mem_transvectionImage π).1
    (h ▸ (hω.mem_transvectionImage π).2 ⟨1, rfl⟩ :
      π (hω.symplecticTransvection w 1) ∈ hω.transvectionImage π u)
  obtain ⟨a, ha⟩ := hω.exists_eq_smul_of_map_eq π hnd hdim hπ hw one_ne_zero hs.symm
  exact ⟨a, by rintro rfl; exact hw (by rw [ha, zero_smul]), ha⟩

theorem card_transvectionImage [Finite K] {u : V} (hu : u ≠ 0) :
    Nat.card (hω.transvectionImage π u) = Nat.card K := by
  have hinj : Function.Injective (π.comp (hω.symplecticTransvectionHom u)) := by
    refine (injective_iff_map_eq_one _).2 fun s hs => ?_
    by_contra hs0
    have hs1 : s.toAdd ≠ 0 := hs0
    have h1 : π (hω.symplecticTransvection u s.toAdd) = π (hω.symplecticTransvection 0 0) := by
      rw [hω.symplecticTransvection_zero_left, map_one, ← hs,
        MonoidHom.comp_apply, symplecticTransvectionHom_apply]
    obtain ⟨a, ha⟩ := hω.exists_eq_smul_of_map_eq π hnd hdim hπ hu hs1 h1
    exact hu (by rw [ha, smul_zero])
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

/-- Two centres are orthogonal if and only if the groups commute. -/
theorem forall_commute_iff {u w : V} (hu : u ≠ 0) :
    (∀ a ∈ hω.transvectionImage π u, ∀ b ∈ hω.transvectionImage π w, Commute a b) ↔
      ω w u = 0 := by
  constructor
  · intro h
    by_contra h0
    have h1 := h _ ((hω.mem_transvectionImage π).2 ⟨1, rfl⟩) _
      ((hω.mem_transvectionImage π).2 ⟨1, rfl⟩)
    have h2 : π (hω.symplecticTransvection ((hω.symplecticTransvection w 1).1 u) 1) =
        π (hω.symplecticTransvection u 1) := by
      rw [← hω.mul_symplecticTransvection_mul_inv, map_mul, map_mul, map_inv, ← h1.eq,
        mul_inv_cancel_right]
    have h3 : (hω.symplecticTransvection w 1).1 u ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 hu
    obtain ⟨a, ha⟩ := hω.exists_eq_smul_of_map_eq π hnd hdim hπ h3 one_ne_zero h2
    rw [hω.symplecticTransvection_apply, one_mul] at ha
    have h4 : ω w u • w = (a - 1) • u := by rw [sub_smul, one_smul, ← ha]; abel
    refine h0 ?_
    have h5 := congrArg (fun z => ω z u) h4
    simp only [map_smul, LinearMap.smul_apply, hω.self_eq_zero, smul_eq_mul, mul_zero] at h5
    exact mul_self_eq_zero.1 h5
  · intro h a ha b hb
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 ha
    obtain ⟨t, rfl⟩ := (hω.mem_transvectionImage π).1 hb
    have h1 := hω.mul_symplecticTransvection_mul_inv (hω.symplecticTransvection w t) u s
    rw [hω.symplecticTransvection_apply, h, mul_zero, zero_smul, add_zero] at h1
    refine Commute.symm ?_
    change _ * _ = _ * _
    rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.1 h1]

section Permute

variable [Finite K] {r : ℕ} (hr : r.Prime) {y : G} (hy : y ^ r = 1)
  (hperm : ∀ u : V, u ≠ 0 → ∃ u', u' ≠ 0 ∧
    (hω.transvectionImage π u).map (MulAut.conj y).toMonoidHom = hω.transvectionImage π u')
include hr hy hperm

/-- A set of centres that `y` keeps has one with a group that `y` keeps, if `r` does not divide the
number of its elements. -/
theorem exists_map_conj_eq {D : Set V} (hD0 : ∀ u ∈ D, u ≠ 0)
    (hD1 : ∀ u ∈ D, ∀ a : K, a ≠ 0 → a • u ∈ D)
    (hD2 : ∀ u ∈ D, ∀ u', u' ≠ 0 → (hω.transvectionImage π u).map (MulAut.conj y).toMonoidHom =
      hω.transvectionImage π u' → u' ∈ D) (hDr : ¬ r ∣ Nat.card D) :
    ∃ u ∈ D, (hω.transvectionImage π u).map (MulAut.conj y).toMonoidHom =
      hω.transvectionImage π u := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Finite V := Module.finite_of_finite K
  by_contra! hc
  let P := hω.transvectionImage π
  let E := P '' D
  have := Fintype.ofFinite E
  let F : E → E := fun Q => ⟨Q.1.map (MulAut.conj y).toMonoidHom, by
    obtain ⟨u, hu, h⟩ := Q.2
    obtain ⟨u', hu', h'⟩ := hperm u (hD0 u hu)
    exact ⟨u', hD2 u hu u' hu' h', by rw [← h]; exact h'.symm⟩⟩
  have hF : ∀ (m : ℕ) (Q : E), (F^[m] Q).1 = Q.1.map (MulAut.conj (y ^ m)).toMonoidHom := by
    intro m
    induction m with
    | zero => intro Q; rw [pow_zero, map_one]; exact (Subgroup.map_id _).symm
    | succ m ih =>
      intro Q
      rw [Function.iterate_succ', Function.comp_apply]
      change (F^[m] Q).1.map _ = _
      rw [ih, Subgroup.map_map, pow_succ', map_mul]
      rfl
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := F) (p := r) (n := 1)
    (funext fun Q => Subtype.ext (by
      rw [hF, pow_one, hy, map_one]; exact Subgroup.map_id _))
  have h2 : IsEmpty (Function.fixedPoints F) := ⟨fun ⟨Q, hQ⟩ => by
    obtain ⟨u, hu, h⟩ := Q.2
    refine hc u hu ?_
    have := congrArg Subtype.val hQ
    change Q.1.map _ = Q.1 at this
    rwa [← h] at this⟩
  rw [Fintype.card_eq_zero_iff.2 h2, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card] at h1
  refine hDr ?_
  -- the vectors with a given group are the multiples of one of them
  let g : D → E := fun u => ⟨P u, u, u.2, rfl⟩
  have h3 : ∀ Q : E, Nat.card {u // g u = Q} = Nat.card Kˣ := fun Q => by
    obtain ⟨Q, u, hu, rfl⟩ := Q
    refine (Nat.card_congr (Equiv.ofBijective (fun a : Kˣ =>
      (⟨⟨a.1 • u, hD1 u hu _ a.ne_zero⟩, Subtype.ext
        (hω.transvectionImage_smul π a.ne_zero u)⟩ : {u' // g u' = ⟨P u, u, hu, rfl⟩}))
      ⟨fun a b hab => ?_, fun ⟨⟨w, hw⟩, hwu⟩ => ?_⟩)).symm
    · have h4 : a.1 • u = b.1 • u := congrArg (fun z => z.1.1) hab
      exact Units.ext (smul_left_injective K (hD0 u hu) h4)
    · obtain ⟨a, ha, h4⟩ := hω.exists_eq_smul_of_transvectionImage_eq π hnd hdim hπ
        (hD0 w hw) (congrArg Subtype.val hwu)
      exact ⟨Units.mk0 a ha, Subtype.ext (Subtype.ext h4.symm)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv g).symm, Nat.card_sigma, Finset.sum_congr rfl
    fun Q _ => h3 Q, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact h1.mul_right _

end Permute

/-- **An element of large prime order that permutes the groups of transvections, and keeps one,
commutes with all of them.** -/
theorem commute_of_map_conj_eq [Finite K] (h2 : (2 : K) ≠ 0) {p f r : ℕ} (hp : p.Prime)
    (hq : Nat.card K = p ^ f) (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ p ^ i - 1) {y : G} (hy : y ^ r = 1)
    (hperm : ∀ g : G, g = y ∨ g = y⁻¹ → ∀ u : V, u ≠ 0 → ∃ u', u' ≠ 0 ∧
      (hω.transvectionImage π u).map (MulAut.conj g).toMonoidHom = hω.transvectionImage π u')
    {v : V} (hv : v ≠ 0) (hyv : (hω.transvectionImage π v).map (MulAut.conj y).toMonoidHom =
      hω.transvectionImage π v) (g : ω.isometryGroup) : Commute y (π g) := by
  have : Finite V := Module.finite_of_finite K
  set P := hω.transvectionImage π with hP
  set N := Module.finrank K V with hN
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  let H : Subgroup ω.isometryGroup := (Subgroup.centralizer {y}).comap π
  let S : Set V := {u | u ≠ 0 ∧ ∀ s, hω.symplecticTransvection u s ∈ H}
  have hS : IsTransvectionClosed ω S := hω.isTransvectionClosed_of_subgroup H
  have hSP : ∀ {u}, u ∈ S → ∀ a ∈ P u, Commute y a := fun {u} hu a ha => by
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 ha
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hu.2 s)).symm
  have hfix : ∀ {u}, u ≠ 0 → (P u).map (MulAut.conj y).toMonoidHom = P u → u ∈ S :=
    fun {u} hu h => ⟨hu, fun s => Subgroup.mem_centralizer_singleton_iff.2
      (commute_of_card_eq_prime_pow hp hr hrp (fun i h3 h4 => hri i h3 (by nlinarith)) hy
        ((hω.card_transvectionImage π hnd hdim hπ hu).trans hq) h
        ((hω.mem_transvectionImage π).2 ⟨s, rfl⟩)).eq.symm⟩
  have hneg : ∀ {a b : V}, ω a b = 0 → ω b a = 0 := fun h => by rw [← hω.neg_eq, h, neg_zero]
  -- a set of centres that `y` keeps has an element of `S`
  have hex : ∀ D : Set V, (∀ u ∈ D, u ≠ 0) → (∀ u ∈ D, ∀ a : K, a ≠ 0 → a • u ∈ D) →
      (∀ u ∈ D, ∀ u', u' ≠ 0 → (P u).map (MulAut.conj y).toMonoidHom = P u' → u' ∈ D) →
      ¬ r ∣ Nat.card D → ∃ u ∈ D, u ∈ S := fun D h3 h4 h5 h6 => by
    obtain ⟨u, hu, h7⟩ := hω.exists_map_conj_eq π hnd hdim hπ hr hy (hperm y (.inl rfl)) h3 h4 h5 h6
    exact ⟨u, hu, hfix (h3 u hu) h7⟩
  -- orthogonality to an element of `S` is kept
  have horth : ∀ g : G, g = y ∨ g = y⁻¹ → ∀ {x u u'}, x ∈ S → u ≠ 0 → u' ≠ 0 →
      (P u).map (MulAut.conj g).toMonoidHom = P u' → (ω x u = 0 ↔ ω x u' = 0) := by
    intro g hg x u u' hx hu hu' h
    have hgx : ∀ b ∈ P x, Commute g b := fun b hb => by
      rcases hg with rfl | rfl
      · exact hSP hx b hb
      · exact (hSP hx b hb).inv_left
    rw [← hω.forall_commute_iff π hnd hdim hπ hu, ← hω.forall_commute_iff π hnd hdim hπ hu']
    change (∀ a ∈ P u, _) ↔ ∀ a ∈ P u', _
    rw [← h]
    constructor
    · rintro h3 _ ⟨a, ha, rfl⟩ b hb
      change Commute (g * a * g⁻¹) b
      exact ((hgx b hb).mul_left (h3 a ha b hb)).mul_left (hgx b hb).inv_left
    · intro h3 a ha b hb
      have h4 : Commute (g * a * g⁻¹) b := h3 _ ⟨a, ha, rfl⟩ b hb
      have h5 := ((hgx b hb).inv_left.mul_left h4).mul_left (hgx b hb)
      rwa [show g⁻¹ * (g * a * g⁻¹) * g = a by group] at h5
  have hrpow : ∀ k, ¬ r ∣ p ^ k := fun k h => hrp (hr.dvd_of_dvd_pow h)
  have hsub : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ → ¬ r ∣ Nat.card {x : W // x ≠ 0} := by
    intro W h3 h4
    have h5 : Nat.card {x : W // x ≠ 0} = p ^ (f * Module.finrank K W) - 1 := by
      classical
      have := Fintype.ofFinite W
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K), hq, pow_mul]
    rw [h5]
    refine hri _ (Nat.mul_pos hf ?_) (Nat.mul_lt_mul_of_pos_left ?_ hf)
    · exact Nat.pos_of_ne_zero fun h => h3 (Submodule.finrank_eq_zero.1 h)
    · exact Submodule.finrank_lt h4
  -- no element of `S` is orthogonal to `S`
  have hnbr : ∀ {u}, u ∈ S → ∃ z ∈ S, ω u z ≠ 0 := by
    intro u hu
    obtain ⟨z, hz, hzS⟩ := hex {z | ω u z ≠ 0} (fun z hz h0 => hz (by rw [h0, map_zero]))
      (fun z hz a ha => by
        change ω u (a • z) ≠ 0
        rw [map_smul, smul_eq_mul]; exact mul_ne_zero ha hz)
      (fun z hz z' hz' h => fun h0 => hz ((horth y (.inl rfl) hu (fun h1 => hz (by
        rw [h1, map_zero])) hz' h).2 h0)) (by
        have h3 : Nat.card {z | ω u z ≠ 0} = p ^ (f * (N - 1)) * (p ^ f - 1) := by
          classical
          have := Fintype.ofFinite V
          have h4 : Module.finrank K (LinearMap.ker (ω u)) = N - 1 := by
            have h5 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := ω u) fun h0 => by
              obtain ⟨z, hz⟩ := exists_apply_ne_zero hnd hu.1
              exact hz (by rw [h0]; rfl)
            omega
          have h6 : Nat.card {z // ω u z = 0} = p ^ (f * (N - 1)) := by
            rw [pow_mul, ← hq, ← h4]
            exact Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (ω u))
          have h7 : Nat.card V = p ^ (f * (N - 1)) * p ^ f := by
            rw [Module.natCard_eq_pow_finrank (K := K), hq, ← pow_mul, ← pow_add]
            congr 1
            obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
            rw [← hN, hM, Nat.add_sub_cancel]; ring
          change Nat.card {z // ¬ ω u z = 0} = _
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card, h6, h7, ← Nat.mul_sub_one]
        rw [h3, hr.dvd_mul]
        rintro (h4 | h4)
        · exact hrpow _ h4
        · exact hri f hf (by nlinarith) h4)
    exact ⟨z, hzS, hz⟩
  have hvS : v ∈ S := hfix hv hyv
  obtain ⟨z₀, hz₀, hvz⟩ := hnbr hvS
  have hvv : Linked ω S v v := ⟨z₀, hz₀, fun h => hvz (hneg h), fun h => hvz (hneg h)⟩
  -- the class of `v`, and the two spaces
  have hstep : ∀ {x u}, x ∈ S → Linked ω S v x → ω x u ≠ 0 → Linked ω S v u := fun hx h3 h4 =>
    hS.linked_step h2 hx h3 h4
  let W : Submodule K V :=
    { carrier := {u | ∀ x ∈ S, Linked ω S v x → ω x u = 0}
      zero_mem' := fun x _ _ => map_zero _
      add_mem' := fun ha hb x h3 h4 => by rw [map_add, ha x h3 h4, hb x h3 h4, add_zero]
      smul_mem' := fun a u hu x h3 h4 => by rw [map_smul, hu x h3 h4, smul_zero] }
  let W' : Submodule K V := ω.orthogonal W
  have hW' : ∀ u, u ∈ W' ↔ ∀ w ∈ W, ω w u = 0 := fun u => Iff.rfl
  have hXW' : ∀ x ∈ S, Linked ω S v x → x ∈ W' := fun x h3 h4 w hw => hneg (hw x h3 h4)
  have hSW : ∀ u ∈ S, u ∉ W → Linked ω S v u := fun u hu huW => by
    have h3 : ¬ ∀ x ∈ S, Linked ω S v x → ω x u = 0 := huW
    push Not at h3
    obtain ⟨x, hx, h4, h5⟩ := h3
    exact hstep hx h4 h5
  have hWtop : W ≠ ⊤ := fun h => hvz (hneg ((h ▸ Submodule.mem_top : v ∈ W) z₀ hz₀
    (hstep hvS hvv hvz)))
  have hWst : ∀ g : G, g = y ∨ g = y⁻¹ → ∀ {u u'}, u ≠ 0 → u' ≠ 0 →
      (P u).map (MulAut.conj g).toMonoidHom = P u' → u ∈ W → u' ∈ W :=
    fun g hg {u u'} hu hu' h huW x hx hvx => (horth g hg hx hu hu' h).1 (huW x hx hvx)
  have hW'st : ∀ {u u'}, u ≠ 0 → u' ≠ 0 →
      (P u).map (MulAut.conj y).toMonoidHom = P u' → u ∈ W' → u' ∈ W' := by
    intro u u' hu hu' h huW w hw
    by_cases hw0 : w = 0
    · rw [hw0]; simp
    obtain ⟨w', hw', h3⟩ := hperm y⁻¹ (.inr rfl) w hw0
    have h4 := huW w' (hWst y⁻¹ (.inr rfl) hw0 hw' h3 hw)
    rw [← hω.forall_commute_iff π hnd hdim hπ hu']
    rw [← hω.forall_commute_iff π hnd hdim hπ hu] at h4
    change ∀ a ∈ P u', ∀ b ∈ P w, _
    change ∀ a ∈ P u, ∀ b ∈ P w', _ at h4
    rw [← h]
    rintro _ ⟨a, ha, rfl⟩ b hb
    have h5 := h4 a ha _ (h3 ▸ ⟨b, hb, rfl⟩ : (MulAut.conj y⁻¹).toMonoidHom b ∈ P w')
    have h6 : Commute (MulAut.conj y a) (MulAut.conj y (MulAut.conj y⁻¹ b)) :=
      h5.map (MulAut.conj y)
    have h7 : MulAut.conj y (MulAut.conj y⁻¹ b) = b := by simp [mul_assoc]
    rw [h7] at h6
    exact h6
  have hWbot : W = ⊥ := by
    by_contra hWbot
    by_cases hR : W ⊓ W' = ⊥
    · -- the complement of the union
      have hcompl : IsCompl W W' :=
        (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hω.isRefl).2 (disjoint_iff.2 hR)
      have hW'bot : W' ≠ ⊥ := fun h => hv (by
        have := hXW' v hvS hvv
        rwa [h] at this)
      have hW'top : W' ≠ ⊤ := fun h => hWbot (by rwa [h, inf_top_eq] at hR)
      let e := Submodule.prodEquivOfIsCompl W W' hcompl
      obtain ⟨u, ⟨hu1, hu2⟩, huS⟩ := hex {u | u ∉ W ∧ u ∉ W'}
        (fun u hu h => hu.1 (h ▸ W.zero_mem))
        (fun u hu a ha => ⟨fun h => hu.1 ((W.smul_mem_iff ha).1 h),
          fun h => hu.2 ((W'.smul_mem_iff ha).1 h)⟩)
        (fun u hu u' hu' h => by
          have hu0 : u ≠ 0 := fun h => hu.1 (h ▸ W.zero_mem)
          have hback : (P u').map (MulAut.conj y⁻¹).toMonoidHom = P u := by
            rw [← h, Subgroup.map_map]
            convert Subgroup.map_id _
            ext x
            change y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹ = x
            group
          refine ⟨fun h3 => hu.1 (hWst y⁻¹ (.inr rfl) hu' hu0 hback h3), fun h3 => hu.2 ?_⟩
          intro w hw
          by_cases hw0 : w = 0
          · rw [hw0]; simp
          obtain ⟨w', hw', h4⟩ := hperm y (.inl rfl) w hw0
          have h5 := h3 w' (hWst y (.inl rfl) hw0 hw' h4 hw)
          rw [← hω.forall_commute_iff π hnd hdim hπ hu0]
          rw [← hω.forall_commute_iff π hnd hdim hπ hu'] at h5
          change ∀ a ∈ P u, ∀ b ∈ P w, _
          change ∀ a ∈ P u', ∀ b ∈ P w', _ at h5
          intro a ha b hb
          have h6 := h5 _ (h ▸ ⟨a, ha, rfl⟩ : (MulAut.conj y).toMonoidHom a ∈ P u') _
            (h4 ▸ ⟨b, hb, rfl⟩ : (MulAut.conj y).toMonoidHom b ∈ P w')
          exact (MulAut.conj y).injective (by rw [map_mul, map_mul]; exact h6.eq))
        (by
          have h3 : Nat.card {u | u ∉ W ∧ u ∉ W'} =
              Nat.card {x : W // x ≠ 0} * Nat.card {x : W' // x ≠ 0} := by
            rw [← Nat.card_prod]
            refine Nat.card_congr ((Equiv.subtypeEquiv e.symm.toEquiv fun u => ?_).trans
              (Equiv.subtypeProdEquivProd (p := fun x : W => x ≠ 0) (q := fun x : W' => x ≠ 0)))
            obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective u
            have h4 : e.symm.toEquiv (e (a, b)) = (a, b) := e.symm_apply_apply _
            rw [h4]
            have h5 : e (a, b) = (a : V) + b := Submodule.coe_prodEquivOfIsCompl' W W' hcompl _
            change (e (a, b) ∉ W ∧ e (a, b) ∉ W') ↔ a ≠ 0 ∧ b ≠ 0
            rw [h5, W.add_mem_iff_right a.2, W'.add_mem_iff_left b.2]
            have h6 : ∀ x ∈ W, x ∈ W' → x = 0 := fun x h7 h8 =>
              (Submodule.mem_bot K).1 (hR ▸ ⟨h7, h8⟩)
            rw [and_comm]
            refine and_congr (not_congr ⟨fun h7 => Subtype.ext (h6 _ a.2 h7), fun h7 => ?_⟩)
              (not_congr ⟨fun h7 => Subtype.ext (h6 _ h7 b.2), fun h7 => ?_⟩)
            · rw [h7]; exact W'.zero_mem
            · rw [h7]; exact W.zero_mem
          rw [h3, hr.dvd_mul]
          exact not_or.2 ⟨hsub W hWbot hWtop, hsub W' hW'bot hW'top⟩)
      exact hu2 (hXW' u huS (hSW u huS hu1))
    · -- the intersection
      obtain ⟨d, ⟨⟨hd1, hd2⟩, hd0⟩, hdS⟩ := hex {u | u ∈ W ⊓ W' ∧ u ≠ 0} (fun u hu => hu.2)
        (fun u hu a ha => ⟨Submodule.smul_mem _ a hu.1, smul_ne_zero ha hu.2⟩)
        (fun u hu u' hu' h => ⟨⟨hWst y (.inl rfl) hu.2 hu' h hu.1.1,
          hW'st hu.2 hu' h hu.1.2⟩, hu'⟩)
        (by
          have h3 : Nat.card {u | u ∈ W ⊓ W' ∧ u ≠ 0} =
              Nat.card {x : (W ⊓ W' : Submodule K V) // x ≠ 0} :=
            Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
              (Equiv.subtypeEquivRight fun x => not_congr
                ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))
          rw [h3]
          exact hsub _ hR fun h => hWtop (top_le_iff.1 (h ▸ inf_le_left)))
      obtain ⟨z, hz, hdz⟩ := hnbr hdS
      have hzW : z ∉ W := fun h => hdz (hneg (hd2 z h))
      exact hdz (hneg (hd1 z hz (hSW z hz hzW)))
  have hall : ∀ u : V, u ≠ 0 → u ∈ S := fun u hu =>
    hS.mem_of_forall_linked hω h2 hnd hvS (fun w hw => by
      have : w ∈ W := fun x h3 h4 => hneg (hw x h3 h4)
      rwa [hWbot] at this) hu
  have hH : H = ⊤ := hω.eq_top_of_symplecticTransvection_mem hnd fun u s => by
    by_cases hu : u = 0
    · rw [hu, hω.symplecticTransvection_zero_left]; exact H.one_mem
    · exact (hall u hu).2 s
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hH ▸ Subgroup.mem_top g : g ∈ H)).symm

end LinearMap.BilinForm.IsAlt
