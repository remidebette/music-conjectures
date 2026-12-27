module

public import MusicConjectures.Chords.BCIPSL
public import MusicConjectures.Chords.BCISymplecticSylow
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# The statement on one simple group: `PSp(2 m, q)`, `q` odd

The statement `SimplePrimeOnce T n` is proved for `T = PSp(2 m, q)`, `m ≥ 2`, `q` odd, with no
hypothesis (`simplePrimeOnce_psp`). These are the groups `C_r(q)` of the classification
(`simplePrimeOnce_lie_C`) and the groups `B_2(q)`, `q` odd (`simplePrimeOnce_lie_B_two`).

*Proof.* Let `q = p ^ f`, let `Γ` be the isometry group of an alternating form on a space `V` of
dimension `N = 2 m`, and let `G` be 2-transitive on `n` points, with `T` as normal subgroup with
trivial centraliser. Suppose that `l ^ 2` divides the order of `G` for each prime `l` of `n`.

* By the theorem of Bang and Zsigmondy there is a prime `r` that divides `p ^ (f N) - 1` and no
  `p ^ i - 1` with `0 < i < f N`. It divides the order of `Γ`, which is transitive on the vectors
  that are not 0.
* `r` does not divide the index of `T` in `G`. For a vector `v`, let `P v` be the image in `T` of
  the group of the transvections with centre `v`. An element of `G` of order `r` that normalises
  `P v` commutes with `T` (`BCISymplecticAutomorphisms.lean`), so it is 1. And `G` is the product of
  `T` and the normaliser of `P v`, for conjugation by an element of `G` permutes these groups as an
  element of `T` does (`BCISymplecticSylow.lean`).
* So `r` divides the order of the stabiliser of each point in `Γ`. An element of order `r` keeps no
  subspace.
* A Sylow `p`-subgroup of `Γ` has an orbit of at most `p` points, as `p ^ 2` does not divide `n`.
  Its commutators fix these points, and among them are all the transvections with some centre `v`.
* So the stabiliser of some point has an element that keeps no subspace, and all the transvections
  with one centre. It is `Γ` (`BCISymplecticSets.lean`), so `n = 1`.

The result is a part of the list of G. A. Jones, *Primitive permutation groups containing a cycle*,
Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160. The full cycle is not used here.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- A prime `r` for which the prime `p` has order `m`. -/
theorem exists_prime_dvd_pow_sub_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 3 ≤ m) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ p ∧ ¬ r ∣ 2 ∧ r ∣ p ^ m - 1 ∧
      ∀ i, 0 < i → i < m → ¬ r ∣ p ^ i - 1 := by
  obtain ⟨r, hr, hr'⟩ := (TauCeti.exists_prime_orderOf_eq_iff hp.two_le (by omega : 2 ≤ m)).2
    ⟨by omega, fun h => hp2 h.1⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdiv : ∀ i, r ∣ p ^ i - 1 ↔ m ∣ i := fun i => by
    rw [← hr', orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact eq_comm
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.2 fun m hm => by rw [zero_pow hm.ne']; exact zero_ne_one] at hr'
    omega
  have hlt : m ≤ r - 1 := hr' ▸ Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt)
    (ZMod.orderOf_dvd_card_sub_one hp0)
  refine ⟨r, hr, fun h => hp0 ((ZMod.natCast_eq_zero_iff _ _).2 h), fun h => ?_, (hdiv m).2 dvd_rfl,
    fun i h1 h2 h3 => ?_⟩
  · have := Nat.le_of_dvd two_pos h; omega
  · exact absurd (Nat.le_of_dvd h1 ((hdiv i).1 h3)) (by omega)

/-- **An element of large prime order keeps no subspace.** -/
theorem LinearEquiv.eq_bot_or_eq_top_of_pow_eq_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p f r : ℕ} (hq : Nat.card K = p ^ f)
    (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ p ^ i - 1) {A : V ≃ₗ[K] V}
    (hA : A ^ r = 1) (hA1 : A ≠ 1) (W : Submodule K V) (hW : ∀ x ∈ W, A x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Finite V := Module.finite_of_finite K
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow hf.ne'] at hq
    exact Nat.card_pos.ne' hq
  have hcard : ∀ U : Submodule K V, Nat.card U = p ^ (f * Module.finrank K U) := fun U => by
    rw [Module.natCard_eq_pow_finrank (K := K), hq, pow_mul]
  -- a set kept by `A` has a fixed point
  have hfix : ∀ D : Set V, (∀ x ∈ D, A x ∈ D) → ¬ r ∣ Nat.card D → ∃ x ∈ D, A x = x := by
    intro D hD hrD
    have := Fintype.ofFinite D
    let F : D → D := fun x => ⟨A x, hD x x.2⟩
    have hF : ∀ (m : ℕ) (x : D), (F^[m] x).1 = (A ^ m) x := fun m => by
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ', Function.comp_apply, pow_succ']
        exact congrArg A (ih x)
    have h1 := card_fixedPoints_modEq (f := F) (p := r) (n := 1)
      (funext fun x => Subtype.ext (by rw [hF, pow_one, hA]; rfl))
    by_contra! hc
    have h2 : IsEmpty (Function.fixedPoints F) :=
      ⟨fun ⟨x, hx⟩ => hc x x.2 (congrArg Subtype.val hx)⟩
    rw [Fintype.card_eq_zero_iff.2 h2, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card] at h1
    exact hrD h1
  -- the differences of two subspaces
  have hdiff : ∀ U U' : Submodule K V, U < U' →
      Module.finrank K U' - Module.finrank K U < Module.finrank K V →
      ¬ r ∣ Nat.card {x | x ∈ U' ∧ x ∉ U} := by
    intro U U' hU hlt h
    have h1 := Submodule.finrank_lt_finrank_of_lt hU
    have h2 : Nat.card {x | x ∈ U' ∧ x ∉ U} =
        p ^ (f * Module.finrank K U) *
          (p ^ (f * (Module.finrank K U' - Module.finrank K U)) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' h1.le, ← hcard, ← hcard]
      exact Set.ncard_sdiff (s := (U : Set V)) (t := (U' : Set V)) hU.le (Set.toFinite _)
    rw [h2, hr.dvd_mul] at h
    rcases h with h | h
    · exact hrp (hr.dvd_of_dvd_pow h)
    · exact hri _ (Nat.mul_pos hf (by omega)) (Nat.mul_lt_mul_of_pos_left hlt hf) h
  by_contra! hc
  let F : Submodule K V := LinearMap.ker (A.toLinearMap - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ A x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  obtain ⟨d, ⟨-, hd0⟩, hd⟩ := hfix {x | x ∈ W ∧ x ∉ (⊥ : Submodule K V)}
    (fun x hx => ⟨hW x hx.1, fun h => hx.2 (by
      rw [Submodule.mem_bot] at h ⊢
      exact (LinearEquiv.map_eq_zero_iff A).1 h)⟩)
    (hdiff ⊥ W (bot_lt_iff_ne_bot.2 hc.1) (by
      rw [finrank_bot, Nat.sub_zero]
      exact Submodule.finrank_lt hc.2))
  have hFtop : F ≠ ⊤ := fun h => hA1 (LinearEquiv.ext fun x => (hF x).1 (h ▸ Submodule.mem_top))
  have hFpos : 0 < Module.finrank K F := Nat.pos_of_ne_zero fun h => by
    have h1 := (hF d).2 hd
    rw [Submodule.finrank_eq_zero.1 h] at h1
    exact hd0 h1
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := hfix {x | x ∈ (⊤ : Submodule K V) ∧ x ∉ F}
    (fun x hx => ⟨Submodule.mem_top, fun h => hx.2 ((hF x).2 (A.injective ((hF _).1 h)))⟩)
    (hdiff F ⊤ (lt_top_iff_ne_top.2 hFtop) (by
      have := Submodule.finrank_lt hFtop
      rw [finrank_top]
      omega))
  exact hx ((hF x).2 hx')

section Isometry

open LinearMap.BilinForm LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ω : LinearMap.BilinForm K V}

/-- The order of the isometry group. -/
theorem dvd_card_isometryGroup (hω : ω.IsAlt) (hnd : ω.Nondegenerate) [Nontrivial V] :
    Nat.card V - 1 ∣ Nat.card ω.isometryGroup := by
  have : Finite V := Module.finite_of_finite K
  let : MulAction ω.isometryGroup V :=
    { smul := fun g x => g.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : MulAction.orbit ω.isometryGroup v = {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩ h
      exact hv ((LinearEquiv.map_eq_zero_iff g.1).1 h)
    · intro hx
      exact hω.exists_isometryGroup_apply_eq hnd hv hx
  have h2 := (MulAction.stabilizer ω.isometryGroup v).index_dvd_card
  rwa [MulAction.index_stabilizer, h1, Set.ncard_compl, Set.ncard_singleton] at h2

/-- **The statement for the image of the isometry group of an alternating form**, in odd
characteristic and in dimension at least 3, modulo scalars. -/
theorem simplePrimeOnce_of_isometryGroup (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (h2 : (2 : K) ≠ 0) (hdim : 3 ≤ Module.finrank K V) {T : Type} [Group T] [Nontrivial T]
    (τ : ω.isometryGroup →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce T n := by
  intro X _ _ G S hG ⟨c, hc, h⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hcard : Nat.card X = n := h.card_eq
  by_contra! hcon
  obtain ⟨-, hsq⟩ := hcon
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hpp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := fun h0 => h2 (by
    subst h0; exact_mod_cast CharP.cast_eq_zero K 2)
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card K = p ^ f := by
    have := Fintype.ofFinite K
    obtain ⟨m, -, hm⟩ := FiniteField.card K p
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  obtain ⟨r, hr, hrp, hr2, hr1, hri⟩ := exists_prime_dvd_pow_sub_one hpp hp2
    (hdim.trans (Nat.le_mul_of_pos_left _ hf))
  have : Fact r.Prime := ⟨hr⟩
  -- the homomorphism to `G`
  let π : ω.isometryGroup →* G := S.subtype.comp (e.symm.toMonoidHom.comp τ)
  have hπr : π.range = S := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact (e.symm (τ g)).2
    · intro hx
      obtain ⟨g, hg⟩ := hτ (e ⟨x, hx⟩)
      exact ⟨g, by change (e.symm (τ g)).1 = x; rw [hg, e.symm_apply_apply]⟩
  have hπ1 : ∀ g, π g = 1 → τ g = 1 := fun g hg =>
    (map_eq_one_iff _ e.symm.injective).1 (Subtype.ext hg)
  have hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x := fun g hg => hker g (hπ1 g hg)
  have : π.range.Normal := hπr ▸ hS
  have hperm := fun (y : G) {u : V} (hu : u ≠ 0) =>
    hω.exists_map_conj_eq_of_normal π hnd h2 hπ p y hu
  -- `r` does not divide the index of `S`
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hrN : ¬ r ∣ Nat.card (Subgroup.normalizer (hω.transvectionImage π v₀ : Set G)) := by
    intro h3
    obtain ⟨⟨y, hyN⟩, hy⟩ := exists_prime_orderOf_dvd_card' r h3
    have hyr : y ^ r = 1 := by
      have := pow_orderOf_eq_one (⟨y, hyN⟩ : Subgroup.normalizer
        (hω.transvectionImage π v₀ : Set G))
      rw [hy] at this
      exact congrArg Subtype.val this
    have hy1 : y ≠ 1 := by
      rintro rfl
      have : (⟨1, hyN⟩ : Subgroup.normalizer (hω.transvectionImage π v₀ : Set G)) = 1 := rfl
      rw [this, orderOf_one] at hy
      exact hr.one_lt.ne hy
    refine hy1 ((Subgroup.eq_bot_iff_forall _).1 hcent y (Subgroup.mem_centralizer_iff.2 ?_))
    intro s hs
    obtain ⟨g, rfl⟩ : s ∈ π.range := hπr ▸ hs
    refine (hω.commute_of_map_conj_eq π hnd hdim hπ h2 hpp hq hr hrp hri hyr
      (fun g _ u hu => ?_) hv₀ ?_ g).eq.symm
    · obtain ⟨k, hk⟩ := hperm g hu
      exact ⟨k.1 u, (LinearEquiv.map_ne_zero_iff _).2 hu, by
        rw [hk, hω.map_conj_transvectionImage]⟩
    · ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Subgroup.mem_normalizer_iff.1 hyN a).1 ha
      · intro hx
        refine ⟨y⁻¹ * x * y, (Subgroup.mem_normalizer_iff.1 hyN _).2 ?_, ?_⟩
        · rwa [show y * (y⁻¹ * x * y) * y⁻¹ = x by group]
        · change y * (y⁻¹ * x * y) * y⁻¹ = x
          group
  have hsup : Subgroup.normalizer (hω.transvectionImage π v₀ : Set G) ⊔ S = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨g, hg⟩ := hperm y hv₀
    have h3 : (π g)⁻¹ * y ∈ Subgroup.normalizer (hω.transvectionImage π v₀ : Set G) := by
      have h4 : ∀ a, a ∈ hω.transvectionImage π v₀ ↔ y * a * y⁻¹ ∈
          (hω.transvectionImage π v₀).map (MulAut.conj y).toMonoidHom := fun a =>
        ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, h5⟩ => (MulAut.conj y).injective h5 ▸ hb⟩
      have h5 : ∀ a, a ∈ hω.transvectionImage π v₀ ↔ π g * a * (π g)⁻¹ ∈
          (hω.transvectionImage π v₀).map (MulAut.conj (π g)).toMonoidHom := fun a =>
        ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, h5⟩ => (MulAut.conj (π g)).injective h5 ▸ hb⟩
      refine Subgroup.mem_normalizer_iff.2 fun a => ?_
      rw [h4 a, h5 ((π g)⁻¹ * y * a * ((π g)⁻¹ * y)⁻¹), hg]
      rw [show π g * ((π g)⁻¹ * y * a * ((π g)⁻¹ * y)⁻¹) * (π g)⁻¹ = y * a * y⁻¹ by group]
    have h4 : π g ∈ S := hπr ▸ ⟨g, rfl⟩
    have h5 := mul_mem (Subgroup.mem_sup_right h4 :
      π g ∈ Subgroup.normalizer (hω.transvectionImage π v₀ : Set G) ⊔ S)
      (Subgroup.mem_sup_left h3)
    rwa [mul_inv_cancel_left] at h5
  have hrS : ¬ r ∣ S.index := fun h3 => hrN (h3.trans (by
    have h4 := Subgroup.relIndex_sup_right
      (H := Subgroup.normalizer (hω.transvectionImage π v₀ : Set G)) (K := S)
    rw [hsup, Subgroup.relIndex_top_right] at h4
    rw [h4]
    exact Subgroup.relIndex_dvd_card _ _))
  -- the action
  let : MulAction ω.isometryGroup X := MulAction.compHom X π
  have hsmul : ∀ (g : ω.isometryGroup) (x : X), g • x = (π g).1 x := fun _ _ => rfl
  have hSbot : S ≠ ⊥ := fun h0 => by
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have := (Subgroup.eq_bot_iff_forall S).1 h0 _ (e.symm t).2
    exact ht ((map_eq_one_iff _ e.symm.injective).1 (Subtype.ext this))
  have hSX : MulAction.IsPretransitive S X := by
    have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive hG
    exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S hSbot
  have : MulAction.IsPretransitive ω.isometryGroup X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨s, hs⟩, hsx⟩ := MulAction.exists_smul_eq S x y
    obtain ⟨g, rfl⟩ : s ∈ π.range := hπr ▸ hs
    exact ⟨g, hsx⟩
  have hidx : ∀ x : X, Nat.card ω.isometryGroup =
      Nat.card (MulAction.stabilizer ω.isometryGroup x) * n := fun x => by
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive (G := ω.isometryGroup) x,
      Subgroup.card_mul_index]
  -- `r` divides the order of the stabilisers
  have hrΓ : r ∣ Nat.card ω.isometryGroup := by
    refine Dvd.dvd.trans ?_ (dvd_card_isometryGroup hω hnd)
    rwa [Module.natCard_eq_pow_finrank (K := K), hq, ← pow_mul]
  have hrH : ∀ x : X, r ∣ Nat.card (MulAction.stabilizer ω.isometryGroup x) := fun x => by
    refine dvd_card_stabilizer (f := 1) hr (hidx x) hrΓ hr2 hr.not_dvd_one
      (hn.2 r hr fun h5 => hr2 (h5 ▸ dvd_rfl)) fun h3 => ?_
    have h4 := hsq r hr h3
    rw [← Subgroup.card_mul_index S] at h4
    have h5 := (((Nat.Prime.coprime_iff_not_dvd hr).2 hrS).pow_left 2).dvd_of_dvd_mul_right h4
    rw [← hπr] at h5
    rw [mul_one]
    exact (h5.trans (Subgroup.card_range_dvd π)).mul_left 2
  -- a point fixed by the transvections with some centre
  let U : Sylow p ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq p U.isPGroup
  obtain ⟨x, hx⟩ := U.isPGroup.exists_forall_commutator_smul_eq (X := X)
    (hcard ▸ hn.2 p hpp hp2)
  let H := MulAction.stabilizer ω.isometryGroup x
  have hvH : ∀ s, hω.symplecticTransvection v s ∈ H := fun s => by
    have h3 := hω.symplecticTransvection_mem_commutator U hUv hnd h2 hdim hv s
    rw [← Subgroup.map_subtype_commutator] at h3
    obtain ⟨g, hg, h4⟩ := h3
    rw [← h4]
    exact hx g hg
  -- an element of order `r`
  obtain ⟨⟨A, hAH⟩, hA⟩ := exists_prime_orderOf_dvd_card' r (hrH x)
  have hAr : A ^ r = 1 := by
    have := pow_orderOf_eq_one (⟨A, hAH⟩ : MulAction.stabilizer ω.isometryGroup x)
    rw [hA] at this
    exact congrArg Subtype.val this
  have hA1 : A.1 ≠ 1 := by
    intro h3
    have : (⟨A, hAH⟩ : MulAction.stabilizer ω.isometryGroup x) = 1 :=
      Subtype.ext (Subtype.ext h3)
    rw [this, orderOf_one] at hA
    exact hr.one_lt.ne hA
  have hAr' : A.1 ^ r = 1 := congrArg Subtype.val hAr
  have hall : ∀ u : V, u ≠ 0 → ∀ s, hω.symplecticTransvection u s ∈ H := fun u hu =>
    ((hω.isTransvectionClosed_of_subgroup H).mem_of_irreducible hω h2 hnd hr
      (isometryGroup_apply A) hAr'
      (LinearEquiv.eq_bot_or_eq_top_of_pow_eq_one hq hr hrp hri hAr' hA1)
      (fun w hw => ⟨(LinearEquiv.map_ne_zero_iff _).2 hw.1, fun s => by
        rw [← hω.mul_symplecticTransvection_mul_inv]
        exact H.mul_mem (H.mul_mem hAH (hw.2 s)) (H.inv_mem hAH)⟩) ⟨hv, hvH⟩ hu).2
  have hH : H = ⊤ := hω.eq_top_of_symplecticTransvection_mem hnd fun u s => by
    by_cases hu : u = 0
    · rw [hu, hω.symplecticTransvection_zero_left]; exact H.one_mem
    · exact hall u hu s
  -- so there is only one point
  have hsub : ∀ y, y = x := fun y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ω.isometryGroup x y
    exact hg.symm.trans (hH ▸ Subgroup.mem_top g : g ∈ H)
  refine hSbot ((Subgroup.eq_bot_iff_forall S).2 fun s _ => ?_)
  exact Subtype.ext (Equiv.ext fun y => (hsub _).trans (hsub _).symm)

end Isometry

open TauCeti in
/-- **The statement on `PSp(2 m, q)`**, `m ≥ 2`, `q` odd, with no hypothesis. -/
theorem simplePrimeOnce_psp {m : ℕ} (hm : 2 ≤ m) {F : Type} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : AlmostSquarefree n)
    [Nontrivial (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F))] :
    SimplePrimeOnce (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F)) n := by
  let ω : LinearMap.BilinForm F (Fin (m + m) → F) := Matrix.toBilin' (JFin m F)
  have he : ∀ x y, ω x y = LinearEquiv.refl F (Fin (m + m) → F) x ⬝ᵥ
      (JFin m F).mulVec (LinearEquiv.refl F (Fin (m + m) → F) y) := fun x y =>
    Matrix.toBilin'_apply' _ _ _
  have hω : ω.IsAlt := fun x => (he x x).trans (dotProduct_JFin_mulVec_self x)
  have hnd : ω.Nondegenerate := (nondegenerate_JFin (m := m) (R := F)).toBilin'
  let E := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he
  refine simplePrimeOnce_of_isometryGroup hω hnd h2
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
    ((QuotientGroup.mk' _).comp E.toMonoidHom)
    ((QuotientGroup.mk'_surjective _).comp E.surjective) (fun g hg => ?_) hn
  have h3 : E g ∈ Subgroup.center (GLSymplecticFin m F) := (QuotientGroup.eq_one_iff _).1 hg
  obtain ⟨c, hc, -⟩ := (GLSymplecticFin.mem_center_iff _).1 h3
  refine ⟨c, fun x => ?_⟩
  have h4 := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_apply_mulVec he g x
  rw [hc] at h4
  refine h4.symm.trans ?_
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-- **The statement on the simple groups `C_r(q)` of the classification** (with `r ≥ 3` and `q`
odd), with no hypothesis. -/
theorem simplePrimeOnce_lie_C {n : ℕ} (hn : AlmostSquarefree n) {r : ℕ} {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.C r q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have h1 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  let d : TauCeti.TypeCLieIndex := ⟨⟨_, hv⟩, trivial⟩
  have hs := d.isSimpleGroup_group
  have := d.projectiveSymplecticEquivGroup.toEquiv.nontrivial
  have h := simplePrimeOnce_psp (m := d.carrierRank + 1)
    (by rw [d.carrierRank_add_one]; exact le_trans (by norm_num) h1.1)
    (F := GaloisField d.val.characteristic d.val.fieldExponent) (fun h0 => h1.2 ?_) hn
  · unfold TauCeti.ValidLieTypeIndex.Group
    rw [TauCeti.ValidLieTypeIndex.steinberg_C, TauCeti.GraphTwistedIndex.steinberg_C]
    exact h.congr d.projectiveSymplecticEquivGroup
  · have h3 := (CharP.cast_eq_zero_iff (GaloisField d.val.characteristic d.val.fieldExponent)
      d.val.characteristic 2).1 (by exact_mod_cast h0)
    exact (TauCeti.LieTypeIndex.characteristic_C r q).symm.trans
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : d.val.characteristic.Prime) Nat.prime_two).1 h3)

/-- **The statement on the simple groups `B_2(q)` of the classification**, `q` odd, with no
hypothesis. -/
theorem simplePrimeOnce_lie_B_two {n : ℕ} (hn : AlmostSquarefree n) {q : TauCeti.PrimePower}
    (hq : q.p ≠ 2) (hv : (TauCeti.LieTypeIndex.B 2 q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  let d := TauCeti.TypeB2LieIndex.of q hv
  have hs := d.isSimpleGroup_group
  have := d.projectiveSymplecticEquivGroup.toEquiv.nontrivial
  have h := simplePrimeOnce_psp (m := 2) le_rfl
    (F := GaloisField d.val.val.characteristic d.val.val.fieldExponent) (fun h0 => hq ?_) hn
  · unfold TauCeti.ValidLieTypeIndex.Group
    rw [TauCeti.ValidLieTypeIndex.steinberg_B, TauCeti.GraphTwistedIndex.steinberg_B]
    exact h.congr d.projectiveSymplecticEquivGroup
  · have h3 := (CharP.cast_eq_zero_iff
      (GaloisField d.val.val.characteristic d.val.val.fieldExponent)
      d.val.val.characteristic 2).1 (by exact_mod_cast h0)
    exact (TauCeti.LieTypeIndex.characteristic_B 2 q).symm.trans
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : d.val.val.characteristic.Prime)
        Nat.prime_two).1 h3)

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type** other
than `A_r(q) = PSL(r + 1, q)`, `C_r(q) = PSp(2 r, q)` and, for `q` odd, `B_2(q) = PSp(4, q)`. -/
theorem bciNoteClockConjecture_of_lie_ne_AC (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → (∀ r q, i.1 ≠ .C r q) → (∀ q, i.1 = .B 2 q → q.p = 2) →
        SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_A hC hO hB fun n hn hp h4 i hA => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ r q, i = .C r q
    · obtain ⟨r, q, rfl⟩ := h
      exact simplePrimeOnce_lie_C hn hv
    by_cases h' : ∃ q, i = .B 2 q ∧ q.p ≠ 2
    · obtain ⟨q, rfl, hq⟩ := h'
      exact simplePrimeOnce_lie_B_two hn hq hv
    · exact hL n hn hp h4 ⟨i, hv⟩ hA (fun r q hq => h ⟨r, q, hq⟩)
        fun q hq => by_contra fun h2 => h' ⟨q, hq, h2⟩

end OrbitCover.Squarefree
