module

public import MusicConjectures.Chords.BCIOpposite
public import MusicConjectures.Chords.BCISymplecticSylow
public import MusicConjectures.Chords.BCIUnitaryGroup

/-!
# The index of the image of a unitary group in a larger group

Let `Γ` be a unitary group of dimension `N ≥ 3` over a finite field `K` of characteristic `p`
(`LinearMap.IsUnitaryGroup`), and `π` a homomorphism from `Γ` to a finite group `G`, with only
scalars in its kernel, whose image `S` is normal and has trivial centraliser. Let `r ≠ p` be a prime
that divides no `p ^ i - 1` with `0 < i` and `p ^ i < |K| ^ (N - 1)`. Then `r` does not divide the
index of `S` in `G` (`LinearMap.IsUnitaryGroup.not_dvd_index_range`).

*Proof.* Let `v` be an isotropic vector, `Q v` its group (`BCIUnitaryGroup.lean`) and `U` a Sylow
`p`-subgroup of `Γ` that contains `Q v`. The centre of `π U` is the image of the group of the
transvections with centre `v`; its normaliser in `S` is the image of the stabiliser of the line of
`v`; and the largest normal `p`-subgroup of that stabiliser is `Q v`. So an element of `G` that
normalises `π U` normalises `π (Q v)` (`map_conj_le_of_sylow`), and by Sylow's theorem conjugation
by an element of `G` permutes the groups `π (Q u)` (`exists_map_conj_eq`). The groups `π (Q u)`,
`u` not orthogonal to `v`, are those that generate `S` with `π (Q v)`, and `Q v` is transitive on
them. So `BCIOpposite.lean` applies.
-/

@[expose] public section

namespace LinearMap.IsUnitaryGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)} {G : Type*} [Group G] (π : Γ →* G)
  (hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x) (p : ℕ) [hp : Fact p.Prime] [CharP K p]

include hπ hp in
/-- Two elements of `Γ` whose orders are powers of `p` are equal if their images are equal. -/
theorem eq_of_map_eq {g k : Γ} {a b : ℕ} (hg : g ^ p ^ a = 1) (hk : k ^ p ^ b = 1)
    (hgk : π g = π k) : g = k := by
  obtain ⟨c, hc⟩ := hπ (g * k⁻¹) (by rw [MonoidHom.mem_ker, map_mul, map_inv, hgk, mul_inv_cancel])
  have h1 : ∀ x, g.1 x = c • k.1 x := fun x => by
    have h2 := hc (k.1 x)
    rw [← h2]
    exact congrArg g.1 (k.1.symm_apply_apply x).symm
  have hcomm : ∀ m : ℕ, ∀ x, (g ^ m).1 x = c ^ m • (k ^ m).1 x := fun m => by
    induction m with
    | zero => intro x; rw [pow_zero, pow_zero, pow_zero, one_smul]
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', pow_succ']
      change g.1 ((g ^ m).1 x) = _ • k.1 ((k ^ m).1 x)
      rw [ih, map_smul, h1, smul_smul, mul_comm]
  have hg' : g ^ p ^ (a + b) = 1 := by rw [pow_add, pow_mul, hg, one_pow]
  have hk' : k ^ p ^ (a + b) = 1 := by rw [pow_add, mul_comm, pow_mul, hk, one_pow]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  have h2 := hcomm (p ^ (a + b)) x
  rw [hg', hk'] at h2
  have h3 : (c ^ p ^ (a + b) - 1) • x = 0 := by
    rw [sub_smul, one_smul]; exact sub_eq_zero.2 h2.symm
  rw [h1, eq_one_of_pow_prime_pow_eq_one p
    (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hx)), one_smul]

variable (hU : IsUnitaryForm h) (hΓ : IsUnitaryGroup h Γ)

include hU hΓ

/-- A Sylow `p`-subgroup that contains `Q v` fixes `v`. -/
theorem apply_eq_of_mem_sylow [Finite Γ] {U : Subgroup Γ} (hUp : IsPGroup p U) {v : V}
    (hv : v ≠ 0) (hvv : h v v = 0) (hUv : unitaryRadical h Γ v ≤ U) {g : Γ} (hg : g ∈ U) :
    g.1 v = v := by
  obtain ⟨u, hvu, huu⟩ := hU.exists_eq_one hv hvv
  -- `U` is not trivial, so its centre has a transvection with centre `v`
  have hnt : Nontrivial U := by
    obtain ⟨t, htΓ, ht⟩ := hΓ.transvection v hvv 1 (map_one σ)
    refine ⟨⟨⟨t, htΓ⟩, hUv ⟨by rw [ht, hvv]; simp, fun x hx => ⟨0, by rw [ht, hx]; simp⟩⟩⟩, 1,
      fun h0 => hv ?_⟩
    have h1 : t u = u := congrArg (fun k : U => k.1.1 u) h0
    rwa [ht, hvu, mul_one, one_smul, add_eq_left] at h1
  have := hUp.center_nontrivial
  obtain ⟨⟨⟨z, hzU⟩, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center U)
  have hzc : ∀ k ∈ U, Commute z k := fun k hk =>
    (congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨k, hk⟩)).symm
  obtain ⟨a, ha⟩ := hUp ⟨z, hzU⟩
  obtain ⟨f, -, hf⟩ := hΓ.exists_of_commute hU p hv hvv (congrArg Subtype.val ha)
    fun e he => hzc e (hUv he)
  have hf0 : f ≠ 0 := by
    rintro rfl
    refine hz1 (Subtype.ext (Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))))
    exact (hf x).trans (by simp)
  obtain ⟨b, hb⟩ := hUp ⟨g, hg⟩
  have h1 : z.1 (g.1 u) = g.1 (z.1 u) := congrArg (fun k : Γ => k.1 u) (hzc g hg).eq
  rw [hf, hf, hvu, mul_one, map_add, map_smul, add_right_inj] at h1
  refine apply_eq_of_eq_smul p (congrArg Subtype.val hb) (c := h v (g.1 u)) ?_
  rw [mul_smul] at h1
  exact (smul_right_injective V hf0 h1).symm

section Sylow

variable [Finite K] [FiniteDimensional K V] (hdim : 3 ≤ Module.finrank K V)
include hπ hp hdim

/-- An element that normalises the image of a Sylow `p`-subgroup that contains `Q v` maps the image
of `Q v` into itself. -/
theorem map_conj_le_of_sylow [Finite Γ] [hN : π.range.Normal] {U : Subgroup Γ} (hUp : IsPGroup p U)
    {v : V} (hv : v ≠ 0) (hvv : h v v = 0) (hUv : unitaryRadical h Γ v ≤ U) {y : G}
    (hy : ∀ x, x ∈ U.map π ↔ y * x * y⁻¹ ∈ U.map π) {g : Γ} (hg : g ∈ unitaryRadical h Γ v) :
    y * π g * y⁻¹ ∈ (unitaryRadical h Γ v).map π := by
  have hfix : ∀ {g : Γ}, g ∈ U → g.1 v = v := hΓ.apply_eq_of_mem_sylow p hU hUp hv hvv hUv
  have hpow : ∀ {g : Γ}, g ∈ U → ∃ a : ℕ, g ^ p ^ a = 1 := fun {g} hg => by
    obtain ⟨a, ha⟩ := hUp ⟨g, hg⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have hlift : ∀ {g k : Γ}, g ∈ U → k ∈ U → π g = π k → g = k := fun hg hk hgk => by
    obtain ⟨a, ha⟩ := hpow hg
    obtain ⟨b, hb⟩ := hpow hk
    exact eq_of_map_eq π hπ p ha hb hgk
  have hy' : ∀ x, x ∈ U.map π ↔ y⁻¹ * x * y ∈ U.map π := fun x => by
    rw [hy (y⁻¹ * x * y)]
    exact Eq.to_iff (by congr 1; group)
  -- the transvections with centre `v`
  let T : Set Γ := {t | ∃ f, σ f = f ∧ ∀ x, t.1 x = x + (f * h v x) • v}
  have hTU : ∀ t ∈ T, t ∈ U := fun t ⟨f, _, ht⟩ =>
    hUv ⟨by rw [ht, hvv]; simp, fun x hx => ⟨0, by rw [ht, hx]; simp⟩⟩
  have hTc : ∀ t ∈ T, ∀ k ∈ U, Commute t k := fun t ⟨f, _, ht⟩ k hk => by
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    change t.1 (k.1 x) = k.1 (t.1 x)
    have h1 := hΓ.apply_apply k v x
    rw [hfix hk] at h1
    rw [ht, ht, h1, map_add, map_smul, hfix hk]
  have hcT : ∀ z : G, (∀ x, x ∈ U.map π ↔ z * x * z⁻¹ ∈ U.map π) → ∀ t ∈ T, ∃ t' ∈ T,
      π t' = z * π t * z⁻¹ := by
    intro z hz t ht
    obtain ⟨t', ht', h1⟩ := (hz (π t)).1 ⟨t, hTU t ht, rfl⟩
    obtain ⟨a, ha⟩ := hpow ht'
    refine ⟨t', hΓ.exists_of_commute hU p hv hvv ha fun e he => ?_, h1⟩
    have heU := hUv he
    refine hlift (U.mul_mem ht' heU) (U.mul_mem heU ht') ?_
    obtain ⟨e', he', h2⟩ := (hz (z⁻¹ * π e * z)).2 (by
      rw [show z * (z⁻¹ * π e * z) * z⁻¹ = π e by group]; exact ⟨e, heU, rfl⟩)
    have h3 := congrArg π (hTc t ht e' he').eq
    rw [map_mul, map_mul, h2] at h3
    rw [map_mul, map_mul, h1]
    calc z * π t * z⁻¹ * π e = z * (π t * (z⁻¹ * π e * z)) * z⁻¹ := by group
      _ = π e * (z * π t * z⁻¹) := by rw [h3]; group
  -- the elements of `U` over the image of `Q v`
  let M : Subgroup G := ((unitaryRadical h Γ v).map π).map (MulAut.conj y).toMonoidHom
  have hM : ∀ x, x ∈ M ↔ ∃ e ∈ unitaryRadical h Γ v, y * π e * y⁻¹ = x := fun x =>
    ⟨fun ⟨_, ⟨e, he, rfl⟩, h1⟩ => ⟨e, he, h1⟩, fun ⟨e, he, h1⟩ => ⟨_, ⟨e, he, rfl⟩, h1⟩⟩
  let P : Subgroup Γ := U ⊓ M.comap π
  have hP : P ≤ unitaryRadical h Γ v := by
    refine hΓ.le_unitaryRadical hU p hdim hv hvv (hUp.to_le inf_le_left)
      (fun k hk => hfix hk.1) ?_
    rintro l ⟨c, hc⟩ k ⟨hkU, hkM⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hv ((LinearEquiv.map_eq_zero_iff l.1).1 hc)
    -- `y⁻¹ (π l) y = π l'`, and `l'` fixes the line of `v`
    obtain ⟨l', hl'⟩ : y⁻¹ * π l * y ∈ π.range := by
      have := hN.conj_mem (π l) ⟨l, rfl⟩ y⁻¹
      rwa [inv_inv] at this
    have hl'v : ∃ c : K, c ≠ 0 ∧ l'.1 v = c • v := by
      obtain ⟨t, htΓ, ht⟩ := hΓ.transvection v hvv 1 (map_one σ)
      have htT : (⟨t, htΓ⟩ : Γ) ∈ T := ⟨1, map_one σ, ht⟩
      obtain ⟨t₁, ⟨f, hf, ht₁⟩, h1⟩ := hcT y hy _ htT
      have h2 : l * t₁ * l⁻¹ ∈ T := by
        refine ⟨f * (c * σ c), ?_, fun x => ?_⟩
        · rw [map_mul, map_mul, hf, hU.invol, mul_comm (σ c)]
        · change l.1 (t₁.1 (l.1.symm x)) = _
          have h3 := hΓ.apply_apply l v (l.1.symm x)
          rw [LinearEquiv.apply_symm_apply, hc, map_smulₛₗ, LinearMap.smul_apply,
            smul_eq_mul] at h3
          rw [ht₁, map_add, LinearEquiv.apply_symm_apply, map_smul, hc, ← h3, smul_smul]
          refine congrArg (x + ·) (congrArg (· • v) ?_)
          ring
      obtain ⟨t₂, ⟨f₂, hf₂, ht₂⟩, h4⟩ := hcT y⁻¹ (fun x => by rw [inv_inv]; exact hy' x) _ h2
      obtain ⟨a, ha⟩ := hpow (hTU _ htT)
      obtain ⟨b, hb⟩ := hpow (hTU t₂ ⟨f₂, hf₂, ht₂⟩)
      have h5 : l' * ⟨t, htΓ⟩ * l'⁻¹ = t₂ := by
        refine eq_of_map_eq π hπ p (a := a) (b := b) ?_ hb ?_
        · rw [conj_pow, ha, mul_one, mul_inv_cancel]
        · rw [h4, map_mul, map_mul, map_inv, hl', map_mul, map_mul, map_inv, h1]
          group
      obtain ⟨u, hvu, -⟩ := hU.exists_eq_one hv hvv
      have h6 : l'.1 (t u) = t₂.1 (l'.1 u) := by
        rw [← h5]
        change _ = l'.1 (t (l'.1.symm (l'.1 u)))
        rw [LinearEquiv.symm_apply_apply]
      rw [ht, ht₂, hvu, map_add, map_smul, add_right_inj, mul_one, one_smul] at h6
      refine ⟨_, fun h0 => hv ?_, h6⟩
      rw [h0, zero_smul] at h6
      exact (LinearEquiv.map_eq_zero_iff l'.1).1 h6
    obtain ⟨c', hc', hl'c⟩ := hl'v
    -- so `π l` normalises `y (π (Q v)) y⁻¹`
    obtain ⟨e, he, h1⟩ := (hM _).1 hkM
    have h2 := hΓ.conj_mem_unitaryRadical hc' hl'c he
    have h3 : y * π (l' * e * l'⁻¹) * y⁻¹ = π (l * k * l⁻¹) := by
      rw [map_mul, map_mul, map_inv, hl', map_mul, map_mul, map_inv, ← h1]
      group
    obtain ⟨k', hk', h4⟩ := (hy (π (l' * e * l'⁻¹))).1 ⟨_, hUv h2, rfl⟩
    obtain ⟨a, ha⟩ := hpow hkU
    obtain ⟨b, hb⟩ := hpow hk'
    have h5 : l * k * l⁻¹ = k' := by
      refine eq_of_map_eq π hπ p (a := a) (b := b) ?_ hb (h3.symm.trans h4.symm)
      rw [conj_pow, ha, mul_one, mul_inv_cancel]
    exact ⟨h5 ▸ hk', (hM _).2 ⟨_, h2, h3⟩⟩
  obtain ⟨k, hk, h1⟩ := (hy (π g)).1 ⟨g, hUv hg, rfl⟩
  exact ⟨k, hP ⟨hk, (hM _).2 ⟨g, hg, h1.symm⟩⟩, h1⟩

/-- **Conjugation permutes the images of the groups `Q v`.** -/
theorem exists_map_conj_eq [hN : π.range.Normal] {v : V} (hv : v ≠ 0) (hvv : h v v = 0) (y : G) :
    ∃ g : Γ, ((unitaryRadical h Γ v).map π).map (MulAut.conj y).toMonoidHom =
      ((unitaryRadical h Γ v).map π).map (MulAut.conj (π g)).toMonoidHom := by
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  obtain ⟨U, hUv⟩ := (hΓ.isPGroup_unitaryRadical p v).exists_le_sylow
  obtain ⟨g, hg⟩ := U.exists_map_conj_eq π y
  have hmem : ∀ (A : Subgroup G) (a x : G),
      x ∈ A.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * x * a ∈ A := fun A a x =>
    ⟨fun ⟨b, hb, h1⟩ => by
      rw [← h1]
      change a⁻¹ * (a * b * a⁻¹) * a ∈ A
      rwa [show a⁻¹ * (a * b * a⁻¹) * a = b by group],
    fun h1 => ⟨_, h1, by change a * (a⁻¹ * x * a) * a⁻¹ = x; group⟩⟩
  -- `z = (π g)⁻¹ y` normalises the image of `U`
  have hz : ∀ x, x ∈ U.1.map π ↔ ((π g)⁻¹ * y) * x * ((π g)⁻¹ * y)⁻¹ ∈ U.1.map π := fun x => by
    have h1 := SetLike.ext_iff.1 hg (y * x * y⁻¹)
    rw [hmem, hmem] at h1
    rw [show y⁻¹ * (y * x * y⁻¹) * y = x by group] at h1
    rw [h1]
    exact Eq.to_iff (by congr 1; group)
  have hz' : ∀ x, x ∈ U.1.map π ↔ ((π g)⁻¹ * y)⁻¹ * x * ((π g)⁻¹ * y)⁻¹⁻¹ ∈ U.1.map π := fun x => by
    rw [hz (((π g)⁻¹ * y)⁻¹ * x * ((π g)⁻¹ * y)⁻¹⁻¹)]
    exact Eq.to_iff (by congr 1; group)
  refine ⟨g, Subgroup.ext fun x => ?_⟩
  rw [hmem, hmem]
  constructor
  · rintro ⟨e, he, h1⟩
    have h2 := map_conj_le_of_sylow π hπ p hU hΓ hdim U.isPGroup hv hvv hUv hz he
    rw [h1] at h2
    convert h2 using 1
    group
  · rintro ⟨e, he, h1⟩
    have h2 := map_conj_le_of_sylow π hπ p hU hΓ hdim U.isPGroup hv hvv hUv hz' he
    rw [h1] at h2
    convert h2 using 1
    group

open Pointwise in
/-- **The index of the image of a unitary group.** -/
theorem not_dvd_index_range [Finite G] [hN : π.range.Normal]
    (hS : Subgroup.centralizer (π.range : Set G) = ⊥) {v : V} (hv : v ≠ 0) (hvv : h v v = 0) {r : ℕ}
    (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → p ^ i < Nat.card K ^ (Module.finrank K V - 1) → ¬ r ∣ p ^ i - 1) :
    ¬ r ∣ π.range.index := by
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  obtain ⟨u, hvu, huu⟩ := hU.exists_eq_one hv hvv
  have hu : u ≠ 0 := by rintro rfl; simp at hvu
  let Q : V → Subgroup G := fun w => (unitaryRadical h Γ w).map π
  -- conjugation by the elements of the image
  have hQ : ∀ (g : Γ) {w w' : V} {c : K}, c ≠ 0 → g.1 w = c • w' →
      (Q w).map (MulAut.conj (π g)).toMonoidHom = Q w' := by
    intro g w w' c hc hg
    have hg' : (g⁻¹).1 w' = c⁻¹ • w := by
      change g.1.symm w' = _
      rw [LinearEquiv.symm_apply_eq, map_smul, hg, smul_smul, inv_mul_cancel₀ hc, one_smul]
    ext x
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨_, hΓ.conj_mem_unitaryRadical hc hg he, by rw [map_mul, map_mul, map_inv]; rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨_, ⟨_, hΓ.conj_mem_unitaryRadical (inv_ne_zero hc) hg' he, rfl⟩, ?_⟩
      change π g * π (g⁻¹ * e * g⁻¹⁻¹) * (π g)⁻¹ = π e
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
  have hQc : ∀ y : G, ∃ w, w ≠ 0 ∧ h w w = 0 ∧ (Q v).map (MulAut.conj y).toMonoidHom = Q w := by
    intro y
    obtain ⟨g, hg⟩ := exists_map_conj_eq π hπ p hU hΓ hdim hv hvv y
    exact ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 hv, by rw [hΓ.apply_apply, hvv],
      hg.trans (hQ g one_ne_zero (one_smul K _).symm)⟩
  -- the opposite groups
  have hopp : ∀ w, w ≠ 0 → h w w = 0 → (π.range ≤ Q v ⊔ Q w ↔ h v w ≠ 0) := by
    intro w hw hww
    constructor
    · intro hle hvw
      -- all the elements of `Γ` keep the span of `v` and `w`
      let L : Submodule K V := Submodule.span K {v, w}
      have hvL : v ∈ L := Submodule.subset_span (by simp)
      have hwL : w ∈ L := Submodule.subset_span (by simp)
      let D : Subgroup Γ :=
        { carrier := {g | ∀ x, x ∈ L ↔ g.1 x ∈ L}
          one_mem' := fun x => Iff.rfl
          mul_mem' := fun {a b} ha hb x => (hb x).trans (ha _)
          inv_mem' := fun {a} ha x => by
            rw [ha (a⁻¹.1 x)]
            exact Eq.to_iff (congrArg (· ∈ L) (a.1.apply_symm_apply x).symm) }
      have hD : ∀ g : Γ, (∀ x ∈ L, g.1 x ∈ L) → g ∈ D := fun g hg x => by
        have h1 : L.map g.1.toLinearMap = L := by
          refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.1 L)
          rintro _ ⟨y, hy, rfl⟩
          exact hg y hy
        refine ⟨hg x, fun hx => ?_⟩
        rw [← h1] at hx
        obtain ⟨y, hy, h2⟩ := hx
        rwa [← g.1.injective h2]
      have hspan : ∀ g : Γ, g.1 v ∈ L → g.1 w ∈ L → g ∈ D := fun g h1 h2 => hD g fun x hx => by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
        rw [map_add, map_smul, map_smul]
        exact L.add_mem (L.smul_mem a h1) (L.smul_mem b h2)
      have h1 : Q v ⊔ Q w ≤ D.map π := by
        refine sup_le (Subgroup.map_mono fun g hg => ?_) (Subgroup.map_mono fun g hg => ?_)
        · obtain ⟨a, ha⟩ := hg.2 w hvw
          exact hspan g (hg.1.symm ▸ hvL) (ha ▸ L.add_mem hwL (L.smul_mem a hvL))
        · obtain ⟨a, ha⟩ := hg.2 v (hU.eq_zero_symm hvw)
          exact hspan g (ha ▸ L.add_mem hvL (L.smul_mem a hwL)) (hg.1.symm ▸ hwL)
      obtain ⟨g, hgΓ, c, hc, hg⟩ := hΓ.transitive v u hv hu hvv huu
      obtain ⟨k, hk, h2⟩ := h1 (hle ⟨⟨g, hgΓ⟩, rfl⟩)
      obtain ⟨b, hb⟩ := hπ (⟨g, hgΓ⟩ * k⁻¹) (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel])
      have h3 : g v ∈ L := by
        have h4 := hb (k.1 v)
        have h5 : g v = b • k.1 v := by
          rw [← h4]
          exact congrArg g (k.1.symm_apply_apply v).symm
        rw [h5]
        exact L.smul_mem b ((hk v).1 hvL)
      obtain ⟨a, b, h4⟩ := Submodule.mem_span_pair.1 h3
      have h5 := congrArg (h v) h4
      rw [hg, map_add, map_smul, map_smul, map_smul, hvv, hvw, hvu] at h5
      simp only [mul_zero, add_zero, smul_eq_mul, mul_one] at h5
      exact hc h5.symm
    · intro hvw
      have h1 : (Q v ⊔ Q w).comap π = ⊤ := hΓ.eq_top_of_unitaryRadical_le hU hvv hww hvw
        (Subgroup.map_le_iff_le_comap.1 le_sup_left) (Subgroup.map_le_iff_le_comap.1 le_sup_right)
      rintro _ ⟨g, rfl⟩
      exact (h1 ▸ Subgroup.mem_top g : g ∈ (Q v ⊔ Q w).comap π)
  -- `Q v` is transitive on them
  let O : Set (Subgroup G) := {A | (∃ s : G, A = (Q v).map (MulAut.conj s).toMonoidHom) ∧
    π.range ≤ Q v ⊔ A}
  let act : MulAction (unitaryRadical h Γ v) (Subgroup G) := MulAction.compHom _
    ((MulAut.conj (G := G)).comp (π.comp (unitaryRadical h Γ v).subtype))
  have hact : ∀ (g : unitaryRadical h Γ v) (A : Subgroup G),
      g • A = A.map (MulAut.conj (π g.1)).toMonoidHom := fun _ _ => rfl
  have hO : O = MulAction.orbit (unitaryRadical h Γ v) (Q u) := by
    ext A
    constructor
    · rintro ⟨⟨s, rfl⟩, h1⟩
      obtain ⟨w, hw, hww, h2⟩ := hQc s
      rw [h2] at h1 ⊢
      have h3 := (hopp w hw hww).1 h1
      obtain ⟨g, hgΓ, hgv, hg, hgu⟩ := hΓ.radical v u ((h v w)⁻¹ • w) hvv huu (by simp [hww]) hvu
        (by simp [h3])
      exact ⟨⟨⟨g, hgΓ⟩, hgv, hg⟩, hQ ⟨g, hgΓ⟩ (inv_ne_zero h3) hgu⟩
    · rintro ⟨g, rfl⟩
      change g • Q u ∈ O
      rw [hact, hQ g.1 one_ne_zero (one_smul K _).symm]
      have h1 : g.1.1 u ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hu
      have h2 : h (g.1.1 u) (g.1.1 u) = 0 := by rw [hΓ.apply_apply, huu]
      refine ⟨?_, (hopp _ h1 h2).2 ?_⟩
      · obtain ⟨k, hkΓ, c, hc, hk⟩ := hΓ.transitive v _ hv h1 hvv h2
        exact ⟨π ⟨k, hkΓ⟩, (hQ ⟨k, hkΓ⟩ hc hk).symm⟩
      · have h3 := hΓ.apply_apply g.1 v u
        rw [g.2.1, hvu] at h3
        rw [h3]
        exact one_ne_zero
  have hPv := hΓ.isPGroup_unitaryRadical p v
  obtain ⟨a, ha⟩ : ∃ a, Nat.card O = p ^ a := by
    rw [hO]
    have : Finite (MulAction.orbit (unitaryRadical h Γ v) (Q u)) :=
      (Set.finite_range _).to_subtype
    exact hPv.card_orbit (Q u)
  have hmem : ∀ y ∈ Subgroup.normalizer (Q v : Set G),
      (Q v).map (MulAut.conj y).toMonoidHom = Q v := by
    intro y hy
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 hy a).1 ha
    · intro hx
      refine ⟨y⁻¹ * x * y, (Subgroup.mem_normalizer_iff.1 hy _).2 ?_, ?_⟩
      · rwa [show y * (y⁻¹ * x * y) * y⁻¹ = x by group]
      · change y * (y⁻¹ * x * y) * y⁻¹ = x
        group
  have hmap : ∀ (A : Subgroup G) (a b : G), (A.map (MulAut.conj a).toMonoidHom).map
      (MulAut.conj b).toMonoidHom = A.map (MulAut.conj (b * a)).toMonoidHom := fun A a b => by
    rw [Subgroup.map_map, map_mul]; rfl
  refine not_dvd_index_of_opposite hS hr hrp ?_ ?_ O ha ?_ (fun A hA => hA.1) fun A hA => hA.2
  · -- `G` is the product of the normaliser and the image
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨g, hg⟩ := exists_map_conj_eq π hπ p hU hΓ hdim hv hvv y
    have h1 : (Q v).map (MulAut.conj ((π g)⁻¹ * y)).toMonoidHom = Q v := by
      rw [← hmap]
      change (((unitaryRadical h Γ v).map π).map (MulAut.conj y).toMonoidHom).map _ = _
      rw [hg, hmap, inv_mul_cancel, map_one]
      exact Subgroup.map_id _
    have h2 : (π g)⁻¹ * y ∈ Subgroup.normalizer (Q v : Set G) := by
      refine Subgroup.mem_normalizer_iff.2 fun a => ⟨fun ha => ?_, fun ha => ?_⟩
      · rw [← h1]; exact ⟨a, ha, rfl⟩
      · rw [← h1] at ha
        obtain ⟨b, hb, h3⟩ := ha
        rwa [← (MulAut.conj ((π g)⁻¹ * y)).injective h3]
    have h3 := mul_mem (Subgroup.mem_sup_right (⟨g, rfl⟩ : π g ∈ π.range) :
      π g ∈ Subgroup.normalizer (Q v : Set G) ⊔ π.range) (Subgroup.mem_sup_left h2)
    rwa [mul_inv_cancel_left] at h3
  · -- an element of order `r` that normalises `Q v` commutes with it
    intro y hy hyN x hx
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 (hPv.map π)
    have h1 : p ^ b < Nat.card K ^ (Module.finrank K V - 1) := by
      rw [← hb]
      exact lt_of_le_of_lt (Nat.card_le_card_of_surjective _
        (π.subgroupMap_surjective (unitaryRadical h Γ v))) (hΓ.card_unitaryRadical_lt hU hv hvv)
    exact commute_of_card_eq_prime_pow hp.out hr hrp (fun i h2 h3 =>
      hri i h2 (lt_of_le_of_lt (Nat.pow_le_pow_right hp.out.pos h3) h1)) hy hb (hmem y hyN) hx
  · -- the normaliser permutes the opposite groups
    rintro y hy _ ⟨⟨s, rfl⟩, h1⟩
    refine ⟨⟨y * s, hmap _ _ _⟩, ?_⟩
    have h2 := Subgroup.map_mono (f := (MulAut.conj y).toMonoidHom) h1
    rw [Subgroup.map_sup, hmem y hy] at h2
    refine le_trans (fun x hx => ?_) h2
    refine ⟨y⁻¹ * x * y, ?_, ?_⟩
    · have := hN.conj_mem x hx y⁻¹
      rwa [inv_inv] at this
    · change y * (y⁻¹ * x * y) * y⁻¹ = x
      group

end Sylow

end LinearMap.IsUnitaryGroup
