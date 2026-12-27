module

public import MusicConjectures.Chords.BCISymplectic
public import MusicConjectures.Chords.BCIUnitaryGroup

/-!
# A subgroup of a unitary group with many elements of one `Q v`

Let `Γ` be a unitary group of dimension `N ≥ 3` over a finite field `K` of characteristic `p`, with
more than 4 elements (`LinearMap.IsUnitaryGroup`), `v` an isotropic vector, and `Q v` its group
(`BCIUnitaryGroup.lean`). Let `H` be a subgroup of `Γ` such that

* `Q v` has a subgroup `M`, of index 1 or 2, whose commutators are in `H`;
* `H` meets `Q v` in a subgroup of index less than `|K|`;
* `H` has an element `A ≠ 1` with `A ^ r = 1`, where `r` is a prime, not `p`, that divides no
  `p ^ i - 1` with `0 < i` and `p ^ i < |K| ^ (N - 1)`.

Then `H = Γ` (`LinearMap.IsUnitaryGroup.eq_top_of_index_lt`).

*Proof.* Let `S` be the set of the isotropic vectors `u` for which `H` has all the transvections
with centre `u`.

* `v` is in `S` (`transvection_mem_of_commutator`). The commutator of two elements `g`, `k` of `Q v`
  is a transvection whose parameter is additive in `g` and in `k`. Suppose that `s` is not a
  parameter of an element of `H`. For each `g` in `M`, not a transvection, `s` is the parameter for
  `g` and some `k`, which is not in `M`; so if `k₀` is not in `M`, the parameter for `g` and `k₀` is
  `s` plus a parameter of `H`. This cannot hold for `g₁`, `g₂` and `g₁ g₂⁻¹`.
* Some `A ^ i v` is not orthogonal to `v`. If not, the span of these vectors is a totally isotropic
  space, kept by `A`. As `r` is large, `A` fixes its vectors, then all those that are orthogonal to
  `v`, and then all.
* Let `z` in `S` be not orthogonal to `v`, and `w` orthogonal to both. For `a` in `K` some element
  of `Q v` maps `z` to `z + a w + c v`. Two of these, for `a ≠ b`, are in the same coset of `H`, so
  an element of `H` maps `z` to `z + (b - a) w + c v`, which is then in `S`.
* So `S` has all the isotropic vectors (`IsUnitaryClosed.mem_of_forall`, `BCIUnitarySets.lean`).
-/

@[expose] public section

namespace LinearMap.IsUnitaryGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)} (hU : IsUnitaryForm h)
  (hΓ : IsUnitaryGroup h Γ)

include hU hΓ

/-- An element of `Q v`, on the vectors orthogonal to `v`. -/
theorem apply_of_mem_unitaryRadical {v u : V} (hvu : h v u = 1) {g : Γ}
    (hg : g ∈ unitaryRadical h Γ v) {x : V} (hx : h v x = 0) :
    g.1 x = x + h (g.1 u - u) x • v := by
  obtain ⟨a, ha⟩ := hg.2 x hx
  have huv : h u v = -1 := by rw [hU.skew v u, hvu, map_one]
  have h1 := hΓ.apply_apply g u x
  have h2 : h (g.1 u) v = -1 := by
    conv_lhs => rw [← hg.1]
    rw [hΓ.apply_apply, huv]
  rw [ha, map_add, map_smul, h2, smul_eq_mul] at h1
  rw [ha, map_sub, LinearMap.sub_apply]
  congr 2
  linear_combination -h1

omit hU in
theorem apply_sub_eq_zero {v u : V} {g : Γ} (hg : g ∈ unitaryRadical h Γ v) :
    h v (g.1 u - u) = 0 := by
  have h1 := hΓ.apply_apply g v u
  rw [hg.1] at h1
  rw [map_sub, h1, sub_self]

omit hU hΓ in
/-- Two elements of `Q v` that add `w` and `w'` to `z`, up to multiples of `v`. -/
theorem exists_inv_mul_apply {v w w' z : V} {g k : Γ} (hg : g ∈ unitaryRadical h Γ v)
    (hw : h v w = 0) (hw' : h v w' = 0) {c c' : K} (hgz : g.1 z = z + w + c • v)
    (hkz : k.1 z = z + w' + c' • v) :
    ∃ d : K, (g⁻¹ * k).1 z = z + (w' - w) + d • v := by
  obtain ⟨e, he⟩ := (Subgroup.inv_mem _ hg).2 (w' - w) (by rw [map_sub, hw, hw', sub_zero])
  have h1 : (g⁻¹).1 v = v := (Subgroup.inv_mem _ hg).1
  have h2 : (g⁻¹).1 (g.1 z) = z := g.1.symm_apply_apply z
  refine ⟨e + (c' - c), ?_⟩
  change (g⁻¹).1 (k.1 z) = _
  rw [show k.1 z = g.1 z + (w' - w) + (c' - c) • v by rw [hkz, hgz]; module, map_add, map_add,
    map_smul, h1, h2, he]
  module

/-- The parameter of the commutator of two elements of `Q v`. -/
theorem commutator_apply {v u : V} (hvv : h v v = 0) (hvu : h v u = 1) {g k : Γ}
    (hg : g ∈ unitaryRadical h Γ v) (hk : k ∈ unitaryRadical h Γ v) (x : V) :
    (g⁻¹ * k⁻¹ * g * k).1 x =
      x + ((h (g.1 u - u) (k.1 u - u) - h (k.1 u - u) (g.1 u - u)) * h v x) • v := by
  set s := h (g.1 u - u) (k.1 u - u) - h (k.1 u - u) (g.1 u - u) with hs
  have hσ : σ s = s := by
    rw [hs, map_sub, hU.skew (g.1 u - u) (k.1 u - u), map_neg, hU.invol]
    ring
  obtain ⟨t, htΓ, ht⟩ := hΓ.transvection v hvv s hσ
  have htQ : (⟨t, htΓ⟩ : Γ) ∈ unitaryRadical h Γ v :=
    ⟨by rw [ht, hvv]; simp, fun x hx => ⟨0, by rw [ht, hx]; simp⟩⟩
  have h1 : g.1 (k.1 u) = u + (g.1 u - u) + (k.1 u - u) + h (g.1 u - u) (k.1 u - u) • v := by
    have h2 := hΓ.apply_of_mem_unitaryRadical hU hvu hg (hΓ.apply_sub_eq_zero hk (u := u))
    rw [map_sub] at h2
    linear_combination (norm := module) h2
  have h1' : k.1 (g.1 u) = u + (g.1 u - u) + (k.1 u - u) + h (k.1 u - u) (g.1 u - u) • v := by
    have h2 := hΓ.apply_of_mem_unitaryRadical hU hvu hk (hΓ.apply_sub_eq_zero hg (u := u))
    rw [map_sub] at h2
    linear_combination (norm := module) h2
  have h2 : k * g * ⟨t, htΓ⟩ = g * k := by
    refine (mul_inv_eq_one.1 (hΓ.eq_one_of_mem_unitaryRadical hU (v := v) (u := g.1 (k.1 u)) ?_
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hk hg) htQ)
        (Subgroup.inv_mem _ (Subgroup.mul_mem _ hg hk))) ?_))
    · have h3 := hΓ.apply_apply (g * k) v u
      change h (g.1 (k.1 v)) (g.1 (k.1 u)) = _ at h3
      rw [hk.1, hg.1] at h3
      rw [h3, hvu]
      exact one_ne_zero
    · change k.1 (g.1 (t ((g * k).1.symm (g.1 (k.1 u))))) = g.1 (k.1 u)
      rw [show (g * k).1.symm (g.1 (k.1 u)) = u from (g * k).1.symm_apply_apply u, ht, hvu, mul_one,
        map_add, map_add, map_smul, map_smul, hg.1, hk.1, h1, h1', hs]
      module
  rw [← ht x]
  have h3 : g⁻¹ * k⁻¹ * g * k = ⟨t, htΓ⟩ := by
    rw [mul_assoc, ← h2]; group
  rw [h3]

/-- **The transvections with centre `v` from commutators.** Let `M` be a subgroup of `Q v` of index
1 or 2, whose commutators are in `H`. Then `H` has the transvections with centre `v`. -/
theorem transvection_mem_of_commutator [Finite K] [FiniteDimensional K V]
    (hK : 4 < Nat.card K ^ (Module.finrank K V - 2)) {v : V} (hv : v ≠ 0) (hvv : h v v = 0)
    {H M : Subgroup Γ} (hM : M ≤ unitaryRadical h Γ v)
    (hM2 : ∀ g ∈ unitaryRadical h Γ v, ∀ k ∈ unitaryRadical h Γ v, g ∉ M → k ∉ M → g⁻¹ * k ∈ M)
    (hMH : ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ H) {s : K} (hs : σ s = s) {t : Γ}
    (ht : ∀ x, t.1 x = x + (s * h v x) • v) : t ∈ H := by
  by_contra htH
  obtain ⟨u, hvu, huu⟩ := hU.exists_eq_one hv hvv
  have huv : h u v = -1 := by rw [hU.skew v u, hvu, map_one]
  let ψ : Γ → Γ → K := fun g k => h (g.1 u - u) (k.1 u - u) - h (k.1 u - u) (g.1 u - u)
  have hQv : ∀ {g : Γ}, g ∈ unitaryRadical h Γ v → h v (g.1 u - u) = 0 := fun hg =>
    hΓ.apply_sub_eq_zero hg
  have hψ1 : ∀ {g g' k : Γ}, g ∈ unitaryRadical h Γ v → g' ∈ unitaryRadical h Γ v →
      k ∈ unitaryRadical h Γ v → ψ (g * g') k = ψ g k + ψ g' k := by
    intro g g' k hg hg' hk
    have h1 : (g * g').1 u - u = (g.1 u - u) + (g'.1 u - u) + h (g.1 u - u) (g'.1 u - u) • v := by
      change g.1 (g'.1 u) - u = _
      have h2 := hΓ.apply_of_mem_unitaryRadical hU hvu hg (hQv hg')
      rw [map_sub] at h2
      linear_combination (norm := module) h2
    simp only [ψ]
    rw [h1]
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hQv hk,
      hU.eq_zero_symm (hQv hk)]
    ring
  have hψ2 : ∀ {g k : Γ}, ψ k g = -ψ g k := fun {g k} => by simp only [ψ]; ring
  have hψ1' : ∀ {g k k' : Γ}, g ∈ unitaryRadical h Γ v → k ∈ unitaryRadical h Γ v →
      k' ∈ unitaryRadical h Γ v → ψ g (k * k') = ψ g k + ψ g k' := by
    intro g k k' hg hk hk'
    rw [hψ2, hψ1 hk hk' hg, hψ2 (g := g), hψ2 (g := g) (k := k')]
    ring
  have hψσ : ∀ g k, σ (ψ g k) = ψ g k := fun g k => by
    simp only [ψ]
    rw [map_sub, hU.skew (g.1 u - u) (k.1 u - u), map_neg, hU.invol]
    ring
  -- the parameters of the elements of `H`
  let D : AddSubgroup K :=
    { carrier := {f | σ f = f ∧ ∀ t : Γ, (∀ x, t.1 x = x + (f * h v x) • v) → t ∈ H}
      zero_mem' := ⟨map_zero σ, fun t ht => by
        have : t = 1 := Subtype.ext (LinearEquiv.ext fun x => by rw [ht]; simp)
        exact this ▸ H.one_mem⟩
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨by rw [map_add, ha, hb], fun t ht => ?_⟩
        obtain ⟨t₁, h₁Γ, ht₁⟩ := hΓ.transvection v hvv a ha
        obtain ⟨t₂, h₂Γ, ht₂⟩ := hΓ.transvection v hvv b hb
        have h1 : t = ⟨t₁, h₁Γ⟩ * ⟨t₂, h₂Γ⟩ := Subtype.ext (LinearEquiv.ext fun x => by
          change t.1 x = t₁ (t₂ x)
          rw [ht, ht₂, ht₁, map_add, map_smul, hvv]
          module)
        exact h1 ▸ H.mul_mem (ha' _ ht₁) (hb' _ ht₂)
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨by rw [map_neg, ha], fun t ht => ?_⟩
        obtain ⟨t₁, h₁Γ, ht₁⟩ := hΓ.transvection v hvv a ha
        have h1 : t * ⟨t₁, h₁Γ⟩ = 1 := Subtype.ext (LinearEquiv.ext fun x => by
          change t.1 (t₁ x) = x
          rw [ht₁, ht, map_add, map_smul, hvv]
          module)
        exact eq_inv_of_mul_eq_one_left h1 ▸ H.inv_mem (ha' _ ht₁) }
  have hsD : s ∉ D := fun h0 => htH (h0.2 t ht)
  have hψD : ∀ g ∈ M, ∀ k ∈ M, ψ g k ∈ D := fun g hg k hk => ⟨hψσ g k, fun t ht => by
    have : t = g⁻¹ * k⁻¹ * g * k := Subtype.ext (LinearEquiv.ext fun x => by
      rw [ht, hΓ.commutator_apply hU hvv hvu (hM hg) (hM hk)])
    exact this ▸ hMH g hg k hk⟩
  -- the space orthogonal to `v`, modulo `v`
  let L : Submodule K (LinearMap.ker (h v)) := Submodule.span K {⟨v, hvv⟩}
  let ι := LinearMap.ker (h v) ⧸ L
  have hι : 4 < Nat.card ι := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h v) fun h0 => by
      rw [h0] at hvu; exact zero_ne_one hvu
    have h2 := L.finrank_quotient_add_finrank
    rw [finrank_span_singleton fun h0 => hv (congrArg Subtype.val h0)] at h2
    have h3 : Module.finrank K ι = Module.finrank K V - 2 := by
      change Module.finrank K (LinearMap.ker (h v) ⧸ L) = _
      change Module.finrank K (LinearMap.ker (h v)) + 1 = _ at h1
      omega
    rwa [Module.natCard_eq_pow_finrank (K := K), h3]
  let y : ι → V := fun i => i.out.1
  have hy0 : ∀ i, h v (y i) = 0 := fun i => i.out.2
  have hyv : ∀ {i j : ι}, i ≠ j → ∀ c : K, y j - y i ≠ c • v := fun {i j} hij c hc => hij (by
    rw [← i.out_eq', ← j.out_eq']
    refine ((Submodule.Quotient.eq L).2 (Submodule.mem_span_singleton.2 ⟨-c, Subtype.ext ?_⟩))
    change -c • v = y i - y j
    rw [neg_smul, ← hc, neg_sub])
  -- elements of `Q v` that add these vectors to `u`
  have he : ∀ y, h v y = 0 → ∃ g ∈ unitaryRadical h Γ v, ∃ c : K, g.1 u = u + y + c • v := by
    intro y hy
    obtain ⟨c, hc⟩ := hU.exists_add_smul hvv (t := u + y) (by simp [hvu, hy])
    obtain ⟨g, hgΓ, hgv, hg, hgu⟩ := hΓ.radical v u _ hvv huu hc hvu (by simp [hvu, hy, hvv])
    exact ⟨⟨g, hgΓ⟩, ⟨hgv, hg⟩, c, hgu⟩
  choose e heQ c hec using fun i : ι => he (y i) (hy0 i)
  -- three of them are in the same coset of `M`
  classical
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun a : ι => decide (e a ∈ M))
    (n := 2) (by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card]; exact hι)
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.1 hb
  have hcos : ∀ {a a' : ι}, a ∈ Finset.univ.filter (fun a : ι => decide (e a ∈ M) = b) →
      a' ∈ Finset.univ.filter (fun a : ι => decide (e a ∈ M) = b) → (e a)⁻¹ * e a' ∈ M := by
    intro a a' ha ha'
    have h1 : decide (e a ∈ M) = decide (e a' ∈ M) :=
      (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 ha').2.symm
    rw [decide_eq_decide] at h1
    by_cases h2 : e a ∈ M
    · exact M.mul_mem (M.inv_mem h2) (h1.1 h2)
    · exact hM2 _ (heQ a) _ (heQ a') h2 fun h3 => h2 (h1.2 h3)
  -- `s` is the parameter of a commutator with each element that is not a transvection
  have hk : ∀ {a a' : ι}, a ≠ a' → (e a)⁻¹ * e a' ∈ M → ∃ k ∈ unitaryRadical h Γ v, k ∉ M ∧
      ψ ((e a)⁻¹ * e a') k = s := by
    intro a a' ha haM
    obtain ⟨d, hd⟩ := exists_inv_mul_apply (heQ a) (hy0 a) (hy0 a') (hec a) (hec a')
    set g := (e a)⁻¹ * e a'
    have hy : ∃ y, h v y = 0 ∧ h (g.1 u - u) y ≠ 0 := by
      by_contra! hc
      obtain ⟨c₁, hc₁⟩ := hU.exists_eq_smul hv hc
      refine hyv ha (c₁ - d) ?_
      rw [hd] at hc₁
      linear_combination (norm := module) hc₁
    obtain ⟨y, hvy, hgy⟩ := hy
    obtain ⟨c₂, hc₂⟩ : ∃ c, c + σ c = s := by
      obtain ⟨b, hb⟩ := hU.exists_ne
      have hd0 : b - σ b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
      have hdσ : σ (b - σ b) = -(b - σ b) := by rw [map_sub, hU.invol]; ring
      obtain ⟨c, hc⟩ := hU.trace (s * (b - σ b)) (by rw [map_mul, hs, hdσ]; ring)
      refine ⟨c / (b - σ b), ?_⟩
      rw [map_div₀, hdσ, div_neg, ← sub_eq_add_neg, ← sub_div, hc, mul_div_cancel_right₀ _ hd0]
    obtain ⟨k, hkQ, c₃, hku⟩ := he ((c₂ / h (g.1 u - u) y) • y) (by rw [map_smul, hvy, smul_zero])
    have hψk : ψ g k = s := by
      have h1 : k.1 u - u = (c₂ / h (g.1 u - u) y) • y + c₃ • v := by rw [hku]; abel
      have h2 : h (g.1 u - u) v = 0 := hU.eq_zero_symm (hQv (hM haM))
      have h3 : h (g.1 u - u) (k.1 u - u) = c₂ := by
        rw [h1, map_add, map_smul, map_smul, h2, smul_eq_mul, div_mul_cancel₀ _ hgy, smul_zero,
          add_zero]
      change h (g.1 u - u) (k.1 u - u) - h (k.1 u - u) (g.1 u - u) = s
      rw [hU.skew (g.1 u - u) (k.1 u - u), h3, sub_neg_eq_add, hc₂]
    exact ⟨k, hkQ, fun hkM => hsD (hψk ▸ hψD g haM k hkM), hψk⟩
  obtain ⟨k₀, hk₀Q, hk₀M, -⟩ := hk h₁₂ (hcos h₁ h₂)
  have hk₀ : ∀ {a a' : ι}, a ≠ a' → (e a)⁻¹ * e a' ∈ M → ψ ((e a)⁻¹ * e a') k₀ - s ∈ D := by
    intro a a' ha haM
    obtain ⟨k, hkQ, hkM, hks⟩ := hk ha haM
    have h1 := hM2 k hkQ k₀ hk₀Q hkM hk₀M
    have h2 := hψ1' (hM haM) hkQ (hM h1)
    rw [mul_inv_cancel_left, hks] at h2
    rw [h2, add_sub_cancel_left]
    exact hψD _ haM _ h1
  have h1 := hψ1 (hM (hcos h₁ h₂)) (hM (hcos h₂ h₃)) hk₀Q
  rw [show (e a₁)⁻¹ * e a₂ * ((e a₂)⁻¹ * e a₃) = (e a₁)⁻¹ * e a₃ by group] at h1
  have h2 := D.sub_mem (D.sub_mem (hk₀ h₁₃ (hcos h₁ h₃)) (hk₀ h₁₂ (hcos h₁ h₂)))
    (hk₀ h₂₃ (hcos h₂ h₃))
  rw [h1] at h2
  exact hsD (by convert h2 using 1; ring)

omit hU hΓ in
/-- If the vectors of a set are orthogonal to each other and to themselves, so are those of its
span. -/
theorem _root_.LinearMap.IsUnitaryForm.eq_zero_of_mem_span (hU : IsUnitaryForm h) {s : Set V}
    (hs : ∀ x ∈ s, ∀ y ∈ s, h x y = 0) :
    ∀ x ∈ Submodule.span K s, ∀ y ∈ Submodule.span K s, h x y = 0 := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span K s, h x y = 0 := fun x hx y hy =>
    (Submodule.span_le.2 fun y hy => hs x hx y hy : Submodule.span K s ≤ LinearMap.ker (h x)) hy
  exact fun x hx y hy => hU.eq_zero_symm ((Submodule.span_le.2 fun x hx =>
    hU.eq_zero_symm (h1 x hx y hy) : Submodule.span K s ≤ LinearMap.ker (h y)) hx)

omit hU hΓ in
/-- The dimension of a space of vectors that are orthogonal to each other and to themselves. -/
theorem _root_.LinearMap.IsUnitaryForm.finrank_lt_of_forall_eq_zero (hU : IsUnitaryForm h)
    [FiniteDimensional K V] (hdim : 3 ≤ Module.finrank K V) {v : V} (hv : v ≠ 0) {L : Submodule K V}
    (hvL : v ∈ L) (hLL : ∀ x ∈ L, ∀ y ∈ L, h x y = 0) :
    Module.finrank K L < Module.finrank K V - 1 := by
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h v) fun h0 => by
    obtain ⟨y, hy⟩ := hU.nondeg v hv
    rw [h0] at hy; exact hy rfl
  have hLv : L ≤ LinearMap.ker (h v) := fun x hx => hLL v hvL x hx
  have h1 := Submodule.finrank_mono hLv
  refine lt_of_le_of_ne (by omega) fun h2 => ?_
  have h3 : L = LinearMap.ker (h v) := Submodule.eq_of_le_of_finrank_eq hLv (by omega)
  have h4 : L ≤ Submodule.span K {v} := fun x hx => by
    obtain ⟨c, hc⟩ := hU.exists_eq_smul hv (w := x) fun y hy => hLL x hx y (h3 ▸ hy)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_singleton hv] at h5
  omega

omit hU in
/-- An element of large prime order moves an isotropic vector `v` to a vector that is not orthogonal
to `v`, by one of its powers. -/
theorem exists_pow_apply_ne_zero (hU : IsUnitaryForm h) [Finite K] [FiniteDimensional K V]
    (hdim : 3 ≤ Module.finrank K V) {v : V} (hv : v ≠ 0) {p f r : ℕ} (hq : Nat.card K = p ^ f)
    (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * (Module.finrank K V - 1) → ¬ r ∣ p ^ i - 1) {A : Γ}
    (hA : A ^ r = 1) (hA1 : A ≠ 1) : ∃ i : ℕ, h v ((A ^ i).1 v) ≠ 0 := by
  by_contra! hc
  have hAr : A.1 ^ r = 1 := congrArg Subtype.val hA
  let F : Submodule K V := LinearMap.ker (A.1.toLinearMap - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ A.1 x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  -- a subspace kept by `A` is fixed if its dimension is small
  have hfix : ∀ W : Submodule K V, (∀ x ∈ W, A.1 x ∈ W) → Module.finrank K W <
      Module.finrank K (F ⊓ W : Submodule K V) + (Module.finrank K V - 1) → W ≤ F := by
    intro W hW hlt
    by_contra h0
    obtain ⟨x, hxW, hx, hAx⟩ := OrbitCover.Squarefree.LinearEquiv.exists_apply_eq_of_lt
      hq hr hrp hri hAr (U := F ⊓ W) (fun x hx => by rwa [(hF x).1 hx.1]) hW
      (lt_of_le_of_ne inf_le_right fun h1 => h0 (h1 ▸ inf_le_left)) hlt
    exact hx ⟨(hF x).2 hAx, hxW⟩
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h v) fun h0 => by
    obtain ⟨y, hy⟩ := hU.nondeg v hv
    rw [h0] at hy; exact hy rfl
  -- the span of the images of `v`
  let L : Submodule K V := Submodule.span K (Set.range fun i : ℕ => (A ^ i).1 v)
  have hLA : ∀ x ∈ L, A.1 x ∈ L := by
    intro x hx
    have h1 : L ≤ L.comap A.1.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨i + 1, ?_⟩
      change (A ^ (i + 1)).1 v = _
      rw [pow_succ']
      rfl
    exact h1 hx
  have hvL : v ∈ L := Submodule.subset_span ⟨0, by change (A ^ 0).1 v = v; rw [pow_zero]; rfl⟩
  have hLL : ∀ x ∈ L, ∀ y ∈ L, h x y = 0 := by
    have h1 : ∀ i j : ℕ, i ≤ j → h ((A ^ i).1 v) ((A ^ j).1 v) = 0 := fun i j hij => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [pow_add]
      exact (hΓ.apply_apply (A ^ i) v ((A ^ k).1 v)).trans (hc k)
    have h2 : ∀ i j : ℕ, h ((A ^ i).1 v) ((A ^ j).1 v) = 0 := fun i j =>
      (le_total i j).elim (h1 i j) fun hij => hU.eq_zero_symm (h1 j i hij)
    refine hU.eq_zero_of_mem_span ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h2 i j
  have hLv : L ≤ LinearMap.ker (h v) := fun x hx => hLL v hvL x hx
  have hL := hU.finrank_lt_of_forall_eq_zero hdim hv hvL hLL
  have hvF : v ∈ F := hfix L hLA (by omega) hvL
  have hkerF : LinearMap.ker (h v) ≤ F := by
    refine hfix _ (fun x hx => ?_) ?_
    · have h1 := hΓ.apply_apply A v x
      rw [(hF v).1 hvF] at h1
      exact h1.trans hx
    · have h1 : 0 < Module.finrank K (F ⊓ LinearMap.ker (h v) : Submodule K V) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        exact ⟨⟨v, hvF, hLv hvL⟩, fun h0 => hv (congrArg Subtype.val h0)⟩
      omega
  have htop : (⊤ : Submodule K V) ≤ F := by
    refine hfix _ (fun _ _ => Submodule.mem_top) ?_
    have h1 := Submodule.finrank_mono hkerF
    rw [finrank_top, inf_top_eq]
    omega
  exact hA1 (Subtype.ext (LinearEquiv.ext fun x => (hF x).1 (htop Submodule.mem_top)))

omit hU hΓ in
/-- The centres of the transvections of `H`: the isotropic vectors `u` other than 0 for which `H` has
all the transvections with centre `u`. -/
def centres (h : V →ₛₗ[σ] V →ₗ[K] K) (H : Subgroup Γ) : Set V :=
  {u | u ≠ 0 ∧ h u u = 0 ∧ ∀ f, σ f = f → ∀ t : Γ, (∀ x, t.1 x = x + (f * h u x) • u) → t ∈ H}

omit hU in
/-- `H` permutes the centres of its transvections. -/
theorem apply_mem_centres {H : Subgroup Γ} {g : Γ} (hg : g ∈ H) {u : V} (hu : u ∈ centres h H) :
    g.1 u ∈ centres h H := by
  obtain ⟨hu, huu, h1⟩ := hu
  refine ⟨(LinearEquiv.map_ne_zero_iff _).2 hu, by rw [hΓ.apply_apply, huu], fun f hf t ht => ?_⟩
  have h2 := h1 f hf (g⁻¹ * t * g) fun x => by
    change g.1.symm (t.1 (g.1 x)) = _
    rw [ht, LinearEquiv.symm_apply_eq, map_add, map_smul, hΓ.apply_apply]
  have h3 := H.mul_mem (H.mul_mem hg h2) (H.inv_mem hg)
  convert h3 using 1
  group

/-- The set of the centres of the transvections of `H` is closed. -/
theorem isUnitaryClosed_centres (H : Subgroup Γ) : IsUnitaryClosed h (centres h H) where
  ne_zero := fun u hu => hu.1
  isotropic := fun u hu => hu.2.1
  smul_mem := by
    rintro u ⟨hu, huu, h1⟩ a ha
    refine ⟨smul_ne_zero ha hu, by rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, huu,
      smul_zero, smul_zero], fun f hf t ht => h1 (f * (a * σ a)) ?_ t fun x => ?_⟩
    · rw [map_mul, map_mul, hf, hU.invol, mul_comm (σ a)]
    · rw [ht, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_smul]
      congr 2
      ring
  add_mem := by
    rintro u ⟨hu, huu, h1⟩ x hx f hf
    obtain ⟨t, htΓ, ht⟩ := hΓ.transvection u huu f hf
    rw [← ht]
    exact hΓ.apply_mem_centres (h1 f hf ⟨t, htΓ⟩ ht) hx

omit hU in
/-- A subgroup that has all the transvections is the whole group. -/
theorem eq_top_of_forall_mem_centres {H : Subgroup Γ}
    (hall : ∀ x, x ≠ 0 → h x x = 0 → x ∈ centres h H) : H = ⊤ :=
  hΓ.eq_top H fun u hu huu f hf t ht => (hall u hu huu).2.2 f hf t ht

/-- **A subgroup of a unitary group with two transvections that do not commute and many elements of
one `Q v`** is the whole group. -/
theorem eq_top_of_mem_centres {H : Subgroup Γ} {v u : V} (hvS : v ∈ centres h H)
    (huS : u ∈ centres h H) (hvu : h v u ≠ 0)
    (hidx : ∀ e : K → Γ, (∀ a, e a ∈ unitaryRadical h Γ v) → ∃ a b, a ≠ b ∧ (e a)⁻¹ * e b ∈ H) :
    H = ⊤ := by
  have hSc := hΓ.isUnitaryClosed_centres hU H
  have hvv := hvS.2.1
  refine hΓ.eq_top_of_forall_mem_centres fun x hx hxx =>
    hSc.mem_of_forall hU hvS huS hvu (fun z hz hvz w hvw _ _ => ?_) hx hxx
  -- the elements of `Q v` that map `z' = z / h (v, z)` to `z' + a w + c v`
  let z' := (h v z)⁻¹ • z
  have hz' : z' ∈ centres h H := hSc.smul_mem z hz _ (inv_ne_zero hvz)
  have hvz' : h v z' = 1 := by simp [z', hvz]
  have he : ∀ a : K, ∃ g ∈ unitaryRadical h Γ v, ∃ c : K, g.1 z' = z' + a • w + c • v := by
    intro a
    obtain ⟨c, hc⟩ := hU.exists_add_smul hvv (t := z' + a • w) (by simp [hvz', hvw])
    obtain ⟨g, hgΓ, hgv, hg, hgu⟩ := hΓ.radical v z' _ hvv hz'.2.1 hc hvz'
      (by simp [hvz', hvw, hvv])
    exact ⟨⟨g, hgΓ⟩, ⟨hgv, hg⟩, c, hgu⟩
  choose e heQ c hec using he
  obtain ⟨a, b, hab, h1⟩ := hidx e heQ
  obtain ⟨d, hd⟩ := exists_inv_mul_apply (heQ a)
    (by rw [map_smul, hvw, smul_zero]) (by rw [map_smul, hvw, smul_zero]) (hec a) (hec b)
  refine ⟨h v z * (b - a), h v z * d, mul_ne_zero hvz (sub_ne_zero.2 hab.symm), ?_⟩
  have h2 := hSc.smul_mem _ (hΓ.apply_mem_centres h1 hz') _ hvz
  rw [hd, ← sub_smul] at h2
  convert h2 using 1
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hvz, one_smul]

/-- **A subgroup of a unitary group with many elements of one `Q v`** and an element of large prime
order is the whole group. -/
theorem eq_top_of_index_lt [Finite K] [FiniteDimensional K V] (hK : 4 < Nat.card K)
    (hdim : 3 ≤ Module.finrank K V) {v : V} (hv : v ≠ 0) (hvv : h v v = 0) {H M : Subgroup Γ}
    (hM : M ≤ unitaryRadical h Γ v)
    (hM2 : ∀ g ∈ unitaryRadical h Γ v, ∀ k ∈ unitaryRadical h Γ v, g ∉ M → k ∉ M → g⁻¹ * k ∈ M)
    (hMH : ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ H)
    (hidx : ∀ e : K → Γ, (∀ a, e a ∈ unitaryRadical h Γ v) → ∃ a b, a ≠ b ∧ (e a)⁻¹ * e b ∈ H)
    {p f r : ℕ} (hq : Nat.card K = p ^ f) (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * (Module.finrank K V - 1) → ¬ r ∣ p ^ i - 1) {A : Γ} (hAH : A ∈ H)
    (hA : A ^ r = 1) (hA1 : A ≠ 1) : H = ⊤ := by
  have hvS : v ∈ centres h H := ⟨hv, hvv, fun s hs t ht =>
    hΓ.transvection_mem_of_commutator hU
      (hK.trans_le (Nat.le_self_pow (by omega) _)) hv hvv hM hM2 hMH hs ht⟩
  obtain ⟨i, hi⟩ := hΓ.exists_pow_apply_ne_zero hU hdim hv hq hr hrp hri hA hA1
  exact hΓ.eq_top_of_mem_centres hU hvS (hΓ.apply_mem_centres (H.pow_mem hAH i) hvS) hi hidx

end LinearMap.IsUnitaryGroup
