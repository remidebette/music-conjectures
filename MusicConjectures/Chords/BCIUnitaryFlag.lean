module

public import MusicConjectures.Chords.BCIUnitaryStabilizer

/-!
# A subgroup of a unitary group with a large part of the group of a flag

Let `Γ` be a unitary group over a finite field `K` (`LinearMap.IsUnitaryGroup`), and `v`, `v₁` two
isotropic vectors, orthogonal and independent, such that the vectors orthogonal to both are not all
orthogonal to each other. Let `P` be a group that has `Q v` and the elements of `Q v₁` that fix `v`.
Let `H` be a subgroup of `Γ` such that

* `H` has the transvections with centre `v`;
* `H` meets `P` in a subgroup of index at most `|K|`;
* no isotropic vector `m ≠ 0` is orthogonal to all its images by `H`.

Then `H = Γ` (`LinearMap.IsUnitaryGroup.eq_top_of_flag`). For the stabiliser of a vector that is not
isotropic, `H` meets `Q v` in a subgroup of index `|K|`, so `Q v` alone is not enough.

*Proof.* Let `D` be the set of the vectors `y` orthogonal to `v` for which `H` has the elements of
`Q v` that map `z` to `z + y + c v`, for `h (v, z) = 1` (`shifts`). It is a group, and has the
multiples of `v`. Suppose that `H ≠ Γ`.

* As in `BCIUnitaryStabilizer.lean`, for some `w` orthogonal to `v` no `a w`, `a ≠ 0`, is in `D`. So
  the elements of `Q v` that add the vectors `a w` represent all the classes of `P` modulo `H`:
  each vector orthogonal to `v` is the sum of an element of `D` and of some `a w`, and `P` keeps `D`.
* The elements of `D` are orthogonal to `v₁`. If not, the images of one of them by the elements of
  `Q v₁` that fix `v` give all the vectors orthogonal to `v` and `v₁`, and `D` has some `a w`.
* So `D` is the set `E` of the vectors orthogonal to `v` and `v₁`. For the centre `z` of a
  transvection of `H`, with `h (v, z) = 1`, all the isotropic vectors `z + e + c v`, `e` in `E`, are
  such centres.
* If `h (v₁, z)` has two values for these `z`, it has all of them, and all the isotropic vectors `z`
  with `h (v, z) = 1` are centres of transvections of `H`: a contradiction.
* If it has one value, some `m = v₁ + b v` is orthogonal to all the centres of the transvections of
  `H`. So are its images by `H`; they are orthogonal to `v`, to one `z` and to `E`, hence to `m`.
-/

@[expose] public section

namespace LinearMap.IsUnitaryGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)}

/-- The vectors `y` orthogonal to `v` such that `H` has an element of `Q v` that maps each `z` with
`h (v, z) = 1` to `z + y + c v` for some `c`. -/
def shifts (h : V →ₛₗ[σ] V →ₗ[K] K) (H : Subgroup Γ) (v : V) : AddSubgroup V where
  carrier := {y | h v y = 0 ∧ ∃ g ∈ unitaryRadical h Γ v, g ∈ H ∧
    ∀ z, h v z = 1 → ∃ c : K, g.1 z = z + y + c • v}
  zero_mem' := ⟨map_zero _, 1, Subgroup.one_mem _, H.one_mem, fun z _ => ⟨0, by
    change z = _
    module⟩⟩
  add_mem' := by
    rintro y y' ⟨hy, g, hgQ, hgH, hg⟩ ⟨hy', g', hgQ', hgH', hg'⟩
    refine ⟨by rw [map_add, hy, hy', add_zero], g * g', Subgroup.mul_mem _ hgQ hgQ',
      H.mul_mem hgH hgH', fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := hg z hz
    obtain ⟨c', hc'⟩ := hg' z hz
    obtain ⟨a, ha⟩ := hgQ.2 y' hy'
    refine ⟨c + c' + a, ?_⟩
    change g.1 (g'.1 z) = _
    rw [hc', map_add, map_add, map_smul, hgQ.1, hc, ha]
    module
  neg_mem' := by
    rintro y ⟨hy, g, hgQ, hgH, hg⟩
    have hgQ' := Subgroup.inv_mem _ hgQ
    refine ⟨by rw [map_neg, hy, neg_zero], g⁻¹, hgQ', H.inv_mem hgH, fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := hg z hz
    obtain ⟨a, ha⟩ := hgQ'.2 y hy
    have h1 : (g⁻¹).1 (g.1 z) = z := g.1.symm_apply_apply z
    rw [hc, map_add, map_add, map_smul, hgQ'.1, ha] at h1
    exact ⟨-(c + a), by linear_combination (norm := module) h1⟩

theorem mem_shifts {H : Subgroup Γ} {v u y : V} {g : Γ} (hg : g ∈ unitaryRadical h Γ v)
    (hgH : g ∈ H) (hvy : h v y = 0) (hvu : h v u = 1) {c : K} (hgu : g.1 u = u + y + c • v) :
    y ∈ shifts h H v := by
  refine ⟨hvy, g, hg, hgH, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hg.2 (z - u) (by rw [map_sub, hz, hvu, sub_self])
  rw [map_sub, hgu] at ha
  exact ⟨c + a, by linear_combination (norm := module) ha⟩

variable (hU : IsUnitaryForm h) (hΓ : IsUnitaryGroup h Γ)

include hU hΓ

/-- An element of `Q v` that adds `y` to `u`, up to a multiple of `v`. -/
theorem exists_mem_unitaryRadical_apply_eq {v u y : V} (hvv : h v v = 0) (huu : h u u = 0)
    (hvu : h v u = 1) (hy : h v y = 0) :
    ∃ g ∈ unitaryRadical h Γ v, ∃ c : K, g.1 u = u + y + c • v := by
  obtain ⟨c, hc⟩ := hU.exists_add_smul hvv (t := u + y) (by simp [hvu, hy])
  obtain ⟨g, hgΓ, hgv, hg, hgu⟩ := hΓ.radical v u _ hvv huu hc hvu (by simp [hvu, hy, hvv])
  exact ⟨⟨g, hgΓ⟩, ⟨hgv, hg⟩, c, hgu⟩

/-- `D` has the vectors orthogonal to `v` and `v₁` if it has one vector not orthogonal to `v₁`, and
if the elements of `Q v₁` that fix `v` keep it. -/
theorem mem_of_forall_apply_mem {D : AddSubgroup V} {v v₁ y : V} (hv₁ : h v₁ v₁ = 0)
    (hvv₁ : h v v₁ = 0)
    (hE : ∃ e e', h v e = 0 ∧ h v₁ e = 0 ∧ h v e' = 0 ∧ h v₁ e' = 0 ∧ h e' e ≠ 0)
    (hD : ∀ g ∈ unitaryRadical h Γ v₁, g.1 v = v → ∀ y ∈ D, g.1 y ∈ D) (hy : y ∈ D)
    (hy₁ : h v₁ y ≠ 0) {e : V} (hve : h v e = 0) (hv₁e : h v₁ e = 0) : e ∈ D := by
  have hv₁v := hU.eq_zero_symm hvv₁
  -- an isotropic vector `t`, with `y = k (t - b v₁)`
  set k := h v₁ y with hk
  obtain ⟨b, hb⟩ := hU.exists_add_smul hv₁ (t := k⁻¹ • y) (by
    rw [map_smul, smul_eq_mul, ← hk, inv_mul_cancel₀ hy₁]; exact one_ne_zero)
  set t := k⁻¹ • y + b • v₁ with ht
  have hvt : h v₁ t = 1 := by
    rw [ht, map_add, map_smul, map_smul, hv₁, ← hk, smul_eq_mul, inv_mul_cancel₀ hy₁, smul_zero,
      add_zero]
  have hyt : y = k • t - (k * b) • v₁ := by
    rw [ht, smul_add, smul_smul, mul_inv_cancel₀ hy₁, one_smul, smul_smul, add_sub_cancel_right]
  have hg : ∀ e, h v e = 0 → h v₁ e = 0 → ∃ g ∈ unitaryRadical h Γ v₁, g.1 v = v ∧
      ∃ c : K, g.1 t = t + e + c • v₁ := by
    intro e he he₁
    obtain ⟨g, hgQ, c, hgt⟩ := hΓ.exists_mem_unitaryRadical_apply_eq hU hv₁ hb hvt he₁
    refine ⟨g, hgQ, ?_, c, hgt⟩
    rw [hΓ.apply_of_mem_unitaryRadical hU hvt hgQ hv₁v, hgt,
      show t + e + c • v₁ - t = e + c • v₁ by abel, map_add, LinearMap.add_apply, map_smulₛₗ,
      LinearMap.smul_apply, hv₁v, hU.eq_zero_symm he, smul_zero, add_zero, zero_smul, add_zero]
  have h1 : ∀ e, h v e = 0 → h v₁ e = 0 → ∃ c : K, k • e + c • v₁ ∈ D := by
    intro e he he₁
    obtain ⟨g, hgQ, hgv, c, hgt⟩ := hg e he he₁
    have h2 := D.sub_mem (hD g hgQ hgv y hy) hy
    refine ⟨k * c, ?_⟩
    convert h2 using 1
    rw [hyt, map_sub, map_smul, map_smul, hgt, hgQ.1]
    module
  have h2 : ∀ a : K, a • v₁ ∈ D := by
    intro a
    obtain ⟨e, e', he, he₁, he', he₁', hee⟩ := hE
    obtain ⟨c, hc⟩ := h1 e he he₁
    have h0 : h e' (k • e) ≠ 0 := by rw [map_smul]; exact mul_ne_zero hy₁ hee
    obtain ⟨g, hgQ, hgv, c', hgt⟩ := hg (σ (a / h e' (k • e)) • e') (by rw [map_smul, he', smul_zero])
      (by rw [map_smul, he₁', smul_zero])
    have h3 := D.sub_mem (hD g hgQ hgv _ hc) hc
    convert h3 using 1
    have h4 : h v₁ (k • e + c • v₁) = 0 := by simp [he₁, hv₁]
    rw [hΓ.apply_of_mem_unitaryRadical hU hvt hgQ h4, hgt, add_sub_cancel_left]
    congr 1
    have h5 : h (t + σ (a / h e' (k • e)) • e' + c' • v₁ - t) (k • e + c • v₁) =
        a / h e' (k • e) * h e' (k • e) + σ c' * h v₁ (k • e + c • v₁) := by
      have h6 : h e' (k • e + c • v₁) = h e' (k • e) := by
        rw [map_add, map_smul _ c, hU.eq_zero_symm he₁', smul_zero, add_zero]
      rw [show t + σ (a / h e' (k • e)) • e' + c' • v₁ - t =
        σ (a / h e' (k • e)) • e' + c' • v₁ by abel, map_add h, LinearMap.add_apply, map_smulₛₗ h,
        map_smulₛₗ h, LinearMap.smul_apply, LinearMap.smul_apply, h6, hU.invol, smul_eq_mul,
        smul_eq_mul]
    rw [h5, h4, mul_zero, add_zero, div_mul_cancel₀ _ h0]
  obtain ⟨c, hc⟩ := h1 (k⁻¹ • e) (by rw [map_smul, hve, smul_zero])
    (by rw [map_smul, hv₁e, smul_zero])
  have h3 := D.sub_mem hc (h2 c)
  rwa [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hy₁, one_smul] at h3

/-- **A subgroup of a unitary group with a large part of the group of a flag** is the whole group. -/
theorem eq_top_of_flag {v v₁ : V} (hv₁ : h v₁ v₁ = 0) (hvv₁ : h v v₁ = 0)
    (hind : ∀ c : K, v₁ ≠ c • v)
    (hE : ∃ e e', h v e = 0 ∧ h v₁ e = 0 ∧ h v e' = 0 ∧ h v₁ e' = 0 ∧ h e' e ≠ 0)
    {H P : Subgroup Γ} (hvS : v ∈ centres h H) (hQP : unitaryRadical h Γ v ≤ P)
    (hRP : ∀ g ∈ unitaryRadical h Γ v₁, g.1 v = v → g ∈ P)
    (hPH : ∀ e : K → Γ, (∀ a, e a ∈ P) → (∀ a b, (e a)⁻¹ * e b ∈ H → a = b) →
      ∀ g ∈ P, ∃ a, (e a)⁻¹ * g ∈ H)
    (hH : ∀ m, m ≠ 0 → h m m = 0 → ∃ g ∈ H, h m (g.1 m) ≠ 0) : H = ⊤ := by
  have hSc := hΓ.isUnitaryClosed_centres hU H
  have hv := hvS.1
  have hvv := hvS.2.1
  have hv₁v := hU.eq_zero_symm hvv₁
  -- a centre `u` with `h (v, u) = 1`
  obtain ⟨u, huS, hvu⟩ : ∃ u ∈ centres h H, h v u = 1 := by
    obtain ⟨g, hg, hgv⟩ := hH v hv hvv
    exact ⟨_, hSc.smul_mem _ (hΓ.apply_mem_centres hg hvS) _ (inv_ne_zero hgv), by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgv]⟩
  have huu := huS.2.1
  by_contra htop
  -- a vector `w` with no multiple in `D`
  obtain ⟨z₀, hz₀S, hvz₀, w, hvw, hzw⟩ : ∃ z ∈ centres h H, h v z = 1 ∧ ∃ w, h v w = 0 ∧
      ∀ a c : K, a ≠ 0 → z + a • w + c • v ∉ centres h H := by
    by_contra! hc
    refine htop (hΓ.eq_top_of_forall_mem_centres fun x hx hxx =>
      hSc.mem_of_forall hU hvS huS (hvu ▸ one_ne_zero) (fun z hz hvz w hvw _ _ => ?_) hx hxx)
    obtain ⟨a, c, ha, hac⟩ := hc _ (hSc.smul_mem z hz _ (inv_ne_zero hvz))
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hvz]) w hvw
    refine ⟨h v z * a, h v z * c, mul_ne_zero hvz ha, ?_⟩
    have h1 := hSc.smul_mem _ hac _ hvz
    rwa [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hvz, one_smul] at h1
  set D := shifts h H v with hDdef
  -- the elements of `D` move the centres
  have hDS : ∀ y ∈ D, ∀ z ∈ centres h H, h v z = 1 → ∃ c : K, z + y + c • v ∈ centres h H := by
    rintro y ⟨-, g, -, hgH, hg⟩ z hz hvz
    obtain ⟨c, hc⟩ := hg z hvz
    exact ⟨c, hc ▸ hΓ.apply_mem_centres hgH hz⟩
  have hwD : ∀ a : K, a • w ∈ D → a = 0 := fun a ha => by
    by_contra h0
    obtain ⟨c, hc⟩ := hDS _ ha z₀ hz₀S hvz₀
    exact hzw a c h0 hc
  have hvD : ∀ c : K, c • v ∈ D := fun c =>
    mem_shifts (g := 1) (Subgroup.one_mem _) H.one_mem (by rw [map_smul, hvv, smul_zero]) hvu
      (c := -c) (by change u = _; module)
  -- the elements that add the multiples of `w` represent the classes
  have he : ∀ a : K, ∃ g ∈ unitaryRadical h Γ v, ∃ c : K, g.1 u = u + a • w + c • v := fun a =>
    hΓ.exists_mem_unitaryRadical_apply_eq hU hvv huu hvu (by rw [map_smul, hvw, smul_zero])
  choose e heQ c hec using he
  have hcos := hPH e (fun a => hQP (heQ a)) fun a b hab => by
    obtain ⟨d, hd⟩ := exists_inv_mul_apply (heQ a)
      (by rw [map_smul, hvw, smul_zero]) (by rw [map_smul, hvw, smul_zero]) (hec a) (hec b)
    rw [← sub_smul] at hd
    exact (sub_eq_zero.1 (hwD _ (mem_shifts (Subgroup.mul_mem _ (Subgroup.inv_mem _ (heQ a))
      (heQ b)) hab (by rw [map_smul, hvw, smul_zero]) hvu hd))).symm
  have hD1 : ∀ y, h v y = 0 → ∃ a : K, y - a • w ∈ D := by
    intro y hy
    obtain ⟨g, hgQ, c', hgu⟩ := hΓ.exists_mem_unitaryRadical_apply_eq hU hvv huu hvu hy
    obtain ⟨a, ha⟩ := hcos g (hQP hgQ)
    obtain ⟨d, hd⟩ := exists_inv_mul_apply (heQ a) (by rw [map_smul, hvw, smul_zero]) hy (hec a) hgu
    exact ⟨a, mem_shifts (Subgroup.mul_mem _ (Subgroup.inv_mem _ (heQ a)) hgQ) ha
      (by rw [map_sub, map_smul, hvw, hy, smul_zero, sub_zero]) hvu hd⟩
  have hD2 : ∀ g ∈ unitaryRadical h Γ v₁, g.1 v = v → ∀ y ∈ D, g.1 y ∈ D := by
    rintro g hg hgv y ⟨hy, k, hkQ, hkH, hk⟩
    obtain ⟨a, ha⟩ := hcos g⁻¹ (P.inv_mem (hRP g hg hgv))
    -- `l = g (e a)` is in `H` and fixes `v`
    have hl : g * e a ∈ H := by
      have h1 := H.inv_mem ha
      rwa [mul_inv_rev, inv_inv, inv_inv] at h1
    have hlv : (g * e a).1 v = v := by
      change g.1 ((e a).1 v) = v
      rw [(heQ a).1, hgv]
    have hlv' : (g * e a)⁻¹.1 v = v := by
      change (g * e a).1.symm v = v
      rw [LinearEquiv.symm_apply_eq, hlv]
    obtain ⟨b, hb⟩ := (heQ a).2 y hy
    have hly : (g * e a).1 y = g.1 y + b • v := by
      change g.1 ((e a).1 y) = _
      rw [hb, map_add, map_smul, hgv]
    obtain ⟨c', hc'⟩ := hk ((g * e a)⁻¹.1 u) (by
      conv_lhs => rw [← hlv']
      rw [hΓ.apply_apply, hvu])
    have h1 := mem_shifts (H := H) (y := g.1 y + b • v) (c := c')
      (hΓ.conj_mem_unitaryRadical one_ne_zero (w := v) (by rw [hlv, one_smul]) hkQ)
      (H.mul_mem (H.mul_mem hl hkH) (H.inv_mem hl)) (by
        rw [← hly]
        conv_lhs => rw [← hlv]
        rw [hΓ.apply_apply, hy]) hvu (by
        change (g * e a).1 (k.1 ((g * e a)⁻¹.1 u)) = _
        rw [hc', map_add, map_add, map_smul, hlv, hly]
        congr 2
        exact (g * e a).1.apply_symm_apply u)
    have h2 := D.sub_mem h1 (hvD b)
    rwa [add_sub_cancel_right] at h2
  -- `D` is orthogonal to `v₁`
  have hD3 : ∀ y ∈ D, h v₁ y = 0 := by
    intro y hy
    by_contra hy₁
    have h1 : ∀ e, h v e = 0 → h v₁ e = 0 → e ∈ D := fun e he he₁ =>
      hΓ.mem_of_forall_apply_mem hU hv₁ hvv₁ hE hD2 hy hy₁ he he₁
    by_cases hw₁ : h v₁ w = 0
    · exact one_ne_zero (hwD 1 (by rw [one_smul]; exact h1 w hvw hw₁))
    · have h2 := h1 (y - (h v₁ y / h v₁ w) • w) (by rw [map_sub, map_smul, hvw, hy.1]; simp)
        (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₁, sub_self])
      have h3 := D.sub_mem hy h2
      rw [sub_sub_cancel] at h3
      exact div_ne_zero hy₁ hw₁ (hwD _ h3)
  have hD4 : ∀ e, h v e = 0 → h v₁ e = 0 → e ∈ D := by
    intro y hy hy₁
    obtain ⟨a, ha⟩ := hD1 y hy
    have h1 := hD3 _ ha
    rw [map_sub, map_smul, hy₁, zero_sub, neg_eq_zero, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rwa [h1, zero_smul, sub_zero] at ha
    · exfalso
      obtain ⟨c, hc⟩ := hU.exists_eq_smul hv (w := v₁) fun y hy => by
        obtain ⟨a, ha⟩ := hD1 y hy
        have h2 := hD3 _ ha
        rwa [map_sub, map_smul, h1, smul_zero, sub_zero] at h2
      exact hind c hc
  -- the centres with the same value of `h v₁`
  have hcl : ∀ z ∈ centres h H, h v z = 1 → ∀ x, h x x = 0 → h v x = 1 → h v₁ x = h v₁ z →
      x ∈ centres h H := by
    intro z hz hvz x hxx hvx hx
    obtain ⟨c, hc⟩ := hDS _ (hD4 (x - z) (by rw [map_sub, hvx, hvz, sub_self])
      (by rw [map_sub, hx, sub_self])) z hz hvz
    rw [add_sub_cancel] at hc
    refine hSc.mem_of_eq_add hU hc hvS (hU.ne_zero_symm ?_) (a := 1) (b := -c) (by module) ?_ hxx
    · rw [map_add, map_smul, hvv, hvx]; simp
    · rintro rfl
      simp at hvx
  -- not all the isotropic vectors are centres
  have hnall : ¬ ∀ x, h x x = 0 → h v x = 1 → x ∈ centres h H := by
    intro hall
    obtain ⟨c, hc⟩ := hU.exists_add_smul hvv (t := z₀ + (1 : K) • w) (by simp [hvz₀, hvw])
    exact hzw 1 c one_ne_zero (hall _ hc (by simp [hvz₀, hvw, hvv]))
  have hval : ∀ z ∈ centres h H, h v z = 1 → h v₁ z = h v₁ u := by
    intro z₁ hz₁ hvz₁
    by_contra hne
    refine hnall fun x hxx hvx => ?_
    have hne' : h v₁ z₁ - h v₁ u ≠ 0 := sub_ne_zero.2 hne
    set P' := (h v₁ x - h v₁ u) / (h v₁ z₁ - h v₁ u) with hP'
    have hPx : h v₁ x = P' * h v₁ z₁ + (1 - P') * h v₁ u := by
      rw [hP']; field_simp; ring
    by_cases hP0 : P' = 0
    · exact hcl u huS hvu x hxx hvx (by rw [hPx, hP0]; ring)
    by_cases hP1 : 1 - P' = 0
    · exact hcl z₁ hz₁ hvz₁ x hxx hvx (by rw [hPx, hP1, ← sub_eq_zero.1 hP1]; ring)
    have hz₁v : h z₁ v = -1 := by rw [hU.skew v z₁, hvz₁, map_one]
    -- the isotropic vector `m`, orthogonal to `u`
    let m := v₁ + (-σ (h v₁ u)) • v
    have hmu : h m u = 0 := by
      simp only [m, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, hvu, map_neg,
        hU.invol, smul_eq_mul, mul_one, add_neg_cancel]
    have hmm : h m m = 0 := by simp [m, hv₁, hvv, hvv₁, hv₁v]
    have hvm : h v m = 0 := by simp [m, hvv, hvv₁]
    have hv₁m : h v₁ m = 0 := by simp [m, hv₁, hv₁v]
    have hz₁m : h z₁ m ≠ 0 := by
      have h1 : h z₁ m = -σ (h v₁ z₁ - h v₁ u) := by
        simp only [m, map_add, map_smul, hz₁v, hU.skew v₁ z₁, smul_eq_mul, map_sub]
        ring
      rw [h1]
      exact neg_ne_zero.2 ((map_ne_zero σ).2 hne')
    have hσP : σ P' ≠ 0 := (map_ne_zero σ).2 hP0
    let k := ((σ P' * (1 - P'))⁻¹ - h z₁ u) / h z₁ m
    let y := u + k • m
    have hyS : y ∈ centres h H := hcl u huS hvu y (by
        simp [y, huu, hmu, hU.eq_zero_symm hmu, hmm]) (by simp [y, hvu, hvm]) (by simp [y, hv₁m])
    have hz₁y : h z₁ y = (σ P' * (1 - P'))⁻¹ := by
      simp only [y, k, map_add, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hz₁m]
      ring
    have hvy : h v y = 1 := by simp [y, hvu, hvm]
    have hv₁y : h v₁ y = h v₁ u := by simp [y, hv₁m]
    have hσ1 : σ (1 - P') ≠ 0 := (map_ne_zero σ).2 hP1
    have hq : P' • z₁ + (1 - P') • y ∈ centres h H := by
      refine hSc.mem_of_eq_add hU hz₁ hyS ?_ rfl ?_ ?_
      · rw [hz₁y]; exact inv_ne_zero (mul_ne_zero hσP hP1)
      · intro h0
        have h1 := congrArg (h v) h0
        simp [hvz₁, hvy] at h1
      · simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, hz₁.2.1, hyS.2.1, hU.skew z₁ y, hz₁y, map_inv₀, map_mul, hU.invol]
        field_simp
        ring
    refine hcl _ hq (by simp [hvz₁, hvy]) x hxx hvx ?_
    rw [hPx, map_add, map_smul, map_smul, hv₁y, smul_eq_mul, smul_eq_mul]
  -- the vector `m`, orthogonal to all the centres
  let m := v₁ + (-σ (h v₁ u)) • v
  have hmz : ∀ z, h m z = h v₁ z - h v₁ u * h v z := fun z => by
    simp only [m, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, map_neg,
      hU.invol, smul_eq_mul]
    ring
  have hm1 : ∀ z ∈ centres h H, h v z = 1 → h m z = 0 := fun z hz hvz => by
    rw [hmz, hval z hz hvz, hvz, mul_one, sub_self]
  have hmS : ∀ z ∈ centres h H, h m z = 0 := by
    intro z hz
    by_cases hvz : h v z = 0
    swap
    · have h1 := hm1 _ (hSc.smul_mem z hz _ (inv_ne_zero hvz))
        (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hvz])
      rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hvz)
    by_contra h0
    have hv₁z : h v₁ z ≠ 0 := by rwa [hmz, hvz, mul_zero, sub_zero] at h0
    obtain ⟨z₁, hz₁, hvz₁, hzz₁⟩ : ∃ z₁ ∈ centres h H, h v z₁ = 1 ∧ h z z₁ ≠ 0 := by
      by_cases hzu : h z u = 0
      swap
      · exact ⟨u, huS, hvu, hzu⟩
      obtain ⟨c, hc⟩ := hU.exists_add_smul hvv (t := u + v₁) (by simp [hvu, hvv₁])
      have h1 : h v (u + v₁ + c • v) = 1 := by simp [hvu, hvv₁, hvv]
      exact ⟨_, hcl u huS hvu _ hc h1 (by simp [hv₁, hv₁v]), h1, by
        simpa [hzu, hU.eq_zero_symm hvz] using hU.ne_zero_symm hv₁z⟩
    have h1 := hm1 _ (hSc.add_mem z hz z₁ hz₁ 1 (map_one σ)) (by simp [hvz₁, hvz])
    rw [map_add, map_smul, hm1 z₁ hz₁ hvz₁, zero_add, one_mul, smul_eq_mul] at h1
    exact (mul_ne_zero hzz₁ h0) h1
  obtain ⟨g, hg, hgm⟩ := hH m (fun h0 => hind (σ (h v₁ u)) (by
    have h1 : v₁ + (-σ (h v₁ u)) • v = 0 := h0
    linear_combination (norm := module) h1)) (by simp [m, hv₁, hvv, hvv₁, hv₁v])
  have hgS : ∀ z ∈ centres h H, h (g.1 m) z = 0 := fun z hz => by
    have h1 := hmS _ (hΓ.apply_mem_centres (H.inv_mem hg) hz)
    rw [← hΓ.apply_apply g] at h1
    rwa [show g.1 ((g⁻¹).1 z) = z from g.1.apply_symm_apply z] at h1
  refine hgm (hU.eq_zero_symm ?_)
  obtain ⟨c, hc⟩ := hDS _ (hD4 m (by simp [m, hvv, hvv₁]) (by simp [m, hv₁, hv₁v])) u huS hvu
  have h1 := hgS _ hc
  rwa [map_add, map_add, map_smul, hgS u huS, hgS v hvS, smul_zero, add_zero, zero_add] at h1

end LinearMap.IsUnitaryGroup
