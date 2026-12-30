module

public import KnownResults.GroupTheory.SpecificGroups.PSLAutomorphisms
public import MusicConjectures.Chords.BCIPSLArithmetic
public import MusicConjectures.Chords.BCIPSLDegree
public import MusicConjectures.Chords.BCIPSLOrders
public import MusicConjectures.Chords.BCIPSLTwo
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The statement on one simple group: `PSL(d, q)`

The statement `SimplePrimeOnce T n` is proved for `T = PSL(d, q)`, `d ≥ 3`, with no hypothesis
(`simplePrimeOnce_psl`). With `BCIPSLTwo.lean`, it holds for all the groups `A_r(q)` of the
classification (`simplePrimeOnce_lie_A`).

*Proof.* Let `q = p ^ f`, and let `G` be 2-transitive on `n` points, with a full cycle `c` and `T`
as normal subgroup with trivial centraliser. Suppose that `l ^ 2` divides the order of `G` for each
prime `l` of `n`.

* *Many points.* By `BCIPSLDegree.lean`, `n ≥ q ^ (d - 1)`.
* *The characteristic divides `n`* (`dvd_card_of_primitive`). By the theorem of Bang and Zsigmondy
  there is a prime `r` for which `p` has order `d f`, but for `(d, q) = (6, 2)` and `(3, 4)`; for
  `(3, 4)`, `r = 7` does. As `r ^ 2` does not divide `n`, `r` divides the order of the stabiliser of
  each point. An element of order `r` keeps no subspace, so no stabiliser contains all the
  transvections with a given axis: these form a `p`-group with no fixed point.
* *The full cycle is `x ↦ g σ(x) g⁻¹`.* If `σ` is not 1, the order of `c` is less than `q ^ (d - 1)`.
  If `σ = 1` and `p = 2`, the power `c ^ (q - 1)` is in `T`, and it is an odd permutation, while `T`
  is simple. If `σ = 1` and `p` is odd, `p` divides the order of `c`, which is again too small.
* *The full cycle involves the inverse transpose.* Then `n` is even, and `c ^ 2` comes from an
  isometry of a form, or acts on the field. The bounds of `BCIPSLOrders.lean` and the arithmetic of
  `BCIPSLArithmetic.lean` leave no `n`.

The result is a part of the list of G. A. Jones, *Primitive permutation groups containing a cycle*,
Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup Equiv.Perm

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F] [Finite F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F
local notation "PSLₙ" => Matrix.ProjectiveSpecialLinearGroup n F

/-! ### An element that keeps no subspace -/

/-- Let `r` be a prime that divides `q ^ d - 1` and no `q ^ i - 1` with `0 < i < d`. A matrix of
order `r` keeps no subspace. -/
theorem eq_bot_or_eq_top_of_pow_eq_one {r : ℕ} (hr : r.Prime)
    (h1 : r ∣ Nat.card F ^ Fintype.card n - 1)
    (h2 : ∀ i, 0 < i → i < Fintype.card n → ¬ r ∣ Nat.card F ^ i - 1) {A : SLₙ} (hA : A ^ r = 1)
    (hA1 : A ≠ 1) (W : Submodule F (n → F)) (hW : ∀ x ∈ W, A.val *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have hq : 0 < Nat.card F := Nat.card_pos
  -- the fixed vectors
  let K : Submodule F (n → F) := LinearMap.ker (A.val.mulVecLin - LinearMap.id)
  have hK : ∀ x, x ∈ K ↔ A.val *ᵥ x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have key : ∀ U : Submodule F (n → F), (∀ x ∈ U, A.val *ᵥ x ∈ U) →
      Nat.card F ^ Module.finrank F U ≡ Nat.card F ^ Module.finrank F ↥(U ⊓ K) [MOD r] := by
    intro U hU
    let f : U → U := fun x => ⟨A.val *ᵥ x.1, hU _ x.2⟩
    have hf : ∀ (m : ℕ) (x : U), (f^[m] x).1 = (A ^ m).val *ᵥ x.1 := fun m => by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ', Function.comp_apply, pow_succ',
          Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ← ih]
    have hfr : f^[r ^ 1] = id := funext fun x => Subtype.ext (by rw [hf, pow_one, hA]; simp)
    have := Fintype.ofFinite U
    have h3 := card_fixedPoints_modEq hfr
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F)] at h3
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := ↥(U ⊓ K))]
    refine h3.trans (congrArg (· % r) (Nat.card_congr ?_))
    exact
      { toFun := fun x => ⟨x.1.1, x.1.2, (hK _).2 (congrArg Subtype.val x.2)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext ((hK _).1 x.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrq : ¬ r ∣ Nat.card F := by
    intro h
    have hd : Fintype.card n ≠ 0 := fun h0 => by
      have := Fintype.card_eq_zero_iff.1 h0
      exact hA1 (Subsingleton.elim _ _)
    have h3 := Nat.dvd_sub (h.trans (dvd_pow_self _ hd)) h1
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hq)] at h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 h3)
  -- two powers of `q` that agree modulo `r`
  have hpow : ∀ a b, b ≤ a → a ≤ Fintype.card n → Nat.card F ^ a ≡ Nat.card F ^ b [MOD r] →
      a = b ∨ a = Fintype.card n ∧ b = 0 := by
    intro a b hba ha h
    by_contra! hc
    have h3 := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hq hba)).1 h.symm
    have h4 : Nat.card F ^ a - Nat.card F ^ b = Nat.card F ^ b * (Nat.card F ^ (a - b) - 1) := by
      rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hba, mul_one]
    rw [h4] at h3
    refine h2 (a - b) (by omega) ?_ ((hr.dvd_mul.1 h3).resolve_left fun h => hrq
      (hr.dvd_of_dvd_pow h))
    rcases Nat.lt_or_ge a (Fintype.card n) with h5 | h5
    · omega
    · have := hc.2 (le_antisymm ha h5)
      omega
  have hdim : Module.finrank F (n → F) = Fintype.card n := Module.finrank_fintype_fun_eq_card F
  have hKbot : K = ⊥ := by
    have h3 := key ⊤ fun _ _ => Submodule.mem_top
    rw [finrank_top, hdim, top_inf_eq] at h3
    rcases hpow _ _ (hdim ▸ Submodule.finrank_le K) le_rfl h3 with h4 | h4
    · refine absurd (Subtype.ext ?_) hA1
      have h5 : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim, h4])
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec]
      exact (hK _).1 (h5 ▸ Submodule.mem_top)
    · exact Submodule.finrank_eq_zero.1 h4.2
  have h3 := key W hW
  rw [hKbot, inf_bot_eq, finrank_bot] at h3
  rcases hpow _ _ (Nat.zero_le _) (hdim ▸ Submodule.finrank_le W) h3 with h4 | h4
  · exact .inl (Submodule.finrank_eq_zero.1 h4)
  · exact .inr (Submodule.eq_top_of_finrank_eq (by rw [hdim, h4.1]))

/-- **The characteristic divides the number of points.** Let `SL(n, F)` act transitively on more
than one point, and let `r` be a prime as above, that divides the order of each stabiliser. -/
theorem dvd_card_of_primitive (p : ℕ) [Fact p.Prime] [CharP F p] [Nonempty n] {X : Type*}
    [Finite X] [Nontrivial X] [MulAction SLₙ X] [MulAction.IsPretransitive SLₙ X] {r : ℕ}
    (hr : r.Prime) (h1 : r ∣ Nat.card F ^ Fintype.card n - 1)
    (h2 : ∀ i, 0 < i → i < Fintype.card n → ¬ r ∣ Nat.card F ^ i - 1)
    (h3 : ∀ x : X, r ∣ Nat.card (MulAction.stabilizer SLₙ x)) : p ∣ Nat.card X := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : n → F)
  have hE : IsPGroup p (axisGroup w) := by
    rintro ⟨_, v, h, rfl⟩
    exact ⟨1, Subtype.ext (by simpa using rankOne_pow h)⟩
  have h4 := hE.card_modEq_card_fixedPoints X
  have h5 : IsEmpty (MulAction.fixedPoints (axisGroup w) X) := by
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨⟨A, hA⟩, hAr⟩ := exists_prime_orderOf_dvd_card' r (h3 x)
    have hAr' : A ^ r = 1 := by
      have := pow_orderOf_eq_one (⟨A, hA⟩ : MulAction.stabilizer SLₙ x)
      rw [hAr] at this
      exact congrArg Subtype.val this
    have hA1 : A ≠ 1 := by
      rintro rfl
      have : (⟨1, hA⟩ : MulAction.stabilizer SLₙ x) = 1 := rfl
      rw [this, orderOf_one] at hAr
      exact hr.one_lt.ne hAr
    have h6 := eq_top_of_axisGroup_le hw (H := MulAction.stabilizer SLₙ x)
      (fun B hB => hx ⟨B, hB⟩) fun W hW =>
        eq_bot_or_eq_top_of_pow_eq_one hr h1 h2 hAr' hA1 W (hW A hA)
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SLₙ x y
    have h7 : g ∈ MulAction.stabilizer SLₙ x := h6 ▸ Subgroup.mem_top g
    exact hy (hg ▸ h7)
  rw [@Nat.card_of_isEmpty _ h5] at h4
  exact (Nat.modEq_zero_iff_dvd).1 h4

/-- The prime `r`, for `q = p ^ f` and `(d, q) ≠ (6, 2)`. -/
theorem exists_primitive_prime {p f d : ℕ} (hp : p.Prime) (hf : 0 < f) (hd : 3 ≤ d)
    (h : ¬ (p = 2 ∧ f = 1 ∧ d = 6)) : ∃ r : ℕ, r.Prime ∧ r ∣ (p ^ f) ^ d - 1 ∧
      (∀ i, 0 < i → i < d → ¬ r ∣ (p ^ f) ^ i - 1) ∧ ¬ r ∣ 2 ∧ ¬ r ∣ f := by
  have hfd : 3 ≤ f * d := le_trans hd (Nat.le_mul_of_pos_left d hf)
  by_cases h6 : p = 2 ∧ f * d = 6
  · obtain ⟨rfl, h6⟩ := h6
    have hf2 : f = 2 := by
      have : f ≤ 2 := by
        by_contra! hc
        have := Nat.mul_le_mul hc hd
        omega
      interval_cases f <;> omega
    subst hf2
    obtain rfl : d = 3 := by omega
    exact ⟨7, by norm_num, by norm_num, fun i h1 h2 => by interval_cases i <;> norm_num,
      by norm_num, by norm_num⟩
  obtain ⟨r, hr, hr'⟩ := (TauCeti.exists_prime_orderOf_eq_iff hp.two_le (by omega : 2 ≤ f * d)).2
    ⟨by omega, h6⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdiv : ∀ i, r ∣ p ^ i - 1 ↔ f * d ∣ i := fun i => by
    rw [← hr', orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact eq_comm
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.2 fun m hm => by rw [zero_pow hm.ne']; exact zero_ne_one] at hr'
    omega
  have hlt : f * d ≤ r - 1 := hr' ▸ Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt)
    (ZMod.orderOf_dvd_card_sub_one hp0)
  have hle : f * 3 ≤ f * d := Nat.mul_le_mul_left f hd
  refine ⟨r, hr, by rw [← pow_mul, hdiv], fun i h1 h2 h3 => ?_, fun h3 => ?_, fun h3 => ?_⟩
  · rw [← pow_mul, hdiv] at h3
    exact absurd (Nat.le_of_dvd h1 (Nat.dvd_of_mul_dvd_mul_left hf h3)) (by omega)
  · have := Nat.le_of_dvd two_pos h3; omega
  · have := Nat.le_of_dvd hf h3; omega

/-! ### The full cycle -/

/-- The power `q - 1` of a conjugation is an inner automorphism. -/
theorem exists_conjGL_pow_eq (g : GL n F) :
    ∃ h : SLₙ, conjGL g ^ (Nat.card F - 1) = MulAut.conj (h : PSLₙ) := by
  classical
  have := Fintype.ofFinite F
  have hdet : (g ^ (Nat.card F - 1)).val.det = 1 := by
    rw [Units.val_pow_eq_pow_val, det_pow, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨h, hh⟩ : ∃ h : SLₙ, Matrix.SpecialLinearGroup.toGL h = g ^ (Nat.card F - 1) :=
    ⟨⟨_, hdet⟩, Units.ext rfl⟩
  refine ⟨h, ?_⟩
  rw [← map_pow]
  ext x
  apply toPGL_injective
  rw [toPGL_conjGL, MulAut.conj_apply, map_mul, map_mul, map_inv, toPGL_mk, hh]

/-- A full cycle on an even number of points is an odd permutation. -/
theorem IsFullCycle.sign_eq {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} {c : Equiv.Perm X}
    (h : IsFullCycle N c) (h1 : 1 < N) (hN : Fintype.card X = N) :
    sign c = -(-1) ^ N := by
  have hne : ∀ x, c x ≠ x := fun x hx => by
    have := (h.free x 1).1 (by rwa [pow_one])
    have := Nat.dvd_one.1 this
    omega
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hc : c.IsCycle := ⟨Classical.arbitrary X, hne _, fun y _ => h.trans _ _⟩
  have hs : c.supportFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun x =>
    mem_supportFinset_iff.2 (hne x)
  rw [hc.sign, hs, Finset.card_univ, hN]

/-- An automorphism of `F` keeps the family of the groups `centreImage`. -/
theorem keepsCentres_mapAut (σ : F ≃+* F) : KeepsCentres (mapAut σ : MulAut PSLₙ) := by
  intro v hv
  have hv' : σ ∘ v ≠ 0 := fun h0 => hv (funext fun i => by
    have := congrFun h0 i
    exact (map_eq_zero σ).1 this)
  refine ⟨σ ∘ v, hv', Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨_, hx, rfl⟩
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hx
    refine mem_centreImage.2 ⟨σ ∘ w, ?_, ?_⟩
    · have := congrArg σ h
      rw [map_zero] at this
      rw [← this]
      simp [dotProduct, map_sum]
    · change mapAut σ ((rankOne v w h : SLₙ) : PSLₙ) = _
      rw [mapAut_mk]
      refine congrArg _ (Subtype.ext ?_)
      ext i j
      rw [coe_rankOne]
      change σ ((rankOne v w h).val i j) = _
      rw [coe_rankOne]
      simp [vecMulVec_apply, Matrix.one_apply, apply_ite σ]
  · rw [card_centreImage hv', ← card_centreImage hv]
    exact (Subgroup.card_map_of_injective (K := centreImage v)
      (f := (mapAut σ : MulAut PSLₙ).toMonoidHom) (MulEquiv.injective _)).ge

omit [Finite F] in
theorem keepsCentres_conjGL (g : GL n F) : KeepsCentres (conjGL g : MulAut PSLₙ) := by
  intro v hv
  refine ⟨g.val *ᵥ v, fun h0 => hv ?_, map_conjGL_centreImage g v⟩
  rw [← one_mulVec v, ← Units.val_one, ← inv_mul_cancel g, Units.val_mul, ← mulVec_mulVec, h0,
    mulVec_zero]

omit [Finite F] in
theorem keepsCentres_mul {φ ψ : MulAut PSLₙ} (h : KeepsCentres φ) (h' : KeepsCentres ψ) :
    KeepsCentres (φ * ψ) := by
  intro v hv
  obtain ⟨u, hu, h1⟩ := h' v hv
  obtain ⟨w, hw, h2⟩ := h u hu
  exact ⟨w, hw, by rw [← map_map_mulAut, h1, h2]⟩

omit [Finite F] in
theorem keepsCentres_pow {φ : MulAut PSLₙ} (h : KeepsCentres φ) (m : ℕ) :
    KeepsCentres (φ ^ m) := by
  induction m with
  | zero => exact fun v hv => ⟨v, hv, map_one_mulAut _⟩
  | succ m ih => rw [pow_succ]; exact keepsCentres_mul ih h

/-- An automorphism that involves the inverse transpose has an even order. -/
theorem even_of_pow_eq_one (hn : 3 ≤ Fintype.card n) {g : GL n F} {σ : F ≃+* F} {m : ℕ}
    (h : (conjGL g * dualAut * mapAut σ : MulAut PSLₙ) ^ m = 1) : Even m := by
  by_contra hm
  obtain ⟨l, rfl⟩ := Nat.not_even_iff_odd.1 hm
  set c : MulAut PSLₙ := conjGL g * dualAut * mapAut σ with hc
  have h1 : c = (c ^ 2) ^ (l + 1) := by
    rw [← pow_mul, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, pow_succ, h, one_mul]
  have h2 : KeepsCentres c := by
    rw [h1, hc, conjGL_mul_dualAut_mul_mapAut_sq]
    exact keepsCentres_pow (keepsCentres_mul (keepsCentres_conjGL _) (keepsCentres_mapAut _)) _
  have h3 : (dualAut : MulAut PSLₙ) = conjGL g⁻¹ * c * mapAut σ⁻¹ := by
    rw [hc, map_inv, map_inv]; group
  have h4 : KeepsCentres (dualAut : MulAut PSLₙ) :=
    h3 ▸ keepsCentres_mul (keepsCentres_mul (keepsCentres_conjGL _) h2) (keepsCentres_mapAut _)
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v, hv⟩ : ∃ v : n → F, v ≠ 0 := exists_ne 0
  obtain ⟨u, hu, h5⟩ := h4 v hv
  rw [map_dualAut_centreImage] at h5
  exact centreImage_ne_axisImage hn hu hv h5.symm

/-! ### Arithmetic -/

/-- If `p ^ 2` does not divide `n`, a power of `p` counts once. -/
theorem dvd_mul_of_dvd_mul_pow {p n a j : ℕ} (hp : p.Prime) (h : ¬ p * p ∣ n)
    (hn : n ∣ a * p ^ j) : n ∣ a * p := by
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    have h1 : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h2 =>
      h (Nat.mul_dvd_mul_left p h2)).symm
    rw [mul_comm p m]
    exact Nat.mul_dvd_mul_right ((h1.pow_right j).dvd_of_dvd_mul_right
      ((Nat.dvd_mul_left m p).trans hn)) p
  · have h1 : n.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn).symm
    exact ((h1.pow_right j).dvd_of_dvd_mul_right hn).mul_right p

theorem le_two_pow {e : ℕ} (he : 0 < e) : e ≤ 2 ^ (e - 1) := by
  have := Nat.lt_two_pow_self (n := e - 1)
  omega

/-- The order of the group and the number of points: a prime of `n` that divides no stabiliser. -/
theorem dvd_card_stabilizer {r s h n f : ℕ} (hr : r.Prime) (hs : s = h * n) (hrs : r ∣ s)
    (h2 : ¬ r ∣ 2) (hf : ¬ r ∣ f) (hn : ¬ r * r ∣ n) (hsq : r ∣ n → r ^ 2 ∣ 2 * s * f) :
    r ∣ h := by
  by_contra hh
  have h1 : r.Coprime h := (Nat.Prime.coprime_iff_not_dvd hr).2 hh
  have h3 : r ∣ n := h1.dvd_of_dvd_mul_left (hs ▸ hrs)
  have h4 := ((((Nat.Prime.coprime_iff_not_dvd hr).2 hf).pow_left 2).dvd_of_dvd_mul_right (hsq h3))
  have h5 := (((Nat.Prime.coprime_iff_not_dvd hr).2 h2).pow_left 2).dvd_of_dvd_mul_left h4
  rw [hs] at h5
  exact hn (pow_two r ▸ (h1.pow_left 2).dvd_of_dvd_mul_left h5)

/-! ### The two kinds of full cycle -/

section Cycle

variable {d f p N : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Finite E] [CharP E p]

/-- The full cycle does not involve the inverse transpose. -/
theorem false_of_conjGL_mul_dualAut (hd : 3 ≤ d) (hf : 0 < f) (hq : Nat.card E = p ^ f)
    (hO : OrderConditions (aut d (Nat.card E) f) N) (hlow : Nat.card E ^ (d - 1) ≤ N)
    (hpN : p ≠ 2 → p ∣ N) (g : GL (Fin d) E) (σ : E ≃+* E)
    (hord : orderOf (conjGL g * dualAut * mapAut σ) = N) : False := by
  have hp : p.Prime := Fact.out
  have hd' : 3 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Finite (E ≃+* E) := Finite.of_injective _ (DFunLike.coe_injective (F := E ≃+* E))
  have h4 := hO.four_lt
  have hq1 : 1 < Nat.card E := Finite.one_lt_card
  obtain ⟨m, hm⟩ := (even_of_pow_eq_one hd' (hord ▸ pow_orderOf_eq_one _)).two_dvd
  have hm4 : ¬ 2 * 2 ∣ m := fun h => hO.almost.1 (by
    rw [hm]; exact Nat.mul_dvd_mul_left 2 h)
  have hsq := orderOf_pow_of_dvd two_ne_zero (hord ▸ ⟨m, hm⟩ :
    2 ∣ orderOf (conjGL g * dualAut * mapAut σ))
  rw [hord, hm, Nat.mul_div_cancel_left _ two_pos, conjGL_mul_dualAut_mul_mapAut_sq] at hsq
  set B := g * GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map σ.toRingHom g) with hB
  by_cases hσ2 : σ ^ 2 = 1
  swap
  · -- the square acts on the field
    obtain ⟨k, M, hk, hM0, hM, h1⟩ := exists_pow_eq_one_of_mapAut B (σ ^ 2)
    rw [Fintype.card_fin] at hM
    have he : 2 ≤ orderOf (σ ^ 2) := by
      have := orderOf_pos (σ ^ 2)
      have := orderOf_eq_one_iff.not.2 hσ2
      omega
    have hk2 : 2 ≤ k := by
      by_contra h3
      have : k ^ orderOf (σ ^ 2) ≤ 1 := Nat.pow_le_one_iff (by omega) |>.2 (by omega)
      omega
    have hle : m ≤ orderOf (σ ^ 2) * M :=
      hsq ▸ Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one h1)
    refine arith_field (c := 2 * orderOf (σ ^ 2)) (n := N) (by omega) he hd ?_ (by omega) hM
      (by rw [hm, mul_assoc]; exact Nat.mul_le_mul_left 2 hle) (hk ▸ hlow)
    obtain he2 | he3 : orderOf (σ ^ 2) = 2 ∨ 3 ≤ orderOf (σ ^ 2) := by omega
    · have h5 : orderOf σ = 2 ^ (1 + 1) := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        refine orderOf_eq_prime_pow (by rwa [pow_one]) ?_
        rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul]
        have h6 := pow_orderOf_eq_one (σ ^ 2)
        rwa [he2] at h6
      have h6 := card_eq_card_fixedField_pow σ
      rw [hk, he2, h5, show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul] at h6
      have h7 := Nat.pow_left_injective two_ne_zero h6
      have h8 := Nat.pow_le_pow_left
        (Finite.one_lt_card (α := FixedPoints.subfield (Subgroup.zpowers σ) E)) 2
      rw [he2]
      change _ ≤ k ^ 1
      rw [pow_one, h7]
      exact h8
    · have h5 := le_two_pow (orderOf_pos (σ ^ 2))
      calc 2 * orderOf (σ ^ 2) ≤ 2 * 2 ^ (orderOf (σ ^ 2) - 1) := Nat.mul_le_mul_left 2 h5
        _ = 2 ^ orderOf (σ ^ 2) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 ^ (2 * orderOf (σ ^ 2) - 3) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ _ := Nat.pow_le_pow_left hk2 _
  rw [hσ2, map_one, mul_one] at hsq
  have hdvd : ∀ {a}, B ^ a = 1 → m ∣ a := fun {a} h => by
    rw [← hsq]; exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h, map_one])
  have hm0 : 0 < m := by omega
  have hpm : p ≠ 2 → p ∣ m := fun h2 => (hp.dvd_mul.1 (hm ▸ hpN h2)).resolve_left fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have hpp : p ≠ 2 → ¬ p * p ∣ m := fun h2 h =>
    hO.almost.2 p hp h2 (hm ▸ h.mul_left 2)
  by_cases hσ : σ = 1
  · -- an isometry of a bilinear form
    have hB' : B = g * GeneralLinearGroup.inverseTranspose g := by
      rw [hB, hσ]; exact congrArg (g * GeneralLinearGroup.inverseTranspose ·) (Units.ext rfl)
    obtain ⟨M, h, hM0, hM, hh, -, ⟨j, hj⟩, hs⟩ := exists_pow_eq_one_of_inverseTranspose p g hB'
    rw [Fintype.card_fin] at hh hs
    by_cases h2 : p = 2
    · subst h2
      have h5 := Nat.le_of_dvd (by positivity)
        (dvd_mul_of_dvd_mul_pow (a := M) (j := j + 1) hp hm4 (by
          convert hdvd hj using 1; ring))
      exact arith_bilinear_two hf hq hd hO hlow hh (by omega)
    · have h5 := Nat.le_of_dvd (Nat.mul_pos (by positivity) hp.pos)
        (dvd_mul_of_dvd_mul_pow hp (hpp h2) (hdvd hj))
      refine arith_bilinear_odd hp h2 hf hq hd hO hlow
        (hs (not_squarefree_charpoly p (hsq ▸ hpm h2))) ?_
      calc N ≤ 2 * (2 * M * p) := hm ▸ Nat.mul_le_mul_left 2 h5
        _ = 4 * p * M := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hM
  · -- an isometry of a hermitian form
    have hσ' : orderOf σ = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime hσ2 hσ
    obtain ⟨k, hk, hσk⟩ := exists_eq_pow_of_orderOf_eq_two hσ'
    obtain ⟨M, h, hM0, hM, hh, -, ⟨j, hj⟩, hs⟩ :=
      exists_pow_eq_one_of_map_inverseTranspose p hk σ hσk g hB
    rw [Fintype.card_fin] at hh hs
    have hk1 : 1 < k := by
      by_contra h3
      have : k ^ 2 ≤ 1 := Nat.pow_le_one_iff two_ne_zero |>.2 (by omega)
      omega
    have hkf : k ^ 2 = p ^ f := hk ▸ hq
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (hkf ▸ dvd_pow_self k two_ne_zero)
    rw [hk] at hO hlow
    have hs' : p ∣ m → h + 1 ≤ d := fun h5 => hs (not_squarefree_charpoly p (hsq ▸ h5))
    by_cases h2 : p = 2
    · subst h2
      refine arith_hermitian_two (h := h) ha hk1 hkf hd hO hlow ?_
      by_cases h5 : 2 ∣ m
      · have h6 := Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_mul_pow hp hm4 (hdvd hj))
        exact .inr ⟨by omega, hs' h5⟩
      · have h6 : m.Coprime 2 := ((Nat.Prime.coprime_iff_not_dvd hp).2 h5).symm
        have h7 := Nat.le_of_dvd hM0 ((h6.pow_right j).dvd_of_dvd_mul_right (hdvd hj))
        exact .inl ⟨by omega, hh⟩
    · have h5 := Nat.le_of_dvd (Nat.mul_pos hM0 hp.pos)
        (dvd_mul_of_dvd_mul_pow hp (hpp h2) (hdvd hj))
      refine arith_hermitian_odd hp h2 ha hk1 hkf hd hO hlow (hs' (hpm h2)) ?_
      calc N ≤ 2 * (M * p) := hm ▸ Nat.mul_le_mul_left 2 h5
        _ = 2 * p * M := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hM

/-- The full cycle is a conjugation, `F` has `2 ^ f` elements and `n` is even. -/
theorem false_of_conjGL_mul_mapAut (hd : 3 ≤ d) (hq : Nat.card E = p ^ f)
    (hO : OrderConditions (aut d (Nat.card E) f) N) (hlow : Nat.card E ^ (d - 1) ≤ N)
    (hpN : ¬ (p = 2 ∧ f = 1 ∧ d = 6) → p ∣ N) (g : GL (Fin d) E) (σ : E ≃+* E)
    (hord : orderOf (conjGL g * mapAut σ) = N) : σ = 1 ∧ p = 2 ∧ 2 ∣ N := by
  have hp : p.Prime := Fact.out
  have hd' : 3 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Finite (E ≃+* E) := Finite.of_injective _ (DFunLike.coe_injective (F := E ≃+* E))
  have hq1 : 1 < Nat.card E := Finite.one_lt_card
  obtain ⟨k, M, hk, hM0, hM, h1⟩ := exists_pow_eq_one_of_mapAut g σ
  rw [Fintype.card_fin] at hM
  have hle : N ≤ orderOf σ * M :=
    hord ▸ Nat.le_of_dvd (Nat.mul_pos (orderOf_pos σ) hM0) (orderOf_dvd_of_pow_eq_one h1)
  by_cases hσ : σ = 1
  swap
  · exfalso
    have he : 2 ≤ orderOf σ := by
      have := orderOf_pos σ
      have := orderOf_eq_one_iff.not.2 hσ
      omega
    have hk2 : 2 ≤ k := by
      by_contra h3
      have : k ^ orderOf σ ≤ 1 := Nat.pow_le_one_iff (by omega) |>.2 (by omega)
      omega
    refine arith_field (c := orderOf σ) (by omega) he hd ?_ (by omega) hM hle (hk ▸ hlow)
    calc orderOf σ ≤ 2 ^ (orderOf σ - 1) := le_two_pow (by omega)
      _ ≤ 2 ^ (2 * orderOf σ - 3) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hk2 _
  subst hσ
  rw [orderOf_one, pow_one] at hk
  rw [orderOf_one, one_mul] at hle
  rw [map_one, mul_one] at hord
  by_cases h62 : p = 2 ∧ f = 1 ∧ d = 6
  · obtain ⟨rfl, rfl, rfl⟩ := h62
    rw [pow_one] at hq
    rw [hq] at hO hlow
    rw [← hk, hq] at hM
    exact (arith_six_two hO hlow (by omega)).elim
  have hpN := hpN h62
  have h2 : p = 2 := by
    by_contra h2
    obtain ⟨M, hM0, hM, h1⟩ := exists_conjGL_pow_eq_one p hd' (hord ▸ hpN)
    rw [Fintype.card_fin] at hM
    have h3 := Nat.le_of_dvd (Nat.mul_pos hM0 hp.pos) (dvd_mul_of_dvd_mul_pow hp
      (hO.almost.2 p hp h2) (hord ▸ orderOf_dvd_of_pow_eq_one h1))
    have hf : f ≠ 0 := by rintro rfl; rw [pow_zero] at hq; omega
    have h4 : p ≤ Nat.card E := hq ▸ Nat.le_self_pow hf p
    have h5 : M * p < Nat.card E ^ (d - 2) * Nat.card E :=
      Nat.mul_lt_mul_of_lt_of_le hM h4 (by omega)
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega] at h5
    omega
  subst h2
  exact ⟨rfl, rfl, hpN⟩

end Cycle

/-! ### The statement -/

/-- The order of `SL(d, F)`, as in `aut`. -/
theorem two_mul_card_SL_mul {d f : ℕ} [NeZero d] {E : Type*} [Field E] [Finite E] :
    2 * Nat.card (Matrix.SpecialLinearGroup (Fin d) E) * f = aut d (Nat.card E) f := by
  have := Fintype.ofFinite E
  rw [card_SL_field, aut, Finset.prod_range, Nat.card_eq_fintype_card]

/-- **The statement on `PSL(d, F)`**, `d ≥ 3`, for each finite field `F`, with no hypothesis. -/
theorem simplePrimeOnce_psl {d : ℕ} (hd : 3 ≤ d) {F : Type} [Field F] [Finite F] {n : ℕ}
    (hn : AlmostSquarefree n) (h4 : 4 < n) :
    SimplePrimeOnce (Matrix.ProjectiveSpecialLinearGroup (Fin d) F) n := by
  intro X _ _ G S h2 ⟨c, hc, h⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hcard : Nat.card X = n := h.card_eq
  have hXnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  by_contra! hcon
  obtain ⟨-, hsq⟩ := hcon
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hd' : 3 ≤ Fintype.card (Fin d) := by rwa [Fintype.card_fin]
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hpp : p.Prime := Fact.out
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card F = p ^ f := by
    have := Fintype.ofFinite F
    obtain ⟨m, -, hm⟩ := FiniteField.card F p
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hq1 : 1 < Nat.card F := Finite.one_lt_card
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    omega
  -- the order of `G`
  obtain ⟨φ, hφ, hφS⟩ := exists_hom_mulAut S hcent e
  have : Finite (MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin d) F)) :=
    Finite.of_injective _ (DFunLike.coe_injective
      (F := MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin d) F)))
  have hG : Nat.card G ∣ 2 * Nat.card (Matrix.SpecialLinearGroup (Fin d) F) * f := by
    rw [← card_ringAut hq]
    exact ((Nat.card_congr (φ.ofInjective hφ).toEquiv) ▸ φ.range.card_subgroup_dvd_card).trans
      (card_mulAut_dvd_two_mul hd')
  have hsq' := fun r (hr : r.Prime) (hrn : r ∣ n) => (hsq r hr hrn).trans hG
  have hO : OrderConditions (aut d (Nat.card F) f) n := by
    rw [← two_mul_card_SL_mul]
    refine ⟨h4, hn, hsq', ?_⟩
    have hnn := mul_pred_dvd_card h2
    rw [hcard] at hnn
    exact hnn.trans hG
  -- a transvection, and the least number of points
  obtain ⟨v, hv⟩ : ∃ v : Fin d → F, v ≠ 0 := exists_ne 0
  have hEcard := card_centreImage hv
  rw [Fintype.card_fin] at hEcard
  have hE4 : 2 < Nat.card (centreImage v) := by
    have h5 := Nat.pow_le_pow_left (show 2 ≤ Nat.card F by omega) (d - 1)
    have h6 := Nat.pow_le_pow_right two_pos (show 2 ≤ d - 1 by omega)
    omega
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 fun h0 : centreImage v = ⊥ => by
    rw [h0, Subgroup.card_bot] at hE4
    omega
  obtain ⟨w, hw, rfl⟩ := mem_centreImage.1 hx
  let ι := (G.subtype.comp S.subtype).comp e.symm.toMonoidHom
  have hι : Function.Injective ι :=
    (Subtype.val_injective.comp Subtype.val_injective).comp e.symm.injective
  let τ : Matrix.SpecialLinearGroup (Fin d) F →* Equiv.Perm X :=
    ι.comp (QuotientGroup.mk' _)
  have hlow : Nat.card F ^ (d - 1) ≤ n := by
    have := card_pow_le_of_rankOne_ne hd' τ hv hw fun h5 =>
      hx1 (Subtype.ext (hι (h5.trans (map_one ι).symm)))
    rwa [Fintype.card_fin, hcard] at this
  -- the characteristic divides the number of points
  have hpn : ¬ (p = 2 ∧ f = 1 ∧ d = 6) → p ∣ n := by
    intro h62
    obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ := exists_primitive_prime hpp hf hd h62
    rw [← hq] at hr1 hr2
    let : MulAction (Matrix.SpecialLinearGroup (Fin d) F) X := MulAction.compHom X τ
    have hSX : MulAction.IsPretransitive S X := by
      have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive h2
      refine MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S fun h0 => ?_
      have h5 : e.symm (rankOne v w hw : Matrix.SpecialLinearGroup (Fin d) F) = 1 := by
        have := (Subgroup.eq_bot_iff_forall S).1 h0 _
          (e.symm (rankOne v w hw : Matrix.SpecialLinearGroup (Fin d) F)).2
        exact Subtype.ext this
      exact hx1 (Subtype.ext ((map_eq_one_iff _ e.symm.injective).1 h5))
    have : MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin d) F) X := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S x y
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (e s)
      refine ⟨A, ?_⟩
      change (e.symm (A : Matrix.ProjectiveSpecialLinearGroup (Fin d) F)).1.1 x = y
      rw [hA, e.symm_apply_apply]
      exact hs
    have hrs : r ∣ Nat.card (Matrix.SpecialLinearGroup (Fin d) F) := by
      have h5 : r ∣ Nat.card (GL (Fin d) F) := by
        have := Fintype.ofFinite F
        rw [card_GL_field, ← Nat.card_eq_fintype_card]
        refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin d)))
        simpa using hr1
      rw [← card_SL_mul_card_units] at h5
      refine (hr.dvd_mul.1 h5).resolve_right fun h6 => hr2 1 one_pos (by omega) ?_
      rwa [Nat.card_units, ← pow_one (Nat.card F)] at h6
    rw [← hcard]
    refine dvd_card_of_primitive p hr (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
      fun x => dvd_card_stabilizer (n := n) hr ?_ hrs hr3 hr4
        (hn.2 r hr fun h5 => hr3 (h5 ▸ dvd_rfl)) (hsq' r hr)
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive
      (G := Matrix.SpecialLinearGroup (Fin d) F) x, Subgroup.card_mul_index]
  -- the full cycle
  obtain ⟨g, σ, hgσ⟩ := exists_eq_conjGL_mul_mapAut_or hd' (φ ⟨c, hc⟩)
  have hord : orderOf (φ ⟨c, hc⟩) = n := by
    rw [orderOf_injective φ hφ, ← Subgroup.orderOf_coe]
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h.pow_eq_one)
      ((h.free (Classical.arbitrary X) _).1 (by rw [pow_orderOf_eq_one]; rfl))
  rcases hgσ with hgσ | hgσ
  swap
  · exact false_of_conjGL_mul_dualAut hd hf hq hO hlow (fun h5 => hpn fun h6 => h5 h6.1) g σ
      (hgσ ▸ hord)
  obtain ⟨rfl, rfl, h2n⟩ := false_of_conjGL_mul_mapAut hd hq hO hlow hpn g σ (hgσ ▸ hord)
  rw [map_one, mul_one] at hgσ
  -- the full cycle is an odd permutation, and an odd power of it is in the simple group
  obtain ⟨k, hk⟩ := exists_conjGL_pow_eq g
  have h5 : (⟨c, hc⟩ : G) ^ (Nat.card F - 1) = e.symm k :=
    hφ (by rw [map_pow, hgσ, hk, hφS])
  have hs1 : ∀ t, sign (ι t) = 1 := by
    have := isSimpleGroup_of_three_le_card (F := F) hd'
    rcases (sign.comp ι).normal_ker.eq_bot_or_eq_top with h6 | h6
    · exfalso
      have h7 : Function.Injective ((sign.comp ι).comp (centreImage v).subtype) :=
        ((MonoidHom.ker_eq_bot_iff _).1 h6).comp Subtype.val_injective
      have h8 := Nat.card_le_card_of_injective _ h7
      rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at h8
      omega
    · exact fun t => MonoidHom.mem_ker.1 (h6 ▸ Subgroup.mem_top t : t ∈ (sign.comp ι).ker)
  have h6 : sign (c ^ (Nat.card F - 1)) = 1 := by
    rw [← hs1 k]
    exact congrArg (fun y : G => sign y.1) h5
  rw [map_pow, h.sign_eq (by omega) (by rw [← Nat.card_eq_fintype_card, hcard]),
    (even_iff_two_dvd.2 h2n).neg_one_pow, Odd.neg_one_pow] at h6
  · exact absurd h6 (by decide)
  · rw [hq]
    exact Nat.Even.sub_odd (Nat.one_le_pow _ _ two_pos)
      (even_iff_two_dvd.2 (dvd_pow_self 2 hf.ne')) odd_one

/-- **The statement on the simple groups `A_r(q)` of the classification**, that is,
`PSL(r + 1, q)`, with no hypothesis. -/
theorem simplePrimeOnce_lie_A {n : ℕ} (hn : AlmostSquarefree n) (hnp : ¬ n.Prime) (h4 : 4 < n)
    {r : ℕ} {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.A r q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have hr : 1 ≤ r := by
    have h1 := ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
    exact ((TauCeti.LieTypeIndex.inStandardRange_iff _).1 h1).1
  obtain rfl | hr2 : r = 1 ∨ 2 ≤ r := by omega
  · exact simplePrimeOnce_lie_A_one hn hnp h4 hv
  have h := simplePrimeOnce_psl (d := r + 1) (by omega)
    (F := GaloisField (TauCeti.TypeALieIndex.ofA r q hv).val.characteristic
      (TauCeti.TypeALieIndex.ofA r q hv).val.fieldExponent) hn h4
  unfold TauCeti.ValidLieTypeIndex.Group
  rw [TauCeti.ValidLieTypeIndex.steinberg_A, TauCeti.GraphTwistedIndex.steinberg_A]
  exact h.congr (TauCeti.TypeALieIndex.projectiveSpecialLinearEquivGroup r q hv)

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type** other
than the groups `A_r(q)`, that is, `PSL(r + 1, q)`. -/
theorem bciNoteClockConjecture_of_lie_ne_A (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie hC hO hB fun n hn hp h4 i => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ r q, i = .A r q
    · obtain ⟨r, q, rfl⟩ := h
      exact simplePrimeOnce_lie_A hn hp h4 hv
    · exact hL n hn hp h4 ⟨i, hv⟩ fun r q hq => h ⟨r, q, hq⟩

end OrbitCover.Squarefree
