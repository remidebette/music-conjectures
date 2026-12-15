module

public import MusicConjectures.Chords.SandpileNoteCount
public import MusicConjectures.Chords.SandpileTriadThreeAdic

/-!
# Theorem H for the triads: the counts on `3^a` notes

The triad graph of the offsets `0, t, t'` (`t ≡ 1`, `t' ≡ 2 (mod 3)`) on the note clock of `3^a`
notes has a sandpile group whose 3-part is `(a + 1, a, a)`
(`notes/problems/sandpile-conjecture-h.md`, Step 4), stated through the counts that
`Sandpile.oneFactorTripled_of_card_torsionBy` asks for.

The proof follows `SandpileNoteCount`, with pairs of polynomials in place of polynomials: the
Laplacian of the triad graph is a `2 × 2` block of circulants, its cokernel is `ℤ[z]²` modulo
four relations, and modulo `N = 3^j` it meets the 3-adic cokernel of
`Sandpile.triadThreeAdicEquiv`.
-/

@[expose] public section

open Polynomial AddCommGroup
open scoped Matrix

namespace Sandpile

/-! ### Counting modulo `N` through a quotient -/

section Index

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- For `π : M → G` onto, `N G` has the index of `ker π + N M` in `M`. -/
theorem index_nsmulSubgroup_eq_sup (π : M →+ G) (hπ : Function.Surjective π) (N : ℕ) :
    (nsmulSubgroup G N).index = (π.ker ⊔ nsmulSubgroup M N).index := by
  have : (nsmulSubgroup G N).comap π = π.ker ⊔ nsmulSubgroup M N := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_nsmulSubgroup_iff, AddSubgroup.mem_sup,
      AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := hπ y
      exact ⟨x - N • y, by rw [map_sub, map_nsmul, hy, sub_self], N • y, ⟨y, rfl⟩,
        sub_add_cancel x _⟩
    · rintro ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨π y, by rw [map_add, ha, zero_add, map_nsmul]⟩
  rw [← this, AddSubgroup.index_comap_of_surjective _ hπ]

/-- For `Φ : M → M'` onto with kernel `N M`, `K + N M` has in `M` the index of `Φ K` in `M'`. -/
theorem index_sup_nsmulSubgroup_eq_map {M' : Type*} [AddCommGroup M'] (Φ : M →+ M')
    (hΦ : Function.Surjective Φ) (N : ℕ) (hker : Φ.ker = nsmulSubgroup M N)
    (K : AddSubgroup M) : (K ⊔ nsmulSubgroup M N).index = (K.map Φ).index := by
  rw [← hker, ← AddSubgroup.comap_map_eq, AddSubgroup.index_comap_of_surjective _ hΦ]

end Index

/-! ### Spans along a ring map -/

section Span

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The image of a span along a map `Φ` with `Φ (c • x) = σ c • Φ x`, `σ` onto, is the span of
the image. -/
theorem map_span_toAddSubgroup {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module B M'] (σ : A →+* B) (hσ : Function.Surjective σ) (Φ : M →+ M')
    (hΦ : ∀ (c : A) (x : M), Φ (c • x) = σ c • Φ x) (s : Set M) :
    (Submodule.span A s).toAddSubgroup.map Φ = (Submodule.span B (Φ '' s)).toAddSubgroup := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup] at hx
    rw [Submodule.mem_toAddSubgroup]
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [hΦ]; exact Submodule.smul_mem _ _ hx
  · let S : Submodule B M' :=
      { carrier := (Submodule.span A s).toAddSubgroup.map Φ
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := by
          rintro d _ ⟨x, hx, rfl⟩
          obtain ⟨c, rfl⟩ := hσ d
          exact ⟨c • x, Submodule.smul_mem _ c hx, hΦ c x⟩ }
    have : Submodule.span B (Φ '' s) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, Submodule.subset_span hx, rfl⟩
    intro y hy
    exact this hy

/-- `φ` on both coordinates of a pair of polynomials. -/
noncomputable def pairMap (φ : A →+* B) : A[X] × A[X] →+ B[X] × B[X] :=
  (mapRingHom φ).toAddMonoidHom.prodMap (mapRingHom φ).toAddMonoidHom

theorem pairMap_apply (φ : A →+* B) (f : A[X] × A[X]) :
    pairMap φ f = (f.1.map φ, f.2.map φ) := rfl

theorem pairMap_smul (φ : A →+* B) (c : A[X]) (f : A[X] × A[X]) :
    pairMap φ (c • f) = mapRingHom φ c • pairMap φ f := by
  simp [pairMap_apply, Polynomial.map_mul]

theorem pairMap_surjective (φ : A →+* B) (hφ : Function.Surjective φ) :
    Function.Surjective (pairMap φ) := by
  rintro ⟨x, y⟩
  obtain ⟨f, rfl⟩ := map_surjective φ hφ x
  obtain ⟨g, rfl⟩ := map_surjective φ hφ y
  exact ⟨(f, g), rfl⟩

theorem pairMap_ker (φ : A →+* B) (N : ℕ) (hφ : RingHom.ker φ = Ideal.span {(N : A)}) :
    (pairMap φ).ker = nsmulSubgroup (A[X] × A[X]) N := by
  have h1 (f : A[X]) : f.map φ = 0 ↔ ∃ g : A[X], N • g = f := by
    rw [← coe_mapRingHom, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, hφ, Ideal.map_span,
      Set.image_singleton, map_natCast, Ideal.mem_span_singleton']
    simp only [nsmul_eq_mul, mul_comm]
  ext ⟨f, g⟩
  simp only [AddMonoidHom.mem_ker, pairMap_apply, Prod.mk_eq_zero, h1, mem_nsmulSubgroup_iff,
    Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- **Reduction modulo `N` for pairs**: for `φ : A → B` onto with kernel `(N)`, the quotient of
`A[X]²` by a span `S` has `N`-index the index in `B[X]²` of the span of the reduced
generators. -/
theorem index_nsmulSubgroup_quotient_span (φ : A →+* B) (hs : Function.Surjective φ) (N : ℕ)
    (hφ : RingHom.ker φ = Ideal.span {(N : A)}) (s : Set (A[X] × A[X])) :
    (nsmulSubgroup ((A[X] × A[X]) ⧸ (Submodule.span A[X] s).toAddSubgroup) N).index =
      (Submodule.span B[X] (pairMap φ '' s)).toAddSubgroup.index := by
  rw [index_nsmulSubgroup_eq_sup (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _),
    QuotientAddGroup.ker_mk', index_sup_nsmulSubgroup_eq_map (pairMap φ)
      (pairMap_surjective φ hs) N (pairMap_ker φ N hφ),
    map_span_toAddSubgroup (mapRingHom φ) (map_surjective φ hs) _ (pairMap_smul φ)]

end Span

/-! ### Blocks of circulants -/

section Blocks

theorem mem_span_four {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {g₁ g₂ g₃ g₄ x : M} :
    x ∈ Submodule.span R {g₁, g₂, g₃, g₄} ↔
      ∃ a b c d : R, x = a • g₁ + b • g₂ + c • g₃ + d • g₄ := by
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, b, c, d, by abel⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, by abel⟩

variable {n : ℕ} [NeZero n]

/-- The relations of a `2 × 2` block of circulants with symbols `P_A, P_B, P_C, P_D`. -/
noncomputable def blockSpan (n : ℕ) (PA PB PC PD : ℤ[X]) : Submodule ℤ[X] (ℤ[X] × ℤ[X]) :=
  Submodule.span ℤ[X] {(X ^ n - 1, 0), (0, X ^ n - 1), (PA, PC), (PB, PD)}

theorem sub_mem_cycIdeal_of_isCircSymbol {M : Matrix (ZMod n) (ZMod n) ℤ} {P : ℤ[X]}
    (h : IsCircSymbol M P) (v : ZMod n → ℤ) :
    ∃ g, toPoly n (M *ᵥ v) = P * toPoly n v + (X ^ n - 1) * g := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h v))
  exact ⟨g, by linear_combination hg⟩

/-- **The cokernel of a block of circulants**:
`ℤ^(Z/n ⊕ Z/n) / M ≅ ℤ[y]² / (yⁿ − 1, (P_A, P_C), (P_B, P_D))`. -/
noncomputable def intCokernelEquivOfBlocks {A B C D : Matrix (ZMod n) (ZMod n) ℤ}
    {PA PB PC PD : ℤ[X]} (hA : IsCircSymbol A PA) (hB : IsCircSymbol B PB)
    (hC : IsCircSymbol C PC) (hD : IsCircSymbol D PD) :
    Matrix.intCokernel (Matrix.fromBlocks A B C D) ≃+
      (ℤ[X] × ℤ[X]) ⧸ (blockSpan n PA PB PC PD).toAddSubgroup := by
  let S := (blockSpan n PA PB PC PD).toAddSubgroup
  let tp : (ZMod n ⊕ ZMod n → ℤ) →+ ℤ[X] × ℤ[X] :=
    ((toPoly n).comp (AddMonoidHom.pi fun a => Pi.evalAddMonoidHom _ (Sum.inl a))).prod
      ((toPoly n).comp (AddMonoidHom.pi fun a => Pi.evalAddMonoidHom _ (Sum.inr a)))
  have htp (v) : tp v = (toPoly n (v ∘ Sum.inl), toPoly n (v ∘ Sum.inr)) := rfl
  let ψ : (ZMod n ⊕ ZMod n → ℤ) →ₗ[ℤ] (ℤ[X] × ℤ[X]) ⧸ S :=
    ((QuotientAddGroup.mk' S).comp tp).toIntLinearMap
  have hψ (v) : ψ v = QuotientAddGroup.mk (tp v) := rfl
  have hcyc1 (g : ℤ[X]) : ((X ^ n - 1) * g, (0 : ℤ[X])) ∈ blockSpan n PA PB PC PD :=
    mem_span_four.mpr ⟨g, 0, 0, 0, by simp [Prod.smul_mk, mul_comm]⟩
  have hcyc2 (g : ℤ[X]) : ((0 : ℤ[X]), (X ^ n - 1) * g) ∈ blockSpan n PA PB PC PD :=
    mem_span_four.mpr ⟨0, g, 0, 0, by simp [Prod.smul_mk, mul_comm]⟩
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨⟨f, g⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨u, hu⟩ := exists_toPoly_sub_mem (n := n) f
    obtain ⟨w, hw⟩ := exists_toPoly_sub_mem (n := n) g
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hw
    refine ⟨Sum.elim u w, ?_⟩
    rw [hψ, QuotientAddGroup.eq, Submodule.mem_toAddSubgroup, htp]
    have : -(toPoly n (Sum.elim u w ∘ Sum.inl), toPoly n (Sum.elim u w ∘ Sum.inr)) + (f, g) =
        ((X ^ n - 1) * a, 0) + (0, (X ^ n - 1) * b) := by
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.neg_mk, Prod.mk_add_mk, add_zero,
        zero_add, Prod.mk.injEq]
      exact ⟨by linear_combination -ha, by linear_combination -hb⟩
    rw [this]
    exact add_mem (hcyc1 a) (hcyc2 b)
  have hker : LinearMap.ker ψ = LinearMap.range (Matrix.fromBlocks A B C D).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, hψ, QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup,
      LinearMap.mem_range, htp, blockSpan, mem_span_four]
    constructor
    · rintro ⟨a, b, c, d, hv⟩
      obtain ⟨u, hu⟩ := exists_toPoly_sub_mem (n := n) c
      obtain ⟨w, hw⟩ := exists_toPoly_sub_mem (n := n) d
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hu
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hw
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
        Prod.mk.injEq] at hv
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨Sum.elim u w, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
      obtain ⟨gA, hgA⟩ := sub_mem_cycIdeal_of_isCircSymbol hA u
      obtain ⟨gB, hgB⟩ := sub_mem_cycIdeal_of_isCircSymbol hB w
      obtain ⟨gC, hgC⟩ := sub_mem_cycIdeal_of_isCircSymbol hC u
      obtain ⟨gD, hgD⟩ := sub_mem_cycIdeal_of_isCircSymbol hD w
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      funext x
      rcases x with x | x
      · rw [Sum.elim_inl]
        have h0 := eq_zero_of_toPoly_mem (n := n) (A *ᵥ u + B *ᵥ w - v ∘ Sum.inl) (by
          rw [map_sub, map_add, hgA, hgB, hv1]
          exact Ideal.mem_span_singleton'.mpr ⟨gA + gB - a - PA * p - PB * q, by
            linear_combination -PA * hp - PB * hq⟩)
        exact congrFun (sub_eq_zero.mp h0) x
      · rw [Sum.elim_inr]
        have h0 := eq_zero_of_toPoly_mem (n := n) (C *ᵥ u + D *ᵥ w - v ∘ Sum.inr) (by
          rw [map_sub, map_add, hgC, hgD, hv2]
          exact Ideal.mem_span_singleton'.mpr ⟨gC + gD - b - PC * p - PD * q, by
            linear_combination -PC * hp - PD * hq⟩)
        exact congrFun (sub_eq_zero.mp h0) x
    · rintro ⟨u, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
      obtain ⟨gA, hgA⟩ := sub_mem_cycIdeal_of_isCircSymbol hA (u ∘ Sum.inl)
      obtain ⟨gB, hgB⟩ := sub_mem_cycIdeal_of_isCircSymbol hB (u ∘ Sum.inr)
      obtain ⟨gC, hgC⟩ := sub_mem_cycIdeal_of_isCircSymbol hC (u ∘ Sum.inl)
      obtain ⟨gD, hgD⟩ := sub_mem_cycIdeal_of_isCircSymbol hD (u ∘ Sum.inr)
      refine ⟨gA + gB, gC + gD, toPoly n (u ∘ Sum.inl), toPoly n (u ∘ Sum.inr), ?_⟩
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, map_add, hgA, hgB, hgC, hgD,
        Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq]
      constructor <;> ring
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hsurj)).toAddEquiv

end Blocks

/-! ### The triad graph in the variable `z = y − 1` -/

section Triad

/-- Two pairs of generators that agree up to units modulo `a` give the same span with
`(a, 0), (0, a)`. -/
theorem span_quad_eq {R : Type*} [CommRing R] {a p₁ p₂ p₁' p₂' q₁ q₂ q₁' q₂' u u' v v' : R}
    (hp₁ : Ideal.Quotient.mk (Ideal.span {a}) p₁' = Ideal.Quotient.mk _ (u * p₁))
    (hp₂ : Ideal.Quotient.mk (Ideal.span {a}) p₂' = Ideal.Quotient.mk _ (u * p₂))
    (hu : Ideal.Quotient.mk (Ideal.span {a}) (u' * u) = 1)
    (hq₁ : Ideal.Quotient.mk (Ideal.span {a}) q₁' = Ideal.Quotient.mk _ (v * q₁))
    (hq₂ : Ideal.Quotient.mk (Ideal.span {a}) q₂' = Ideal.Quotient.mk _ (v * q₂))
    (hv : Ideal.Quotient.mk (Ideal.span {a}) (v' * v) = 1) :
    Submodule.span R {(a, 0), (0, a), (p₁, p₂), (q₁, q₂)} =
      Submodule.span R {(a, 0), (0, a), (p₁', p₂'), (q₁', q₂')} := by
  have back {x y w w' : R} (h : Ideal.Quotient.mk (Ideal.span {a}) x = Ideal.Quotient.mk _ (w * y))
      (hw : Ideal.Quotient.mk (Ideal.span {a}) (w' * w) = 1) :
      Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk _ (w' * x) := by
    rw [map_mul, h, map_mul, ← mul_assoc, ← map_mul, hw, one_mul]
  have key {S : Set (R × R)} {x₁ x₂ y₁ y₂ w : R}
      (h₁ : Ideal.Quotient.mk (Ideal.span {a}) x₁ = Ideal.Quotient.mk _ (w * y₁))
      (h₂ : Ideal.Quotient.mk (Ideal.span {a}) x₂ = Ideal.Quotient.mk _ (w * y₂))
      (hS : {(a, 0), (0, a), (y₁, y₂)} ⊆ S) : (x₁, x₂) ∈ Submodule.span R S := by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h₁)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h₂)
    have : (x₁, x₂) = g • (a, (0 : R)) + k • ((0 : R), a) + w • (y₁, y₂) := by
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
        Prod.mk.injEq]
      exact ⟨by linear_combination -hg, by linear_combination -hk⟩
    rw [this]
    refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    <;> apply hS <;> simp
  have hsub {x y z w : R × R} :
      ({x, y, z} : Set (R × R)) ⊆ {x, y, z, w} ∧ ({x, y, w} : Set (R × R)) ⊆ {x, y, z, w} := by
    constructor <;> intro e he <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢ <;>
      tauto
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl | rfl | rfl)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact key (back hp₁ hu) (back hp₂ hu) hsub.1
  · exact key (back hq₁ hv) (back hq₂ hv) hsub.2
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact key hp₁ hp₂ hsub.1
  · exact key hq₁ hq₂ hsub.2

variable {n : ℕ} [NeZero n]

theorem isCircSymbol_three : IsCircSymbol ((3 : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)) 3 := by
  have h := (isCircSymbol_one (n := n)).nsmul 3
  rw [show ((3 : ℕ) • (1 : ℤ[X])) = 3 by norm_num,
    show ((3 : ℕ) • (1 : Matrix (ZMod n) (ZMod n) ℤ)) = (3 : ℤ) • 1 by
      rw [← natCast_zsmul]; rfl] at h
  exact h

/-- The relations of the triad graph in the variable `z`: `z w` on each coordinate, the column
`(3, −b)` and the column `(−b*, 3 y^s)` (the second column of the Laplacian times `y^s`). -/
noncomputable def triadSpanZ (n t t' : ℕ) : Submodule ℤ[X] (ℤ[X] × ℤ[X]) :=
  Submodule.span ℤ[X] {(X * geomZ n, 0), (0, X * geomZ n),
    (3, -(1 + (X + 1) ^ t + (X + 1) ^ t')),
    (-((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')), 3 * (X + 1) ^ (t + t'))}

/-- **The triad graph in the variable `z = y − 1`**: the cokernel of the triads' Laplacian on
`n` notes is `ℤ[z]²` modulo `triadSpanZ`. -/
noncomputable def intCokernelLapTriadEquiv (t t' : ℕ) :
    Matrix.intCokernel (lapTriad (3 : ℤ) (biadj ![0, (t : ZMod n), (t' : ZMod n)])) ≃+
      (ℤ[X] × ℤ[X]) ⧸ (triadSpanZ n t t').toAddSubgroup := by
  set c : Fin 3 → ZMod n := ![0, (t : ZMod n), (t' : ZMod n)]
  have e1 := intCokernelEquivOfBlocks (isCircSymbol_three (n := n))
    (isCircSymbol_biadj c).neg (isCircSymbol_biadj_transpose c).neg (isCircSymbol_three (n := n))
  let mk := Ideal.Quotient.mk (cycIdeal n)
  have hb : mk (-∑ i, X ^ (c i).val) = mk (-(1 + X ^ t + X ^ t')) := by
    simp only [map_neg, Fin.sum_univ_three, map_add, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ZMod.val_zero, pow_zero,
      mk, mk_X_pow_natCast_val]
  have hs := mk_X_pow_neg_mul (n := n) (t + t')
  have ht := mk_X_pow_neg_mul (n := n) t
  have ht' := mk_X_pow_neg_mul (n := n) t'
  have hbh : mk (-((X ^ t' + X ^ t + X ^ (t + t')))) =
      mk (X ^ (t + t') * -∑ i, X ^ (-(c i)).val) := by
    simp only [map_neg, map_mul, Fin.sum_univ_three, map_add, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_zero,
      ZMod.val_zero, pow_zero, map_one, mk, map_pow] at ht ht' ⊢
    rw [show (-(t : ZMod n)) = -((t : ℕ) : ZMod n) from rfl] at *
    linear_combination (Ideal.Quotient.mk (cycIdeal n) X) ^ t' * ht +
      (Ideal.Quotient.mk (cycIdeal n) X) ^ t * ht'
  have heq : blockSpan n 3 (-∑ i, X ^ (-(c i)).val) (-∑ i, X ^ (c i).val) 3 =
      Submodule.span ℤ[X] {(X ^ n - 1, 0), (0, X ^ n - 1), (3, -(1 + X ^ t + X ^ t')),
        (-((X ^ t' + X ^ t + X ^ (t + t'))), 3 * X ^ (t + t'))} :=
    span_quad_eq (u := 1) (u' := 1) (v := X ^ (t + t')) (v' := X ^ (-((t + t' : ℕ) : ZMod n)).val)
      (by rw [one_mul]) (by rw [one_mul]; exact hb.symm) (by rw [one_mul, map_one])
      hbh (by rw [mul_comm]) (by rw [map_mul]; exact hs)
  let T := (taylorEquiv (1 : ℤ)).toRingEquiv
  have hX : (T : ℤ[X] →+* ℤ[X]) X = X + 1 := by
    change taylor 1 X = X + 1
    rw [taylor_X, map_one]
  have hX' : T X = X + 1 := hX
  let eT : ℤ[X] × ℤ[X] ≃+ ℤ[X] × ℤ[X] := AddEquiv.prodCongr T.toAddEquiv T.toAddEquiv
  have hW : (X + 1) ^ n - 1 = X * geomZ n := by
    have := geom_sum_mul (1 + X : ℤ[X]) n
    rw [add_sub_cancel_left] at this
    rw [geomZ, mul_comm, this, add_comm]
  have hmap : (Submodule.span ℤ[X] {(X ^ n - 1, (0 : ℤ[X])), (0, X ^ n - 1),
      (3, -(1 + X ^ t + X ^ t')), (-((X ^ t' + X ^ t + X ^ (t + t'))), 3 * X ^ (t + t'))}
        ).toAddSubgroup.map eT.toAddMonoidHom = (triadSpanZ n t t').toAddSubgroup := by
    have heT (x : ℤ[X] × ℤ[X]) : eT x = (T x.1, T x.2) := rfl
    rw [map_span_toAddSubgroup (T : ℤ[X] →+* ℤ[X]) T.surjective _ (fun c x => by
      rw [AddEquiv.coe_toAddMonoidHom, heT, heT]
      exact Prod.ext (by simp [map_mul]) (by simp [map_mul]))]
    simp only [Set.image_insert_eq, Set.image_singleton, triadSpanZ, AddEquiv.coe_toAddMonoidHom,
      heT, map_sub, map_pow, map_one, map_zero, map_neg, map_add, map_mul, map_ofNat, hX', hW]
  exact (e1.trans (QuotientAddGroup.quotientAddEquivOfEq (congrArg Submodule.toAddSubgroup heq))).trans
    (QuotientAddGroup.congr _ _ eT hmap)

/-- `b = 1 + (1 + z)^t + (1 + z)^t' = 3 + (t + t') z + z² r`, with `r(0) = C(t, 2) + C(t', 2)`. -/
theorem exists_triad_b_eq (t t' σ : ℕ) (hσ : 3 * σ = t + t') :
    ∃ r : ℤ[X], 1 + (X + 1) ^ t + (X + 1) ^ t' = 3 + 3 * C (σ : ℤ) * X + X ^ 2 * r ∧
      r.coeff 0 = ((t.choose 2 + t'.choose 2 : ℕ) : ℤ) := by
  have hdvd : X ^ 2 ∣ 1 + (X + 1) ^ t + (X + 1) ^ t' - (3 + 3 * C (σ : ℤ) * X) := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [coeff_X_add_one_pow, mul_assoc]
    · simp [coeff_X_add_one_pow, coeff_one, mul_assoc]
      have : ((t : ℤ) + t') = 3 * σ := by exact_mod_cast hσ.symm
      linear_combination this
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, by linear_combination hr, ?_⟩
  have h2 : (1 + (X + 1) ^ t + (X + 1) ^ t' - (3 + 3 * C (σ : ℤ) * X)).coeff 2 = r.coeff 0 := by
    rw [hr, mul_comm]; simpa using coeff_mul_X_pow r 2 0
  simp [coeff_X_add_one_pow, mul_assoc, Polynomial.coeff_one] at h2
  push_cast
  linear_combination -h2

/-- `z² ∣ 3 y^s − b* (1 + σ z)` for `s = t + t' = 3σ`. -/
theorem X_sq_dvd_triad (t t' σ : ℕ) (hσ : 3 * σ = t + t') :
    X ^ 2 ∣ 3 * (X + 1) ^ (t + t') -
      ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) * (1 + C (σ : ℤ) * X) := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · simp [coeff_X_add_one_pow, mul_add]
  · rw [show ∀ p : ℤ[X], p * (1 + C (σ : ℤ) * X) = p + C (σ : ℤ) * (p * X) by intro p; ring]
    simp [coeff_X_add_one_pow, coeff_mul_X]
    have : ((t : ℤ) + t') = 3 * σ := by exact_mod_cast hσ.symm
    linear_combination this

/-- `C(t, 2) + C(t', 2) ≡ 1 (mod 3)` for `t ≡ 1`, `t' ≡ 2 (mod 3)`. -/
theorem choose_two_add_choose_two_mod (t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2) :
    (t.choose 2 + t'.choose 2) % 3 = 1 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have e1 : t * (t - 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self t)
  have e2 : t' * (t' - 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self t')
  have e3 : t * (t - 1) % 3 = 0 := by
    rw [Nat.mul_mod, show (t - 1) % 3 = 0 by omega]; simp
  have e4 : t' * (t' - 1) % 3 = 2 := by
    rw [Nat.mul_mod, ht', show (t' - 1) % 3 = 1 by omega]
  omega

end Triad

/-! ### The count -/

section Count

theorem eisQ_isDistinguishedAt (α β : ℤ_[3]) :
    (eisQ α β).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3]) := by
  refine ⟨⟨fun {i} hi => ?_⟩, eisQ_monic α β⟩
  rw [eisQ_natDegree] at hi
  have h3 (x : ℤ_[3]) : 3 * x ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mul_mem_right _ _ (by exact_mod_cast Ideal.mem_span_singleton_self _)
  interval_cases i
  · simpa [eisQ, coeff_X, coeff_C] using h3 β
  · simpa [eisQ, coeff_X, coeff_C] using h3 α

theorem pairMap_pairMap {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] (φ : B →+* D)
    (ψ : A →+* B) (x : A[X] × A[X]) : pairMap φ (pairMap ψ x) = pairMap (φ.comp ψ) x := by
  simp [pairMap_apply, Polynomial.map_map]

/-- The generators of `triadSpanZ`. -/
noncomputable def triadGens (n t t' : ℕ) : Set (ℤ[X] × ℤ[X]) :=
  {(X * geomZ n, 0), (0, X * geomZ n), (3, -(1 + (X + 1) ^ t + (X + 1) ^ t')),
    (-((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')), 3 * (X + 1) ^ (t + t'))}

/-- **The triads, the integer side**: on any note clock where the offsets `0, t, t'` reach every
note, the elements of the triads' sandpile group killed by `3^j`, times `3^j` (the free
summand), are counted by `(ZMod 3^j)[z]²` modulo the reduction of `triadSpanZ`. -/
theorem card_torsionBy_lapTriad_mul_eq {n : ℕ} [NeZero n] (t t' : ℕ)
    (hconn : AddSubgroup.closure {(![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 1 -
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0,
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 2 -
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0} = ⊤) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ)
        (biadj ![0, (t : ZMod n), (t' : ZMod n)]))) ((3 ^ j : ℕ) : ℤ)) * 3 ^ j =
      (Submodule.span (ZMod (3 ^ j))[X]
        (pairMap (Int.castRingHom (ZMod (3 ^ j))) '' triadGens n t t')).toAddSubgroup.index := by
  set c : Fin 3 → ZMod n := ![0, (t : ZMod n), (t' : ZMod n)] with hc
  have hdetL := det_submatrix_ne_lapNote_ne_zero c hconn
  have hL := eq_sub_of_add_eq' (biadj_mul_add_lapNote c)
  have h9 : ((3 : ℤ) * 3) • (1 : Matrix (ZMod n) (ZMod n) ℤ) -
      (biadj c)ᵀ * biadj c = lapNote c := by
    rw [hL, show ((3 : ℤ) * 3) = ((9 : ℕ) : ℤ) by norm_num, natCast_zsmul]
  set M := lapTriad (3 : ℤ) (biadj c)
  have hM_symm : M.IsSymm := by
    simp only [M]
    rw [Matrix.IsSymm, lapTriad, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose]
  have hM_ker : M *ᵥ (fun _ => (1 : ℤ)) = 0 := by
    have h1' : (fun _ : ZMod n ⊕ ZMod n => (1 : ℤ)) =
        Sum.elim (fun _ => 1) (fun _ => 1) := by
      ext (x | x) <;> rfl
    simp only [M]
    rw [h1', lapTriad, Matrix.fromBlocks_mulVec]
    ext (i | i) <;>
      simp [Function.comp_def, Matrix.neg_mulVec, biadj_mulVec_one, biadj_transpose_mulVec_one]
  have hMdet : (M.submatrix (Subtype.val : {x // x ≠ Sum.inr (0 : ZMod n)} → _)
      Subtype.val).det ≠ 0 := by
    rw [det_submatrix_ne_lapTriad 3 (by norm_num) _ 0, h9]
    exact mul_ne_zero (by norm_num) hdetL
  have := Matrix.finite_intCokernel_of_det_ne_zero hMdet
  have := Matrix.finite_intCriticalGroup M
  have eK := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hM_symm hM_ker
    (i := Sum.inr 0) (by simp) hMdet
  have eC := Matrix.intCokernelEquivSubmatrixNeProdInt hM_symm hM_ker
    (i := Sum.inr (0 : ZMod n)) (by simp)
  have hZ : (nsmulSubgroup ℤ (3 ^ j)).index = 3 ^ j :=
    index_nsmulSubgroup_of_ker _ (Int.castRingHom (ZMod (3 ^ j))) (ZMod.ker_intCastRingHom _)
  have eZ : Matrix.intCokernel M ≃+
      (ℤ[X] × ℤ[X]) ⧸ (Submodule.span ℤ[X] (triadGens n t t')).toAddSubgroup :=
    intCokernelLapTriadEquiv t t'
  have hp := index_nsmulSubgroup_prod (G := Matrix.intCokernel (M.submatrix
    (Subtype.val : {x // x ≠ Sum.inr (0 : ZMod n)} → _) Subtype.val)) (H := ℤ) (3 ^ j)
  rw [hZ] at hp
  rw [← index_nsmulSubgroup_of_finite, index_nsmulSubgroup_congr eK, ← hp,
    ← index_nsmulSubgroup_congr eC, index_nsmulSubgroup_congr eZ,
    index_nsmulSubgroup_quotient_span _ (ZMod.ringHom_surjective _) _
      (ZMod.ker_intCastRingHom _)]

/-- **The triads, the 3-adic side** on `3^(e+1)` notes, `t ≡ 1`, `t' ≡ 2 (mod 3)`: the quotient of
`(ZMod 3^j)[z]²` by the reduction of `triadSpanZ` has
`3^j · 3^(min (e+2) j + 2 min (e+1) j)` elements. -/
theorem index_triadGens_three_pow (e t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2) (j : ℕ) :
    (Submodule.span (ZMod (3 ^ j))[X] (pairMap (Int.castRingHom (ZMod (3 ^ j))) ''
      triadGens (3 ^ (e + 1)) t t')).toAddSubgroup.index =
      3 ^ j * 3 ^ (min (e + 2) j + min (e + 1) j + min (e + 1) j) := by
  obtain ⟨R, hR, h0, h1, h2⟩ := symbol_eq_X_sq_mul t t' ht ht'
  set gZ := triadGens (3 ^ (e + 1)) t t' with hgZ
  -- the 3-adic data
  obtain ⟨α, β, γ, u, hu, hβ, hRu⟩ := exists_eisenstein_factor R h0 h1 h2
  obtain ⟨σ, hσ⟩ : ∃ σ, 3 * σ = t + t' := ⟨(t + t') / 3, by omega⟩
  obtain ⟨rZ, hbZ, hr0⟩ := exists_triad_b_eq t t' σ hσ
  have hAZ := X_sq_dvd_triad t t' σ hσ
  let cast := Int.castRingHom ℤ_[3]
  have hmemQ : R.map cast ∈ Ideal.span {eisQ α β, eisQ α β} :=
    mem_span_of_coe_eq_mul (eisQ_isDistinguishedAt α β) (u := u) (by rw [hRu]; rfl)
  rw [Set.pair_eq_singleton, Ideal.mem_span_singleton'] at hmemQ
  obtain ⟨R₁, hR₁⟩ := hmemQ
  have hR₁u : IsUnit (R₁.coeff 0) := by
    have hQ0 : ((eisQ α β : ℤ_[3][X]) : PowerSeries ℤ_[3]) ≠ 0 := by
      rw [Ne, Polynomial.coe_eq_zero_iff]; exact (eisQ_monic α β).ne_zero
    have hcoe : ((R₁ : ℤ_[3][X]) : PowerSeries ℤ_[3]) = u := by
      refine mul_left_cancel₀ hQ0 ?_
      rw [← Polynomial.coe_mul, mul_comm, hR₁]
      exact hRu
    rw [← Polynomial.constantCoeff_coe, hcoe]
    exact hu.map _
  have hb : (1 + (X + 1) ^ t + (X + 1) ^ t' : ℤ_[3][X]) =
      3 + 3 * C (((σ : ℤ) : ℤ_[3])) * X + X ^ 2 * rZ.map cast := by
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, cast] using
      congrArg (Polynomial.map cast) hbZ
  have hr : IsUnit ((rZ.map cast).coeff 0) := by
    rw [coeff_map, hr0]
    refine isUnit_of_toZMod_ne_zero ?_
    simp only [cast, map_natCast]
    rw [← ZMod.natCast_mod, choose_two_add_choose_two_mod t t' ht ht']
    decide
  have hA : X ^ 2 ∣ 3 * (X + 1) ^ (t + t') -
      ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t') : ℤ_[3][X]) *
        (1 + C (((σ : ℤ) : ℤ_[3])) * X) := by
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, cast] using
      Polynomial.map_dvd cast hAZ
  have hdet : (1 + (X + 1) ^ t + (X + 1) ^ t' : ℤ_[3][X]) *
      ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) - 9 * (X + 1) ^ (t + t') =
        X ^ 2 * (eisQ α β * R₁) := by
    have := congrArg (Polynomial.map cast) hR
    rw [mul_comm (eisQ α β), hR₁]
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, cast] using this
  have E3 := triadThreeAdicEquiv hβ (e + 1) (by omega) hb hr hA hdet hR₁u
  -- the 3-adic side, modulo `3^j`
  have hZ3 : (nsmulSubgroup ℤ_[3] (3 ^ j)).index = 3 ^ j :=
    index_nsmulSubgroup_of_ker _ (PadicInt.toZModPow j) (by
      rw [PadicInt.ker_toZModPow]; push_cast; rfl)
  have hg3 : pairMap cast '' gZ = {(X * geomW (3 ^ (e + 1)), 0), (0, X * geomW (3 ^ (e + 1))),
      (3, -(1 + (X + 1) ^ t + (X + 1) ^ t')),
      (-((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')), 3 * (X + 1) ^ (t + t'))} := by
    simp [hgZ, triadGens, Set.image_insert_eq, pairMap_apply, geomZ, geomW, Polynomial.map_sum, cast]
  have hg : pairMap (PadicInt.toZModPow j) '' (pairMap cast '' gZ) =
      pairMap (Int.castRingHom (ZMod (3 ^ j))) '' gZ := by
    rw [Set.image_image]
    congr 1
    funext x
    rw [pairMap_pairMap, show (PadicInt.toZModPow j).comp cast = Int.castRingHom (ZMod (3 ^ j))
      from RingHom.ext_int _ _]
  have h3 : (nsmulSubgroup ((ℤ_[3] × ZMod (3 ^ (e + 1))) ×
      (ZMod (3 ^ (e + 1 + 1)) × ZMod (3 ^ (e + 1)))) (3 ^ j)).index =
      (Submodule.span (ZMod (3 ^ j))[X]
        (pairMap (Int.castRingHom (ZMod (3 ^ j))) '' gZ)).toAddSubgroup.index := by
    rw [← index_nsmulSubgroup_congr E3, triadSpan, ← hg3,
      index_nsmulSubgroup_quotient_span (PadicInt.toZModPow j) (ZMod.ringHom_surjective _) _
        (by rw [PadicInt.ker_toZModPow]; push_cast; rfl), hg]
  have hE : (nsmulSubgroup ((ℤ_[3] × ZMod (3 ^ (e + 1))) ×
      (ZMod (3 ^ (e + 1 + 1)) × ZMod (3 ^ (e + 1)))) (3 ^ j)).index =
      3 ^ j * 3 ^ (min (e + 2) j + min (e + 1) j + min (e + 1) j) := by
    rw [index_nsmulSubgroup_prod, index_nsmulSubgroup_prod, hZ3, index_nsmulSubgroup_of_finite,
      index_nsmulSubgroup_of_finite, card_torsionBy_prod, card_torsionBy_zmod_prime_pow,
      card_torsionBy_zmod_prime_pow]
    ring
  exact h3.symm.trans hE

/-- **Theorem H, the triads**: on the note clock of `3^(e+1)` notes with offsets `0, t, t'`,
`t ≡ 1`, `t' ≡ 2 (mod 3)`, the triads' sandpile group has as many elements killed by `3^j` as
`(e + 2, e + 1, e + 1)`, for every `j`. -/
theorem card_torsionBy_lapTriad_three_pow (e t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2)
    (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ)
        (biadj ![0, (t : ZMod (3 ^ (e + 1))), (t' : ZMod (3 ^ (e + 1)))]))) ((3 ^ j : ℕ) : ℤ)) =
      3 ^ (min (e + 2) j + min (e + 1) j + min (e + 1) j) := by
  have := (card_torsionBy_lapTriad_mul_eq t t' (closure_eq_top_three_pow e t t' ht) j).trans
    (index_triadGens_three_pow e t t' ht ht' j)
  rw [mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

/-- **Pattern 3 on `3^(e+1)` notes** for the offsets `0, t, t'`, `t ≡ 1`, `t' ≡ 2 (mod 3)`: the
notes' sandpile group embeds in the triads' group with index 3 (Theorem H with
`Sandpile.oneFactorTripled_of_card_torsionBy`). -/
theorem oneFactorTripled_three_pow (e t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2) :
    let c : Fin 3 → ZMod (3 ^ (e + 1)) := ![0, (t : ZMod (3 ^ (e + 1))), (t' : ZMod (3 ^ (e + 1)))]
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸
        f.range) = 3 :=
  oneFactorTripled_of_card_torsionBy _ e (card_torsionBy_lapTriad_three_pow e t t' ht ht')
    (card_torsionBy_lapNote_three_pow e t t' ht ht')

end Count

end Sandpile
