module

public import MusicConjectures.Chords.SandpileReduction
public import MusicConjectures.Chords.SandpileGroupGraphs
public import MusicConjectures.Chords.SandpileGeneral
public import MusicConjectures.Chords.SandpileH2
public import TauCeti.Algebra.MonoidAlgebra.Circulant
public import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Pattern 3 on every finite abelian group of notes

`tripled_of_closure_eq_top` (written out as `oneFactorTripled_of_addCommGroup`): on any finite
abelian group of notes `P`, for three offsets whose two steps generate `P`, the notes' sandpile
group (the two-move graph, `lapNote`) is a subgroup of index 3 of the triads' sandpile group
(`lapTriad 3 (biadj c)`). This is Conjecture C of `notes/problems/sandpile-tonnetz.md` for
abelian groups; the note clocks `ZMod n` were `oneFactorTripled`, and the non-cyclic groups of
order `3^n` were Conjecture H₂ (`sandpile_h2`). The plan is in
`notes/problems/sandpile-c-lean.md`; the argument is ours.

The proof reduces `P` to the 3-group `Q = P ⧸ K`, where `K` is the subgroup of elements killed by
the part `m` of `|P|` prime to 3:

* Modulo `q = 3^j` the counts of both graphs are indices of ideals in the group ring
  `(ZMod q)[P]` (`index_note_eq`, `index_triad_eq`): the graphs' matrices are left
  multiplications by `ℓ = noteElt`, `b = biadjElt` and `b* = biadjStarElt`, through Tau Ceti's
  `AddMonoidAlgebra.leftMulMatrix_basis_single`.
* The idempotent `e = |K|⁻¹ Σ_{k ∈ K} [k]` (`avgKer`) splits the ring. On the factor `1 − e`, which
  is the group ring of `Q`, the counts are those of `Q` (`index_span_one_sub_avgKer`,
  `index_span_quad_one_sub_avgKer`).
* On the factor `e` the triads' two columns have a unimodular row sum: `1 ∈ (3 − b*, 3 − b, e)`
  (`one_mem_span_rowSum_avgKer`, the step (R1) of the note). Their cokernel is then that of the
  determinant `b* b − 9 = −ℓ`, which is the notes' (`SandpileReduction`, (R2)–(R3)).
* So the counts of `P` are those of `Q` times one common factor
  (`exists_card_torsionBy_eq_mul`). On `Q` the embedding of index 3 is `oneFactorTripled` (moved
  along `ZMod |Q| ≃+ Q` by `tripled_map`) when `Q` is cyclic, and `sandpile_h2` when it is not.
  The counts of `Q` then give those of `P`, and `exists_injective_index_three` gives the
  embedding.
-/

@[expose] public section

open AddCommGroup
open scoped Matrix

namespace Sandpile

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

/-! ### Reduction modulo `q` -/

section Reduce

variable {V : Type*}

/-- Reduction modulo `q` of functions with integer values. -/
def redFun (q : ℕ) : (V → ℤ) →+ (V → ZMod q) :=
  AddMonoidHom.compLeft (Int.castAddHom (ZMod q)) V

theorem redFun_apply (q : ℕ) (f : V → ℤ) (v : V) : redFun q f v = (f v : ZMod q) := rfl

theorem redFun_surjective (q : ℕ) : Function.Surjective (redFun (V := V) q) := fun g =>
  ⟨fun v => (g v).cast, funext fun v => by simp [redFun_apply]⟩

theorem redFun_mulVec [Fintype V] (q : ℕ) (M : Matrix V V ℤ) (f : V → ℤ) :
    redFun q (M *ᵥ f) = M.map (Int.cast : ℤ → ZMod q) *ᵥ redFun q f := by
  ext v
  rw [redFun_apply, ← Int.coe_castRingHom, RingHom.map_mulVec]
  rfl

/-- **The count modulo `q`**: `range M + q ℤ^V` has in `ℤ^V` the index of the range of `M`
modulo `q` in `(ZMod q)^V`. -/
theorem index_graphSub_eq [Fintype V] (M : Matrix V V ℤ) (q : ℕ) :
    ((LinearMap.range M.mulVecLin).toAddSubgroup ⊔ nsmulSubgroup (V → ℤ) q).index =
      (LinearMap.range (M.map (Int.cast : ℤ → ZMod q)).mulVecLin).toAddSubgroup.index := by
  rw [← AddSubgroup.index_comap_of_surjective _ (redFun_surjective q)]
  congr 1
  ext x
  simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 ((Submodule.mem_toAddSubgroup _).1 ha)
    obtain ⟨g, rfl⟩ := mem_nsmulSubgroup_iff.1 hb
    refine ⟨redFun q f, ?_⟩
    rw [map_add, map_nsmul, Matrix.mulVecLin_apply, redFun_mulVec]
    have : q • redFun q g = 0 := by
      ext v; simp [redFun_apply]
    rw [this, add_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := redFun_surjective q y
    rw [← redFun_mulVec] at hy
    have hd : ∀ v, (q : ℤ) ∣ (x - M *ᵥ f) v := fun v => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.sub_apply, Int.cast_sub, ← redFun_apply,
        ← redFun_apply, hy, sub_self]
    choose g hg using hd
    refine AddSubgroup.mem_sup.2
      ⟨M *ᵥ f, (Submodule.mem_toAddSubgroup _).2 ⟨f, rfl⟩, q • g,
      mem_nsmulSubgroup_iff.2 ⟨g, rfl⟩, ?_⟩
    ext v
    have := hg v
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    linarith

end Reduce

/-! ### The graphs in the group ring -/

section GroupRing

open AddMonoidAlgebra

variable (q : ℕ)

/-- The basis `single p 1` of `(ZMod q)[P]`. -/
noncomputable abbrev gbasis : Module.Basis P (ZMod q) (AddMonoidAlgebra (ZMod q) P) :=
  AddMonoidAlgebra.basis P (ZMod q)

/-- Left multiplication in the basis `single p 1`. -/
noncomputable abbrev lmat : AddMonoidAlgebra (ZMod q) P →ₐ[ZMod q] Matrix P P (ZMod q) :=
  Algebra.leftMulMatrix (gbasis q)

theorem map_shift (s : P) :
    (shift s).map (Int.cast : ℤ → ZMod q) = lmat q (single (-s) 1) := by
  rw [shift, Matrix.map_circulant, leftMulMatrix_basis_single]
  congr 1
  ext a
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- The notes' Laplacian in the group ring: `6 − Σ_{i ≠ j} [c i − c j]`. -/
noncomputable def noteElt (c : Fin 3 → P) : AddMonoidAlgebra (ZMod q) P :=
  (6 : ℕ) • 1 - ∑ i, ∑ j ∈ Finset.univ.erase i, single (-(c j - c i)) 1

/-- The biadjacency matrix in the group ring, `Σ [−c i]`, and its transpose `Σ [c i]`. -/
noncomputable def biadjElt (c : Fin 3 → P) : AddMonoidAlgebra (ZMod q) P :=
  ∑ i, single (-c i) 1

noncomputable def biadjStarElt (c : Fin 3 → P) : AddMonoidAlgebra (ZMod q) P :=
  ∑ i, single (c i) 1

omit [AddCommGroup P] in
theorem mapMatrix_eq (M : Matrix P P ℤ) :
    M.map (Int.cast : ℤ → ZMod q) = (Int.castRingHom (ZMod q)).mapMatrix M := rfl

theorem map_lapNote (c : Fin 3 → P) :
    (lapNote c).map (Int.cast : ℤ → ZMod q) = lmat q (noteElt q c) := by
  rw [mapMatrix_eq, lapNote, noteElt, map_sub, map_nsmul, map_one, map_sum, map_sub, map_nsmul,
    map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_shift q _

theorem map_biadj (c : Fin 3 → P) :
    (biadj c).map (Int.cast : ℤ → ZMod q) = lmat q (biadjElt q c) := by
  rw [mapMatrix_eq, biadj, biadjElt, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_shift q _

theorem map_biadj_transpose (c : Fin 3 → P) :
    ((biadj c)ᵀ).map (Int.cast : ℤ → ZMod q) = lmat q (biadjStarElt q c) := by
  rw [mapMatrix_eq, biadj_transpose, biadjStarElt, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mapMatrix_eq, map_shift, neg_neg]

theorem lmat_mulVec (x y : AddMonoidAlgebra (ZMod q) P) :
    lmat q x *ᵥ (gbasis q).equivFun y = (gbasis q).equivFun (x * y) := by
  simp only [Module.Basis.equivFun_apply]
  exact Algebra.leftMulMatrix_mulVec_repr _ x y

/-- **The notes' count in the group ring**: the range of left multiplication by `x` has the
index of the ideal `(x)`. -/
theorem index_range_lmat (x : AddMonoidAlgebra (ZMod q) P) :
    (LinearMap.range (lmat q x).mulVecLin).toAddSubgroup.index =
      (Ideal.span {x}).toAddSubgroup.index := by
  rw [← AddSubgroup.index_map_equiv _ (gbasis q).equivFun.symm.toAddEquiv]
  congr 1
  ext y
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply,
    AddSubgroup.mem_map, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (gbasis q).equivFun.surjective g
    refine ⟨z, ?_⟩
    change z * x = (gbasis q).equivFun.symm (lmat q x *ᵥ (gbasis q).equivFun z)
    rw [lmat_mulVec, LinearEquiv.symm_apply_apply, mul_comm]
  · rintro ⟨z, rfl⟩
    refine ⟨_, ⟨(gbasis q).equivFun z, rfl⟩, ?_⟩
    change (gbasis q).equivFun.symm (lmat q x *ᵥ (gbasis q).equivFun z) = z * x
    rw [lmat_mulVec, LinearEquiv.symm_apply_apply, mul_comm]

/-- Functions on `P ⊕ P` as pairs of elements of the group ring. -/
noncomputable def blockEquiv : (P ⊕ P → ZMod q) ≃+ AddMonoidAlgebra (ZMod q) P ×
    AddMonoidAlgebra (ZMod q) P where
  toFun f := ((gbasis q).equivFun.symm (f ∘ Sum.inl), (gbasis q).equivFun.symm (f ∘ Sum.inr))
  invFun y := Sum.elim ((gbasis q).equivFun y.1) ((gbasis q).equivFun y.2)
  left_inv f := by
    simp only [LinearEquiv.apply_symm_apply]
    exact Sum.elim_comp_inl_inr f
  right_inv y := by
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, LinearEquiv.symm_apply_apply]
  map_add' f g := by
    simp only [Prod.mk_add_mk, ← map_add]
    rfl

omit [DecidableEq P] in
theorem blockEquiv_symm_apply (y : AddMonoidAlgebra (ZMod q) P × AddMonoidAlgebra (ZMod q) P) :
    (blockEquiv q).symm y = Sum.elim ((gbasis q).equivFun y.1) ((gbasis q).equivFun y.2) := rfl

/-- **The triads' count in the group ring**: a `2 × 2` block matrix of left multiplications has
the index of the submodule spanned by its two columns. -/
theorem index_range_fromBlocks (x₁₁ x₁₂ x₂₁ x₂₂ : AddMonoidAlgebra (ZMod q) P) :
    (LinearMap.range (Matrix.fromBlocks (lmat q x₁₁) (lmat q x₁₂) (lmat q x₂₁)
      (lmat q x₂₂)).mulVecLin).toAddSubgroup.index =
      (Submodule.span (AddMonoidAlgebra (ZMod q) P)
        {(x₁₁, x₂₁), (x₁₂, x₂₂)}).toAddSubgroup.index := by
  have key (z : AddMonoidAlgebra (ZMod q) P × AddMonoidAlgebra (ZMod q) P) :
      blockEquiv q
        (Matrix.fromBlocks (lmat q x₁₁) (lmat q x₁₂) (lmat q x₂₁) (lmat q x₂₂) *ᵥ
        (blockEquiv q).symm z) = z.1 • (x₁₁, x₂₁) + z.2 • (x₁₂, x₂₂) := by
    rw [blockEquiv_symm_apply, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, lmat_mulVec, ← map_add]
    change ((gbasis q).equivFun.symm (Sum.elim _ _ ∘ Sum.inl),
      (gbasis q).equivFun.symm (Sum.elim _ _ ∘ Sum.inr)) = _
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, LinearEquiv.symm_apply_apply,
      Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    congr 1 <;> ring
  rw [← AddSubgroup.index_map_equiv _ (blockEquiv q)]
  congr 1
  ext y
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply,
    AddSubgroup.mem_map, Submodule.mem_span_pair]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (blockEquiv q).symm.surjective g
    exact ⟨z.1, z.2, (key z).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨_, ⟨(blockEquiv q).symm (a, b), rfl⟩, ?_⟩
    exact key (a, b)

theorem map_lapTriad (c : Fin 3 → P) :
    (lapTriad (3 : ℤ) (biadj c)).map (Int.cast : ℤ → ZMod q) =
      Matrix.fromBlocks (lmat q 3) (lmat q (-biadjElt q c)) (lmat q (-biadjStarElt q c))
        (lmat q 3) := by
  have h3 : ((3 : ℤ) • (1 : Matrix P P ℤ)).map (Int.cast : ℤ → ZMod q) = lmat q 3 := by
    rw [mapMatrix_eq, map_zsmul, map_one,
      show (3 : AddMonoidAlgebra (ZMod q) P) = (3 : ℤ) • 1 by
      simp, map_zsmul, map_one]
  rw [lapTriad, Matrix.fromBlocks_map, h3, Matrix.map_neg _ Int.cast_neg,
    Matrix.map_neg _ Int.cast_neg, map_biadj,
    map_biadj_transpose, map_neg, map_neg]

end GroupRing

/-! ### The idempotent of the kernel -/

section Idempotent

open AddMonoidAlgebra

variable {Q : Type*} [AddCommGroup Q] (q : ℕ) (π : P →+ Q)

open scoped Classical in
/-- The idempotent `e = |K|⁻¹ Σ_{k ∈ K} [k]` of the kernel `K` of `π`, with `|K|⁻¹` taken
modulo `q`. -/
noncomputable def avgKer : AddMonoidAlgebra (ZMod q) P :=
  ∑ k : π.ker, single (k : P) (Nat.card π.ker : ZMod q)⁻¹

variable {q π}

omit [DecidableEq P] in
theorem single_mul_avgKer {a : P} (ha : a ∈ π.ker) :
    single a 1 * avgKer q π = avgKer q π := by
  classical
  rw [avgKer, Finset.mul_sum]
  simp only [single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.addLeft ⟨a, ha⟩) _ _ fun k => rfl

omit [DecidableEq P] in
theorem avgKer_mul_avgKer (hK : Nat.Coprime (Nat.card π.ker) q) :
    avgKer q π * avgKer q π = avgKer q π := by
  classical
  have hu : (Nat.card π.ker : ZMod q) * (Nat.card π.ker : ZMod q)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hK
  nth_rewrite 1 [avgKer]
  rw [Finset.sum_mul]
  have (k : π.ker) : single (k : P) (Nat.card π.ker : ZMod q)⁻¹ * avgKer q π =
      single 0 (Nat.card π.ker : ZMod q)⁻¹ * avgKer q π := by
    rw [show single (k : P) (Nat.card π.ker : ZMod q)⁻¹ =
      single 0 (Nat.card π.ker : ZMod q)⁻¹ * single (k : P) 1 by
        rw [single_mul_single, zero_add, mul_one], mul_assoc, single_mul_avgKer k.2]
  rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul]
  have hs :
      ∑ _k : π.ker, (single 0 (Nat.card π.ker : ZMod q)⁻¹ : AddMonoidAlgebra (ZMod q) P) =
      1 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_single,
      nsmul_eq_mul, hu]
    rfl
  rw [hs, one_mul]

omit [DecidableEq P] in
/-- The coefficients of `e x`: `u` times the sums of the coefficients of `x` along the cosets of
the kernel. -/
theorem coeff_avgKer_mul (x : AddMonoidAlgebra (ZMod q) P) (p : P) :
    (avgKer q π * x).coeff p =
      (Nat.card π.ker : ZMod q)⁻¹ * (mapDomainRingHom (ZMod q) π x).coeff (π p) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, coeff_add, coeff_add, add_apply, add_apply, hx, hy,
      mul_add]
  | single p' r =>
    rw [avgKer, Finset.sum_mul, coeff_sum, sum_apply]
    simp only [single_mul_single, mapDomainRingHom_apply, mapDomain_single, coeff_single,
      Finsupp.single_apply]
    by_cases h : π p = π p'
    · have hk : p - p' ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
      simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨p - p', hk⟩]
      · simp
      · intro k _ hk'
        have : ¬ p = (k : P) + p' := fun he => hk' (Subtype.ext (by simp only; rw [he]; abel))
        simp only [this, ↓reduceIte]
      · simp
    · simp only [h, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ p = (k : P) + p' := fun he => h (by rw [he, map_add, k.2, zero_add])
      simp only [this, ↓reduceIte]

omit [DecidableEq P] in
theorem avgKer_mul_eq_zero {x : AddMonoidAlgebra (ZMod q) P}
    (hx : mapDomainRingHom (ZMod q) π x = 0) : avgKer q π * x = 0 :=
  coeff_injective (Finsupp.ext fun p => by
    rw [coeff_avgKer_mul, hx]
    simp)

omit [DecidableEq P] in
theorem map_avgKer (hK : Nat.Coprime (Nat.card π.ker) q) :
    mapDomainRingHom (ZMod q) π (avgKer q π) = 1 := by
  classical
  have hu : (Nat.card π.ker : ZMod q) * (Nat.card π.ker : ZMod q)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hK
  rw [avgKer, map_sum]
  simp only [mapDomainRingHom_apply, mapDomain_single, AddMonoidHom.mem_ker.1 (Subtype.prop _)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_single,
    nsmul_eq_mul, hu]
  rfl

omit [Fintype P] [DecidableEq P] in
/-- From Tau Ceti's `AddMonoidAlgebra.mapDomain_surjective`. -/
theorem mapDomainRingHom_surjective (hπ : Function.Surjective π) :
    Function.Surjective (mapDomainRingHom (ZMod q) π) := fun y => by
  obtain ⟨x, hx⟩ := mapDomain_surjective (R := ZMod q) hπ y
  exact ⟨x, by rw [mapDomainRingHom_apply, hx]⟩

omit [DecidableEq P] in
theorem mem_span_one_sub_avgKer {x : AddMonoidAlgebra (ZMod q) P}
    (hx : mapDomainRingHom (ZMod q) π x = 0) : x = (1 - avgKer q π) * x := by
  rw [sub_mul, one_mul, avgKer_mul_eq_zero hx, sub_zero]

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- **The part at `e`, for the notes**: modulo `1 − e`, the ideal `(ℓ)` has the index of its
image in the group ring of `Q`. -/
theorem index_span_one_sub_avgKer (hπ : Function.Surjective π)
    (hK : Nat.Coprime (Nat.card π.ker) q) (ℓ : AddMonoidAlgebra (ZMod q) P) :
    (Ideal.span {1 - avgKer q π, ℓ}).toAddSubgroup.index =
      (Ideal.span {mapDomainRingHom (ZMod q) π ℓ}).toAddSubgroup.index := by
  set φ := mapDomainRingHom (ZMod q) π
  rw [← AddSubgroup.index_comap_of_surjective _ (f := φ.toAddMonoidHom)
    (mapDomainRingHom_surjective hπ)]
  congr 1
  ext x
  simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, Ideal.mem_span_singleton', Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨φ b, ?_⟩
    rw [map_add, map_mul, map_mul, map_sub, map_one, map_avgKer hK, sub_self, mul_zero,
      zero_add]
  · rintro ⟨r₃, hr⟩
    obtain ⟨r, rfl⟩ := mapDomainRingHom_surjective (q := q) hπ r₃
    have h0 : φ (x - r * ℓ) = 0 := by rw [map_sub, map_mul, hr, sub_self]
    refine ⟨x - r * ℓ, r, ?_⟩
    rw [mul_comm, ← mem_span_one_sub_avgKer h0, sub_add_cancel]

omit [DecidableEq P] [Fintype Q] [DecidableEq Q] in
/-- **The part at `e`, for the triads**: modulo `1 − e` in both coordinates, the span of two
columns has the index of the span of their images. -/
theorem index_span_quad_one_sub_avgKer (hπ : Function.Surjective π)
    (hK : Nat.Coprime (Nat.card π.ker) q)
    (v w : AddMonoidAlgebra (ZMod q) P × AddMonoidAlgebra (ZMod q) P) :
    (Submodule.span (AddMonoidAlgebra (ZMod q) P)
      {(1 - avgKer q π, 0), (0, 1 - avgKer q π), v, w}).toAddSubgroup.index =
      (Submodule.span (AddMonoidAlgebra (ZMod q) Q)
        {((mapDomainRingHom (ZMod q) π).prodMap (mapDomainRingHom (ZMod q) π) v),
          ((mapDomainRingHom (ZMod q) π).prodMap (mapDomainRingHom (ZMod q) π) w)}
        ).toAddSubgroup.index := by
  set φ := mapDomainRingHom (ZMod q) π
  have hΦ : Function.Surjective (φ.prodMap φ) := fun y => by
    obtain ⟨a, ha⟩ := mapDomainRingHom_surjective hπ y.1
    obtain ⟨b, hb⟩ := mapDomainRingHom_surjective hπ y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hφe : φ (avgKer q π) = 1 := map_avgKer hK
  rw [← AddSubgroup.index_comap_of_surjective _ (f := (φ.prodMap φ).toAddMonoidHom) hΦ]
  congr 1
  ext x
  simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, Submodule.mem_span_pair, mem_span_four]
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    refine ⟨φ c, φ d, Prod.ext ?_ ?_⟩ <;>
      simp [hφe]
  · rintro ⟨a₃, b₃, hab⟩
    obtain ⟨a, rfl⟩ := mapDomainRingHom_surjective (q := q) hπ a₃
    obtain ⟨b, rfl⟩ := mapDomainRingHom_surjective (q := q) hπ b₃
    set y := x - (a • v + b • w)
    have h1 : φ y.1 = 0 := by
      have := congrArg Prod.fst hab
      simp only [RingHom.coe_prodMap, Prod.map_fst, Prod.fst_add, Prod.smul_fst,
        smul_eq_mul] at this
      simp only [y, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_sub, map_add,
        map_mul]
      rw [sub_eq_zero]
      exact this.symm
    have h2 : φ y.2 = 0 := by
      have := congrArg Prod.snd hab
      simp only [RingHom.coe_prodMap, Prod.map_snd, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at this
      simp only [y, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, map_sub, map_add,
        map_mul]
      rw [sub_eq_zero]
      exact this.symm
    refine ⟨y.1, y.2, a, b, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      rw [mul_comm, ← mem_span_one_sub_avgKer h1]
      simp only [y, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      abel
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
      rw [mul_comm y.2, ← mem_span_one_sub_avgKer h2]
      simp only [y, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      abel

end Idempotent

/-! ### (R1): away from the kernel's idempotent, `b` and `b*` generate everything -/

section RowSum

open AddMonoidAlgebra

variable {Q : Type*} [AddCommGroup Q] {q : ℕ} {π : P →+ Q}

omit [Fintype P] [DecidableEq P] in
/-- **The augmentation ideal** is generated by `[g] − 1` and `[h] − 1` when `g, h` generate. -/
theorem single_sub_one_mem_span {g h : P} (hgh : AddSubgroup.closure {g, h} = ⊤) (a : P) :
    (single a 1 - 1 : AddMonoidAlgebra (ZMod q) P) ∈
      Ideal.span {single g 1 - 1, single h 1 - 1} := by
  have ha : a ∈ AddSubgroup.closure {g, h} := hgh ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  | zero => simp [one_def]
  | add x y _ _ hx hy =>
    have : (single (x + y) 1 - 1 : AddMonoidAlgebra (ZMod q) P) =
        single x 1 * (single y 1 - 1) + (single x 1 - 1) := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hy) hx
  | neg x _ hx =>
    have : (single (-x) 1 - 1 : AddMonoidAlgebra (ZMod q) P) =
        -(single (-x) 1 * (single x 1 - 1)) := by
      rw [mul_sub, single_mul_single, neg_add_cancel, mul_one, mul_one, one_def]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ hx)

omit [DecidableEq P] in
theorem one_sub_avgKer_mem_span {g h : P} (hgh : AddSubgroup.closure {g, h} = ⊤)
    (hK : Nat.Coprime (Nat.card π.ker) q) :
    (1 - avgKer q π : AddMonoidAlgebra (ZMod q) P) ∈
      Ideal.span {single g 1 - 1, single h 1 - 1} := by
  classical
  have hu : (Nat.card π.ker : ZMod q) * (Nat.card π.ker : ZMod q)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hK
  have h1 : (1 : AddMonoidAlgebra (ZMod q) P) =
      ∑ _k : π.ker, single 0 (Nat.card π.ker : ZMod q)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_single,
      nsmul_eq_mul, hu]
    rfl
  have : (1 - avgKer q π : AddMonoidAlgebra (ZMod q) P) =
      -∑ k : π.ker, single 0 (Nat.card π.ker : ZMod q)⁻¹ * (single (k : P) 1 - 1) := by
    calc (1 - avgKer q π : AddMonoidAlgebra (ZMod q) P)
        = ∑ _k : π.ker, single 0 (Nat.card π.ker : ZMod q)⁻¹ -
            ∑ k : π.ker, single (k : P) (Nat.card π.ker : ZMod q)⁻¹ := by
          rw [← h1, avgKer]
      _ = _ := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_sub, single_mul_single, zero_add, mul_one, mul_one, neg_sub]
  rw [this]
  exact neg_mem (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
    (single_sub_one_mem_span hgh _))

omit [DecidableEq P] in
/-- **(R1) in the group ring of `P`**: when the steps of the offsets generate `P`, modulo `3^j`
the elements `3 − b*`, `3 − b` and the idempotent `e` of a kernel of order prime to 3 generate
the unit ideal. (Three moves in characteristic three: `(U − 1)²` and `(V − 1)²` lie in
`(3, b, b*)`, and `1 − e` in the cube of the augmentation ideal.) -/
theorem one_mem_span_rowSum_avgKer {j : ℕ} {c : Fin 3 → P}
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤)
    (hK : Nat.Coprime (Nat.card π.ker) (3 ^ j)) :
    (1 : AddMonoidAlgebra (ZMod (3 ^ j)) P) ∈
      Ideal.span {3 - biadjStarElt (3 ^ j) c, 3 * 1 - biadjElt (3 ^ j) c, avgKer (3 ^ j) π} := by
  set β := biadjElt (3 ^ j) c
  set βs := biadjStarElt (3 ^ j) c
  set e := avgKer (3 ^ j) π
  set U : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (c 1 - c 0) 1
  set V : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (c 2 - c 0) 1
  set W : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (-(c 1 - c 0)) 1
  set Z : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (-(c 2 - c 0)) 1
  set x0 : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (c 0) 1
  set y0 : AddMonoidAlgebra (ZMod (3 ^ j)) P := single (-c 0) 1
  have hUW : U * W = 1 := by rw [single_mul_single, add_neg_cancel, mul_one]; rfl
  have hVZ : V * Z = 1 := by rw [single_mul_single, add_neg_cancel, mul_one]; rfl
  have hb' : y0 * βs = 1 + U + V := by
    show y0 * ∑ i, single (c i) 1 = _
    rw [Fin.sum_univ_three, mul_add, mul_add, single_mul_single,
      single_mul_single, single_mul_single, neg_add_cancel, neg_add_eq_sub, neg_add_eq_sub,
      mul_one]
    rfl
  have hb'' : x0 * β = 1 + W + Z := by
    show x0 * ∑ i, single (-c i) 1 = _
    rw [Fin.sum_univ_three, mul_add, mul_add, single_mul_single,
      single_mul_single, single_mul_single, add_neg_cancel, mul_one, ← sub_eq_add_neg,
      ← sub_eq_add_neg]
    simp only [W, Z, neg_sub]
    rfl
  set I : Ideal (AddMonoidAlgebra (ZMod (3 ^ j)) P) := Ideal.span {3, β, βs}
  have h3I : (3 : AddMonoidAlgebra (ZMod (3 ^ j)) P) ∈ I := Ideal.subset_span (by simp)
  have hβI : β ∈ I := Ideal.subset_span (by simp)
  have hβsI : βs ∈ I := Ideal.subset_span (by simp)
  have hb'I : 1 + U + V ∈ I := hb' ▸ Ideal.mul_mem_left _ _ hβsI
  have hb''I : 1 + W + Z ∈ I := hb'' ▸ Ideal.mul_mem_left _ _ hβI
  have hU2 : (U - 1) ^ 2 ∈ I := by
    have : (U - 1) ^ 2 = (U + 1) * (1 + U + V) - U * V * (1 + W + Z) - U * 3 := by
      linear_combination V * hUW + U * hVZ
    rw [this]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ hb'I) (Ideal.mul_mem_left _ _ hb''I))
      (Ideal.mul_mem_left _ _ h3I)
  have hV2 : (V - 1) ^ 2 ∈ I := by
    have : (V - 1) ^ 2 = (V + 1) * (1 + U + V) - U * V * (1 + W + Z) - V * 3 := by
      linear_combination V * hUW + U * hVZ
    rw [this]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ hb'I) (Ideal.mul_mem_left _ _ hb''I))
      (Ideal.mul_mem_left _ _ h3I)
  have hcop : Nat.Coprime (Nat.card π.ker) (3 ^ j) := hK
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 (one_sub_avgKer_mem_span (π := π) hconn hcop)
  have hidem : e * e = e := avgKer_mul_avgKer hcop
  have h1e : 1 - e ∈ I := by
    have : 1 - e = (U - 1) ^ 2 * (r ^ 3 * (U - 1) + 3 * r ^ 2 * s * (V - 1)) +
        (V - 1) ^ 2 * (3 * r * s ^ 2 * (U - 1) + s ^ 3 * (V - 1)) := by
      linear_combination
        (-((r * (U - 1) + s * (V - 1)) ^ 2 + (r * (U - 1) + s * (V - 1)) * (1 - e) +
          (1 - e) ^ 2)) * hrs - (2 - e) * hidem
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hU2) (Ideal.mul_mem_right _ _ hV2)
  set J : Ideal (AddMonoidAlgebra (ZMod (3 ^ j)) P) := Ideal.span {3 - βs, 3 * 1 - β, e}
  have hIJ : I ≤ J ⊔ Ideal.span {3} := by
    have h3 : (3 : AddMonoidAlgebra (ZMod (3 ^ j)) P) ∈ J ⊔ Ideal.span {3} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    refine Ideal.span_le.2 ?_
    rintro x (rfl | rfl | rfl)
    · exact h3
    · have : β = 3 * 1 - (3 * 1 - β) := by ring
      rw [this]
      exact sub_mem (by rw [mul_one]; exact h3) (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    · have : βs = 3 - (3 - βs) := by ring
      rw [this]
      exact sub_mem h3 (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
  have h1 : (1 : AddMonoidAlgebra (ZMod (3 ^ j)) P) ∈ J ⊔ Ideal.span {3} := by
    have : (1 : AddMonoidAlgebra (ZMod (3 ^ j)) P) = (1 - e) + e := by ring
    rw [this]
    exact add_mem (hIJ h1e) (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
  obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  have hnil : IsNilpotent (a * 3) := by
    refine ⟨j, ?_⟩
    rw [mul_pow, show (3 : AddMonoidAlgebra (ZMod (3 ^ j)) P) ^ j =
        ((3 ^ j : ℕ) : AddMonoidAlgebra (ZMod (3 ^ j)) P) by push_cast; rfl,
      ← map_natCast (algebraMap (ZMod (3 ^ j)) (AddMonoidAlgebra (ZMod (3 ^ j)) P)),
      ZMod.natCast_self, map_zero, mul_zero]
  have hk' : k = 1 - a * 3 := by rw [← hkt]; ring
  rw [Ideal.eq_top_of_isUnit_mem _ hk (hk' ▸ hnil.isUnit_one_sub)]
  exact Submodule.mem_top

end RowSum

/-! ### (R2)–(R3): the counts of `P` are those of `Q` times a common factor -/

section Counts

open AddMonoidAlgebra

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

theorem biadjStarElt_mul_add_noteElt (q : ℕ) (c : Fin 3 → P) :
    biadjStarElt q c * biadjElt q c + noteElt q c = 9 := by
  apply Algebra.leftMulMatrix_injective (gbasis q)
  have h := congrArg (Int.castRingHom (ZMod q)).mapMatrix (biadj_mul_add_lapNote c)
  rw [map_add, map_mul] at h
  simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [map_biadj, map_biadj_transpose, map_lapNote] at h
  change lmat q _ = lmat q _
  rw [map_add, map_mul, h, map_ofNat]
  ext a b
  simp [Matrix.map_apply, Matrix.ofNat_apply]

variable (q : ℕ) (π : P →+ Q)

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem map_noteElt (c : Fin 3 → P) :
    mapDomainRingHom (ZMod q) π (noteElt q c) = noteElt q (π ∘ c) := by
  rw [noteElt, noteElt, map_sub, map_nsmul, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapDomainRingHom_apply, mapDomain_single, map_neg, map_sub]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem map_biadjElt (c : Fin 3 → P) :
    mapDomainRingHom (ZMod q) π (biadjElt q c) = biadjElt q (π ∘ c) := by
  simp [biadjElt, map_sum, mapDomainRingHom_apply, mapDomain_single]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem map_biadjStarElt (c : Fin 3 → P) :
    mapDomainRingHom (ZMod q) π (biadjStarElt q c) = biadjStarElt q (π ∘ c) := by
  simp [biadjStarElt, map_sum, mapDomainRingHom_apply, mapDomain_single]

omit [Fintype Q] [DecidableEq Q] in
theorem index_note_eq (c : Fin 3 → P) :
    ((LinearMap.range (lapNote c).mulVecLin).toAddSubgroup ⊔ nsmulSubgroup (P → ℤ) q).index =
      (Ideal.span {noteElt q c}).toAddSubgroup.index := by
  rw [index_graphSub_eq, map_lapNote, index_range_lmat]

omit [Fintype Q] [DecidableEq Q] in
theorem index_triad_eq (c : Fin 3 → P) :
    ((LinearMap.range (lapTriad (3 : ℤ) (biadj c)).mulVecLin).toAddSubgroup ⊔
        nsmulSubgroup (P ⊕ P → ℤ) q).index =
      (Submodule.span (AddMonoidAlgebra (ZMod q) P)
        {(3, -biadjStarElt q c), (-biadjElt q c, 3)}).toAddSubgroup.index := by
  rw [index_graphSub_eq, map_lapTriad, index_range_fromBlocks]

omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] in
theorem closure_comp_eq_top {π : P →+ Q} (hπ : Function.Surjective π) {c : Fin 3 → P}
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    AddSubgroup.closure {(π ∘ c) 1 - (π ∘ c) 0, (π ∘ c) 2 - (π ∘ c) 0} = ⊤ := by
  have h := congrArg (AddSubgroup.map π) hconn
  rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective π hπ, Set.image_pair,
    map_sub, map_sub] at h
  exact h

/-- **The reduction to a quotient**: for a surjection `π : P → Q` whose kernel has order prime
to 3, and offsets whose steps generate `P`, the 3-power parts of both sandpile groups on `P` are
those on `Q` (offsets `π ∘ c`) times one common factor. -/
theorem exists_card_torsionBy_eq_mul (hπ : Function.Surjective π)
    (hK : Nat.Coprime (Nat.card π.ker) 3) (j : ℕ) {c : Fin 3 → P}
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    ∃ X : ℕ,
      Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapNote c)) ((3 ^ j : ℕ) : ℤ)) =
        Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapNote (π ∘ c)))
          ((3 ^ j : ℕ) : ℤ)) * X ∧
      Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)))
          ((3 ^ j : ℕ) : ℤ)) =
        Nat.card (AddSubgroup.torsionBy
          (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj (π ∘ c))))
            ((3 ^ j : ℕ) : ℤ)) * X := by
  have hKq : Nat.Coprime (Nat.card π.ker) (3 ^ j) := Nat.Coprime.pow_right j hK
  have hconnQ := closure_comp_eq_top hπ hconn
  have hq : 0 < 3 ^ j := by positivity
  set e := avgKer (3 ^ j) π
  have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, avgKer_mul_avgKer hKq, sub_self]
  have h1 : (1 : AddMonoidAlgebra (ZMod (3 ^ j)) P) * (1 - e) + 1 * e = 1 := by ring
  refine ⟨(Ideal.span {e, noteElt (3 ^ j) c}).toAddSubgroup.index, ?_, ?_⟩
  · have hP := card_torsionBy_lapNote_mul_eq_index c hconn (3 ^ j)
    have hQ := card_torsionBy_lapNote_mul_eq_index (π ∘ c) hconnQ (3 ^ j)
    rw [index_note_eq] at hP hQ
    have split := index_span_pair_mul (noteElt (3 ^ j) c) h1
    rw [h0, Ideal.span_insert_zero, index_span_one_sub_avgKer hπ hKq, map_noteElt] at split
    refine Nat.eq_of_mul_eq_mul_right hq ?_
    rw [hP, split, ← hQ]
    ring
  · have hP := card_torsionBy_lapTriad_mul_eq_index c hconn (3 ^ j)
    have hQ := card_torsionBy_lapTriad_mul_eq_index (π ∘ c) hconnQ (3 ^ j)
    rw [index_triad_eq] at hP hQ
    have split := index_triad_split h1 (biadjStarElt (3 ^ j) c) (biadjElt (3 ^ j) c) 1
      (one_mem_span_rowSum_avgKer hconn hKq)
    have hneg : biadjStarElt (3 ^ j) c * biadjElt (3 ^ j) c - 9 * 1 = -noteElt (3 ^ j) c := by
      rw [← biadjStarElt_mul_add_noteElt (3 ^ j) c]; ring
    rw [h0, Prod.mk_zero_zero, Submodule.span_insert_zero, Submodule.span_insert_zero, mul_one,
      index_span_quad_one_sub_avgKer hπ hKq, hneg, Ideal.span_insert, Ideal.span_singleton_neg,
      ← Ideal.span_insert] at split
    simp only [RingHom.coe_prodMap, Prod.map, map_ofNat, map_neg, map_biadjElt,
      map_biadjStarElt] at split
    refine Nat.eq_of_mul_eq_mul_right hq ?_
    rw [hP, split, ← hQ]
    ring

end Counts

/-! ### Moving the shape along an isomorphism of the groups of notes -/

section Transport

variable {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

theorem tripledM_submatrix {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] {L : Matrix ι ι ℤ} {M : Matrix κ κ ℤ} (e : ι' ≃ ι) (e' : κ' ≃ κ)
    (h : TripledM L M) : TripledM (L.submatrix e e) (M.submatrix e' e') := by
  obtain ⟨f, hf, hq⟩ := h
  set EL := Matrix.intCriticalGroupEquivSubmatrix e L
  set EM := Matrix.intCriticalGroupEquivSubmatrix e' M
  refine ⟨EM.symm.toAddMonoidHom.comp (f.comp EL.toAddMonoidHom),
    EM.symm.injective.comp (hf.comp EL.injective), ?_⟩
  rw [← hq]
  refine (Nat.card_congr (QuotientAddGroup.congr _ _ EM.symm ?_).toEquiv).symm
  rw [AddMonoidHom.range_comp, AddMonoidHom.range_comp,
    (AddMonoidHom.range_eq_top (f := EL.toAddMonoidHom)).2 EL.surjective,
    ← AddMonoidHom.range_eq_map]
  rfl

omit [Fintype P] [Fintype Q] in
theorem shift_map (e : P ≃+ Q) (s : P) :
    shift (e s) = (shift s).submatrix e.symm e.symm := by
  ext a b
  rw [Matrix.submatrix_apply, shift_apply, shift_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, map_add, AddEquiv.symm_apply_apply]
  · rw [← e.apply_symm_apply b, h, map_add, AddEquiv.apply_symm_apply]

omit [Fintype P] [Fintype Q] in
theorem lapNote_map (e : P ≃+ Q) (c : Fin 3 → P) :
    lapNote (e ∘ c) = (lapNote c).submatrix e.symm e.symm := by
  ext a b
  simp only [lapNote, Function.comp_apply, ← map_sub, shift_map, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.symm.injective.eq_iff]

omit [Fintype P] [Fintype Q] in
theorem biadj_map (e : P ≃+ Q) (c : Fin 3 → P) :
    biadj (e ∘ c) = (biadj c).submatrix e.symm e.symm := by
  ext a b
  simp only [biadj, Function.comp_apply, shift_map, Matrix.sum_apply, Matrix.submatrix_apply]

theorem lapTriad_submatrix {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (B : Matrix ι ι ℤ) (e : ι' ≃ ι) :
    lapTriad (3 : ℤ) (B.submatrix e e) =
      (lapTriad (3 : ℤ) B).submatrix (Equiv.sumCongr e e) (Equiv.sumCongr e e) := by
  ext (a | a) (b | b) <;>
    simp [lapTriad, Matrix.ofNat_apply, e.injective.eq_iff]

/-- **Moving the shape**: an isomorphism of the groups of notes carries the conclusion along. -/
theorem tripled_map (e : P ≃+ Q) {c : Fin 3 → P} (h : Tripled c) : Tripled (e ∘ c) := by
  unfold Tripled at h ⊢
  rw [lapNote_map, biadj_map]
  have := tripledM_submatrix e.symm.toEquiv (Equiv.sumCongr e.symm.toEquiv e.symm.toEquiv) h
  rw [← lapTriad_submatrix] at this
  exact this

end Transport

/-! ### The theorem -/

section Final

omit [DecidableEq P] in
/-- A finite abelian group whose order is prime to `p` has no element of order `p`, so the
elements killed by the `p'`-part `m` of `|P|` form a subgroup of order prime to `p`. -/
theorem coprime_card_torsionBy {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    Nat.Coprime (Nat.card (AddSubgroup.torsionBy P (m : ℤ))) p := by
  refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd => ?_)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ :=
    exists_prime_addOrderOf_dvd_card' (G := AddSubgroup.torsionBy P (m : ℤ)) p hdvd
  exact hm (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (AddSubgroup.torsionBy.nsmul x))

/-- **Conjecture C for every finite abelian group** (pattern 3, ours): on any finite abelian
group of notes `P`, for offsets whose steps generate `P`, the notes' sandpile group embeds in the
triads' sandpile group with a quotient of order 3. The proof divides `P` by the elements killed
by the part `m` of `|P|` prime to 3, which leaves a 3-group `Q`: there the statement is
`oneFactorTripled` when `Q` is cyclic and `sandpile_h2` when it is not, and the counts of `P`
are those of `Q` times one common factor (`exists_card_torsionBy_eq_mul`). -/
theorem tripled_of_closure_eq_top {c : Fin 3 → P}
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) : Tripled c := by
  classical
  obtain ⟨a, m, hm, hcard⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := P)).ne' 3 (by norm_num)
  set K := AddSubgroup.torsionBy P (m : ℤ)
  let π : P →+ P ⧸ K := QuotientAddGroup.mk' K
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hKπ : Nat.Coprime (Nat.card π.ker) 3 := by
    rw [QuotientAddGroup.ker_mk']
    exact coprime_card_torsionBy Nat.prime_three hm
  let : Fintype (P ⧸ K) := Fintype.ofFinite _
  have hQ3 (y : P ⧸ K) : 3 ^ a • y = 0 := by
    obtain ⟨x, rfl⟩ := hπ y
    rw [← map_nsmul]
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.torsionBy.nsmul_iff.2 ?_)
    rw [smul_smul, mul_comm, ← hcard, card_nsmul_eq_zero']
  have hn : Nat.card (P ⧸ K) = 3 ^ (Nat.card (P ⧸ K)).primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_
    have : Fact d.Prime := ⟨hd⟩
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' d hdvd
    have h3 := addOrderOf_dvd_of_nsmul_eq_zero (hQ3 y)
    rw [hy] at h3
    exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).1 (hd.dvd_of_dvd_pow h3)
  have hconnQ := closure_comp_eq_top hπ hconn
  have hTQ : Tripled (π ∘ c) := by
    by_cases hcyc : IsAddCyclic (P ⧸ K)
    · let e := zmodAddCyclicAddEquiv hcyc
      have : NeZero (Nat.card (P ⧸ K)) := ⟨Nat.card_pos.ne'⟩
      have hconn' := closure_comp_eq_top (π := e.symm.toAddMonoidHom) e.symm.surjective hconnQ
      have := tripled_map e (oneFactorTripled (Nat.card (P ⧸ K)) _ hconn')
      convert this using 2
      funext i
      simp
    · obtain ⟨_, _, _, _, f, hf, hq⟩ := sandpile_h2 hn hcyc hconnQ
      have := tripled_add _ ((π ∘ c) 0)
        (⟨f, hf, hq⟩ : Tripled ![0, (π ∘ c) 1 - (π ∘ c) 0, (π ∘ c) 2 - (π ∘ c) 0])
      convert this using 1
      funext i
      fin_cases i <;> simp
  obtain ⟨f, hf, hq⟩ := hTQ
  have := Matrix.finite_intCriticalGroup (lapTriad (3 : ℤ) (biadj (π ∘ c)))
  obtain ⟨b, hb⟩ := exists_card_torsionBy_mul_eq_of_index_eq_prime Nat.prime_three f hf hq
  have := Matrix.finite_intCriticalGroup (lapTriad (3 : ℤ) (biadj c))
  have := Matrix.finite_intCriticalGroup (lapNote c)
  have hL : (biadj c)ᵀ * biadj c + lapNote c = ((3 : ℤ) * 3) • 1 := by
    rw [biadj_mul_add_lapNote, ← Nat.cast_smul_eq_nsmul ℤ]
    norm_num
  refine exists_injective_index_three b (fun j => ?_)
    (fun q k hq hq3 => ulmInvariant_eq_of_card_torsionBy_eq q (fun j => ?_) k)
  · obtain ⟨X, hX1, hX2⟩ := exists_card_torsionBy_eq_mul π hπ hKπ j hconn
    rw [hX1, hX2, mul_right_comm, hb j, mul_right_comm]
  · have hcop : IsCoprime (3 : ℤ) ((q ^ j : ℕ) : ℤ) := by
      have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (Ne.symm hq3)
      exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right j h3q)
    exact natCard_criticalGroup_nsmul_eq 3 (biadj c) (lapNote c) hL (q ^ j) hcop

end Final

/-- **`OneFactorTripled` on every finite abelian group of notes**, written out. -/
theorem oneFactorTripled_of_addCommGroup (P : Type*) [AddCommGroup P] [Fintype P]
    [DecidableEq P] (c : Fin 3 → P) (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    ∃ f : Matrix.intCriticalGroup (lapNote c) →+
        Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)),
      Function.Injective f ∧
        Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)) ⧸ f.range) = 3 :=
  tripled_of_closure_eq_top hconn

end Sandpile
