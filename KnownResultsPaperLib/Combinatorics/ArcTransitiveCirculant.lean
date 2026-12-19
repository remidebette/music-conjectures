module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicClassification
public import KnownResultsPaperLib.Algebra.SchurRing.PermGroup
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.TensorProduct

/-!
# Arc-transitive circulants

A *circulant* is the Cayley digraph of a subset `S` of a finite cyclic group `G`: its vertices are
the elements of `G`, with an arc from `x` to `y` when `x⁻¹ * y ∈ S`. It is *arc-transitive* when its
automorphisms act transitively on its arcs. A connected circulant without loops is arc-transitive
exactly when it has one of four shapes (`Digraph.isArcTransitive_cayley_iff_of_isCyclic`):

* it is complete;
* `S` is the orbit of a generator under a group of automorphisms of `G`;
* it is the tensor product of two smaller connected arc-transitive circulants of coprime orders;
* it is a smaller connected arc-transitive circulant in which each vertex is replaced by `d ≥ 2`
  vertices without arcs between them (a lexicographic product by an empty digraph).

The proof reads the classification of the Schur rings over `G`
(`Algebra.SchurRing.isTraditional_of_isCyclic`) on the Schur ring of the automorphism group of the
digraph, of which `S` is a basic set.

**Sources.** I. Kovács, "Classifying arc-transitive circulants", J. Algebraic Combin. 20 (2004)
353–358, Theorem 1, p. 354, and Theorem 4, p. 355; also C. H. Li, "Permutation groups with a cyclic
regular subgroup and arc transitive circulants", J. Algebraic Combin. 21 (2005) 131–136. Kovács's
second shape asks that the translations be normal in the automorphism group, and one factor of the
third is a complete digraph; here the second shape is wider, and the third allows any two factors.
His statement is `Digraph.isArcTransitive_cayley_iff_kovacs`, in `NormalCirculant.lean`. The Lean
rests on PaperLib's Schur rings and digraphs (`PaperLib/Algebra/SchurRing/`,
`PaperLib/Combinatorics/Digraph/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset Algebra.SchurRing

namespace Digraph

/-! ### Each of the four shapes is arc-transitive -/

section Converse

variable {V W : Type*}

theorem IsArcTransitive.of_iso {D : Digraph V} {E : Digraph W} (hE : E.IsArcTransitive)
    (e : D.Iso E) : D.IsArcTransitive := by
  intro u v u' v' h h'
  obtain ⟨f, h1, h2⟩ := hE (e.map_rel_iff.mpr h) (e.map_rel_iff.mpr h')
  exact ⟨(e.trans f).trans e.symm, by simp [h1], by simp [h2]⟩

theorem IsArcTransitive.tensorProd {D : Digraph V} {E : Digraph W} (hD : D.IsArcTransitive)
    (hE : E.IsArcTransitive) : (D.tensorProd E).IsArcTransitive := by
  intro u v u' v' h h'
  obtain ⟨e, h1, h2⟩ := hD h.1 h'.1
  obtain ⟨f, h3, h4⟩ := hE h.2 h'.2
  exact ⟨⟨e.toEquiv.prodCongr f.toEquiv, and_congr e.map_rel_iff f.map_rel_iff⟩,
    Prod.ext h1 h3, Prod.ext h2 h4⟩

/-- Replacing each vertex of a loopless arc-transitive digraph by a set without arcs gives an
arc-transitive digraph. -/
theorem IsArcTransitive.lexProd_bot {D : Digraph V} (hD : D.IsArcTransitive)
    (hl : ∀ v, ¬ D.Adj v v) : (D.lexProd (⊥ : Digraph W)).IsArcTransitive := by
  classical
  rintro ⟨u, a⟩ ⟨v, b⟩ ⟨u', a'⟩ ⟨v', b'⟩ h h'
  have hadj : ∀ p q : V × W, (D.lexProd (⊥ : Digraph W)).Adj p q ↔ D.Adj p.1 q.1 := fun p q => by
    simp
  rw [hadj] at h h'
  obtain ⟨e, h1, h2⟩ := hD h h'
  have hne : v ≠ u := by rintro rfl; exact hl _ h
  let f : V → Equiv.Perm W := fun x => if x = u then Equiv.swap a a' else Equiv.swap b b'
  refine ⟨⟨(Equiv.prodShear e.toEquiv f), ?_⟩, Prod.ext h1 ?_, Prod.ext h2 ?_⟩
  · intro p q
    rw [hadj, hadj]
    exact e.map_rel_iff
  · change f u a = a'
    simp [f]
  · change f v b = b'
    simp [f, hne]

variable {G : Type*} [Group G]

theorem isArcTransitive_cayley_compl_one : (cayley G ({1}ᶜ : Set G)).IsArcTransitive := by
  classical
  intro u v u' v' h h'
  have hadj : ∀ {x y : G}, (cayley G ({1}ᶜ : Set G)).Adj x y ↔ x ≠ y := fun {x y} => by
    simp [inv_mul_eq_one]
  rw [hadj] at h h'
  let e : Equiv.Perm G := Equiv.swap (Equiv.swap u u' v) v' * Equiv.swap u u'
  refine ⟨⟨e, fun {a b} => by rw [hadj, hadj, e.injective.ne_iff]⟩, ?_, ?_⟩
  · change Equiv.swap (Equiv.swap u u' v) v' (Equiv.swap u u' u) = u'
    have h1 : Equiv.swap u u' u = u' := Equiv.swap_apply_left _ _
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h2 => h ((Equiv.swap u u').injective (h1.trans h2))) h'
  · exact Equiv.swap_apply_left _ _

/-- The Cayley digraph of an orbit of automorphisms is arc-transitive. -/
theorem isArcTransitive_cayley_orbit (K : Subgroup (MulAut G)) (g : G) :
    (cayley G {h | ∃ σ ∈ K, σ g = h}).IsArcTransitive := by
  rintro u v u' v' ⟨σ, hσ, h1⟩ ⟨τ, hτ, h2⟩
  let ρ : MulAut G := τ * σ⁻¹
  have hρ : ρ ∈ K := K.mul_mem hτ (K.inv_mem hσ)
  have h3 : ρ (u⁻¹ * v) = u'⁻¹ * v' := by rw [← h1, ← h2]; simp [ρ]
  have hρS : ∀ x, ρ x ∈ {h | ∃ σ ∈ K, σ g = h} ↔ x ∈ {h | ∃ σ ∈ K, σ g = h} := fun x =>
    ⟨fun ⟨σ, hσ, h⟩ => ⟨ρ⁻¹ * σ, K.mul_mem (K.inv_mem hρ) hσ, by simp [h]⟩,
      fun ⟨σ, hσ, h⟩ => ⟨ρ * σ, K.mul_mem hρ hσ, by simp [h]⟩⟩
  refine ⟨⟨((Equiv.mulLeft u⁻¹).trans ρ.toEquiv).trans (Equiv.mulLeft u'), fun {a b} => ?_⟩,
    ?_, ?_⟩
  · rw [cayley_adj, cayley_adj, ← hρS (a⁻¹ * b)]
    change (u' * ρ (u⁻¹ * a))⁻¹ * (u' * ρ (u⁻¹ * b)) ∈ _ ↔ _
    rw [map_mul, map_mul, map_mul]
    simp [mul_assoc]
  · change u' * ρ (u⁻¹ * u) = u'
    simp
  · change u' * ρ (u⁻¹ * v) = v'
    rw [h3, mul_inv_cancel_left]

end Converse

/-! ### Reading a Schur ring on a digraph -/

section Read

variable {G : Type*} [Group G] [Finite G]

/-- The Schur ring of the automorphism group of the Cayley digraph of `S`. -/
noncomputable abbrev cayleySchurRing (S : Set G) : Algebra.SchurRing ℚ G :=
  ofPermGroup ℚ _ (_root_.SchurRing.leftMulSubgroup_le_cayleyDigraphAut S)

theorem mem_cayleySchurRing_basicSet {S : Set G} (hS : (cayley G S).IsArcTransitive) {s : G}
    (hs : s ∈ S) (x : G) : x ∈ (cayleySchurRing S).basicSet s ↔ x ∈ S := by
  rw [← mem_coe, basicSet_ofPermGroup_eq hS hs]

/-- If the Schur ring of an arc-transitive Cayley digraph is a tensor product, the digraph is the
tensor product of two Cayley digraphs of the same kind. -/
theorem exists_factors {S : Set G} (hgen : Subgroup.closure S = ⊤)
    (hS : (cayley G S).IsArcTransitive) {s : G} (hs : s ∈ S)
    (h : (cayleySchurRing S).IsTensorProduct) :
    ∃ (H K : Subgroup G) (S₁ : Set H) (S₂ : Set K) (e : H × K ≃* G), H ≠ ⊥ ∧ K ≠ ⊥ ∧
      (cayleySchurRing S).IsASubgroup H ∧ (cayleySchurRing S).IsASubgroup K ∧
      (∀ p, e p = p.1 * p.2) ∧ (∀ p : H × K, e p ∈ S ↔ p.1 ∈ S₁ ∧ p.2 ∈ S₂) ∧
      ((cayleySchurRing S).IsASet (Subtype.val '' S₁) ∧ Subgroup.closure S₁ = ⊤ ∧ 1 ∉ S₁ ∧
        (cayley H S₁).IsArcTransitive) ∧
      ((cayleySchurRing S).IsASet (Subtype.val '' S₂) ∧ Subgroup.closure S₂ = ⊤ ∧ 1 ∉ S₂ ∧
        (cayley K S₂).IsArcTransitive) := by
  have hmem := mem_cayleySchurRing_basicSet hS hs
  set A := cayleySchurRing S
  obtain ⟨H, K, hHA, hKA, e, hH1, hK1, he, hAe⟩ := h
  set h := (e.symm s).1
  set k := (e.symm s).2
  let S₁ : Set H := {x | (x : G) ∈ A.basicSet h}
  let S₂ : Set K := {x | (x : G) ∈ A.basicSet k}
  have hSe : ∀ p : H × K, e p ∈ S ↔ p.1 ∈ S₁ ∧ p.2 ∈ S₂ := by
    intro p
    rw [← hmem, hAe, mapEquiv_basicSet, mem_map_equiv, tensorProd_basicSet, mem_product]
    change (e.symm (e p)).1 ∈ _ ∧ (e.symm (e p)).2 ∈ _ ↔ _
    rw [e.symm_apply_apply]
    change _ ↔ (p.1 : G) ∈ A.basicSet (h : G) ∧ (p.2 : G) ∈ A.basicSet (k : G)
    rw [← A.restrict_basicSet hHA, ← A.restrict_basicSet hKA]
    simp [h, k]
  have hgen1 : Subgroup.closure S₁ = ⊤ := by
    have h2 : Subgroup.closure S ≤ (Subgroup.closure S₁).comap
        ((MonoidHom.fst H K).comp e.symm.toMonoidHom) := by
      refine (Subgroup.closure_le _).mpr fun x hx => Subgroup.subset_closure ?_
      exact ((hSe (e.symm x)).mp (by rwa [e.apply_symm_apply])).1
    refine _root_.eq_top_iff.mpr fun x _ => ?_
    have h3 : (e.symm (e (x, 1))).1 ∈ Subgroup.closure S₁ := h2 (hgen ▸ Subgroup.mem_top _)
    rwa [e.symm_apply_apply] at h3
  have hgen2 : Subgroup.closure S₂ = ⊤ := by
    have h2 : Subgroup.closure S ≤ (Subgroup.closure S₂).comap
        ((MonoidHom.snd H K).comp e.symm.toMonoidHom) := by
      refine (Subgroup.closure_le _).mpr fun x hx => Subgroup.subset_closure ?_
      exact ((hSe (e.symm x)).mp (by rwa [e.apply_symm_apply])).2
    refine _root_.eq_top_iff.mpr fun x _ => ?_
    have h3 : (e.symm (e (1, x))).2 ∈ Subgroup.closure S₂ := h2 (hgen ▸ Subgroup.mem_top _)
    rwa [e.symm_apply_apply] at h3
  -- a basic set that generates a subgroup other than `1` does not contain `1`
  have hone : ∀ {L : Subgroup G} (l : L), L ≠ ⊥ →
      Subgroup.closure {x : L | (x : G) ∈ A.basicSet l} = ⊤ →
      (1 : L) ∉ {x : L | (x : G) ∈ A.basicSet l} := by
    intro L l hL hgl h3
    have h4 : A.basicSet (l : G) = {1} := by
      rw [← A.basicSet_eq_of_mem (A.basicSet_mem l) h3]; exact A.basicSet_one
    have h5 : {x : L | (x : G) ∈ A.basicSet l} ⊆ {1} := fun x hx => by
      have h6 : (x : G) ∈ A.basicSet (l : G) := hx
      rw [h4, mem_singleton] at h6
      exact Subtype.ext h6
    have h7 : (⊤ : Subgroup L) = ⊥ := by
      rw [← hgl]; exact Subgroup.closure_eq_bot_iff.mpr h5
    refine hL ((Subgroup.eq_bot_iff_forall L).mpr fun x hx => ?_)
    have h8 : (⟨x, hx⟩ : L) ∈ (⊥ : Subgroup L) := h7 ▸ Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_bot.mp h8)
  have hset : ∀ {L : Subgroup G}, A.IsASubgroup L → ∀ l : L,
      A.IsASet (Subtype.val '' {x : L | (x : G) ∈ A.basicSet l}) := by
    rintro L hL l _ ⟨x, hx, rfl⟩ y hy
    have hxy : y ∈ A.basicSet (l : G) := by
      rw [← A.basicSet_eq_of_mem (A.basicSet_mem l) hx]
      exact hy
    exact ⟨⟨y, hL l l.2 hxy⟩, hxy, rfl⟩
  exact ⟨H, K, S₁, S₂, e, hH1, hK1, hHA, hKA, fun p => he p.1 p.2, hSe,
    ⟨hset hHA h, hgen1, hone h hH1 hgen1, isArcTransitive_cayley_subgroup hHA _⟩,
    ⟨hset hKA k, hgen2, hone k hK1 hgen2, isArcTransitive_cayley_subgroup hKA _⟩⟩

/-- If `S` is a union of cosets of a normal subgroup `H` that is a union of basic sets, the Cayley
digraph of `S` is that of `G ⧸ H` with each vertex replaced by vertices without arcs. -/
theorem exists_lexProd {S : Set G} (hgen : Subgroup.closure S = ⊤) (h1 : 1 ∉ S)
    (hS : (cayley G S).IsArcTransitive) {s : G} (hs : s ∈ S) {H : Subgroup G} [H.Normal]
    (hHA : (cayleySchurRing S).IsASubgroup H) (hper : ∀ x ∈ S, ∀ h ∈ H, x * h ∈ S) :
    ∃ T : Set (G ⧸ H), H ≠ ⊤ ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ H) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley (G ⧸ H) T).lexProd (⊥ : Digraph H))) := by
  have hmkS : ∀ x : G, (QuotientGroup.mk x : G ⧸ H) ∈ (QuotientGroup.mk '' S : Set (G ⧸ H)) ↔
      x ∈ S := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => by simpa using hper y hy _ (QuotientGroup.eq.mp hyx),
      fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨QuotientGroup.mk '' S,
    fun h => h1 (by simpa using hper s hs s⁻¹ (h ▸ Subgroup.mem_top _)),
    ⟨?_, fun h => ?_, ?_⟩, ⟨⟨Subgroup.groupEquivQuotientProdSubgroup, fun {a b} => ?_⟩⟩⟩
  · have h2 := (QuotientGroup.mk' H).map_closure S
    rw [hgen, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)] at h2
    exact h2.symm
  · exact h1 ((hmkS 1).mp h)
  · rw [← basicSet_ofPermGroup_eq (F := ℚ) hS hs]
    exact isArcTransitive_cayley_quotient hHA s
  · have h2 : ∀ x : G, (Subgroup.groupEquivQuotientProdSubgroup (s := H) x).1 =
        QuotientGroup.mk x := fun _ => rfl
    rw [cayley_adj, ← hmkS, lexProd_adj, h2, h2, cayley_adj]
    simp

end Read

/-! ### The four shapes -/

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- **Classification of arc-transitive circulants.** A connected Cayley digraph without loops of a
finite cyclic group is arc-transitive if and only if it is complete, its connection set is the orbit
of a generator under a group of automorphisms, it is the tensor product of two smaller connected
arc-transitive circulants of coprime orders, or it is the lexicographic product of a smaller
connected arc-transitive circulant and an empty digraph. -/
theorem isArcTransitive_cayley_iff_of_isCyclic {S : Set G} (hgen : Subgroup.closure S = ⊤)
    (h1 : 1 ∉ S) : (cayley G S).IsArcTransitive ↔
    S = {1}ᶜ ∨
    (∃ (K : Subgroup (MulAut G)) (g : G), Subgroup.zpowers g = ⊤ ∧ S = {h | ∃ σ ∈ K, σ g = h}) ∨
    (∃ (H K : Subgroup G) (S₁ : Set H) (S₂ : Set K), H ≠ ⊥ ∧ K ≠ ⊥ ∧
      (Nat.card H).Coprime (Nat.card K) ∧
      (Subgroup.closure S₁ = ⊤ ∧ 1 ∉ S₁ ∧ (cayley H S₁).IsArcTransitive) ∧
      (Subgroup.closure S₂ = ⊤ ∧ 1 ∉ S₂ ∧ (cayley K S₂).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley H S₁).tensorProd (cayley K S₂)))) ∨
    ∃ (H : Subgroup G) (T : Set (G ⧸ H)), H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ H) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley (G ⧸ H) T).lexProd (⊥ : Digraph H))) := by
  constructor
  swap
  · rintro (rfl | ⟨K, g, -, rfl⟩ | ⟨H, K, S₁, S₂, -, -, -, ⟨-, -, h2⟩, ⟨-, -, h3⟩, ⟨e⟩⟩ |
      ⟨H, T, -, -, ⟨-, h2, h3⟩, ⟨e⟩⟩)
    · exact isArcTransitive_cayley_compl_one
    · exact isArcTransitive_cayley_orbit K g
    · exact (h2.tensorProd h3).of_iso e
    · exact (h3.lexProd_bot fun v => by rwa [cayley_adj, inv_mul_cancel]).of_iso e
  intro hS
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
    refine Or.inr (Or.inl ⟨K, s, top_le_iff.mp (hgen ▸ (Subgroup.closure_le _).mpr ?_), hSK⟩)
    rw [hSK]
    rintro _ ⟨σ, -, rfl⟩
    exact IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr (MulEquiv.orderOf_eq σ s).dvd
  · obtain ⟨H, K, S₁, S₂, e, hH1, hK1, -, -, he, hSe, ⟨-, h2⟩, ⟨-, h3⟩⟩ :=
      exists_factors hgen hS hs h
    refine Or.inr (Or.inr (Or.inl ⟨H, K, S₁, S₂, hH1, hK1,
      IsCyclic.coprime_card_of_inf_eq_bot ?_, h2, h3, ⟨⟨e.symm.toEquiv, fun {a b} => ?_⟩⟩⟩))
    · refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
      have h2 : e (⟨x, hx.1⟩, 1) = e (1, ⟨x, hx.2⟩) := by rw [he, he]; simp
      exact congrArg Subtype.val (Prod.ext_iff.mp (e.injective h2)).1
    · rw [cayley_adj, ← e.apply_symm_apply (a⁻¹ * b), hSe, map_mul, map_inv]
      rfl
  · obtain ⟨H, L, hH1, hHL, hL, -, hHA, hLA, hper⟩ := h
    have hSL : ∀ x ∈ S, x ∉ L := by
      intro x hx hxL
      refine hL (top_le_iff.mp (hgen ▸ (Subgroup.closure_le L).mpr fun y hy => ?_))
      refine hLA x hxL ?_
      rw [mem_coe, Algebra.SchurRing.basicSet_eq_of_mem _ (Algebra.SchurRing.basicSet_mem _ s)
        ((hmem x).mpr hx)]
      exact (hmem y).mpr hy
    obtain ⟨T, hT⟩ := exists_lexProd hgen h1 hS hs hHA fun x hx y hy => by
      have h2 := hper x (hSL x hx) _ hy
      rwa [Algebra.SchurRing.basicSet_eq_of_mem _ (Algebra.SchurRing.basicSet_mem _ s)
        ((hmem x).mpr hx), hmem] at h2
    exact Or.inr (Or.inr (Or.inr ⟨H, T, hH1, hT⟩))

end Digraph
