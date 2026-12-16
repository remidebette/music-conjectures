module

public import KnownResultsPaperLib.Combinatorics.NormalCirculant

/-!
# The list of the arc-transitive circulants

Every connected arc-transitive circulant is, up to isomorphism, a tensor product
`K (n 1) ⊗ ... ⊗ K (n k) ⊗ (Γ₀ lex E m)`, and conversely
(`Digraph.isArcTransitive_cayley_iff_isListedCirculant`). Here

* `K (n i)` is the complete digraph on `n i > 3` vertices, and `k` may be `0`;
* `E m` is the digraph on `m ≥ 1` vertices without arcs, and `lex` is the lexicographic product;
* `Γ₀` is a connected circulant that is complete, or that is normal with the orbit of a generator
  under a group of automorphisms as its connection set, not a union of cosets of a subgroup `≠ 1`;
* the numbers `n 1`, ..., `n k` and the order `n₀` of `Γ₀` are pairwise coprime, and the order of
  the circulant is `n 1 * ... * n k * n₀ * m`.

The tensor product of the complete digraphs is written `Digraph.completeTensor n`: its vertices are
the families `f` with `f i < n i`, with an arc from `f` to `g` when `f i ≠ g i` for every `i`.

**Sources.** I. Kovács, "Classifying arc-transitive circulants", J. Algebraic Combin. 20 (2004)
353–358, Theorem 4, p. 355. He describes the second kind of `Γ₀` by two conditions on the group of
automorphisms; here they are replaced by what they mean for the digraph, normality and the absence
of periods. The proof applies his Theorem 1 (`Digraph.isArcTransitive_cayley_iff_kovacs`)
repeatedly.
-/

@[expose] public section

namespace Digraph

universe u

/-- The tensor product of the complete digraphs on `n i` vertices. -/
def completeTensor {k : ℕ} (n : Fin k → ℕ) : Digraph (∀ i, Fin (n i)) where
  Adj f g := ∀ i, f i ≠ g i

theorem completeTensor_adj {k : ℕ} {n : Fin k → ℕ} {f g : ∀ i, Fin (n i)} :
    (completeTensor n).Adj f g ↔ ∀ i, f i ≠ g i := Iff.rfl

/-- The tensor product of complete digraphs is arc-transitive. -/
theorem isArcTransitive_completeTensor {k : ℕ} (n : Fin k → ℕ) :
    (completeTensor n).IsArcTransitive := by
  intro u v u' v' h h'
  have key : ∀ i, ∃ e : Equiv.Perm (Fin (n i)), e (u i) = u' i ∧ e (v i) = v' i := fun i => by
    let e := Equiv.swap (u i) (u' i)
    have h1 : e (u i) = u' i := Equiv.swap_apply_left _ _
    refine ⟨Equiv.swap (e (v i)) (v' i) * e, ?_, Equiv.swap_apply_left _ _⟩
    change Equiv.swap _ _ (e (u i)) = _
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne (fun h2 => h i (e.injective (h1.trans h2))) (h' i)
  choose e he he' using key
  exact ⟨⟨Equiv.piCongrRight e, forall_congr' fun i => (e i).injective.ne_iff⟩, funext he,
    funext he'⟩

section Iso

variable {V W X : Type*}

theorem lexProd_bot_adj {D : Digraph V} {p q : V × W} :
    (D.lexProd (⊥ : Digraph W)).Adj p q ↔ D.Adj p.1 q.1 := by simp

/-- Two lexicographic products by empty digraphs make one, also next to a tensor factor. -/
theorem nonempty_iso_lexProd {U : Type*} {A : Digraph U} {P : Digraph V} {Γ : Digraph W} {m l : ℕ}
    (h : Nonempty (A.Iso (P.tensorProd (Γ.lexProd (⊥ : Digraph (Fin m)))))) [Finite X]
    (hl : Nat.card X = l) : Nonempty ((A.lexProd (⊥ : Digraph X)).Iso
      (P.tensorProd (Γ.lexProd (⊥ : Digraph (Fin (m * l)))))) := by
  obtain ⟨e⟩ := h
  let c : Fin m × X ≃ Fin (m * l) :=
    ((Equiv.refl _).prodCongr (Finite.equivFinOfCardEq hl)).trans finProdFinEquiv
  let E : U × X ≃ V × (W × Fin (m * l)) :=
    (e.toEquiv.prodCongr (Equiv.refl X)).trans ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl V).prodCongr ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl W).prodCongr c))))
  refine ⟨⟨E, fun {a b} => ?_⟩⟩
  rw [lexProd_bot_adj, ← e.map_rel_iff]
  exact and_congr Iff.rfl (lexProd_bot_adj.trans lexProd_bot_adj.symm)

/-- A complete digraph joins a tensor product of complete digraphs. -/
theorem nonempty_iso_cons {U D : Type*} [Finite D] {A : Digraph U} {k d : ℕ} {n : Fin k → ℕ}
    {X : Digraph W} {C : Digraph D} (hC : ∀ a b, C.Adj a b ↔ a ≠ b) (hd : Nat.card D = d)
    (h : Nonempty (A.Iso ((completeTensor n).tensorProd X))) :
    Nonempty ((C.tensorProd A).Iso
      ((completeTensor (Fin.cons d n : Fin (k + 1) → ℕ)).tensorProd X)) := by
  obtain ⟨e⟩ := h
  let c : D ≃ Fin d := Finite.equivFinOfCardEq hd
  let E : D × U ≃ (∀ i, Fin ((Fin.cons d n : Fin (k + 1) → ℕ) i)) × W :=
    (c.prodCongr e.toEquiv).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((Fin.consEquiv fun i => Fin ((Fin.cons d n : Fin (k + 1) → ℕ) i)).prodCongr (Equiv.refl W)))
  refine ⟨⟨E, fun {a b} => ?_⟩⟩
  have h2 : (∀ i, (E a).1 i ≠ (E b).1 i) ↔
      c a.1 ≠ c b.1 ∧ ∀ i, (e a.2).1 i ≠ (e b.2).1 i := Fin.forall_fin_succ
  change ((∀ i, (E a).1 i ≠ (E b).1 i) ∧ X.Adj (e a.2).2 (e b.2).2) ↔
    C.Adj a.1 b.1 ∧ A.Adj a.2 b.2
  rw [h2, hC, ← e.map_rel_iff, and_assoc, c.injective.ne_iff]
  rfl

end Iso

/-- The last factors `Γ₀` of the list: connected circulants that are complete, or that are normal
with the orbit of a generator under a group of automorphisms as connection set, and without
periods. -/
def IsBaseCirculant {G : Type*} [CommGroup G] (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧ 1 ∉ S ∧ (S = {1}ᶜ ∨ (IsNormalCayley S ∧ ¬ IsPeriodicSet S ∧
    ∃ (K : Subgroup (MulAut G)) (g : G), Subgroup.zpowers g = ⊤ ∧ S = {h | ∃ σ ∈ K, σ g = h}))

/-- The circulant of `S` is in the list. -/
def IsListedCirculant {G : Type u} [CommGroup G] (S : Set G) : Prop :=
  ∃ (k : ℕ) (n : Fin k → ℕ) (m : ℕ) (G₀ : Type u) (_ : CommGroup G₀) (_ : Finite G₀)
    (_ : IsCyclic G₀) (S₀ : Set G₀),
    (∀ i, 3 < n i) ∧ (∀ i j, i ≠ j → (n i).Coprime (n j)) ∧
    (∀ i, (n i).Coprime (Nat.card G₀)) ∧ Nat.card G = (∏ i, n i) * Nat.card G₀ * m ∧
    IsBaseCirculant S₀ ∧ Nonempty ((cayley G S).Iso
      ((completeTensor n).tensorProd ((cayley G₀ S₀).lexProd (⊥ : Digraph (Fin m)))))

variable {G : Type u} [CommGroup G] [Finite G] [IsCyclic G]

theorem IsBaseCirculant.isListedCirculant {S : Set G} (hS : IsBaseCirculant S) :
    IsListedCirculant S := by
  refine ⟨0, Fin.elim0, 1, G, inferInstance, inferInstance, inferInstance, S, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, by simp, hS, ⟨⟨?_, fun {a b} => ?_⟩⟩⟩
  · exact ⟨fun g => (fun i => i.elim0, g, 0), fun p => p.2.1, fun _ => rfl,
      fun p => Prod.ext (funext fun i => i.elim0) (Prod.ext rfl (Subsingleton.elim _ _))⟩
  · exact (and_iff_right fun i : Fin 0 => i.elim0).trans lexProd_bot_adj

/-- **The list of the arc-transitive circulants.** A connected Cayley digraph without loops of a
finite cyclic group is arc-transitive if and only if it is isomorphic to a tensor product of
complete digraphs on `n i > 3` vertices and of `Γ₀ lex E m`, where `Γ₀` is a complete or a
normal circulant without periods, `E m` has `m` vertices and no arcs, and the `n i` and the order of
`Γ₀` are pairwise coprime. -/
theorem isArcTransitive_cayley_iff_isListedCirculant {S : Set G} (hgen : Subgroup.closure S = ⊤)
    (h1 : 1 ∉ S) : (cayley G S).IsArcTransitive ↔ IsListedCirculant S := by
  constructor
  swap
  · rintro ⟨k, n, m, G₀, _, _, _, S₀, -, -, -, -, ⟨-, h10, h0⟩, ⟨e⟩⟩
    have hS₀ : (cayley G₀ S₀).IsArcTransitive := by
      rcases h0 with rfl | ⟨-, -, K, g, -, rfl⟩
      · exact isArcTransitive_cayley_compl_one
      · exact isArcTransitive_cayley_orbit K g
    exact ((isArcTransitive_completeTensor n).tensorProd
      (hS₀.lexProd_bot fun v => by rwa [cayley_adj, inv_mul_cancel])).of_iso e
  intro hS
  obtain ⟨N, hN⟩ : ∃ N, Nat.card G = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing G with
  | _ N ih => ?_
  -- the case of a smaller circulant with each vertex replaced
  have hlex : (∃ (H : Subgroup G) (T : Set (G ⧸ H)), H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (Subgroup.closure T = ⊤ ∧ 1 ∉ T ∧ (cayley (G ⧸ H) T).IsArcTransitive) ∧
      Nonempty ((cayley G S).Iso ((cayley (G ⧸ H) T).lexProd (⊥ : Digraph H)))) →
      IsListedCirculant S := by
    rintro ⟨H, T, hH1, -, ⟨hT1, hT2, hT3⟩, ⟨e⟩⟩
    have hcard : Nat.card G = Nat.card (G ⧸ H) * Nat.card H :=
      H.card_eq_card_quotient_mul_card_subgroup
    have : IsCyclic (G ⧸ H) :=
      isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
    have hlt : Nat.card (G ⧸ H) < N := by
      rw [← hN, hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos (H.one_lt_card_iff_ne_bot.mpr hH1)
    obtain ⟨k, n, m, G₀, i1, i2, i3, S₀, hn, hnn, hn0, hc, hS₀, hiso⟩ := ih _ hlt hT1 hT2 hT3 rfl
    obtain ⟨e'⟩ := nonempty_iso_lexProd (X := H) hiso rfl
    exact ⟨k, n, m * Nat.card H, G₀, i1, i2, i3, S₀, hn, hnn, hn0, by rw [hcard, hc, mul_assoc],
      hS₀, ⟨e.trans e'⟩⟩
  rcases (isArcTransitive_cayley_iff_kovacs hgen h1).mp hS with h | ⟨hnor, K, g, hg, hSK⟩ |
    ⟨D, T, hD3, hDtop, hcop, ⟨hT1, hT2, hT3⟩, ⟨e⟩⟩ | h
  · exact IsBaseCirculant.isListedCirculant ⟨hgen, h1, Or.inl h⟩
  · by_cases hper : IsPeriodicSet S
    · exact hlex (exists_lexProd_of_isPeriodicSet hgen h1 hS
        (show g ∈ S by rw [hSK]; exact ⟨1, K.one_mem, rfl⟩) hper)
    · exact IsBaseCirculant.isListedCirculant ⟨hgen, h1, Or.inr ⟨hnor, hper, K, g, hg, hSK⟩⟩
  · have hcard : Nat.card G = Nat.card (G ⧸ D) * Nat.card D :=
      D.card_eq_card_quotient_mul_card_subgroup
    have : IsCyclic (G ⧸ D) :=
      isCyclic_of_surjective (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)
    have hlt : Nat.card (G ⧸ D) < N := by
      rw [← hN, hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos (by omega)
    obtain ⟨k, n, m, G₀, i1, i2, i3, S₀, hn, hnn, hn0, hc, hS₀, hiso⟩ := ih _ hlt hT1 hT2 hT3 rfl
    obtain ⟨e'⟩ := nonempty_iso_cons (C := cayley D ({1}ᶜ : Set D)) (D := D)
      (fun a b => by simp [inv_mul_eq_one]) rfl hiso
    have hdn : ∀ i, (Nat.card D).Coprime (n i) := fun i => hcop.coprime_dvd_right (by
      rw [hc, mul_assoc]
      exact (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).mul_right _)
    have hd0 : (Nat.card D).Coprime (Nat.card G₀) := hcop.coprime_dvd_right (by
      rw [hc, mul_right_comm]
      exact dvd_mul_left _ _)
    refine ⟨k + 1, Fin.cons (Nat.card D) n, m, G₀, i1, i2, i3, S₀, ?_, ?_, ?_, ?_, hS₀,
      ⟨e.trans e'⟩⟩
    · exact Fin.cases hD3 hn
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd rfl h
      · exact fun _ => hdn j
      · exact fun _ => (hdn i).symm
      · exact fun h => hnn i j fun h2 => h (congrArg Fin.succ h2)
    · exact Fin.cases hd0 hn0
    · rw [hcard, hc, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
  · exact hlex h

end Digraph
