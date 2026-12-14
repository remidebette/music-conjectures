module

public import MusicConjectures.Paths.FairCayleyPaths
public import MusicConjectures.Paths.FairClock
public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# From coset paths to a fair list of Hamiltonian paths of a Cayley graph

For a finite group `G` and Mathlib's Cayley graph `SimpleGraph.mulCayley S` (`u` joined to
`u * g`, `g ∈ S`), a coset path of the whole group (`IsCosetPath Γ ⊤ p`, steps in
`S ∪ S⁻¹`) is a Hamiltonian path (`isHamiltonian_walkUpTo`). Left multiplication keeps the
colour `{γ, γ⁻¹}` of every edge (PaperLib's automorphism `SimpleGraph.mulCayleyMulLeftIso`,
`PaperLib/Combinatorics/SimpleGraph/CayleyHamiltonian.lean`, AI-written, statement read), and over all `g ∈ G` an edge of colour `c` is met
`3 − |c|` times for each step of colour `c` of the path: twice for an involution, once
otherwise (`card_translates`). So a family of coset paths with multiplicities whose colour
counts, weighted by `3 − |c|`, agree on every colour gives the site's statement of
`gillibert-fair-traversal` (`fair_of_cosetPaths`). This is the averaging remark of
`notes/problems/gillibert-fair-traversal.md`.

Ours (no source): the statements in Lean and the proofs. `walkUpTo` stays ours: Mathlib's
`SimpleGraph.Walk.ofSupport` ends at `l.head`/`l.getLast` and has no lemma for its edges, so the
coset walk through it needed a `Walk.copy` and more list lemmas than the two short inductions here.
-/

@[expose] public section

namespace FairCayley

open Finset SimpleGraph

/-- The walk through `f 0, f 1, …, f N`. -/
def walkUpTo {V : Type*} {Gr : SimpleGraph V} (f : ℕ → V) :
    (N : ℕ) → (∀ i < N, Gr.Adj (f i) (f (i + 1))) → Gr.Walk (f 0) (f N)
  | 0, _ => .nil
  | N + 1, h => (walkUpTo f N fun i hi => h i (by omega)).concat (h N (by omega))

theorem support_walkUpTo {V : Type*} {Gr : SimpleGraph V} (f : ℕ → V) (N : ℕ)
    (h : ∀ i < N, Gr.Adj (f i) (f (i + 1))) :
    (walkUpTo f N h).support = (List.range (N + 1)).map f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [walkUpTo, Walk.support_concat, ih]
    simp [List.range_succ]

theorem edges_walkUpTo {V : Type*} {Gr : SimpleGraph V} (f : ℕ → V) (N : ℕ)
    (h : ∀ i < N, Gr.Adj (f i) (f (i + 1))) :
    (walkUpTo f N h).edges = (List.range N).map fun i => s(f i, f (i + 1)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [walkUpTo, Walk.edges_concat, ih]
    simp [List.range_succ]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The steps allowed in the Cayley graph of `S`. -/
def steps (S : Set G) : Set G := {x | x ≠ 1 ∧ (x ∈ S ∨ x⁻¹ ∈ S)}

omit [Fintype G] [DecidableEq G] in
theorem adj_of_step {S : Set G} {u v : G} (h : u⁻¹ * v ∈ steps S) : (mulCayley S).Adj u v := by
  rw [mulCayley_adj']
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun huv => h1 (by rw [huv, inv_mul_cancel]), ?_⟩
  rcases h2 with h2 | h2
  · exact ⟨_, h2, Or.inl (by group)⟩
  · exact ⟨_, h2, Or.inr (by group)⟩

/-- The walk of a coset path of the whole group. -/
noncomputable def cosetWalk {S : Set G} {p : ℕ → G} (hp : IsCosetPath (steps S) ⊤ p) :
    (mulCayley S).Walk (p 0) (p (Nat.card (⊤ : Subgroup G) - 1)) :=
  walkUpTo p _ fun i hi => adj_of_step (hp.step i (by omega))

omit [DecidableEq G] in
theorem card_top : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]

/-- **A coset path of the whole group is a Hamiltonian path.** -/
theorem isHamiltonian_cosetWalk {S : Set G} {p : ℕ → G} (hp : IsCosetPath (steps S) ⊤ p) :
    (cosetWalk hp).IsHamiltonian := by
  have hN : 0 < Nat.card (⊤ : Subgroup G) := Nat.card_pos
  have hsupp : (cosetWalk hp).support = (List.range (Nat.card (⊤ : Subgroup G))).map p := by
    rw [cosetWalk, support_walkUpTo, Nat.sub_add_cancel hN]
  have hnd : ((List.range (Nat.card (⊤ : Subgroup G))).map p).Nodup :=
    List.Nodup.map_on (fun i hi j hj h =>
      hp.inj i (List.mem_range.1 hi) j (List.mem_range.1 hj) h) List.nodup_range
  refine Walk.IsPath.isHamiltonian_of_mem (Walk.IsPath.mk' (hsupp ▸ hnd)) fun w => ?_
  rw [hsupp]
  have hcard : ((List.range (Nat.card (⊤ : Subgroup G))).map p).toFinset = univ := by
    apply eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range, card_top]
  rw [← List.mem_toFinset, hcard]
  exact mem_univ w

omit [DecidableEq G] in
theorem edges_cosetWalk {S : Set G} {p : ℕ → G} (hp : IsCosetPath (steps S) ⊤ p) :
    (cosetWalk hp).edges =
      (List.range (Fintype.card G - 1)).map fun i => s(p i, p (i + 1)) := by
  rw [cosetWalk, edges_walkUpTo, card_top]

/-- Over all left translations, an edge `s(y, y * γ)` is met by one step `δ` from `x`
`3 − |{γ, γ⁻¹}|` times if `δ` has the colour of `γ`, and never otherwise. -/
theorem card_translate_step {x y γ δ : G} (hγ : γ ≠ 1) :
    (univ.filter fun g : G => s(g * x, g * x * δ) = s(y, y * γ)).card =
      if δ ∈ ({γ, γ⁻¹} : Finset G) then 3 - ({γ, γ⁻¹} : Finset G).card else 0 := by
  have hiff : ∀ g : G, s(g * x, g * x * δ) = s(y, y * γ) ↔
      (g = y * x⁻¹ ∧ δ = γ) ∨ (g = y * γ * x⁻¹ ∧ δ = γ⁻¹) := by
    intro g
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨by rw [← h1]; group, ?_⟩
        rw [h1] at h2; exact mul_left_cancel h2
      · right
        refine ⟨by rw [← h1]; group, ?_⟩
        rw [h1, mul_assoc] at h2
        rw [eq_inv_iff_mul_eq_one]
        exact mul_eq_one_iff_eq_inv.2 (by
          have := mul_left_cancel (a := y) (b := γ * δ) (c := 1) (by rw [mul_one]; exact h2)
          rw [mul_eq_one_iff_eq_inv] at this
          rw [this, inv_inv])
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; constructor <;> group
      · right; constructor <;> group
  have hne : y * x⁻¹ ≠ y * γ * x⁻¹ := by
    intro h
    apply hγ
    have := mul_right_cancel h
    exact (mul_eq_left.1 this.symm)
  simp only [hiff]
  by_cases h1 : δ = γ <;> by_cases h2 : δ = γ⁻¹
  · rw [h1] at h2 ⊢
    have hs : ({γ, γ⁻¹} : Finset G) = {γ} := by rw [← h2]; simp
    rw [ite_eq_left (by simp), hs, card_singleton]
    rw [show (univ.filter fun g : G => (g = y * x⁻¹ ∧ γ = γ) ∨ (g = y * γ * x⁻¹ ∧ γ = γ⁻¹)) =
        {y * x⁻¹, y * γ * x⁻¹} by ext g; simp [← h2]]
    rw [card_pair hne]
  · rw [h1] at h2 ⊢
    rw [ite_eq_left (by simp), card_pair h2]
    rw [show (univ.filter fun g : G => (g = y * x⁻¹ ∧ γ = γ) ∨ (g = y * γ * x⁻¹ ∧ γ = γ⁻¹)) =
        {y * x⁻¹} by ext g; simp [h2]]
    rfl
  · rw [h2] at h1 ⊢
    have hγ' : γ ≠ γ⁻¹ := fun h => h1 h.symm
    rw [ite_eq_left (by simp), card_pair hγ']
    rw [show (univ.filter fun g : G => (g = y * x⁻¹ ∧ γ⁻¹ = γ) ∨ (g = y * γ * x⁻¹ ∧ γ⁻¹ = γ⁻¹)) =
        {y * γ * x⁻¹} by ext g; simp [h1]]
    rfl
  · rw [ite_eq_right (by simp [h1, h2])]
    rw [card_eq_zero, filter_eq_empty_iff]
    simp [h1, h2]

/-- **Averaging over left translations.** An edge `s(y, y * γ)` lies on the translates of a
coset path of the whole group `3 − |c|` times for each step of the path of its colour
`c = {γ, γ⁻¹}`. -/
theorem card_translates {S : Set G} {p : ℕ → G} (hp : IsCosetPath (steps S) ⊤ p) {y γ : G}
    (hγ : γ ≠ 1) :
    (univ.filter fun g : G => s(y, y * γ) ∈ ((cosetWalk hp).map (mulCayleyMulLeftIso S g).toHom).edges).card =
      cnt {γ, γ⁻¹} p (Fintype.card G - 1) * (3 - ({γ, γ⁻¹} : Finset G).card) := by
  set M := Fintype.card G - 1
  have hmem : ∀ g : G, s(y, y * γ) ∈ ((cosetWalk hp).map (mulCayleyMulLeftIso S g).toHom).edges ↔
      ∃ i ∈ range M, s(g * p i, g * p i * ((p i)⁻¹ * p (i + 1))) = s(y, y * γ) := by
    intro g
    rw [Walk.edges_map, edges_cosetWalk, List.map_map, List.mem_map]
    simp only [List.mem_range, Function.comp, mem_range]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by rw [← h]; simp [mul_assoc]⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by rw [← h]; simp [mul_assoc]⟩
  simp only [hmem]
  rw [show (univ.filter fun g : G =>
      ∃ i ∈ range M, s(g * p i, g * p i * ((p i)⁻¹ * p (i + 1))) = s(y, y * γ)) =
      (range M).biUnion fun i => univ.filter fun g : G =>
        s(g * p i, g * p i * ((p i)⁻¹ * p (i + 1))) = s(y, y * γ) by
    ext g; simp]
  rw [card_biUnion]
  · rw [cnt, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [card_translate_step hγ]
    split_ifs <;> simp only [one_mul, zero_mul]
  · intro i hi j hj hij
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro g _ h1 h2
    rw [← h2] at h1
    simp only [mul_assoc, mul_inv_cancel_left] at h1
    have hN : Nat.card (⊤ : Subgroup G) = Fintype.card G := card_top
    have hi' : i < Nat.card (⊤ : Subgroup G) := by rw [hN]; simp at hi; omega
    have hj' : j < Nat.card (⊤ : Subgroup G) := by rw [hN]; simp at hj; omega
    have hi1 : i + 1 < Nat.card (⊤ : Subgroup G) := by rw [hN]; simp at hi; omega
    have hj1 : j + 1 < Nat.card (⊤ : Subgroup G) := by rw [hN]; simp at hj; omega
    rcases Sym2.eq_iff.1 h1 with ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact hij (hp.inj i hi' j hj' (mul_left_cancel e1))
    · have a := hp.inj i hi' (j + 1) hj1 (mul_left_cancel e1)
      have b := hp.inj (i + 1) hi1 j hj' (mul_left_cancel e2)
      omega

/-- **Fair from coset paths.** A family of coset paths of the whole group, with multiplicities,
whose colour counts weighted by 3 − |c| are the same positive number K for every colour,
gives a nonempty list of Hamiltonian paths of the Cayley graph using every edge K times. -/
theorem fair_of_cosetPaths (S : Finset G) {J : Type} [Fintype J] (p : J → ℕ → G)
    (hp : ∀ j, IsCosetPath (steps (S : Set G)) ⊤ (p j)) (m : J → ℕ) (K : ℕ) (hK : 0 < K)
    (hm : ∃ j, 0 < m j)
    (hcnt : ∀ γ ∈ S, γ ≠ 1 → ∑ j, m j * (cnt {γ, γ⁻¹} (p j) (Fintype.card G - 1) *
      (3 - ({γ, γ⁻¹} : Finset G).card)) = K) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (mulCayley (S : Set G)).edgeSet, (univ.filter fun i => e ∈ (P i).edges).card = k := by
  let fam : ∀ x : (Σ j : J, Fin (m j) × G), (mulCayley (S : Set G)).Walk _ _ :=
    fun x => (cosetWalk (hp x.1)).map (mulCayleyMulLeftIso (S : Set G) x.2.2).toHom
  have hH : ∀ x, (fam x).IsHamiltonian := fun x =>
    Walk.IsHamiltonian.map (mulCayleyMulLeftIso _ _).bijective (isHamiltonian_cosetWalk (hp x.1))
  have hcount : ∀ y γ, γ ∈ S → γ ≠ 1 →
      (univ.filter fun x => s(y, y * γ) ∈ (fam x).edges).card = K := by
    intro y γ hγS hγ
    rw [card_filter, Fintype.sum_sigma]
    rw [← hcnt γ hγS hγ]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    rw [show m j * (cnt {γ, γ⁻¹} (p j) (Fintype.card G - 1) * (3 - ({γ, γ⁻¹} : Finset G).card)) =
      ∑ _a : Fin (m j), cnt {γ, γ⁻¹} (p j) (Fintype.card G - 1) *
        (3 - ({γ, γ⁻¹} : Finset G).card) by simp]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    exact card_translates (hp j) hγ
  obtain ⟨a', b', P', hH', hk⟩ := FairClock.fin_of_family _ _ fam K hH (by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
    rw [mem_edgeSet, mulCayley_adj'] at he
    obtain ⟨huv, γ, hγS, h⟩ := he
    have hγ : γ ≠ 1 := by
      rintro rfl
      rcases h with h | h <;> simp at h <;> exact huv h
    rcases h with rfl | rfl
    · exact hcount u γ hγS hγ
    · rw [Sym2.eq_swap]; exact hcount v γ hγS hγ)
  obtain ⟨j, hj⟩ := hm
  refine ⟨_, K, Fintype.card_pos_iff.2 ⟨⟨j, ⟨0, hj⟩, 1⟩⟩, hK, a', b', P', hH', hk⟩

end FairCayley
