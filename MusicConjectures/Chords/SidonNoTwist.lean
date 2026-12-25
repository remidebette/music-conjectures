module

public import MusicConjectures.Chords.SidonMixing

/-!
# Obstructions on twisted product-graph Sidon sets and a density-`> 1/2` `3`-torsion bound

Three short, elementary results supporting Direction 2 (`(ℤ / 2)^{2m} × (ℤ / 3)^{2m}`) of
`notes/problems/green31-sidon-plan.md`:

1. **No twisted product-graph Sidon set (`card_twisted_product_graph_le`,
   `no_twisted_product_graph_sidon`):**
   Let `A, A', B` be finite abelian groups where `B` has no nontrivial `2`-torsion
   (`∀ d : B, 2 • d = 0 → d = 0`, e.g. any odd-order group such as `(ℤ / 3)^m`).
   For **any** maps `u : A → A'` and `f : A × B → B` (no polynomial or algebraic hypothesis), and
   any subset `T : Finset (A × B)` whose image under `(a, b) ↦ ((a, u a), (b, f (a, b)))` is a
   Babai–Sós Sidon set in `(A × A') × (B × B)`, the differences inside each `A`-fiber satisfy
   `∑ a : A, t_a (t_a - 1) ≤ |B| (|B| - 1)` (where `t_a = #{b ∈ B | (a, b) ∈ T}`).
   By Cauchy–Schwarz, `|T|² ≤ |A| (|B| (|B| - 1) + |T|)`, recovering the `2^{m/2} · 3^m` fibering
   ceiling even under arbitrary `A`-dependent twisting of the `B`-coordinate. In particular, for
   `2 ≤ |A|` and `2 ≤ |B|`, the full graph `T = univ` is **never** a Sidon set.

2. **Density-`> 1/2` `3`-torsion Freiman bound (`IsAddFreimanHom.card_three_torsion_gt_half`):**
   Companion to `IsAddFreimanHom.card_filter_three_nsmul_le` (from `SidonMixing.lean`): if `A ⊆ G`
   admits an injective Freiman homomorphism of order `2` into `H` with `|G| < 2 |A|`, then
   `(2 |A| - |G|) |G[3]| ≤ |G| |H[3]|` (completing the `δ > 1/2` remark in
   `notes/problems/green31-mixing-testbed.md`).

3. **Exact `m = 1` witness (`exists_isBabaiSosSidon_two_sq_prod_three_sq`):**
   `(ℤ / 2)² × (ℤ / 3)²` (order `36`) has a Babai–Sós Sidon set of exact size `6 = √36`.
-/

@[expose] public section

open Finset

namespace SidonNoTwist

section TwistedProductGraph

variable {A A' B : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq A'] [DecidableEq B]

/-- **Quantitative no-twist bound:** if `T ⊆ A × B` embeds as a Babai–Sós Sidon set via
`(a, b) ↦ ((a, u a), (b, f (a, b)))` and `B` has no nontrivial `2`-torsion, then the nonzero
within-fiber `B`-differences are distinct in `(B \ {0}) × B`, giving
`∑ a : A, t_a * (t_a - 1) ≤ |B| * (|B| - 1)`. -/
theorem sum_fiber_mul_pred_le (u : A → A') (f : A × B → B)
    (hodd : ∀ d : B, 2 • d = 0 → d = 0) (T : Finset (A × B))
    (hS : (T.image fun p : A × B => ((p.1, u p.1), (p.2, f p))).IsBabaiSosSidon) :
    ∑ a : A, #{b : B | (a, b) ∈ T} * (#{b : B | (a, b) ∈ T} - 1) ≤
      Fintype.card B * (Fintype.card B - 1) := by
  let emb : A × B → (A × A') × (B × B) := fun p => ((p.1, u p.1), (p.2, f p))
  -- Pairs `(a, b₁, b₂)` with `(a, b₁) ∈ T`, `(a, b₂) ∈ T`, `b₁ ≠ b₂`.
  let P : Finset (A × B × B) :=
    (univ : Finset (A × B × B)).filter fun t =>
      (t.1, t.2.1) ∈ T ∧ (t.1, t.2.2) ∈ T ∧ t.2.1 ≠ t.2.2
  let Q : Finset (B × B) := (univ.erase (0 : B)) ×ˢ univ
  let φ : A × B × B → B × B := fun t => (t.2.2 - t.2.1, f (t.1, t.2.2) - f (t.1, t.2.1))
  have hmaps : ∀ t ∈ P, φ t ∈ Q := by
    intro ⟨a, b₁, b₂⟩ ht
    simp only [P, mem_filter, mem_univ, true_and] at ht
    simp only [Q, φ, mem_product, mem_erase, mem_univ, and_true, ne_eq]
    exact sub_ne_zero.2 ht.2.2.symm
  have hinj : Set.InjOn φ (P : Set (A × B × B)) := by
    intro ⟨a₁, b₁, b₂⟩ h1 ⟨a₂, c₁, c₂⟩ h2 heq
    simp only [mem_coe, P, mem_filter, mem_univ, true_and] at h1 h2
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨hd, hdf⟩ := heq
    have hsum : emb (a₁, b₂) + emb (a₂, c₁) = emb (a₁, b₁) + emb (a₂, c₂) := by
      refine Prod.ext (Prod.ext (by abel) (by abel)) (Prod.ext ?_ ?_)
      · change b₂ + c₁ = b₁ + c₂
        have : b₂ - b₁ = c₂ - c₁ := hd
        calc b₂ + c₁ = (b₂ - b₁) + b₁ + c₁ := by abel
          _ = (c₂ - c₁) + b₁ + c₁ := by rw [this]
          _ = b₁ + c₂ := by abel
      · change f (a₁, b₂) + f (a₂, c₁) = f (a₁, b₁) + f (a₂, c₂)
        calc f (a₁, b₂) + f (a₂, c₁) = (f (a₁, b₂) - f (a₁, b₁)) + f (a₁, b₁) + f (a₂, c₁) := by abel
          _ = (f (a₂, c₂) - f (a₂, c₁)) + f (a₁, b₁) + f (a₂, c₁) := by rw [hdf]
          _ = f (a₁, b₁) + f (a₂, c₂) := by abel
    have hmem1 : emb (a₁, b₂) ∈ T.image emb := mem_image_of_mem _ h1.2.1
    have hmem2 : emb (a₂, c₁) ∈ T.image emb := mem_image_of_mem _ h2.1
    have hmem3 : emb (a₁, b₁) ∈ T.image emb := mem_image_of_mem _ h1.1
    have hmem4 : emb (a₂, c₂) ∈ T.image emb := mem_image_of_mem _ h2.2.1
    rcases hS _ hmem1 _ hmem2 _ hmem3 _ hmem4 hsum with ⟨e1, _⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hb : b₂ = b₁ := congrArg (fun p => p.2.1) e1
      exact absurd hb.symm h1.2.2
    · have ha : a₁ = a₂ := congrArg (fun p => p.1.1) e1
      have hbc : b₂ = c₂ := congrArg (fun p => p.2.1) e1
      have hcb : c₁ = b₁ := congrArg (fun p => p.2.1) e2
      subst ha hbc hcb
      rfl
    · have h12 : b₂ = c₁ := congrArg (fun p => p.2.1) e1
      have h34 : b₁ = c₂ := congrArg (fun p => p.2.1) e2
      have h20 : 2 • (b₂ - b₁) = 0 := by
        rw [two_nsmul]
        calc (b₂ - b₁) + (b₂ - b₁) = (b₂ - b₁) + (c₂ - c₁) := by rw [hd]
          _ = (b₂ - b₁) + (b₁ - b₂) := by rw [← h12, ← h34]
          _ = 0 := by abel
      exact absurd (sub_eq_zero.1 (hodd _ h20)).symm h1.2.2
  have hP_le_Q : #P ≤ #Q := card_le_card_of_injOn φ hmaps hinj
  have hQ_card : #Q = Fintype.card B * (Fintype.card B - 1) := by
    rw [card_product, card_erase_of_mem (mem_univ (0 : B)), card_univ, mul_comm]
  have hP_card : #P = ∑ a : A, #{b : B | (a, b) ∈ T} * (#{b : B | (a, b) ∈ T} - 1) := by
    have h1 : #P = ∑ a : A, #{p : B × B | (a, p.1) ∈ T ∧ (a, p.2) ∈ T ∧ p.1 ≠ p.2} := by
      have : P = (univ : Finset A).biUnion fun a =>
          ((univ : Finset (B × B)).filter fun p => (a, p.1) ∈ T ∧ (a, p.2) ∈ T ∧ p.1 ≠ p.2).image
            (fun p => (a, p)) := by
        ext ⟨a, b₁, b₂⟩
        simp [P]
      rw [this, card_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro a₁ _ a₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.1 hx1
        obtain ⟨_, _, h⟩ := mem_image.1 hx2
        exact hne (Prod.mk.inj h).1.symm
    rw [h1]
    refine sum_congr rfl fun a _ => ?_
    set Ta : Finset B := univ.filter fun b => (a, b) ∈ T
    have h2 : (univ.filter fun p : B × B => (a, p.1) ∈ T ∧ (a, p.2) ∈ T ∧ p.1 ≠ p.2) =
        Ta.offDiag := by
      ext ⟨b₁, b₂⟩
      simp [Ta, mem_offDiag]
    rw [h2, offDiag_card]
    cases #Ta with
    | zero => simp
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]
  omega

/-- **Cauchy–Schwarz corollary:** for any twisted product-graph Sidon set
`{(a, u a, b, f (a, b)) : (a, b) ∈ T}` with `B` having no nontrivial `2`-torsion,
`|T|² ≤ |A| * (|B| * (|B| - 1) + |T|)`. -/
theorem card_twisted_product_graph_le (u : A → A') (f : A × B → B)
    (hodd : ∀ d : B, 2 • d = 0 → d = 0) (T : Finset (A × B))
    (hS : (T.image fun p : A × B => ((p.1, u p.1), (p.2, f p))).IsBabaiSosSidon) :
    (#T) ^ 2 ≤ Fintype.card A * (Fintype.card B * (Fintype.card B - 1) + #T) := by
  let t : A → ℕ := fun a => #{b : B | (a, b) ∈ T}
  have hsum_t : ∑ a : A, t a = #T := by
    have : T = (univ : Finset A).biUnion fun a => (univ.filter fun b : B => (a, b) ∈ T).image (fun b => (a, b)) := by
      ext ⟨a, b⟩; simp
    conv_rhs => rw [this]
    rw [card_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.1 hx1
      obtain ⟨_, _, h⟩ := mem_image.1 hx2
      exact hne (Prod.mk.inj h).1.symm
  have hcs : (∑ a : A, t a) ^ 2 ≤ Fintype.card A * ∑ a : A, t a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a : A, ∑ b : A, ((t a : ℤ) - (t b : ℤ)) ^ 2 :=
      sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a : A, ∑ b : A, ((t a : ℤ) - (t b : ℤ)) ^ 2 =
        2 * ((Fintype.card A : ℤ) * ∑ a : A, (t a : ℤ) ^ 2 - (∑ a : A, (t a : ℤ)) ^ 2) := by
      have h1 : ∀ a b : A, ((t a : ℤ) - (t b : ℤ)) ^ 2 =
          (t a : ℤ) ^ 2 - 2 * ((t a : ℤ) * (t b : ℤ)) + (t b : ℤ) ^ 2 := fun _ _ => by ring
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    rw [hexp] at hnn
    have hle : (∑ a : A, (t a : ℤ)) ^ 2 ≤ (Fintype.card A : ℤ) * ∑ a : A, (t a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hsq : ∑ a : A, t a ^ 2 = ∑ a : A, t a * (t a - 1) + ∑ a : A, t a := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    cases t a with
    | zero => simp
    | succ n => simp [sq]; ring
  have hfib := sum_fiber_mul_pred_le u f hodd T hS
  rw [← hsum_t]
  calc (∑ a : A, t a) ^ 2
      ≤ Fintype.card A * ∑ a : A, t a ^ 2 := hcs
    _ = Fintype.card A * (∑ a : A, t a * (t a - 1) + ∑ a : A, t a) := by rw [hsq]
    _ ≤ Fintype.card A * (Fintype.card B * (Fintype.card B - 1) + ∑ a : A, t a) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hfib _)

/-- **No full twisted product-graph Sidon set exists** when `2 ≤ |A|`, `2 ≤ |B|`, and `B` has no
nontrivial `2`-torsion. -/
theorem no_twisted_product_graph_sidon (u : A → A') (f : A × B → B)
    (hodd : ∀ d : B, 2 • d = 0 → d = 0)
    (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    ¬ ((univ : Finset (A × B)).image fun p : A × B => ((p.1, u p.1), (p.2, f p))).IsBabaiSosSidon := by
  intro hS
  have h := card_twisted_product_graph_le u f hodd univ hS
  rw [card_univ, Fintype.card_prod] at h
  have h1 : Fintype.card A * Fintype.card B * (Fintype.card B - 1) ≤
      Fintype.card B * (Fintype.card B - 1) := by
    have hsq : (Fintype.card A * Fintype.card B) ^ 2 =
        Fintype.card A * (Fintype.card A * Fintype.card B * Fintype.card B) := by ring
    have h' : Fintype.card A * Fintype.card B * Fintype.card B ≤
        Fintype.card B * (Fintype.card B - 1) + Fintype.card A * Fintype.card B :=
      Nat.le_of_mul_le_mul_left (by rwa [hsq] at h) (by omega)
    have hsub : Fintype.card A * Fintype.card B * (Fintype.card B - 1) +
        Fintype.card A * Fintype.card B = Fintype.card A * Fintype.card B * Fintype.card B := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hpos : 0 < Fintype.card B * (Fintype.card B - 1) := by
    have : 1 ≤ Fintype.card B - 1 := by omega
    nlinarith
  nlinarith

end TwistedProductGraph

section FreimanThree

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {A : Finset G} {B : Set H} {f : G → H}

/-- **Density-`> 1/2` `3`-torsion Freiman bound:** if `f : G → H` is an injective Freiman
homomorphism of order `2` on `A` with `|G| < 2 * |A|`, then
`(2 * |A| - |G|) * |G[3]| ≤ |G| * |H[3]|`. -/
theorem _root_.IsAddFreimanHom.card_three_torsion_gt_half [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]
    (hf : IsAddFreimanHom 2 (A : Set G) B f) (hinj : Set.InjOn f A) :
    (2 * #A - Fintype.card G) * #{g : G | 3 • g = 0} ≤
      Fintype.card G * #{h : H | 3 • h = 0} := by
  by_cases hbig : Fintype.card G < 2 * #A
  · set K := univ.filter fun g : G => 3 • g = 0
    have hK_coset : ∀ a : G, #{x : G | 3 • a = 3 • x} = #K := fun a =>
      card_bij (fun x _ => x - a) (fun x hx => by
          simp only [K, mem_filter, mem_univ, true_and] at hx ⊢
          rw [nsmul_sub, hx, sub_self])
        (fun _ _ _ _ h => sub_left_injective h)
        (fun g hg => ⟨g + a, by
          simp only [K, mem_filter, mem_univ, true_and] at hg ⊢
          rw [nsmul_add, hg, zero_add], add_sub_cancel_right g a⟩)
    -- Average over all `x : G` to find a coset of `K` with `|A| * |K| ≤ |G| * |A ∩ (x + K)|`.
    have hsum : ∑ x : G, #{a ∈ A | 3 • a = 3 • x} = #A * #K := by
      calc ∑ x : G, #{a ∈ A | 3 • a = 3 • x}
          = ∑ a ∈ A, #{x : G | 3 • a = 3 • x} :=
            (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a x => 3 • a = 3 • x)).symm
        _ = ∑ _a ∈ A, #K := sum_congr rfl fun a _ => hK_coset a
        _ = #A * #K := by rw [sum_const, smul_eq_mul]
    have hex : ∃ x : G, #A * #K ≤ Fintype.card G * #{a ∈ A | 3 • a = 3 • x} := by
      by_contra hall
      push Not at hall
      have hlt : ∑ x : G, Fintype.card G * #{a ∈ A | 3 • a = 3 • x} <
          ∑ _x : G, #A * #K :=
        sum_lt_sum_of_nonempty univ_nonempty fun x _ => hall x
      rw [← mul_sum, hsum, sum_const, card_univ, smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨x, hx⟩ := hex
    set C := A.filter fun a => 3 • a = 3 • x
    have hCpos : 0 < #C := by
      have hKpos : 0 < #K := card_pos.2 ⟨0, by simp [K]⟩
      have hApos : 0 < #A := by omega
      by_contra h0
      have : #C = 0 := by omega
      rw [this, mul_zero] at hx
      exact absurd (Nat.mul_pos hApos hKpos) (by omega)
    obtain ⟨b, hb⟩ := card_pos.1 hCpos
    have hbA : b ∈ A := (mem_filter.1 hb).1
    have hb3 : 3 • b = 3 • x := (mem_filter.1 hb).2
    have hline := hf.card_filter_three_nsmul_le hinj hbA
    -- Union bound on `K`: `#{d ∈ K | b + d ∈ A ∧ b + 2•d ∈ A} ≥ 2 * #C - #K`.
    let K1 := K.filter fun d => b + d ∈ A
    let K2 := K.filter fun d => b + 2 • d ∈ A
    have hK1 : #K1 = #C :=
      card_bij (fun d _ => b + d) (fun d hd => by
          simp only [K1, K, C, mem_filter, mem_univ, true_and] at hd ⊢
          exact ⟨hd.2, by rw [nsmul_add, hd.1, add_zero, hb3]⟩)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun a ha => ⟨a - b, by
          simp only [K1, K, C, mem_filter, mem_univ, true_and] at ha ⊢
          exact ⟨by rw [nsmul_sub, ha.2, hb3, sub_self], by simpa using ha.1⟩,
          add_sub_cancel b a⟩)
    have hK2 : #K2 = #C :=
      card_bij (fun d _ => b + 2 • d) (fun d hd => by
          simp only [K2, K, C, mem_filter, mem_univ, true_and] at hd ⊢
          exact ⟨hd.2, by
            rw [nsmul_add, smul_comm 3 2 d, hd.1, smul_zero, add_zero, hb3]⟩)
        (fun d₁ hd₁ d₂ hd₂ h => by
          simp only [K2, K, mem_filter, mem_univ, true_and] at hd₁ hd₂
          have h2 : 2 • d₁ = 2 • d₂ := add_left_cancel h
          calc d₁ = 3 • d₁ - 2 • d₁ := by abel
            _ = 0 - 2 • d₁ := by rw [hd₁.1]
            _ = 0 - 2 • d₂ := by rw [h2]
            _ = 3 • d₂ - 2 • d₂ := by rw [hd₂.1]
            _ = d₂ := by abel)
        (fun a ha => ⟨-(a - b), by
          simp only [K2, K, C, mem_filter, mem_univ, true_and] at ha ⊢
          have hd3 : 3 • (a - b) = 0 := by rw [nsmul_sub, ha.2, hb3, sub_self]
          refine ⟨by rw [smul_neg, hd3, neg_zero], ?_⟩
          have heq : b + 2 • (-(a - b)) = a := by
            calc b + 2 • (-(a - b)) = a - 3 • (a - b) := by abel
              _ = a - 0 := by rw [hd3]
              _ = a := sub_zero a
          rw [heq]; exact ha.1, by
            simp only [C, mem_filter] at ha
            have hd3 : 3 • (a - b) = 0 := by rw [nsmul_sub, ha.2, hb3, sub_self]
            calc b + 2 • (-(a - b)) = a - 3 • (a - b) := by abel
              _ = a - 0 := by rw [hd3]
              _ = a := sub_zero a⟩)
    have hKint : 2 * #C - #K ≤ #(K1 ∩ K2) := by
      have hu : #(K1 ∪ K2) ≤ #K := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have hinc := card_union_add_card_inter K1 K2
      omega
    have hKint_eq : (K1 ∩ K2) = univ.filter fun d : G => 3 • d = 0 ∧ b + d ∈ A ∧ b + 2 • d ∈ A := by
      ext d; simp [K1, K2, K]; tauto
    rw [hKint_eq] at hKint
    have hle : 2 * #C - #K ≤ #{h : H | 3 • h = 0} := hKint.trans hline
    have hmul : Fintype.card G * (2 * #C - #K) ≤ Fintype.card G * #{h : H | 3 • h = 0} :=
      Nat.mul_le_mul_left _ hle
    have hlow : (2 * #A - Fintype.card G) * #K ≤ Fintype.card G * (2 * #C - #K) := by
      zify [le_of_lt hbig, (show #K ≤ 2 * #C by
        by_contra hlt
        push Not at hlt
        have : 2 * Fintype.card G * #C < Fintype.card G * #K := by nlinarith
        have : 2 * #A * #K ≤ 2 * Fintype.card G * #C := by nlinarith
        have hKpos : 0 < #K := card_pos.2 ⟨0, by simp [K]⟩
        nlinarith)]
      zify at hx
      linarith
    exact hlow.trans hmul
  · have : 2 * #A - Fintype.card G = 0 := by omega
    rw [this, zero_mul]; exact Nat.zero_le _

end FreimanThree

section SmallWitness

/-- **Exact `m = 1` witness for Testbed 2:** `(ℤ / 2)² × (ℤ / 3)²` (order `36`) has a Babai–Sós
Sidon set of exact size `6 = √36` (from `notes/problems/green31-mixing-testbed.md`). -/
theorem exists_isBabaiSosSidon_two_sq_prod_three_sq :
    ∃ S : Finset ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)), S.IsBabaiSosSidon ∧ #S = 6 := by
  let S : Finset ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) :=
    {((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 1), (0, 0)),
     ((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 1), (1, 1))}
  refine ⟨S, ?_, by decide⟩
  decide

end SmallWitness

end SidonNoTwist
