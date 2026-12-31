module

public import MusicConjectures.Paths.FillingStep

/-!
# A cycle that keeps nearly all the steps of one kind

Take the layers of `FillingStep.lean`: a step `a` makes `n` tours over them, and three other steps
`r`, `b`, `c` split each layer into three Hamilton cycles. There, one of these cycles was made of
the steps `r` only, so that it met the tours in a regular order. Here it only keeps most of these
steps: it has the step from `t` to `t + r` for every place `t` but those of a small set `X`
(`LayerStages.Kept`).

The zigzag that joins the tours needs `n - 2` steps `r` in a row, and the same steps moved by
`s = M a`, where `M` is the number of layers. If they are there from some start `t₀`, what is left
is to join the last tour, in the first gap, with an edge of one of the two other cycles, and to make
an exchange that changes no tour with an edge of the other (`LayerStages.LastEdges`). These two
edges are found by counting:

* If `b` or `c` leads from a tour to one that is not next to it, few of these steps are on the first
  cycle, and one of the two tours at the start of the path gives the exchange
  (`Kept.exists_ends_far`).
* If not, all three steps lead to a tour next door. The first cycle takes nearly one step up and one
  down at each place of the last tour, so the two others share what is left about equally, and one
  of them goes up while the other goes down (`Kept.exists_ends_near`).

**`Kept.isHamiltonDecomposableInto`**: `n` is odd, 3 or more, `r` leads from each tour to the next,
neither `b` nor `c` is a multiple of `a`, each tour has at least 6 places in the layer and at least
`(|X| + 8) / 2`, and the start `t₀` is there. Then two layers or more split into four Hamilton
cycles. For more than two layers, `3 n + 26` places are needed.

`KeptLayer.lean` builds such a cycle.
-/

@[expose] public section

namespace LayerStages
open SimpleGraph Strands Layers TourDirection

universe u
variable {T : Type u} [AddCommGroup T] [Fintype T] [DecidableEq T] {C : Fin 3 → SimpleGraph T}
  {s r b c : T} {n : ℕ}

/-- The six steps, each with its sign. -/
def signed (r b c : T) : Finset T := {r, -r, b, -b, c, -c}

/-- **Three cycles that keep a step**: `C` splits the edges of the steps `r`, `b` and `c` into three
cycles, and the first one has every step `r` but those from the places of `X`. -/
structure Kept (C : Fin 3 → SimpleGraph T) (r b c : T) (X : Finset T) : Prop where
  two : ∀ ρ v, ((C ρ).neighborSet v).encard = 2
  conn : ∀ ρ, (C ρ).Connected
  apart : ∀ ρ ρ', ρ ≠ ρ' → Disjoint (C ρ) (C ρ')
  adj : ∀ v w, (∃ ρ, (C ρ).Adj v w) ↔ v ≠ w ∧ w - v ∈ signed r b c
  kept : ∀ v ∉ X, (C 0).Adj v (v + r)

open Classical in
omit [AddCommGroup T] [DecidableEq T] in
theorem card_adj {D : SimpleGraph T} (h : ∀ v, (D.neighborSet v).encard = 2) (v : T) :
    (Finset.univ.filter fun w => D.Adj v w).card = 2 := by
  have := h v
  rw [Set.encard_eq_coe_toFinset_card] at this
  have e : (D.neighborSet v).toFinset = Finset.univ.filter fun w => D.Adj v w := by ext; simp
  rw [e] at this
  exact_mod_cast this

namespace Kept
variable {X : Finset T}

omit [Fintype T] in
theorem swap (K : Kept C r b c X) : Kept (C ∘ Equiv.swap 1 2) r b c X where
  two ρ := K.two _
  conn ρ := K.conn _
  apart ρ ρ' h := K.apart _ _ ((Equiv.swap (1 : Fin 3) 2).injective.ne h)
  adj v w := by
    rw [← K.adj]
    exact ((Equiv.swap (1 : Fin 3) 2).surjective.exists (p := fun ρ => (C ρ).Adj v w)).symm
  kept v h := by
    have : (C ∘ Equiv.swap 1 2) 0 = C 0 := congrArg C (by decide)
    rw [this]; exact K.kept v h

omit [Fintype T] in
theorem comm (K : Kept C r b c X) : Kept C r c b X := by
  refine ⟨K.two, K.conn, K.apart, fun v w => ?_, K.kept⟩
  rw [K.adj]; simp only [signed, Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype T] in
theorem neg (K : Kept C r b c X) : Kept C r (-b) c X := by
  refine ⟨K.two, K.conn, K.apart, fun v w => ?_, K.kept⟩
  rw [K.adj]; simp only [signed, Finset.mem_insert, Finset.mem_singleton, neg_neg]; tauto

open Classical in
/-- The first cycle has few steps `b`. -/
theorem card_flat (K : Kept C r b c X) (r2 : r + r ≠ 0) (b2 : b + b ≠ 0) (rb : r ≠ b)
    (rb' : r ≠ -b) : (Finset.univ.filter fun t => (C 0).Adj t (t + b)).card ≤ X.card := by
  let F := Finset.univ.filter fun t => (C 0).Adj t (t + b)
  -- four numbers at each place, 2 at most
  let i : Prop → ℕ := fun P => if P then 1 else 0
  have at' : ∀ t, i ((C 0).Adj t (t + r)) + i ((C 0).Adj (t - r) (t - r + r)) +
      i ((C 0).Adj t (t + b)) + i ((C 0).Adj (t - b) (t - b + b)) ≤ 2 := fun t => by
    have h := card_adj (K.two 0) t
    have n1 : t + r ≠ t - r := fun h => r2 (by
      have := congrArg (· - (t - r)) h; simp only [sub_self] at this; rw [← this]; abel)
    have n2 : t + b ≠ t - b := fun h => b2 (by
      have := congrArg (· - (t - b)) h; simp only [sub_self] at this; rw [← this]; abel)
    have n3 : t + r ≠ t + b := fun h => rb (add_left_cancel h)
    have n4 : t + r ≠ t - b := fun h => rb' (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
    have n5 : t - r ≠ t + b := fun h => rb' (by
      rw [sub_eq_add_neg] at h; rw [← add_left_cancel h, neg_neg])
    have n6 : t - r ≠ t - b := fun h => rb (sub_right_injective h)
    have sub : ({t + r, t - r, t + b, t - b} : Finset T).filter ((C 0).Adj t) ⊆
        Finset.univ.filter fun w => (C 0).Adj t w := Finset.filter_subset_filter _ (by simp)
    have := Finset.card_le_card sub
    rw [h, Finset.card_filter, Finset.sum_insert (by simp [n1, n3, n4]),
      Finset.sum_insert (by simp [n5, n6]), Finset.sum_insert (by simp [n2]),
      Finset.sum_singleton] at this
    simp only [sub_add_cancel, i, (C 0).adj_comm (t - r) t, (C 0).adj_comm (t - b) t]
    omega
  have sum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset T)) => at' t
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at sum
  have sh : ∀ y (f : T → ℕ), ∑ t, f (t - y) = ∑ t, f t := fun y f =>
    Equiv.sum_comp (Equiv.subRight y) f
  rw [sh r fun t => i ((C 0).Adj t (t + r)), sh b fun t => i ((C 0).Adj t (t + b))] at sum
  have cF : ∑ t, i ((C 0).Adj t (t + b)) = F.card := (Finset.card_filter _ _).symm
  have cX : Fintype.card T ≤ ∑ t, i ((C 0).Adj t (t + r)) + X.card := by
    have h1 : ∑ t, i ((C 0).Adj t (t + r)) =
        (Finset.univ.filter fun t => (C 0).Adj t (t + r)).card := (Finset.card_filter _ _).symm
    rw [h1, ← Finset.card_univ]
    refine (Finset.card_le_card (fun t _ => ?_)).trans (Finset.card_union_le _ _)
    by_cases h : t ∈ X
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (by simpa using K.kept t h)
  change F.card ≤ _
  omega

end Kept

open Classical in
/-- The edges of the cycle `ρ` from the places with label `P` to those with label `Q`. -/
noncomputable def between (C : Fin 3 → SimpleGraph T) (φ : T →+ ZMod n) (ρ : Fin 3) (P Q : ZMod n) :
    Finset (T × T) :=
  Finset.univ.filter fun e => φ e.1 = P ∧ φ e.2 = Q ∧ (C ρ).Adj e.1 e.2

omit [DecidableEq T] in
theorem mem_between {φ : T →+ ZMod n} {ρ : Fin 3} {P Q : ZMod n} {e : T × T} :
    e ∈ between C φ ρ P Q ↔ φ e.1 = P ∧ φ e.2 = Q ∧ (C ρ).Adj e.1 e.2 := by
  simp [between]

open Classical in
omit [AddCommGroup T] in
/-- At most two edges of a cycle at a place, among some pairs. -/
theorem card_at_le {D : SimpleGraph T} (h : ∀ v, (D.neighborSet v).encard = 2) {S : Finset (T × T)}
    (hS : ∀ e ∈ S, D.Adj e.1 e.2) (x : T) : (S.filter fun e => e.1 = x).card ≤ 2 ∧
      (S.filter fun e => e.2 = x).card ≤ 2 := by
  rw [← card_adj h x]
  constructor
  · refine Finset.card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' h => ?_
    · have he := Finset.mem_filter.1 he
      simpa [← he.2] using hS e he.1
    · have he := (Finset.mem_filter.1 he).2
      have he' := (Finset.mem_filter.1 he').2
      exact Prod.ext (he.trans he'.symm) h
  · refine Finset.card_le_card_of_injOn Prod.fst (fun e he => ?_) fun e he e' he' h => ?_
    · have he := Finset.mem_filter.1 he
      simpa [← he.2] using (hS e he.1).symm
    · have he := (Finset.mem_filter.1 he).2
      have he' := (Finset.mem_filter.1 he').2
      exact Prod.ext h (he.trans he'.symm)

open Classical in
omit [AddCommGroup T] [Fintype T] in
/-- One pair off some others. -/
theorem exists_off {S : Finset (T × T)} {k : ℕ} (L : Fin k → Finset (T × T)) (B : ℕ)
    (h : ∑ i, (L i).card ≤ B) (hS : B < S.card) : ∃ e ∈ S, ∀ i, e ∉ L i := by
  by_contra no
  push Not at no
  have : S ⊆ Finset.univ.biUnion L := fun e he => by
    obtain ⟨i, hi⟩ := no e he
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
  have := (Finset.card_le_card this).trans Finset.card_biUnion_le
  omega

open Classical in
/-- **All steps lead to a tour next door.** The cycles 1 and 2 have an edge each from the tours with
label `P`, one up and one down, away from four given places and from each other. -/
theorem Kept.exists_up_down {X : Finset T} (K : Kept C r b c X) {φ : T →+ ZMod n} (hr : φ r = 1)
    (hb : φ b = 1) (hc : φ c = 1) (one : (1 : ZMod n) ≠ -1) {o : ℕ} {P : ZMod n}
    (fib : (Finset.univ.filter fun t => φ t = P).card = o) (ho : 5 ≤ o) (oX : X.card + 8 ≤ 2 * o)
    (rb : r ≠ b) (rc : r ≠ c) (bc : b ≠ c) (x y : T) :
    ∃ ρ ρ' : Fin 3, (ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1) ∧ ∃ p q u w, (C ρ).Adj p q ∧ (C ρ').Adj u w ∧
      φ p = P ∧ φ q = P + 1 ∧ φ u = P ∧ φ w = P - 1 ∧ q ≠ x ∧ w ≠ y ∧ p ≠ u := by
  set F := Finset.univ.filter fun t => φ t = P with hF
  have mF : ∀ {t}, t ∈ F ↔ φ t = P := fun {t} => by simp [F]
  have pm : P + 1 ≠ P - 1 := fun h => one (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
  have p1 : ∀ {t σ : T}, φ t = P → φ σ = 1 → φ (t + σ) = P + 1 := fun h h' => by
    rw [map_add, h, h']
  have m1 : ∀ {t σ : T}, φ t = P → φ σ = 1 → φ (t - σ) = P - 1 := fun h h' => by
    rw [map_sub, h, h']
  -- up and down, two edges at each place
  have deg : ∀ ρ, (between C φ ρ P (P + 1)).card + (between C φ ρ P (P - 1)).card = 2 * o := by
    intro ρ
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun e h h' => pm
      ((mem_between.1 h).2.1.symm.trans (mem_between.1 h').2.1))]
    have e : between C φ ρ P (P + 1) ∪ between C φ ρ P (P - 1) =
        (F.sigma fun p => Finset.univ.filter fun q => (C ρ).Adj p q).map
          (Equiv.sigmaEquivProd T T).toEmbedding := by
      ext ⟨p, q⟩
      simp only [Finset.mem_union, mem_between, Finset.mem_map_equiv, Finset.mem_sigma, mF,
        Equiv.sigmaEquivProd_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact ⟨h.1, h.2.2⟩
      · rintro ⟨h1, h2⟩
        have h3 := ((K.adj p q).1 ⟨ρ, h2⟩).2
        have h4 : q = p + (q - p) := by abel
        simp only [signed, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h4
        · exact Or.inl ⟨h1, h4 ▸ p1 h1 hr, h2⟩
        · exact Or.inr ⟨h1, by rw [h4, ← sub_eq_add_neg]; exact m1 h1 hr, h2⟩
        · exact Or.inl ⟨h1, h4 ▸ p1 h1 hb, h2⟩
        · exact Or.inr ⟨h1, by rw [h4, ← sub_eq_add_neg]; exact m1 h1 hb, h2⟩
        · exact Or.inl ⟨h1, h4 ▸ p1 h1 hc, h2⟩
        · exact Or.inr ⟨h1, by rw [h4, ← sub_eq_add_neg]; exact m1 h1 hc, h2⟩
    rw [e, Finset.card_map, Finset.card_sigma, Finset.sum_congr rfl fun p _ => card_adj (K.two ρ) p,
      Finset.sum_const, fib, smul_eq_mul, mul_comm]
  -- the edges up, all together
  have all : ∑ ρ, (between C φ ρ P (P + 1)).card = 3 * o := by
    rw [← Finset.card_biUnion fun ρ _ ρ' _ h => Finset.disjoint_left.2 fun e h1 h2 =>
      disjoint_left.1 (K.apart ρ ρ' h) _ _ (mem_between.1 h1).2.2 (mem_between.1 h2).2.2]
    have e : (Finset.univ.biUnion fun ρ => between C φ ρ P (P + 1)) =
        (({r, b, c} : Finset T) ×ˢ F).image fun e => (e.2, e.2 + e.1) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_between, Finset.mem_image,
        Finset.mem_product, mF, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨ρ, h1, h2, h3⟩
        have h4 := ((K.adj p q).1 ⟨ρ, h3⟩).2
        refine ⟨q - p, p, ⟨?_, h1⟩, rfl, by abel⟩
        have h5 : φ (q - p) = 1 := by rw [map_sub, h1, h2]; ring
        have no : ∀ {σ : T}, φ σ = 1 → q - p ≠ -σ := fun hσ h => one (by
          rw [h, map_neg, hσ] at h5; exact h5.symm)
        simp only [signed, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
        rcases h4 with h | h | h | h | h | h
        exacts [Or.inl h, absurd h (no hr), Or.inr (Or.inl h), absurd h (no hb), Or.inr (Or.inr h),
          absurd h (no hc)]
      · rintro ⟨σ, p', ⟨h1, h2⟩, rfl, rfl⟩
        have hσ : φ σ = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> assumption
        obtain ⟨ρ, h⟩ := (K.adj p' (p' + σ)).2 ⟨fun h => one (by
          have : σ = 0 := by simpa using h.symm
          rw [this, map_zero] at hσ; rw [← hσ, neg_zero]), by
          simp only [signed, Finset.mem_insert, Finset.mem_singleton, add_sub_cancel_left] at h1 ⊢
          tauto⟩
        exact ⟨ρ, h2, p1 h2 hσ, h⟩
    rw [e, Finset.card_image_of_injective _ fun e e' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext (add_left_cancel h2) h1, Finset.card_product, fib,
      Finset.card_eq_three.2 ⟨r, b, c, rb, rc, bc, rfl⟩]
  -- the first cycle has nearly one edge up at each place
  have up0 : o ≤ (between C φ 0 P (P + 1)).card + X.card := by
    rw [← fib]
    refine (Finset.card_le_card (t := (F \ X) ∪ X) fun t ht => by
      by_cases h : t ∈ X <;> simp [h, ht]).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ?_ _))
    refine Finset.card_le_card_of_injOn (fun p => (p, p + r)) (fun p hp => ?_)
      fun p _ p' _ h => congrArg Prod.fst h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
    exact mem_between.2 ⟨mF.1 h1, p1 (mF.1 h1) hr, K.kept p h2⟩
  have down0 : o ≤ (between C φ 0 P (P - 1)).card + X.card := by
    rw [← fib]
    refine (Finset.card_le_card (t := (F \ X.image (· + r)) ∪ X.image (· + r)) fun t ht => by
      by_cases h : t ∈ X.image (· + r)
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ht, h⟩)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le))
    refine Finset.card_le_card_of_injOn (fun p => (p, p - r)) (fun p hp => ?_)
      fun p _ p' _ h => congrArg Prod.fst h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
    refine mem_between.2 ⟨mF.1 h1, m1 (mF.1 h1) hr, ?_⟩
    have := K.kept (p - r) fun h => h2 (Finset.mem_image.2 ⟨_, h, by abel⟩)
    rw [sub_add_cancel] at this
    exact this.symm
  rw [Fin.sum_univ_three] at all
  have d0 := deg 0
  have d1 := deg 1
  have d2 := deg 2
  have ad : ∀ {ρ P Q}, ∀ e ∈ between C φ ρ P Q, (C ρ).Adj e.1 e.2 := fun e h =>
    (mem_between.1 h).2.2
  -- one edge of each kind
  have pick : ∀ ρ ρ' : Fin 3, 3 ≤ (between C φ ρ P (P + 1)).card →
      3 ≤ (between C φ ρ' P (P - 1)).card →
      9 ≤ (between C φ ρ P (P + 1)).card + (between C φ ρ' P (P - 1)).card →
      ∃ p q u w, (C ρ).Adj p q ∧ (C ρ').Adj u w ∧
        φ p = P ∧ φ q = P + 1 ∧ φ u = P ∧ φ w = P - 1 ∧ q ≠ x ∧ w ≠ y ∧ p ≠ u := by
    intro ρ ρ' h1 h2 h3
    set U := between C φ ρ P (P + 1)
    set D := between C φ ρ' P (P - 1)
    have kU := fun z => card_at_le (K.two ρ) (S := U) ad z
    have kD := fun z => card_at_le (K.two ρ') (S := D) ad z
    have fin : ∀ e ∈ U, ∀ e' ∈ D, e.2 ≠ x → e'.2 ≠ y → e.1 ≠ e'.1 → ∃ p q u w, (C ρ).Adj p q ∧
        (C ρ').Adj u w ∧ φ p = P ∧ φ q = P + 1 ∧ φ u = P ∧ φ w = P - 1 ∧ q ≠ x ∧ w ≠ y ∧ p ≠ u :=
      fun e he e' he' h4 h5 h6 => by
        have a := mem_between.1 he
        have a' := mem_between.1 he'
        exact ⟨_, _, _, _, a.2.2, a'.2.2, a.1, a.2.1, a'.1, a'.2.1, h4, h5, h6⟩
    rcases Nat.lt_or_ge D.card 5 with h | h
    · obtain ⟨e', he', a'⟩ := exists_off (S := D) ![D.filter fun e => e.2 = y] 2
        (by simpa using (kD y).2) (by omega)
      obtain ⟨e, he, a⟩ := exists_off (S := U) ![U.filter fun e => e.2 = x,
        U.filter fun e => e.1 = e'.1] 4
        (by
          have := (kU x).2
          have := (kU e'.1).1
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
        (by omega)
      have a0 := a 0
      have a1 := a 1
      have b0 := a' 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter, he, he',
        true_and] at a0 a1 b0
      exact fin e he e' he' a0 b0 a1
    · obtain ⟨e, he, a⟩ := exists_off (S := U) ![U.filter fun e => e.2 = x] 2
        (by simpa using (kU x).2) (by omega)
      obtain ⟨e', he', a'⟩ := exists_off (S := D) ![D.filter fun e => e.2 = y,
        D.filter fun e' => e'.1 = e.1] 4
        (by
          have := (kD y).2
          have := (kD e.1).1
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
        (by omega)
      have a0 := a 0
      have b0 := a' 0
      have b1 := a' 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter, he, he',
        true_and] at a0 b0 b1
      exact fin e he e' he' a0 b0 (Ne.symm b1)
  by_cases h : 3 ≤ (between C φ 1 P (P + 1)).card ∧ 3 ≤ (between C φ 2 P (P - 1)).card ∧
      9 ≤ (between C φ 1 P (P + 1)).card + (between C φ 2 P (P - 1)).card
  · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, pick 1 2 h.1 h.2.1 h.2.2⟩
  · exact ⟨2, 1, Or.inr ⟨rfl, rfl⟩, pick 2 1 (by omega) (by omega) (by omega)⟩

/-- The place of a tour label, counted from the label of `t₀`. -/
def idx (φ : T →+ ZMod n) (t₀ t : T) : ℕ := (φ t - φ t₀).val

section idx
omit [Fintype T] [DecidableEq T]
variable {φ : T →+ ZMod n} {t₀ : T}

theorem idx_spec [NeZero n] (t : T) : idx φ t₀ t < n ∧ φ t = φ t₀ + (idx φ t₀ t : ℕ) :=
  ⟨ZMod.val_lt _, by simp [idx]⟩

theorem idx_eq {t : T} {i : ℕ} (hi : i < n) (h : φ t = φ t₀ + (i : ℕ)) : idx φ t₀ t = i := by
  rw [idx, h, add_sub_cancel_left, ZMod.val_natCast_of_lt hi]

end idx

/-- The two colours: along the path they alternate, and the last tour has the colour that `q` has
not. -/
def shade (φ : T →+ ZMod n) (t₀ q t : T) : Bool :=
  if idx φ t₀ t = n - 1 then !decide (idx φ t₀ q % 2 = 0) else decide (idx φ t₀ t % 2 = 0)

/-- **The start.** What the edges next to the last tour must be. -/
structure LastEdges (C : Fin 3 → SimpleGraph T) (φ : T →+ ZMod n) (r t₀ : T) (ρ ρ' : Fin 3)
    (p q u w : T) : Prop where
  pq : (C ρ).Adj p q
  uw : (C ρ').Adj u w
  hp : idx φ t₀ p = n - 1
  hq : idx φ t₀ q ≠ n - 1
  same : shade φ t₀ q u = shade φ t₀ q w
  off : ∀ t ∈ ({q, u, w} : Set T), ∀ i ≤ n - 2, t ≠ t₀ + i • r
  up : u ≠ p
  uq : u ≠ q
  wp : w ≠ p
  wq : w ≠ q

section final
variable {X : Finset T} {φ : T →+ ZMod n} {k : ℕ} {t₀ : T}

theorem Kept.finish (K : Kept C r b c X) (hr : φ r = 1)
    (ker : ∀ t, φ t = 0 ↔ t ∈ AddSubgroup.zmultiples s) (n3 : 3 ≤ n) (odd : Odd n)
    (size : k = 0 ∨ 3 * n + 26 ≤ Fintype.card T)
    (free : ∀ i < n - 2, t₀ + i • r ∉ X ∧ t₀ + s + i • r ∉ X) (hs : s ≠ 0)
    (start : Odd k ∨ ∃ p q u w, LastEdges C φ r t₀ 1 2 p q u w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨l, -, cls⟩ := exists_labels s
  have lab : ∀ {t t'}, l t = l t' ↔ idx φ t₀ t = idx φ t₀ t' := fun {t t'} => by
    rw [cls, idx, idx, (ZMod.val_injective n).eq_iff, sub_left_inj, eq_comm, ← sub_eq_zero,
      ← map_sub, ker, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    refine exists_congr fun j => ?_
    rw [eq_sub_iff_add_eq', eq_comm]
  have φs : φ s = 0 := (ker s).2 (AddSubgroup.mem_zmultiples s)
  have next : ∀ i, t₀ + (i + 1) • r = t₀ + i • r + r := fun i => by rw [succ_nsmul, add_assoc]
  have hf : ∀ i < n, idx φ t₀ (t₀ + i • r) = i := fun i hi => idx_eq hi (by simp [hr])
  have hC : ∀ ρ, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (⨆ r, C r) (C ρ) := fun ρ =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨le_iSup C ρ, K.two ρ⟩, K.conn ρ⟩
  have main : ∀ {p q}, idx φ t₀ p = n - 1 → idx φ t₀ q ≠ n - 1 → _ →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := fun {p q} hp hq start =>
    isHamiltonDecomposableInto_of_path hC K.apart hs cls (f := fun i => t₀ + i • r) (z := n - 2)
      (by omega) (size.imp_right fun h => by omega)
      (fun i hi => by simp only [next]; exact K.kept _ (free i hi).1)
      (fun i hi => by
        have := K.kept _ (free i hi).2
        simp only [next]
        convert this using 1 <;> abel)
      (fun i j hi hj h => by
        rwa [lab, hf i (by omega), hf j (by omega)] at h) (p := p) (q := q)
      (fun i hi h => by
        rw [lab, hp, hf i (by omega)] at h; omega)
      (fun t => by
        have := (idx_spec (φ := φ) (t₀ := t₀) t).1
        by_cases h : idx φ t₀ t = n - 1
        · exact Or.inl (lab.2 (h.trans hp.symm))
        · exact Or.inr ⟨idx φ t₀ t, by omega, lab.2 (hf _ this).symm⟩)
      (fun h => hq ((lab.1 h).symm.trans hp))
      (Or.inl (by obtain ⟨j, hj⟩ := odd; omega)) start
  rcases Nat.even_or_odd k with hk | hk
  · obtain h | ⟨p, q, u, w, E⟩ := start
    · exact absurd hk (Nat.not_even_iff_odd.2 h)
    refine main E.hp E.hq (Or.inr ⟨hk, E.pq, E.off q (by simp), shade φ t₀ q, fun t => ?_,
      fun i hi => ?_, ?_, u, w, E.uw, E.same,
      fun i hi => ⟨E.off u (by simp) i hi, E.off w (by simp) i hi⟩, E.up, E.uq, E.wp, E.wq⟩)
    · have : idx φ t₀ (t + s) = idx φ t₀ t := by rw [idx, idx, map_add, φs, add_zero]
      simp only [shade, this]
    · simp only [shade, hf i (by omega), hf (i + 1) (by omega), show i ≠ n - 1 by omega,
        show i + 1 ≠ n - 1 by omega, ite_false, ne_eq, decide_eq_decide]
      omega
    · simp [shade, E.hp, E.hq]
  · obtain ⟨p, q, pq, hp, hq⟩ : ∃ p q, (C 0).Adj p q ∧ idx φ t₀ p = n - 1 ∧
        idx φ t₀ q ≠ n - 1 := by
      by_contra no
      push Not at no
      have : ∀ v w, idx φ t₀ v = n - 1 → idx φ t₀ w = n - 1 := fun v w h => by
        obtain ⟨W⟩ := (K.conn 0).preconnected v w
        induction W with
        | nil => exact h
        | cons h' _ ih => exact ih (no _ _ h' h)
      have := this (t₀ + (n - 1) • r) (t₀ + 0 • r) (hf _ (by omega))
      rw [hf 0 (by omega)] at this
      omega
    exact main hp hq (Or.inl ⟨hk, pq⟩)

omit [Fintype T] [DecidableEq T] in
theorem LastEdges.swap {ρ ρ' : Fin 3} {p q u w : T} (E : LastEdges C φ r t₀ ρ ρ' p q u w)
    (h : ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1) :
    LastEdges C φ r t₀ 1 2 p q u w ∨ LastEdges (C ∘ Equiv.swap 1 2) φ r t₀ 1 2 p q u w := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact Or.inl E
  · refine Or.inr { E with pq := ?_, uw := ?_ }
    · have : (C ∘ Equiv.swap 1 2) 1 = C 2 := congrArg C (by decide)
      rw [this]; exact E.pq
    · have : (C ∘ Equiv.swap 1 2) 2 = C 1 := congrArg C (by decide)
      rw [this]; exact E.uw

/-- All steps lead to a tour next door. -/
theorem Kept.exists_ends_near (K : Kept C r b c X) (hr : φ r = 1) (hb : φ b = 1) (hc : φ c = 1)
    (n3 : 3 ≤ n) (odd : Odd n) {o : ℕ}
    (fib : ∀ P, (Finset.univ.filter fun t => φ t = P).card = o) (ho : 5 ≤ o)
    (oX : X.card + 8 ≤ 2 * o) (rb : r ≠ b) (rc : r ≠ c) (bc : b ≠ c) :
    ∃ ρ ρ' : Fin 3, (ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1) ∧
      ∃ p q u w, LastEdges C φ r t₀ ρ ρ' p q u w := by
  have : NeZero n := ⟨by omega⟩
  have cast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have cast2 : ((n - 2 : ℕ) : ZMod n) = -1 - 1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring
  have one : (1 : ZMod n) ≠ -1 := fun h => by
    have h1 : ((1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by rw [cast, Nat.cast_one]; exact h
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    omega
  obtain ⟨ρ, ρ', h, p, q, u, w, pq, uw, hp, hq, hu, hw, qx, wy, pu⟩ :=
    K.exists_up_down hr hb hc one (fib (φ t₀ - 1)) ho oX rb rc bc t₀ (t₀ + (n - 2) • r)
  have ip : idx φ t₀ p = n - 1 := idx_eq (by omega) (by rw [hp, cast]; ring)
  have iu : idx φ t₀ u = n - 1 := idx_eq (by omega) (by rw [hu, cast]; ring)
  have iq : idx φ t₀ q = 0 := idx_eq (by omega) (by rw [hq]; simp)
  have iw : idx φ t₀ w = n - 2 := idx_eq (by omega) (by rw [hw, cast2]; ring)
  have hf : ∀ i < n, idx φ t₀ (t₀ + i • r) = i := fun i hi => idx_eq hi (by simp [hr])
  have ne : ∀ {t t' : T}, idx φ t₀ t ≠ idx φ t₀ t' → t ≠ t' := fun h h' => h (by rw [h'])
  refine ⟨ρ, ρ', h, p, q, u, w, pq, uw, ip, by omega, ?_, ?_, pu.symm, ne (by omega),
    ne (by omega), ne (by omega)⟩
  · obtain ⟨j, hj⟩ := odd
    have : (n - 2) % 2 = 1 := by omega
    simp [shade, iu, iw, iq, show n - 2 ≠ n - 1 by omega, this]
  · rintro t ht i hi rfl
    have hi' := hf i (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with ht | ht | ht <;> rw [ht] at hi'
    · obtain rfl : i = 0 := by omega
      exact qx (by rw [← ht]; simp)
    · omega
    · obtain rfl : i = n - 2 := by omega
      exact wy ht.symm

open Classical in
/-- One step leads farther. -/
theorem Kept.exists_ends_far (K : Kept C r b c X) (hr : φ r = 1) (even : (φ b).val % 2 = 0)
    (lo : 2 ≤ (φ b).val) (hi : (φ b).val + 3 ≤ n) {o : ℕ}
    (fib : ∀ P, (Finset.univ.filter fun t => φ t = P).card = o) (ho : 6 ≤ o)
    (oX : X.card + 8 ≤ 2 * o) (r2 : r + r ≠ 0) (b2 : b + b ≠ 0) (rb : r ≠ b) (rb' : r ≠ -b)
    (hc : φ c ≠ 0) : ∃ ρ ρ' : Fin 3, (ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1) ∧
      ∃ p q u w, LastEdges C φ r t₀ ρ ρ' p q u w := by
  have : NeZero n := ⟨by omega⟩
  have cast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have hf : ∀ i < n, idx φ t₀ (t₀ + i • r) = i := fun i hi => idx_eq hi (by simp [hr])
  have hφb : φ b = ((φ b).val : ℕ) := by simp
  set β := (φ b).val with hβ
  have ne : ∀ {t t' : T}, idx φ t₀ t ≠ idx φ t₀ t' → t ≠ t' := fun h h' => h (by rw [h'])
  -- a step `b` that is not on the first cycle
  obtain ⟨u, hu, uX, u1, u2⟩ : ∃ u, idx φ t₀ u ≤ 1 ∧ ¬ (C 0).Adj u (u + b) ∧
      u ≠ t₀ + idx φ t₀ u • r ∧ u + b ≠ t₀ + (idx φ t₀ u + β) • r := by
    by_contra no
    push Not at no
    have sub : ((Finset.univ.filter fun t => φ t = φ t₀) ∪
        Finset.univ.filter fun t => φ t = φ t₀ + 1) ⊆
        (Finset.univ.filter fun t => (C 0).Adj t (t + b)) ∪
          {t₀ + 0 • r, t₀ + 1 • r, t₀ + (0 + β) • r - b, t₀ + (1 + β) • r - b} := fun u hu => by
      have hu' : idx φ t₀ u = 0 ∨ idx φ t₀ u = 1 := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu.imp (fun h => idx_eq (by omega) (by simp [h])) fun h =>
          idx_eq (by omega) (by simp [h])
      by_cases h : (C 0).Adj u (u + b)
      · exact Finset.mem_union_left _ (by simpa using h)
      · refine Finset.mem_union_right _ ?_
        have h1 := no u (by omega) h
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : u = t₀ + idx φ t₀ u • r
        · rcases hu' with h3 | h3 <;> rw [h3] at h2 <;> tauto
        · have h4 := eq_sub_of_add_eq (h1 h2)
          rcases hu' with h3 | h3 <;> rw [h3] at h4 <;> tauto
    have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint, fib, fib] at h1
    · have h2 := K.card_flat r2 b2 rb rb'
      have h3 : ({t₀ + 0 • r, t₀ + 1 • r, t₀ + (0 + β) • r - b, t₀ + (1 + β) • r - b} :
        Finset T).card ≤ 4 := Finset.card_le_four
      omega
    · refine Finset.disjoint_left.2 fun t h h' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      have h1 : idx φ t₀ t = 0 := idx_eq (by omega) (by simp [h])
      have h2 : idx φ t₀ t = 1 := idx_eq (by omega) (by simp [h'])
      omega
  have iw : idx φ t₀ (u + b) = idx φ t₀ u + β := idx_eq (by omega) (by
    rw [map_add, (idx_spec (φ := φ) (t₀ := t₀) u).2, hφb]; push_cast; ring)
  obtain ⟨ρ', h'⟩ := (K.adj u (u + b)).2 ⟨ne (by omega), by simp [signed]⟩
  have h0 : ρ' ≠ 0 := by rintro rfl; exact uX h'
  obtain ⟨ρ, h⟩ : ∃ ρ : Fin 3, ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1 := by
    have : ρ' = 1 ∨ ρ' = 2 := by omega
    rcases this with h | h
    exacts [⟨2, Or.inr ⟨rfl, h⟩⟩, ⟨1, Or.inl ⟨rfl, h⟩⟩]
  -- the edges from the last tour, but for ten
  let F := Finset.univ.filter fun t => φ t = φ t₀ - 1
  let S : Finset (T × T) := Finset.univ.filter fun e => φ e.1 = φ t₀ - 1 ∧ (C ρ).Adj e.1 e.2
  have cS : S.card = 2 * o := by
    have e : S = (F.sigma fun p => Finset.univ.filter fun q => (C ρ).Adj p q).map
        (Equiv.sigmaEquivProd T T).toEmbedding := by
      ext ⟨p, q⟩
      simp [S, F, Finset.mem_map_equiv]
    rw [e, Finset.card_map, Finset.card_sigma, Finset.sum_congr rfl fun p _ => card_adj (K.two ρ) p,
      Finset.sum_const, fib, smul_eq_mul, mul_comm]
  have aS : ∀ e ∈ S, (C ρ).Adj e.1 e.2 := fun e he => (Finset.mem_filter.1 he).2.2
  let g : T → T := fun σ => t₀ + (φ σ - 1).val • r
  obtain ⟨⟨p, q⟩, he, a⟩ := exists_off (S := S) ![S.filter fun e => e.2 = u,
    S.filter fun e => e.2 = u + b, (signed r b c).image fun σ => (g σ - σ, g σ)] 10
    (by
      have h1 := (card_at_le (K.two ρ) aS u).2
      have h2 := (card_at_le (K.two ρ) aS (u + b)).2
      have h3 : ((signed r b c).image fun σ => (g σ - σ, g σ)).card ≤ 6 :=
        Finset.card_image_le.trans Finset.card_le_six
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega) (by omega)
  have a0 := a 0
  have a1 := a 1
  have a2 := a 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_filter, he,
    true_and] at a0 a1 a2
  have pq := aS _ he
  have hp : φ p = φ t₀ - 1 := (Finset.mem_filter.1 he).2.1
  have ip : idx φ t₀ p = n - 1 := idx_eq (by omega) (by rw [hp, cast]; ring)
  have qoff : ∀ i < n, q ≠ t₀ + i • r := fun i hi h => a2 (by
    refine Finset.mem_image.2 ⟨q - p, ((K.adj p q).1 ⟨ρ, pq⟩).2, ?_⟩
    have h1 : g (q - p) = q := by
      have : φ (q - p) - 1 = (i : ℕ) := by rw [map_sub, hp, h]; simp [hr]
      simp only [g]
      rw [this, ZMod.val_natCast_of_lt hi, h]
    rw [h1, sub_sub_cancel])
  have one : (1 : ZMod n) ≠ 0 := fun h => by
    have h2 := congrArg ZMod.val (show ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) by simpa using h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    omega
  have hb : φ b ≠ 0 := fun h => by rw [hβ, h, ZMod.val_zero] at lo; omega
  have iq : idx φ t₀ q ≠ n - 1 := fun h => by
    have h1 : φ (q - p) = 0 := by
      rw [map_sub, (idx_spec (φ := φ) (t₀ := t₀) q).2, (idx_spec (φ := φ) (t₀ := t₀) p).2, h, ip,
        sub_self]
    have h2 := ((K.adj p q).1 ⟨ρ, pq⟩).2
    simp only [signed, Finset.mem_insert, Finset.mem_singleton] at h2
    have no : ∀ {σ : T}, φ σ ≠ 0 → q - p ≠ σ ∧ q - p ≠ -σ := fun hσ =>
      ⟨fun h => hσ (h ▸ h1), fun h => hσ (by rwa [h, map_neg, neg_eq_zero] at h1)⟩
    have := no (σ := r) (by rwa [hr])
    have := no hb
    have := no hc
    tauto
  refine ⟨ρ, ρ', h, p, q, u, u + b, pq, h', ip, iq, ?_, ?_, ne (by omega), Ne.symm a0,
    ne (by omega), Ne.symm a1⟩
  · simp only [shade, iw, show idx φ t₀ u ≠ n - 1 by omega, show idx φ t₀ u + β ≠ n - 1 by omega,
      ite_false, decide_eq_decide]
    omega
  · rintro t ht i hi ht'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact qoff i (by omega) ht'
    · have := hf i (by omega)
      rw [← ht'] at this
      exact u1 (by rw [this]; exact ht')
    · have := hf i (by omega)
      rw [← ht', iw] at this
      exact u2 (by rw [this]; exact ht')

/-- **One layer whose first cycle keeps a step.** `C` splits the steps `r`, `b`, `c` into three
cycles, and the first one has the steps `r` but for those from `X`. The step `s` makes an odd number
`n` of tours, `r` goes from each to the next one, and neither `b` nor `c` stays on a tour. If `r`
goes from `t₀` through `n - 1` tours along the first cycle, and also from `t₀ + s`, then two layers,
or more, split into four cycles. -/
theorem Kept.isHamiltonDecomposableInto (K : Kept C r b c X) (hr : φ r = 1) (hb : φ b ≠ 0)
    (hc : φ c ≠ 0) (ker : ∀ t, φ t = 0 ↔ t ∈ AddSubgroup.zmultiples s) (n3 : 3 ≤ n) (odd : Odd n)
    {o : ℕ} (fib : ∀ P, (Finset.univ.filter fun t => φ t = P).card = o) (ho : 6 ≤ o)
    (oX : X.card + 8 ≤ 2 * o) (rb : r ≠ b) (rb' : r ≠ -b) (rc : r ≠ c) (rc' : r ≠ -c) (bc : b ≠ c)
    (bc' : b ≠ -c) (size : k = 0 ∨ 3 * n + 26 ≤ Fintype.card T)
    (free : ∀ i < n - 2, t₀ + i • r ∉ X ∧ t₀ + s + i • r ∉ X) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
  have : NeZero n := ⟨by omega⟩
  have hs : s ≠ 0 := by
    rintro rfl
    have h := fib 0
    have : (Finset.univ.filter fun t => φ t = 0) = {0} := by
      ext t; simp [ker, AddSubgroup.zmultiples_zero_eq_bot]
    rw [this, Finset.card_singleton] at h
    omega
  have dbl : ∀ x : ZMod n, x + x = 0 → x = 0 := fun x h => by
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_add, ZMod.val_zero] at h1
    have h2 := ZMod.val_lt x
    refine (ZMod.val_eq_zero x).1 ?_
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h1
    obtain ⟨m, hm⟩ := odd
    have : j < 2 := by by_contra h3; have := Nat.mul_le_mul_left n (not_lt.1 h3); omega
    interval_cases j <;> omega
  have one : (1 : ZMod n) ≠ 0 := fun h => by
    have h2 := congrArg ZMod.val (show ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) by simpa using h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    omega
  have dbl' : ∀ {t : T}, φ t ≠ 0 → t + t ≠ 0 := fun h h' => h (dbl _ (by
    rw [← map_add, h', map_zero]))
  have sup : ⨆ ρ, (C ∘ Equiv.swap 1 2) ρ = ⨆ ρ, C ρ := (Equiv.swap (1 : Fin 3) 2).iSup_comp (g := C)
  -- with the edges found, in any order
  have fin' : ∀ {b c}, Kept C r b c X → (∃ ρ ρ' : Fin 3, (ρ = 1 ∧ ρ' = 2 ∨ ρ = 2 ∧ ρ' = 1) ∧
      ∃ p q u w, LastEdges C φ r t₀ ρ ρ' p q u w) → PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
    rintro b c K ⟨ρ, ρ', h, p, q, u, w, E⟩
    rcases E.swap h with E | E
    · exact K.finish hr ker n3 odd size free hs (Or.inr ⟨_, _, _, _, E⟩)
    · rw [← sup]
      exact K.swap.finish hr ker n3 odd size free hs (Or.inr ⟨_, _, _, _, E⟩)
  -- a step that leads farther
  have far : ∀ {b c}, Kept C r b c X → φ b ≠ 0 → φ c ≠ 0 → r ≠ b → r ≠ -b → φ b ≠ 1 → φ b ≠ -1 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := by
    intro b c K hb hc rb rb' b1 b1'
    have v0 : (φ b).val ≠ 0 := fun h => hb ((ZMod.val_eq_zero _).1 h)
    have v1 : (φ b).val ≠ 1 := fun h => b1 (by rw [← ZMod.natCast_zmod_val (φ b), h]; simp)
    have v2 : (φ b).val ≠ n - 1 := fun h => b1' (by
      rw [← ZMod.natCast_zmod_val (φ b), h, Nat.cast_sub (by omega), ZMod.natCast_self]; simp)
    have v3 := ZMod.val_lt (φ b)
    obtain ⟨m, hm⟩ := odd
    rcases Nat.mod_two_eq_zero_or_one (φ b).val with h | h
    · exact fin' K (K.exists_ends_far hr h (by omega) (by omega) fib ho oX (dbl' (by rwa [hr]))
        (dbl' hb) rb rb' hc)
    · have v : (φ (-b)).val = n - (φ b).val := by
        have : NeZero (φ b) := ⟨hb⟩
        rw [map_neg, ZMod.val_neg_of_ne_zero]
      exact fin' K.neg (K.neg.exists_ends_far hr (by omega) (by omega) (by omega) fib ho oX
        (dbl' (by rwa [hr])) (dbl' (by rwa [map_neg, neg_ne_zero])) rb' (by rwa [neg_neg]) hc)
  have near : ∀ {b c}, Kept C r b c X → φ b = 1 → φ c = 1 → r ≠ b → r ≠ c → b ≠ c →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (⨆ r, C r) (k + 2) ⊔ steep (Equiv.addRight s) (k + 2)) 4 := fun K hb hc rb rc bc =>
    fin' K (K.exists_ends_near hr hb hc n3 odd fib (by omega) oX rb rc bc)
  by_cases b1 : φ b = 1 ∨ φ b = -1
  swap
  · push Not at b1
    exact far K hb hc rb rb' b1.1 b1.2
  by_cases c1 : φ c = 1 ∨ φ c = -1
  swap
  · push Not at c1
    exact far K.comm hc hb rc rc' c1.1 c1.2
  have bn : φ b = -1 → φ (-b) = 1 := fun h => by rw [map_neg, h, neg_neg]
  have cn : φ c = -1 → φ (-c) = 1 := fun h => by rw [map_neg, h, neg_neg]
  rcases b1 with b1 | b1 <;> rcases c1 with c1 | c1
  · exact near K b1 c1 rb rc bc
  · exact near K.comm.neg.comm b1 (cn c1) rb rc' bc'
  · exact near K.neg (bn b1) c1 rb' rc fun h => bc' (by rw [← h, neg_neg])
  · exact near K.neg.comm.neg.comm (bn b1) (cn c1) rb' rc' fun h => bc (neg_injective h)

end final

end LayerStages
