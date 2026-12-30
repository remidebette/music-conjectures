module

public import MusicConjectures.Paths.ThreeTours

/-!
# An even number of layers when the steps up make two tours

As in `ThreeTours.lean`, each layer holds three Hamilton cycles, and the first gap is filled with
one edge of each. Here the multiples of `s` have index 2: they and the other places are two circles
of `q` places.

* `round_inside`: an edge across, one inside the first circle and one inside the second leave one
  tour.
* `round_across`: three edges across leave one tour if their ends come in opposite orders on the
  two circles.
* `Two.exists_across`: if the first is impossible, two of the cycles have all their edges across. A
  cycle has as many edges inside the one circle as inside the other, so two cycles with three such
  edges are enough, or two with one if the third cycle has more than eight edges across.
* `Two.no_order`: then take an edge across of the third cycle, and count the places of both circles
  from its ends. If no two edges of the first two cycles are in opposite orders, the ends climb too
  fast: from a place to the second next, the smallest end grows by three, but for four places.
* **`isHamiltonDecomposableInto_of_layers_two_tours`**: a step `a` whose multiples have index 2,
  and six steps that generate a subgroup of even index. The graph splits into four Hamilton cycles
  if the index is 2 and the subgroup has 14 elements or more, or if it has 19 or more.

The same plan is in a preprint that is not refereed, and of which we know no confirmation: Q. Peng
and P. Wu, *Hamilton decompositions of eight-regular abelian Cayley graphs* (zenodo.25152780), Lemma
10.2 pp. 26–27, by hand for circles of 13 places or more and by computer below, with the same
count of the edges inside and the same opposite orders. The proof here does not rest on it: it takes
circles of 7 places or more, without a list of cases.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-! ### One tour -/

section round

variable {α : Type*} {f : T → α} {x y : T} {q i j i' j' : ℕ}

/-- A circle with three ends, at `0`, `i` and `j`. -/
theorem three_ends (hq : q • s = 0) (hi : 0 < i) (ij : i < j) (jq : j < q)
    (h : ∀ k, 0 < k → k < q → k ≠ i → k ≠ j → f (x + k • s + s) = f (x + k • s)) :
    f (x + s) = f (x + i • s) ∧ f (x + i • s + s) = f (x + j • s) ∧ f (x + j • s + s) = f x ∧
      ∀ k < q, f (x + k • s) = f x ∨ f (x + k • s) = f (x + i • s) ∨
        f (x + k • s) = f (x + j • s) := by
  have go : ∀ n n', n < n' → n' ≤ q → (∀ k, n < k → k < n' → k ≠ i ∧ k ≠ j) →
      f (x + n • s + s) = f (x + n' • s) := by
    intro n n' hn
    induction n', hn using Nat.le_induction with
    | base => intro _ _; rw [succ_nsmul, add_assoc]
    | succ n' hn ih =>
      intro hq' no
      rw [ih (by omega) fun k k1 k2 => no k k1 (by omega), succ_nsmul, ← add_assoc]
      exact (h n' (by omega) (by omega) (no n' hn (by omega)).1 (no n' hn (by omega)).2).symm
  have g0 := go 0 i hi (by omega) fun k _ _ => by omega
  have g1 := go i j ij (by omega) fun k _ _ => by omega
  have g2 := go j q jq le_rfl fun k _ _ => by omega
  rw [zero_nsmul, add_zero] at g0
  rw [hq, add_zero] at g2
  refine ⟨g0, g1, g2, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp
  rcases le_or_gt k i with k1 | k1
  · right; left
    have := go 0 k k0 hk.le fun k' _ _ => by omega
    rw [zero_nsmul, add_zero] at this
    rw [← this, g0]
  rcases le_or_gt k j with k2 | k2
  · right; right
    rw [← go i k k1 hk.le fun k' _ _ => by omega, g1]
  · left
    rw [← go j k k2 hk.le fun k' _ _ => by omega, g2]

/-- An edge between the two circles, from `x` to `y`, and one inside each. -/
theorem round_inside (hq : q • s = 0)
    (cover : ∀ t, (∃ k < q, t = x + k • s) ∨ ∃ k < q, t = y + k • s)
    (hi : 0 < i) (ij : i < j) (jq : j < q) (hi' : 0 < i') (ij' : i' < j') (jq' : j' < q)
    (h : ∀ k, 0 < k → k < q → k ≠ i → k ≠ j → f (x + k • s + s) = f (x + k • s))
    (h' : ∀ k, 0 < k → k < q → k ≠ i' → k ≠ j' → f (y + k • s + s) = f (y + k • s))
    (e : f x = f y) (e1 : f (x + i • s) = f (x + j • s))
    (e1' : f (x + i • s + s) = f (x + j • s + s)) (e2 : f (y + i' • s) = f (y + j' • s))
    (e2' : f (y + i' • s + s) = f (y + j' • s + s)) (t t' : T) : f t = f t' := by
  obtain ⟨-, a2, a3, a4⟩ := three_ends hq hi ij jq h
  obtain ⟨-, b2, b3, b4⟩ := three_ends hq hi' ij' jq' h'
  have u1 : f (x + j • s) = f x := by rw [← a2, e1', a3]
  have u2 : f (y + j' • s) = f y := by rw [← b2, e2', b3]
  have main : ∀ t, f t = f x := fun t => by
    rcases cover t with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · rcases a4 k hk with l | l | l <;> rw [l]
      exacts [e1.trans u1, u1]
    · rcases b4 k hk with l | l | l <;> rw [l]
      exacts [e.symm, e2.trans (u2.trans e.symm), u2.trans e.symm]
  exact (main t).trans (main t').symm

/-- Three edges between the two circles, in opposite orders. -/
theorem round_across (hq : q • s = 0)
    (cover : ∀ t, (∃ k < q, t = x + k • s) ∨ ∃ k < q, t = y + k • s)
    (hi : 0 < i) (ij : i < j) (jq : j < q) (hi' : 0 < i') (ij' : i' < j') (jq' : j' < q)
    (h : ∀ k, 0 < k → k < q → k ≠ i → k ≠ j → f (x + k • s + s) = f (x + k • s))
    (h' : ∀ k, 0 < k → k < q → k ≠ i' → k ≠ j' → f (y + k • s + s) = f (y + k • s))
    (e : f x = f y) (e1 : f (x + i • s) = f (y + j' • s))
    (e1' : f (x + i • s + s) = f (y + j' • s + s)) (e2 : f (x + j • s) = f (y + i' • s))
    (e2' : f (x + j • s + s) = f (y + i' • s + s)) (t t' : T) : f t = f t' := by
  obtain ⟨a1, a2, a3, a4⟩ := three_ends hq hi ij jq h
  obtain ⟨b1, b2, b3, b4⟩ := three_ends hq hi' ij' jq' h'
  have u1 : f (x + j • s) = f x := by rw [← a2, e1', b3, e]
  have u2 : f (x + i • s) = f x := by rw [e1, ← b2, ← e2', a3]
  have main : ∀ t, f t = f x := fun t => by
    rcases cover t with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · rcases a4 k hk with l | l | l <;> rw [l]
      exacts [u2, u1]
    · rcases b4 k hk with l | l | l <;> rw [l]
      exacts [e.symm, e2.symm.trans u1, e1.symm.trans u2]
  exact (main t).trans (main t').symm

end round

namespace Two

/-! ### The ends climb too fast -/

/-- **There are two edges in opposite orders.** `B t` and `D t` are the ends of the edges of two
cycles from the place `t`. -/
theorem no_order {q : ℕ} (hq : 4 ≤ q) {B D : ℕ → Finset ℕ} (hB : ∀ t < q, (B t).card = 2)
    (hD : ∀ t < q, (D t).card = 2) (lB : ∀ t, ∀ y ∈ B t, y < q) (lD : ∀ t, ∀ y ∈ D t, y < q)
    (dis : ∀ t, Disjoint (B t) (D t)) (zB : ((Finset.range q).filter fun t => 0 ∈ B t).card ≤ 2)
    (zD : ((Finset.range q).filter fun t => 0 ∈ D t).card ≤ 2)
    (h : ∀ t t', 0 < t → t < t' → t' < q → ∀ y y', 0 < y → 0 < y' →
      (y ∈ B t ∧ y' ∈ D t' ∨ y ∈ D t ∧ y' ∈ B t') → y ≤ y') : False := by
  classical
  let S : ℕ → Finset ℕ := fun t => (B t ∪ D t).erase 0
  let z : ℕ → ℕ := fun t => if 0 ∈ B t ∪ D t then 1 else 0
  have cS : ∀ t < q, (S t).card + z t = 4 := fun t ht => by
    have c : (B t ∪ D t).card = 4 := by
      rw [Finset.card_union_of_disjoint (dis t), hB t ht, hD t ht]
    by_cases k : 0 ∈ B t ∪ D t
    · simp only [S, z, ite_true, k]
      rw [Finset.card_erase_of_mem k, c]
    · simp only [S, z, k, ite_false]
      rw [Finset.erase_eq_of_notMem k, c]
  -- the smallest and the largest end
  have ex : ∀ t, ∃ u M, t < q → 1 ≤ u ∧ M < q ∧ u + 3 ≤ M + z t ∧
      (∀ y ∈ S t, u ≤ y) ∧ u ∈ S t ∧ M ∈ S t := by
    intro t
    by_cases ht : t < q
    · have c := cS t ht
      have ne : (S t).Nonempty := by
        rw [← Finset.card_pos]
        have : z t ≤ 1 := by simp only [z]; split_ifs <;> omega
        omega
      refine ⟨(S t).min' ne, (S t).max' ne, fun _ => ⟨?_, ?_, ?_, fun y => (S t).min'_le y,
        (S t).min'_mem ne, (S t).max'_mem ne⟩⟩
      · exact Nat.pos_of_ne_zero (Finset.mem_erase.1 ((S t).min'_mem ne)).1
      · rcases Finset.mem_union.1 (Finset.mem_erase.1 ((S t).max'_mem ne)).2 with k | k
        exacts [lB _ _ k, lD _ _ k]
      · have sub : S t ⊆ Finset.Icc ((S t).min' ne) ((S t).max' ne) := fun y hy =>
          Finset.mem_Icc.2 ⟨(S t).min'_le y hy, (S t).le_max' y hy⟩
        have := Finset.card_le_card sub
        rw [Nat.card_Icc] at this
        have := (S t).min'_le_max' ne
        omega
    · exact ⟨0, 0, fun k => absurd k ht⟩
  choose u M huM using ex
  -- a set of two has an element other than 0
  have pos : ∀ F : Finset ℕ, F.card = 2 → ∃ y ∈ F, 0 < y := fun F hF => by
    obtain ⟨y, hy, k⟩ := Finset.exists_mem_ne (s := F) (by omega) 0
    exact ⟨y, hy, Nat.pos_of_ne_zero k⟩
  have climb : ∀ t, 0 < t → t + 2 < q → M t ≤ u (t + 2) := by
    intro t ht hq'
    obtain ⟨-, -, -, -, -, h1⟩ := huM t (by omega)
    obtain ⟨-, -, -, -, h2, -⟩ := huM (t + 2) hq'
    obtain ⟨M0, h1⟩ := Finset.mem_erase.1 h1
    obtain ⟨u0, h2⟩ := Finset.mem_erase.1 h2
    have M0 := Nat.pos_of_ne_zero M0
    have u0 := Nat.pos_of_ne_zero u0
    rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
    · obtain ⟨w, hw, w0⟩ := pos _ (hD (t + 1) (by omega))
      exact (h t (t + 1) ht (by omega) (by omega) _ w M0 w0 (Or.inl ⟨h1, hw⟩)).trans
        (h (t + 1) (t + 2) (by omega) (by omega) hq' w _ w0 u0 (Or.inr ⟨hw, h2⟩))
    · exact h t (t + 2) ht (by omega) hq' _ _ M0 u0 (Or.inl ⟨h1, h2⟩)
    · exact h t (t + 2) ht (by omega) hq' _ _ M0 u0 (Or.inr ⟨h1, h2⟩)
    · obtain ⟨w, hw, w0⟩ := pos _ (hB (t + 1) (by omega))
      exact (h t (t + 1) ht (by omega) (by omega) _ w M0 w0 (Or.inr ⟨h1, hw⟩)).trans
        (h (t + 1) (t + 2) (by omega) (by omega) hq' w _ w0 u0 (Or.inl ⟨hw, h2⟩))
  have sum : ∀ n, 1 ≤ n → n + 1 < q →
      3 * n ≤ u n + u (n + 1) + 1 + ∑ i ∈ Finset.range n, z i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro hq'
      have := (huM 1 (by omega)).1
      have : 1 ≤ u (1 + 1) := (huM 2 hq').1
      omega
    | succ n hn ih =>
      intro hq'
      have := ih (by omega)
      have : M n ≤ u (n + 1 + 1) := climb n (by omega) hq'
      have := (huM n (by omega)).2.2.1
      rw [Finset.sum_range_succ]
      omega
  have zs : ∑ i ∈ Finset.range q, z i ≤ 4 := by
    have : ∀ i ∈ Finset.range q, z i ≤ (if 0 ∈ B i then 1 else 0) + if 0 ∈ D i then 1 else 0 := by
      intro i _
      simp only [z, Finset.mem_union]
      split_ifs <;> first | omega | tauto
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    omega
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have h1 := sum n (by omega) (by omega)
  have h2 := huM n (by omega)
  have h3 := huM (n + 1) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at zs
  omega

/-! ### Counting the edges inside and across -/

variable {S : AddSubgroup T}

section count

omit [AddCommGroup T]

variable [Fintype T] {D : SimpleGraph T} (deg : ∀ v, (D.neighborSet v).encard = 2)
include deg

/-- The edges of a cycle, each in both directions, that start in `E`: two for each place. -/
theorem card_from [DecidableEq T] [DecidableRel D.Adj] (E : Finset T) :
    ((Finset.univ : Finset (T × T)).filter fun e => D.Adj e.1 e.2 ∧ e.1 ∈ E).card = 2 * E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E)
    (fun e he => (Finset.mem_filter.1 he).2.2), Finset.sum_const_nat (m := 2), mul_comm]
  intro v hv
  have two : (D.neighborFinset v).card = 2 := by
    have := deg v
    rw [← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have : (((Finset.univ : Finset (T × T)).filter fun e => D.Adj e.1 e.2 ∧ e.1 ∈ E).filter
      fun e => e.1 = v) = (D.neighborFinset v).image (Prod.mk v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, -⟩, rfl⟩; exact ⟨b, h, rfl, rfl⟩
    · rintro ⟨b, h, rfl, rfl⟩; exact ⟨⟨h, hv⟩, rfl⟩
  rw [this, Finset.card_image_of_injective _ (Prod.mk_right_injective v), two]

/-- The same, for the edges that end in `E`. -/
theorem card_to [DecidableEq T] [DecidableRel D.Adj] (E : Finset T) :
    ((Finset.univ : Finset (T × T)).filter fun e => D.Adj e.1 e.2 ∧ e.2 ∈ E).card = 2 * E.card := by
  rw [← card_from deg E]
  refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ <;>
    simp +contextual [D.adj_comm]

/-- Among many edges, one starts outside `E` and ends outside `E'`. -/
theorem exists_away [DecidableEq T] (E E' : Finset T) {F : Finset (T × T)}
    (hF : ∀ e ∈ F, D.Adj e.1 e.2) (many : 2 * E.card + 2 * E'.card < F.card) :
    ∃ e ∈ F, e.1 ∉ E ∧ e.2 ∉ E' := by
  classical
  by_contra no
  push Not at no
  have := Finset.card_le_card (s := F)
    (t := ((Finset.univ : Finset (T × T)).filter fun e => D.Adj e.1 e.2 ∧ e.1 ∈ E) ∪
      ((Finset.univ : Finset (T × T)).filter fun e => D.Adj e.1 e.2 ∧ e.2 ∈ E')) fun e he => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases k : e.1 ∈ E
    · exact Or.inl ⟨hF e he, k⟩
    · exact Or.inr ⟨hF e he, no e he k⟩
  have := this.trans (Finset.card_union_le _ _)
  rw [card_from deg, card_to deg] at this
  omega

end count

/-- An edge across, one inside `S` and one outside, of three cycles and without a common place. -/
def Inside (S : AddSubgroup T) (C : Fin 3 → SimpleGraph T) : Prop :=
  ∃ r r' r'' : Fin 3, r ≠ r' ∧ r ≠ r'' ∧ r' ≠ r'' ∧ ∃ x y u v u' v' : T, (C r).Adj x y ∧
    (C r').Adj u v ∧ (C r'').Adj u' v' ∧ x ∈ S ∧ y ∉ S ∧ u ∈ S ∧ v ∈ S ∧ u' ∉ S ∧ v' ∉ S ∧
      u ≠ x ∧ v ≠ x ∧ u' ≠ y ∧ v' ≠ y

/-- **Two cycles have all their edges across**, or there are three edges as in `Inside`. -/
theorem exists_across [Finite T] (two : S.index = 2) (size : 7 ≤ Nat.card S)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)
    (no : ¬ Inside S C) :
    ∃ b c, b ≠ c ∧ ∀ r, r = b ∨ r = c → ∀ v w, (C r).Adj v w → (v ∈ S ↔ w ∉ S) := by
  classical
  have := Fintype.ofFinite T
  let X : Finset T := Finset.univ.filter (· ∈ S)
  let Y : Finset T := Finset.univ.filter (· ∉ S)
  have cX : X.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have cY : Y.card = Nat.card S := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T)) (· ∈ S)
    have h2 := S.index_mul_card
    rw [two, Nat.card_eq_fintype_card (α := T), ← Finset.card_univ] at h2
    change X.card + Y.card = _ at h1
    omega
  -- inside `S`, inside the rest, across
  let I : Fin 3 → Finset (T × T) := fun r =>
    Finset.univ.filter fun e => ((C r).Adj e.1 e.2 ∧ e.1 ∈ X) ∧ e.2 ∈ X
  let J : Fin 3 → Finset (T × T) := fun r =>
    Finset.univ.filter fun e => ((C r).Adj e.1 e.2 ∧ e.1 ∈ Y) ∧ e.2 ∈ Y
  let K : Fin 3 → Finset (T × T) := fun r =>
    Finset.univ.filter fun e => ((C r).Adj e.1 e.2 ∧ e.1 ∈ X) ∧ e.2 ∉ X
  have mX : ∀ t, t ∈ X ↔ t ∈ S := by simp [X]
  have mY : ∀ t, t ∈ Y ↔ t ∉ S := by simp [Y]
  have IK : ∀ r, (I r).card + (K r).card = 2 * Nat.card S := fun r => by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (T × T)).filter fun e => (C r).Adj e.1 e.2 ∧ e.1 ∈ X)
      fun e => e.2 ∈ X
    rwa [card_from (deg r) X, cX, Finset.filter_filter, Finset.filter_filter] at this
  have JK : ∀ r, (J r).card + (K r).card = 2 * Nat.card S := fun r => by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (T × T)).filter fun e => (C r).Adj e.1 e.2 ∧ e.1 ∈ Y)
      fun e => e.2 ∈ Y
    rw [card_from (deg r) Y, cY, Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 1
    refine Finset.card_bij' (fun (e : T × T) _ => e.swap) (fun (e : T × T) _ => e.swap)
      ?_ ?_ ?_ ?_ <;> simp +contextual [mX, mY, K, (C r).adj_comm]
  have hI : ∀ {r e}, e ∈ I r → (C r).Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S := fun {r e} h => by
    simpa [I, mX, and_assoc] using h
  have hJ : ∀ {r e}, e ∈ J r → (C r).Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∉ S := fun {r e} h => by
    simpa [J, mY, and_assoc] using h
  have hK : ∀ {r e}, e ∈ K r → (C r).Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S := fun {r e} h => by
    simpa [K, mX, and_assoc] using h
  have K0 : ∀ r, 0 < (K r).card := fun r => by
    obtain ⟨d, hd⟩ : ∃ d, d ∉ S := by
      by_contra k
      push Not at k
      rw [(AddSubgroup.eq_top_iff' S).2 k, AddSubgroup.index_top] at two
      omega
    obtain ⟨p⟩ := (conn r).preconnected 0 d
    obtain ⟨e, -, h1, h2⟩ := p.exists_boundary_dart {t | t ∈ S} S.zero_mem hd
    exact Finset.card_pos.2 ⟨(e.fst, e.snd), Finset.mem_filter.2
      ⟨Finset.mem_univ _, ⟨e.adj, (mX _).2 h1⟩, fun k => h2 ((mX _).1 k)⟩⟩
  -- many edges inside, of two cycles
  have h1 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ¬ (5 ≤ (I b).card ∧ 5 ≤ (J c).card) := by
    rintro a b c ab ac bc ⟨hb, hc⟩
    obtain ⟨⟨x, y⟩, he⟩ := Finset.card_pos.1 (K0 a)
    obtain ⟨k1, k2, k3⟩ := hK he
    obtain ⟨⟨u, v⟩, hu, u1, u2⟩ := exists_away (deg b) {x} {x} (fun e he => (hI he).1)
      (by simpa using (show 4 < _ from hb))
    obtain ⟨⟨u', v'⟩, hu', u1', u2'⟩ := exists_away (deg c) {y} {y} (fun e he => (hJ he).1)
      (by simpa using (show 4 < _ from hc))
    obtain ⟨l1, l2, l3⟩ := hI hu
    obtain ⟨l1', l2', l3'⟩ := hJ hu'
    exact no ⟨a, b, c, ab, ac, bc, x, y, u, v, u', v', k1, l1, l1', k2, k3, l2, l3, l2', l3',
      by simpa using u1, by simpa using u2, by simpa using u1', by simpa using u2'⟩
  -- many edges across
  have h2 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ¬ (0 < (I b).card ∧ 0 < (J c).card ∧ 9 ≤ (K a).card) := by
    rintro a b c ab ac bc ⟨hb, hc, ha⟩
    obtain ⟨⟨u, v⟩, hu⟩ := Finset.card_pos.1 hb
    obtain ⟨⟨u', v'⟩, hu'⟩ := Finset.card_pos.1 hc
    obtain ⟨⟨x, y⟩, he, x1, x2⟩ := exists_away (deg a) {u, v} {u', v'} (fun e he => (hK he).1) (by
      have := Finset.card_le_two (a := u) (b := v)
      have := Finset.card_le_two (a := u') (b := v')
      omega)
    obtain ⟨k1, k2, k3⟩ := hK he
    obtain ⟨l1, l2, l3⟩ := hI hu
    obtain ⟨l1', l2', l3'⟩ := hJ hu'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at x1 x2
    exact no ⟨a, b, c, ab, ac, bc, x, y, u, v, u', v', k1, l1, l1', k2, k3, l2, l3, l2', l3',
      Ne.symm x1.1, Ne.symm x1.2, Ne.symm x2.1, Ne.symm x2.2⟩
  have done : ∀ r, (I r).card = 0 → ∀ v w, (C r).Adj v w → (v ∈ S ↔ w ∉ S) := by
    intro r hr v w a
    have hr' : (J r).card = 0 := by
      have := IK r
      have := JK r
      omega
    rw [Finset.card_eq_zero] at hr hr'
    constructor
    · intro hv hw
      exact Finset.notMem_empty (v, w) (hr ▸ Finset.mem_filter.2
        ⟨Finset.mem_univ _, ⟨a, (mX _).2 hv⟩, (mX _).2 hw⟩)
    · intro hw
      by_contra hv
      exact Finset.notMem_empty (v, w) (hr' ▸ Finset.mem_filter.2
        ⟨Finset.mem_univ _, ⟨a, (mY _).2 hv⟩, (mY _).2 hw⟩)
  have e0 := IK 0
  have e1 := IK 1
  have e2 := IK 2
  have f0 := JK 0
  have f1 := JK 1
  have f2 := JK 2
  have a0 := h1 0 1 2 (by decide) (by decide) (by decide)
  have a1 := h1 1 0 2 (by decide) (by decide) (by decide)
  have a2 := h1 2 0 1 (by decide) (by decide) (by decide)
  have b0 := h2 0 1 2 (by decide) (by decide) (by decide)
  have b1 := h2 1 0 2 (by decide) (by decide) (by decide)
  have b2 := h2 2 0 1 (by decide) (by decide) (by decide)
  have : (I 0).card = 0 ∧ (I 1).card = 0 ∨ (I 0).card = 0 ∧ (I 2).card = 0 ∨
      (I 1).card = 0 ∧ (I 2).card = 0 := by omega
  rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨0, 1, by decide, by rintro r (rfl | rfl); exacts [done _ h, done _ h']⟩
  · exact ⟨0, 2, by decide, by rintro r (rfl | rfl); exacts [done _ h, done _ h']⟩
  · exact ⟨1, 2, by decide, by rintro r (rfl | rfl); exacts [done _ h, done _ h']⟩

end Two

/-! ### The first gap -/

section gap

variable [Finite T] (two : (AddSubgroup.zmultiples s).index = 2)

/-- The places of a circle, counted from `x`. -/
theorem exists_place (x : T) {t : T} (h : t - x ∈ AddSubgroup.zmultiples s) :
    ∃ k < addOrderOf s, t = x + k • s := by
  classical
  obtain ⟨k, hk, e⟩ := Finset.mem_image.1
    ((isOfFinAddOrder_of_finite s).mem_zmultiples_iff_mem_range_addOrderOf.1 h)
  exact ⟨k, Finset.mem_range.1 hk, by rw [e]; abel⟩

omit [Finite T] in
theorem place_inj {x : T} {k k' : ℕ} (hk : k < addOrderOf s) (hk' : k' < addOrderOf s)
    (h : x + k • s = x + k' • s) : k = k' :=
  nsmul_injOn_Iio_addOrderOf hk hk' (add_left_cancel h)

omit [Finite T] in
theorem add_place_mem {x : T} (k : ℕ) :
    x + k • s ∈ AddSubgroup.zmultiples s ↔ x ∈ AddSubgroup.zmultiples s :=
  AddSubgroup.add_mem_cancel_right _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) k)

include two

theorem two_circles {x y : T} (hx : x ∈ AddSubgroup.zmultiples s)
    (hy : y ∉ AddSubgroup.zmultiples s) (t : T) :
    (∃ k < addOrderOf s, t = x + k • s) ∨ ∃ k < addOrderOf s, t = y + k • s := by
  by_cases ht : t ∈ AddSubgroup.zmultiples s
  · exact Or.inl (exists_place x (AddSubgroup.sub_mem _ ht hx))
  · refine Or.inr (exists_place y ?_)
    rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
    exact iff_of_false ht hy

/-- The gap is filled with an edge across and one inside each circle. -/
theorem exists_state_of_inside [DecidableEq T] (h : Two.Inside (AddSubgroup.zmultiples s) C)
    (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  obtain ⟨r, r', r'', r1, r2, r3, x, y, u, v, u', v', a, a', a'', hx, hy, hu, hv, hu', hv', n1, n2,
    n3, n4⟩ := h
  -- the two ends of an edge inside a circle, in order
  have order : ∀ (D : SimpleGraph T) (x u v : T), D.Adj u v → u ≠ x → v ≠ x →
      u - x ∈ AddSubgroup.zmultiples s → v - x ∈ AddSubgroup.zmultiples s →
        ∃ i j, 0 < i ∧ i < j ∧ j < addOrderOf s ∧ D.Adj (x + i • s) (x + j • s) := by
    intro D x u v a n1 n2 h1 h2
    obtain ⟨i, hi, rfl⟩ := exists_place x h1
    obtain ⟨j, hj, rfl⟩ := exists_place x h2
    have i0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at n1)
    have j0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at n2)
    rcases lt_trichotomy i j with l | l | l
    · exact ⟨i, j, i0, l, hj, a⟩
    · exact absurd (by rw [l]) a.ne
    · exact ⟨j, i, j0, l, hi, a.symm⟩
  have out : ∀ t, t ∉ AddSubgroup.zmultiples s → t - y ∈ AddSubgroup.zmultiples s := fun t ht => by
    rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
    exact iff_of_false ht hy
  obtain ⟨i, j, i0, ij, jq, b⟩ := order _ x u v a' n1 n2 (AddSubgroup.sub_mem _ hu hx)
    (AddSubgroup.sub_mem _ hv hx)
  obtain ⟨i', j', i0', ij', jq', b'⟩ := order _ y u' v' a'' n3 n4 (out _ hu') (out _ hv')
  have across : ∀ k k' : ℕ, x + k • s ≠ y + k' • s := fun k k' h => hy (by
    rw [← add_place_mem k', ← h, add_place_mem]; exact hx)
  have x0 : ∀ k, x + k • s = x → k < addOrderOf s → k = 0 := fun k h hk =>
    place_inj (x := x) hk (by omega) (by simpa using h)
  have y0 : ∀ k, y + k • s = y → k < addOrderOf s → k = 0 := fun k h hk =>
    place_inj (x := y) hk (by omega) (by simpa using h)
  have a0 := fun k => across k 0
  have a1 := fun k => across 0 k
  simp only [zero_nsmul, add_zero] at a0 a1
  refine exists_state_of_three r1 r2 r3 a b b' ?_ (fun f f0 e1 _ e2 e2' e3 e3' =>
    round_inside (addOrderOf_nsmul_eq_zero s) (two_circles two hx hy) i0 ij jq i0' ij' jq'
      (fun k k0 kq k1 k2 => f0 _ ?_) (fun k k0 kq k1 k2 => f0 _ ?_) e1 e2 e2' e3 e3') hm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨a.ne, fun h => by have := x0 i h.symm (by omega); omega,
        fun h => by have := x0 j h.symm (by omega); omega, a1 _, a1 _⟩,
      ⟨(a0 _).symm, (a0 _).symm, fun h => by have := y0 i' h.symm (by omega); omega,
        fun h => by have := y0 j' h.symm (by omega); omega⟩,
      ⟨b.ne, across _ _, across _ _⟩, ⟨across _ _, across _ _⟩, b'.ne⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => by have := x0 k h kq; omega, a0 _, fun h => k1 (place_inj kq (by omega) h),
      fun h => k2 (place_inj kq (by omega) h), across _ _, across _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(a1 _).symm, fun h => by have := y0 k h kq; omega, (across _ _).symm, (across _ _).symm,
      fun h => k1 (place_inj kq (by omega) h), fun h => k2 (place_inj kq (by omega) h)⟩

/-- The gap is filled with three edges across, in opposite orders. -/
theorem exists_state_of_across [DecidableEq T] {r r' r'' : Fin 3} (r1 : r ≠ r') (r2 : r ≠ r'')
    (r3 : r' ≠ r'') {x y : T} (hx : x ∈ AddSubgroup.zmultiples s)
    (hy : y ∉ AddSubgroup.zmultiples s) {i j i' j' : ℕ} (i0 : 0 < i) (ij : i < j)
    (jq : j < addOrderOf s) (i0' : 0 < i') (ij' : i' < j') (jq' : j' < addOrderOf s)
    (a : (C r).Adj x y) (b : (C r').Adj (x + i • s) (y + j' • s))
    (b' : (C r'').Adj (x + j • s) (y + i' • s)) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  have across : ∀ k k' : ℕ, x + k • s ≠ y + k' • s := fun k k' h => hy (by
    rw [← add_place_mem k', ← h, add_place_mem]; exact hx)
  have x0 : ∀ k, x + k • s = x → k < addOrderOf s → k = 0 := fun k h hk =>
    place_inj (x := x) hk (by omega) (by simpa using h)
  have y0 : ∀ k, y + k • s = y → k < addOrderOf s → k = 0 := fun k h hk =>
    place_inj (x := y) hk (by omega) (by simpa using h)
  have a0 := fun k => across k 0
  have a1 := fun k => across 0 k
  simp only [zero_nsmul, add_zero] at a0 a1
  refine exists_state_of_three r1 r2 r3 a b b' ?_ (fun f f0 e1 _ e2 e2' e3 e3' =>
    round_across (addOrderOf_nsmul_eq_zero s) (two_circles two hx hy) i0 ij jq i0' ij' jq'
      (fun k k0 kq k1 k2 => f0 _ ?_) (fun k k0 kq k1 k2 => f0 _ ?_) e1 e2 e2' e3 e3') hm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨a.ne, fun h => by have := x0 i h.symm (by omega); omega, a1 _,
        fun h => by have := x0 j h.symm (by omega); omega, a1 _⟩,
      ⟨(a0 _).symm, fun h => by have := y0 j' h.symm (by omega); omega, (a0 _).symm,
        fun h => by have := y0 i' h.symm (by omega); omega⟩,
      ⟨across _ _, fun h => by have := place_inj (by omega) jq h; omega, across _ _⟩,
      ⟨(across _ _).symm, fun h => by have := place_inj jq' (by omega) h; omega⟩, across _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => by have := x0 k h kq; omega, a0 _, fun h => k1 (place_inj kq (by omega) h),
      across _ _, fun h => k2 (place_inj kq (by omega) h), across _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(a1 _).symm, fun h => by have := y0 k h kq; omega, (across _ _).symm,
      fun h => k2 (place_inj kq (by omega) h), (across _ _).symm,
      fun h => k1 (place_inj kq (by omega) h)⟩

/-- **The first gap filled** when the multiples of `s` have index 2. -/
theorem exists_state_of_index_two [DecidableEq T]
    (size : 7 ≤ Nat.card (AddSubgroup.zmultiples s)) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (conn : ∀ r, (C r).Connected) (disj : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  classical
  by_cases ins : Two.Inside (AddSubgroup.zmultiples s) C
  · exact exists_state_of_inside two ins hm
  obtain ⟨b, c, bc, all⟩ := Two.exists_across two size deg conn ins
  obtain ⟨a, ba, ca⟩ := (by decide : ∀ r r' : Fin 3, ∃ r'', r ≠ r'' ∧ r' ≠ r'') b c
  rw [Nat.card_zmultiples] at size
  -- an edge across of the third cycle
  obtain ⟨x, y, xy, hx, hy⟩ : ∃ x y, (C a).Adj x y ∧ x ∈ AddSubgroup.zmultiples s ∧
      y ∉ AddSubgroup.zmultiples s := by
    obtain ⟨d, hd⟩ : ∃ d, d ∉ AddSubgroup.zmultiples s := by
      by_contra k
      push Not at k
      rw [(AddSubgroup.eq_top_iff' _).2 k, AddSubgroup.index_top] at two
      omega
    obtain ⟨p⟩ := (conn a).preconnected 0 d
    obtain ⟨e, -, h1, h2⟩ := p.exists_boundary_dart {t | t ∈ AddSubgroup.zmultiples s}
      (AddSubgroup.zero_mem _) hd
    exact ⟨e.fst, e.snd, e.adj, h1, h2⟩
  by_contra no
  let E : Fin 3 → ℕ → Finset ℕ := fun r t =>
    (Finset.range (addOrderOf s)).filter fun n => (C r).Adj (x + t • s) (y + n • s)
  have cE : ∀ r, r = b ∨ r = c → ∀ t < addOrderOf s, (E r t).card = 2 := fun r hr t _ => by
    have : (C r).neighborSet (x + t • s) = ((E r t).image fun n => y + n • s : Finset T) := by
      ext v
      simp only [mem_neighborSet, Finset.coe_image, Set.mem_image, Finset.mem_coe, E,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        have hv := (all r hr _ _ h).1 ((add_place_mem t).2 hx)
        obtain ⟨n, hn, rfl⟩ := exists_place (s := s) y (t := v) (by
          rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
          exact iff_of_false hv hy)
        exact ⟨n, ⟨hn, h⟩, rfl⟩
      · rintro ⟨n, ⟨-, h⟩, rfl⟩
        exact h
    have two := deg r (x + t • s)
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn fun n hn n' hn' h =>
      place_inj (Finset.mem_range.1 (Finset.mem_filter.1 hn).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hn').1) h] at two
    exact_mod_cast two
  have zE : ∀ r, ((Finset.range (addOrderOf s)).filter fun t => 0 ∈ E r t).card ≤ 2 := fun r => by
    have fin : ((C r).neighborSet y).toFinite.toFinset.card = 2 := by
      have := deg r y
      rw [Set.Finite.encard_eq_coe_toFinset_card (Set.toFinite _)] at this
      exact_mod_cast this
    rw [← fin]
    refine Finset.card_le_card_of_injOn (fun t => x + t • s) (fun t ht => ?_)
      fun t ht t' ht' h => place_inj (Finset.mem_range.1 (Finset.mem_filter.1 ht).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 ht').1) h
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).2).2
    simpa [adj_comm] using this
  have adj : ∀ {r t n}, n ∈ E r t → n < addOrderOf s ∧ (C r).Adj (x + t • s) (y + n • s) :=
    fun {r t n} h => ⟨Finset.mem_range.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩
  refine Two.no_order (q := addOrderOf s) (by omega) (cE b (Or.inl rfl)) (cE c (Or.inr rfl))
    (fun t n h => (adj h).1) (fun t n h => (adj h).1) (fun t => ?_) (zE b) (zE c) ?_
  · rw [Finset.disjoint_left]
    intro n h h'
    exact (disjoint_left.1 (disj b c bc)) _ _ (adj h).2 (adj h').2
  · intro t t' t0 tt tq n n' n0 n0' h
    by_contra k
    push Not at k
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact no (exists_state_of_across two ba.symm ca.symm bc hx hy t0 tt tq n0' k (adj h).1 xy
        (adj h).2 (adj h').2 hm)
    · exact no (exists_state_of_across two ca.symm ba.symm bc.symm hx hy t0 tt tq n0' k (adj h).1
        xy (adj h).2 (adj h').2 hm)

end gap

/-- **Layers with three cycles, and a step that makes two tours**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_two_tours {A : Type u} [AddCommGroup A] [Finite A]
    {a : A} {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2)
    (even : Even H.index) (hN : 14 ≤ Nat.card H) (hN' : H.index = 2 ∨ 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  refine isHamiltonDecomposableInto_of_layers_tours h0 hH hg (by omega) even hN'
    (fun s index C deg conn disj _ m hm => ?_) three
  rw [ha] at index
  have size := (AddSubgroup.zmultiples s).index_mul_card
  rw [index] at size
  exact exists_state_of_index_two index (by omega) deg conn disj hm

end LayerStages
