module

public import MusicConjectures.Paths.BundleFill
public import MusicConjectures.Paths.BundleMates
public import MusicConjectures.Paths.OddOrderStep

/-!
# A step of order 4 and six steps in different classes

* **`LiftedTours.isHamiltonDecomposableInto_of_step_of_order_four`**: `s` is an element of order 4
  of a finite commutative group, and there are at least 13 classes modulo its multiples. Six
  elements, with the opposite of each, are in six different classes, none in the class of 0; with
  `s` they generate the group. The graph splits into four Hamilton cycles.

The six steps make three bundles of tours (`ThreeBundles.lean`), with 4, 2 or 1 tours each, and the
edges of `s` one tour in each class. Squares join them all. With only four heights in each class,
the squares are chosen in this order:

1. The bundle 0 is one with an odd number of tours, if there is one. The bundles 1 and 2 need 3, 1
   or 0 squares each. Together these have different ends (`BundleMates.lean`).
2. Squares of the bundle 0 complete them to a tree on the classes, and few of these have both ends
   taken (`BundleMatching.lean`). If all three bundles have an even number of tours and the number
   of classes is odd, a tree has the wrong parity: one more square is added between two classes of
   the same colour, when the tree is coloured with two colours (`BundleSquares.lean`).
3. The heights in the bundles 1 and 2 are chosen by an average (`BundleLabels.lean`).
4. Those in the bundle 0 are chosen column by column (`BundleFill.lean`).

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle. The choice of the
squares and of their heights is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A}

/-- Around an odd cycle two neighbours have the same colour. -/
theorem exists_same {Q : Type*} [Fintype Q] {h : Equiv.Perm Q} (round : Round h)
    (odd : Odd (Fintype.card Q)) (κ : Q → Bool) : ∃ q, κ q = κ (h q) := by
  by_contra H
  push Not at H
  have : Nonempty Q := Fintype.card_pos_iff.1 odd.pos
  obtain ⟨z⟩ := this
  obtain ⟨idx, N⟩ := round.exists_numbered z
  have two : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  have it : ∀ i : ℕ, κ (h^[2 * i] z) = κ z := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← ih]
      exact (two _ _ _ (H _) (H _)).symm
  have num : ∀ i : ℕ, i < Fintype.card Q → idx (h^[i] z) = i := by
    intro i
    induction i with
    | zero => intro _; exact N.zero
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rw [Function.iterate_succ_apply', N.succ _ (by omega), this]
  obtain ⟨j, hj⟩ := odd
  have h1 := N.last (h^[2 * j] z) (by rw [num _ (by omega), hj])
  exact H (h^[2 * j] z) (by rw [h1, it])

/-- Labels modulo 4, that tell the tours apart if there are four. -/
theorem exists_label_four (order : ∀ y : ℤ, y • s = 0 ↔ (4 : ℤ) ∣ y)
    {ν : Equiv.Perm A} {g : ℕ} {L : A → ZMod g} (H : Bundle s ν g L) :
    ∃ l : A → ZMod 4, (∀ a, l (a + s) = l a + 1) ∧ (g = 4 → ∀ a b, L a = L b → l a = l b) := by
  by_cases h : g = 4
  · subst h
    exact ⟨L, H.add, fun _ a b h => h⟩
  · have ex : ∀ a : A, ∃ z : ℤ, a = (cls s a).out + z • s := fun a => by
      obtain ⟨z, hz⟩ := cls_eq.1 (show cls s (cls s a).out = cls s a from Quotient.out_eq _)
      exact ⟨z, hz⟩
    choose z hz using ex
    refine ⟨fun a => (z a : ZMod 4), fun a => ?_, fun h' => absurd h' h⟩
    have h1 := hz (a + s)
    have h2 : cls s (a + s) = cls s a := by simp
    rw [h2] at h1
    have h3 : (z a + 1 - z (a + s)) • s = 0 := by
      have h4 := hz a
      generalize z (a + s) = u at h1 ⊢
      generalize z a = v at h4 ⊢
      generalize (cls s a).out = o at h1 h4
      rw [h4] at h1
      have h5 : o + v • s + s - (o + u • s) = 0 := sub_eq_zero.2 h1
      rw [← h5]; module
    have := (order _).1 h3
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast this)
    push_cast at h4
    linear_combination -h4

/-- What holds for each of the three bundles. -/
theorem forall_fin_three {P : Fin 3 → Prop} : (∀ r, P r) ↔ P 0 ∧ P 1 ∧ P 2 :=
  Fin.forall_fin_succ.trans (by simp [Fin.forall_fin_succ])

/-- **Three bundles modulo a step of order 4**, over 13 classes or more if no two bundles join the
same classes, and over 24 classes or more in any case. -/
theorem isHamiltonDecomposableInto_of_four_bundles [Finite A] {d : ℕ} {G : SimpleGraph A}
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 13 ≤ d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s 4 d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (room : 24 ≤ d ∨ ∃ C : Fin 3 → SimpleGraph (A ⧸ AddSubgroup.zmultiples s),
      (∀ r r', r ≠ r' → ∀ {v w}, (C r).Adj v w → ¬ (C r').Adj v w) ∧
        ∀ r v w, (graph s (p r)).Adj v w → (C r).Adj (cls s v) (cls s w))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  have order := (T 0).order
  have s0 : s ≠ 0 := (T 0).step_ne (by omega)
  -- a bundle with an odd number of tours, if there is one, first
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin 3),
      (∃ r, Odd (Int.gcd (c r) (4 : ℕ))) → Odd (Int.gcd (c (e 0)) (4 : ℕ)) := by
    by_cases h : ∃ r, Odd (Int.gcd (c r) (4 : ℕ))
    · obtain ⟨r, hr⟩ := h
      exact ⟨Equiv.swap 0 r, fun _ => by rwa [Equiv.swap_apply_left]⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  let g : Fin 3 → ℕ := fun r => Int.gcd (c (e r)) (4 : ℕ)
  have dvd : ∀ r, g r ∣ 4 := fun r => by exact_mod_cast Int.gcd_dvd_right (c (e r)) ((4 : ℕ) : ℤ)
  have pos : ∀ r, 0 < g r := fun r => Nat.pos_of_dvd_of_pos (dvd r) (by omega)
  have le : ∀ r, g r ≤ 4 := fun r => Nat.le_of_dvd (by omega) (dvd r)
  have nz : ∀ r, NeZero (g r) := fun r => ⟨(pos r).ne'⟩
  have n3 : ∀ r, g r ≠ 3 := fun r h => by have := dvd r; rw [h] at this; omega
  choose ν hν using fun r => (T (e r)).exists_along
  choose μ round hμ using fun r => (hν r).exists_round (T (e r)) (by omega)
  choose L H using fun r => (hν r).exists_bundle (T (e r))
  have comm : ∀ r a, ν r (a + s) = ν r a + s := fun r => (H r).comm
  have card : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card, hN]
  have fix : ∀ r q, μ r q ≠ q := fun r q => ((round r).simple (by omega) q).1
  -- the squares of the bundles 1 and 2
  obtain ⟨E₁', E₂', k1, k2, spr⟩ : ∃ E₁ E₂ : Finset (A ⧸ AddSubgroup.zmultiples s),
      E₁.card = 3 ∧ E₂.card = 3 ∧ Spread (μ 1) (μ 2) E₁ E₂ := by
    rcases room with h | ⟨C, dis, hC⟩
    · exact exists_spread_of_many (round 1) (round 2) (by omega)
    · have adj : ∀ r q, (C (e r)).Adj q (μ r q) := fun r q => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
        obtain ⟨i, y, rfl⟩ := (T (e r)).surj a
        have := hC (e r) _ _ ((graph_adj (T (e r)) (by omega)).2
          (Or.inl (rfl : pt s (p (e r)) (i + 1) y = _)))
        rw [← hν, hμ] at this
        exact this
      have ne := e.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
      refine exists_spread (round 1) (round 2) (fun q => ⟨fun h => dis _ _ ne (adj 1 q)
        (h ▸ adj 2 q), fun h => ?_⟩) (by omega)
      have h1 := adj 1 (μ 2 q)
      rw [h] at h1
      exact dis _ _ ne h1 (adj 2 q).symm
  obtain ⟨E₁, sub1, c1⟩ := Finset.exists_subset_card_eq
    (show g 1 - 1 ≤ E₁'.card by have := le 1; omega)
  obtain ⟨E₂, sub2, c2⟩ := Finset.exists_subset_card_eq
    (show g 2 - 1 ≤ E₂'.card by have := le 2; omega)
  replace spr := spr.mono sub1 sub2
  obtain ⟨K, tree, cK, nK, cf⟩ := spr.exists_tree (round 0) (by omega)
  have := pos 1; have := pos 2; have := le 1; have := le 2
  have := n3 1; have := n3 2
  set V := ends (μ 1) E₁ ∪ ends (μ 2) E₂ with hV
  -- the ring
  obtain ⟨κ'⟩ := tree.isAcyclic.colorable_two
  let κ : A ⧸ AddSubgroup.zmultiples s → Bool := fun q => κ' q == 0
  have ne2 : ∀ {u v : Fin 2}, u ≠ v → (u == 0) ≠ (v == 0) := by decide
  have prop0 : ∀ q ∈ K, κ q ≠ κ (μ 0 q) := fun q hq => ne2 <| κ'.valid (Or.inl (Or.inl
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨(fix 0 q).symm, Or.inl ⟨hq, rfl⟩⟩)))
  have prop1 : ∀ q ∈ E₁, κ q ≠ κ (μ 1 q) := fun q hq => ne2 <| κ'.valid (Or.inl (Or.inr
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨(fix 1 q).symm, Or.inl ⟨hq, rfl⟩⟩)))
  have prop2 : ∀ q ∈ E₂, κ q ≠ κ (μ 2 q) := fun q hq => ne2 <| κ'.valid (Or.inr
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨(fix 2 q).symm, Or.inl ⟨hq, rfl⟩⟩))
  obtain ⟨K', sK, par, cf', lt, ring⟩ : ∃ K', K ⊆ K' ∧ (Even (g 0) → Odd K'.card) ∧
      (conf (μ 0) V K').card ≤ (if Even (g 0) then 6 else 5) ∧
      (conf (μ 0) V K').card < K'.card ∧
      (K' = K ∨ ∃ q₀, q₀ ∉ K ∧ K' = insert q₀ K ∧ κ q₀ = κ (μ 0 q₀)) := by
    by_cases h0 : Even (g 0)
    · have ev : ∀ r, Even (g r) := fun r => by
        by_contra h
        rw [Nat.not_even_iff_odd] at h
        exact (Nat.not_even_iff_odd.2 (he ⟨e r, h⟩)) h0
      have := ev 1; have := ev 2
      by_cases hn : Even d
      · refine ⟨K, subset_rfl, fun _ => ?_, ?_, by omega, Or.inl rfl⟩
        · rw [Nat.odd_iff]; rw [Nat.even_iff] at *; omega
        · rw [ite_eq_left h0]; omega
      · rw [Nat.not_even_iff_odd] at hn
        obtain ⟨q₀, hq⟩ := exists_same (round 0) (by rwa [card]) κ
        have nK : q₀ ∉ K := fun h => prop0 _ h hq
        have cc : (conf (μ 0) V (insert q₀ K)).card ≤ (conf (μ 0) V K).card + 1 := by
          have : conf (μ 0) V (insert q₀ K) ⊆ insert q₀ (conf (μ 0) V K) := by
            intro q hq
            simp only [conf, Finset.mem_filter, Finset.mem_insert] at hq ⊢
            tauto
          exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
        have ci := Finset.card_insert_of_notMem nK
        refine ⟨insert q₀ K, Finset.subset_insert _ _, fun _ => ?_, ?_, by omega,
          Or.inr ⟨q₀, nK, rfl, hq⟩⟩
        · rw [Finset.card_insert_of_notMem nK]
          rw [Nat.odd_iff] at *; rw [Nat.even_iff] at *; omega
        · rw [ite_eq_left h0]; omega
    · refine ⟨K, subset_rfl, fun h => absurd h h0, ?_, by omega, Or.inl rfl⟩
      rw [ite_eq_right h0]; omega
  have cK' := Finset.card_le_card sK
  -- no column of the bundle 0 is an edge of the squares of the bundles 1 and 2
  have nc : ∀ q ∈ K', ¬ (cols (μ 1) E₁ ⊔ cols (μ 2) E₂).Adj q (μ 0 q) := fun q hq h => by
    rcases ring with rfl | ⟨q₀, -, rfl, h0⟩
    · exact nK q hq h
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact ne2 (κ'.valid (show (cols (μ 0) K ⊔ cols (μ 1) E₁ ⊔ cols (μ 2) E₂).Adj q (μ 0 q) by
          rw [sup_assoc]; exact Or.inr h)) h0
      · exact nK q hq h
  -- the heights
  choose l l1 l4 using fun r => exists_label_four order (H r)
  obtain ⟨y, hy, iy, op⟩ := exists_labels order (comm 0) (hμ 0) (fix 0)
    (ν := fun b => if b then ν 1 else ν 2)
    (μ := fun b => if b then μ 1 else μ 2) (l := fun b => if b then l 1 else l 2)
    (E := fun b => if b then E₁ else E₂) (by rintro (_ | _); exacts [comm 2, comm 1])
    (by rintro (_ | _); exacts [hμ 2, hμ 1])
    (by rintro (_ | _); exacts [l1 2, l1 1]) K'
    (by rintro q hq (_ | _) h; exacts [nc q hq (Or.inr h), nc q hq (Or.inl h)]) spr
    (by rintro (_ | _); exacts [(show E₂.card ≤ 4 by omega), (show E₁.card ≤ 4 by omega)])
  obtain ⟨x₁, x₂, e1, e2⟩ : ∃ x₁ x₂, x₁ = y true ∧ x₂ = y false := ⟨_, _, rfl, rfl⟩
  have hx1 : ∀ q, cls s (x₁ q) = q := e1 ▸ hy true
  have hx2 : ∀ q, cls s (x₂ q) = q := e2 ▸ hy false
  have i1 : Set.InjOn (fun q => l 1 (x₁ q)) E₁ := e1 ▸ iy true
  have i2 : Set.InjOn (fun q => l 2 (x₂ q)) E₂ := e2 ▸ iy false
  simp only [ite_true, Bool.false_eq_true, ite_false, ← e1, ← e2] at op
  rw [← hV] at op
  set Z := used (ν 1) (E₁.image x₁) ∪ used (ν 2) (E₂.image x₂) with hZ
  have ZV : ∀ a ∈ Z, cls s a ∈ V := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h
    · exact Finset.mem_union_left _ (used_ends (hμ 1) hx1 h)
    · exact Finset.mem_union_right _ (used_ends (hμ 2) hx2 h)
  have Zinj := spr.used_inj (hμ 1) (hμ 2) hx1 hx2
  have ev : Even (g 0) ↔ Even (c (e 0)) := by
    have h : ((2 : ℕ) : ℤ) ∣ c (e 0) ↔ 2 ∣ g 0 := by
      refine ⟨fun h => ?_, fun h => (Int.natCast_dvd_natCast.2 h).trans (Int.gcd_dvd_left _ _)⟩
      exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h (by norm_num))
    rw [even_iff_two_dvd, even_iff_two_dvd, ← h]; rfl
  simp only [ev] at par cf'
  have few : (opp s (ν 0) Z K').card ≤ if Even (c (e 0)) then 2 else 1 := by
    split_ifs at cf' ⊢ <;> omega
  obtain ⟨x₀, hx0, out, ap0, one0⟩ := exists_fill (T (e 0)) (by omega) (hν 0)
    (fun a => by rw [hμ]; exact fix 0 _) Zinj (K := K') (by omega) par
    few (by
      by_contra h
      push Not at h
      have : K' ⊆ conf (μ 0) V K' := fun q hq => by
        obtain ⟨a, rfl, ⟨b, b1, b2⟩, b', b3, b4⟩ := h q hq
        rw [hμ] at b4
        exact Finset.mem_filter.2 ⟨hq, b2 ▸ ZV b b1, b4 ▸ ZV b' b3⟩
      have := Finset.card_le_card this
      omega)
  -- all squares
  let x : Fin 3 → A ⧸ AddSubgroup.zmultiples s → A := ![x₀, x₁, x₂]
  let E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![K, E₁, E₂]
  let E' : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![K', E₁, E₂]
  let B : Fin 3 → Finset A := fun r => (E r).image (x r)
  let B' : Fin 3 → Finset A := fun r => (E' r).image (x r)
  have hx : ∀ r q, cls s (x r q) = q := forall_fin_three.2 ⟨hx0, hx1, hx2⟩
  have sub : ∀ r, B r ⊆ B' r := forall_fin_three.2
    ⟨Finset.image_subset_image sK, subset_rfl, subset_rfl⟩
  -- the places of the bundles 1 and 2 are in `Z`
  have inZ : ∀ r, r ≠ 0 → ∀ a ∈ B' r, a ∈ Z ∧ ν r a ∈ Z := by
    refine forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ a ha => ?_, fun _ a ha => ?_⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ha), Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ ha), Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))⟩
  have notZ : ∀ a ∈ B' 0, a ∉ Z ∧ ν 0 a ∉ Z := fun a ha => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    exact out q hq
  have away : ∀ {a b}, a ∈ used (ν 1) (E₁.image x₁) → b ∈ used (ν 2) (E₂.image x₂) → a ≠ b :=
    fun {a b} ha hb h => Finset.disjoint_left.1 spr.both (used_ends (hμ 1) hx1 ha)
      (h ▸ used_ends (hμ 2) hx2 hb)
  have self : ∀ {r : Fin 3} {y : A ⧸ AddSubgroup.zmultiples s → A}
      {F : Finset (A ⧸ AddSubgroup.zmultiples s)}, (∀ q, cls s (y q) = q) →
      Disjoint F (F.image (μ r)) → ∀ a ∈ F.image y, ∀ b ∈ F.image y, a ≠ ν r b := by
    intro r y F hy hF a ha b hb h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hb
    have h1 := congrArg (cls s) h
    rw [hμ, hy, hy] at h1
    exact Finset.disjoint_left.1 hF hq (Finset.mem_image.2 ⟨q', hq', h1.symm⟩)
  have ap : NoShared ν B' := by
    have l12 : ∀ a ∈ B' 1, a ∈ used (ν 1) (E₁.image x₁) ∧ ν 1 a ∈ used (ν 1) (E₁.image x₁) :=
      fun a ha => ⟨Finset.mem_union_left _ ha,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
    have l22 : ∀ a ∈ B' 2, a ∈ used (ν 2) (E₂.image x₂) ∧ ν 2 a ∈ used (ν 2) (E₂.image x₂) :=
      fun a ha => ⟨Finset.mem_union_left _ ha,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
    refine forall_fin_three.2 ⟨forall_fin_three.2 ⟨?_, ?_, ?_⟩, forall_fin_three.2 ⟨?_, ?_, ?_⟩,
      forall_fin_three.2 ⟨?_, ?_, ?_⟩⟩ <;> intro a ha b hb
    · refine ⟨fun _ => rfl, ?_, fun _ => rfl⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hb
      exact ap0 q hq q' hq'
    · have h1 := notZ a ha
      have h2 := inZ 1 (by decide) b hb
      exact ⟨fun h => absurd (h ▸ h2.1) h1.1, fun h => h1.1 (h ▸ h2.2),
        fun h => absurd (h ▸ h2.2) h1.2⟩
    · have h1 := notZ a ha
      have h2 := inZ 2 (by decide) b hb
      exact ⟨fun h => absurd (h ▸ h2.1) h1.1, fun h => h1.1 (h ▸ h2.2),
        fun h => absurd (h ▸ h2.2) h1.2⟩
    · have h1 := notZ b hb
      have h2 := inZ 1 (by decide) a ha
      exact ⟨fun h => absurd (h ▸ h2.1) h1.1, fun h => h1.2 (h ▸ h2.1),
        fun h => absurd (h ▸ h2.2) h1.2⟩
    · exact ⟨fun _ => rfl, self hx1 spr.left a ha b hb, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (away (l12 a ha).1 (l22 b hb).1),
        away (l12 a ha).1 (l22 b hb).2, fun h => absurd h (away (l12 a ha).2 (l22 b hb).2)⟩
    · have h1 := notZ b hb
      have h2 := inZ 2 (by decide) a ha
      exact ⟨fun h => absurd (h ▸ h2.1) h1.1, fun h => h1.2 (h ▸ h2.1),
        fun h => absurd (h ▸ h2.2) h1.2⟩
    · exact ⟨fun h => absurd h.symm (away (l12 b hb).1 (l22 a ha).1),
        (away (l12 b hb).2 (l22 a ha).1).symm,
        fun h => absurd h.symm (away (l12 b hb).2 (l22 a ha).2)⟩
    · exact ⟨fun _ => rfl, self hx2 spr.right a ha b hb, fun _ => rfl⟩
  have apB : NoShared ν B := fun r r' a ha b hb => ap r r' a (sub r ha) b (sub r' hb)
  -- one tour of `s`
  have y1 : StepOne s ν B := by
    refine stepOne_of_tree hμ hx ?_ (by rw [Fin.sum_univ_three]; exact cK) apB
    convert tree using 1
    ext a b
    simp only [iSup_adj, sup_adj]
    exact ⟨fun ⟨r, h⟩ => by
      revert h; revert r
      exact forall_fin_three.2 ⟨fun h => Or.inl (Or.inl h), fun h => Or.inl (Or.inr h), Or.inr⟩,
      fun h => by rcases h with (h | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩
  have y2 : StepOne s ν B' := by
    rcases ring with rfl | ⟨q₀, nK, rfl, hq⟩
    · exact y1
    · refine y1.insert (κ := κ) (r₀ := 0) (a₀ := x₀ q₀) sub (forall_fin_three.2 ⟨fun a ha => ?_,
        fun a ha => Or.inl ha, fun a ha => Or.inl ha⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) (fun h => ?_)
        (forall_fin_three.2 ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩)
        (by rw [hμ, hx0]; exact hq) ap
      · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl (Finset.mem_image_of_mem _ h1)
      · obtain ⟨q, h1, h2⟩ := Finset.mem_image.1 h
        have h3 : q = q₀ := by rw [← hx0 q, ← hx0 q₀]; exact congrArg (cls s) h2
        exact nK (h3 ▸ h1)
      · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
        rw [hμ, hx]; exact prop0 q h1
      · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
        rw [hμ, hx]; exact prop1 q h1
      · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
        rw [hμ, hx]; exact prop2 q h1
  -- one tour of each bundle
  have few : ∀ r (y : A ⧸ AddSubgroup.zmultiples s → A) (F : Finset _), (∀ q, cls s (y q) = q) →
      F.card = g r - 1 → Set.InjOn (fun q => l r (y q)) F → One (ν r) (sw s (F.image y)) := by
    intro r y F hy hF inj
    have yi : Function.Injective y := fun q q' h => by rw [← hy q, h, hy]
    have := pos r; have := le r; have := n3 r
    refine (H r).one_of_injOn s0 (free_image s0 hy) (fun a ha b hb h => ?_)
      (by change _ = g r; rw [Finset.card_image_of_injective _ yi]; omega)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    by_cases h4 : g r = 4
    · rw [inj hq hq' (l4 r h4 _ _ h)]
    · rw [Finset.card_le_one.1 (show F.card ≤ 1 by omega) q hq q' hq']
  have o3 : ∀ r, One (ν r) (sw s (B' r)) :=
    forall_fin_three.2 ⟨one0, few 1 x₁ E₁ hx1 c1 i1, few 2 x₂ E₂ hx2 c2 i2⟩
  refine isHamiltonDecomposableInto_of_squares (p := fun r => p (e r)) (c := fun r => c (e r))
    (by omega) (by omega) (fun r => T (e r)) (fun r r' hr => dis _ _ (e.injective.ne hr))
    (fun v w => ?_) hν (fun r => free_image s0 (hx r)) ap o3 y2
  rw [hG, e.surjective.exists]

/-- **A step of order 4.** The six steps `L` are in six different classes modulo `s`, none of them
the class of 0. With `s`, of order 4, they generate the group, and the multiples of `s` have index
13 or more. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_step_of_order_four [Finite A] {L : Finset A}
    (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (four : addOrderOf s = 4)
    (index : 13 ≤ (AddSubgroup.zmultiples s).index)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  obtain ⟨-, C, p, c, T, apart, hC, hG⟩ := exists_three_bundles (m := 4) six neg
    (fun y => by rw [← four]; exact addOrderOf_dvd_iff_zsmul_eq_zero.symm) zero sep gen
  refine isHamiltonDecomposableInto_of_four_bundles rfl index T (fun r r' hr => ?_)
    (Or.inr ⟨C, apart, hC⟩) hG
  rw [disjoint_left]
  exact fun v w a b => apart r r' hr (hC r v w a) (hC r' v w b)

end LiftedTours
