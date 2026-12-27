module

public import MusicConjectures.Paths.DoubleLayers

/-!
# Layers with any steps that split into two tours

`AnyLayers.lean` and `DoubleLayers.lean` join layers whose steps are `±p`, `±q`. Their proofs
use only two Hamilton cycles that share out the edges of a layer. Here the steps of a layer are
any set `L`, so that some can be their own opposites (their two tours: `OwnOppositeFour.lean`).

* **`isHamiltonDecomposableInto_of_layers_set`**: `L` and `a` generate a finite commutative
  group, and `L` alone a subgroup `H` of 17 elements or more with `x ≥ 3` classes. The graph of
  `L` on `H` splits into two Hamilton cycles. Alone, `a` makes `n ≥ 2` tours. The graph of `L`
  and `a` splits into three Hamilton cycles if `n` is odd and `n ≤ x`, or `n < x` and parity is
  not in the way, or in the cases of `DoubleLayers.lean`, up to `n = 2 x - 1`.

The construction and its sources are those of the two files named.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers
open ColourSwitch (circulantGraph_adj')

universe u

variable {A : Type u} [AddCommGroup A]

/-- Directions that are opposite along every edge of the steps `L` come from a homomorphism to
`ZMod 2`. -/
theorem exists_hom_set {L : Set A} {s : A} (hL : AddSubgroup.closure L = ⊤) {δ : A → Bool}
    (hs : ∀ t, δ (t + s) = δ t) (hp : ∀ p ∈ L, ∀ t, δ (t + p) ≠ δ t) :
    ∃ φ : A →+ ZMod 2, (∀ p ∈ L, φ p = 1) ∧ φ s = 0 := by
  have key : ∀ t u, (δ (u + t) ^^ δ u) = (δ t ^^ δ 0) := by
    intro t
    have ht : t ∈ AddSubgroup.closure L := hL ▸ AddSubgroup.mem_top t
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      intro u
      have h := hp t ht
      have h1 := h u
      have h2 := h 0
      rw [zero_add] at h2
      revert h1 h2
      cases δ (u + t) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> simp
    | zero => intro u; simp
    | add t t' _ _ h1 h2 =>
      intro u
      have g1 := h1 u
      have g2 := h2 (u + t)
      have g3 := h2 t
      rw [← add_assoc]
      revert g1 g2 g3
      cases δ (u + t + t') <;> cases δ u <;> cases δ t <;> cases δ 0 <;> cases δ t' <;>
        cases δ (u + t) <;> cases δ (t + t') <;> simp
    | neg t _ h1 =>
      intro u
      have g1 := h1 (u + -t)
      have g2 := h1 (-t)
      rw [neg_add_cancel_right] at g1
      rw [neg_add_cancel] at g2
      revert g1 g2
      cases δ (u + -t) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> cases δ (-t) <;> simp
  refine ⟨AddMonoidHom.mk' (fun t => if (δ t ^^ δ 0) then 1 else 0) fun t u => ?_,
    fun p hpL => ?_, ?_⟩
  · have := key u t
    revert this
    cases δ (t + u) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> simp <;> decide
  · have := hp p hpL 0
    rw [zero_add] at this
    revert this
    simp only [AddMonoidHom.mk'_apply]
    cases δ p <;> cases δ 0 <;> simp
  · have := hs 0
    rw [zero_add] at this
    simp [this]

/-- Two Hamilton cycles on a layer that share out its edges. -/
theorem exists_two_cycles_set {L : Set A}
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph L) 2) :
    ∃ C : Bool → SimpleGraph A,
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph L) (C r)) ∧
        Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph L := by
  obtain ⟨D, hD⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 two
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hD
  refine ⟨fun r => D (bif r then 1 else 0), fun r => h1 _, h2 (by decide), ?_⟩
  rw [← h3]
  ext v w
  simp [Fin.exists_fin_two]

theorem exists_hom_of_blocked_set {L : Set A} {s : A} {C : Bool → SimpleGraph A} (h0 : (0 : A) ∉ L)
    (hL : AddSubgroup.closure L = ⊤) (hsup : C false ⊔ C true = circulantGraph L)
    (h : Blocked C s) : ∃ φ : A →+ ZMod 2, (∀ p ∈ L, φ p = 1) ∧ φ s = 0 := by
  obtain ⟨δ, d1, d2⟩ := h
  have alt' : ∀ t u, (circulantGraph L).Adj t u → δ u ≠ δ t := fun t u htu => by
    rw [← hsup, sup_adj] at htu
    rcases htu with k | k
    exacts [(d2 _ _ _ k).symm, (d2 _ _ _ k).symm]
  exact exists_hom_set hL d1 fun p hp t => alt' _ _
    ((circulantGraph_adj' h0).2 (Or.inr (by simpa using hp)))

/-- `layered_any` for any steps. -/
theorem layered_any_set [Finite A] {L : Set A} {s : A} (h0 : (0 : A) ∉ L)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph L) 2)
    (hL : AddSubgroup.closure L = ⊤) {x : ℕ} (hx : 3 ≤ x) (hA : 17 ≤ Nat.card A)
    (hn : 2 ≤ (AddSubgroup.zmultiples s).index)
    (h : (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ x) ∨
      ((AddSubgroup.zmultiples s).index < x ∧
        ¬ ∃ φ : A →+ ZMod 2, (∀ p ∈ L, φ p = 1) ∧ φ s = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph L) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨C, hC, hd, hsup⟩ := exists_two_cycles_set two
  obtain ⟨c, hcount, hc⟩ := exists_labels s
  have way : (count c % 2 = 1 ∧ count c ≤ m + 1) ∨ (count c ≤ m ∧ ¬ Blocked C s) := by
    rw [hcount]
    rcases h with h | ⟨h, hφ⟩
    · exact Or.inl ⟨Nat.odd_iff.1 h.1, h.2⟩
    exact Or.inr ⟨by omega, fun h => hφ (exists_hom_of_blocked_set h0 hL hsup h)⟩
  obtain ⟨k, l, R, k1, l1, k2, l2⟩ := exists_ready (s := s) (fun r => (hC r).connected)
    (fun t => (hc _ _).2 (exists_nsmul_neg t s)) (fun t t' => (hc t t').1)
    (show 2 ≤ m by omega) (by omega) way
  rw [← hsup]
  exact R.isHamiltonDecomposableInto hC hd (by rwa [← Nat.card_eq_fintype_card]) (by omega) k1 l1
    k2 l2

/-- `layered_double` for any steps. -/
theorem layered_double_set [Finite A] {L : Set A} {s : A} (h0 : (0 : A) ∉ L)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph L) 2)
    (hL : AddSubgroup.closure L = ⊤) {x : ℕ} (hx : 3 ≤ x)
    (hA : 17 ≤ Nat.card A ∨ 2 * x - 2 ≤ (AddSubgroup.zmultiples s).index)
    (hn : x ≤ (AddSubgroup.zmultiples s).index)
    (h : (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * x - 1 ∧
        3 ≤ addOrderOf s) ∨
      (Even (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * x - 2 ∧
        5 ≤ addOrderOf s ∧ ¬ ∃ φ : A →+ ZMod 2, (∀ p ∈ L, φ p = 1) ∧ φ s = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph L) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨C, hC, hd, hsup⟩ := exists_two_cycles_set two
  obtain ⟨c, hcount, hc⟩ := exists_labels s
  have free : ∀ n ≤ addOrderOf s, Free s n := fun n hn i hi j hj h =>
    nsmul_injOn_Iio_addOrderOf (show i < _ by omega) (show j < _ by omega) h
  have hM : Moved C s := fun r u v huv => by
    have h1 : (C false ⊔ C true).Adj u v := by cases r <;> simp [huv]
    rw [hsup, circulantGraph_adj] at h1
    have h2 : (circulantGraph L).Adj (u + s) (v + s) := by
      rw [circulantGraph_adj, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      exact ⟨fun h => h1.1 (add_right_cancel h), h1.2⟩
    rw [← hsup] at h2
    rcases h2 with h2 | h2
    exacts [⟨_, h2⟩, ⟨_, h2⟩]
  have way : (count c % 2 = 1 ∧ count c ≤ 2 * m + 1 ∧ Free s 3) ∨
      (count c % 2 = 0 ∧ count c ≤ 2 * m ∧ Free s 5 ∧ ¬ Blocked C s) := by
    rw [hcount]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, hφ⟩
    · exact Or.inl ⟨Nat.odd_iff.1 h1, by omega, free _ h3⟩
    · exact Or.inr ⟨Nat.even_iff.1 h1, by omega, free _ h3, fun h =>
        hφ (exists_hom_of_blocked_set h0 hL hsup h)⟩
  obtain ⟨e, σ, d, l, S, h1, f1, f2, f3, hdl, hl, hpar, hfull⟩ :=
    exists_ready_double (fun r => (hC r).connected) hM (fun t => (hc _ _).2 (exists_nsmul_neg t s))
      (fun t t' => (hc t t').1) (by omega) (by omega) way
  have none' : ∀ g, d ≤ g → g < l → e true g = none := fun g h3 h4 => by
    by_contra h'
    have := (f2 g (by omega)).1 h'
    omega
  obtain ⟨e', σ', S', h1', g1, g2⟩ : ∃ e' σ', State C m ∅ e' σ' ∧ One (up m s) σ' ∧
      (∀ g, d ≤ g → g < l → e' true g ≠ none) ∧
      ∀ r g, ¬ (r = true ∧ d ≤ g ∧ g < l) → e' r g = e r g := by
    rcases hdl.eq_or_lt with h4 | h4
    · exact ⟨e, σ, S, h1, fun g _ _ => by omega, fun _ _ _ => rfl⟩
    · have hT : 17 ≤ Fintype.card A := by
        rw [← Nat.card_eq_fintype_card]
        exact hA.resolve_right fun h => h4.ne (hfull (by omega))
      have k : d + 2 * ((l - d) / 2) = l := by omega
      have := S.fill (r := true) (fun v =>
        (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
          (hC true)).2.2.1.2 v) hT (by simp) ((l - d) / 2) d h1 (by omega)
        (fun g h5 h6 => none' g h5 (by omega))
      rwa [k] at this
  rw [← hsup]
  refine S'.isHamiltonDecomposableInto hC hd (Or.inl (by omega)) (fun r g hg => ?_)
    (fun r => ?_) h1'
  · by_cases h' : r = true ∧ d ≤ g ∧ g < l
    · obtain ⟨rfl, h5, h6⟩ := h'; exact g1 g h5 h6
    · rw [g2 r g h']
      cases r
      · exact f1 g hg
      · exact (f2 g hg).2 (by simp at h'; omega)
  · rw [g2 r m (by omega)]; exact f3 r

/-- The classes of the subgroup `H` are layers, and `a` leads from each to the next. -/
theorem exists_iso_of_subgroup_set [Finite A] {a : A} {L : Set A} {H : AddSubgroup A}
    (s1' : (0 : A) ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (hx : 2 ≤ H.index) (s : H)
    (hs : (s : A) = H.index • a) :
    Nonempty ((flat (circulantGraph {t : H | (t : A) ∈ L}) H.index ⊔
      steep (Equiv.addRight s) H.index) ≃g
      circulantGraph (insert a L)) := by
  obtain ⟨x, hxx⟩ : ∃ x, x = H.index := ⟨_, rfl⟩
  rw [← hxx] at hx hs ⊢
  have x0 : 0 < x := by omega
  let f : Fin x × H → A := fun v => v.1.val • a + v.2
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).2 ⟨fun y => ?_, ?_⟩
    · have hy : y ∈ AddSubgroup.zmultiples a ⊔ H := by
        rw [← hH, AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union,
          Set.singleton_union, hg]
        exact AddSubgroup.mem_top y
      obtain ⟨_, ⟨k, rfl⟩, h, hh, rfl⟩ := AddSubgroup.mem_sup.1 hy
      have h1 := Int.emod_nonneg k (show (x : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < x by omega)
      refine ⟨(⟨(k % x).toNat, by omega⟩, (k / x) • s + ⟨h, hh⟩), ?_⟩
      have h3 : k • a = (k % x).toNat • a + (k / x) • (x • a) := by
        rw [← natCast_zsmul a (k % x).toNat, Int.toNat_of_nonneg h1, ← natCast_zsmul a x, smul_smul,
          ← add_smul, mul_comm, Int.emod_add_mul_ediv]
      simp only [f, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hs]
      rw [← add_assoc, ← h3]
    · rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, hxx, H.index_mul_card]
  have a0 : a ≠ 0 := by
    rintro rfl
    have : (AddSubgroup.closure (insert 0 L) : AddSubgroup A) = H := by
      rw [AddSubgroup.closure_insert_zero, hH]
    rw [hg] at this
    rw [← this, AddSubgroup.index_top] at hxx
    omega
  have up' : ∀ {v w}, Up (x := x) (Equiv.addRight s) v w → f w = f v + a := by
    rintro ⟨i, t⟩ ⟨j, u⟩ (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2
      simp only [f, ← h1, ← h2, add_nsmul, one_nsmul]; abel
    · simp only [Equiv.coe_addRight] at h1 h2 h3
      rw [← h1, add_nsmul, one_nsmul] at hs
      simp only [f, h2, h3, AddSubgroup.coe_add, hs, zero_nsmul]; abel
  have move : ∀ (v : Fin x × H) (m : H), f (v.1, v.2 + m) = f v + m := fun v m => by
    simp only [f, AddSubgroup.coe_add]; abel
  have s0 : (0 : H) ∉ {t : H | (t : A) ∈ L} := s1'
  have s1 : (0 : A) ∉ insert a L := by
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨a0.symm, s1'⟩
  have fwd : ∀ v w, f w - f v ∈ insert a L →
      (flat (circulantGraph {t : H | (t : A) ∈ L}) x ⊔ steep (Equiv.addRight s) x).Adj v w := by
    intro v w hm
    have fl : ∀ m ∈ {t : H | (t : A) ∈ L}, f w - f v = m →
        (flat (circulantGraph {t : H | (t : A) ∈ L}) x ⊔ steep (Equiv.addRight s) x).Adj v w := by
      intro m hm e
      have : w = (v.1, v.2 + m) := hf.1 (by rw [move, ← e]; abel)
      rw [this]
      exact Or.inl ⟨rfl, (circulantGraph_adj' s0).2 (Or.inr (by simpa using hm))⟩
    rcases hm with e | e
    · obtain ⟨w', hw'⟩ : ∃ w', Up (x := x) (Equiv.addRight s) v w' := by
        by_cases hi : v.1.val + 1 < x
        · exact ⟨(⟨v.1.val + 1, hi⟩, v.2), Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(⟨0, by omega⟩, v.2 + s), Or.inr ⟨by omega, rfl, rfl⟩⟩
      have : w = w' := hf.1 (by rw [up' hw', ← e]; abel)
      rw [this]
      exact Or.inr (steep_adj_of_up hx hw')
    · exact fl ⟨_, hH ▸ AddSubgroup.subset_closure e⟩ e rfl
  refine ⟨⟨Equiv.ofBijective f hf, fun {v w} => ?_⟩⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, circulantGraph_adj' s1]
  constructor
  · rintro (h | h)
    · exact (fwd w v h).symm
    · exact fwd v w h
  · rintro (⟨h1, h2⟩ | h2)
    · have fl : ∀ {v w : Fin x × H}, v.1 = w.1 → w.2 - v.2 ∈ {t : H | (t : A) ∈ L} →
          f w - f v ∈ insert a L := fun {v w} e hm => by
        have : f w - f v = (w.2 - v.2 : H) := by
          simp only [f, e, AddSubgroup.coe_sub]; abel
        rw [this]
        exact Or.inr hm
      rcases (circulantGraph_adj' s0).1 h2 with h | h
      · exact Or.inl (fl h1.symm h)
      · exact Or.inr (fl h1 h)
    · rw [steep, fromRel_adj] at h2
      rcases h2.2 with h | h
      · exact Or.inr (by rw [up' h]; simp)
      · exact Or.inl (by rw [up' h]; simp)

/-- The steps `L`, seen in the subgroup that they generate, generate it. -/
theorem closure_preimage {L : Set A} {H : AddSubgroup A} (hH : AddSubgroup.closure L = H) :
    AddSubgroup.closure {t : H | (t : A) ∈ L} = ⊤ := by
  have LH : ∀ {t}, t ∈ L → t ∈ H := fun ht => hH ▸ AddSubgroup.subset_closure ht
  rw [eq_top_iff]
  rintro ⟨t, ht⟩ -
  have : (AddSubgroup.closure {t : H | (t : A) ∈ L}).map H.subtype = H := by
    rw [AddMonoidHom.map_closure]
    conv_rhs => rw [← hH]
    congr 1
    ext y
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hy => ⟨⟨y, LH hy⟩, hy, rfl⟩⟩
  obtain ⟨t', h1, h2⟩ := this.symm ▸ ht
  rwa [show (⟨t, ht⟩ : H) = t' from Subtype.ext h2.symm]

/-- **Layers with any steps `L`**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_set [Finite A] {a : A} {L : Set A} {H : AddSubgroup A}
    (h0 : (0 : A) ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (hx : 3 ≤ H.index) (hN : 17 ≤ Nat.card H)
    (two : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 2)
    (s : H) (hs : (s : A) = H.index • a) (hn : 2 ≤ (AddSubgroup.zmultiples s).index)
    (h : (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ H.index) ∨
      ((AddSubgroup.zmultiples s).index < H.index ∧
        ¬ ∃ φ : H →+ ZMod 2, (∀ p : H, (p : A) ∈ L → φ p = 1) ∧ φ s = 0) ∨
      (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * H.index - 1 ∧
        3 ≤ addOrderOf s) ∨
      (Even (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ 2 * H.index - 2 ∧
        5 ≤ addOrderOf s ∧ ¬ ∃ φ : H →+ ZMod 2, (∀ p : H, (p : A) ∈ L → φ p = 1) ∧ φ s = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 3 := by
  have h0' : (0 : H) ∉ {t : H | (t : A) ∈ L} := h0
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg (by omega) s hs
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rcases Nat.lt_or_ge (AddSubgroup.zmultiples s).index H.index with hlt | hge
  · rcases h with h | h | h | h
    · exact layered_any_set h0' two (closure_preimage hH) hx hN hn (Or.inl h)
    · exact layered_any_set h0' two (closure_preimage hH) hx hN hn (Or.inr h)
    · exact layered_any_set h0' two (closure_preimage hH) hx hN hn (Or.inl ⟨h.1, hlt.le⟩)
    · exact layered_any_set h0' two (closure_preimage hH) hx hN hn (Or.inr ⟨hlt, h.2.2.2⟩)
  · rcases h with h | h | h | h
    · exact layered_any_set h0' two (closure_preimage hH) hx hN hn (Or.inl h)
    · omega
    · exact layered_double_set h0' two (closure_preimage hH) hx (Or.inl hN) hge (Or.inl h)
    · exact layered_double_set h0' two (closure_preimage hH) hx (Or.inl hN) hge (Or.inr h)

end LayerStages
