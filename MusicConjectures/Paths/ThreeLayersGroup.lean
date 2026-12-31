module

public import MusicConjectures.Paths.LayerBasesMany
public import MusicConjectures.Paths.LayerTablePair

/-!
# Layers of few places with six neighbours each, for any group of places

* `SettlesLayer T`: six steps, none its own opposite, that generate the group `T`, any shift `s`, in
  `x ≥ 2` layers where the steep steps alone make at most `3 x - 2` tours, give four Hamilton
  cycles, unless parity forbids it: `x` odd, and a subgroup of index 2 that holds `s` and none of
  the six.
* `SettlesShift s`: the same for one shift `s`.
* `SettlesShift.of_addEquiv`, `SettlesLayer.of_addEquiv`: only the group up to isomorphism matters.
* `settlesLayer_of`: a list of certificates (`LayerBasesMany.lean`) settles `T` if an automorphism
  takes each choice of steps and shift to one of them. The kernel checks this (`coveredLayer`).

`ThreeLayers.lean` does the same for a note clock, where the automorphisms are products by a unit.
`ThreeLayersPair.lean` has the lists for groups that are not cyclic.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- Six steps, none its own opposite, that generate the layer, the shift `s`, and `x ≥ 2` layers
where the steep steps alone make at most `3 x - 2` tours. Left out: `x` odd, and a subgroup of index
2 that holds `s` and none of the six. -/
def SettlesShift {T : Type*} [AddCommGroup T] (s : T) : Prop :=
  ∀ (L : Finset T) (x : ℕ), L.card = 6 → (∀ t ∈ L, -t ∈ L) → (∀ t ∈ L, t + t ≠ 0) →
    AddSubgroup.closure (L : Set T) = ⊤ → 2 ≤ x → (AddSubgroup.zmultiples s).index ≤ 3 * x - 2 →
    (Odd x → ∀ K : AddSubgroup T, K.index = 2 → s ∈ K → ∃ t ∈ L, t ∈ K) →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph (L : Set T)) x ⊔ steep (Equiv.addRight s) x) 4

/-- The same for any shift. -/
def SettlesLayer (T : Type*) [AddCommGroup T] : Prop := ∀ s : T, SettlesShift s

/-- Six steps of a layer, moved by an isomorphism: they are six steps that generate the other layer,
the shift makes as many tours, and the layers split if the others do. -/
theorem exists_steps_of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (f : T ≃+ T')
    (s : T) {L : Finset T} (six : L.card = 6) (neg : ∀ t ∈ L, -t ∈ L) (own : ∀ t ∈ L, t + t ≠ 0)
    (gen : AddSubgroup.closure (L : Set T) = ⊤) :
    (AddSubgroup.zmultiples (f s)).index = (AddSubgroup.zmultiples s).index ∧ ∃ L' : Finset T',
      L'.card = 6 ∧ (∀ t ∈ L', -t ∈ L') ∧ (∀ t ∈ L', t + t ≠ 0) ∧
      AddSubgroup.closure (L' : Set T') = ⊤ ∧ (∀ t, f t ∈ L' ↔ t ∈ L) ∧
      ∀ x, PaperLib.SimpleGraph.IsHamiltonDecomposableInto
          (flat (circulantGraph (L' : Set T')) x ⊔ steep (Equiv.addRight (f s)) x) 4 →
        PaperLib.SimpleGraph.IsHamiltonDecomposableInto
          (flat (circulantGraph (L : Set T)) x ⊔ steep (Equiv.addRight s) x) 4 := by
  classical
  have mem : ∀ t, f t ∈ L.map f.toEquiv.toEmbedding ↔ t ∈ L := fun t => by simp
  refine ⟨?_, L.map f.toEquiv.toEmbedding, by rw [Finset.card_map, six], ?_, ?_, ?_, mem,
    fun x h => ?_⟩
  · have := AddSubgroup.index_map_equiv (AddSubgroup.zmultiples s) f
    rwa [AddMonoidHom.map_zmultiples] at this
  · intro t ht
    obtain ⟨t, rfl⟩ := f.surjective t
    rw [← map_neg, mem]; exact neg t ((mem t).1 ht)
  · intro t ht
    obtain ⟨t, rfl⟩ := f.surjective t
    rw [← map_add]
    exact fun e => own t ((mem t).1 ht) (f.injective (by rw [e, map_zero]))
  · have := congrArg (AddSubgroup.map f.toAddMonoidHom) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _ f.surjective] at this
    rw [← this, Finset.coe_map]
    rfl
  · obtain ⟨ψ⟩ := exists_iso_addEquiv_set (x := x) f (S := (L : Set T))
      (S' := (L.map f.toEquiv.toEmbedding : Finset T')) (s := s) (s' := f s)
      (fun d => by simp only [Finset.mem_coe, ← map_neg, mem]) rfl
    exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 h

theorem SettlesShift.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (f : T ≃+ T')
    {s : T} (h : SettlesShift (f s)) : SettlesShift s := by
  intro L x six neg own gen hx few par
  obtain ⟨index, L', six', neg', own', gen', mem, done⟩ :=
    exists_steps_of_addEquiv f s six neg own gen
  refine done x (h L' x six' neg' own' gen' hx (index.trans_le few) fun ox K K2 sK => ?_)
  obtain ⟨t, h1, h2⟩ := par ox (K.comap f.toAddMonoidHom)
    (by rw [AddSubgroup.index_comap_of_surjective _ f.surjective, K2]) sK
  exact ⟨f t, (mem t).2 h1, h2⟩

theorem SettlesLayer.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] (f : T ≃+ T')
    (h : SettlesLayer T') : SettlesLayer T := fun s => (h (f s)).of_addEquiv f

/-! ### The table -/

/-- `p` comes before its opposite. -/
def low (add : ℕ → ℕ → ℕ) (p : ℕ) : Bool := (List.range (p + 1)).all fun t => !Nat.beq (add p t) 0

/-- `o` times the place `s`. -/
def times (add : ℕ → ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | o + 1 => add (times add s o) s

/-- The same place, or the opposite one. -/
def like (add : ℕ → ℕ → ℕ) (a b : ℕ) : Bool := Nat.beq a b || Nat.beq (add a b) 0

/-- The certificate serves the steps `S` and the shift `s`, for all numbers of layers of the parity
`b` that are large enough. -/
def servesLayer (N : ℕ) (add : ℕ → ℕ → ℕ) (S : List ℕ) (s b : ℕ) (K : Stock 3) : Bool :=
  Nat.beq K.s s && Nat.beq ((K.base.length + 1) % 2) b && Nat.beq K.N N &&
    (S.all fun p => K.steps.any fun q => like add p q) &&
    (K.steps.all fun q => S.any fun p => like add p q) &&
    (!Nat.beq s 0 || Nat.ble 2 K.base.length) &&
    (Nat.ble K.base.length 2 || (List.range N).any fun o => Nat.beq (times add s (o + 1)) 0 &&
      Nat.blt (3 * K.base.length * (o + 1)) (N + 5 * (o + 1)))

/-- Each pair `(s, b)` of the list, a shift and a parity, is taken by an automorphism of the list
`A` to a certificate of one of the lists `G`, together with the steps `p`, `q`, `r`. An automorphism
is tried on all pairs that are left, so that its images of the steps are looked up in `G` once. -/
def reached (N : ℕ) (add : ℕ → ℕ → ℕ) (G : List (List (Stock 3))) (p q r : ℕ) :
    List (List ℕ) → List (ℕ × ℕ) → Bool
  | [], t => t.isEmpty
  | f :: A, t => t.isEmpty ||
      force (f.getD p 0) fun p' => force (f.getD q 0) fun q' => force (f.getD r 0) fun r' =>
        match G.find? fun g => g.head?.any fun K =>
          [p', q', r'].all fun a => K.steps.any fun b => like add a b with
        | none => reached N add G p q r A t
        | some g => reached N add G p q r A (t.filter fun x => force (f.getD x.1 0) fun s =>
            !g.any (servesLayer N add [p', q', r'] s x.2))

theorem reached_sound {N : ℕ} {add : ℕ → ℕ → ℕ} {G : List (List (Stock 3))} {p q r : ℕ} :
    ∀ {A : List (List ℕ)} {t : List (ℕ × ℕ)}, reached N add G p q r A t = true → ∀ x ∈ t,
      ∃ f ∈ A, ∃ g ∈ G, ∃ K ∈ g,
        servesLayer N add [f.getD p 0, f.getD q 0, f.getD r 0] (f.getD x.1 0) x.2 K = true
  | [], t, h, x, hx => by
    rw [reached, List.isEmpty_iff] at h
    exact absurd hx (h ▸ List.not_mem_nil)
  | f :: A, t, h, x, hx => by
    simp only [reached, force_eq, Bool.or_eq_true, List.isEmpty_iff] at h
    have h := h.resolve_left fun e => absurd hx (e ▸ List.not_mem_nil)
    split at h
    · obtain ⟨f', h1, h2⟩ := reached_sound h x hx
      exact ⟨f', List.mem_cons_of_mem _ h1, h2⟩
    · rename_i g hg
      by_cases e : g.any (servesLayer N add [f.getD p 0, f.getD q 0, f.getD r 0]
          (f.getD x.1 0) x.2) = true
      · obtain ⟨K, h1, h2⟩ := List.any_eq_true.1 e
        exact ⟨f, List.mem_cons_self, g, List.mem_of_find?_eq_some hg, K, h1, h2⟩
      · obtain ⟨f', h1, h2⟩ := reached_sound h x (List.mem_filter.2 ⟨hx, by simpa using e⟩)
        exact ⟨f', List.mem_cons_of_mem _ h1, h2⟩

/-- An automorphism of the list `A` takes every choice to a certificate of the lists `G`, unless the
three steps are in one of the subgroups `B`, or parity forbids it with one of the subgroups `H`. -/
def coveredLayer (N : ℕ) (add : ℕ → ℕ → ℕ) (A B H : List (List ℕ)) (G : List (List (Stock 3))) :
    Bool :=
  (List.range N).all fun r => !low add r || (List.range r).all fun q => !low add q ||
    (List.range q).all fun p => !low add p ||
      (B.any fun S => S.contains p && S.contains q && S.contains r) ||
      reached N add G p q r A ((List.range N).flatMap fun s => ([0, 1].filter fun b =>
        !(Nat.beq b 1 && H.any fun S => S.contains s && !S.contains p && !S.contains q &&
          !S.contains r)).map fun b => (s, b))

section

variable {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T}

theorem Coding.times (hc : Coding T N add c) (c0 : c 0 = 0) (s : ℕ) :
    ∀ o, c (times add s o) = o • c s
  | 0 => by rw [LayerStages.times, c0, zero_nsmul]
  | o + 1 => by rw [LayerStages.times, hc.map_add, hc.times c0 s o, succ_nsmul]

/-- Six steps, none its own opposite, are three places that come before their opposites. -/
theorem Coding.exists_three (hc : Coding T N add c) (c0 : c 0 = 0) {L : Finset T}
    (six : L.card = 6) (neg : ∀ t ∈ L, -t ∈ L) (own : ∀ t ∈ L, t + t ≠ 0) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ r < N ∧ low add p = true ∧ low add q = true ∧ low add r = true ∧
      ∀ t, t ∈ L ↔ t ∈ ({c p, c q, c r} : Set T) ∨ -t ∈ ({c p, c q, c r} : Set T) := by
  classical
  choose idx i1 i2 using hc.surj
  have inj : Function.Injective idx := fun t t' e => by rw [← i2 t, e, i2]
  have ne : ∀ t ∈ L, idx t ≠ idx (-t) := fun t ht e =>
    own t ht (by nth_rw 2 [inj e]; exact add_neg_cancel t)
  let P := L.filter fun t => idx t < idx (-t)
  have c1 : P.card = (L.filter fun t => ¬ idx t < idx (-t)).card := by
    refine Finset.card_nbij' (fun t => -t) (fun t => -t) ?_ ?_ (fun t _ => neg_neg t)
      fun t _ => neg_neg t
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨neg t h1, by dsimp only; rw [neg_neg]; omega⟩)
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      have := ne t h1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨neg t h1, by dsimp only; rw [neg_neg]; omega⟩)
  have c2 := Finset.card_filter_add_card_filter_not (s := L) fun t => idx t < idx (-t)
  have c3 : (P.image idx).card = 3 := by
    rw [Finset.card_image_of_injective _ inj]
    change P.card + _ = _ at c2
    omega
  let o := (P.image idx).orderEmbOfFin c3
  have ho : ∀ i, ∃ t ∈ L, idx t < idx (-t) ∧ idx t = o i := fun i => by
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ c3 i)
    exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2, e⟩
  have lo : ∀ i, low add (o i) = true := fun i => by
    obtain ⟨t, -, h1, h2⟩ := ho i
    simp only [low, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro t' ht'
    rw [← Bool.not_eq_true, nat_beq]
    intro e
    have e := congrArg c e
    rw [hc.map_add, c0, ← h2, i2] at e
    have := i1 t
    have h3 : c t' = c (idx (-t)) := by rw [i2]; exact eq_neg_of_add_eq_zero_right e
    have := hc.inj (by omega) (i1 _) h3
    omega
  have cover : ∀ t ∈ P, t ∈ ({c (o 0), c (o 1), c (o 2)} : Set T) := fun t ht => by
    have h1 : idx t ∈ Set.range o := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)
    obtain ⟨i, hi⟩ := h1
    rw [← i2 t, ← hi]
    fin_cases i <;> simp
  have back : ∀ t ∈ ({c (o 0), c (o 1), c (o 2)} : Set T), t ∈ L := by
    have : ∀ i, c (o i) ∈ L := fun i => by
      obtain ⟨t, h1, -, h2⟩ := ho i
      rwa [← h2, i2]
    rintro t (rfl | rfl | rfl)
    exacts [this 0, this 1, this 2]
  refine ⟨o 0, o 1, o 2, o.strictMono (by decide), o.strictMono (by decide), ?_, lo 0, lo 1, lo 2,
    fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨t, -, -, h⟩ := ho 2
    exact h ▸ i1 t
  · by_cases h : idx t < idx (-t)
    · exact Or.inl (cover t (Finset.mem_filter.2 ⟨ht, h⟩))
    · have := ne t ht
      exact Or.inr (cover (-t) (Finset.mem_filter.2 ⟨neg t ht, by rw [neg_neg]; omega⟩))
  · rcases ht with ht | ht
    · exact back t ht
    · simpa using neg _ (back _ ht)

theorem settlesLayer_of (hc : Coding T N add c) (c0 : c 0 = 0) {A B H : List (List ℕ)}
    {L : List (List (Stock 3))} (hA : A.all (isAutIn N add) = true)
    (hB : B.all (isPartIn N add) = true)
    (hH : H.all (fun S => isPartIn N add S && distinct S && Nat.beq (2 * S.length) N) = true)
    (hL : ∀ g ∈ L, ∀ K ∈ g, K.OkIn add) (h : coveredLayer N add A B H L = true) :
    SettlesLayer T := by
  classical
  intro s D x six neg own gen hx few par
  obtain ⟨p, q, r, hpq, hqr, hr, lp, lq, lr, steps⟩ := hc.exists_three c0 six neg own
  obtain ⟨s, hs, rfl⟩ := hc.surj s
  have hq : q < N := by omega
  have hp : p < N := by omega
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; omega)
  have h := List.all_eq_true.1 h r (List.mem_range.2 hr)
  simp only [lr, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 h q (List.mem_range.2 hqr)
  simp only [lq, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 h p (List.mem_range.2 hpq)
  simp only [lp, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  have inD : ∀ G : AddSubgroup T, c p ∈ G → c q ∈ G → c r ∈ G → ∀ t ∈ D, t ∈ G := by
    intro G k1 k2 k3 t ht
    have : ∀ u ∈ ({c p, c q, c r} : Set T), u ∈ G := by rintro u (rfl | rfl | rfl) <;> assumption
    exact ((steps t).1 ht).elim (this t) fun h => neg_mem_iff.1 (this _ h)
  have h := h.resolve_left fun e => by
    obtain ⟨S, hS, e⟩ := List.any_eq_true.1 e
    simp only [Bool.and_eq_true, List.contains_iff_mem] at e
    obtain ⟨G, top, mem⟩ := exists_partIn hc c0 (List.all_eq_true.1 hB S hS)
    refine top ?_
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    exact inD G ((mem p hp).2 e.1.1) ((mem q hq).2 e.1.2) ((mem r hr).2 e.2)
  have h := reached_sound h (s, x % 2) (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs,
    List.mem_map.2 ⟨x % 2, List.mem_filter.2 ⟨by
      have := Nat.mod_lt x two_pos
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega, ?_⟩, rfl⟩⟩)
  swap
  · rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro e
    rw [Bool.and_eq_true, nat_beq] at e
    obtain ⟨S, hS, e'⟩ := List.any_eq_true.1 e.2
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
      ← Bool.not_eq_true] at e'
    have h1 := List.all_eq_true.1 hH S hS
    simp only [Bool.and_eq_true, nat_beq] at h1
    obtain ⟨G, -, mem⟩ := exists_partIn hc c0 h1.1.1
    have card : Nat.card G = S.length := by
      have nd := nodup_of_distinct h1.1.2
      have lt : ∀ a ∈ S, a < N := fun a ha => by
        have := h1.1.1
        simp only [isPartIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
        exact this.1.2 a ha
      have e2 : (G : Set T) = (S.toFinset.image c : Finset T) := by
        ext t
        obtain ⟨a, ha, rfl⟩ := hc.surj t
        simp only [SetLike.mem_coe, mem a ha, Finset.coe_image, Set.mem_image, List.mem_toFinset]
        exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, e⟩ => hc.inj (lt b hb) ha e ▸ hb⟩
      have e3 : Nat.card G = (S.toFinset.image c).card := by
        rw [← Set.ncard_coe_finset, ← e2]
        exact Nat.card_coe_set_eq (G : Set T)
      rw [e3, Finset.card_image_of_injOn (fun a ha b hb e => hc.inj (lt a (by simpa using ha))
        (lt b (by simpa using hb)) e), List.toFinset_card_of_nodup nd]
    have idx : G.index = 2 := by
      have h2 := G.index_mul_card
      rw [card, hc.card, ← h1.2] at h2
      have : 0 < S.length := by omega
      exact Nat.eq_of_mul_eq_mul_right this h2
    obtain ⟨t, tD, tG⟩ := par (Nat.odd_iff.2 e.1) G idx ((mem s hs).2 e'.1.1.1)
    have out : ∀ u ∈ ({c p, c q, c r} : Set T), u ∉ G := by
      rintro u (rfl | rfl | rfl)
      exacts [fun h => e'.1.1.2 ((mem p hp).1 h), fun h => e'.1.2 ((mem q hq).1 h),
        fun h => e'.2 ((mem r hr).1 h)]
    exact ((steps t).1 tD).elim (fun h => out t h tG) fun h => out _ h (G.neg_mem tG)
  obtain ⟨f, hf, g, hg, K, hK, h⟩ := h
  simp only [servesLayer, Bool.and_eq_true, nat_beq, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, like, List.mem_range,
    Nat.blt] at h
  obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, rfl⟩, d1⟩, d2⟩, hz⟩, hlen⟩ := h
  obtain ⟨φ, hφ⟩ := exists_autIn hc (List.all_eq_true.1 hA f hf)
  have ok := hL g hg K hK
  have l1 := ok.2.1
  have len : K.base.length + 1 ≤ x := by
    rcases hlen with h | ⟨o, -, h1, h2⟩
    · omega
    · have o1 : addOrderOf (c s) ≤ o + 1 := by
        refine addOrderOf_le_of_nsmul_eq_zero (by omega) (φ.injective ?_)
        rw [map_nsmul, hφ s hs, ← hc.times c0, h1, c0, map_zero]
      have o2 := (AddSubgroup.zmultiples (c s)).index_mul_card
      rw [Nat.card_zmultiples, hc.card] at o2
      by_contra lt
      have h3 : (AddSubgroup.zmultiples (c s)).index + 5 ≤ 3 * K.base.length := by omega
      have h4 := Nat.mul_le_mul_left (AddSubgroup.zmultiples (c s)).index o1
      have h5 := Nat.mul_le_mul_right (o + 1) h3
      rw [Nat.add_mul] at h5
      omega
  obtain ⟨j, rfl⟩ : ∃ j, x = K.base.length + 2 * j + 1 :=
    ⟨(x - (K.base.length + 1)) / 2, by omega⟩
  have cs : c K.s = φ (c s) := by rw [hφ s hs, e1]
  have same : ∀ {a b}, a = b ∨ add a b = 0 → c a = c b ∨ -c a = c b := fun {a b} e =>
    e.imp (fun e => by rw [e]) fun e => by
      rw [neg_eq_iff_add_eq_zero, ← hc.map_add, e, c0]
  have three : ∀ u ∈ [f.getD p 0, f.getD q 0, f.getD r 0], φ.symm (c u) ∈ D := by
    have : ∀ v < K.N, c v ∈ ({c p, c q, c r} : Set T) → φ.symm (c (f.getD v 0)) ∈ D :=
      fun v hv h => by rw [← hφ v hv, φ.symm_apply_apply]; exact (steps _).2 (Or.inl h)
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    exacts [this p hp (by simp), this q hq (by simp), this r hr (by simp)]
  have into : ∀ w, (∃ d ∈ K.steps, w = c d) → φ.symm w ∈ D := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, h1⟩ := d2 v hv
    rcases same h1 with h3 | h3 <;> rw [← h3]
    · exact three u hu
    · rw [map_neg]; exact neg _ (three u hu)
  have onto : ∀ t ∈ D, (∃ d ∈ K.steps, φ t = c d) ∨ ∃ d ∈ K.steps, -φ t = c d := by
    have one : ∀ u ∈ [f.getD p 0, f.getD q 0, f.getD r 0],
        (∃ d ∈ K.steps, c u = c d) ∨ ∃ d ∈ K.steps, -c u = c d := fun u hu => by
      obtain ⟨v, hv, h1⟩ := d1 u hu
      exact (same h1).imp (fun h => ⟨v, hv, h⟩) fun h => ⟨v, hv, h⟩
    have code : ∀ t ∈ ({c p, c q, c r} : Set T),
        ∃ u ∈ [f.getD p 0, f.getD q 0, f.getD r 0], φ t = c u := by
      rintro t (rfl | rfl | rfl)
      exacts [⟨_, by simp, hφ p hp⟩, ⟨_, by simp, hφ q hq⟩, ⟨_, by simp, hφ r hr⟩]
    intro t ht
    rcases (steps t).1 ht with h | h <;> obtain ⟨u, hu, e⟩ := code _ h
    · rw [e]; exact one u hu
    · rw [map_neg] at e
      have := one u hu
      rw [← e, neg_neg] at this
      exact this.symm
  obtain ⟨ψ⟩ := exists_iso_addEquiv_set (x := K.base.length + 2 * j + 1) φ (S := (D : Set T))
    (S' := {t | ∃ d ∈ K.steps, t = c d}) (s := c s) (s' := c K.s) (fun d => by
      refine ⟨fun h => h.imp (fun h => ?_) fun h => ?_, fun h => ?_⟩
      · simpa using into _ h
      · simpa using into _ h
      · rcases h with h | h
        · exact onto d h
        · have := onto _ h
          rw [map_neg, neg_neg] at this
          exact this.symm) cs.symm
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2
    (ok.isHamiltonDecomposableInto hc j ?_)
  refine hz.imp (fun h1 h2 => h1 ?_) (by omega)
  have fs : f.getD s 0 < K.N := by
    have := List.all_eq_true.1 hA f hf
    simp only [isAutIn, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at this
    exact (this s hs).1
  exact hc.inj fs (by omega) (by rw [← e1, h2, c0])

end

end LayerStages
