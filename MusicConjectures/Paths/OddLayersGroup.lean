module

public import MusicConjectures.Paths.OddStepLayers
public import MusicConjectures.Paths.ThreeLayersGroup

/-!
# Layers of few places with six neighbours each, any group: the case that parity left out

`ThreeLayersGroup.lean` leaves one case out: an odd number `x` of layers, and a subgroup of index 2
of the layer that holds the shift `s` and none of the six steps. There, one exchange for each tour
in each gap cannot leave one steep tour. `OddStepLayers.lean` adds one exchange, from the last
layer back to the first, and uses it on note clocks. Here it is used on any group of places.

* `SettlesOddShift s`: six steps, none its own opposite, that generate the group `T`, an odd number
  `x ≥ 3` of layers where the steep steps alone make at most `3 x - 2` tours, and a subgroup of
  index 2 that holds `s` and none of the six, give four Hamilton cycles.
* `SettlesOddLayer T`: the same for every shift.
* `SettlesOddLayer.of_addEquiv`: only the group up to isomorphism matters.
* `settlesOddLayer_of`: a list of certificates settles `T` if an automorphism takes each such choice
  of steps and shift to one of them. The kernel checks this (`coveredOddLayer`). It finds the
  shifts that need a certificate by removing from all places the sums of an odd number of steps
  (`odds`): no subgroup of index 2 holds one of those and none of the steps.
* `settlesOddLayer_of_few`, `settlesOddLayer_of_odd_card`: nothing to show with fewer than six
  elements that are not their own opposite, or with an odd number of places.

The lists for the groups that are not cyclic are in `OddLayersPair2x8.lean` and the files beside
it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- Six steps, none its own opposite, that generate the layer, the shift `s`, an odd number
`x ≥ 3` of layers where the steep steps alone make at most `3 x - 2` tours, and a subgroup of
index 2 that holds `s` and none of the six. -/
def SettlesOddShift {T : Type*} [AddCommGroup T] (s : T) : Prop :=
  ∀ (L : Finset T) (x : ℕ) (K : AddSubgroup T), L.card = 6 → (∀ t ∈ L, -t ∈ L) →
    (∀ t ∈ L, t + t ≠ 0) → AddSubgroup.closure (L : Set T) = ⊤ → 3 ≤ x → Odd x →
    (AddSubgroup.zmultiples s).index ≤ 3 * x - 2 → K.index = 2 → s ∈ K → (∀ t ∈ L, t ∉ K) →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph (L : Set T)) x ⊔ steep (Equiv.addRight s) x) 4

/-- The same for any shift. -/
def SettlesOddLayer (T : Type*) [AddCommGroup T] : Prop := ∀ s : T, SettlesOddShift s

theorem SettlesOddShift.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T']
    (f : T ≃+ T') {s : T} (h : SettlesOddShift (f s)) : SettlesOddShift s := by
  intro L x K six neg own gen hx ox few K2 sK out
  obtain ⟨index, L', six', neg', own', gen', mem, done⟩ :=
    exists_steps_of_addEquiv f s six neg own gen
  refine done x (h L' x (K.comap f.symm.toAddMonoidHom) six' neg' own' gen' hx ox
    (index.trans_le few) ?_ ?_ fun t ht ht' => ?_)
  · rw [AddSubgroup.index_comap_of_surjective _ f.symm.surjective, K2]
  · change f.symm (f s) ∈ K
    rwa [f.symm_apply_apply]
  · obtain ⟨t, rfl⟩ := f.surjective t
    have : f.symm (f t) ∈ K := ht'
    rw [f.symm_apply_apply] at this
    exact out t ((mem t).1 ht) this

theorem SettlesOddLayer.of_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T']
    (f : T ≃+ T') (h : SettlesOddLayer T') : SettlesOddLayer T := fun s => (h (f s)).of_addEquiv f

/-- With fewer than six elements that are not their own opposite, there is nothing to show. -/
theorem settlesOddLayer_of_few {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (h : (Finset.univ.filter fun t : T => t + t ≠ 0).card < 6) : SettlesOddLayer T := by
  intro s L x K six _ own
  have : L.card ≤ (Finset.univ.filter fun t : T => t + t ≠ 0).card :=
    Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ t, own t ht⟩
  omega

/-- A group with an odd number of places has no subgroup of index 2. -/
theorem settlesOddLayer_of_odd_card {T : Type*} [AddCommGroup T] (h : Odd (Nat.card T)) :
    SettlesOddLayer T := by
  intro s L x K _ _ _ _ _ _ _ K2
  have := K.index_dvd_card
  rw [K2] at this
  exact absurd (Nat.odd_iff.1 h) (by omega)

/-! ### The table -/

/-- The list without its repetitions. -/
def thin (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => bif acc.contains x then acc else x :: acc) []

theorem mem_thin {l : List ℕ} {x : ℕ} (h : x ∈ thin l) : x ∈ l := by
  have key : ∀ (l acc : List ℕ),
      x ∈ l.foldl (fun acc x => bif acc.contains x then acc else x :: acc) acc →
        x ∈ acc ∨ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun acc h => Or.inl h
    | cons a l ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | h
      · cases e : acc.contains a
        · rw [e, Bool.cond_false] at h
          rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · rw [e, Bool.cond_true] at h
          exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact (key l [] h).resolve_left List.not_mem_nil

/-- The sums of an odd number of the steps `p`, `q` and `r`: `p`, and then `2 p`, `p + q` and
`p + r` any number of times. -/
def odds (add : ℕ → ℕ → ℕ) (N p q r : ℕ) : List ℕ :=
  (thin ((List.iterate (add (add p p)) p N).flatMap fun x =>
    List.iterate (add (add p q)) x N)).flatMap fun y => List.iterate (add (add p r)) y N

theorem forall_mem_iterate {P : ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ y, P y → P (f y)) :
    ∀ (n a : ℕ), P a → ∀ y ∈ List.iterate f a n, P y
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | n + 1, a, ha, y, h => by
    rw [List.iterate, List.mem_cons] at h
    rcases h with rfl | h
    · exact ha
    · exact forall_mem_iterate hf n (f a) (hf a ha) y h

theorem mem_foldl_erase {x : ℕ} : ∀ (O l : List ℕ), x ∈ l → x ∉ O → x ∈ O.foldl List.erase l
  | [], _, h, _ => h
  | a :: O, l, h, hO => by
    rw [List.foldl_cons]
    have ne : x ≠ a := fun e => hO (by rw [e]; exact List.mem_cons_self)
    exact mem_foldl_erase O _ ((List.mem_erase_of_ne ne).2 h)
      fun h' => hO (List.mem_cons_of_mem _ h')

/-- The certificate, with the edge of its last exchange, serves the steps `S` and the shift `s`,
for all odd numbers of layers that are large enough. -/
def servesOdd (N : ℕ) (add : ℕ → ℕ → ℕ) (S : List ℕ) (s : ℕ) (K : Stock 3 × (ℕ × ℕ)) : Bool :=
  Nat.beq K.1.s s && Nat.beq (K.1.base.length % 2) 0 && Nat.beq K.1.N N &&
    (S.all fun p => K.1.steps.any fun q => like add p q) &&
    (K.1.steps.all fun q => S.any fun p => like add p q) &&
    (Nat.ble K.1.base.length 2 || (List.range N).any fun o => Nat.beq (times add s (o + 1)) 0 &&
      Nat.blt (3 * K.1.base.length * (o + 1)) (N + 5 * (o + 1)))

/-- An automorphism of the list `A` takes every choice of steps and of a shift that is not a sum of
an odd number of the steps to a certificate of the list `G`, unless the three steps are in one of
the subgroups `B`. -/
def coveredOddLayer (N : ℕ) (add : ℕ → ℕ → ℕ) (A B : List (List ℕ))
    (G : List (Stock 3 × (ℕ × ℕ))) : Bool :=
  (List.range N).all fun r => !low add r || (List.range r).all fun q => !low add q ||
    (List.range q).all fun p => !low add p ||
      (B.any fun S => S.contains p && S.contains q && S.contains r) ||
      ((odds add N p q r).foldl List.erase (List.range N)).all fun s => A.any fun f =>
        G.any (servesOdd N add [f.getD p 0, f.getD q 0, f.getD r 0] (f.getD s 0))

section

variable {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T}

/-- A subgroup of index 2 that holds none of the steps holds no sum of an odd number of them. -/
theorem odds_notMem (hc : Coding T N add c) {K : AddSubgroup T} (K2 : K.index = 2) {p q r : ℕ}
    (hp : c p ∉ K) (hq : c q ∉ K) (hr : c r ∉ K) : ∀ o ∈ odds add N p q r, c o ∉ K := by
  have two : ∀ {a b : ℕ}, c a ∉ K → c b ∉ K → ∀ y, c y ∉ K → c (add (add a b) y) ∉ K := by
    intro a b ha hb y hy
    rw [hc.map_add, hc.map_add, AddSubgroup.add_mem_iff_of_index_two K2]
    have := (AddSubgroup.add_mem_iff_of_index_two K2 (a := c a) (b := c b)).2
      ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    exact fun h => hy (h.1 this)
  intro o ho
  obtain ⟨y, hy, ho⟩ := List.mem_flatMap.1 ho
  obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 (mem_thin hy)
  have h1 := forall_mem_iterate (P := fun y => c y ∉ K) (two hp hp) N p hp z hz
  have h2 := forall_mem_iterate (P := fun y => c y ∉ K) (two hp hq) N z h1 y hy
  exact forall_mem_iterate (P := fun y => c y ∉ K) (two hp hr) N y h2 o ho

/-- **A list of certificates settles the layers `T`** in the case that parity left out, if the
kernel finds, for each choice of steps and shift, an automorphism of the list that takes it to a
certificate. -/
theorem settlesOddLayer_of (hc : Coding T N add c) (c0 : c 0 = 0) {A B : List (List ℕ)}
    {G : List (Stock 3 × (ℕ × ℕ))} (hA : A.all (isAutIn N add) = true)
    (hB : B.all (isPartIn N add) = true)
    (hG : ∀ K ∈ G, K.1.OpenIn add ∧ K.1.wrapOk add K.2 = true)
    (h : coveredOddLayer N add A B G = true) : SettlesOddLayer T := by
  classical
  intro s D x Kp six neg own gen hx ox few K2 sK out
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
  have notK : ∀ u ∈ ({c p, c q, c r} : Set T), u ∉ Kp := fun u hu => out u ((steps u).2 (Or.inl hu))
  have h := List.all_eq_true.1 h s (mem_foldl_erase _ _ (List.mem_range.2 hs) fun o =>
    odds_notMem hc K2 (notK _ (by simp)) (notK _ (by simp)) (notK _ (by simp)) s o sK)
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  obtain ⟨K, hK, h⟩ := List.any_eq_true.1 h
  simp only [servesOdd, Bool.and_eq_true, nat_beq, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, Nat.ble_eq, like, List.mem_range, Nat.blt] at h
  obtain ⟨⟨⟨⟨⟨e1, ev⟩, rfl⟩, d1⟩, d2⟩, hlen⟩ := h
  obtain ⟨φ, hφ⟩ := exists_autIn hc (List.all_eq_true.1 hA f hf)
  obtain ⟨ok, wrap⟩ := hG K hK
  have ox := Nat.odd_iff.1 ox
  have len : K.1.base.length + 1 ≤ x := by
    rcases hlen with h | ⟨o, -, h1, h2⟩
    · omega
    · have o1 : addOrderOf (c s) ≤ o + 1 := by
        refine addOrderOf_le_of_nsmul_eq_zero (by omega) (φ.injective ?_)
        rw [map_nsmul, hφ s hs, ← hc.times c0, h1, c0, map_zero]
      have o2 := (AddSubgroup.zmultiples (c s)).index_mul_card
      rw [Nat.card_zmultiples, hc.card] at o2
      by_contra lt
      have h3 : (AddSubgroup.zmultiples (c s)).index + 5 ≤ 3 * K.1.base.length := by omega
      have h4 := Nat.mul_le_mul_left (AddSubgroup.zmultiples (c s)).index o1
      have h5 := Nat.mul_le_mul_right (o + 1) h3
      rw [Nat.add_mul] at h5
      omega
  obtain ⟨j, rfl⟩ : ∃ j, x = K.1.base.length + 2 * j + 1 :=
    ⟨(x - (K.1.base.length + 1)) / 2, by omega⟩
  have cs : c K.1.s = φ (c s) := by rw [hφ s hs, e1]
  have same : ∀ {a b}, a = b ∨ add a b = 0 → c a = c b ∨ -c a = c b := fun {a b} e =>
    e.imp (fun e => by rw [e]) fun e => by
      rw [neg_eq_iff_add_eq_zero, ← hc.map_add, e, c0]
  have three : ∀ u ∈ [f.getD p 0, f.getD q 0, f.getD r 0], φ.symm (c u) ∈ D := by
    have : ∀ v < K.1.N, c v ∈ ({c p, c q, c r} : Set T) → φ.symm (c (f.getD v 0)) ∈ D :=
      fun v hv h => by rw [← hφ v hv, φ.symm_apply_apply]; exact (steps _).2 (Or.inl h)
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    exacts [this p hp (by simp), this q hq (by simp), this r hr (by simp)]
  have into : ∀ w, (∃ d ∈ K.1.steps, w = c d) → φ.symm w ∈ D := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, h1⟩ := d2 v hv
    rcases same h1 with h3 | h3 <;> rw [← h3]
    · exact three u hu
    · rw [map_neg]; exact neg _ (three u hu)
  have onto : ∀ t ∈ D, (∃ d ∈ K.1.steps, φ t = c d) ∨ ∃ d ∈ K.1.steps, -φ t = c d := by
    have one : ∀ u ∈ [f.getD p 0, f.getD q 0, f.getD r 0],
        (∃ d ∈ K.1.steps, c u = c d) ∨ ∃ d ∈ K.1.steps, -c u = c d := fun u hu => by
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
  obtain ⟨ψ⟩ := exists_iso_addEquiv_set (x := K.1.base.length + 2 * j + 1) φ (S := (D : Set T))
    (S' := {t | ∃ d ∈ K.1.steps, t = c d}) (s := c s) (s' := c K.1.s) (fun d => by
      refine ⟨fun h => h.imp (fun h => ?_) fun h => ?_, fun h => ?_⟩
      · simpa using into _ h
      · simpa using into _ h
      · rcases h with h | h
        · exact onto d h
        · have := onto _ h
          rw [map_neg, neg_neg] at this
          exact this.symm) cs.symm
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2
    (ok.isHamiltonDecomposableInto_wrap hc j ev wrap)

end

end LayerStages
