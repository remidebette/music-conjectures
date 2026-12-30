module

public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.LayerTable

/-!
# Small layers that are not cyclic

`LayerTable.lean` settles the layers of a note clock from a list of certificates. Here the layer
is a product `ZMod k × ZMod M`, with the place `(i, j)` written as the number `i M + j`
(`coding_pair`).

* `exists_iso_addEquiv`: an automorphism of the layer renames the notes.
* `SettlesPair k M`: any two steps that generate the layer, any shift `s` with `2 s ≠ 0`, and any
  number `x ≥ 3` of layers give three Hamilton cycles.
* `settlesPair_of`: a list of certificates settles the layer if an automorphism takes each choice of
  steps and shift to one of them. The kernel checks this (`coveredPair`).

`SmallLayersPair.lean` has the lists.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers ColourSwitch

/-! ### The numbers of the places -/

/-- **The places of a product**: the number `u N' + v` for the pair of the places `u` and `v`. -/
theorem Coding.prod {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] {N N' : ℕ}
    {add add' : ℕ → ℕ → ℕ} {c : ℕ → T} {c' : ℕ → T'} (h : Coding T N add c)
    (h' : Coding T' N' add' c') :
    Coding (T × T') (N * N') (fun a b => add (a / N') (b / N') * N' + add' (a % N') (b % N'))
      fun a => (c (a / N'), c' (a % N')) := by
  obtain ⟨z, hz, -⟩ := h'.surj 0
  have hN : 0 < N' := by omega
  have low : ∀ u v, v < N' → (u * N' + v) / N' = u ∧ (u * N' + v) % N' = v := fun u v hv => by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hv, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have lt : ∀ u v, u < N → v < N' → u * N' + v < N * N' := fun u v hu hv => by
    calc u * N' + v < u * N' + N' := by omega
      _ = (u + 1) * N' := by ring
      _ ≤ N * N' := Nat.mul_le_mul_right N' hu
  constructor
  · exact fun a b => lt _ _ (h.lt _ _) (h'.lt _ _)
  · intro a b
    obtain ⟨h1, h2⟩ := low (add (a / N') (b / N')) _ (h'.lt (a % N') (b % N'))
    simp only [h1, h2, Prod.mk_add_mk, h.map_add, h'.map_add]
  · intro a b ha hb e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    have h1 := h.inj (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ha))
      (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hb)) h1
    have h2 := h'.inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h2
    rw [← Nat.div_add_mod a N', ← Nat.div_add_mod b N', h1, h2]
  · rintro ⟨u, v⟩
    obtain ⟨a, ha, rfl⟩ := h.surj u
    obtain ⟨b, hb, rfl⟩ := h'.surj v
    exact ⟨a * N' + b, lt _ _ ha hb, by rw [(low a b hb).1, (low a b hb).2]⟩

/-- The sum of two places, as numbers. -/
def addPair (k M a b : ℕ) : ℕ := (a / M + b / M) % k * M + (a % M + b % M) % M

/-- The place with this number. -/
def place (k M a : ℕ) : ZMod k × ZMod M := ((a / M : ℕ), (a % M : ℕ))

theorem coding_pair (k M : ℕ) [NeZero k] [NeZero M] :
    Coding (ZMod k × ZMod M) (k * M) (addPair k M) (place k M) :=
  (coding_zmod k).prod (coding_zmod M)

/-! ### Automorphisms -/

/-- **An isomorphism of the layer renames the places**, for any set of steps. -/
theorem exists_iso_addEquiv_set {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] {x : ℕ}
    (f : T ≃+ T') {S : Set T} {S' : Set T'} {s : T} {s' : T'}
    (h : ∀ d, (f d ∈ S' ∨ -f d ∈ S') ↔ (d ∈ S ∨ -d ∈ S)) (hs : f s = s') :
    Nonempty ((flat (circulantGraph S) x ⊔ steep (Equiv.addRight s) x) ≃g
      (flat (circulantGraph S') x ⊔ steep (Equiv.addRight s') x)) := by
  have cancel : ∀ {a b : T}, f a = f b ↔ a = b := f.injective.eq_iff
  refine ⟨⟨(Equiv.refl (Fin x)).prodCongr f.toEquiv, ?_⟩⟩
  rintro ⟨i, t⟩ ⟨j, t'⟩
  have e : ∀ a b : T, f a = f b + s' ↔ a = b + s := fun a b => by rw [← hs, ← map_add, cancel]
  have c : (circulantGraph S').Adj (f t) (f t') ↔ (circulantGraph S).Adj t t' := by
    have k := h (t - t')
    rw [map_sub, neg_sub, neg_sub] at k
    simp only [circulantGraph, fromRel_adj, ne_eq, cancel, k]
  simp only [sup_adj, flat, steep, fromRel_adj, Up, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Equiv.coe_addRight, ne_eq,
    Prod.mk.injEq, c, cancel, e]

/-- An automorphism of the layer renames the notes, layer by layer. -/
theorem exists_iso_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] {x : ℕ} (f : T ≃+ T')
    {p q s : T} {p' q' s' : T'} (hp : f p = p' ∨ f p = -p') (hq : f q = q' ∨ f q = -q')
    (hs : f s = s') :
    Nonempty ((flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) ≃g
      (flat (circulantGraph {p', q'}) x ⊔ steep (Equiv.addRight s') x)) := by
  have one : ∀ {d e : T} {e' : T'}, f e = e' ∨ f e = -e' →
      ((f d = e' ∨ -f d = e') ↔ (d = e ∨ -d = e)) := by
    rintro d e e' (h | h)
    · rw [← h, ← map_neg, f.injective.eq_iff, f.injective.eq_iff]
    · have h : e' = f (-e) := by rw [map_neg, h, neg_neg]
      rw [h, ← map_neg, f.injective.eq_iff, f.injective.eq_iff, neg_inj, or_comm,
        neg_eq_iff_eq_neg]
  refine exists_iso_addEquiv_set f (fun d => ?_) hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [or_or_or_comm, one hp, one hq, or_or_or_comm]

/-- The list of the images of the places is an automorphism. -/
def isAutIn (N : ℕ) (add : ℕ → ℕ → ℕ) (f : List ℕ) : Bool :=
  (List.range N).all fun a => decide (f.getD a 0 < N) && (List.range N).all fun b =>
    f.getD (add a b) 0 == add (f.getD a 0) (f.getD b 0) &&
      (a == b || f.getD a 0 != f.getD b 0)

theorem exists_autIn {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T}
    (hc : Coding T N add c) {f : List ℕ} (h : isAutIn N add f = true) :
    ∃ φ : T ≃+ T, ∀ a < N, φ (c a) = c (f.getD a 0) := by
  simp only [isAutIn, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  choose idx i1 i2 using hc.surj
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; have := i1 0; omega)
  have i3 : ∀ a < N, idx (c a) = a := fun a ha => hc.inj (i1 _) ha (i2 _)
  let φ : T → T := fun t => c (f.getD (idx t) 0)
  have inj : Function.Injective φ := by
    intro t t' e
    have e := hc.inj (h _ (i1 t)).1 (h _ (i1 t')).1 e
    rcases ((h _ (i1 t)).2 _ (i1 t')).2 with e' | e'
    · rw [← i2 t, e', i2]
    · exact absurd e e'
  have add : ∀ t t', φ (t + t') = φ t + φ t' := by
    intro t t'
    have e : idx (t + t') = add (idx t) (idx t') :=
      hc.inj (i1 _) (hc.lt _ _) (by rw [i2, hc.map_add, i2, i2])
    simp only [φ, e, ((h _ (i1 t)).2 _ (i1 t')).1, hc.map_add]
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' φ add) (Finite.injective_iff_bijective.1 inj),
    fun a ha => ?_⟩
  change c (f.getD (idx (c a)) 0) = _
  rw [i3 a ha]

/-- The same for a product of two note clocks. -/
abbrev isAut (k M : ℕ) (f : List ℕ) : Bool := isAutIn (k * M) (addPair k M) f

/-! ### Subgroups -/

/-- The places of the list are closed under addition, and not all places. -/
def isPartIn (N : ℕ) (add : ℕ → ℕ → ℕ) (S : List ℕ) : Bool :=
  S.contains 0 && (S.all fun a => S.all fun b => S.contains (add a b)) &&
    (S.all fun a => decide (a < N)) && (List.range N).any fun a => !S.contains a

/-- Such a list is a subgroup other than the whole group. -/
theorem exists_partIn {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T}
    (hc : Coding T N add c) (c0 : c 0 = 0) {S : List ℕ} (h : isPartIn N add S = true) :
    ∃ G : AddSubgroup T, G ≠ ⊤ ∧ ∀ a < N, c a ∈ G ↔ a ∈ S := by
  simp only [isPartIn, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h0, hadd⟩, hlt⟩, w, hw, hw'⟩ := h
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; omega)
  have mem_add : ∀ {t t'}, (∃ a ∈ S, c a = t) → (∃ a ∈ S, c a = t') → ∃ a ∈ S, c a = t + t' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, hadd a ha b hb, hc.map_add a b⟩
  let G : AddSubgroup T :=
    { carrier := {t | ∃ a ∈ S, c a = t}
      add_mem' := mem_add
      zero_mem' := ⟨0, h0, c0⟩
      neg_mem' := by
        intro t ht
        have mul : ∀ n : ℕ, ∃ a ∈ S, c a = n • t := by
          intro n
          induction n with
          | zero => simpa using ⟨0, h0, c0⟩
          | succ n ih => rw [succ_nsmul]; exact mem_add ih ht
        have e : -t = (addOrderOf t - 1) • t := by
          rw [neg_eq_iff_add_eq_zero, ← succ_nsmul',
            Nat.sub_add_cancel (addOrderOf_pos t), addOrderOf_nsmul_eq_zero]
        change ∃ a ∈ S, c a = -t
        rw [e]; exact mul _ }
  have mem : ∀ a < N, c a ∈ G ↔ a ∈ S := fun a ha =>
    ⟨fun ⟨b, hb, e⟩ => hc.inj (hlt b hb) ha e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  refine ⟨G, fun top => ?_, mem⟩
  have := List.contains_iff_mem.2 ((mem w hw).1 (top ▸ AddSubgroup.mem_top _))
  rw [hw'] at this
  cases this

/-- The same for a product of two note clocks. -/
abbrev isPart (k M : ℕ) (S : List ℕ) : Bool := isPartIn (k * M) (addPair k M) S

theorem closure_ne_top {k M : ℕ} [NeZero k] [NeZero M] {S : List ℕ} (h : isPart k M S = true)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    AddSubgroup.closure {place k M a, place k M b} ≠ ⊤ := by
  obtain ⟨G, top, mem⟩ := exists_partIn (coding_pair k M) (by simp [place]) h
  have lt : ∀ a ∈ S, a < k * M := fun a ha => by
    simp only [isPart, isPartIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.2 a ha
  refine fun e => top ?_
  rw [eq_top_iff, ← e, AddSubgroup.closure_le]
  rintro t (rfl | rfl)
  exacts [(mem a (lt a ha)).2 ha, (mem b (lt b hb)).2 hb]

/-! ### The table -/

/-- Any two steps that generate the layer, any shift that is not its own opposite, any number of
layers from 3 on. -/
def SettlesPair (k M : ℕ) : Prop :=
  ∀ (p q s : ZMod k × ZMod M) (x : ℕ), 3 ≤ x → Steps p q → AddSubgroup.closure {p, q} = ⊤ →
    s + s ≠ 0 → PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3

/-- The same place, or the opposite one. -/
def samePlace (k M a b : ℕ) : Bool := a == b || addPair k M a b == 0

/-- The certificate serves these steps and this shift, for all numbers of layers from 3 on of the
parity `b`. -/
def servesPair (k M p q s b : ℕ) (K : Cert) : Bool :=
  K.s == s && (K.base.length + 1) % 2 == b && (samePlace k M p K.p && samePlace k M q K.q ||
    samePlace k M p K.q && samePlace k M q K.p) && K.N == k * M && decide (K.base.length ≤ 3)

/-- An automorphism of the list `A` takes every choice to a certificate of the list `L`, unless the
two steps are in one of the subgroups `B`. -/
def coveredPair (k M : ℕ) (A B : List (List ℕ)) (L : List Cert) : Bool :=
  (List.range (k * M)).all fun q => (List.range q).all fun p =>
    addPair k M p p == 0 || addPair k M q q == 0 || addPair k M p q == 0 ||
      (B.any fun S => S.contains p && S.contains q) || (List.range (k * M)).all fun s =>
        addPair k M s s == 0 || (List.range 2).all fun b => A.any fun f =>
          L.any (servesPair k M (f.getD p 0) (f.getD q 0) (f.getD s 0) b)

theorem settlesPair_of {k M : ℕ} [NeZero k] [NeZero M] {A B : List (List ℕ)} {L : List Cert}
    (hA : A.all (isAut k M) = true) (hB : B.all (isPart k M) = true)
    (hL : ∀ K ∈ L, K.OkIn (addPair k M)) (h : coveredPair k M A B L = true) : SettlesPair k M := by
  have hc := coding_pair k M
  have zero : place k M 0 = 0 := by simp [place]
  have hN : 0 < k * M := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne k))
    (Nat.pos_of_ne_zero (NeZero.ne M))
  have add0 : ∀ {a b}, addPair k M a b = 0 → place k M a + place k M b = 0 := fun {a b} e => by
    rw [← hc.map_add, e, zero]
  have same : ∀ {a b}, samePlace k M a b = true →
      place k M a = place k M b ∨ place k M a = -place k M b := fun {a b} e => by
    simp only [samePlace, Bool.or_eq_true, beq_iff_eq] at e
    exact e.imp (fun e => by rw [e]) fun e => eq_neg_of_add_eq_zero_left (add0 e)
  have main : ∀ p < k * M, ∀ q < k * M, ∀ s < k * M, ∀ x, p < q → 3 ≤ x →
      Steps (place k M p) (place k M q) →
      AddSubgroup.closure {place k M p, place k M q} = ⊤ → place k M s + place k M s ≠ 0 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (circulantGraph {place k M p, place k M q}) x ⊔
          steep (Equiv.addRight (place k M s)) x) 3 := by
    intro p hp q hq s hs x hpq hx st cl ns
    have h := List.all_eq_true.1 (List.all_eq_true.1 h q (List.mem_range.2 hq)) p
      (List.mem_range.2 hpq)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have h := h.resolve_left (by
      rintro (((e | e) | e) | e)
      · exact st.left (add0 e)
      · exact st.right (add0 e)
      · exact st.ne_neg (add0 e)
      · obtain ⟨S, hS, e⟩ := List.any_eq_true.1 e
        simp only [Bool.and_eq_true, List.contains_iff_mem] at e
        exact closure_ne_top (List.all_eq_true.1 hB S hS) e.1 e.2 cl)
    have h := List.all_eq_true.1 h s (List.mem_range.2 hs)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have h := List.all_eq_true.1 (h.resolve_left fun e => ns (add0 e)) (x % 2)
      (List.mem_range.2 (Nat.mod_lt _ (by omega)))
    obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
    obtain ⟨K, hK, h⟩ := List.any_eq_true.1 h
    simp only [servesPair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := h
    obtain ⟨φ, hφ⟩ := exists_autIn hc (List.all_eq_true.1 hA f hf)
    have ok := hL K hK
    have l2 := ok.2.1
    have hc' : Coding (ZMod k × ZMod M) K.N (addPair k M) (place k M) := by rw [e4]; exact hc
    obtain ⟨j, rfl⟩ : ∃ j, x = K.base.length + 2 * j + 1 :=
      ⟨(x - (K.base.length + 1)) / 2, by omega⟩
    have done := ok.isHamiltonDecomposableInto hc' j
    rcases e3 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · obtain ⟨ψ⟩ := exists_iso_addEquiv (x := K.base.length + 2 * j + 1) φ
        (by rw [hφ p hp]; exact same d1) (by rw [hφ q hq]; exact same d2)
        (show φ (place k M s) = place k M K.s by rw [hφ s hs, e1])
      exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 done
    · obtain ⟨ψ⟩ := exists_iso_addEquiv (x := K.base.length + 2 * j + 1) φ
        (by rw [hφ p hp]; exact same d1) (by rw [hφ q hq]; exact same d2)
        (show φ (place k M s) = place k M K.s by rw [hφ s hs, e1])
      rw [Set.pair_comm (place k M K.p)] at done
      exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 done
  intro p q s x hx st cl ns
  obtain ⟨p, hp, rfl⟩ := hc.surj p
  obtain ⟨q, hq, rfl⟩ := hc.surj q
  obtain ⟨s, hs, rfl⟩ := hc.surj s
  rcases Nat.lt_trichotomy p q with h | rfl | h
  · exact main p hp q hq s hs x h hx st cl ns
  · exact absurd rfl st.ne
  · rw [Set.pair_comm] at cl ⊢
    exact main q hq p hp s hs x h hx st.symm cl ns

end LayerStages
