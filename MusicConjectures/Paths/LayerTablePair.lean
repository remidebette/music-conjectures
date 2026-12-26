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

/-- The sum of two places, as numbers. -/
def addPair (k M a b : ℕ) : ℕ := (a / M + b / M) % k * M + (a % M + b % M) % M

/-- The place with this number. -/
def place (k M a : ℕ) : ZMod k × ZMod M := ((a / M : ℕ), (a % M : ℕ))

theorem coding_pair (k M : ℕ) [NeZero k] [NeZero M] :
    Coding (ZMod k × ZMod M) (k * M) (addPair k M) (place k M) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  have low : ∀ u v, v < M → (u * M + v) / M = u ∧ (u * M + v) % M = v := fun u v hv => by
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hv, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have lt : ∀ u v, u < k → v < M → u * M + v < k * M := fun u v hu hv => by
    calc u * M + v < u * M + M := by omega
      _ = (u + 1) * M := by ring
      _ ≤ k * M := Nat.mul_le_mul_right M hu
  constructor
  · exact fun a b => lt _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hM)
  · intro a b
    obtain ⟨h1, h2⟩ := low ((a / M + b / M) % k) _ (Nat.mod_lt (a % M + b % M) hM)
    simp only [place, addPair, h1, h2, Prod.mk_add_mk, ZMod.natCast_mod, Nat.cast_add]
  · intro a b ha hb h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ k).1 h1
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ M).1 h2
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ha)),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hb))] at h1
    rw [Nat.mod_mod, Nat.mod_mod] at h2
    rw [← Nat.div_add_mod a M, ← Nat.div_add_mod b M, h1, h2]
  · rintro ⟨u, v⟩
    refine ⟨u.val * M + v.val, lt _ _ (ZMod.val_lt u) (ZMod.val_lt v), ?_⟩
    obtain ⟨h1, h2⟩ := low u.val _ (ZMod.val_lt v)
    simp only [place, h1, h2, ZMod.natCast_zmod_val]

/-! ### Automorphisms -/

/-- An automorphism of the layer renames the notes, layer by layer. -/
theorem exists_iso_addEquiv {T T' : Type*} [AddCommGroup T] [AddCommGroup T'] {x : ℕ} (f : T ≃+ T')
    {p q s : T} {p' q' s' : T'} (hp : f p = p' ∨ f p = -p') (hq : f q = q' ∨ f q = -q')
    (hs : f s = s') :
    Nonempty ((flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) ≃g
      (flat (circulantGraph {p', q'}) x ⊔ steep (Equiv.addRight s') x)) := by
  have cancel : ∀ {a b : T}, f a = f b ↔ a = b := f.injective.eq_iff
  have one : ∀ {d e : T} {e' : T'}, f e = e' ∨ f e = -e' →
      ((f d = e' ∨ -f d = e') ↔ (d = e ∨ -d = e)) := by
    rintro d e e' (h | h)
    · rw [← h, ← map_neg, cancel, cancel]
    · have h : e' = f (-e) := by rw [map_neg, h, neg_neg]
      rw [h, ← map_neg, cancel, cancel, neg_inj, or_comm, neg_eq_iff_eq_neg]
  refine ⟨⟨(Equiv.refl (Fin x)).prodCongr f.toEquiv, ?_⟩⟩
  rintro ⟨i, t⟩ ⟨j, t'⟩
  have e : ∀ a b : T, f a = f b + s' ↔ a = b + s := fun a b => by rw [← hs, ← map_add, cancel]
  have c : (circulantGraph {p', q'}).Adj (f t) (f t') ↔ (circulantGraph {p, q}).Adj t t' := by
    have k1 := one (d := t - t') hp
    have k2 := one (d := t - t') hq
    rw [map_sub, neg_sub, neg_sub] at k1 k2
    simp only [circulantGraph, fromRel_adj, ne_eq, cancel, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rw [or_or_or_comm, k1, k2, or_or_or_comm]
  have k : ∀ t, f.toEquiv t = f t := fun _ => rfl
  simp only [sup_adj, flat, steep, fromRel_adj, Up, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, k, Equiv.coe_addRight, ne_eq, Prod.mk.injEq, c, cancel, e]

/-- The list of the images of the places is an automorphism. -/
def isAut (k M : ℕ) (f : List ℕ) : Bool :=
  (List.range (k * M)).all fun a => decide (f.getD a 0 < k * M) && (List.range (k * M)).all fun b =>
    f.getD (addPair k M a b) 0 == addPair k M (f.getD a 0) (f.getD b 0) &&
      (a == b || f.getD a 0 != f.getD b 0)

theorem exists_aut {k M : ℕ} [NeZero k] [NeZero M] {f : List ℕ} (h : isAut k M f = true) :
    ∃ φ : (ZMod k × ZMod M) ≃+ (ZMod k × ZMod M),
      ∀ a < k * M, φ (place k M a) = place k M (f.getD a 0) := by
  have hc := coding_pair k M
  simp only [isAut, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  choose idx i1 i2 using hc.surj
  have i3 : ∀ a < k * M, idx (place k M a) = a := fun a ha => hc.inj (i1 _) ha (i2 _)
  let φ : ZMod k × ZMod M → ZMod k × ZMod M := fun t => place k M (f.getD (idx t) 0)
  have inj : Function.Injective φ := by
    intro t t' e
    have e := hc.inj (h _ (i1 t)).1 (h _ (i1 t')).1 e
    rcases ((h _ (i1 t)).2 _ (i1 t')).2 with e' | e'
    · rw [← i2 t, e', i2]
    · exact absurd e e'
  have add : ∀ t t', φ (t + t') = φ t + φ t' := by
    intro t t'
    have e : idx (t + t') = addPair k M (idx t) (idx t') :=
      hc.inj (i1 _) (hc.lt _ _) (by rw [i2, hc.map_add, i2, i2])
    simp only [φ, e, ((h _ (i1 t)).2 _ (i1 t')).1, hc.map_add]
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' φ add) (Finite.injective_iff_bijective.1 inj),
    fun a ha => ?_⟩
  change place k M (f.getD (idx (place k M a)) 0) = _
  rw [i3 a ha]

/-! ### Subgroups -/

/-- The places of the list are closed under addition, and not all places. -/
def isPart (k M : ℕ) (S : List ℕ) : Bool :=
  S.contains 0 && (S.all fun a => S.all fun b => S.contains (addPair k M a b)) &&
    (S.all fun a => decide (a < k * M)) && (List.range (k * M)).any fun a => !S.contains a

theorem closure_ne_top {k M : ℕ} [NeZero k] [NeZero M] {S : List ℕ} (h : isPart k M S = true)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    AddSubgroup.closure {place k M a, place k M b} ≠ ⊤ := by
  have hc := coding_pair k M
  simp only [isPart, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h0, hadd⟩, hlt⟩, w, hw, hw'⟩ := h
  have mem_add : ∀ {t t'}, (∃ a ∈ S, place k M a = t) → (∃ a ∈ S, place k M a = t') →
      ∃ a ∈ S, place k M a = t + t' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, hadd a ha b hb, hc.map_add a b⟩
  have zero : ∃ a ∈ S, place k M a = 0 := ⟨0, h0, by simp [place]⟩
  let G : AddSubgroup (ZMod k × ZMod M) :=
    { carrier := {t | ∃ a ∈ S, place k M a = t}
      add_mem' := mem_add
      zero_mem' := zero
      neg_mem' := by
        intro t ht
        have mul : ∀ n : ℕ, ∃ a ∈ S, place k M a = n • t := by
          intro n
          induction n with
          | zero => simpa using zero
          | succ n ih => rw [succ_nsmul]; exact mem_add ih ht
        have e : -t = (addOrderOf t - 1) • t := by
          rw [neg_eq_iff_add_eq_zero, ← succ_nsmul',
            Nat.sub_add_cancel (addOrderOf_pos t), addOrderOf_nsmul_eq_zero]
        change ∃ a ∈ S, place k M a = -t
        rw [e]; exact mul _ }
  intro htop
  have h1 : AddSubgroup.closure {place k M a, place k M b} ≤ G := by
    rw [AddSubgroup.closure_le]
    rintro t (rfl | rfl)
    exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
  rw [htop] at h1
  obtain ⟨a', ha', e⟩ := h1 (AddSubgroup.mem_top (place k M w))
  have := hc.inj (hlt a' ha') hw e
  subst this
  have := List.contains_iff_mem.2 ha'
  rw [hw'] at this
  cases this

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
    obtain ⟨φ, hφ⟩ := exists_aut (List.all_eq_true.1 hA f hf)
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
