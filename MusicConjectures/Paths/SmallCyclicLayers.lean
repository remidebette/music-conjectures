module

public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.LayerTablePair
public import MusicConjectures.Paths.ThreeChords
public import MusicConjectures.Paths.ThreeLayers1
public import MusicConjectures.Paths.ThreeLayers2
public import MusicConjectures.Paths.ThreeLayers3
public import MusicConjectures.Paths.ThreeLayers4
public import MusicConjectures.Paths.ThreeTours

/-!
# Eight neighbours, small cyclic layers in any finite commutative group

`ThreeLayers1.lean` to `ThreeLayers4.lean` settle layers of 7 to 18 places by certificates that the
kernel checks, for the steps of a note clock. The certificates speak of the layer only, so they
serve whenever the layer is cyclic, whatever the group.

**`LayerStages.isHamiltonDecomposableInto_of_small_cyclic_layers`**: a step `a`, and a set of six
steps that generate a cyclic subgroup `H` with 18 elements or fewer, of index `m ≥ 2`. Together they
generate the group. The multiples of `a` have an index of at most `3 m - 2`. Then there are four
Hamilton cycles, unless parity stands in the way: `m` odd, and a subgroup of index 2 that holds `a`
and none of the six.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- The certificates together. -/
theorem settlesThree_le {N : ℕ} (h : 7 ≤ N) (h' : N ≤ 18) : SettlesThree N := by
  interval_cases N
  exacts [settlesThree_7, settlesThree_8, settlesThree_9, settlesThree_10, settlesThree_11,
    settlesThree_12, settlesThree_13, settlesThree_14, settlesThree_15, settlesThree_16,
    settlesThree_17, settlesThree_18]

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

/-- Six steps of a note clock are three numbers below its half, and their opposites. -/
theorem exists_three_steps {N : ℕ} (hN : 0 < N) {L : Finset (ZMod N)} (six : L.card = 6)
    (zero : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 2 * c < N ∧
      ∀ d, d ∈ L ↔ d ∈ ({(a : ZMod N), (b : ZMod N), (c : ZMod N)} : Set (ZMod N)) ∨
        -d ∈ ({(a : ZMod N), (b : ZMod N), (c : ZMod N)} : Set (ZMod N)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have cast : ∀ m n : ℤ, (m : ZMod N) = n ↔ (N : ℤ) ∣ m - n := fun m n => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨a, b, c, ha, hab, hbc, hc, m1, m2, m3⟩ := ThreeChords.exists_steps (s := (1 : ZMod N))
    (h := N) (L := L) (by simpa using cast) (fun t => ⟨t.val, by simp⟩) hN six zero neg
  lift a to ℕ using ha.le
  lift b to ℕ using by omega
  lift c to ℕ using by omega
  simp only [zsmul_eq_mul, mul_one, Int.cast_natCast] at m1 m2 m3
  refine ⟨a, b, c, by omega, by omega, by omega, by omega, ?_⟩
  let I : Finset ℤ := {(a : ℤ), (b : ℤ), (c : ℤ), -(a : ℤ), -(b : ℤ), -(c : ℤ)}
  have mI : ∀ z, z ∈ I ↔ z = a ∨ z = b ∨ z = c ∨ z = -a ∨ z = -b ∨ z = -c := by simp [I]
  have cI : I.card = 6 := by
    simp only [I]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp
  have inj : Set.InjOn (Int.cast : ℤ → ZMod N) I := by
    intro y hy z hz e
    have h1 := (cast y z).1 e
    rw [Finset.mem_coe, mI] at hy hz
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  have eq : I.image (Int.cast : ℤ → ZMod N) = L := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injOn inj, cI, six])
    intro d hd
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd
    rw [mI] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using m1
    · simpa using m2
    · simpa using m3
    · simpa using neg _ m1
    · simpa using neg _ m2
    · simpa using neg _ m3
  intro d
  rw [← eq, Finset.mem_image]
  simp only [mI, Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨z, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro ((rfl | rfl | rfl) | rfl | rfl | rfl)
    exacts [⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨-a, by simp⟩, ⟨-b, by simp⟩, ⟨-c, by simp⟩]

/-- **Eight neighbours, small cyclic layers**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_small_cyclic_layers {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} {L : Finset A} (six : L.card = 6) (zero : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L)
    {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤) [IsAddCyclic H] (hN : Nat.card H ≤ 18)
    (top : H.index ≠ 1) (few : (AddSubgroup.zmultiples a).index ≤ 3 * H.index - 2)
    (par : Odd H.index → ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → ∃ t ∈ L, t ∈ K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 := by
  classical
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => hH ▸ AddSubgroup.subset_closure hx
  have join : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (memH t ht)⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set (fun h => zero (Finset.mem_coe.1 h)) hH hg
    (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  -- the layer as a note clock
  obtain ⟨N, hNe⟩ : ∃ N, N = Nat.card H := ⟨_, rfl⟩
  have N0 : 0 < N := hNe ▸ Nat.card_pos
  have : NeZero N := ⟨N0.ne'⟩
  let f : H ≃+ ZMod N := (hNe ▸ zmodAddCyclicAddEquiv (G := H) inferInstance).symm
  let L' : Finset (ZMod N) := (L.subtype (· ∈ H)).map f.toEquiv.toEmbedding
  have mL : ∀ t : H, f t ∈ L' ↔ (t : A) ∈ L := fun t => by simp [L']
  have six' : L'.card = 6 := by
    rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem memH, six]
  obtain ⟨p, q, r, hp, hpq, hqr, hr, steps⟩ := exists_three_steps N0 six'
    (fun h => zero (by simpa using (mL 0).1 (by simpa using h))) (fun x hx => by
      obtain ⟨t, rfl⟩ := f.surjective x
      rw [← map_neg, mL]
      exact neg _ ((mL t).1 hx))
  obtain ⟨χ⟩ := exists_iso_addEquiv_set (x := H.index) f (S := {t : H | (t : A) ∈ (L : Set A)})
    (S' := {(p : ZMod N), (q : ZMod N), (r : ZMod N)}) (s := s) (s' := ((f s).val : ZMod N))
    (fun d => by
      rw [← steps, mL]
      refine ⟨Or.inl, fun h => h.elim id fun h => ?_⟩
      simpa using neg _ h) (by simp)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff χ).2 ?_
  have g1 : Nat.gcd (f s).val N = (AddSubgroup.zmultiples a).index := by
    rw [← index_zmultiples_index_nsmul join s rfl, ← index_zmultiples_natCast N0,
      ZMod.natCast_zmod_val, ← AddSubgroup.index_map_equiv _ f, AddMonoidHom.map_zmultiples]
    rfl
  have clo : ∀ K : AddSubgroup (ZMod N), (p : ZMod N) ∈ K → (q : ZMod N) ∈ K → (r : ZMod N) ∈ K →
      K = ⊤ := by
    intro K k1 k2 k3
    have h1 : H ≤ (K.comap f.toAddMonoidHom).map H.subtype := by
      nth_rw 1 [← hH]
      rw [AddSubgroup.closure_le]
      intro t ht
      refine ⟨⟨t, memH t ht⟩, ?_, rfl⟩
      have h2 := (steps _).1 ((mL ⟨t, memH t ht⟩).2 ht)
      change f _ ∈ K
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with (h | h | h) | h | h | h
      · rwa [h]
      · rwa [h]
      · rwa [h]
      all_goals rwa [← neg_mem_iff, h]
    rw [eq_top_iff]
    rintro x -
    obtain ⟨t, rfl⟩ := f.surjective x
    obtain ⟨t', h2, h3⟩ := h1 t.2
    obtain rfl : t' = t := Subtype.ext h3
    exact h2
  refine settlesThree_le (by omega) (by omega) p q r _ H.index (by omega) hp hpq hqr hr ?_
    (by omega) ?_
  · -- the three steps generate the note clock
    obtain ⟨g, hge⟩ : ∃ g, g = Nat.gcd (Nat.gcd (Nat.gcd p q) r) N := ⟨_, rfl⟩
    rw [← hge]
    have d1 : g ∣ Nat.gcd (Nat.gcd p q) r := hge ▸ Nat.gcd_dvd_left _ _
    have d2 : g ∣ Nat.gcd p q := d1.trans (Nat.gcd_dvd_left _ _)
    have mem : ∀ {x : ℕ}, g ∣ x → (x : ZMod N) ∈ AddSubgroup.zmultiples (g : ZMod N) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨k, by push_cast; simp [mul_comm]⟩
    have := clo (AddSubgroup.zmultiples (g : ZMod N)) (mem (d2.trans (Nat.gcd_dvd_left _ _)))
      (mem (d2.trans (Nat.gcd_dvd_right _ _))) (mem (d1.trans (Nat.gcd_dvd_right _ _)))
    have h1 := index_zmultiples_natCast (a := g) N0
    rw [this, AddSubgroup.index_top, Nat.gcd_eq_left (hge ▸ Nat.gcd_dvd_right _ _)] at h1
    exact h1.symm
  · -- the subgroup that parity gives
    rintro ⟨eN, op, oq, or, es, ox⟩
    let e : H := f.symm 1
    have fe : ∀ k : ℤ, f (k • e) = k := fun k => by simp [e]
    let K : AddSubgroup A := AddSubgroup.zmultiples ((2 : ℤ) • (e : A)) ⊔ AddSubgroup.zmultiples a
    have aK : a ∈ K := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)
    have eK : (2 : ℤ) • (e : A) ∈ K := AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
    -- the elements of `H` in `K` are even
    have even : ∀ k : ℤ, k • (e : A) ∈ K → Even k := by
      intro k hk
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 hk
      have jH : j • a ∈ H := by
        have : j • a = k • (e : A) - i • ((2 : ℤ) • (e : A)) := eq_sub_of_add_eq' h
        rw [this]
        exact H.sub_mem (H.zsmul_mem e.2 _) (H.zsmul_mem (H.zsmul_mem e.2 _) _)
      obtain ⟨l, rfl⟩ : (H.index : ℤ) ∣ j := by
        have h1 := addOrderOf_eq_card_of_zmultiples_eq_top (zmultiples_mk_eq_top join)
        change _ = H.index at h1
        rw [← h1, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul]
        exact (QuotientAddGroup.eq_zero_iff _).2 jH
      have h2 : (i * 2) • e + l • s = k • e := Subtype.ext (by
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, s]
        rw [← h]
        dsimp only
        rw [mul_zsmul (e : A) i 2, mul_zsmul' a (H.index : ℤ) l, natCast_zsmul])
      have h3 := congrArg f h2
      rw [map_add, fe, fe, map_zsmul, ← ZMod.natCast_zmod_val (f s)] at h3
      have h4 : (((i * 2 + l * (f s).val - k : ℤ)) : ZMod N) = 0 := by
        push_cast
        rw [← h3]
        push_cast
        simp
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
      obtain ⟨u, hu⟩ := eN
      obtain ⟨v, hv⟩ := es
      obtain ⟨w, hw⟩ := h4
      rw [hv, hu] at hw
      push_cast at hw
      exact ⟨i + l * v - u * w, by linarith⟩
    have e1 : (e : A) ∉ K := fun h => by simpa using even 1 (by simpa using h)
    have allH : ∀ t : H, ∃ k : ℤ, t = k • e := fun t => by
      refine ⟨((f t).val : ℤ), f.injective ?_⟩
      rw [fe]; simp
    have K2 : K.index = 2 := by
      have gen : AddSubgroup.zmultiples (e : A) ⊔ K = ⊤ := by
        rw [eq_top_iff, ← join]
        refine sup_le (fun x hx => AddSubgroup.mem_sup_right (AddSubgroup.mem_sup_right hx))
          fun x hx => AddSubgroup.mem_sup_left ?_
        obtain ⟨k, hk⟩ := allH ⟨x, hx⟩
        exact ⟨k, (congrArg Subtype.val hk).symm⟩
      have h1 := addOrderOf_eq_card_of_zmultiples_eq_top (zmultiples_mk_eq_top gen)
      change _ = K.index at h1
      have h2 := addOrderOf_le_of_nsmul_eq_zero (x := QuotientAddGroup.mk (s := K) (e : A))
        two_pos (by
          rw [← QuotientAddGroup.mk_nsmul]
          exact (QuotientAddGroup.eq_zero_iff _).2 (by simpa [two_nsmul, two_zsmul] using eK))
      have h3 : K.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
      have h4 : K.index ≠ 1 := fun h => e1 (AddSubgroup.index_eq_one.1 h ▸ AddSubgroup.mem_top _)
      omega
    obtain ⟨t, tL, tK⟩ := par ox K K2 aK
    -- but the six are odd multiples of `e`
    have odd : ∀ x : ℕ, Odd x → ((⟨t, memH t tL⟩ : H) = (x : ℤ) • e ∨
        (⟨t, memH t tL⟩ : H) = (-x : ℤ) • e) → False := by
      rintro x ox (h | h) <;> have h := congrArg Subtype.val h <;>
        simp only [AddSubgroup.coe_zsmul] at h <;> rw [h] at tK <;> have h := even _ tK
      · exact Nat.not_even_iff_odd.2 ox (by exact_mod_cast h)
      · rw [even_neg] at h
        exact Nat.not_even_iff_odd.2 ox (by exact_mod_cast h)
    have h2 := (steps _).1 ((mL ⟨t, memH t tL⟩).2 tL)
    have eq : ∀ x : ℕ, f ⟨t, memH t tL⟩ = x → (⟨t, memH t tL⟩ : H) = (x : ℤ) • e := fun x h =>
      f.injective (by rw [fe, h]; simp)
    have eq' : ∀ x : ℕ, -f ⟨t, memH t tL⟩ = x → (⟨t, memH t tL⟩ : H) = (-x : ℤ) • e := fun x h =>
      f.injective (by rw [fe]; push_cast; rw [← h, neg_neg])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with (h | h | h) | h | h | h
    exacts [odd p op (.inl (eq p h)), odd q oq (.inl (eq q h)), odd r or (.inl (eq r h)),
      odd p op (.inr (eq' p h)), odd q oq (.inr (eq' q h)), odd r or (.inr (eq' r h))]

end LayerStages
