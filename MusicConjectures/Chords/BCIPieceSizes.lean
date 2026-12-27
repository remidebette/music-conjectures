module

public import MusicConjectures.Chords.BCINumbers
public import MusicConjectures.Chords.BCITypedChords

/-!
# Webs with a group that is 2-transitive on small parts: the sizes of the pieces

Let `n = N q` with `N` prime to `q`, and `A` a chord on `n` notes. A group of symmetries of its web
keeps the `N` classes of notes modulo `N`, of `q` notes each, and carries two different classes to
any two different classes. The *pieces* of `A` are its parts in the classes (`pieceCard`).

* `card_level_le_or_le`: the classes with a given number of notes of `A` are a difference set of
  `ZMod N`. If there are only trivial ones, and `q + 2 < N`, all the classes but at most one have
  the same number of notes (`exists_pieceCard_eq`).
* `affineEquiv_of_pieceCard_eq_zero`, `affineEquiv_of_pieceCard_eq`: if this number is 0 or `q`,
  `q` a prime, two chords with isomorphic webs are affine images of each other. This is the result
  for a prime number of notes (L. Babai, Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336).
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

variable {n N q : ℕ} [NeZero n] {π : ZMod n →+* ZMod N} {A B : Finset (ZMod n)}

/-! ### The levels -/

section Levels

variable {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-- The notes of some classes modulo `N`: each interval occurs `q` times as often as its class. -/
theorem diffCount_preimage [NeZero N] (hn : n = N * q) (T : Finset (ZMod N)) (d : ZMod n) :
    diffCount ({z | π z ∈ T} : Finset (ZMod n)) d = q * diffCount T (π d) := by
  have h1 := card_blocks ({z | π z ∈ T} : Finset (ZMod n)) 0 d
  have h2 := card_blocks T 0 (π d)
  rw [sub_zero] at h1 h2
  rw [← h1, ← h2, card_eq_sum_card_fiberwise (f := π)
    (t := univ.filter fun z => z - 0 ∈ T ∧ z - π d ∈ T) fun z hz => by simpa using hz,
    sum_const_nat (m := q), mul_comm]
  intro r hr
  rw [← card_class (π := π) hn r, filter_filter]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, sub_zero, map_sub, and_iff_right_iff_imp] at hr ⊢
  rintro rfl
  exact hr

/-- **The classes with a given number of notes** are a difference set. -/
theorem card_level_le_or_le [NeZero N] (hn : n = N * q) (hq : 0 < q) (hN : 1 < N)
    (hD : OnlyTrivialDifferenceSets N) (hG : G ≤ webGroup (A : Set (ZMod n)))
    (hcls : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ x y x' y', π x ≠ π y → π x' ≠ π y' →
      ∃ g ∈ G, π (g.1 x) = π x' ∧ π (g.1 y) = π y') (s : ℕ) :
    #{r | pieceCard π A r = s} ≤ 1 ∨ N - 1 ≤ #{r | pieceCard π A r = s} := by
  classical
  have : Fact (1 < N) := ⟨hN⟩
  set T : Finset (ZMod N) := {r | pieceCard π A r = s} with hT
  refine hD T _ (diffCount T 1) ⟨ZMod.card N, rfl, fun d hd => ?_⟩
  obtain ⟨d, rfl⟩ := ZMod.ringHom_surjective π d
  obtain ⟨g, hg, h0, h1⟩ := h2 0 d 0 1 (by rw [map_zero]; exact hd.symm) (by simp)
  have hw : WebIso (({z | π z ∈ T} : Finset (ZMod n)) : Set (ZMod n))
      ({z | π z ∈ T} : Finset (ZMod n)) g.1 g.2 := fun y z => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hT, mem_filter, map_sub]
    rw [pieceCard_eq_of_webIso (hG hg) (hcls g hg)]
  have h3 := WebIso.diffCount_eq hw 0 d
  rw [diffCount_preimage hn, diffCount_preimage hn, map_sub, map_sub, h0, h1, map_zero, map_one,
    sub_zero, sub_zero] at h3
  exact Nat.eq_of_mul_eq_mul_left hq h3

theorem pieceCard_le_card [NeZero N] (hn : n = N * q) (r : ZMod N) : pieceCard π A r ≤ q := by
  rw [← card_class (π := π) hn r, pieceCard, ← filter_filter]
  exact card_filter_le _ _

/-- **All the pieces but at most one have the same size.** -/
theorem exists_pieceCard_eq [NeZero N] (hn : n = N * q) (hq : 0 < q) (hN : q + 2 < N)
    (hD : OnlyTrivialDifferenceSets N) (hG : G ≤ webGroup (A : Set (ZMod n)))
    (hcls : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ x y x' y', π x ≠ π y → π x' ≠ π y' →
      ∃ g ∈ G, π (g.1 x) = π x' ∧ π (g.1 y) = π y') :
    ∃ s ≤ q, ∃ r₀, ∀ r, r ≠ r₀ → pieceCard π A r = s := by
  classical
  have hsum : ∑ s ∈ range (q + 1), #{r | pieceCard π A r = s} = N := by
    rw [← card_eq_sum_card_fiberwise (s := univ) (f := pieceCard π A) (t := range (q + 1))
      fun r _ => by simpa [Nat.lt_succ_iff] using pieceCard_le_card hn r, card_univ, ZMod.card]
  obtain ⟨s, hs, hsN⟩ : ∃ s ∈ range (q + 1), N - 1 ≤ #{r | pieceCard π A r = s} := by
    by_contra! hcon
    have h1 : ∑ s ∈ range (q + 1), #{r | pieceCard π A r = s} ≤ ∑ s ∈ range (q + 1), 1 :=
      sum_le_sum fun s hs => (card_level_le_or_le hn hq (by omega) hD hG hcls h2 s).resolve_right
        (hcon s hs).not_ge
    rw [hsum, sum_const, card_range, smul_eq_mul] at h1
    omega
  refine ⟨s, by simpa [Nat.lt_succ_iff] using hs, ?_⟩
  have h1 : #{r | ¬ pieceCard π A r = s} ≤ 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod N)))
      (fun r => pieceCard π A r = s)
    rw [card_univ, ZMod.card] at this
    omega
  by_cases h3 : ∃ r, ¬ pieceCard π A r = s
  · obtain ⟨r₀, h4⟩ := h3
    refine ⟨r₀, fun r hne => by_contra fun h5 => hne ?_⟩
    exact card_le_one.1 h1 r (by simpa using h5) r₀ (by simpa using h4)
  · push Not at h3
    exact ⟨0, fun r _ => h3 r⟩

end Levels

/-! ### One piece only -/

/-- The coordinates modulo `N` and `q`. -/
noncomputable def coords (hn : n = N * q) (hNq : N.Coprime q) : ZMod n ≃+* ZMod N × ZMod q :=
  (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hNq)

omit [NeZero n] in
theorem coords_fst (hn : n = N * q) (hNq : N.Coprime q) (π : ZMod n →+* ZMod N) (x : ZMod n) :
    (coords hn hNq x).1 = π x :=
  DFunLike.congr_fun (Subsingleton.elim ((RingHom.fst _ _).comp (coords hn hNq).toRingHom) π) x

omit [NeZero n] in
theorem coords_snd (hn : n = N * q) (hNq : N.Coprime q) (ρ : ZMod n →+* ZMod q) (x : ZMod n) :
    (coords hn hNq x).2 = ρ x :=
  DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd _ _).comp (coords hn hNq).toRingHom) ρ) x

omit [NeZero n] in
/-- A note is known by its classes modulo `N` and `q`. -/
theorem eq_of_coords (hn : n = N * q) (hNq : N.Coprime q) {π : ZMod n →+* ZMod N}
    {ρ : ZMod n →+* ZMod q} {x y : ZMod n} (h1 : π x = π y) (h2 : ρ x = ρ y) : x = y := by
  apply (coords hn hNq).injective
  ext1
  · rw [coords_fst hn hNq π, coords_fst hn hNq π, h1]
  · rw [coords_snd hn hNq ρ, coords_snd hn hNq ρ, h2]

omit [NeZero n] in
/-- The note with given classes modulo `N` and `q`. -/
theorem exists_coords (hn : n = N * q) (hNq : N.Coprime q) (π : ZMod n →+* ZMod N)
    (ρ : ZMod n →+* ZMod q) (r : ZMod N) (t : ZMod q) : ∃ x, π x = r ∧ ρ x = t :=
  ⟨(coords hn hNq).symm (r, t), by rw [← coords_fst hn hNq π, RingEquiv.apply_symm_apply],
    by rw [← coords_snd hn hNq ρ, RingEquiv.apply_symm_apply]⟩

theorem pieceCard_eq_zero_iff {r : ZMod N} : pieceCard π A r = 0 ↔ ∀ x ∈ A, π x ≠ r := by
  rw [pieceCard, card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h x hx hr => h (mem_univ x) ⟨hr, hx⟩, fun h x _ hx => h x hx.2 hx.1⟩

/-- **A chord in one class modulo `N`, of a prime number `q` of notes.** -/
theorem affineEquiv_of_pieceCard_eq_zero [NeZero N] (hn : n = N * q) (hNq : N.Coprime q)
    (hq : q.Prime) (hA : chordPer (A : Set (ZMod n)) = ⊥) {a b : Equiv.Perm (ZMod n)}
    (hab : WebIso (A : Set (ZMod n)) B a b) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    {r₀ : ZMod N} (h0 : ∀ r, r ≠ r₀ → pieceCard π A r = 0) : AffineEquiv A B := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hqn : q ∣ n := ⟨N, by rw [hn, mul_comm]⟩
  let ρ : ZMod n →+* ZMod q := ZMod.castHom hqn _
  have hA0 : ∀ x ∈ A, π x = r₀ := fun x hx => by_contra fun h =>
    pieceCard_eq_zero_iff.1 (h0 _ h) x hx rfl
  obtain ⟨v, hv⟩ := ZMod.ringHom_surjective π r₀
  -- the class of 0
  choose e he1 he2 using fun t => exists_coords hn hNq π ρ 0 t
  have hee : ∀ {x t}, π x = 0 → ρ x = t → x = e t := fun h1 h2 =>
    eq_of_coords hn hNq (π := π) (ρ := ρ) (h1.trans (he1 _).symm) (h2.trans (he2 _).symm)
  have headd : ∀ s t, e (s + t) = e s + e t := fun s t =>
    (hee (by rw [map_add, he1, he1, add_zero]) (by rw [map_add, he2, he2])).symm
  have hesub : ∀ s t, e (s - t) = e s - e t := fun s t =>
    (hee (by rw [map_sub, he1, he1, sub_zero]) (by rw [map_sub, he2, he2])).symm
  have he0 : e 0 = 0 := (hee (map_zero π) (map_zero ρ)).symm
  have heinj : Function.Injective e := fun s t h => by rw [← he2 s, h, he2]
  -- the chord `B`
  set w := b v - a 0 with hw
  have hB0 : ∀ x ∈ B, π x = π w := fun x hx => by
    have h1 := (hab (a.symm (b v - x)) v).2 (by simpa using hx)
    have h2 := hA0 _ h1
    rw [map_sub, hv, sub_eq_self, ← map_zero π, ha, Equiv.apply_symm_apply, map_sub] at h2
    rw [hw, map_sub, ← h2, sub_sub_cancel]
  have hbcls : ∀ t, π (b (e t + v)) = π (b v) := fun t => by
    -- a note of the line of `v`, then one of the line of `e t + v`
    by_cases hne : ∃ x, x ∈ A
    · obtain ⟨x, hx⟩ := hne
      have key : ∀ z, π (b z) = π w + π (a (z - x)) := fun z => by
        have := hB0 _ ((hab (z - x) z).1 (by simpa using hx))
        rw [map_sub] at this
        rw [← this, sub_add_cancel]
      rw [key, key v, (ha (e t + v - x) (v - x)).1 (by simp [he1])]
    · push Not at hne
      have h1 : (1 : ZMod n) ∈ chordPer (A : Set (ZMod n)) := fun x =>
        iff_of_false (hne _) (hne _)
      rw [hA, AddSubgroup.mem_bot] at h1
      have h3 := congrArg ρ h1
      rw [map_one, map_zero] at h3
      exact absurd h3 one_ne_zero
  have hαb : Function.Bijective fun t => ρ (a (e t) - a 0) := by
    refine Finite.injective_iff_bijective.1 fun s t h => heinj (a.injective ?_)
    refine eq_of_coords hn hNq (π := π) (ρ := ρ) ((ha _ _).1 (by rw [he1, he1])) ?_
    simpa using h
  have hβb : Function.Bijective fun t => ρ (b (e t + v) - b v) := by
    refine Finite.injective_iff_bijective.1 fun s t h =>
      heinj (add_right_cancel (b.injective (a₁ := e s + v) (a₂ := e t + v) ?_))
    refine eq_of_coords hn hNq (π := π) (ρ := ρ) ((hbcls s).trans (hbcls t).symm) ?_
    simpa using h
  let α := Equiv.ofBijective _ hαb
  let β := Equiv.ofBijective _ hβb
  have hα : ∀ t, a (e t) = a 0 + e (α t) := fun t => by
    rw [← sub_eq_iff_eq_add']
    exact hee (by rw [map_sub, (ha (e t) 0).1 (by rw [he1, map_zero]), sub_self]) rfl
  have hβ : ∀ t, b (e t + v) = b v + e (β t) := fun t => by
    rw [← sub_eq_iff_eq_add']
    exact hee (by rw [map_sub, hbcls, sub_self]) rfl
  obtain ⟨t, s, ht, h1⟩ := exists_affine_of_coloured hq (τ := fun t => e t + v ∈ A)
    (τ' := fun t => e t + w ∈ B) (α := α) (β := β) (fun p hp => by
      have h2 : e p ∈ chordPer (A : Set (ZMod n)) := fun x => by
        by_cases hx : π x = r₀
        · have h3 := hp (ρ (x - v))
          rw [headd, ← hee (x := x - v) (by rw [map_sub, hx, hv, sub_self]) rfl] at h3
          rw [sub_add_cancel, show x - v + e p + v = x + e p by ring] at h3
          exact (Eq.to_iff h3).symm
        · exact iff_of_false (fun h => hx (hA0 _ h)) fun h => hx (by
            have := hA0 _ h
            rwa [map_add, he1, add_zero] at this)
      rw [hA, AddSubgroup.mem_bot, ← he0] at h2
      exact heinj h2) (fun y z => by
      have h3 := hab (e y) (e z + v)
      rw [hα, hβ] at h3
      refine propext ?_
      rw [hesub, hesub, hw]
      refine Iff.trans ?_ (h3.symm.trans ?_)
      · refine iff_of_eq ?_
        simp only [mem_coe]
        congr 1; ring
      · refine iff_of_eq ?_
        simp only [mem_coe]
        congr 1; ring)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hqn (Units.mk0 t ht)
  have hut : ρ u = t := congrArg Units.val hu
  refine affineEquiv_iff.2 ⟨u, e s + w - u * v, u.isUnit, fun x => ?_⟩
  by_cases hx : π x = r₀
  · have h3 := Eq.to_iff (h1 (ρ (x - v)))
    rw [← hee (x := x - v) (by rw [map_sub, hx, hv, sub_self]) rfl, sub_add_cancel] at h3
    rw [← h3, headd, ← hee (x := u * (x - v)) (by
      rw [map_mul, map_sub, hx, hv, sub_self, mul_zero]) (by rw [map_mul, hut])]
    refine iff_of_eq ?_
    congr 1; ring
  · refine iff_of_false (fun h => hx (hA0 _ h)) fun h => hx ?_
    have h3 := hB0 _ h
    rw [map_add, map_sub, map_add, he1, map_mul, map_mul, hv, zero_add] at h3
    have h4 : π u * (π x - r₀) = 0 := by linear_combination h3
    exact sub_eq_zero.1 (((u.isUnit.map π).mul_right_eq_zero).1 h4)

/-- **All the classes modulo `N` but one are full.** -/
theorem affineEquiv_of_pieceCard_eq [NeZero N] (hn : n = N * q) (hNq : N.Coprime q)
    (hq : q.Prime) (hA : chordPer (A : Set (ZMod n)) = ⊥) {a b : Equiv.Perm (ZMod n)}
    (hab : WebIso (A : Set (ZMod n)) B a b) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    {r₀ : ZMod N} (h0 : ∀ r, r ≠ r₀ → pieceCard π A r = q) : AffineEquiv A B := by
  classical
  have h1 := (affineEquiv_of_pieceCard_eq_zero (A := Aᶜ) (B := Bᶜ) hn hNq hq (by
      rw [← hA]
      ext v
      refine forall_congr' fun x => ?_
      simp [not_iff_not]) (fun y z => by simpa using not_congr (hab y z)) ha (r₀ := r₀)
    fun r hr => ?_).compl
  · rwa [compl_compl, compl_compl] at h1
  · have h2 : pieceCard π A r + pieceCard π Aᶜ r = q := by
      rw [← card_class (π := π) hn r, pieceCard, pieceCard, ← filter_filter, ← filter_filter]
      simp only [mem_compl]
      exact card_filter_add_card_filter_not _
    have := h0 r hr
    omega

end OrbitCover.Squarefree
