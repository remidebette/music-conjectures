module

public import MusicConjectures.Chords.BCIMarkedAffine

/-!
# Chords that are full or empty in each class, up to one coset

Let `n = M j`, `M` a prime that does not divide `j`, and `j ≥ 3`. The notes `x` with `M x = 0` have
one member in each class modulo `M`. A chord `A` is *typed* (`IsTyped`) when, up to a translation, the
fact that `x` is in `A` depends only on the class of `x` modulo `M` and on whether `M x = 0`.

`affineEquiv_of_isTyped`: two typed chords without period, with isomorphic webs, are affine images
of each other if the isomorphism carries the classes of notes modulo `M` to such classes.

*Proof.* A class has 0, 1, `j - 1` or `j` notes of `A`, and this number says which notes. The numbers
of common points of the lines with the classes are kept by the isomorphism, so they give two
coloured webs on `ZMod M`, and `exists_affine_of_coloured` applies.
-/

@[expose] public section

open Finset

namespace OrbitCover.Squarefree

variable {n M j : ℕ} [NeZero n] {π : ZMod n →+* ZMod M} {A B : Finset (ZMod n)}

/-- The number of notes of `A` in the class `r`. -/
def pieceCard (π : ZMod n →+* ZMod M) (A : Finset (ZMod n)) (r : ZMod M) : ℕ :=
  #{x | π x = r ∧ x ∈ A}

/-- An isomorphism of webs that keeps the classes of points keeps the numbers of common points of
the lines and the classes. -/
theorem pieceCard_eq_of_webIso {a b : Equiv.Perm (ZMod n)}
    (hab : WebIso (A : Set (ZMod n)) B a b) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    (y z : ZMod n) : pieceCard π B (π (b z) - π (a y)) = pieceCard π A (π z - π y) := by
  have hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ B := hab
  symm
  refine card_bij' (fun u _ => b z - a (z - u)) (fun u _ => z - a.symm (b z - u)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    refine ⟨?_, by rw [← hw, sub_sub_cancel]; exact hu.2⟩
    rw [map_sub, (ha (z - u) y).1 (by rw [map_sub, hu.1, sub_sub_cancel])]
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    refine ⟨?_, by rw [hw, Equiv.apply_symm_apply, sub_sub_cancel]; exact hu.2⟩
    rw [map_sub, (ha (a.symm (b z - u)) y).2 (by
      rw [Equiv.apply_symm_apply, map_sub, hu.1, sub_sub_cancel])]
  · intro u _
    simp
  · intro u _
    simp

omit [NeZero n] in
/-- A permutation of the notes that carries each class into a class gives a permutation of the
classes. -/
theorem exists_classPerm [NeZero M] (c : Equiv.Perm (ZMod n))
    (hc : ∀ x y, π x = π y → π (c x) = π (c y)) :
    ∃ γ : Equiv.Perm (ZMod M), ∀ x, γ (π x) = π (c x) := by
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  have h1 : Function.Surjective fun r => π (c (Function.surjInv hsurj r)) := fun r => by
    obtain ⟨x, rfl⟩ := hsurj r
    refine ⟨π (c.symm x), ?_⟩
    have h2 := hc _ (c.symm x) (Function.surjInv_eq hsurj (π (c.symm x)))
    simpa using h2
  exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.1 h1), fun x =>
    hc _ _ (Function.surjInv_eq hsurj (π x))⟩

/-- An isomorphism of webs that keeps the classes of points keeps those of lines, if the numbers of
notes in the pieces have no period. -/
theorem exists_linePerm [NeZero M] {a b : Equiv.Perm (ZMod n)}
    (hper : ∀ p, (∀ r, pieceCard π B (r + p) = pieceCard π B r) → p = 0)
    (hcard : ∀ y z, pieceCard π B (π (b z) - π (a y)) = pieceCard π A (π z - π y)) :
    ∃ β : Equiv.Perm (ZMod M), ∀ z, β (π z) = π (b z) := by
  refine exists_classPerm b fun z z' h => ?_
  refine sub_eq_zero.1 (hper (π (b z) - π (b z')) fun r => ?_)
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective π (π (b z') - r)
  have h1 := hcard (a.symm y) z
  have h2 := hcard (a.symm y) z'
  rw [Equiv.apply_symm_apply, hy] at h1 h2
  rw [h] at h1
  rw [sub_sub_cancel] at h2
  rw [h2, ← h1]
  congr 1; ring

/-- A chord is *typed* when, up to a translation, whether `x` is in it depends only on the class of
`x` modulo `M` and on whether `M x = 0`. -/
def IsTyped (π : ZMod n →+* ZMod M) (A : Finset (ZMod n)) : Prop :=
  ∃ (f g : ZMod M → Prop) (v : ZMod n), ∀ x, x + v ∈ A ↔ (M • x = 0 ∧ f (π x)) ∨
    (M • x ≠ 0 ∧ g (π x))

omit [NeZero n] in
/-- The note of the class `p` that `M` kills. -/
theorem exists_nsmul_eq_zero (hn : n = M * j) (hMj : M.Coprime j) [NeZero M] (p : ZMod M) :
    ∃ t : ZMod n, M • t = 0 ∧ π t = p := by
  refine ⟨((j * ((j : ZMod M)⁻¹ * p).val : ℕ) : ZMod n), ?_, ?_⟩
  · rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← mul_assoc, ← hn]
    exact dvd_mul_right _ _
  · rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ hMj.symm, one_mul]

/-- A note that `M` kills, in the class of 0, is 0. -/
theorem eq_zero_of_nsmul_eq_zero (hn : n = M * j) (hMj : M.Coprime j) [NeZero M] {x : ZMod n}
    (h : M • x = 0) (hx : π x = 0) : x = 0 := by
  rw [← ZMod.natCast_zmod_val x] at h hx ⊢
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq hn).trans (hMj.mul_dvd_of_dvd_of_dvd hx
    (Nat.dvd_of_mul_dvd_mul_left (NeZero.pos M) ((dvd_of_eq hn.symm).trans h)))

section Typed

variable (hn : n = M * j) (hMj : M.Coprime j) (hj : 3 ≤ j)
include hn hMj

/-- The number of notes in a class of a typed chord. -/
theorem pieceCard_of_isTyped [NeZero M] {f g : ZMod M → Prop} [DecidablePred f] [DecidablePred g]
    {v : ZMod n}
    (h : ∀ x, x + v ∈ A ↔ (M • x = 0 ∧ f (π x)) ∨ (M • x ≠ 0 ∧ g (π x))) (r : ZMod M) :
    pieceCard π A (r + π v) = (if f r then 1 else 0) + if g r then j - 1 else 0 := by
  obtain ⟨t, ht, htr⟩ := exists_nsmul_eq_zero (π := π) hn hMj r
  have ht' : ∀ x, π x = r → (M • x = 0 ↔ x = t) := fun x hx => by
    refine ⟨fun h0 => ?_, fun h0 => h0 ▸ ht⟩
    exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero (π := π) hn hMj
      (by rw [smul_sub, h0, ht, sub_zero]) (by rw [map_sub, hx, htr, sub_self]))
  have h1 : pieceCard π A (r + π v) = #{x | π x = r ∧ x + v ∈ A} := by
    refine (card_bij (fun x _ => x + v) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_).symm
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨by rw [map_add, hx.1], hx.2⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨x - v, by simp [hx.1, hx.2], sub_add_cancel _ _⟩
  have h2 : (univ.filter fun x : ZMod n => π x = r ∧ x + v ∈ A) =
      (if f r then {t} else ∅) ∪ if g r then (univ.filter fun x => π x = r).erase t else ∅ := by
    ext x
    have h3 := h x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hx : π x = r
    · rw [h3, ne_eq, ht' x hx, hx]
      by_cases h4 : f r <;> by_cases h5 : g r <;> simp [h4, h5, hx]
    · have : x ≠ t := fun h => hx (h ▸ htr)
      split_ifs <;> simp [*]
  rw [h1, h2, card_union_of_disjoint]
  · congr 1
    · split_ifs <;> simp
    · split_ifs
      · rw [card_erase_of_mem (by simp [htr]), card_class hn]
      · simp
  · split_ifs <;> simp

include hj

/-- **Two typed chords with isomorphic webs.** -/
theorem affineEquiv_of_isTyped (hM : M.Prime) (hA : IsTyped π A) (hB : IsTyped π B)
    (hpA : chordPer (A : Set (ZMod n)) = ⊥) (hpB : chordPer (B : Set (ZMod n)) = ⊥)
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y)) : AffineEquiv A B := by
  classical
  have : Fact M.Prime := ⟨hM⟩
  have hMn : M ∣ n := ⟨j, hn⟩
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  -- the numbers of notes have no period
  have hper : ∀ {A : Finset (ZMod n)}, IsTyped π A → chordPer (A : Set (ZMod n)) = ⊥ →
      ∀ p, (∀ r, pieceCard π A (r + p) = pieceCard π A r) → p = 0 := by
    rintro A ⟨f, g, v, h⟩ hpA p hp
    obtain ⟨t, ht, rfl⟩ := exists_nsmul_eq_zero (π := π) hn hMj p
    have h1 : ∀ r, (f (r + π t) ↔ f r) ∧ (g (r + π t) ↔ g r) := fun r => by
      have h2 := hp (r + π v)
      rw [add_right_comm, pieceCard_of_isTyped hn hMj h, pieceCard_of_isTyped hn hMj h] at h2
      by_cases h3 : f (r + π t) <;> by_cases h4 : f r <;> by_cases h5 : g (r + π t) <;>
        by_cases h6 : g r <;> simp [h3, h4, h5, h6] at h2 ⊢ <;> omega
    have h2 : t ∈ chordPer (A : Set (ZMod n)) := fun x => by
      have h3 := h (x - v)
      have h4 := h (x - v + t)
      rw [smul_add, ht, add_zero, map_add, (h1 _).1, (h1 _).2, ← h3] at h4
      rw [show x - v + t + v = x + t by ring, sub_add_cancel] at h4
      exact h4.symm
    rw [hpA, AddSubgroup.mem_bot] at h2
    rw [h2, map_zero]
  have hcard := pieceCard_eq_of_webIso (π := π) hab ha
  -- the isomorphism on the classes
  obtain ⟨α, hα⟩ := exists_classPerm (π := π) a fun x y h => (ha x y).1 h
  obtain ⟨β, hβ⟩ := exists_linePerm (π := π) (hper hB hpB) hcard
  obtain ⟨t, s, ht, h1⟩ := exists_affine_of_coloured hM (hper hA hpA) (α := α) (β := β)
    (τ' := pieceCard π B) fun y z => by
      obtain ⟨y, rfl⟩ := hsurj y
      obtain ⟨z, rfl⟩ := hsurj z
      rw [hα, hβ, hcard]
  obtain ⟨u, hut⟩ : ∃ u : (ZMod n)ˣ, π u = t := by
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hMn (Units.mk0 t ht)
    refine ⟨u, ?_⟩
    rw [Subsingleton.elim π (ZMod.castHom hMn (ZMod M))]
    exact congrArg Units.val hu
  obtain ⟨f, g, v, h⟩ := hA
  obtain ⟨f', g', v', h'⟩ := hB
  obtain ⟨w, hw, hwr⟩ := exists_nsmul_eq_zero (π := π) hn hMj (t * π v + s - π v')
  have h2 : ∀ r, (f' (t * r + π w) ↔ f r) ∧ (g' (t * r + π w) ↔ g r) := fun r => by
    have h3 := h1 (r + π v)
    rw [show t * (r + π v) + s = (t * r + π w) + π v' by rw [hwr]; ring,
      pieceCard_of_isTyped hn hMj h, pieceCard_of_isTyped hn hMj h'] at h3
    by_cases h4 : f' (t * r + π w) <;> by_cases h5 : f r <;> by_cases h6 : g' (t * r + π w) <;>
      by_cases h7 : g r <;> simp [h4, h5, h6, h7] at h3 ⊢ <;> omega
  refine affineEquiv_iff.2 ⟨u, w + v' - u * v, u.isUnit, fun x => ?_⟩
  have h3 := h (x - v)
  have h4 := h' (u * (x - v) + w)
  have h5 : M • ((u : ZMod n) * (x - v) + w) = 0 ↔ M • (x - v) = 0 := by
    rw [smul_add, hw, add_zero, ← mul_smul_comm, Units.mul_right_eq_zero]
  rw [ne_eq, h5, map_add, map_mul, hut, (h2 _).1, (h2 _).2, ← ne_eq, ← h3, sub_add_cancel] at h4
  rw [← h4]
  congr! 1
  ring

end Typed

/-- **From marked notes to a typed chord**: each piece is full, empty or marked, and `M` kills the
differences of the marked notes. -/
theorem isTyped_of_marked (hn : n = M * j) (hMj : M.Coprime j) [NeZero M]
    (hp : ∀ r, (∀ u, π u = π r → u ∈ A) ∨ (∀ u, π u = π r → u ∉ A) ∨
      ∃ v, π v = π r ∧ Marked π A v)
    (ht : ∀ v v', Marked π A v → Marked π A v' → M • (v - v') = 0) : IsTyped π A := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ∀ w, Marked π A w → M • (w - v) = 0 := by
    by_cases h : ∃ v, Marked π A v
    · exact ⟨h.choose, fun w hw => ht _ _ hw h.choose_spec⟩
    · exact ⟨0, fun w hw => (h ⟨w, hw⟩).elim⟩
  -- the special note of each class
  refine ⟨fun r => ∃ x, π x = r ∧ M • x = 0 ∧ x + v ∈ A,
    fun r => ∃ x, π x = r ∧ M • x ≠ 0 ∧ x + v ∈ A, v, fun x => ?_⟩
  have huniq : ∀ x y : ZMod n, π x = π y → M • x = 0 → M • y = 0 → x = y := fun x y h h1 h2 =>
    sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero (π := π) hn hMj (by rw [smul_sub, h1, h2, sub_zero])
      (by rw [map_sub, h, sub_self]))
  by_cases hx : M • x = 0
  · simp only [hx, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    refine ⟨fun h => ⟨x, rfl, hx, h⟩, fun ⟨y, h1, h2, h3⟩ => ?_⟩
    rwa [huniq x y h1.symm hx h2]
  · simp only [hx, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    refine ⟨fun h => ⟨x, rfl, hx, h⟩, fun ⟨y, h1, h2, h3⟩ => ?_⟩
    have e : π (x + v) = π (y + v) := by rw [map_add, map_add, h1]
    rcases hp (y + v) with h | h | ⟨w, hw, h⟩
    · exact h _ e
    · exact (h _ rfl h3).elim
    · have hxw : x + v ≠ w := fun h4 => hx (by rw [← hv w h, ← h4, add_sub_cancel_right])
      have hyw : y + v ≠ w := fun h4 => h2 (by rw [← hv w h, ← h4, add_sub_cancel_right])
      rcases h with h | h
      · exact (hyw ((h _ hw.symm).1 h3)).elim
      · exact (h _ (e.trans hw.symm)).2 hxw

end OrbitCover.Squarefree
