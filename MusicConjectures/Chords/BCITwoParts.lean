module

public import MusicConjectures.Chords.BCIMarkedAffine
public import MusicConjectures.Chords.BCINotePairs

/-!
# Chords whose web keeps the even and the odd notes

`A` is a chord on `n = 2 w` notes, `w` even, `π : ZMod n →+* ZMod 2` the reduction modulo 2, and `G`
a group of symmetries `(a, b)` of the web of `A` that carries the two classes modulo 2 to such
classes, and each pair of different even notes `0`, `p` to each other pair `0`, `p'`.

* `diffCount_eq_of_odd`: all the odd intervals occur the same number of times in `A`. The
  correlations of the numbers `diffCount A y`, `y` odd, are constant but at 0, and their sum with
  the signs of `i ^ s`, `s` even, is 0, because `diffCount A (-y) = diffCount A y`.
* `exists_marked_of_halves`: if the only difference sets on `w` notes are the trivial ones, and
  given an arithmetic condition on `w`, one of the two pieces of `A` has 1 or `w - 1` notes, and the
  other one is empty or full. So `BCIMarkedAffine.lean` applies (`affineEquiv_of_halves`).

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8, lemma 9.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset ZMod

variable {n w : ℕ} [NeZero n] {π : ZMod n →+* ZMod 2} {A : Finset (ZMod n)}
  {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-! ### The odd intervals -/

/-- `1`, `0`, `-1`, `0`: the real part of `i ^ s`. -/
def reI (s : ZMod 4) : ℤ := if s = 0 then 1 else if s = 2 then -1 else 0

/-- **All the odd intervals occur the same number of times.** -/
theorem diffCount_eq_of_odd (h4 : 4 ∣ n) (h2n : 2 < n) (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    {y : ZMod n} (hy : π y ≠ 0) : diffCount A y = diffCount A 1 := by
  classical
  let ψ := ZMod.castHom h4 (ZMod 4)
  have hπ : ∀ x, π x = ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (ψ x) := fun x => by
    rw [← RingHom.comp_apply]; exact DFunLike.congr_fun (Subsingleton.elim _ _) x
  let R : ZMod n → ℤ := fun d => diffCount A d
  have hRneg : ∀ d, R (-d) = R d := fun d => congrArg Nat.cast (diffCount_neg A d)
  let O : Finset (ZMod n) := univ.filter fun y => π y ≠ 0
  let T : ZMod n → ℤ := fun s => ∑ y ∈ O, R y * R (y - s)
  have h20 : (2 : ZMod n) ≠ 0 := fun h => by
    have h1 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1)) (by omega)
  have hπ2 : π 2 = 0 := by rw [map_ofNat]; rfl
  -- the correlations are the same at all the even notes but 0
  have hT : ∀ s, π s = 0 → s ≠ 0 → T s = T 2 := fun s hs hs0 => by
    obtain ⟨g, hg, g0, gs⟩ := h2 s 2 hs hπ2 hs0 h20
    refine sum_equiv g.1 (fun y => ?_) fun y _ => ?_
    · have := hG g hg y 0
      rw [g0, map_zero] at this
      simp only [O, mem_filter, mem_univ, true_and, ne_eq, this]
    · have e1 := WebIso.diffCount_eq (hA hg) 0 y
      have e2 := WebIso.diffCount_eq (hA hg) s y
      rw [g0, sub_zero, sub_zero] at e1
      rw [gs] at e2
      simp only [R, e1, e2]
  -- the sum with signs
  have hsum0 : ∑ s, reI (ψ s) = 0 := by
    have h1 : ∑ s, reI (ψ s) = ∑ s, -reI (ψ s) := by
      rw [← Equiv.sum_comp (Equiv.addRight 2) fun s => reI (ψ s)]
      refine sum_congr rfl fun s _ => ?_
      rw [Equiv.coe_addRight, map_add, map_ofNat]
      generalize ψ s = t
      revert t; decide
    rw [sum_neg_distrib] at h1
    linarith
  have hsum : ∑ s, reI (ψ s) * T s = 0 := by
    have h1 : ∀ y ∈ O, ∑ s, reI (ψ s) * (R y * R (y - s)) = 0 := fun y hy => by
      have hy : π y ≠ 0 := by simpa [O] using hy
      have e1 : ∑ s, reI (ψ s) * (R y * R (y - s)) = ∑ z, reI (ψ y - ψ z) * (R y * R z) := by
        rw [← Equiv.sum_comp (Equiv.subLeft y) fun s => reI (ψ s) * (R y * R (y - s))]
        exact sum_congr rfl fun z _ => by rw [Equiv.subLeft_apply, map_sub, sub_sub_cancel]
      have e2 : ∑ z, reI (ψ y - ψ z) * (R y * R z) = ∑ z, reI (ψ y + ψ z) * (R y * R z) := by
        rw [← Equiv.sum_comp (Equiv.neg _) fun z => reI (ψ y - ψ z) * (R y * R z)]
        exact sum_congr rfl fun z _ => by rw [Equiv.neg_apply, map_neg, sub_neg_eq_add, hRneg]
      have e3 : ∑ z, reI (ψ y - ψ z) * (R y * R z) + ∑ z, reI (ψ y + ψ z) * (R y * R z) = 0 := by
        rw [← sum_add_distrib]
        refine sum_eq_zero fun z _ => ?_
        have : reI (ψ y - ψ z) + reI (ψ y + ψ z) = 0 := by
          rw [hπ] at hy
          generalize ψ y = a at hy ⊢
          generalize ψ z = b
          revert a b; decide
        rw [← add_mul, this, zero_mul]
      rw [e1]; linarith
    simp only [T, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero h1
  have hT0 : T 0 = T 2 := by
    have h1 : ∀ s, reI (ψ s) * T s = reI (ψ s) * T 2 + if s = 0 then T 0 - T 2 else 0 := fun s => by
      by_cases hs0 : s = 0
      · rw [ite_eq_left hs0, hs0, map_zero]
        simp [reI]
      rw [ite_eq_right hs0, add_zero]
      by_cases hs : π s = 0
      · rw [hT s hs hs0]
      · have : reI (ψ s) = 0 := by
          rw [hπ] at hs
          generalize ψ s = a at hs ⊢
          revert a; decide
        rw [this, zero_mul, zero_mul]
    simp_rw [h1, sum_add_distrib, ← sum_mul, hsum0] at hsum
    simpa [sub_eq_zero] using hsum
  -- the squares
  have key : ∀ s, π s = 0 → ∀ y ∈ O, R y = R (y - s) := fun s hs => by
    have hTs : T s = T 0 := by
      by_cases hs0 : s = 0
      · rw [hs0]
      · rw [hT s hs hs0, hT0]
    have e1 : ∑ y ∈ O, R (y - s) * R (y - s) = T 0 := by
      refine sum_equiv (Equiv.subRight s) (fun y => ?_) fun y _ => ?_
      · simp [O, hs]
      · simp
    have e2 : ∑ y ∈ O, R y * R y = T 0 := by simp [T]
    have h1 : ∑ y ∈ O, (R y - R (y - s)) ^ 2 = 0 := by
      have : ∀ y, (R y - R (y - s)) ^ 2 =
          R y * R y + R (y - s) * R (y - s) - 2 * (R y * R (y - s)) := fun y => by ring
      simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e2]
      change T 0 + T 0 - 2 * T s = 0
      rw [hTs]; ring
    intro y hy
    have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 h1 y hy
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h3 := key (y - 1) (by
    rw [map_sub, map_one]
    generalize π y = a at hy
    revert a; decide) y (by simpa [O] using hy)
  rw [sub_sub_cancel] at h3
  exact Nat.cast_injective h3

/-! ### The pieces -/

/-- The number of notes of `A` in the class `i`. -/
def pieceCard (π : ZMod n →+* ZMod 2) (A : Finset (ZMod n)) (i : ZMod 2) : ℕ :=
  #(A.filter fun x => π x = i)

theorem card_class (hn : n = 2 * w) (i : ZMod 2) : #(univ.filter fun x => π x = i) = w := by
  have h1 : ∀ i, #(univ.filter fun x => π x = i) = #(univ.filter fun x => π x = 0) := fun i => by
    obtain ⟨r, rfl⟩ := ZMod.ringHom_surjective π i
    refine card_equiv (Equiv.subRight r) fun x => ?_
    simp [sub_eq_zero]
  have h2 := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [sum_congr rfl fun i _ => h1 i, sum_const, card_univ, card_univ, ZMod.card, ZMod.card,
    smul_eq_mul] at h2
  rw [h1]
  omega

theorem pieceCard_le (hn : n = 2 * w) (i : ZMod 2) : pieceCard π A i ≤ w :=
  (card_le_card (filter_subset_filter _ (subset_univ A))).trans (card_class hn i).le

/-- The number of pairs of notes of `A` with an interval in the class `i`. -/
theorem sum_diffCount (i : ZMod 2) : ∑ d with π d = i, diffCount A d =
    pieceCard π A i * pieceCard π A 0 + pieceCard π A (i + 1) * pieceCard π A 1 := by
  classical
  have h1 : ∑ d with π d = i, diffCount A d = #{p ∈ A ×ˢ A | π (p.1 - p.2) = i} := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1 - p.2) (t := univ.filter fun d => π d = i)
      fun p hp => by simpa using (mem_filter.1 hp).2]
    refine sum_congr rfl fun d hd => ?_
    rw [filter_filter, diffCount]
    congr 1
    refine filter_congr fun p _ => ?_
    have := (mem_filter.1 hd).2
    exact ⟨fun h => ⟨by rw [h, this], h⟩, fun h => h.2⟩
  have h2 : (A ×ˢ A).filter (fun p => π (p.1 - p.2) = i) =
      (A.filter fun x => π x = i) ×ˢ (A.filter fun x => π x = 0) ∪
        (A.filter fun x => π x = i + 1) ×ˢ (A.filter fun x => π x = 1) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, map_sub]
    have : ∀ a b c : ZMod 2, a - b = c ↔ a = c ∧ b = 0 ∨ a = c + 1 ∧ b = 1 := by decide
    rw [this]
    tauto
  rw [h1, h2, card_union_of_disjoint, card_product, card_product]
  · rfl
  · refine disjoint_left.2 fun p hp hp' => ?_
    simp only [mem_filter, mem_product] at hp hp'
    exact absurd (hp.2.2.symm.trans hp'.2.2) (by decide)

section Half

variable (hn : n = 2 * w)
include hn

/-- `x ↦ 2 x`, from `ZMod w` to `ZMod (2 w)`. -/
theorem exists_double [NeZero w] : ∃ e : ZMod w →+ ZMod n, Function.Injective e ∧
    ∀ z, π z = 0 ↔ ∃ x, e x = z := by
  have h1 : ∀ k : ℕ, ((2 * k : ℕ) : ZMod n) = 0 ↔ w ∣ k := fun k => by
    rw [ZMod.natCast_eq_zero_iff, hn, Nat.mul_dvd_mul_iff_left two_pos]
  let e : ZMod w →+ ZMod n := ZMod.lift w ⟨zmultiplesHom (ZMod n) 2, by
    have := (h1 w).2 dvd_rfl
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, mul_comm]
    exact_mod_cast this⟩
  have he : ∀ k : ℕ, e (k : ZMod w) = ((2 * k : ℕ) : ZMod n) := fun k => by
    have := ZMod.lift_coe w ⟨zmultiplesHom (ZMod n) 2, by
      have := (h1 w).2 dvd_rfl
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, mul_comm]
      exact_mod_cast this⟩ (k : ℤ)
    rw [Int.cast_natCast] at this
    refine this.trans ?_
    change zmultiplesHom (ZMod n) 2 (k : ℤ) = _
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun x hx => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rw [← ZMod.natCast_zmod_val x, he, h1] at hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hx
  · rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by rw [he, ← hk, ZMod.natCast_zmod_val]⟩
  · rintro ⟨x, rfl⟩
    rw [← ZMod.natCast_zmod_val x, he, map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _

/-- The pieces are difference sets when they do not have the same number of notes. -/
theorem pieceCard_of_ne [NeZero w] (hw : 1 < w) (htriv : OnlyTrivialDifferenceSets w)
    (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (hne : pieceCard π A 0 ≠ pieceCard π A 1) (r : ZMod n) :
    pieceCard π A (π r) ≤ 1 ∨ w - 1 ≤ pieceCard π A (π r) := by
  classical
  obtain ⟨e, he, heπ⟩ := exists_double (π := π) hn
  have he0 : ∀ x, π (e x) = 0 := fun x => (heπ _).2 ⟨x, rfl⟩
  -- the symmetries that keep the even notes keep the parity of the blocks
  have hN : ∀ z, pieceCard π A (π z) = #(univ.filter fun y => π y = 0 ∧ z - y ∈ A) := fun z => by
    refine card_bij (fun u _ => z - u) (fun u hu => ?_) (fun u _ u' _ h => sub_right_injective h)
      fun y hy => ⟨z - y, ?_, sub_sub_cancel _ _⟩
    · rw [mem_filter] at hu
      rw [mem_filter, map_sub, hu.2, sub_self, sub_sub_cancel]
      exact ⟨mem_univ _, rfl, hu.1⟩
    · rw [mem_filter] at hy
      rw [mem_filter, map_sub, hy.2.1, sub_zero]
      exact ⟨hy.2.2, rfl⟩
  have hpar : ∀ g ∈ G, g.1 0 = 0 → ∀ z, π (g.2 z) = π z := fun g hg g0 z => by
    have h1 : pieceCard π A (π (g.2 z)) = pieceCard π A (π z) := by
      rw [hN, hN]
      symm
      refine card_equiv g.1 fun y => ?_
      have h3 := hG g hg y 0
      rw [g0, map_zero] at h3
      simp only [mem_filter, mem_univ, true_and]
      rw [h3]
      exact and_congr_right fun _ => hA hg y z
    generalize π (g.2 z) = a at h1
    generalize π z = b at h1
    have : ∀ a b : ZMod 2, a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
    rcases this a b with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (hne h1).elim
    · exact (hne h1.symm).elim
  -- the blocks of the class of `r` through 0 and `p`
  let D : ZMod n → ℕ := fun p => #(univ.filter fun z => π z = π r ∧ z ∈ A ∧ z - p ∈ A)
  have hD : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → D p = D p' := fun p p' h3 h4 h5 h6 => by
    obtain ⟨g, hg, g0, gp⟩ := h2 p p' h3 h4 h5 h6
    refine card_equiv g.2 fun z => ?_
    have e1 := hA hg 0 z
    have e2 := hA hg p z
    rw [g0, sub_zero, sub_zero] at e1
    rw [gp] at e2
    simp only [mem_filter, mem_univ, true_and, hpar g hg g0]
    exact and_congr_right fun _ => and_congr e1 e2
  -- the piece, on `ZMod w`
  let P : Finset (ZMod w) := univ.filter fun x => e x + r ∈ A
  have hP : #P = pieceCard π A (π r) := by
    refine card_bij (fun x _ => e x + r) (fun x hx => ?_)
      (fun x _ y _ h => he (add_right_cancel h)) fun z hz => ?_
    · rw [mem_filter, map_add, he0, zero_add]
      exact ⟨(mem_filter.1 hx).2, rfl⟩
    · obtain ⟨hz, hzr⟩ := mem_filter.1 hz
      obtain ⟨x, hx⟩ := (heπ (z - r)).1 (by rw [map_sub, hzr, sub_self])
      have : e x + r = z := by rw [hx, sub_add_cancel]
      exact ⟨x, by simpa [P, this] using hz, this⟩
  have hPD : ∀ d, diffCount P d = D (e d) := fun d => by
    have h1 := card_blocks P 0 d
    rw [sub_zero] at h1
    rw [← h1]
    refine card_bij (fun x _ => e x + r) (fun x hx => ?_)
      (fun x _ y _ h => he (add_right_cancel h)) fun z hz => ?_
    · simp only [P, mem_filter, mem_univ, true_and, sub_zero, map_sub] at hx
      simp only [mem_filter, mem_univ, true_and, map_add, he0, zero_add]
      exact ⟨hx.1, by rw [add_sub_right_comm]; exact hx.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hz
      obtain ⟨x, hx⟩ := (heπ (z - r)).1 (by rw [map_sub, hz.1, sub_self])
      have : e x + r = z := by rw [hx, sub_add_cancel]
      refine ⟨x, ?_, this⟩
      simp only [P, mem_filter, mem_univ, true_and, sub_zero, map_sub, sub_add_eq_add_sub, this]
      exact hz.2
  have : Fact (1 < w) := ⟨hw⟩
  rw [← hP]
  refine htriv P _ (diffCount P 1) ⟨ZMod.card w, rfl, fun d hd => ?_⟩
  change diffCount P d = _
  rw [hPD, hPD]
  exact hD _ _ (he0 _) (he0 _) ((map_ne_zero_iff e he).2 hd) ((map_ne_zero_iff e he).2 one_ne_zero)

/-- **Two parts.** One of the pieces has one note, or all its notes but one, and the other one is
empty or full. -/
theorem exists_marked_of_halves [NeZero w] (hw2 : 2 < w) (hw : 2 ∣ w) (htriv : OnlyTrivialDifferenceSets w)
    (har : ∀ s ≤ w, w ∣ 2 * (s * s) → w - 1 ∣ 2 * (s * (s - 1)) → s = 0 ∨ s = w)
    (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (hper : ¬ ∀ x, x + 2 ∈ A ↔ x ∈ A) :
    ∃ v, Marked π A v ∧
      ((∀ u, π u ≠ π v → u ∈ A) ∨ ∀ u, π u ≠ π v → u ∉ A) := by
  classical
  set k0 := pieceCard π A 0 with hk0
  set k1 := pieceCard π A 1 with hk1
  have hle0 : k0 ≤ w := pieceCard_le hn 0
  have hle1 : k1 ≤ w := pieceCard_le hn 1
  -- the odd intervals
  have hodd : w ∣ 2 * (k0 * k1) := by
    have h1 := sum_diffCount (π := π) (A := A) 1
    rw [sum_congr rfl fun d hd => diffCount_eq_of_odd (by rw [hn]; exact Nat.mul_dvd_mul_left 2 hw)
      (by omega) hA hG h2 (y := d) (by rw [(mem_filter.1 hd).2]; decide), sum_const, card_class hn,
      smul_eq_mul, show (1 + 1 : ZMod 2) = 0 from rfl, ← hk0, ← hk1] at h1
    exact ⟨_, by rw [h1]; ring⟩
  have hk : (k0 ≤ 1 ∨ w - 1 ≤ k0) ∧ (k1 ≤ 1 ∨ w - 1 ≤ k1) ∧
      (k0 = 0 ∨ k0 = w ∨ k1 = 0 ∨ k1 = w) := by
    by_cases hne : k0 = k1
    · -- the even intervals
      have h1 := sum_diffCount (π := π) (A := A) 0
      have h20 : (2 : ZMod n) ≠ 0 := fun h => by
        have h1 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
        exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1)) (by omega)
      have h3 : ∀ d ∈ (univ.filter fun d => π d = 0).erase 0, diffCount A d = diffCount A 2 :=
        fun d hd => by
          obtain ⟨hd0, hd⟩ := mem_erase.1 hd
          obtain ⟨g, hg, g0, gd⟩ := h2 d 2 (mem_filter.1 hd).2 (by rw [map_ofNat]; rfl) hd0 h20
          have := WebIso.diffCount_eq (hA hg) 0 d
          rwa [g0, gd, sub_zero, sub_zero] at this
      have h0 : diffCount A 0 = k0 + k1 := by
        have e1 : diffCount A 0 = #A := by
          rw [← sub_self (0 : ZMod n), ← card_blocks]
          simp
        rw [e1, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_univ _]
        exact Fin.sum_univ_two _
      rw [← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ _, map_zero π⟩ :
        (0 : ZMod n) ∈ univ.filter fun d => π d = 0), sum_congr rfl h3, sum_const,
        card_erase_of_mem (by simp), card_class hn, smul_eq_mul, h0, zero_add, ← hk0, ← hk1,
        ← hne] at h1
      rw [← hne] at hodd
      have h4 : w - 1 ∣ 2 * (k0 * (k0 - 1)) := ⟨diffCount A 2, by
        rcases k0 with _ | k
        · simp at h1 ⊢; omega
        · rw [Nat.add_sub_cancel]; nlinarith⟩
      have := har k0 hle0 hodd h4
      omega
    · have h3 := fun r => pieceCard_of_ne (π := π) hn (by omega) htriv hA hG h2 hne r
      have h4 := h3 0
      have h5 := h3 1
      rw [map_zero] at h4
      rw [map_one] at h5
      refine ⟨h4, h5, ?_⟩
      by_contra! hc
      have e0 : k0 = 1 ∨ k0 = w - 1 := by omega
      have e1 : k1 = 1 ∨ k1 = w - 1 := by omega
      obtain ⟨t, ht⟩ := hodd
      have h6 : 2 * (k0 * k1) = 2 * (w - 1) := by
        rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
        · omega
        · rw [e0, e1, one_mul]
        · rw [e0, e1, mul_one]
        · omega
      rw [h6] at ht
      have : t < 2 := by by_contra! h; have := Nat.mul_le_mul_left w h; omega
      interval_cases t <;> omega
  -- from the numbers to the pieces
  have hcl : ∀ i, (pieceCard π A i = 0 → ∀ u, π u = i → u ∉ A) ∧
      (pieceCard π A i = w → ∀ u, π u = i → u ∈ A) := fun i => by
    refine ⟨fun h u hu huA => ?_, fun h u hu => ?_⟩
    · rw [pieceCard, card_eq_zero] at h
      exact notMem_empty u (h ▸ mem_filter.2 ⟨huA, hu⟩)
    · have h3 : A.filter (fun x => π x = i) = univ.filter fun x => π x = i :=
        eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ A))
          (by rw [card_class hn]; exact h.ge)
      exact (mem_filter.1 (h3 ▸ mem_filter.2 ⟨mem_univ u, hu⟩ :
        u ∈ A.filter fun x => π x = i)).1
  have hmk : ∀ i, pieceCard π A i = 1 ∨ pieceCard π A i = w - 1 → ∃ v, π v = i ∧ Marked π A v := by
    rintro i (h | h)
    · obtain ⟨v, hv⟩ := card_eq_one.1 h
      have h3 : ∀ u, u ∈ A ∧ π u = i ↔ u = v := fun u => by
        rw [← mem_singleton (a := v), ← hv, mem_filter]
      have h4 := (h3 v).2 rfl
      exact ⟨v, h4.2, .inl fun u hu => by rw [← h3, hu, h4.2]; simp⟩
    · have h5 := card_filter_add_card_filter_not (s := univ.filter fun x => π x = i) (· ∈ A)
      rw [card_class hn, filter_filter, filter_filter] at h5
      have h6 : #(univ.filter fun x => π x = i ∧ x ∈ A) = w - 1 := by
        rw [← h, pieceCard]; congr 1; ext; simp [and_comm]
      obtain ⟨v, hv⟩ := card_eq_one.1 (by omega : #(univ.filter fun x => π x = i ∧ x ∉ A) = 1)
      have h3 : ∀ u, π u = i ∧ u ∉ A ↔ u = v := fun u => by
        rw [← mem_singleton (a := v), ← hv, mem_filter]; simp
      have h4 := (h3 v).2 rfl
      exact ⟨v, h4.1, .inr fun u hu => by rw [ne_eq, ← h3, hu, h4.1]; simp⟩
  have hall : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
  -- one piece is empty or full, the other one is not
  have main : ∀ i, (pieceCard π A (i + 1) = 0 ∨ pieceCard π A (i + 1) = w) →
      (pieceCard π A i = 1 ∨ pieceCard π A i = w - 1) → ∃ v, Marked π A v ∧
      ((∀ u, π u ≠ π v → u ∈ A) ∨ ∀ u, π u ≠ π v → u ∉ A) := fun i h1 h3 => by
    obtain ⟨v, rfl, hv⟩ := hmk i h3
    refine ⟨v, hv, h1.symm.imp (fun h u hu => ?_) fun h u hu => ?_⟩
    · exact (hcl _).2 h u (hall _ _ hu)
    · exact (hcl _).1 h u (hall _ _ hu)
  have hboth : ¬ ((k0 = 0 ∨ k0 = w) ∧ (k1 = 0 ∨ k1 = w)) := fun ⟨h0, h1⟩ => hper fun x => by
    have hx : π (x + 2) = π x := by rw [map_add, map_ofNat]; exact add_zero _
    have h3 : pieceCard π A (π x) = 0 ∨ pieceCard π A (π x) = w := by
      generalize π x = i
      have : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      rcases this i with rfl | rfl
      · exact h0
      · exact h1
    rcases h3 with h | h
    · exact iff_of_false ((hcl _).1 h _ hx) ((hcl _).1 h _ rfl)
    · exact iff_of_true ((hcl _).2 h _ hx) ((hcl _).2 h _ rfl)
  by_cases h0 : k0 = 0 ∨ k0 = w
  · exact main 1 h0 (by change k1 = 1 ∨ k1 = w - 1; omega)
  · exact main 0 (by change k1 = 0 ∨ k1 = w; omega) (by change k0 = 1 ∨ k0 = w - 1; omega)

/-- **Two chords whose web keeps the classes modulo 2**, when the group is 2-transitive on the even
notes, are affine images of each other. -/
theorem affineEquiv_of_halves [NeZero w] (hw2 : 2 < w) (hw : 2 ∣ w) (htriv : OnlyTrivialDifferenceSets w)
    (har : ∀ s ≤ w, w ∣ 2 * (s * s) → w - 1 ∣ 2 * (s * (s - 1)) → s = 0 ∨ s = w)
    {B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hAp : chordPer (A : Set (ZMod n)) = ⊥) (hab : WebIso (A : Set (ZMod n)) B a b)
    {K : Subgroup (Equiv.Perm (ZMod n))}
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    (hc : a⁻¹ * Equiv.addRight 1 * a ∈ K) (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ 2))
    (h2 : ∀ p p', (Equiv.addRight (1 : ZMod n) ^ 2).SameCycle 0 p →
      (Equiv.addRight (1 : ZMod n) ^ 2).SameCycle 0 p' → p ≠ 0 → p' ≠ 0 →
        ∃ g ∈ K, g 0 = 0 ∧ g p = p') : AffineEquiv A B := by
  have h2n : 2 ∣ n := ⟨w, hn⟩
  obtain ⟨G, hGA, -, -, hG, h2'⟩ := exists_partGroup h2n hK hH h2
  obtain ⟨v, hv, hv'⟩ := exists_marked_of_halves hn hw2 hw htriv har hGA hG h2' fun h => by
    have h1 : (2 : ZMod n) ∈ chordPer (A : Set (ZMod n)) := fun x => (h x).symm
    rw [hAp, AddSubgroup.mem_bot] at h1
    have h3 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h1
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h3)
    omega
  have h3 : 2 < #(cls0 (ZMod.castHom h2n (ZMod 2))) := by rwa [cls0, card_class hn]
  -- a class without marked note has at least two notes
  have h4 : ∀ u, ZMod.castHom h2n (ZMod 2) u ≠ ZMod.castHom h2n (ZMod 2) v →
      ¬ Marked (ZMod.castHom h2n (ZMod 2)) A u := fun u hu hm => by
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne (by omega : 1 < #(cls0 (ZMod.castHom h2n (ZMod 2)))) 0
    have e : ZMod.castHom h2n (ZMod 2) (u + x) = ZMod.castHom h2n (ZMod 2) u := by
      rw [map_add, mem_cls0.1 hx, add_zero]
    have e' : u + x ≠ u := by simpa using hx0
    rcases hv' with h | h <;> rcases hm with hm | hm
    · exact e' ((hm _ e).1 (h _ (e ▸ hu)))
    · exact (hm _ rfl).1 (h _ hu) rfl
    · exact h _ hu ((hm _ rfl).2 rfl)
    · exact h _ (e ▸ hu) ((hm _ e).2 e')
  refine affineEquiv_of_marked Nat.prime_two (unitOnClasses_of_prime Nat.prime_two) h2n hab
    (castHom_eq_iff_of_mem_orbKeep h2n (hH hc)) (fun r => ?_) hv fun u hu => ?_
  · by_cases hr : ZMod.castHom h2n (ZMod 2) r = ZMod.castHom h2n (ZMod 2) v
    · exact .inr (.inr ⟨v, hr.symm, hv⟩)
    · exact hv'.elim (fun h => .inl fun u hu => h u (hu ▸ hr))
        fun h => .inr (.inl fun u hu => h u (hu ▸ hr))
  · exact hu.eq h3 hv (not_not.1 fun h => h4 u h hu)

end Half

end OrbitCover.Squarefree
