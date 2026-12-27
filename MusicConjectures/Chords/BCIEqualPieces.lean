module

public import MusicConjectures.Chords.BCILargeParts
public import MusicConjectures.Chords.BCINotePairs

/-!
# On 210 notes, two or three large parts do not meet a chord in equal numbers

Let `A` be a chord on 210 notes without period, `M` = 2 or 3, `j = 210 / M`, and `G` a group of
symmetries of its web that keeps the classes of notes modulo `M`, whose elements that fix 0 carry
each other note of the class of 0 to each other one. *The numbers of notes of `A` in the classes are
not all equal* (`not_forall_pieceCard_eq`). With the case of different numbers
(`BCILargeParts.lean`), `A` is typed (`isTyped_of_two_or_three`): full or empty in each class, up to one coset.

*Proof.* Let them all be `s`, and `2 s ≤ j` (take the complement if not). Let `R d` be the number of
times that the interval `d` occurs in `A` (`diffCount`).

1. `R` has one value `l` on the class of 0 without 0, so `(j - 1) l = M s (s - 1)`.
2. The notes `d` of the class of 1 with a given value of `R d` are a difference set of `ZMod j`
   after a translation: one value is taken by all of them but one, `d₁`, at most. (If all the values were
   different, their sum would be larger than `M s ^ 2`.)
3. So `(j - 1) m + R d₁ = M s ^ 2`, and `R d₁ < M s`, as `d₁` is not a period. This leaves `s = 52`
   for `M = 2`, and `s` = 23 or 24 for `M = 3`. Also `M d₁ = 0`, so `d₁` = 105 or 70.
4. The numbers of notes in the classes modulo 6 give integers `u`, `v` with `u² + u v + v²` equal to
   105 (`M = 2`) or 70 (`M = 3`). This is impossible, modulo 25 and modulo 4.
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

/-! ### Counts -/

/-- The sum of `k` different natural numbers is at least `0 + 1 + ⋯ + (k - 1)`. -/
theorem card_mul_pred_le_two_mul_sum (T : Finset ℕ) : #T * (#T - 1) ≤ 2 * ∑ x ∈ T, x := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h1 : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have h2 : #s ≤ a := by
      have : s ⊆ range a := fun x hx => mem_range.2 (ha x hx)
      simpa using card_le_card this
    rw [card_insert_of_notMem h1, sum_insert h1, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos #s with h3 | h3
    · rw [h3]; simp
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero h3.ne'
      rw [hc] at ih h2 ⊢
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih h2 ⊢
      nlinarith

variable {n M j : ℕ} [NeZero n] {π : ZMod n →+* ZMod M} {A : Finset (ZMod n)}

/-- The intervals of `A` in the class `r`, counted by the classes of their ends. -/
theorem sum_diffCount_class (hs : ∀ r, pieceCard π A r = pieceCard π A 0) (r : ZMod M) :
    ∑ d with π d = r, diffCount A d = #A * pieceCard π A 0 := by
  have h1 : ∑ d with π d = r, diffCount A d = #{p ∈ A ×ˢ A | π (p.1 - p.2) = r} := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1 - p.2) (t := univ.filter fun d => π d = r)
      (fun p hp => by simpa using (mem_filter.1 hp).2)]
    refine sum_congr rfl fun d hd => ?_
    rw [diffCount, filter_filter]
    congr 1
    exact filter_congr fun p _ =>
      ⟨fun h => ⟨by rw [h]; exact (mem_filter.1 hd).2, h⟩, fun h => h.2⟩
  have h2 : #{p ∈ A ×ˢ A | π (p.1 - p.2) = r} = ∑ y ∈ A, pieceCard π A (r + π y) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := A)
      (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)]
    refine sum_congr rfl fun y hy => ?_
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact ⟨by rw [← hp.1.2, ← hp.2, map_sub, sub_add_cancel], hp.1.1.1⟩
    · intro p hp q hq h
      exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2, hy], rfl⟩
  rw [h1, h2, sum_congr rfl fun y _ => hs _, sum_const, smul_eq_mul]

/-- An interval that occurs as many times as there are notes is a period. -/
theorem mem_chordPer_of_diffCount {d : ZMod n} (h : #A ≤ diffCount A d) :
    d ∈ chordPer (A : Set (ZMod n)) := by
  have h1 := card_blocks A 0 (-d)
  rw [sub_zero (-d)] at h1
  have h2 : univ.filter (fun z => z - 0 ∈ A ∧ z - -d ∈ A) = A := by
    refine eq_of_subset_of_card_le (fun z hz => by simpa using (mem_filter.1 hz).2.1) ?_
    rw [h1, diffCount_neg]; exact h
  have h3 : ∀ z ∈ A, z + d ∈ A := fun z hz => by
    rw [← h2] at hz
    simpa using (mem_filter.1 hz).2.2
  have h4 : A.image (· + d) = A := eq_of_subset_of_card_le (image_subset_iff.2 h3)
    (card_image_of_injective _ (add_left_injective d)).ge
  intro x
  refine ⟨fun hx => h3 x hx, fun hx => ?_⟩
  have h5 : x + d ∈ A.image (· + d) := by rw [h4]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_image.1 h5
  rwa [add_right_cancel hyx] at hy

/-! ### The values of the interval counts -/

section Values

variable [NeZero M] [NeZero j]

/-- **The interval counts in the class of 1.** All but at most one are equal. -/
theorem exists_diffCount_eq (hn : n = M * j) (hMj : M.Coprime j) (hM1 : (1 : ZMod M) ≠ 0)
    (hD : ZMod.OnlyTrivialDifferenceSets j) (hj : 3 ≤ j)
    (h2 : ∀ p p' : ZMod n, π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ webGroup (A : Set (ZMod n)), (∀ x, π (g.1 x) = π x) ∧ g.1 0 = 0 ∧ g.1 p = p')
    (hA : chordPer (A : Set (ZMod n)) = ⊥)
    (hs : ∀ r, pieceCard π A r = pieceCard π A 0)
    (hlt : ∀ l, (j - 1) * l + #A = #A * pieceCard π A 0 →
      2 * (#A * pieceCard π A 0) < j * (j - 1)) :
    ∃ (l m : ℕ) (d₁ : ZMod n), (∀ d, π d = 0 → d ≠ 0 → diffCount A d = l) ∧ π d₁ = 1 ∧
      (∀ d, π d = 1 → d ≠ d₁ → diffCount A d = m) ∧ diffCount A d₁ < #A ∧
      (j - 1) * l + #A = #A * pieceCard π A 0 ∧
      (j - 1) * m + diffCount A d₁ = #A * pieceCard π A 0 := by
  classical
  have hR : ∀ g ∈ webGroup (A : Set (ZMod n)), ∀ x y,
      diffCount A (y - x) = diffCount A (g.1 y - g.1 x) := fun g hg => WebIso.diffCount_eq hg
  have hR0 : diffCount A 0 = #A := by
    have := card_blocks A 0 0
    rw [sub_zero] at this
    rw [← this]; congr 1; ext z; simp
  have hcls : ∀ r, #(univ.filter fun x => π x = r) = j := card_class hn
  -- the class of 0
  obtain ⟨p, hp0, hp⟩ : ∃ p : ZMod n, p ≠ 0 ∧ π p = 0 := by
    by_contra! h
    have h1 : (univ.filter fun x => π x = 0) ⊆ {0} := fun x hx => by
      by_contra h0
      exact h x (by simpa using h0) (mem_filter.1 hx).2
    have := card_le_card h1
    rw [hcls, card_singleton] at this
    omega
  have hl : ∀ d, π d = 0 → d ≠ 0 → diffCount A d = diffCount A p := fun d hd hd0 => by
    obtain ⟨g, hg, -, h0, h1⟩ := h2 d p hd hp hd0 hp0
    have := hR g hg 0 d
    rwa [h0, h1, sub_zero, sub_zero] at this
  have hsum : ∀ (r : ZMod M) (e : ZMod n) (v : ℕ), π e = r →
      (∀ d, π d = r → d ≠ e → diffCount A d = v) →
      ∑ d with π d = r, diffCount A d = (j - 1) * v + diffCount A e := fun r e v he hv => by
    have he' : e ∈ univ.filter fun d => π d = r := by simp [he]
    rw [← sum_erase_add _ _ he', sum_congr rfl fun d hd => hv d
      (mem_filter.1 (mem_erase.1 hd).2).2 (mem_erase.1 hd).1, sum_const, card_erase_of_mem he',
      hcls, smul_eq_mul]
  have hl0 : (j - 1) * diffCount A p + #A = #A * pieceCard π A 0 := by
    rw [← sum_diffCount_class hs 0, hsum 0 0 _ (map_zero π) hl, hR0]
  have hlt := hlt _ hl0
  -- the class of 1
  have hS := sum_diffCount_class hs (1 : ZMod M)
  have hlev : ∀ ρ : ℕ, #{d | π d = 1 ∧ diffCount A d = ρ} ≤ 1 ∨
      j - 1 ≤ #{d | π d = 1 ∧ diffCount A d = ρ} := fun ρ => by
    have := card_piece_le_or_le (π := π) hn hMj hD (S := univ.filter fun d => diffCount A d = ρ)
      (r := 1) fun p p' h h' hp hp' => by
        obtain ⟨g, hg, hgc, h0, h1⟩ := h2 p p' h h' hp hp'
        exact ⟨(g.1, g.1), fun y z => by simp [← hR g hg], fun z => by simp only [hgc], h0, h1⟩
    simpa [pieceCard] using this
  obtain ⟨m, hm⟩ : ∃ m, j - 1 ≤ #{d | π d = 1 ∧ diffCount A d = m} := by
    by_contra! hcon
    have hinj : Set.InjOn (diffCount A) (univ.filter fun d => π d = 1 : Finset (ZMod n)) := by
      intro d hd e he hde
      have h1 := (hlev (diffCount A e)).resolve_right (hcon _).not_ge
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd he
      exact card_le_one.1 h1 d (by simp [hd, hde]) e (by simp [he])
    have h1 := card_mul_pred_le_two_mul_sum ((univ.filter fun d => π d = 1).image (diffCount A))
    rw [card_image_of_injOn hinj, hcls, sum_image hinj, hS] at h1
    omega
  obtain ⟨d₁, hd₁, hm'⟩ : ∃ d₁, π d₁ = 1 ∧ ∀ d, π d = 1 → d ≠ d₁ → diffCount A d = m := by
    have h1 : #{d | π d = 1 ∧ ¬ diffCount A d = m} ≤ 1 := by
      have h3 := card_filter_add_card_filter_not (s := univ.filter fun d => π d = 1)
        (fun d => diffCount A d = m)
      rw [filter_filter, filter_filter, hcls] at h3
      omega
    by_cases h3 : ∃ d, π d = 1 ∧ ¬ diffCount A d = m
    · obtain ⟨d₁, h4, h5⟩ := h3
      refine ⟨d₁, h4, fun d hd hne => by_contra fun h6 => hne ?_⟩
      exact card_le_one.1 h1 d (by simp [hd, h6]) d₁ (by simp [h4, h5])
    · push Not at h3
      exact ⟨1, map_one π, fun d hd _ => h3 d hd⟩
  refine ⟨_, m, d₁, hl, hd₁, hm', not_le.1 (fun h => hM1 ?_), hl0, ?_⟩
  · have := mem_chordPer_of_diffCount h
    rw [hA, AddSubgroup.mem_bot] at this
    rw [← hd₁, this, map_zero]
  · rw [← hS, hsum 1 d₁ m hd₁ hm']

end Values

/-! ### Modulo 6 -/

private theorem sum_six (E : Fin 6 → ℤ) :
    ((E 0 - E 3) - (E 2 - E 5)) ^ 2 + ((E 0 - E 3) - (E 2 - E 5)) * ((E 2 - E 5) - (E 4 - E 1)) +
      ((E 2 - E 5) - (E 4 - E 1)) ^ 2 =
    ∑ r : Fin 6, (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) r * ∑ c, E (c + r) * E c := by
  simp only [Fin.sum_univ_six]
  norm_num
  ring

/-- The numbers of notes modulo 6: a combination of the interval counts is `u² + u v + v²`. -/
theorem exists_sq_add_mul_add_sq {n : ℕ} [NeZero n] (ρ : ZMod n →+* ZMod 6)
    (A : Finset (ZMod n)) : ∃ u v : ℤ, u ^ 2 + u * v + v ^ 2 =
      ∑ d, (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) (ρ d) * diffCount A d := by
  let E : ZMod 6 → ℤ := fun r => pieceCard ρ A r
  have h1 : ∀ r, ∑ d with ρ d = r, (diffCount A d : ℤ) = ∑ c, E (c + r) * E c := by
    intro r
    have h2 : ∀ d, (diffCount A d : ℤ) = ∑ x, ind A (x + d) * ind A x := fun d =>
      (sum_ind_mul A d).symm
    have h3 : ∀ r, E r = ∑ x, if ρ x = r then ind A x else 0 := fun r => by
      simp only [E, pieceCard, ← filter_filter, ind, ← sum_filter]
      simp [filter_filter, and_comm]
    simp_rw [h2]
    rw [sum_comm]
    have h4 : ∀ x, ∑ d with ρ d = r, ind A (x + d) * ind A x = E (ρ x + r) * ind A x := fun x => by
      rw [h3, ← sum_mul, sum_filter, ← Equiv.sum_comp (Equiv.addLeft x)
        (fun y => if ρ y = ρ x + r then ind A y else 0)]
      simp [map_add]
    rw [sum_congr rfl fun x _ => h4 x, ← sum_fiberwise univ ρ]
    refine sum_congr rfl fun c _ => ?_
    rw [h3 c, mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => ρ x = c)
      (fun x => E (c + r) * if ρ x = c then ind A x else 0)]
    rw [sum_eq_zero (s := univ.filter fun x => ¬ ρ x = c) fun x hx => by
      simp [(mem_filter.1 hx).2], add_zero]
    exact sum_congr rfl fun x hx => by simp [(mem_filter.1 hx).2]
  have h2 : ∑ d, (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) (ρ d) * diffCount A d =
      ∑ r : ZMod 6, (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) r * ∑ c, E (c + r) * E c := by
    rw [← sum_fiberwise univ ρ]
    refine sum_congr rfl fun r _ => ?_
    rw [← h1, mul_sum]
    exact sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2]
  refine ⟨(E 0 - E 3) - (E 2 - E 5), (E 2 - E 5) - (E 4 - E 1), ?_⟩
  rw [h2]
  exact sum_six E

theorem not_sq_add_mul_add_sq_105 (u v : ℤ) : u ^ 2 + u * v + v ^ 2 ≠ 105 := fun h => by
  have key : ∀ u v : ZMod 25, u ^ 2 + u * v + v ^ 2 ≠ 105 := by decide +kernel
  exact key u v (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 25) h)

theorem not_sq_add_mul_add_sq_70 (u v : ℤ) : u ^ 2 + u * v + v ^ 2 ≠ 70 := fun h => by
  have key : ∀ u v : ZMod 4, u ^ 2 + u * v + v ^ 2 ≠ 70 := by decide
  exact key u v (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h)

/-! ### Two or three parts -/

section Main

private theorem eq_105 : ∀ d : ZMod 210, ZMod.castHom (by norm_num : 2 ∣ 210) (ZMod 2) d = 1 →
    2 • d = 0 → d = 105 := by decide +kernel

private theorem eq_70 : ∀ d : ZMod 210, ZMod.castHom (by norm_num : 3 ∣ 210) (ZMod 3) d = 1 →
    3 • d = 0 → d = 70 := by decide +kernel

/-- The combination of the interval counts, for the three cases that are left. -/
private def comb (M a l ν m : ℕ) (d₁ : ZMod 210) (π : ZMod 210 →+* ZMod M) : ℤ :=
  ∑ d, (![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) (ZMod.castHom (by norm_num : 6 ∣ 210) (ZMod 6) d) *
    ((if d = 0 then a else if π d = 0 then l else if d = d₁ ∨ d = -d₁ then ν else m : ℕ) : ℤ)

private theorem comb_two : comb 2 104 51 0 52 105 (ZMod.castHom (by norm_num) _) = 105 := by
  decide +kernel

private theorem comb_three : comb 3 69 22 0 23 70 (ZMod.castHom (by norm_num) _) = 70 := by
  decide +kernel

private theorem comb_three' : comb 3 72 24 3 25 70 (ZMod.castHom (by norm_num) _) = 70 := by
  decide +kernel

variable [NeZero M] [NeZero j]

theorem card_eq_mul_pieceCard (hs : ∀ r, pieceCard π A r = pieceCard π A 0) :
    #A = M * pieceCard π A 0 := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun x _ => mem_coe.2 (mem_univ _),
    sum_congr rfl fun r _ => (?_ : _ = pieceCard π A 0), sum_const, card_univ, ZMod.card,
    smul_eq_mul]
  rw [← hs r, pieceCard]
  congr 1
  ext x
  simp [and_comm]

/-- The case of at most half of the notes. -/
theorem not_forall_pieceCard_eq_of_le (hM : M = 2 ∧ j = 105 ∨ M = 3 ∧ j = 70) (hn : n = M * j)
    (h2 : ∀ p p' : ZMod n, π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ webGroup (A : Set (ZMod n)), (∀ x, π (g.1 x) = π x) ∧ g.1 0 = 0 ∧ g.1 p = p')
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hle : 2 * pieceCard π A 0 ≤ j) :
    ¬ ∀ r, pieceCard π A r = pieceCard π A 0 := by
  classical
  intro hs
  have hcard := card_eq_mul_pieceCard hs
  have hMj : M.Coprime j := by rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hM1 : (1 : ZMod M) ≠ 0 := by rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hD : ZMod.OnlyTrivialDifferenceSets j := by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · convert onlyTrivialDifferenceSets_105
    · convert onlyTrivialDifferenceSets_70
  generalize hsv : pieceCard π A 0 = s at *
  obtain ⟨l, m, d₁, hl, hd₁, hm, hν, e1, e2⟩ := exists_diffCount_eq hn hMj hM1 hD
    (by rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) h2 hA (by rwa [hsv]) (fun l hl => by
      rw [hsv, hcard] at hl
      rw [hsv, hcard]
      rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : s ≤ 52 := by omega
        nlinarith
      · have : s ≤ 35 := by omega
        interval_cases s <;> omega)
  rw [hsv, hcard] at e1 e2
  rw [hcard] at hν
  generalize hνv : diffCount A d₁ = ν at *
  have hnum : (M = 2 ∧ s = 52 ∧ l = 51 ∧ m = 52 ∧ ν = 0) ∨
      (M = 3 ∧ s = 23 ∧ l = 22 ∧ m = 23 ∧ ν = 0) ∨
      (M = 3 ∧ s = 24 ∧ l = 24 ∧ m = 25 ∧ ν = 3) := by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : s ≤ 52 := by omega
      interval_cases s <;> omega
    · have : s ≤ 35 := by omega
      interval_cases s <;> omega
  have hne : m ≠ ν := by omega
  -- the exceptional interval
  have hfix : M • d₁ = 0 := by
    refine nsmul_eq_zero_of_fixed (π := π)
      (N := {a | ∃ b, (a, b) ∈ webGroup (A : Set (ZMod n)) ∧ ∀ x, π (a x) = π x}) ?_ ?_ ?_ ?_
    · rintro a ⟨b, hab, ha⟩ t
      refine ⟨Equiv.addRight (-t) * b * Equiv.addRight t, mul_mem (mul_mem
        (addRight_mem_webGroup _ (-t)) hab) (addRight_mem_webGroup _ t), fun x => ?_⟩
      simp [ha]
    · intro p p' h h' hp hp'
      obtain ⟨g, hg, hgc, h0, h1⟩ := h2 p p' h h' hp hp'
      exact ⟨g.1, ⟨g.2, hg, hgc⟩, h0, h1⟩
    · intro p
      have h3 : 2 < #(univ.filter fun x => π x = 0) := by
        rw [card_class hn]; rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (card_le_two (a := (0 : ZMod n)) (b := p)) h3)
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx hx'
      exact ⟨x, hx, hx'.1, hx'.2⟩
    · rintro a ⟨b, hab, ha⟩ h0
      by_contra h
      have h3 := WebIso.diffCount_eq hab 0 d₁
      rw [h0, sub_zero, sub_zero, hνv, hm _ ((ha _).trans hd₁) h] at h3
      exact hne h3.symm
  have hR0 : diffCount A 0 = M * s := by
    have := card_blocks A 0 0
    rw [sub_zero] at this
    rw [← hcard, ← this]; congr 1; ext z; simp
  have hneg : ∀ d, π d = -1 → d ≠ -d₁ → diffCount A d = m := fun d hd h => by
    rw [← diffCount_neg]
    exact hm _ (by rw [map_neg, hd, neg_neg]) fun h3 => h (by rw [← h3, neg_neg])
  have hneg1 : diffCount A (-d₁) = ν := by rw [diffCount_neg, hνv]
  have hR : ∀ d, diffCount A d = if d = 0 then M * s else if π d = 0 then l else
      if d = d₁ ∨ d = -d₁ then ν else m := fun d => by
    have h3 : ∀ r : ZMod M, r = 0 ∨ r = 1 ∨ r = -1 := by
      rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    split_ifs with h4 h5 h6
    · rw [h4, hR0]
    · exact hl d h5 h4
    · rcases h6 with rfl | rfl
      · exact hνv
      · exact hneg1
    · rcases h3 (π d) with h7 | h7 | h7
      · exact absurd h7 h5
      · exact hm d h7 fun h8 => h6 (.inl h8)
      · exact hneg d h7 fun h8 => h6 (.inr h8)
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : n = 210 := hn
    obtain rfl : π = ZMod.castHom (by norm_num) (ZMod 2) := Subsingleton.elim _ _
    obtain rfl : d₁ = 105 := eq_105 d₁ hd₁ hfix
    obtain ⟨u, v, huv⟩ := exists_sq_add_mul_add_sq (ZMod.castHom (by norm_num) (ZMod 6)) A
    simp_rw [hR] at huv
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ : 2 = 2 ∧ s = 52 ∧ l = 51 ∧ m = 52 ∧ ν = 0 := by omega
    refine not_sq_add_mul_add_sq_105 u v (huv.trans ?_)
    refine Eq.trans ?_ comb_two; unfold comb; congr!
  · obtain rfl : n = 210 := hn
    obtain rfl : π = ZMod.castHom (by norm_num) (ZMod 3) := Subsingleton.elim _ _
    obtain rfl : d₁ = 70 := eq_70 d₁ hd₁ hfix
    obtain ⟨u, v, huv⟩ := exists_sq_add_mul_add_sq (ZMod.castHom (by norm_num) (ZMod 6)) A
    simp_rw [hR] at huv
    refine not_sq_add_mul_add_sq_70 u v (huv.trans ?_)
    rcases hnum with h | ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩
    · omega
    · refine Eq.trans ?_ comb_three; unfold comb; congr!
    · refine Eq.trans ?_ comb_three'; unfold comb; congr!

/-- **On 210 notes, two or three parts do not meet a chord without period in equal numbers.** -/
theorem not_forall_pieceCard_eq (hM : M = 2 ∧ j = 105 ∨ M = 3 ∧ j = 70) (hn : n = M * j)
    (h2 : ∀ p p' : ZMod n, π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ webGroup (A : Set (ZMod n)), (∀ x, π (g.1 x) = π x) ∧ g.1 0 = 0 ∧ g.1 p = p')
    (hA : chordPer (A : Set (ZMod n)) = ⊥) : ¬ ∀ r, pieceCard π A r = pieceCard π A 0 := by
  classical
  intro hs
  have hc : ∀ r, pieceCard π A r + pieceCard π Aᶜ r = j := fun r => by
    rw [← card_class (π := π) hn r, pieceCard, pieceCard, ← filter_filter, ← filter_filter]
    simp only [mem_compl]
    exact card_filter_add_card_filter_not _
  rcases le_or_gt (2 * pieceCard π A 0) j with h | h
  · exact not_forall_pieceCard_eq_of_le hM hn h2 hA h hs
  · refine not_forall_pieceCard_eq_of_le (π := π) (A := Aᶜ) hM hn (fun p p' h h' hp hp' => ?_) ?_
      (by have h3 := hc 0; omega) fun r => by
        have := hc 0; have := hc r; have := hs r; omega
    · obtain ⟨g, hg, h3⟩ := h2 p p' h h' hp hp'
      refine ⟨g, fun y z => ?_, h3⟩
      simpa using not_congr (hg y z)
    · rw [← hA]
      ext v
      refine forall_congr' fun x => ?_
      simp [not_iff_not]

/-- **Two parts of 105 notes or three of 70: the chord is typed.** -/
theorem isTyped_of_two_or_three (hM : M = 2 ∧ j = 105 ∨ M = 3 ∧ j = 70) (hn : n = M * j)
    {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}
    (hG : G ≤ webGroup (A : Set (ZMod n)))
    (hT : ∀ t : ZMod n, (Equiv.addRight t, Equiv.addRight t) ∈ G)
    (hcls : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (hA : chordPer (A : Set (ZMod n)) = ⊥) : IsTyped π A := by
  have hMj : M.Coprime j := by rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hD : ZMod.OnlyTrivialDifferenceSets j := by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · convert onlyTrivialDifferenceSets_105
    · convert onlyTrivialDifferenceSets_70
  refine isTyped_of_pieceCard_ne (j := j) (by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨rfl, by decide⟩) hn hMj
    (by rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) hD hG hT hcls h2 ?_
  refine not_forall_pieceCard_eq hM hn (fun p p' h h' hp hp' => ?_) hA
  have hcl : ∀ g ∈ G, ∃ α : Equiv.Perm (ZMod M), ∀ x, α (π x) = π (g.1 x) := fun g hg =>
    exists_classPerm (π := π) g.1 fun x y h => (hcls g hg x y).1 h
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨g, hg, h0, h1⟩ := h2 p p' h h' hp hp'
    obtain ⟨α, hα⟩ := hcl g hg
    refine ⟨g, hG hg, fun x => ?_, h0, h1⟩
    rw [← hα, perm_two_eq_of_zero α (by rw [← map_zero π, hα, h0])]
  · let K : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) :=
      { carrier := {g | g ∈ G ∧ ∀ x, π (g.1 x) = π x}
        one_mem' := ⟨one_mem _, fun _ => rfl⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x => by simp [ha.2, hb.2]⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x => by
          have := ha.2 (a.1⁻¹ x)
          simpa using this.symm⟩ }
    obtain ⟨g, hg, h0, h1⟩ := exists_mem_of_sq (K := K) hn (by decide) hcls h2
      (fun g hg h0 => by
        obtain ⟨α, hα⟩ := hcl g hg
        refine ⟨mul_mem hg hg, fun x => ?_⟩
        change π (g.1 (g.1 x)) = π x
        rw [← hα, ← hα, perm_three_sq_eq_of_zero α (by rw [← map_zero π, hα, h0])]) h h' hp hp'
    exact ⟨g, hG hg.1, hg.2, h0, h1⟩

end Main

end OrbitCover.Squarefree
