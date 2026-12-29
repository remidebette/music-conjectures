module

public import MusicConjectures.Chords.BCISectionCases
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Webs 2-transitive on small parts: equal interval counts

Let `n = N q`, `q` a prime that does not divide `N`, and `A` a chord whose intervals `d` and `d + v`
occur the same number of times, for `v` a multiple of `N` and `d` not one (`ConstCounts`). This is
the case that `exists_isSection` leaves. Suppose that each class modulo `N` but at most one has
`s` notes of `A`, `0 < s < q`.

* `ConstCounts.false_of_two_or_three`: impossible for 105 pairs and for 70 triples. With `u`, `v`
  from the numbers of notes modulo `q`, `u ^ 2` or `u ^ 2 + u v + v ^ 2` is the number `N` or
  `N - 1` of classes that are not empty and not full.
* `count_eq_four`: 28 translates of one function on `ZMod 7`, whose sum of values is not a multiple
  of 7, have a constant sum only if each translation is used 4 times. (The function is invertible in
  the group algebra of `ZMod 7` over the field with 7 elements, by its 7-th power.)
* `ConstCounts.fixes_all`: for 30 blocks of 7 notes, a symmetry that commutes with the translation
  by 30, of order a power of 5 on the blocks, and that fixes one block fixes them all.
-/

@[expose] public section

open Finset ZMod

namespace OrbitCover.Squarefree

variable {n N q : ℕ} [NeZero n] {π : ZMod n →+* ZMod N} {A : Finset (ZMod n)}

/-- The intervals `d` and `d + v`, `v` a multiple of `N` and `d` not one, occur equally often. -/
def ConstCounts (π : ZMod n →+* ZMod N) (A : Finset (ZMod n)) : Prop :=
  ∀ d v, π d ≠ 0 → π v = 0 → diffCount A (d + v) = diffCount A d

/-! ### Pairs and triples -/

private theorem card_step_two : ∀ B : ZMod 2 → Bool, #{t | B t = true ∧ ¬ B (t - 1) = true} =
    if 0 < #{t | B t = true} ∧ #{t | B t = true} < 2 then 1 else 0 := by decide

private theorem card_step_three : ∀ B : ZMod 3 → Bool, #{t | B t = true ∧ ¬ B (t - 1) = true} =
    if 0 < #{t | B t = true} ∧ #{t | B t = true} < 3 then 1 else 0 := by decide

/-- For `q` = 2 or 3, an interval `e` of a class of `q` notes: the notes `z` of `A` with `z - e` not
in `A` count the classes that are not empty and not full. -/
theorem card_eq_diffCount_add [NeZero N] (hq : q = 2 ∨ q = 3) (hn : n = N * q) (hNq : N.Coprime q)
    (ρ : ZMod n →+* ZMod q) {e : ZMod n} (he : π e = 0) (he' : ρ e = 1) :
    #A = diffCount A e + #{r | 0 < pieceCard π A r ∧ pieceCard π A r < q} := by
  classical
  have : NeZero q := ⟨by omega⟩
  have h1 := card_blocks A 0 e
  rw [sub_zero] at h1
  have h2 := card_filter_add_card_filter_not (s := A) (fun z => z - e ∈ A)
  rw [← h2, ← h1]
  congr 1
  · congr 1; ext z; simp
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _),
    card_filter]
  refine sum_congr rfl fun r _ => ?_
  choose y hy1 hy2 using exists_coords hn hNq π ρ r
  have hyy : ∀ {x}, π x = r → y (ρ x) = x := fun h =>
    eq_of_coords hn hNq (π := π) (ρ := ρ) ((hy1 _).trans h.symm) (hy2 _)
  have hye : ∀ t, y t - e = y (t - 1) := fun t => by
    rw [← hyy (x := y t - e) (by rw [map_sub, he, hy1, sub_zero]), map_sub, hy2, he']
  have h3 : pieceCard π A r = #{t | decide (y t ∈ A) = true} := by
    symm
    refine card_bij (fun t _ => y t) (fun t ht => by simpa [hy1] using ht)
      (fun t _ t' _ h => by rw [← hy2 t, h, hy2]) fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨ρ x, by simpa [hyy hx.1] using hx.2, hyy hx.1⟩
  have h4 : #{x ∈ {z ∈ A | z - e ∉ A} | π x = r} =
      #{t | decide (y t ∈ A) = true ∧ ¬ decide (y (t - 1) ∈ A) = true} := by
    symm
    refine card_bij (fun t _ => y t) (fun t ht => by simpa [hy1, hye] using ht)
      (fun t _ t' _ h => by rw [← hy2 t, h, hy2]) fun x hx => ?_
    simp only [mem_filter] at hx
    refine ⟨ρ x, ?_, hyy hx.2⟩
    rw [mem_filter, ← hye, hyy hx.2]
    simpa using hx.1
  rw [h3, h4]
  rcases hq with rfl | rfl
  · convert card_step_two fun t => decide (y t ∈ A)
  · convert card_step_three fun t => decide (y t ∈ A)

/-- The classes modulo `q` for equal counts. -/
theorem ConstCounts.sum_eq (h : ConstCounts π A) (hn : n = N * q) (hNq : N.Coprime q)
    (ρ : ZMod n →+* ZMod q) {e : ZMod n} (he : π e = 0) (he' : ρ e = 1) :
    ∑ d with ρ d = 0, diffCount A d + diffCount A e = ∑ d with ρ d = 1, diffCount A d + #A := by
  classical
  have h1 : ∑ d with ρ d = 1, diffCount A d = ∑ d with ρ d = 0, diffCount A (d + e) := by
    symm
    refine sum_equiv (Equiv.addRight e) (fun d => ?_) fun d _ => rfl
    simp [he']
  have h0 : (0 : ZMod n) ∈ univ.filter fun d => ρ d = 0 := by simp
  have hR0 : diffCount A 0 = #A := by
    have := card_blocks A 0 0
    rw [sub_zero] at this
    rw [← this]; congr 1; ext z; simp
  rw [h1, ← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0, zero_add, hR0,
    sum_congr rfl fun d hd => (h d e (fun hd0 => (mem_erase.1 hd).1 ?_) he)]
  · ring
  · exact eq_of_coords hn hNq (π := π) (ρ := ρ) (by rw [hd0, map_zero])
      (by rw [(mem_filter.1 (mem_erase.1 hd).2).2, map_zero])

theorem not_sq_add_mul_add_sq_69 (u v : ℤ) : u ^ 2 + u * v + v ^ 2 ≠ 69 := fun h => by
  have key : ∀ u v : ZMod 9, u ^ 2 + u * v + v ^ 2 ≠ 69 := by decide
  exact key u v (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) h)

/-- **No equal counts for 105 pairs or 70 triples.** -/
theorem ConstCounts.false_of_two_or_three [NeZero N] (h : ConstCounts π A)
    (hNq' : N = 105 ∧ q = 2 ∨ N = 70 ∧ q = 3) (hn : n = N * q) {s : ℕ} (hs0 : 0 < s) (hsq : s < q)
    {r₀ : ZMod N} (hs : ∀ r, r ≠ r₀ → pieceCard π A r = s) : False := by
  classical
  have hNq : N.Coprime q := by rcases hNq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hq0 : NeZero q := ⟨by omega⟩
  let ρ : ZMod n →+* ZMod q := ZMod.castHom ⟨N, by rw [hn, mul_comm]⟩ _
  obtain ⟨e, he, he'⟩ := exists_coords hn hNq π ρ 0 1
  have h1 := h.sum_eq hn hNq ρ he he'
  have h2 := card_eq_diffCount_add (A := A) (by omega) hn hNq ρ he he'
  have h3 : N - 1 ≤ #{r | 0 < pieceCard π A r ∧ pieceCard π A r < q} := by
    have : #((univ : Finset (ZMod N)).erase r₀) = N - 1 := by
      rw [card_erase_of_mem (mem_univ r₀), card_univ, ZMod.card]
    rw [← this]
    refine card_le_card fun r hr => ?_
    rw [mem_filter, hs r (mem_erase.1 hr).1]
    exact ⟨mem_univ _, hs0, hsq⟩
  have h4 : #{r | 0 < pieceCard π A r ∧ pieceCard π A r < q} ≤ N :=
    (card_le_univ _).trans (ZMod.card N).le
  generalize #{r | 0 < pieceCard π A r ∧ pieceCard π A r < q} = c at h2 h3 h4
  have h5 := sum_diffCount_class_mod ρ A
  have h6 : (∑ d with ρ d = 0, diffCount A d : ℤ) - ∑ d with ρ d = 1, (diffCount A d : ℤ) = c := by
    have : ((∑ d with ρ d = 0, diffCount A d : ℕ) : ℤ) + diffCount A e =
      (∑ d with ρ d = 1, diffCount A d : ℕ) + #A := by exact_mod_cast h1
    push_cast at this
    have h7 : (#A : ℤ) = diffCount A e + c := by exact_mod_cast h2
    linarith
  rw [h5, h5] at h6
  rcases hNq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h8 : ((pieceCard ρ A 0 : ℤ) - pieceCard ρ A 1) ^ 2 = c := by
      rw [← h6]
      refine Eq.trans ?_ (congrArg₂ (· - ·) (Fin.sum_univ_two _) (Fin.sum_univ_two _)).symm
      change _ = (pieceCard ρ A 0 * pieceCard ρ A 0 + pieceCard ρ A 1 * pieceCard ρ A 1 : ℤ) -
        (pieceCard ρ A 1 * pieceCard ρ A 0 + pieceCard ρ A 0 * pieceCard ρ A 1)
      ring
    generalize (pieceCard ρ A 0 : ℤ) - pieceCard ρ A 1 = x at h8
    have h9 : x ≤ 10 := by nlinarith
    have h10 : -10 ≤ x := by nlinarith
    nlinarith
  · have h8 : ((pieceCard ρ A 0 : ℤ) - pieceCard ρ A 1) ^ 2 +
        ((pieceCard ρ A 0 : ℤ) - pieceCard ρ A 1) * ((pieceCard ρ A 1 : ℤ) - pieceCard ρ A 2) +
        ((pieceCard ρ A 1 : ℤ) - pieceCard ρ A 2) ^ 2 = c := by
      rw [← h6]
      refine Eq.trans ?_ (congrArg₂ (· - ·) (Fin.sum_univ_three _) (Fin.sum_univ_three _)).symm
      change _ = (pieceCard ρ A 0 * pieceCard ρ A 0 + pieceCard ρ A 1 * pieceCard ρ A 1 +
          pieceCard ρ A 2 * pieceCard ρ A 2 : ℤ) -
        (pieceCard ρ A 1 * pieceCard ρ A 0 + pieceCard ρ A 2 * pieceCard ρ A 1 +
          pieceCard ρ A 0 * pieceCard ρ A 2)
      ring
    obtain rfl | rfl : c = 69 ∨ c = 70 := by omega
    · exact not_sq_add_mul_add_sq_69 _ _ h8
    · exact not_sq_add_mul_add_sq_70 _ _ h8

/-! ### Translates of one function on `ZMod 7` -/

private theorem seven_nsmul : ∀ u : ZMod 7, 7 • u = 0 := by decide

/-- **28 translates of a function on `ZMod 7` with a constant sum.** -/
theorem count_eq_four {ι : Type*} (J : Finset ι) (δ : ι → ZMod 7) (g : ZMod 7 → ℕ)
    (hg : ¬ 7 ∣ ∑ u, g u) (hJ : #J = 28) {c : ℕ} (h : ∀ t, ∑ m ∈ J, g (t - δ m) = c) (u : ZMod 7) :
    #{m ∈ J | δ m = u} = 4 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let k : ZMod 7 → ℕ := fun u => #{m ∈ J | δ m = u}
  have hk : ∑ u, k u = 28 := by
    rw [← hJ, card_eq_sum_card_fiberwise (f := δ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  have h1 : ∀ t, ∑ u, k u * g (t - u) = c := fun t => by
    rw [← h t, ← sum_fiberwise J δ]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, smul_eq_mul]
  have hshift : ∀ t, ∑ u, g (t - u) = ∑ u, g u := fun t =>
    Equiv.sum_comp (Equiv.subLeft t) g
  have hc : c = 4 * ∑ u, g u := by
    have h2 : ∑ t : ZMod 7, ∑ m ∈ J, g (t - δ m) = ∑ t : ZMod 7, c := sum_congr rfl fun t _ => h t
    have h3 : ∀ m ∈ J, ∑ t, g (t - δ m) = ∑ u, g u := fun m _ =>
      Equiv.sum_comp (Equiv.subRight (δ m)) g
    rw [sum_comm, sum_congr rfl h3, sum_const, hJ,
      sum_const, card_univ, ZMod.card, smul_eq_mul, smul_eq_mul] at h2
    omega
  -- in the group algebra
  have : CharP (AddMonoidAlgebra (ZMod 7) (ZMod 7)) 7 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 7) _).injective 7
  have hsingle : ∀ (t : ZMod 7) (f : ZMod 7 → ZMod 7),
      ∑ u, AddMonoidAlgebra.single t (f u) = AddMonoidAlgebra.single t (∑ u, f u) := fun t f =>
    (map_sum (AddMonoidAlgebra.singleAddHom t) f univ).symm
  let G : AddMonoidAlgebra (ZMod 7) (ZMod 7) := ∑ u, .single u (g u : ZMod 7)
  let K : AddMonoidAlgebra (ZMod 7) (ZMod 7) := ∑ u, .single u ((k u : ZMod 7) - 4)
  have hKG : K * G = 0 := by
    have h2 : K * G = ∑ t, ∑ u, .single t (((k u : ZMod 7) - 4) * g (t - u)) := by
      simp only [K, G]
      rw [sum_mul_sum,
        sum_comm (s := univ (α := ZMod 7)) (f := fun t u => AddMonoidAlgebra.single t _)]
      refine sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp (Equiv.subRight u)]
      refine sum_congr rfl fun t _ => ?_
      rw [AddMonoidAlgebra.single_mul_single]
      simp
    rw [h2]
    refine sum_eq_zero fun t _ => ?_
    rw [hsingle]
    have h3 : ∑ u, ((k u : ZMod 7) - 4) * g (t - u) = 0 := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib, ← mul_sum]
      have h4 := congrArg (Nat.cast : ℕ → ZMod 7) (h1 t)
      have h5 := congrArg (Nat.cast : ℕ → ZMod 7) (hshift t)
      push_cast [hc] at h4 h5
      rw [h4, h5, sub_self]
    rw [h3, AddMonoidAlgebra.single_zero]
  have hG7 : G ^ 7 = .single 0 ((∑ u, g u : ℕ) : ZMod 7) := by
    simp only [G]
    rw [sum_pow_char (p := 7)]
    simp_rw [AddMonoidAlgebra.single_pow, ZMod.pow_card]
    rw [Nat.cast_sum, ← hsingle]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    exact seven_nsmul u
  have hK0 : K = 0 := by
    have h2 : K * G ^ 7 = 0 := by rw [pow_succ', ← mul_assoc, hKG, zero_mul]
    have h3 : ((∑ u, g u : ℕ) : ZMod 7) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
    have h4 : G ^ 7 * .single 0 ((∑ u, g u : ℕ) : ZMod 7)⁻¹ = 1 := by
      rw [hG7, AddMonoidAlgebra.single_mul_single, mul_inv_cancel₀ h3, add_zero]
      rfl
    rw [← mul_one K, ← h4, ← mul_assoc, h2, zero_mul]
  have h2 : ∀ u, 4 ≤ k u := fun u => by
    have h3 := congrArg (fun f => f.coeff u) hK0
    have h4 : K.coeff u = (k u : ZMod 7) - 4 := by
      simp only [K]
      rw [AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
      simp [Finsupp.single_apply]
    have h5 : ((k u : ℕ) : ZMod 7) = ((4 : ℕ) : ZMod 7) := by
      rw [← sub_eq_zero]; exact_mod_cast h4.symm.trans h3
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h5
    omega
  change k u = 4
  by_contra h3
  have h4 : ∑ u : ZMod 7, 4 < ∑ u, k u :=
    sum_lt_sum (fun u _ => h2 u) ⟨u, mem_univ _, lt_of_le_of_ne (h2 u) (Ne.symm h3)⟩
  rw [hk, sum_const, card_univ, ZMod.card] at h4
  norm_num at h4

/-! ### 30 blocks of 7 notes -/

section Thirty

variable {π : ZMod n →+* ZMod 30} {C : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-- The piece of another size is empty or full. -/
theorem ConstCounts.seven_dvd (h : ConstCounts π A) (hn : n = 30 * 7) {s : ℕ} (hs0 : 0 < s)
    (hsq : s < 7) {r₀ : ZMod 30} (hs : ∀ r, r ≠ r₀ → pieceCard π A r = s) :
    7 ∣ pieceCard π A r₀ := by
  classical
  have h1 := sum_diffCount_class_mod π A 1
  have h2 : ∑ d with π d = 1, (diffCount A d : ℤ) = 7 * diffCount A 1 := by
    rw [sum_congr rfl fun d hd => (?_ : (diffCount A d : ℤ) = diffCount A 1), sum_const,
      card_class hn, nsmul_eq_mul]
    · rfl
    · have := h 1 (d - 1) (by rw [map_one]; decide)
        (by rw [map_sub, map_one, (mem_filter.1 hd).2, sub_self])
      rw [add_sub_cancel] at this
      rw [this]
  set t := pieceCard π A r₀
  have hE : ∀ r, (pieceCard π A r : ℤ) = s + if r = r₀ then (t : ℤ) - s else 0 := fun r => by
    split_ifs with hr
    · rw [hr]; ring
    · rw [hs r hr, add_zero]
  have h3 : ∑ c, (pieceCard π A (c + 1) : ℤ) * pieceCard π A c = 28 * s * s + 2 * s * t := by
    have h4 : ∀ c : ZMod 30, c + 1 = r₀ → c ≠ r₀ := fun c h1 h2 => by
      rw [h2, add_eq_left] at h1
      exact absurd h1 (by decide)
    have h5 : ∀ c, (pieceCard π A (c + 1) : ℤ) * pieceCard π A c = s * s +
        (if c = r₀ then ((t : ℤ) - s) * s else 0) + if c = r₀ - 1 then ((t : ℤ) - s) * s else 0 :=
      fun c => by
        rw [hE, hE c]
        by_cases h6 : c + 1 = r₀
        · rw [ite_eq_left h6, ite_eq_right (h4 c h6), ite_eq_right (h4 c h6),
            ite_eq_left (eq_sub_of_add_eq h6)]
          ring
        · rw [ite_eq_right h6, ite_eq_right (show ¬ c = r₀ - 1 from fun h7 => h6 (by
            rw [h7, sub_add_cancel]))]
          split_ifs <;> ring
    rw [sum_congr rfl fun c _ => h5 c, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ,
      sum_ite_eq' univ, sum_const, card_univ, ZMod.card]
    simp only [mem_univ, ite_true, nsmul_eq_mul]
    push_cast
    ring
  have h6 : 7 * diffCount A 1 = 28 * s * s + 2 * s * t := by
    exact_mod_cast h2.symm.trans (h1.trans h3)
  have h7 : 7 ∣ 2 * s * t := by
    refine (Nat.dvd_add_right (Dvd.intro (4 * s * s) (by ring))).1 (Dvd.intro _ h6)
  refine (Nat.Coprime.dvd_mul_left ?_).1 h7
  interval_cases s <;> decide

/-- **A symmetry that fixes one block fixes them all.** -/
theorem ConstCounts.fixes_all (h : ConstCounts π A) (hC : TwoTransParts π A C) (hn : n = 30 * 7)
    (hcomm : ∀ w ∈ C, ∀ x, w.1 (x + (30 : ℕ)) = w.1 x + (30 : ℕ))
    (hA : chordPer (A : Set (ZMod n)) = ⊥) {s : ℕ} (hs0 : 0 < s) (hsq : s < 7) {r₀ : ZMod 30}
    (hs : ∀ r, r ≠ r₀ → pieceCard π A r = s) {w : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)}
    (hw : w ∈ C) {k : ℕ} (hk : w.1 ^ 5 ^ k = 1) {x₀ : ZMod n} (hx₀ : π (w.1 x₀) = π x₀)
    (x : ZMod n) : π (w.1 x) = π x := by
  classical
  have hNq : Nat.Coprime 30 7 := by norm_num
  have hq : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsurj := ZMod.ringHom_surjective π
  let ρ : ZMod n →+* ZMod 7 := ZMod.castHom ⟨30, by rw [hn]⟩ _
  obtain ⟨e, he1, he2, -, he0, hev⟩ := exists_kerCoord hn hNq π ρ
  have headd : ∀ a b, e (a + b) = e a + e b := fun a b => by
    rw [← hev (e a + e b) (by rw [map_add, he1, he1, add_zero]), map_add, he2, he2]
  have hesub : ∀ a b, e (a - b) = e a - e b := fun a b => by
    rw [← hev (e a - e b) (by rw [map_sub, he1, he1, sub_zero]), map_sub, he2, he2]
  have hcm : ∀ g ∈ C, ∀ {v}, π v = 0 → ∀ x, g.1 (x + v) = g.1 x + v := fun g hg _ hv =>
    apply_add_of_commute hn hNq hq (hcomm g hg) hv
  have hcm2 : ∀ g ∈ C, ∀ {v}, π v = 0 → ∀ z, g.2 (z + v) = g.2 z + v := fun g hg v hv z => by
    have h1 := snd_eq_of_fst_eq hA (hC.le (mul_mem hg (hC.shift v)))
      (hC.le (mul_mem (hC.shift v) hg)) (Equiv.ext fun x => hcm g hg hv x)
    exact DFunLike.congr_fun h1 z
  -- the exceptional class
  have h7 := h.seven_dvd hn hs0 hsq hs
  have hsp : pieceCard π A r₀ = 0 ∨ pieceCard π A r₀ = 7 := by
    have := pieceCard_le_card (π := π) hn A r₀
    obtain ⟨c, hc⟩ := h7
    omega
  have hcls : ∀ r, pieceCard π A r = pieceCard π A r₀ ↔ r = r₀ := fun r =>
    ⟨fun h1 => by_contra fun h2 => by rw [hs r h2] at h1; omega, fun h1 => by rw [h1]⟩
  have hline : ∀ g ∈ C, ∀ y z, π z - π y = r₀ ↔ π (g.2 z) - π (g.1 y) = r₀ := fun g hg y z => by
    rw [← hcls, ← hcls (π (g.2 z) - _), pieceCard_eq_of_webIso (hC.le hg) (hC.cls g hg)]
  have hconstPiece : ∀ y z, π z - π y = r₀ → ∀ v, π v = 0 → (z - (y + v) ∈ A ↔ z - y ∈ A) := by
    intro y z hyz v hv
    have h1 : π (z - (y + v)) = r₀ := by rw [map_sub, map_add, hv, add_zero, hyz]
    have h2 : π (z - y) = r₀ := by rw [map_sub, hyz]
    rcases hsp with h3 | h3
    · exact iff_of_false (fun h4 => pieceCard_eq_zero_iff.1 h3 _ h4 h1)
        fun h4 => pieceCard_eq_zero_iff.1 h3 _ h4 h2
    · exact iff_of_true (mem_of_pieceCard_eq hn h3 h1) (mem_of_pieceCard_eq hn h3 h2)
  -- the pieces are translates of one set
  obtain ⟨y₁, hy₁⟩ := hsurj (r₀ + 1)
  have h10 : (1 : ZMod 30) ≠ 0 := by decide
  let W : Finset (ZMod 7) := univ.filter fun t => y₁ + e t ∈ A
  have hW : ∀ r, r ≠ r₀ → ∃ y, π y = r ∧ ∀ t, y + e t ∈ A ↔ t ∈ W := fun r hr => by
    obtain ⟨x1, hx1⟩ := hsurj 1
    obtain ⟨x2, hx2⟩ := hsurj (r - r₀)
    obtain ⟨g, hg, h1, h2⟩ := hC.two 0 x1 0 x2 (by rw [map_zero, hx1]; exact h10.symm)
      (by rw [map_zero, hx2]; exact (sub_ne_zero.2 hr).symm)
    refine ⟨g.2 y₁ - g.1 0, ?_, fun t => ?_⟩
    · have h3 := (hline g hg x1 y₁).1 (by rw [hy₁, hx1, add_sub_cancel_right])
      rw [h2, hx2, sub_eq_iff_eq_add] at h3
      rw [map_sub, h1, map_zero, sub_zero, h3]; ring
    · have h3 := hC.le hg 0 (y₁ + e t)
      rw [hcm2 g hg (he1 t), sub_zero] at h3
      simp only [W, mem_filter, mem_univ, true_and]
      rw [show g.2 y₁ - g.1 0 + e t = g.2 y₁ + e t - g.1 0 by ring]
      exact h3.symm
  have hWs : #W = s := by
    rw [← hs (r₀ + 1) (by rw [ne_eq, add_eq_left]; exact h10), pieceCard]
    refine card_bij (fun t _ => y₁ + e t) (fun t ht => ?_) (fun t _ t' _ h1 => ?_) fun x hx => ?_
    · simpa [hy₁, he1, W] using ht
    · rw [← he2 t, add_left_cancel h1, he2]
    · simp only [mem_filter, mem_univ, true_and] at hx
      have h1 : y₁ + e (ρ (x - y₁)) = x := by
        rw [hev _ (by rw [map_sub, hx.1, hy₁, sub_self]), add_sub_cancel]
      exact ⟨ρ (x - y₁), by simp only [W, mem_filter, mem_univ, true_and, h1]; exact hx.2, h1⟩
  -- its interval counts
  let g : ZMod 7 → ℕ := fun u => #{a | a ∈ W ∧ a - u ∈ W}
  have hgsum : ∑ u, g u = s * s := by
    have h1 : ∀ u, g u = ∑ a ∈ W, if a - u ∈ W then 1 else 0 := fun u => by
      rw [← card_filter]
      refine congrArg card ?_
      ext a; simp
    simp_rw [h1]
    rw [sum_comm, sum_congr rfl fun a _ => (?_ : _ = s), sum_const, hWs, smul_eq_mul]
    rw [← hWs, ← card_filter]
    exact card_equiv (Equiv.subLeft a) fun u => by simp
  have hg7 : ¬ 7 ∣ ∑ u, g u := by
    rw [hgsum]; interval_cases s <;> decide
  have hgper : ∀ d d', (∀ t, g (t - d) = g (t - d')) → d = d' := fun d d' h1 => by
    by_contra hne
    have : Fact (Nat.Prime 7) := ⟨hq⟩
    have h2 : ∀ u, g (u + (d' - d)) = g u := fun u => by
      have := h1 (u + d')
      rwa [add_sub_cancel_right, add_sub_assoc] at this
    have h3 : ∀ (j : ℕ) u, g (u + j * (d' - d)) = g u := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        intro u
        rw [show u + ((j + 1 : ℕ) : ZMod 7) * (d' - d) = u + j * (d' - d) + (d' - d) by
          push_cast; ring, h2, ih]
    have h4 : ∀ u, g u = g 0 := fun u => by
      have h5 := h3 (u / (d' - d)).val 0
      rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne)), zero_add]
        at h5
    refine hg7 ⟨g 0, ?_⟩
    rw [sum_congr rfl fun u _ => h4 u, sum_const, card_univ, ZMod.card, smul_eq_mul]
  -- the actions on the classes of notes and of blocks
  obtain ⟨μ, hμ⟩ := exists_classPerm (π := π) w.1 fun x y h1 => (hC.cls w hw x y).1 h1
  have hμk : μ^[5 ^ k] = id := by
    funext r
    obtain ⟨x, rfl⟩ := hsurj r
    have h1 : ∀ j : ℕ, μ^[j] (π x) = π ((w.1 ^ j) x) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hμ, pow_succ']; rfl
    rw [h1, hk]; rfl
  have hν : ∀ z, π (w.2 z) = μ (π z - r₀) + r₀ := fun z => by
    obtain ⟨y, hy⟩ := hsurj (π z - r₀)
    have h1 := (hline w hw y z).1 (by rw [hy, sub_sub_cancel])
    rw [← hy, hμ, ← h1]; ring
  -- a second class that `w` fixes
  obtain ⟨x₁, hx₁, h01⟩ : ∃ x₁, π (w.1 x₁) = π x₁ ∧ π x₀ ≠ π x₁ := by
    have h1 := Equiv.Perm.card_fixedPoints_modEq hμk
    rw [ZMod.card] at h1
    have h2 : 0 < Fintype.card (Function.fixedPoints μ) :=
      Fintype.card_pos_iff.2 ⟨⟨π x₀, by rw [Function.mem_fixedPoints, Function.IsFixedPt, hμ, hx₀]⟩⟩
    have h3 : 1 < Fintype.card (Function.fixedPoints μ) := by
      by_contra h4
      have h5 : Fintype.card (Function.fixedPoints μ) = 1 := by omega
      rw [h5] at h1
      exact absurd h1 (by decide)
    obtain ⟨⟨r, hr⟩, h4⟩ := Fintype.exists_ne_of_one_lt_card h3
      ⟨π x₀, by rw [Function.mem_fixedPoints, Function.IsFixedPt, hμ, hx₀]⟩
    obtain ⟨x₁, rfl⟩ := hsurj r
    exact ⟨x₁, by rw [← hμ]; exact hr, fun h5 => h4 (Subtype.ext h5.symm)⟩
  -- the notes of a class that `w` fixes are fixed
  have hfix : ∀ x, π (w.1 x) = π x → w.1 x = x := fun x hx => by
    set v := w.1 x - x with hv
    have hv0 : π v = 0 := by rw [hv, map_sub, hx, sub_self]
    have h1 : w.1 x = x + v := by rw [hv, add_sub_cancel]
    have h2 : ∀ j : ℕ, (w.1 ^ j) x = x + j • v := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hcm w hw (by rw [map_nsmul, hv0, smul_zero]), h1,
          succ_nsmul]; ring
    have h3 := h2 (5 ^ k)
    rw [hk, Equiv.Perm.one_apply, left_eq_add] at h3
    have h4 := congrArg ρ h3
    rw [map_nsmul, nsmul_eq_mul, map_zero] at h4
    have h5 : IsUnit ((5 ^ k : ℕ) : ZMod 7) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_left _ (by norm_num))
    have h6 : v = 0 := by
      rw [← hev v hv0, h5.mul_right_eq_zero.1 h4, he0]
    rw [h1, h6, add_zero]
  -- the blocks through a note of each class
  let F : ZMod 30 → ZMod 7 → ℕ := fun m t => #{z | π z = m ∧ z - x₀ ∈ A ∧ z - (x₁ + e t) ∈ A}
  have hF : ∀ t, ∑ m, F m t = diffCount A (x₁ - x₀) := fun t => by
    rw [← h (x₁ - x₀) (e t) (by rw [map_sub, sub_ne_zero]; exact h01.symm) (he1 t),
      show x₁ - x₀ + e t = x₁ + e t - x₀ by ring, ← card_blocks,
      card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun m _ => ?_
    rw [filter_filter]
    refine congrArg card ?_
    ext z; simp [and_comm]
  have hFw : ∀ m t, F (μ (m - r₀) + r₀) t = F m t := fun m t => by
    symm
    refine card_equiv w.2 fun z => ?_
    have h1 := hC.le hw x₀ z
    have h2 := hC.le hw (x₁ + e t) z
    rw [hfix x₀ hx₀] at h1
    rw [hcm w hw (he1 t), hfix x₁ hx₁] at h2
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr ?_ (and_congr h1 h2)
    rw [hν]
    simp
  have hF0 : ∀ m, m = π x₀ + r₀ ∨ m = π x₁ + r₀ → ∀ t, F m t = F m 0 := by
    rintro m (rfl | rfl) t
    · refine card_equiv (Equiv.addRight (-e t)) fun z => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
      rw [map_add, map_neg, he1, neg_zero, add_zero, he0, add_zero]
      refine and_congr_right fun hz => and_congr ?_ (iff_of_eq (by congr 1; ring))
      have h1 := hconstPiece x₀ z (by rw [hz]; ring) (e t) (he1 t)
      rw [← h1]
      exact iff_of_eq (by congr 1; ring)
    · refine congrArg card ?_
      refine filter_congr fun z _ => and_congr_right fun hz => and_congr_right fun _ => ?_
      rw [he0, add_zero]
      exact hconstPiece x₁ z (by rw [hz]; ring) (e t) (he1 t)
  let J : Finset (ZMod 30) := (univ.erase (π x₀ + r₀)).erase (π x₁ + r₀)
  have hmem : π x₁ + r₀ ∈ univ.erase (π x₀ + r₀) :=
    mem_erase.2 ⟨fun h1 => h01 (add_right_cancel h1).symm, mem_univ _⟩
  have hJ : #J = 28 := by
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hJm : ∀ {m}, m ∈ J ↔ m ≠ π x₁ + r₀ ∧ m ≠ π x₀ + r₀ := fun {m} => by simp [J]
  have hδ : ∀ m, ∃ δ, m ∈ J → ∀ t, F m t = g (t - δ) := fun m => by
    by_cases hm : m ∈ J
    swap
    · exact ⟨0, fun h1 => (hm h1).elim⟩
    obtain ⟨hm1, hm0⟩ := hJm.1 hm
    obtain ⟨y, hy, hyW⟩ := hW (m - π x₀) fun h1 => hm0 (by rw [← h1]; ring)
    obtain ⟨y', hy', hyW'⟩ := hW (m - π x₁) fun h1 => hm1 (by rw [← h1]; ring)
    refine ⟨ρ (x₀ + y - x₁ - y'), fun _ t => ?_⟩
    have h1 : e (ρ (x₀ + y - x₁ - y')) = x₀ + y - x₁ - y' := hev _ (by
      rw [map_sub, map_sub, map_add, hy, hy']; ring)
    symm
    refine card_bij (fun a _ => x₀ + y + e a) (fun a ha => ?_) (fun a _ a' _ h2 => ?_)
      fun z hz => ?_
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      refine ⟨by rw [map_add, map_add, he1, hy]; ring, ?_, ?_⟩
      · rw [show x₀ + y + e a - x₀ = y + e a by ring, hyW]; exact ha.1
      · rw [show x₀ + y + e a - (x₁ + e t) = y' + e (a - (t - ρ (x₀ + y - x₁ - y'))) by
          rw [hesub, hesub, h1]; ring, hyW']
        exact ha.2
    · rw [← he2 a, add_left_cancel h2, he2]
    · simp only [mem_filter, mem_univ, true_and] at hz
      have h2 : e (ρ (z - x₀ - y)) = z - x₀ - y := hev _ (by
        rw [map_sub, map_sub, hy, hz.1]; ring)
      refine ⟨ρ (z - x₀ - y), ?_, by rw [h2]; ring⟩
      rw [mem_filter, ← hyW, ← hyW', hesub, hesub, h1, h2]
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [show y + (z - x₀ - y) = z - x₀ by ring]; exact hz.2.1
      · rw [show y' + (z - x₀ - y - (e t - (x₀ + y - x₁ - y'))) = z - (x₁ + e t) by ring]
        exact hz.2.2
  choose δ hδ using hδ
  have hfour := count_eq_four J δ g hg7 hJ
    (c := diffCount A (x₁ - x₀) - F (π x₀ + r₀) 0 - F (π x₁ + r₀) 0) fun t => by
      rw [← hF t, ← add_sum_erase _ _ (mem_univ (π x₀ + r₀)), ← add_sum_erase _ _ hmem,
        hF0 _ (.inl rfl) t, hF0 _ (.inr rfl) t, sum_congr rfl fun m hm => (hδ m hm t).symm]
      change _ = _ + (_ + ∑ m ∈ J, F m t) - _ - _
      omega
  -- `w` keeps the translations
  let lam : ZMod 30 → ZMod 30 := fun m => μ (m - r₀) + r₀
  have hlam : ∀ m, lam (m + r₀) = μ m + r₀ := fun m => by simp only [lam, add_sub_cancel_right]
  have hμ0 : μ (π x₀) = π x₀ := by rw [hμ, hx₀]
  have hμ1 : μ (π x₁) = π x₁ := by rw [hμ, hx₁]
  have hlamJ : ∀ m, m ∈ J → lam m ∈ J := fun m hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + r₀ := ⟨m - r₀, by ring⟩
    rw [hJm] at hm ⊢
    rw [hlam]
    simp only [ne_eq, add_left_inj] at hm ⊢
    exact ⟨fun h1 => hm.1 (μ.injective (h1.trans hμ1.symm)),
      fun h1 => hm.2 (μ.injective (h1.trans hμ0.symm))⟩
  have hlamδ : ∀ m, m ∈ J → δ (lam m) = δ m := fun m hm => hgper _ _ fun t => by
    rw [← hδ m hm, ← hδ _ (hlamJ m hm)]
    exact hFw m t
  have hlamk : ∀ m, lam^[5 ^ k] m = m := fun m => by
    have h1 : ∀ (j : ℕ) m, lam^[j] (m + r₀) = μ^[j] m + r₀ := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => intro m; rw [Function.iterate_succ_apply, hlam, ih]; rfl
    have h2 := h1 (5 ^ k) (m - r₀)
    rwa [hμk, id, sub_add_cancel] at h2
  have hall : ∀ m ∈ J, lam m = m := fun m hm => by
    let D : Finset (ZMod 30) := {m' ∈ J | δ m' = δ m}
    have hD : ∀ x ∈ D, lam x ∈ D := fun x hx => by
      rw [mem_filter] at hx ⊢
      exact ⟨hlamJ x hx.1, by rw [hlamδ x hx.1, hx.2]⟩
    let f : D → D := fun x => ⟨lam x.1, hD x.1 x.2⟩
    have hf : ∀ (j : ℕ) x, (f^[j] x).1 = lam^[j] x.1 := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => intro x; rw [Function.iterate_succ_apply, ih]; rfl
    have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 5) (n := k)
      (funext fun x => Subtype.ext (by rw [hf, hlamk]; rfl))
    rw [Fintype.card_coe, show #D = 4 from hfour _] at h1
    have h2 : Fintype.card (Function.fixedPoints f) ≤ 4 := by
      rw [← show #D = 4 from hfour _, ← Fintype.card_coe]
      exact Fintype.card_subtype_le _
    have h3 : Fintype.card (Function.fixedPoints f) = Fintype.card D := by
      rw [Fintype.card_coe, show #D = 4 from hfour _]
      have : 4 % 5 = Fintype.card (Function.fixedPoints f) % 5 := h1
      omega
    have h4 : (⟨m, mem_filter.2 ⟨hm, rfl⟩⟩ : D) ∈ Function.fixedPoints f := by
      by_contra h5
      exact absurd h3 (Fintype.card_subtype_lt h5).ne
    exact congrArg Subtype.val h4
  rw [← hμ]
  by_cases h1 : π x + r₀ ∈ J
  · exact add_right_cancel ((hlam _).symm.trans (hall _ h1))
  · rw [hJm, not_and_or, not_not, not_not, add_left_inj, add_left_inj] at h1
    rcases h1 with h1 | h1
    · rw [h1, hμ1]
    · rw [h1, hμ0]

end Thirty

end OrbitCover.Squarefree
