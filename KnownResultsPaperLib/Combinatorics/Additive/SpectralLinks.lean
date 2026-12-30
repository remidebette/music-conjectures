module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitBlocks

/-!
# Linked places of a spectral pair

With the notation of `SpectralDigits.lean`, a place `j` is *linked* (`Linked`) when two rows whose
difference in `z` has order `p ^ j` have a nonzero sum of `χ((x - x') y)` over some class of columns
modulo `p ^ (j - 1)`. At the other places the columns see such rows as orthogonal class by class, so
only the digits at linked places tie the coordinate modulo `p ^ (n + 1)` to the coordinate modulo `b`.

1. *Exchange* (`Linked.swap`). If `j` is linked for the rows, `n + 2 - j` is linked for the columns.
2. *Full classes* (`Linked.exists_nonempty`). At a linked place some class of columns modulo
   `p ^ (j - 1)` has columns in all its `p` children.
3. *One linked place* (`Linked.eq`). Let `p` be odd and `|A| = c p` with `p ∤ c` and `c < p s` for
   each prime factor `s` of `c`. Then at most one place is linked. In particular when `c < p`, and
   when `c` is a prime other than `p`.

**The proof of 3.** Let `j` be linked and let `p` divide the size of every class of rows modulo
`p ^ (n + 2 - j)`. Some class one step up is full, so it has a child of size `u ≤ c`; `p ∣ u`, so `u`
is prime to `c`, and by the child cut (`dvd_card_mul_card_child`) `c` divides the size of every class
of columns modulo `p ^ j`. A full class of columns then holds `p c` columns, that is all of them
(`Linked.exists_forall_mod_eq`), and no smaller place is linked. If `p` does not divide the size of
some class of rows, then by the complementary cut (`card_dvd_card_mul_card`) it divides those of all
the classes of columns modulo `p ^ (j - 1)`, and the same argument applies with rows and columns
exchanged.

**Source.** The Lean project `Er1c0v0/fuglede-cyclic-lean`, `compact/Fuglede/CubicTrace.lean`
(`Link`, `Link.flip`), `CubicCut.lean` (`Link.full`) and `CubicUnique.lean` (`SmallTest`,
`Link.packed`, `single_cut`). The proofs follow it, on the coordinates of this repository. The
condition on `c` is `SmallTest` there, used for `c < p` and for `c` the product of two primes smaller
than `p`; it is written here on the prime factors of `c`.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι} {B : Finset κ}
  {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))} {j : ℕ}

/-! ### Classes and orders -/

theorem HasOrder.mod_eq {t t' : ZMod (p ^ (n + 1))} (h : HasOrder j (t - t')) :
    t.val % p ^ (n + 1 - j) = t'.val % p ^ (n + 1 - j) :=
  (mod_eq_iff (Nat.sub_le _ _) _ _).2 h.2.2.1

theorem HasOrder.mod_ne {t t' : ZMod (p ^ (n + 1))} (h : HasOrder j (t - t')) :
    t.val % p ^ (n + 1 - j + 1) ≠ t'.val % p ^ (n + 1 - j + 1) := fun h1 =>
  h.2.2.2 ((mod_eq_iff (by have := h.1; have := h.2.1; lia) _ _).1 h1)

theorem hasOrder_of_mod (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) {t t' : ZMod (p ^ (n + 1))}
    (h0 : t.val % p ^ (n + 1 - j) = t'.val % p ^ (n + 1 - j))
    (h1 : t.val % p ^ (n + 1 - j + 1) ≠ t'.val % p ^ (n + 1 - j + 1)) : HasOrder j (t - t') :=
  ⟨hj1, hjn, (mod_eq_iff (Nat.sub_le _ _) _ _).1 h0,
    fun h => h1 ((mod_eq_iff (by lia) _ _).2 h)⟩

omit hp in
/-- Equality modulo a power gives equality modulo a smaller one. -/
theorem mod_pow_of_le {h h' : ℕ} (hh : h ≤ h') {u v : ℕ} (h0 : u % p ^ h' = v % p ^ h') :
    u % p ^ h = v % p ^ h := by
  have h1 := congrArg (· % p ^ h) h0
  simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hh)] using h1

/-- If all the children of a class have at least `C` elements, the class has at least `p C`. -/
theorem mul_le_card_cl (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) {w₀ : ZMod (p ^ (n + 1))} {C : ℕ}
    (h : ∀ t : ZMod (p ^ (n + 1)), t.val % p ^ (j - 1) = w₀.val % p ^ (j - 1) →
      C ≤ (cl B w j t).card) : p * C ≤ (cl B w (j - 1) w₀).card := by
  rw [← sum_card_child hj1 hjn]
  simpa using Finset.card_nsmul_le_sum (Finset.range p) _ C fun s hs =>
    h _ (child_mod hj1 hjn w₀ (Finset.mem_range.1 hs))

/-- A class with at most `p C` elements has a child with at most `C`. -/
theorem exists_card_cl_le (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) {w₀ : ZMod (p ^ (n + 1))} {C : ℕ}
    (h : (cl B w (j - 1) w₀).card ≤ p * C) :
    ∃ t : ZMod (p ^ (n + 1)), t.val % p ^ (j - 1) = w₀.val % p ^ (j - 1) ∧
      (cl B w j t).card ≤ C := by
  by_contra! h0
  have := mul_le_card_cl (C := C + 1) hj1 hjn h0
  rw [Nat.mul_succ] at this
  have := hp.out.pos
  lia

/-- A number that divides the size of every class modulo `p ^ j` divides those of the larger
classes. -/
theorem dvd_card_cl_of_le {d j' : ℕ} (hj : j' ≤ j) (hjn : j ≤ n + 1)
    (h : ∀ t, d ∣ (cl B w j t).card) (t : ZMod (p ^ (n + 1))) : d ∣ (cl B w j' t).card := by
  induction hj using Nat.decreasingInduction generalizing t with
  | self => exact h t
  | of_succ k hk ih =>
    have h1 := sum_card_child (B := B) (w := w) (j := k + 1) (by lia) (by lia) t
    rw [Nat.add_sub_cancel] at h1
    rw [← h1]
    exact Finset.dvd_sum fun _ _ => ih _

omit hp in
/-- A number that divides the size of every class divides that of a union of classes. -/
theorem dvd_card_filter_of_cl {d h : ℕ} (hd : ∀ t, d ∣ (cl B w h t).card) (P : κ → Prop)
    [DecidablePred P]
    (hP : ∀ β β', (w β).val % p ^ h = (w β').val % p ^ h → (P β ↔ P β')) :
    d ∣ (B.filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_image fun β => (w β).val % p ^ h]
  refine Finset.dvd_sum fun r hr => ?_
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.1 hr
  convert hd (w β₀) using 2
  ext β
  simp only [cl, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hP _ _ h.2).2 (Finset.mem_filter.1 hβ₀).2⟩, h.2⟩⟩

/-! ### Linked places -/

variable (A B x y z w) in
/-- The place `j` is *linked*: two rows whose difference in `z` has order `p ^ j` are not orthogonal
over some class of columns modulo `p ^ (j - 1)`. -/
def Linked (j : ℕ) : Prop :=
  ∃ a ∈ A, ∃ a' ∈ A, HasOrder j (z a - z a') ∧ ∃ w₀, Qj B x y w (j - 1) w₀ a a' ≠ 0

omit hp in
theorem Linked.one_le (h : Linked A B x y z w j) : 1 ≤ j :=
  let ⟨_, _, _, _, h, _⟩ := h
  h.1

omit hp in
theorem Linked.le (h : Linked A B x y z w j) : j ≤ n + 1 :=
  let ⟨_, _, _, _, h, _⟩ := h
  h.2.1

omit hp in
theorem conj_Qj (h : ℕ) (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) :
    starRingEnd ℂ (Qj B x y w h w₀ a a') = Qj B x y w h w₀ a' a := by
  simp only [Qj, map_sum, conj_cc]

omit hp in
theorem sq_norm_sum_cc (S : Finset κ) (a a' : ι) :
    ((‖∑ β ∈ S, cc x y a a' β‖ ^ 2 : ℝ) : ℂ) =
      ∑ β ∈ S, ∑ β' ∈ S, stdAddChar ((x a - x a') * (y β - y β')) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
  rw [conj_cc, cc, cc, ← AddChar.map_add_eq_mul]
  congr 1
  ring

omit hp in
/-- The sum of the squared norms is the same for the rows and for the columns. -/
theorem sum_sq_Qj_swap (h h' : ℕ) (t w₀ : ZMod (p ^ (n + 1))) :
    ∑ a ∈ cl A z h t, ∑ a' ∈ cl A z h t, ‖Qj B x y w h' w₀ a a'‖ ^ 2 =
      ∑ β ∈ cl B w h' w₀, ∑ β' ∈ cl B w h' w₀, ‖Qj A y x z h t β β'‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  have h2 : ∀ a a', ((‖Qj B x y w h' w₀ a a'‖ ^ 2 : ℝ) : ℂ) = _ := fun a a' =>
    sq_norm_sum_cc (cl B w h' w₀) a a'
  have h3 : ∀ β β', ((‖Qj A y x z h t β β'‖ ^ 2 : ℝ) : ℂ) = _ := fun β β' =>
    sq_norm_sum_cc (cl A z h t) β β'
  simp only [h2, h3]
  calc _ = ∑ a ∈ cl A z h t, ∑ β ∈ cl B w h' w₀, ∑ β' ∈ cl B w h' w₀, ∑ a' ∈ cl A z h t,
        stdAddChar ((x a - x a') * (y β - y β')) := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun a' _ => by rw [mul_comm]

/-- The part of that sum on the rows that agree modulo `p ^ (n + 2 - j)` is `|A| |U| |V|`. -/
theorem sum_sq_Qj_eq (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card) (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (t w₀ : ZMod (p ^ (n + 1))) :
    ∑ a ∈ cl A z (n + 1 - j) t, ∑ a' ∈ cl A z (n + 1 - j) t,
        ‖Qj B x y w (j - 1) w₀ a a'‖ ^ 2 =
      A.card * ((cl A z (n + 1 - j) t).card * (cl B w (j - 1) w₀).card) +
        ∑ a ∈ cl A z (n + 1 - j) t, ∑ a' ∈ (cl A z (n + 1 - j) t).filter fun a' =>
          ¬ (z a').val % p ^ (n + 1 - j + 1) = (z a).val % p ^ (n + 1 - j + 1),
            ‖Qj B x y w (j - 1) w₀ a a'‖ ^ 2 := by
  have h1 : ∀ a ∈ cl A z (n + 1 - j) t, ∑ a' ∈ (cl A z (n + 1 - j) t).filter fun a' =>
      (z a').val % p ^ (n + 1 - j + 1) = (z a).val % p ^ (n + 1 - j + 1),
        ‖Qj B x y w (j - 1) w₀ a a'‖ ^ 2 = A.card * (cl B w (j - 1) w₀).card := by
    intro a ha
    have h2 : (cl A z (n + 1 - j) t).filter (fun a' =>
        (z a').val % p ^ (n + 1 - j + 1) = (z a).val % p ^ (n + 1 - j + 1)) =
          cl A z (n + 1 - j + 1) (z a) := by
      ext a'
      simp only [Finset.mem_filter]
      exact ⟨fun h => mem_cl.2 ⟨(mem_cl.1 h.1).1, h.2⟩, fun h =>
        ⟨mem_cl_down (Nat.le_succ _) (mem_cl.1 h).2 (mem_cl.1 h).1 ha, (mem_cl.1 h).2⟩⟩
    have ha' : a ∈ cl A z (n + 1 - j + 1) (z a) := mem_cl.2 ⟨(mem_cl.1 ha).1, rfl⟩
    have h3 := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (h := n + 1 - j + 1) (by lia) w₀ (z a)
      ha' ha'
    rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia, Qj_self] at h3
    rw [h2]
    apply Complex.ofReal_injective
    push_cast
    rw [← h3]
    exact Finset.sum_congr rfl fun a' _ => by rw [← Complex.mul_conj', conj_Qj]
  rw [← mul_assoc, mul_right_comm, ← nsmul_eq_mul', ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← h1 a ha, Finset.sum_filter_add_sum_filter_not]

/-- **Exchange of rows and columns.** -/
theorem Linked.swap (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (h : Linked A B x y z w j) : Linked B A y x w z (n + 1 - j + 1) := by
  have hj1 := h.one_le
  have hjn := h.le
  obtain ⟨a, ha, a', ha', ho, w₀, hne⟩ := h
  by_contra hn
  have e1 : n + 1 - (n + 1 - j + 1) = j - 1 := by lia
  have h1 := sum_sq_Qj_eq hrow hAB hj1 hjn (z a) w₀
  have h2 := sum_sq_Qj_eq (rowOrth_swap hAB hrow) hAB.symm (j := n + 1 - j + 1) (by lia) (by lia)
    w₀ (z a)
  rw [e1, Nat.add_sub_cancel, ← sum_sq_Qj_swap, h1, ← hAB,
    mul_comm ((cl B w (j - 1) w₀).card : ℝ)] at h2
  have h3 : ∑ β ∈ cl B w (j - 1) w₀, ∑ β' ∈ (cl B w (j - 1) w₀).filter fun β' =>
      ¬ (w β').val % p ^ (j - 1 + 1) = (w β).val % p ^ (j - 1 + 1),
        ‖Qj A y x z (n + 1 - j) (z a) β β'‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun β hβ => Finset.sum_eq_zero fun β' hβ' => by
      obtain ⟨hβ'1, hβ'2⟩ := Finset.mem_filter.1 hβ'
      by_contra h0
      refine hn ⟨β, (mem_cl.1 hβ).1, β', (mem_cl.1 hβ'1).1,
        hasOrder_of_mod (by lia) (by lia) ?_ ?_, z a, ?_⟩
      · rw [e1]
        exact (mem_cl.1 hβ).2.trans (mem_cl.1 hβ'1).2.symm
      · rw [e1]
        exact Ne.symm hβ'2
      · rw [Nat.add_sub_cancel]
        exact fun h => h0 (by rw [h]; simp)
  rw [h3, add_zero, add_eq_left] at h2
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _).1 h2 a (mem_cl.2 ⟨ha, rfl⟩)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4 a'
    (Finset.mem_filter.2 ⟨mem_cl.2 ⟨ha', ho.mod_eq.symm⟩, Ne.symm ho.mod_ne⟩)
  exact hne (by simpa using h5)

/-- **Full classes.** At a linked place some class of columns modulo `p ^ (j - 1)` has columns in all
its children. -/
theorem Linked.exists_nonempty (hrow : RowOrth A B x y (n + 1) z w) (h : Linked A B x y z w j) :
    ∃ w₀ : ZMod (p ^ (n + 1)), ∀ t : ZMod (p ^ (n + 1)),
      t.val % p ^ (j - 1) = w₀.val % p ^ (j - 1) → (cl B w j t).Nonempty := by
  have hj1 := h.one_le
  have hjn := h.le
  obtain ⟨a, ha, a', ha', ho, w₀, hne⟩ := h
  refine ⟨w₀, fun t ht => Finset.ne_empty_iff_nonempty.1 fun h0 => hne ?_⟩
  rw [← Qj_congr ht, ← mul_Qj_eq_of_mod hrow hj1 hjn ha ha' ho.mod_eq ho.mod_ne, Qj,
    show B.filter _ = ∅ from h0, Finset.sum_empty, mul_zero]

/-- The same for the rows: a class modulo `p ^ (n + 1 - j)` with rows in all its children. -/
theorem Linked.exists_nonempty_left (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (h : Linked A B x y z w j) : ∃ t₀ : ZMod (p ^ (n + 1)), ∀ t : ZMod (p ^ (n + 1)),
      t.val % p ^ (n + 1 - j) = t₀.val % p ^ (n + 1 - j) →
        (cl A z (n + 1 - j + 1) t).Nonempty := by
  simpa only [Nat.add_sub_cancel] using
    (h.swap hrow hAB).exists_nonempty (rowOrth_swap hAB hrow)

/-! ### One linked place -/

section One

variable {c : ℕ}

/-- If `j` is linked and `p` divides the size of every class of rows modulo `p ^ (n + 2 - j)`, all the
columns are in one class modulo `p ^ (j - 1)`. -/
theorem Linked.exists_forall_mod_eq (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hp2 : p ≠ 2) (hA : A.card = c * p) (hc : ¬ p ∣ c)
    (hs : ∀ s : ℕ, s.Prime → s ∣ c → c < p * s) (h : Linked A B x y z w j)
    (hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card) :
    ∃ w₀ : ZMod (p ^ (n + 1)), ∀ β ∈ B, (w β).val % p ^ (j - 1) = w₀.val % p ^ (j - 1) := by
  have hj1 := h.one_le
  have hjn := h.le
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ dvd_zero p)
  obtain ⟨t₀, ht₀⟩ := h.exists_nonempty_left hrow hAB
  obtain ⟨w₀, hw₀⟩ := h.exists_nonempty hrow
  obtain ⟨t, ht, hle⟩ := exists_card_cl_le (B := A) (w := z) (j := n + 1 - j + 1) (w₀ := t₀)
    (C := c) (by lia) (by lia) (by
      rw [mul_comm, ← hA]
      exact Finset.card_le_card (cl_subset _ _ _ _))
  rw [Nat.add_sub_cancel] at ht
  have hpos := (ht₀ t ht).card_pos
  -- the size of this child is prime to `c`
  have hcop : c.Coprime (cl A z (n + 1 - j + 1) t).card :=
    Nat.Coprime.symm <| Nat.coprime_of_dvd fun s hsp hsu hsc => by
      have hps : p.Coprime s := (Nat.coprime_primes hp.out hsp).2 fun h => hc (h ▸ hsc)
      exact absurd ((Nat.le_of_dvd hpos (hps.mul_dvd_of_dvd_of_dvd (hd t) hsu)).trans hle)
        (not_le.2 (hs s hsp hsc))
  have hC : ∀ s : ZMod (p ^ (n + 1)), s.val % p ^ (j - 1) = w₀.val % p ^ (j - 1) →
      c ≤ (cl B w j s).card := fun s hs' => Nat.le_of_dvd (hw₀ s hs').card_pos
    (hcop.dvd_of_dvd_mul_left (dvd_card_mul_card_child hrow hAB hp2 hA hc0 hj1 hjn t s))
  have hall := Finset.eq_of_subset_of_card_le (cl_subset B w (j - 1) w₀)
    (by rw [← hAB, hA, mul_comm]; exact mul_le_card_cl hj1 hjn hC)
  exact ⟨w₀, fun β hβ => (mem_cl.1 (hall.symm ▸ hβ)).2⟩

theorem Linked.not_lt {j' : ℕ} (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hp2 : p ≠ 2) (hA : A.card = c * p) (hc : ¬ p ∣ c)
    (hs : ∀ s : ℕ, s.Prime → s ∣ c → c < p * s) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') : ¬ j' < j := by
  intro hlt
  have hj1 := h.one_le
  have hjn := h.le
  have hj1' := h'.one_le
  by_cases hd : ∀ t, p ∣ (cl A z (n + 1 - j + 1) t).card
  · -- the columns are in one class modulo `p ^ (j - 1)`, and two of them differ modulo `p ^ j'`
    obtain ⟨w₀, hw₀⟩ := h.exists_forall_mod_eq hrow hAB hp2 hA hc hs hd
    obtain ⟨β, hβ, β', hβ', ho, -⟩ := h'.swap hrow hAB
    refine ho.mod_ne (mod_pow_of_le ?_ ((hw₀ β hβ).trans (hw₀ β' hβ').symm))
    lia
  · obtain ⟨t, ht⟩ := not_forall.1 hd
    have hdB : ∀ w₀, p ∣ (cl B w (j - 1) w₀).card := fun w₀ => by
      have h1 := card_dvd_card_mul_card hrow hAB
        (hA ▸ Nat.mul_ne_zero (fun h0 => hc (h0 ▸ dvd_zero p)) hp.out.ne_zero)
        (h := n + 1 - j + 1) (by lia) t w₀
      rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia, hA] at h1
      exact (hp.out.coprime_iff_not_dvd.2 ht).dvd_of_dvd_mul_left ((dvd_mul_left p c).trans h1)
    obtain ⟨t₀, ht₀⟩ := (h'.swap hrow hAB).exists_forall_mod_eq (rowOrth_swap hAB hrow) hAB.symm
      hp2 (hAB ▸ hA) hc hs fun t => by
        rw [show n + 1 - (n + 1 - j' + 1) + 1 = j' by lia]
        exact dvd_card_cl_of_le (by lia) (by lia) hdB t
    obtain ⟨a, ha, a', ha', ho, -⟩ := h
    refine ho.mod_ne (mod_pow_of_le ?_ ((ht₀ a ha).trans (ht₀ a' ha').symm))
    lia

/-- **One linked place.** Let `p` be odd and `|A| = c p`, with `p ∤ c` and `c < p s` for each prime
factor `s` of `c`: at most one place is linked. -/
theorem Linked.eq {j' : ℕ} (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hp2 : p ≠ 2) (hA : A.card = c * p) (hc : ¬ p ∣ c)
    (hs : ∀ s : ℕ, s.Prime → s ∣ c → c < p * s) (h : Linked A B x y z w j)
    (h' : Linked A B x y z w j') : j = j' :=
  le_antisymm (Nat.not_lt.1 (h.not_lt hrow hAB hp2 hA hc hs h'))
    (Nat.not_lt.1 (h'.not_lt hrow hAB hp2 hA hc hs h))

end One

end Digits

end TilingCanons
