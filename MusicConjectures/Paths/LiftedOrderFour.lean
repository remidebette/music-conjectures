module

public import MusicConjectures.Paths.LiftedParallel

/-!
# A step of order 4 and even index

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of order 4, an even number `d ≥ 8` of
classes and both shifts even. `LiftedOddRing.lean` needs the order 6, and `LiftedParallel.lean` a bipartite
graph of the classes when the order is 4. Here nothing is asked of that graph.

* Some edge of the second tour joins places of the first of different parity. Read from one of its
  ends, it goes from the column 0 to a column `Y`, `Y` odd.
* If the second shift is 2 modulo 4, one exchange there is enough (`Lone.columns`).
* If it is 0, the second tour makes two exchanges more: from the column 1 to a column `u` next to it
  on the second tour, and from the column 2 to a column `w`. The first tour makes none beside the
  columns 1 and 2, so each of them hangs by one exchange and changes nothing.
* `exists_fit_heights`: the heights can be chosen so that all these exchanges leave room for the
  pairs of the first tour. It is a finite check, on the heights modulo 4 and on which columns are next to
  which.

Main results.

* `isHamiltonDecomposableInto_of_order_four`: two bundles with even shifts, `s` of order 4.
* **`isHamiltonDecomposableInto_of_even_order_even_index`**, in any finite commutative group: the
  steps `s`, `r`, `t` generate it, `s` has even order 4 or more and even index 8 or more, and `r`,
  `-r`, `t`, `-t` are different modulo `s`. The graph of the three steps splits into three Hamilton
  cycles.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119. The
exchange of a whole gap is that of J. Liu, J. Combin. Theory Ser. B 88 (2003), quoted there, Theorem
4.9 p. 121. The choice of the other exchanges is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-! ### Exchanges that leave room for pairs -/

/-- Two exchanges of the second tour, at the height `h` of the column `g` and `h'` of `g'`, leave
room for the pairs of the first tour: in one column they have different parities, and in two columns
next to each other they do not take both places of an exchange of the first tour between them. -/
def Fit (g g' : ℕ) (h h' : ℤ) : Prop :=
  (g = g' → (h - h') % 2 = 1) ∧
  (g' = g + 1 → h % 2 = (g + 1 : ℕ) % 2 → h' % 2 = (g + 1 : ℕ) % 2 → (h - h') % 4 = 0) ∧
  (g = g' + 1 → h % 2 = g % 2 → h' % 2 = g % 2 → (h - h') % 4 = 0)

theorem Fit.symm {g g' : ℕ} {h h' : ℤ} (F : Fit g g' h h') : Fit g' g h' h := by
  obtain ⟨h1, h2, h3⟩ := F
  exact ⟨fun e => by have := h1 e.symm; omega, fun e a b => by
    have := h3 e (by omega) (by omega); omega,
    fun e a b => by have := h2 e (by omega) (by omega); omega⟩

/-- `Fit` on remainders: `r` is 0 for one column, 1 or 2 for the next or the last one, 3 otherwise;
`p` is the parity of the first column. -/
def fit (r p h k : ℕ) : Bool :=
  match r with
  | 0 => (h + k) % 2 == 1
  | 1 => !(h % 2 == (p + 1) % 2 && k % 2 == (p + 1) % 2) || h % 4 == k % 4
  | 2 => !(h % 2 == p && k % 2 == p) || h % 4 == k % 4
  | _ => true

/-- How the columns `Y`, `u`, `w` can lie: `f` is 1 if `u` is the last column, 2 if `w` is. -/
def possible (r₁ r₂ r₃ u f : ℕ) : Bool :=
  !(r₃ == 0) && !(r₁ == 0 && (u == 0 || r₂ == 0 || (r₂ == 1 && !(r₃ == 1)) ||
    (r₂ == 2 && !(r₃ == 2)))) &&
  !(r₁ == 1 && (u == 1 || r₂ == 1 || (r₂ == 0 && !(r₃ == 2)) || (r₂ == 3 && r₃ == 2))) &&
  !(r₁ == 2 && (u == 1 || r₂ == 2 || (r₂ == 0 && !(r₃ == 1)) || (r₂ == 3 && r₃ == 1))) &&
  !(f == 1 && (!(r₁ == 3) || u == 0 || r₂ == 0 || (!(r₂ == 3) && r₃ == 2))) &&
  !(f == 2 && (!(r₂ == 3) || r₁ == 0 || (r₁ == 1 && r₃ == 1)))

/-- Some order `l`, `j`, `k` of 0, 1, 2 gives heights that fit. -/
def fits (r₁ r₂ r₃ u f y a b : ℕ) : Bool :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].any fun (l, j, k) =>
    fit r₁ 1 y (a + j + 4 - l) && fit r₂ 1 y (b + k + 4 - l) &&
      fit r₃ u (a + j + 4 - l) (b + k + 4 - l) &&
        (!(f == 1) || (a + j + 4 - l) % 2 == 1) && (!(f == 2) || (b + k + 4 - l) % 2 == 1)

theorem fits_check : ((List.range 4).all fun r₁ => (List.range 4).all fun r₂ => (List.range 4).all
    fun r₃ => (List.range 2).all fun u => (List.range 3).all fun f => !(possible r₁ r₂ r₃ u f) ||
      ((List.range 4).all fun y => (List.range 4).all fun a => (List.range 4).all fun b =>
        fits r₁ r₂ r₃ u f y a b)) = true := by
  decide +kernel

theorem fits_all {r₁ r₂ r₃ u f y a b : ℕ} (h1 : r₁ < 4) (h2 : r₂ < 4) (h3 : r₃ < 4) (h4 : u < 2)
    (h5 : f < 3) (h : possible r₁ r₂ r₃ u f = true) (h6 : y < 4) (h7 : a < 4) (h8 : b < 4) :
    fits r₁ r₂ r₃ u f y a b = true := by
  have key := fits_check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at key
  exact (key _ h1 _ h2 _ h3 _ h4 _ h5).elim (fun h' => absurd (h.symm.trans h') (by decide))
    fun h' => h' _ h6 _ h7 _ h8

theorem fit_heights_fin {r₁ r₂ r₃ u f y a b : ℕ} (h : fits r₁ r₂ r₃ u f y a b = true) :
    ∃ l < 3, ∃ j < 3, ∃ k < 3, l ≠ j ∧ l ≠ k ∧ j ≠ k ∧ fit r₁ 1 y (a + j + 4 - l) = true ∧
      fit r₂ 1 y (b + k + 4 - l) = true ∧ fit r₃ u (a + j + 4 - l) (b + k + 4 - l) = true ∧
        (f = 1 → (a + j + 4 - l) % 2 = 1) ∧ (f = 2 → (b + k + 4 - l) % 2 = 1) := by
  obtain ⟨⟨l, j, k⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq] at h
  have hl : l < 3 ∧ j < 3 ∧ k < 3 ∧ l ≠ j ∧ l ≠ k ∧ j ≠ k := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    omega
  exact ⟨l, hl.1, j, hl.2.1, k, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, h.1.1.1.1,
    h.1.1.1.2, h.1.1.2, fun e => h.1.2.resolve_left (absurd e),
    fun e => h.2.resolve_left (absurd e)⟩

/-- Which columns are next to which. -/
def rel (g g' : ℕ) : ℕ :=
  if g = g' then 0 else if g' = g + 1 then 1 else if g = g' + 1 then 2 else 3

theorem fit_of {g g' h k : ℕ} {z z' : ℤ} (F : fit (rel g g') (g % 2) h k = true)
    (e : (z - h) % 4 = 0) (e' : (z' - k) % 4 = 0) : Fit g g' z z' := by
  unfold rel at F
  split_ifs at F with h1 h2 h3 <;> simp only [fit, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at F
  · exact ⟨fun _ => by omega, by omega, by omega⟩
  · exact ⟨by omega, fun _ a b => by omega, by omega⟩
  · exact ⟨by omega, by omega, fun _ a b => by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- **The heights can be chosen.** The numbers `l`, `j`, `k` are 0, 1, 2 in some order. -/
theorem exists_fit_heights {N Y u w : ℕ} (hN : N % 2 = 1) (hY : Y % 2 = 1) (YN : Y + 4 ≤ N)
    (uw : u ≠ w)
    (h : u ≠ N ∧ w ≠ N ∨ u = N ∧ w ≠ N ∧ w ≠ Y ∨ w = N ∧ u ≠ N ∧ u ≠ Y) (uN : u ≤ N) (wN : w ≤ N)
    (y a b : ℤ) : ∃ l < 3, ∃ j < 3, ∃ k < 3, l ≠ j ∧ l ≠ k ∧ j ≠ k ∧
      Fit Y u y (a + ((j : ℕ) - (l : ℕ) : ℤ)) ∧ Fit Y w y (b + ((k : ℕ) - (l : ℕ) : ℤ)) ∧
        Fit u w (a + (j - l : ℤ)) (b + (k - l : ℤ)) ∧ (u = N → (a + (j - l : ℤ)) % 2 = 1) ∧
          (w = N → (b + (k - l : ℤ)) % 2 = 1) := by
  have hp : possible (rel Y u) (rel Y w) (rel u w) (u % 2) (if u = N then 1 else if w = N then 2
      else 0) = true := by
    unfold rel
    split_ifs <;> first | omega | (rcases Nat.mod_two_eq_zero_or_one u with e | e <;>
      first | omega | (rw [e]; rfl))
  have lt : ∀ g g', rel g g' < 4 := fun g g' => by unfold rel; split_ifs <;> omega
  obtain ⟨l, hl, j, hj, k, hk, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fit_heights_fin (fits_all (lt _ _)
    (lt _ _) (lt _ _) (Nat.mod_lt _ (by omega)) (by split_ifs <;> omega) hp
    (y := (y % 4).toNat) (a := (a % 4).toNat) (b := (b % 4).toNat) (by omega) (by omega) (by omega))
  refine ⟨l, hl, j, hj, k, hk, h1, h2, h3, fit_of (hY ▸ h4) (by omega) (by omega),
    fit_of (hY ▸ h5) (by omega) (by omega), fit_of h6 (by omega) (by omega), fun e => ?_,
    fun e => ?_⟩
  · have := h7 (by rw [ite_eq_left e]); omega
  · have := h8 (by rw [ite_eq_right (by omega), ite_eq_left e]); omega

/-- **Room for a pair.** The exchanges `(g i, h i)` of the second tour leave place, in the gaps `j`
and `j + 1`, for two exchanges one square apart. -/
theorem exists_fit_pair {ι : Type*} {g : ι → ℕ} {h : ι → ℤ}
    (F : ∀ i i', i ≠ i' → Fit (g i) (g i') (h i) (h i')) {j : ℕ} (hj : j % 2 = 1) :
    ∃ a b : ℤ, a % 2 = 0 ∧ (b = a + 1 ∨ b = a - 1) ∧
      ∀ i, (g i = j ∨ g i = j + 1 → (h i - a) % 4 ≠ 0) ∧
        (g i = j + 1 ∨ g i = j + 2 → (h i - b) % 4 ≠ 0) := by
  -- one height is left in each of two columns, for each parity
  have one : ∀ (k : ℕ) (e : ℤ), (k = j ∧ e = 0 ∨ k = j + 1 ∧ e = 1) →
      ∃ a : ℤ, a % 2 = e ∧ ∀ i, g i = k ∨ g i = k + 1 → (h i - a) % 4 ≠ 0 := by
    intro k e hk
    by_cases hi : ∃ i, (g i = k ∨ g i = k + 1) ∧ h i % 2 = e
    · obtain ⟨i, h1, h2⟩ := hi
      refine ⟨h i + 2, by omega, fun i' h3 => ?_⟩
      by_cases ii : i = i'
      · subst ii; omega
      obtain ⟨f1, f2, f3⟩ := F i i' ii
      omega
    · push Not at hi
      exact ⟨e, by omega, fun i h1 => by have := hi i h1; omega⟩
  obtain ⟨a, h1, h2⟩ := one j 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨b, h3, h4⟩ := one (j + 1) 1 (Or.inr ⟨rfl, rfl⟩)
  by_cases h5 : (b - a) % 4 = 1
  · exact ⟨a, a + 1, h1, Or.inl rfl, fun i => ⟨h2 i, fun h => by have := h4 i h; omega⟩⟩
  · exact ⟨a, a - 1, h1, Or.inr rfl, fun i => ⟨h2 i, fun h => by have := h4 i h; omega⟩⟩

/-- Pairs of exchanges in the gaps `j` and `j + 1`, for `j` odd from `lo` on. -/
def pairsAt (d lo : ℕ) (a b : ℕ → ℤ) (g : ℕ) (y : ℤ) : Prop :=
  ∃ j, (j % 2 = 1 ∧ lo ≤ j ∧ j + 2 ≤ d - 1) ∧
    (g = j ∧ ((4 : ℕ) : ℤ) ∣ y - a j ∨ g = j + 1 ∧ ((4 : ℕ) : ℤ) ∣ y - b j)

section pairs

variable {d lo : ℕ} {a b : ℕ → ℤ}

theorem pairsAt_odd {g : ℕ} (hg : g % 2 = 1) (y : ℤ) :
    pairsAt d lo a b g y ↔ (lo ≤ g ∧ g + 2 ≤ d - 1) ∧ ((4 : ℕ) : ℤ) ∣ y - a g := by
  constructor
  · rintro ⟨j, h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    exacts [⟨h1.2, h2⟩, by omega]
  · exact fun h => ⟨g, ⟨hg, h.1⟩, Or.inl ⟨rfl, h.2⟩⟩

theorem pairsAt_even {j : ℕ} (hj : j % 2 = 1) (y : ℤ) :
    pairsAt d lo a b (j + 1) y ↔ (lo ≤ j ∧ j + 2 ≤ d - 1) ∧ ((4 : ℕ) : ℤ) ∣ y - b j := by
  constructor
  · rintro ⟨i, h1, ⟨h3, h2⟩ | ⟨h3, h2⟩⟩
    · omega
    · obtain rfl : j = i := by omega
      exact ⟨h1.2, h2⟩
  · exact fun h => ⟨j, ⟨hj, h.1⟩, Or.inr ⟨rfl, h.2⟩⟩

variable (hab : ∀ j, j % 2 = 1 → a j % 2 = 0 ∧ (b j = a j + 1 ∨ b j = a j - 1))

include hab in
theorem exchanges_pairsAt (hd : d % 2 = 0) : Exchanges 4 d (pairsAt d lo a b) := by
  have par : ∀ g y, pairsAt d lo a b g y →
      (g % 2 = 1 ∧ y % 2 = 0 ∨ g % 2 = 0 ∧ y % 2 = 1) := by
    rintro g y ⟨j, h1, h2 | h2⟩ <;> have := hab j h1.1 <;> omega
  exact {
    per := by
      rintro g y y' h ⟨j, h1, h2⟩
      exact ⟨j, h1, by omega⟩
    supp := by rintro g y ⟨j, h1, h2 | h2⟩ <;> omega
    up := fun g y h h' => by have := par _ _ h; have := par _ _ h'; omega
    side := fun g y h h' => by have := par _ _ h; have := par _ _ h'; omega
    last := fun y h => by have := par _ _ h; have := h; obtain ⟨j, h1, h2⟩ := h; omega }

include hab in
theorem paired_pairsAt (j : ℕ) (hj : j % 2 = 1) (h2 : j + 2 ≤ d - 1) :
    Paired 4 (pairsAt d lo a b) j := by
  by_cases h : lo ≤ j
  · exact Or.inr ⟨a j, b j, (hab j hj).1, (hab j hj).2,
      fun y => (pairsAt_odd hj y).trans (and_iff_right ⟨h, h2⟩),
      fun y => (pairsAt_even hj y).trans (and_iff_right ⟨h, h2⟩)⟩
  · exact Or.inl fun y => ⟨fun h' => h ((pairsAt_odd hj y).1 h').1.1,
      fun h' => h ((pairsAt_even hj y).1 h').1.1⟩

/-- In every gap from `lo` on, one exchange. -/
theorem pairsAt_one (hd : d % 2 = 0) (lo1 : lo % 2 = 1) {g : ℕ} (h1 : lo ≤ g) (h2 : g < d - 1) :
    ∃ r, ∀ y, pairsAt d lo a b g y ↔ ((4 : ℕ) : ℤ) ∣ y - r := by
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  · obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
    exact ⟨b j, fun y => (pairsAt_even (by omega) y).trans (and_iff_right ⟨by omega, by omega⟩)⟩
  · exact ⟨a g, fun y => (pairsAt_odd e y).trans (and_iff_right ⟨h1, by omega⟩)⟩

end pairs

/-! ### The columns -/

/-- A column with one edge less is still in one piece. -/
theorem round_column {α : Type*} {f : ℤ → α} (per : ∀ y y', ((4 : ℕ) : ℤ) ∣ y - y' → f y = f y')
    {t : ℤ} (h : ∀ y, ¬ ((4 : ℕ) : ℤ) ∣ y - t → f y = f (y + 1)) (y : ℤ) : f y = f t := by
  have h1 := h (t + 1) (by omega)
  have h2 := h (t + 1 + 1) (by omega)
  have h3 := h (t + 1 + 1 + 1) (by omega)
  have h4 := per (t + 1 + 1 + 1 + 1) t (by omega)
  have : (y - t) % 4 = 0 ∨ (y - t) % 4 = 1 ∨ (y - t) % 4 = 2 ∨ (y - t) % 4 = 3 := by omega
  rcases this with e | e | e | e
  · exact per _ _ (by omega)
  · rw [per y (t + 1) (by omega), h1, h2, h3, h4]
  · rw [per y (t + 1 + 1) (by omega), h2, h3, h4]
  · rw [per y (t + 1 + 1 + 1) (by omega), h3, h4]

/-- A column `g` that hangs by one exchange, from the column `l` to `r`: it is in one piece, and the
exchange changes nothing at its other end. -/
theorem leaf_column {α : Type*} {ρ : ℕ → ℤ → α} {g l r : ℕ} {x y : ℤ} {E : ℤ → Prop}
    (per : ∀ g y y', ((4 : ℕ) : ℤ) ∣ y - y' → ρ g y = ρ g y')
    (own : ∀ z, ¬ (g = l ∧ ((4 : ℕ) : ℤ) ∣ z - x ∨ g = r ∧ ((4 : ℕ) : ℤ) ∣ z - y) → ¬ E z →
      ρ g z = ρ g (z + 1))
    (ends : ρ l x = ρ r y ∧ ρ l (x + 1) = ρ r (y + 1))
    (o : l = g ∧ g ≠ r ∧ (∀ z, ¬ E z) ∨ r = g ∧ g ≠ l ∧ ∀ z, ¬ E z) :
    ρ l x = ρ l (x + 1) ∧ ρ r y = ρ r (y + 1) ∧ ∀ z, ρ g z = ρ l x := by
  rcases o with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have h := round_column (per l) (t := x) fun z hz =>
      own z (fun h => h.elim (fun h => hz h.2) fun h => h1 h.1) (h2 z)
    exact ⟨(h _).symm, by rw [← ends.1, ← ends.2]; exact (h _).symm, h⟩
  · have h := round_column (per r) (t := y) fun z hz =>
      own z (fun h => h.elim (fun h => h1 h.1) fun h => hz h.2) (h2 z)
    exact ⟨by rw [ends.1, ends.2]; exact (h _).symm, (h _).symm, fun z => (h z).trans ends.1.symm⟩

/-- The columns from `lo` on and the column 0 are one, if the exchanges of the second tour other
than the one between the columns 0 and `Y` change nothing there. -/
theorem columns_four {α : Type*} {ρ : ℕ → ℤ → α} {d lo Y : ℕ} {c hY : ℤ} {a b : ℕ → ℤ}
    {E : ℕ → ℤ → Prop} (hd : d % 2 = 0) (lo1 : lo % 2 = 1) (hc : c % 2 = 0) (Y1 : Y % 2 = 1)
    (loY : lo ≤ Y) (Yd : Y + 1 < d)
    (hab : ∀ j, j % 2 = 1 → a j % 2 = 0 ∧ (b j = a j + 1 ∨ b j = a j - 1))
    (per : ∀ g y y', ((4 : ℕ) : ℤ) ∣ y - y' → ρ g y = ρ g y')
    (link : ∀ g, g + 1 < d → ∀ y, pairsAt d lo a b g y →
      ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1))
    (zig : ∀ y, ρ (d - 1) y = ρ 0 (y + c))
    (vert : ∀ g < d, ∀ y, ¬ takes d (pairsAt d lo a b) g y → ¬ E g y → ρ g y = ρ g (y + 1))
    (free : ∀ y, ((4 : ℕ) : ℤ) ∣ y - hY → ¬ pairsAt d lo a b Y y ∧ ¬ pairsAt d lo a b (Y - 1) y)
    (lone : ρ 0 0 = ρ Y hY ∧ ρ 0 (0 + 1) = ρ Y (hY + 1))
    (eff : ∀ g < d, g = 0 ∨ lo ≤ g → ∀ y, E g y → g = 0 ∧ ((4 : ℕ) : ℤ) ∣ y - 0 ∨
      g = Y ∧ ((4 : ℕ) : ℤ) ∣ y - hY ∨ ρ g y = ρ g (y + 1)) :
    (∀ g, lo ≤ g → g ≤ d - 1 → ∀ y, ρ g y = ρ 0 0) ∧ ∀ y, ρ 0 y = ρ 0 0 := by
  have S := exchanges_pairsAt (lo := lo) hab hd
  have none : ∀ g y, g < lo → ¬ pairsAt d lo a b g y := by
    rintro g y h ⟨j, _, h2 | h2⟩ <;> omega
  exact Lone.columns (m := 4) (B := pairsAt d lo a b) (Y := Y) (x := 0) (h := hY) (c := c)
    { hm := by omega, m2 := rfl, hN := by omega, hY := Y1, a1 := by omega, aY := loY
      YN := by omega, hc := hc, hx := rfl, per := per
      one := fun g h1 h2 => pairsAt_one hd lo1 h1 h2
      first := fun y => none _ y (by omega)
      link := fun g h1 h2 => link g (by omega)
      side := S.side
      last := fun y h => S.last y (by rwa [show d - 2 = d - 1 - 1 by omega])
      free := free
      vert := fun g h1 h2 y b1 b2 b3 => by
        by_cases h : E g y
        · rcases eff g (by omega) (Or.inr h1) y h with h | h | h
          exacts [by omega, absurd h b3, h]
        · refine vert g (by omega) y ?_ h
          rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
          exacts [by omega, by omega, b1 h, b2 h]
      vertN := fun y h1 b2 => by
        by_cases h : E (d - 1) y
        · rcases eff _ (by omega) (Or.inr (by omega)) y h with h | h | h
          exacts [by omega, by omega, h]
        · refine vert _ (by omega) y ?_ h
          rintro (⟨h, -⟩ | ⟨-, h⟩ | h | ⟨-, h⟩)
          exacts [by omega, by omega, by have := S.supp _ _ h; omega, b2 h]
      vert0 := fun y h1 h2 => by
        by_cases h : E 0 y
        · rcases eff 0 (by omega) (Or.inl rfl) y h with h | h | h
          exacts [absurd h.2 h2, by omega, h]
        · refine vert 0 (by omega) y ?_ h
          rintro (⟨-, h⟩ | ⟨h, -⟩ | h | ⟨h, -⟩)
          exacts [by omega, by omega, none 0 y (by omega) h, by omega]
      zig := zig
      lone := lone }

/-! ### Two bundles -/

variable {A : Type v} [AddCommGroup A] {s : A} {d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- **The layout**: an exchange of the second tour between the columns 0 and `Y`, the number `i₀`
of the family `(g i, h i)`, and others that change nothing, in the end. -/
theorem layout_four [Finite A] {ι : Type*} (T : Tour s 4 d p c)
    (T' : Tour s 4 d q c') (hd : d % 2 = 0) (hd3 : 3 ≤ d) (hc : c % 2 = 0)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {N : ℕ} {gp e₀ e₁ : ℕ → ℕ}
    {a₀ a₁ : ℕ → ℤ} (hg : Int.gcd c' (4 : ℕ) = N) (gd : ∀ j, j + 1 < N → gp j + 1 < d)
    (ne : ∀ j, j + 2 < N → gp j ≠ gp (j + 1))
    (E₀ : ∀ j, j + 1 < N → e₀ j < d ∧ pt s q (gp j) j = pt s p (e₀ j) (a₀ j))
    (E₁ : ∀ j, j + 1 < N → e₁ j < d ∧ pt s q (gp j + 1 : ℕ) j = pt s p (e₁ j) (a₁ j))
    {lo Y : ℕ} (lo1 : lo % 2 = 1) (Y1 : Y % 2 = 1) (loY : lo ≤ Y) (Yd : Y + 1 < d)
    {g : ι → ℕ} {h : ι → ℤ} (F : ∀ i i', i ≠ i' → Fit (g i) (g i') (h i) (h i')) {i₀ : ι}
    (gY : g i₀ = Y) (last : ∀ i, g i = d - 1 → h i % 2 = 1) (g0 : ∀ i, g i ≠ 0)
    (hE : ∀ k y, Ends 4 N e₀ e₁ a₀ a₁ k y → k = 0 ∧ ((4 : ℕ) : ℤ) ∣ y - 0 ∨ 0 < k ∧ k < lo ∨
      ∃ i, g i = k ∧ ((4 : ℕ) : ℤ) ∣ y - h i)
    (lone : ∃ j, j + 1 < N ∧ e₀ j = 0 ∧ a₀ j = 0 ∧ e₁ j = Y ∧ a₁ j = h i₀)
    (rest : ∀ {α : Type v} (ρ : ℕ → ℤ → α),
      (∀ g y y', ((4 : ℕ) : ℤ) ∣ y - y' → ρ g y = ρ g y') →
      (∀ k, 0 < k → k < lo → ∀ y, ¬ Ends 4 N e₀ e₁ a₀ a₁ k y → ρ k y = ρ k (y + 1)) →
      (∀ j, j + 1 < N → ρ (e₀ j) (a₀ j) = ρ (e₁ j) (a₁ j) ∧
        ρ (e₀ j) (a₀ j + 1) = ρ (e₁ j) (a₁ j + 1)) →
      (∀ i, i ≠ i₀ → ρ (g i) (h i) = ρ (g i) (h i + 1)) ∧
        ((∀ k, lo ≤ k → k ≤ d - 1 → ∀ y, ρ k y = ρ 0 0) →
          ∀ k, 0 < k → k < lo → ∀ y, ρ k y = ρ 0 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have pick : ∀ j : ℕ, ∃ a b : ℤ, j % 2 = 1 → a % 2 = 0 ∧ (b = a + 1 ∨ b = a - 1) ∧
      ∀ i, (g i = j ∨ g i = j + 1 → (h i - a) % 4 ≠ 0) ∧
        (g i = j + 1 ∨ g i = j + 2 → (h i - b) % 4 ≠ 0) := fun j => by
    by_cases hj : j % 2 = 1
    · obtain ⟨a, b, h⟩ := exists_fit_pair F hj
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose a b hab using pick
  have hab' : ∀ j, j % 2 = 1 → a j % 2 = 0 ∧ (b j = a j + 1 ∨ b j = a j - 1) := fun j hj =>
    ⟨(hab j hj).1, (hab j hj).2.1⟩
  have S := exchanges_pairsAt (lo := lo) hab' hd
  have none : ∀ g y, g < lo → ¬ pairsAt d lo a b g y := by
    rintro g y h ⟨j, h1, h2 | h2⟩ <;> omega
  -- the pairs do not meet the exchanges of the second tour
  have avoid : ∀ i y, ((4 : ℕ) : ℤ) ∣ y - h i → ¬ pairsAt d lo a b (g i) y ∧
      ¬ pairsAt d lo a b (g i - 1) y := by
    intro i y hy
    have := g0 i
    constructor <;> rintro ⟨j, ⟨h1, -⟩, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;> have h4 := (hab j h1).2.2 i
    · have := h4.1 (Or.inl h2); omega
    · have := h4.2 (Or.inl h2); omega
    · have := h4.1 (Or.inr (by omega)); omega
    · have := h4.2 (Or.inr (by omega)); omega
  refine isHamiltonDecomposableInto_of_layout_chain T T' hd hd3 rfl le_rfl D hG hg gd ne E₀ E₁ S
    (paired_pairsAt hab') (fun k hk y h1 h2 => ?_) fun {α} ρ per link zig vert ends => ?_
  · rcases hE k y h2 with ⟨rfl, h3⟩ | h3 | ⟨i, rfl, h3⟩
    · rcases h1 with ⟨-, h⟩ | ⟨h, -⟩ | h | ⟨h, -⟩
      exacts [by omega, by omega, none 0 y (by omega) h, by omega]
    · rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩
      exacts [by omega, by omega, none k y (by omega) h, none _ y (by omega) h]
    · have := g0 i
      rcases h1 with ⟨h, -⟩ | ⟨h, h'⟩ | h | ⟨-, h⟩
      · omega
      · have := last i (by omega); omega
      · exact (avoid i y h3).1 h
      · exact (avoid i y h3).2 h
  · obtain ⟨r1, r2⟩ := rest ρ per (fun k h1 h2 y h3 => vert k (by omega) y (by
      rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, none k y (by omega) h, none _ y (by omega) h]) h3) ends
    obtain ⟨j, hj, e1, e2, e3, e4⟩ := lone
    have hl := ends j hj
    rw [e1, e2, e3, e4] at hl
    obtain ⟨c1, c2⟩ := columns_four (E := Ends 4 N e₀ e₁ a₀ a₁) (hY := h i₀) hd lo1 hc Y1 loY Yd
      hab' per link zig vert (fun y hy => gY ▸ avoid i₀ y hy) hl fun k hk hk' y hy => by
        rcases hE k y hy with h' | h' | ⟨i, rfl, h'⟩
        · exact Or.inl h'
        · omega
        · by_cases hi : i = i₀
          · subst hi; exact Or.inr (Or.inl ⟨gY, h'⟩)
          · have := r1 i hi
            exact Or.inr (Or.inr (by
              rw [per _ y (h i) h', per _ (y + 1) (h i + 1) (by omega), this]))
    intro k hk y
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact c2 y
    rcases Nat.lt_or_ge k lo with h2 | h2
    exacts [r2 c1 k h1 h2 y, c1 k h2 (by omega) y]

/-- **The second shift is 2 modulo 4**: one exchange of the second tour. -/
theorem isHamiltonDecomposableInto_of_four_two [Finite A] (T : Tour s 4 d p c)
    (T' : Tour s 4 d q c') (hd : d % 2 = 0) (hc : c % 2 = 0) (hg : Int.gcd c' (4 : ℕ) = 2)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {Y : ℕ} {hY : ℤ} (Y1 : Y % 2 = 1)
    (Yd : Y + 1 < d) (q0 : pt s q (0 : ℕ) 0 = pt s p (0 : ℕ) 0)
    (q1 : pt s q (1 : ℕ) 0 = pt s p Y hY) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  refine layout_four (ι := Unit) (N := 2) (gp := fun _ => 0) (e₀ := fun _ => 0) (e₁ := fun _ => Y)
    (a₀ := fun _ => 0) (a₁ := fun _ => hY) (lo := 1) (g := fun _ => Y) (h := fun _ => hY)
    (i₀ := ()) T T' hd (by omega) hc D hG hg (fun _ _ => by omega) (fun _ _ => by omega)
    (fun j hj => ?_) (fun j hj => ?_) rfl Y1 (by omega) Yd
    (fun i i' h => absurd (Subsingleton.elim i i') h) rfl (fun _ h => by omega) (fun _ => by omega)
    ?_ ⟨0, by omega, rfl, rfl, rfl, rfl⟩ fun ρ _ _ _ =>
      ⟨fun i h => absurd (Subsingleton.elim i ()) h, fun _ k h1 h2 => by omega⟩
  · obtain rfl : j = 0 := by omega
    exact ⟨by omega, q0⟩
  · obtain rfl : j = 0 := by omega
    exact ⟨by omega, q1⟩
  · rintro k y ⟨j, -, h | h⟩
    exacts [Or.inl h, Or.inr (Or.inr ⟨(), h.1.symm, h.2⟩)]

/-- **The second shift is 0 modulo 4**: three exchanges of the second tour, two of them from the
columns 1 and 2 to the columns `u` and `w`. -/
theorem isHamiltonDecomposableInto_of_four_zero [Finite A] (T : Tour s 4 d p c)
    (T' : Tour s 4 d q c') (hd : d % 2 = 0) (hc : c % 2 = 0) (hg : Int.gcd c' (4 : ℕ) = 4)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {Y : ℕ} {hY : ℤ} (Y1 : Y % 2 = 1)
    (Y3 : 3 ≤ Y) (Yd : Y + 5 ≤ d) (q0 : ∀ z, pt s q (0 : ℕ) z = pt s p (0 : ℕ) z)
    (q1 : ∀ z, pt s q (1 : ℕ) z = pt s p Y (hY + z)) {f f' u w l r l' r' : ℕ}
    {x y x' y' α β : ℤ} (f1 : 1 ≤ f) (fd : f + 1 < d) (f1' : 1 ≤ f') (fd' : f' + 1 < d)
    (ff : f ≠ f') (P : ∀ z, pt s q f z = pt s p l (x + z))
    (Q : ∀ z, pt s q (f + 1 : ℕ) z = pt s p r (y + z))
    (o : l = 1 ∧ r = u ∧ y = α ∨ r = 1 ∧ l = u ∧ x = α)
    (P' : ∀ z, pt s q f' z = pt s p l' (x' + z))
    (Q' : ∀ z, pt s q (f' + 1 : ℕ) z = pt s p r' (y' + z))
    (o' : l' = 2 ∧ r' = w ∧ y' = β ∨ r' = 2 ∧ l' = w ∧ x' = β) (u3 : 3 ≤ u) (ud : u < d)
    (w3 : 3 ≤ w) (wd : w < d) (uw : u ≠ w)
    (h : u ≠ d - 1 ∧ w ≠ d - 1 ∨ u = d - 1 ∧ w ≠ d - 1 ∧ w ≠ Y ∨ w = d - 1 ∧ u ≠ d - 1 ∧ u ≠ Y) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk, F₁, F₂, F₃, N₁, N₂⟩ := exists_fit_heights
    (N := d - 1) (by omega) Y1 (by omega) uw h (by omega) (by omega) hY α β
  clear h uw
  obtain ⟨T₂, G₂⟩ := T'.read (Or.inl rfl) 0 (-i)
  have mv : ∀ (g : ℕ) (J : ℤ), pt s (fun n => q (1 * n + 0) + (-i : ℤ) • s) g J =
      pt s q g (J - i) := fun g J => by
    simp only [pt, one_mul, add_zero]; module
  have all : ∀ J, J + 1 < 4 → J = i ∨ J = j ∨ J = k := fun J h => by omega
  have ji := ij.symm
  have ki := ik.symm
  have kj := jk.symm
  refine layout_four (ι := Fin 3) (N := 4) (lo := 3) (Y := Y)
    (gp := fun J => if J = i then 0 else if J = j then f else f')
    (e₀ := fun J => if J = i then 0 else if J = j then l else l')
    (e₁ := fun J => if J = i then Y else if J = j then r else r')
    (a₀ := fun J => if J = i then 0 else if J = j then x + (j - i) else x' + (k - i))
    (a₁ := fun J => if J = i then hY else if J = j then y + (j - i) else y' + (k - i))
    (g := ![Y, u, w]) (h := ![hY, α + (j - i), β + (k - i)]) (i₀ := 0)
    T T₂ hd (by omega) hc (by rw [G₂]; exact D) (by rw [G₂]; exact hG) (by rwa [one_mul])
    (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ => ?_) rfl Y1 Y3 (by omega)
    ?_ rfl ?_ ?_ ?_ ⟨i, by omega, by simp, by simp, by simp, by simp⟩ fun {α'} ρ per vert ends => ?_
  · clear * - fd fd' Yd; split_ifs <;> omega
  · clear * - f1 f1' ff ij ik jk hi hj hk hJ; split_ifs <;> omega
  · rw [mv]
    rcases all J hJ with rfl | rfl | rfl
    · simp only [ite_true, sub_self]
      exact ⟨by omega, q0 0⟩
    · simp only [ji, ite_true, ite_false]
      exact ⟨by omega, P _⟩
    · simp only [ki, kj, ite_false]
      exact ⟨by omega, P' _⟩
  · rw [mv]
    rcases all J hJ with rfl | rfl | rfl
    · simp only [ite_true, sub_self]
      exact ⟨by omega, by rw [← add_zero hY]; exact q1 0⟩
    · simp only [ji, ite_true, ite_false]
      exact ⟨by omega, Q _⟩
    · simp only [ki, kj, ite_false]
      exact ⟨by omega, Q' _⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, F₁, F₂, F₁.symm, absurd rfl hab, F₃, F₂.symm, F₃.symm, absurd rfl hab]
  · intro a
    fin_cases a
    exacts [fun h => by simp at h; omega, N₁, N₂]
  · intro a
    clear * - Y3 u3 w3
    fin_cases a <;> simp <;> omega
  · rintro g z ⟨J, hJ, h1⟩
    rcases all J hJ with rfl | rfl | rfl
    · simp only [ite_true] at h1
      exact h1.imp id fun h1 => Or.inr ⟨0, h1.1.symm, h1.2⟩
    · simp only [ji, ite_true, ite_false] at h1
      refine Or.inr ?_
      rcases o with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases h1 with h1 | h1
      exacts [Or.inl (by omega), Or.inr ⟨1, h1.1.symm, h1.2⟩, Or.inr ⟨1, h1.1.symm, h1.2⟩,
        Or.inl (by omega)]
    · simp only [ki, kj, ite_false] at h1
      refine Or.inr ?_
      rcases o' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases h1 with h1 | h1
      exacts [Or.inl (by omega), Or.inr ⟨2, h1.1.symm, h1.2⟩, Or.inr ⟨2, h1.1.symm, h1.2⟩,
        Or.inl (by omega)]
  · -- the columns 1 and 2 hang by one exchange each
    have at_j := ends j (by omega)
    have at_k := ends k (by omega)
    simp only [ji, ite_true, ite_false] at at_j
    simp only [ki, kj, ite_false] at at_k
    have own : ∀ g, 0 < g → g < 3 → ∀ z, ¬ (g = l ∧ ((4 : ℕ) : ℤ) ∣ z - (x + (j - i)) ∨
        g = r ∧ ((4 : ℕ) : ℤ) ∣ z - (y + (j - i))) →
          ¬ (g = l' ∧ ((4 : ℕ) : ℤ) ∣ z - (x' + (k - i)) ∨
          g = r' ∧ ((4 : ℕ) : ℤ) ∣ z - (y' + (k - i))) → ρ g z = ρ g (z + 1) := by
      intro g h1 h2 z n1 n2
      refine vert g h1 h2 z ?_
      rintro ⟨J, hJ, h⟩
      rcases all J hJ with rfl | rfl | rfl
      · simp only [ite_true] at h
        rcases h with h | h <;> [exact absurd h.1 (by omega); exact absurd h.1 (by omega)]
      · simp only [ji, ite_true, ite_false] at h; exact n1 h
      · simp only [ki, kj, ite_false] at h; exact n2 h
    have one := leaf_column (g := 1) per (own 1 (by omega) (by omega)) at_j (o.imp
      (fun h => ⟨h.1, by omega, by omega⟩) fun h => ⟨h.1, by omega, by omega⟩)
    have two := leaf_column (g := 2) per (fun z a b => own 2 (by omega) (by omega) z b a) at_k
      (o'.imp (fun h => ⟨h.1, by omega, by omega⟩) fun h => ⟨h.1, by omega, by omega⟩)
    have oneu : ρ u (α + (j - i)) = ρ u (α + (j - i) + 1) ∧ ∀ z, ρ 1 z = ρ u (α + (j - i)) := by
      rcases o with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      exacts [⟨one.2.1, fun z => (one.2.2 z).trans at_j.1⟩, ⟨one.1, one.2.2⟩]
    have twow : ρ w (β + (k - i)) = ρ w (β + (k - i) + 1) ∧ ∀ z, ρ 2 z = ρ w (β + (k - i)) := by
      rcases o' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      exacts [⟨two.2.1, fun z => (two.2.2 z).trans at_k.1⟩, ⟨two.1, two.2.2⟩]
    constructor
    · intro a ha
      fin_cases a
      exacts [absurd rfl ha, oneu.1, twow.1]
    · intro flat g h1 h2 z
      obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
      · rw [oneu.2]; exact flat u u3 (by omega) _
      · rw [twow.2]; exact flat w w3 (by omega) _

/-- Neighbours `u`, `w` of the places `k₁`, `k₂` on the second tour, where at most one is the place
`n` of the last column, and then the other is not the place 1. -/
theorem exists_neighbours {d n k₁ k₂ : ℕ} (h8 : 8 ≤ d) (a0 : 2 ≤ k₁) (a2 : k₁ + 1 < d)
    (b0 : 2 ≤ k₂) (b2 : k₂ < d) (n2 : 2 ≤ n) (ab : k₁ ≠ k₂) :
    ∃ u w : ℕ, (u = k₁ + 1 ∨ k₁ = u + 1) ∧ (w = k₂ + 1 ∨ k₂ = w + 1) ∧ w < d ∧ u ≠ w ∧
      (u ≠ n ∧ w ≠ n ∨ u = n ∧ w ≠ n ∧ w ≠ 1 ∨ w = n ∧ u ≠ n ∧ u ≠ 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, k₁ = k + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k₂ = l + 1 := ⟨k₂ - 1, by omega⟩
  have go : ∀ w, (w = l + 2 ∨ w = l) → w < d → (w = n → l + 2 = d) →
      ∃ u, (u = k + 2 ∨ u = k) ∧ u ≠ w ∧
        (u ≠ n ∧ w ≠ n ∨ u = n ∧ w ≠ n ∧ w ≠ 1 ∨ w = n ∧ u ≠ n ∧ u ≠ 1) := by
    intro w h1 h2 h3
    by_cases h4 : k ≠ w ∧ k ≠ n ∧ (w = n → k ≠ 1)
    · exact ⟨k, Or.inr rfl, by omega⟩
    by_cases h5 : k + 2 ≠ w ∧ k + 2 ≠ n
    · exact ⟨k + 2, Or.inl rfl, by omega⟩
    by_cases h6 : k = n
    · exact ⟨k, Or.inr rfl, by omega⟩
    · exact ⟨k + 2, Or.inl rfl, by omega⟩
  by_cases h : l = n ∧ l + 2 < d
  · obtain ⟨u, h1, h2, h3⟩ := go (l + 2) (Or.inl rfl) h.2 (by omega)
    exact ⟨u, l + 2, by omega, by omega, h.2, h2, h3⟩
  · obtain ⟨u, h1, h2, h3⟩ := go l (Or.inr rfl) (by omega) (by omega)
    exact ⟨u, l, by omega, by omega, by omega, h2, h3⟩

/-- The same, when each place `k` of the second tour is in a column `σ k` of the first. -/
theorem isHamiltonDecomposableInto_of_columns_four [Finite A] (T : Tour s 4 d p c)
    (T' : Tour s 4 d q c') (hd : d % 2 = 0) (h8 : 8 ≤ d) (hc : c % 2 = 0)
    (hg : Int.gcd c' (4 : ℕ) = 4) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {Y : ℕ} {hY : ℤ} (Y1 : Y % 2 = 1)
    (Y3 : 3 ≤ Y) (Yd : Y + 5 ≤ d) (q0 : ∀ z, pt s q (0 : ℕ) z = pt s p (0 : ℕ) z)
    (q1 : ∀ z, pt s q (1 : ℕ) z = pt s p Y (hY + z)) {σ : ℕ → ℕ} {h : ℕ → ℤ}
    (hσ : ∀ k : ℕ, σ k < d ∧ ∀ z, pt s q k z = pt s p (σ k) (h k + z)) (σ0 : σ 0 = 0)
    (σ1 : σ 1 = Y) (σz : σ d = 0) (σi : ∀ k < d, ∀ k' < d, σ k = σ k' → k = k')
    (σs : ∀ g < d, ∃ k < d, σ k = g)
    (ne : ∀ {k k' g g' : ℕ}, (k' = k + 1 ∨ k = k' + 1) → σ k = g → σ k' = g' →
      ¬ (d : ℤ) ∣ (g' : ℤ) - g - 1 ∧ ¬ (d : ℤ) ∣ (g : ℤ) - g' - 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  -- the places of the columns 1, 2 and `d - 1`
  obtain ⟨k₁, k₁d, e₁⟩ := σs 1 (by omega)
  obtain ⟨k₂, k₂d, e₂⟩ := σs 2 (by omega)
  obtain ⟨n, nd, en⟩ := σs (d - 1) (by omega)
  have a0 : k₁ ≠ 0 := by rintro rfl; omega
  have a1 : k₁ ≠ 1 := by rintro rfl; omega
  have b0 : k₂ ≠ 0 := by rintro rfl; omega
  have b1 : k₂ ≠ 1 := by rintro rfl; omega
  have ab : k₁ ≠ k₂ := by rintro rfl; omega
  have a2 : k₁ + 1 ≠ d := fun e => by
    have := (ne (Or.inr rfl) (e ▸ σz : σ (k₁ + 1) = 0) e₁).1
    simp at this
  have n0 : n ≠ 0 := by rintro rfl; omega
  have n1 : n ≠ 1 := by rintro rfl; omega
  have na : n ≠ k₁ := by rintro rfl; omega
  have nb : n ≠ k₂ := by rintro rfl; omega
  -- the neighbours of the columns 1 and 2
  have up1 : ∀ k, (k = k₁ + 1 ∨ k₁ = k + 1) → k < d → 3 ≤ σ k := fun k hk kd => by
    have h1 := ne hk e₁ rfl
    have h2 : σ k ≠ 1 := fun h => by have := σi k kd k₁ k₁d (h.trans e₁.symm); omega
    have h3 : σ k ≠ 2 := fun h => h1.1 (by rw [h]; simp)
    have h4 : σ k ≠ 0 := fun h => h1.2 (by rw [h]; simp)
    omega
  have up2 : ∀ k, (k = k₂ + 1 ∨ k₂ = k + 1) → k < d → k ≠ 0 → 3 ≤ σ k := fun k hk kd k0 => by
    have h1 := ne hk e₂ rfl
    have h2 : σ k ≠ 2 := fun h => by have := σi k kd k₂ k₂d (h.trans e₂.symm); omega
    have h3 : σ k ≠ 1 := fun h => h1.2 (by rw [h]; simp)
    have h4 : σ k ≠ 0 := fun h => k0 (σi k kd 0 (by omega) (h.trans σ0.symm))
    omega
  have a3 : 2 ≤ k₁ := by clear * - a0 a1; omega
  have b3 : 2 ≤ k₂ := by clear * - b0 b1; omega
  have n3 : 2 ≤ n := by clear * - n0 n1; omega
  have a4 : k₁ + 1 < d := by clear * - a2 k₁d; omega
  have k12 : k₂ ≠ k₁ + 1 ∧ k₁ ≠ k₂ + 1 :=
    ⟨fun h => by have := up1 k₂ (Or.inl h) k₂d; omega,
      fun h => by have := up1 k₂ (Or.inr h) k₂d; omega⟩
  obtain ⟨u, w, hu, hw, wd, uw, hc3⟩ := exists_neighbours (n := n) h8 a3 a4 b3 k₂d n3 ab
  have ud : u < d := by clear * - hu a4; omega
  have w0 : w ≠ 0 := by clear * - hw b3; omega
  have d1 : 1 < d := by clear * - h8; omega
  have is : ∀ {k k' : ℕ}, k < d → k' < d → (σ k = σ k' ↔ k = k') := fun h1 h2 =>
    ⟨σi _ h1 _ h2, fun e => e ▸ rfl⟩
  have hc4 : σ u ≠ d - 1 ∧ σ w ≠ d - 1 ∨ σ u = d - 1 ∧ σ w ≠ d - 1 ∧ σ w ≠ Y ∨
      σ w = d - 1 ∧ σ u ≠ d - 1 ∧ σ u ≠ Y := by
    rw [← en, ← σ1]
    simp only [ne_eq, is ud nd, is wd nd, is wd d1, is ud d1]
    exact hc3
  -- the gap between two neighbours
  have gap : ∀ k k' : ℕ, (k' = k + 1 ∨ k = k' + 1) → ∃ f l r : ℕ, ∃ x y : ℤ,
      (f = k ∧ k' = k + 1 ∨ f = k' ∧ k = k' + 1) ∧ (∀ z, pt s q f z = pt s p l (x + z)) ∧
      (∀ z, pt s q (f + 1 : ℕ) z = pt s p r (y + z)) ∧
      (l = σ k ∧ r = σ k' ∧ y = h k' ∨ r = σ k ∧ l = σ k' ∧ x = h k') := by
    rintro k k' (rfl | rfl)
    · exact ⟨k, _, _, _, _, Or.inl ⟨rfl, rfl⟩, (hσ k).2, (hσ _).2, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨k', _, _, _, _, Or.inr ⟨rfl, rfl⟩, (hσ k').2, (hσ _).2, Or.inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨f, l, r, x, y, hf, P, Q, o⟩ := gap k₁ u hu
  obtain ⟨f', l', r', x', y', hf', P', Q', o'⟩ := gap k₂ w hw
  rw [e₁] at o
  rw [e₂] at o'
  have bounds : 1 ≤ f ∧ f + 1 < d ∧ 1 ≤ f' ∧ f' + 1 < d ∧ f ≠ f' := by
    clear * - hf hf' a3 a4 b3 k₂d wd w0 ab uw k12
    omega
  exact isHamiltonDecomposableInto_of_four_zero T T' hd hc hg D hG Y1 Y3 Yd q0 q1 bounds.1
    bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 bounds.2.2.2.2 P Q o P' Q' o' (up1 u hu ud) (hσ u).1
    (up2 w hw wd w0) (hσ w).1 (fun e => uw (σi u ud w wd e)) hc4

/-- **Two bundles with even shifts, `s` of order 4.** Nothing is asked of the graph of the
classes. -/
theorem isHamiltonDecomposableInto_of_order_four [Finite A] (T : Tour s 4 d p c)
    (T' : Tour s 4 d q c') (hd : d % 2 = 0) (h8 : 8 ≤ d) (hc : c % 2 = 0) (hc' : c' % 2 = 0)
    (D : Disjoint (graph s p) (graph s q)) (hA : Apart s p q) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2d : (2 : ℤ) ∣ d := by exact_mod_cast Nat.dvd_of_mod_eq_zero hd
  have d0 : (d : ℤ) ≠ 0 := by omega
  choose τ η hτ using fun i => T.surj (q i)
  have qp : ∀ i y, pt s q i y = pt s p (τ i) (η i + y) := fun i y => by
    rw [pt, hτ i]; simp only [pt]; module
  have inj : ∀ i j, (d : ℤ) ∣ τ i - τ j → (d : ℤ) ∣ i - j := by
    rintro i j ⟨e, he⟩
    refine T'.inj (y := 0) (y' := η i + e * c - η j) ?_
    rw [qp, qp, show τ i = τ j + e * d by linarith, T.pt_shift]
    congr 1; ring
  have no := not_short T T' (by omega) hA hτ
  -- an edge of the second tour between places of different parity
  obtain ⟨i, hi⟩ : ∃ i, (τ (i + 1) - τ i) % 2 = 1 := by
    by_contra h
    push Not at h
    have same : ∀ i, (τ i - τ 0) % 2 = 0 := fun i => by
      induction i using Int.induction_on with
      | zero => simp
      | succ i ih => have := h i; omega
      | pred i ih => have := h (-i - 1); rw [sub_add_cancel] at this; omega
    obtain ⟨k, y, h1⟩ := T'.surj (pt s p (τ 0 + 1) 0)
    rw [qp] at h1
    have := h2d.trans (T.inj h1)
    have := same k
    omega
  -- the direction in which it goes up, to a column far from the last one
  obtain ⟨ε, hε, Y, Y1, Y3, Yd, eY⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Y : ℕ, Y % 2 = 1 ∧ 3 ≤ Y ∧
      Y + 5 ≤ d ∧ (d : ℤ) ∣ ε * (τ (i + 1) - τ i) - Y := by
    have a1 := Int.emod_nonneg (τ (i + 1) - τ i) d0
    have a2 := Int.emod_lt_of_pos (τ (i + 1) - τ i) (show (0 : ℤ) < d by omega)
    have a3 := Int.dvd_self_sub_emod (x := τ (i + 1) - τ i) (m := d)
    have a4 := h2d.trans a3
    have n1 := no i 1 (by simp)
    have n2 := no i (-1) (by simp)
    generalize (τ (i + 1) - τ i) % (d : ℤ) = r at *
    have r1 : r ≠ 1 := by rintro rfl; exact n1 a3
    have r2 : r ≠ d - 1 := by
      rintro rfl
      exact n2 (by convert Int.dvd_add a3 (dvd_refl (d : ℤ)) using 1; ring)
    by_cases h : r + 5 ≤ d
    · exact ⟨1, Or.inl rfl, r.toNat, by omega, by omega, by omega, by
        rwa [one_mul, Int.toNat_of_nonneg a1]⟩
    · refine ⟨-1, Or.inr rfl, 3, rfl, le_rfl, by omega, ?_⟩
      obtain rfl : r = d - 3 := by omega
      convert Int.dvd_neg.2 (Int.dvd_add a3 (dvd_refl (d : ℤ))) using 1; push_cast; ring
  have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have back : ∀ {x : ℤ}, (d : ℤ) ∣ ε * x → (d : ℤ) ∣ x := fun {x} h => by
    have := Dvd.dvd.mul_left h ε
    rwa [← mul_assoc, ε2, one_mul] at this
  obtain ⟨T₁, G₁⟩ := T.read hε (τ i) (η i)
  obtain ⟨T₂, G₂⟩ := T'.read (Or.inl rfl) i 0
  set p₁ := fun n : ℤ => p (ε * n + τ i) + η i • s
  set q₁ := fun n : ℤ => q (1 * n + i) + (0 : ℤ) • s
  -- the column of each place of the second tour
  let σ : ℕ → ℕ := fun k => ((ε * (τ (i + k) - τ i)) % d).toNat
  have σd : ∀ k : ℕ, σ k < d := fun k => by
    have := Int.emod_lt_of_pos (ε * (τ (i + k) - τ i)) (show (0 : ℤ) < d by omega)
    have := Int.emod_nonneg (ε * (τ (i + k) - τ i)) d0
    simp only [σ]; omega
  have σe : ∀ k : ℕ, (d : ℤ) ∣ ε * (τ (i + k) - τ i) - σ k := fun k => by
    simp only [σ]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ d0)]
    exact Int.dvd_self_sub_emod
  have conv : ∀ k g : ℕ, (d : ℤ) ∣ ε * (τ (i + k) - τ i) - g →
      ∃ h : ℤ, ∀ y, pt s q₁ k y = pt s p₁ g (h + y) := by
    rintro k g ⟨w, hw⟩
    refine ⟨η (i + k) + ε * w * c - η i, fun y => ?_⟩
    have h1 : τ (i + k) = ε * g + τ i + (ε * w) * d := by
      linear_combination ε * hw - (τ (i + k) - τ i) * ε2
    have h2 : pt s q₁ k y = pt s q (i + k) y := by
      simp only [pt, q₁]; rw [one_mul, add_comm (k : ℤ) i]; module
    rw [h2, qp, h1, T.pt_shift]
    simp only [pt, p₁]; module
  choose h hh using fun k => conv k (σ k) (σe k)
  have q0 : ∀ z, pt s q₁ (0 : ℕ) z = pt s p₁ (0 : ℕ) z := fun z => by
    have h2 : pt s q₁ (0 : ℕ) z = pt s q i z := by simp [pt, q₁]
    rw [h2, qp]; simp only [pt, p₁, Nat.cast_zero, mul_zero, zero_add]; module
  obtain ⟨hY, q1⟩ := conv 1 Y (by exact_mod_cast eY)
  -- different places are in different columns, and each column has a place
  have σi : ∀ k < d, ∀ k' < d, σ k = σ k' → k = k' := by
    intro k hk k' hk' e
    have h1 : (d : ℤ) ∣ τ (i + k) - τ (i + k') := back (by
      convert Int.dvd_sub (σe k) (σe k') using 1; rw [e]; ring)
    have := small (inj _ _ h1) (by omega) (by omega)
    omega
  have σs : ∀ g < d, ∃ k < d, σ k = g := by
    intro g hg
    obtain ⟨k, y, h1⟩ := T₂.surj (pt s p₁ g 0)
    rw [T₂.pt_mod (by omega) k y] at h1
    have hk := Int.emod_lt_of_pos k (show (0 : ℤ) < d by omega)
    refine ⟨(k % d).toNat, by omega, ?_⟩
    rw [hh] at h1
    have := σd (k % d).toNat
    have := small (T₁.inj h1) (by omega) (by omega)
    omega
  have ne : ∀ {k k' g g' : ℕ}, (k' = k + 1 ∨ k = k' + 1) → σ k = g → σ k' = g' →
      ¬ (d : ℤ) ∣ (g' : ℤ) - g - 1 ∧ ¬ (d : ℤ) ∣ (g : ℤ) - g' - 1 := by
    have key : ∀ k : ℕ, ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ (d : ℤ) ∣ (σ (k + 1) : ℤ) - σ k - e := by
      intro k e he h
      refine no (i + k) (ε * e) (by rcases hε with rfl | rfl <;> rcases he with rfl | rfl <;> simp)
        (back ?_)
      have h1 := Int.dvd_add (Int.dvd_sub (σe (k + 1)) (σe k)) h
      rw [show i + ((k + 1 : ℕ) : ℤ) = i + k + 1 by push_cast; ring] at h1
      convert h1 using 1
      linear_combination (-e) * ε2
    rintro k k' g g' (rfl | rfl) rfl rfl
    · refine ⟨key k 1 (Or.inl rfl), fun h => key k (-1) (Or.inr rfl) ?_⟩
      convert Int.dvd_neg.2 h using 1; ring
    · refine ⟨fun h => key k' (-1) (Or.inr rfl) ?_, key k' 1 (Or.inl rfl)⟩
      convert Int.dvd_neg.2 h using 1; ring
  have σ0 : σ 0 = 0 := by simp [σ]
  have σ1 : σ 1 = Y := by
    have h1 := σe 1
    have := small (z := (σ 1 : ℤ) - Y) (by
      convert Int.dvd_sub eY (by exact_mod_cast h1 : (d : ℤ) ∣ ε * (τ (i + 1) - τ i) - σ 1) using 1
      ring) (by have := σd 1; omega) (by have := σd 1; omega)
    omega
  have σz : σ d = 0 := by
    have h1 : (d : ℤ) ∣ τ (i + d) - τ i := by
      have h := T'.pt_shift 1 i 0
      rw [one_mul, qp, qp] at h
      exact T.inj h
    simp only [σ]
    rw [Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left h1 ε)]; rfl
  have gcd4 : Int.gcd (1 * c') (4 : ℕ) = 2 ∨ Int.gcd (1 * c') (4 : ℕ) = 4 := by
    rw [one_mul]
    have h1 : (Int.gcd c' (4 : ℕ) : ℤ) ∣ 4 := Int.gcd_dvd_right c' ((4 : ℕ) : ℤ)
    have h2 : (2 : ℤ) ∣ Int.gcd c' (4 : ℕ) :=
      Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hc') (by norm_num)
    have := Int.le_of_dvd (by norm_num) h1
    have : Int.gcd c' (4 : ℕ) ≠ 0 := fun h => by
      have := (Int.gcd_eq_zero_iff.1 h).2; omega
    clear h1
    generalize Int.gcd c' (4 : ℕ) = g at *
    omega
  have ec : (ε * c) % 2 = 0 := by rcases hε with rfl | rfl <;> omega
  rcases gcd4 with g2 | g4
  · exact isHamiltonDecomposableInto_of_four_two T₁ T₂ hd ec g2 (by rw [G₁, G₂]; exact D)
      (by rw [G₁, G₂]; exact hG) Y1 (by omega) (q0 0) (q1 0)
  exact isHamiltonDecomposableInto_of_columns_four T₁ T₂ hd h8 ec g4 (by rw [G₁, G₂]; exact D)
    (by rw [G₁, G₂]; exact hG) Y1 Y3 Yd q0 q1 (fun k => ⟨σd k, hh k⟩) σ0 σ1 σz σi σs ne

/-- **A step of even order 4 or more and even index 8 or more.** -/
theorem isHamiltonDecomposableInto_of_even_order_even_index [Finite A] {r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h8 : 8 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  by_cases h6 : 6 ≤ addOrderOf s
  · exact isHamiltonDecomposableInto_of_even_order_index gen hm h4 hd h8 hr ht h1 h2 (Or.inl h6)
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht
    (fun h => h1 (by rw [h, sub_self]; exact z0)) (fun h => h2 (h ▸ z0))
  have hA := apart_of_steps D hG hr ht h1 h2
  rw [circulantGraph_split]
  have m4 : addOrderOf s = 4 := by omega
  rw [m4] at T T'
  rcases Int.emod_two_eq_zero_or_one c with h | h <;>
    rcases Int.emod_two_eq_zero_or_one c' with h' | h'
  · exact isHamiltonDecomposableInto_of_order_four T T' hd h8 h h' D hA (by rw [hG])
  · have hG' : graph s q ⊔ graph s p = circulantGraph {r, t} := by rw [sup_comm, hG]
    exact isHamiltonDecomposableInto_of_odd_even' T' T hd (by omega) rfl le_rfl h' h D.symm
      (apart_of_steps D.symm hG' hr ht h1 h2) (by rw [hG'])
  · exact isHamiltonDecomposableInto_of_odd_even' T T' hd (by omega) rfl le_rfl h h' D hA
      (by rw [hG])
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd h8 (by omega) (gcd_odd (Or.inr h))
      (gcd_odd (Or.inr h')) D hA (by rw [hG])

end LiftedTours
