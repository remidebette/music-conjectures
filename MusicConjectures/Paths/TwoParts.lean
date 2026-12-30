module

public import MusicConjectures.Paths.PairedLayers
public import KnownResultsPaperLib.Combinatorics.Graph.ColourSwitch
public import Mathlib.Data.ZMod.Basic

/-!
# One colour in two parts

`a` and `b` are two steps, and the classes of the multiples of `a` are numbered round a circle by
`q`, with values modulo `m`: the step `b` goes from each class to the next. The colour
`switched a b S` follows the step `a`, but for the switches in `S`. A switch between a class and the
next joins the tours of the two classes.

If there is one switch in each gap between two classes that follow each other, but for the two gaps
`μ` and `ν`, the colour is in two parts, the arcs between these gaps, and each part is one tour.

* `arc`: the two parts, numbered 0 and 1.
* **`upto_arc`**: each part is one tour.
-/

@[expose] public section

namespace TwoParts

open SimpleGraph EdgeColours ColourSwitch

variable {A : Type*} [AddCommGroup A] {a b : A} {S : Set A} {m : ℕ} {q : A →+ ZMod m}
  {β : A → Bool}

/-- Round a class with one gap, nothing changes. -/
theorem eq_of_one_gap [Finite A] {e : A}
    (h : ∀ y, y - e ∈ AddSubgroup.zmultiples a → y ≠ e → β y = β (y + a)) {y : A}
    (hy : y - e ∈ AddSubgroup.zmultiples a) : β y = β e := by
  have many : ∀ n : ℕ, β (e + a + n • a) = β (e + a) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      by_cases k : e + a + n • a = e
      · rw [k]
      · rw [← h _ (by
          rw [add_assoc, add_sub_cancel_left, ← succ_nsmul']
          exact AddSubgroup.nsmul_mem_zmultiples _ _) k, ih]
  have all : ∀ y, y - e ∈ AddSubgroup.zmultiples a → β y = β (e + a) := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_multiples_iff_mem_zmultiples (x := a)).2
      (sub_mem hy (AddSubgroup.mem_zmultiples a))
    have hn : n • a = y - e - a := hn
    rw [← many n, hn]; congr 1; abel
  rw [all y hy, all e (by simp)]

/-- What does not change along the first colour is constant on an arc of classes, with a switch in
each gap inside and none after the last class. -/
theorem eq_on_arc [Finite A] (st : Steps a b) (ha : q a = 0) (hb : q b = 1)
    (ker : ∀ x, q x = 0 → x ∈ AddSubgroup.zmultiples a)
    (inj : ∀ s ∈ S, ∀ s' ∈ S, q s = q s' → s = s')
    (hβ : ∀ x y, (switched a b S).Adj x y → β x = β y) {r : ZMod m} {H : ℕ}
    (used : ∀ i < H, ∃ s ∈ S, q s = r + i) (high : ∀ s ∈ S, q s ≠ r + H)
    {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) {x y : A}
    (hx : q x = r + i) (hy : q y = r + j) : β x = β y := by
  have mem : ∀ {x y}, q x = q y → x - y ∈ AddSubgroup.zmultiples a := fun h =>
    ker _ (by rw [map_sub, h, sub_self])
  obtain ⟨z, hz⟩ : ∃ z, q z = r + (0 : ℕ) := by
    refine ⟨x - i • b, ?_⟩
    rw [map_sub, map_nsmul, hx, hb, nsmul_one, Nat.cast_zero, add_zero, add_sub_cancel_right]
  -- each class, once the next one is known
  have step : ∀ i ≤ H, (i < H → ∀ x y, q x = r + (i + 1 : ℕ) → q y = r + (i + 1 : ℕ) →
      β x = β y) →
      ∀ x y, q x = r + i → q y = r + i → β x = β y := by
    intro i hi next
    -- the switch towards the next class changes nothing
    have flat : ∀ y, q y = r + i → y - b ∉ S → β y = β (y + a) := by
      intro y hy h1
      by_cases h2 : y ∈ S
      · have lt : i < H := by
          refine lt_of_le_of_ne hi ?_
          rintro rfl
          exact high y h2 hy
        have e1 := hβ _ _ (adj_right st (Or.inl h2))
        have e2 := hβ _ _ (adj_right st (x := y + a) (Or.inr (by rwa [add_sub_cancel_right])))
        rw [e1, e2]
        refine next lt _ _ ?_ ?_ <;> simp only [map_add, ha, hb, hy] <;> push_cast <;> ring
      · exact hβ _ _ (adj_left st h2 h1)
    -- one gap at most is left
    obtain ⟨e, he, gap⟩ : ∃ e, q e = r + i ∧ ∀ y, q y = r + i → y ≠ e → y - b ∉ S := by
      by_cases h : ∃ e, q e = r + i ∧ e - b ∈ S
      · obtain ⟨e, he, h⟩ := h
        exact ⟨e, he, fun y hy ne h' => ne (sub_left_injective (inj _ h' _ h (by
          simp only [map_sub, hy, he])))⟩
      · push Not at h
        obtain ⟨e, he⟩ : ∃ e, q e = r + i := ⟨z + i • b, by
          rw [map_add, map_nsmul, hz, hb, nsmul_one, Nat.cast_zero, add_zero]⟩
        exact ⟨e, he, fun y hy _ => h y hy⟩
    have one : ∀ y, q y = r + i → β y = β e := fun y hy =>
      eq_of_one_gap (fun z hz ne => by
        have : q z = r + i := by
          obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
          rw [← sub_add_cancel z e, ← hn, map_add, map_zsmul, ha, smul_zero, zero_add, he]
        exact flat z this (gap z this ne)) (mem (hy.trans he.symm))
    exact fun x y hx hy => (one x hx).trans (one y hy).symm
  have col : ∀ k ≤ H, ∀ x y, q x = r + (H - k : ℕ) → q y = r + (H - k : ℕ) → β x = β y := by
    intro k
    induction k with
    | zero => exact fun _ => step H le_rfl fun h => absurd h (lt_irrefl _)
    | succ k ih =>
      intro hk
      refine step _ (by omega) fun _ => ?_
      rw [show H - (k + 1) + 1 = H - k by omega]
      exact ih (by omega)
  have col' : ∀ i ≤ H, ∀ x y, q x = r + i → q y = r + i → β x = β y := fun i hi => by
    have := col (H - i) (by omega)
    rwa [show H - (H - i) = i by omega] at this
  -- from the first class to each of the others
  have from0 : ∀ i ≤ H, ∀ x y, q x = r + (0 : ℕ) → q y = r + i → β x = β y := by
    intro i
    induction i with
    | zero => exact fun _ => col' 0 (Nat.zero_le _)
    | succ i ih =>
      intro hi x y hx hy
      obtain ⟨s, hs, h⟩ := used i (by omega)
      rw [ih (by omega) x s hx h, hβ _ _ (adj_right st (Or.inl hs))]
      refine col' _ hi _ _ ?_ hy
      rw [map_add, h, hb]; push_cast; ring
  exact (from0 i hi z x hz hx).symm.trans (from0 j hj z y hz hy)

/-- The part of the class `s`: from the class after the gap `μ` to the gap `ν`, or the rest. -/
def arc (μ ν s : ZMod m) : ℕ := if (s - μ - 1).val ≤ (ν - μ - 1).val then 0 else 1

theorem arc_le (μ ν s : ZMod m) : arc μ ν s ≤ 1 := by unfold arc; split_ifs <;> omega

/-- A class, counted from the gap `μ`. -/
theorem exists_place [NeZero m] (μ s : ZMod m) : ∃ k < m, s = μ + 1 + (k : ℕ) :=
  ⟨(s - μ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

theorem val_place {μ : ZMod m} {k : ℕ} (hk : k < m) : (μ + 1 + (k : ZMod m) - μ - 1).val = k := by
  rw [show μ + 1 + (k : ZMod m) - μ - 1 = k by ring, ZMod.val_natCast_of_lt hk]

theorem place_inj {μ : ZMod m} {k l : ℕ} (hk : k < m) (hl : l < m)
    (h : μ + 1 + (k : ZMod m) = μ + 1 + l) : k = l := by
  rw [← val_place (μ := μ) hk, h, val_place hl]

theorem last_place [NeZero m] (μ : ZMod m) : μ = μ + 1 + ((m - 1 : ℕ) : ZMod m) := by
  rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]; push_cast; ring

/-- **Each part is one tour**: one switch in each gap but `μ` and `ν`, and none in these two. -/
theorem upto_arc [Finite A] [NeZero m] {ι : Type*} {G : SimpleGraph A} {κ : Sym2 A → ι} {i : ι}
    (st : Steps a b) (ha : q a = 0) (hb : q b = 1)
    (ker : ∀ x, q x = 0 → x ∈ AddSubgroup.zmultiples a)
    (inj : ∀ s ∈ S, ∀ s' ∈ S, q s = q s' → s = s') {μ ν : ZMod m}
    (used : ∀ k, k ≠ μ → k ≠ ν → ∃ s ∈ S, q s = k) (none : ∀ s ∈ S, q s ≠ μ ∧ q s ≠ ν)
    (e : part G κ i = switched a b S) : Upto G κ i (fun x => arc μ ν (q x)) 0 := by
  obtain ⟨n, hn, rfl⟩ := exists_place μ ν
  have hm := last_place μ
  have eq : ∀ k < m, arc μ (μ + 1 + (n : ZMod m)) (μ + 1 + (k : ZMod m)) = if k ≤ n then 0 else 1 :=
    fun k hk => by rw [arc, val_place hk, val_place hn]
  constructor
  · intro v u h
    refine Or.inl ?_
    -- a gap with a switch is inside a part
    have key : ∀ s ∈ S, arc μ (μ + 1 + (n : ZMod m)) (q s) =
        arc μ (μ + 1 + (n : ZMod m)) (q s + 1) := by
      intro s hs
      obtain ⟨k, hk, h⟩ := exists_place μ (q s)
      have k1 : k ≠ m - 1 := by rintro rfl; exact (none s hs).1 (h.trans hm.symm)
      have k2 : k ≠ n := by rintro rfl; exact (none s hs).2 h
      rw [h, show μ + 1 + (k : ZMod m) + 1 = μ + 1 + ((k + 1 : ℕ) : ZMod m) by push_cast; ring,
        eq k hk, eq (k + 1) (by omega)]
      split_ifs <;> omega
    rw [e, switched_adj st] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, h | h⟩ | ⟨rfl, -⟩ | ⟨rfl, h | h⟩
    · simp [ha]
    · simpa [hb] using key _ h
    · simpa [ha, hb] using key _ h
    · simp [ha]
    · simpa [hb] using (key _ h).symm
    · simpa [ha, hb] using (key _ h).symm
  · intro β hβ v u h
    rw [e] at hβ
    obtain ⟨k, hk, h1⟩ := exists_place μ (q v)
    obtain ⟨l, hl, h2⟩ := exists_place μ (q u)
    have h' : (if k ≤ n then 0 else 1) = if l ≤ n then 0 else 1 := by
      rcases h with h | h
      · simpa only [h1, h2, eq k hk, eq l hl] using h
      · have := h.1; have := h.2
        simp only [h1, h2, eq k hk, eq l hl] at *
        omega
    have gap : ∀ j < m - 1, j ≠ n → ∃ s ∈ S, q s = μ + 1 + (j : ZMod m) := fun j hj jn =>
      used _ (fun h => by have := place_inj (by omega) (by omega) (h.trans hm); omega)
        fun h => jn (place_inj (by omega) hn h)
    by_cases c : k ≤ n
    · refine eq_on_arc st ha hb ker inj hβ (r := μ + 1) (H := n) (fun j hj => gap j (by omega)
        (by omega)) (fun s hs => (none s hs).2) c (j := l) ?_ h1 h2
      by_contra c'
      simp [c, c'] at h'
    · have c' : ¬ l ≤ n := fun c' => by simp [c, c'] at h'
      have move : ∀ j : ℕ, μ + 1 + (n : ZMod m) + 1 + (j : ZMod m) =
          μ + 1 + ((n + 1 + j : ℕ) : ZMod m) := fun j => by push_cast; ring
      refine eq_on_arc st ha hb ker inj hβ (r := μ + 1 + (n : ZMod m) + 1) (H := m - 2 - n)
        (fun j hj => ?_) (fun s hs => ?_) (i := k - n - 1) (j := l - n - 1)
        (by omega) (by omega) ?_ ?_
      · rw [move]; exact gap _ (by omega) (by omega)
      · rw [move, show n + 1 + (m - 2 - n) = m - 1 by omega, ← hm]; exact (none s hs).1
      · rw [move, h1]; congr 3; omega
      · rw [move, h2]; congr 3; omega

end TwoParts
