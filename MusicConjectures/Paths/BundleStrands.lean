module

public import MusicConjectures.Paths.JoinTours
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Exchanges in a bundle of tours, as strands

A step `s` moves a bundle of `g` closed tours to itself, from one tour to the next. A switch at `x`
cuts the strands `x` and `x + s` and joins their lower ends, and their upper ends (`Strands.lean`).

* **`Bundle.one_of_injOn`**: `g - 1` switches at different tours make one tour, wherever they are
  along the tours.
* **`One.exists_insert`**: there is one tour, `s` has odd order, and the strands of one column are
  whole. Some switch in this column leaves one tour. Along the tour each strand is passed up or
  down; as their number is odd, two neighbours are passed the same way. A switch there turns a part
  of the tour round and cuts nothing off. It does not touch a switch in the next column, since the
  two strands of a switch are passed in opposite ways.

This is our own.
-/

@[expose] public section

namespace Strands

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {s : A} {ν : Equiv.Perm A} {B : Finset A}

/-- The strand `x` goes from the place `x` to `ν x`. The squares with base in `B` are switched: for
`x` in `B`, the strands `x` and `x + s` are cut, and their lower ends joined, and their upper
ends. -/
def sw (s : A) (B : Finset A) (e : A × Bool) : A × Bool :=
  if e.1 ∈ B then (e.1 + s, e.2) else if e.1 - s ∈ B then (e.1 - s, e.2) else (e.1, !e.2)

/-- No strand is in two squares. -/
def Free (s : A) (B : Finset A) : Prop := ∀ x ∈ B, x + s ∉ B

omit [DecidableEq A] in
theorem Free.mono {B' : Finset A} (h : Free s B') (sub : B ⊆ B') : Free s B :=
  fun x hx h' => h x (sub hx) (sub h')

theorem sw_empty (e : A × Bool) : sw s ∅ e = (e.1, !e.2) := by simp [sw]

theorem whole_of {x : A} (h1 : x ∉ B) (h2 : x - s ∉ B) : Whole (sw s B) x := fun β => by
  simp [sw, h1, h2]

theorem sw_insert {x : A} (h : Free s (insert x B)) :
    sw s (insert x B) = exch (sw s B) x (x + s) := by
  funext ⟨y, β⟩
  have h1 := h x (Finset.mem_insert_self x B)
  simp only [Finset.mem_insert, not_or] at h1
  by_cases a : y = x
  · subst a; simp [sw, exch]
  by_cases b : y = x + s
  · subst b; simp [sw, exch, h1.1, h1.2]
  · have c : y - s ≠ x := fun h => b (by rw [← h, sub_add_cancel])
    simp [sw, exch, a, b, c]

theorem joining_sw (h : Free s B) (s0 : s ≠ 0) : Joining (sw s B) := by
  constructor
  · rintro ⟨y, β⟩
    by_cases a : y ∈ B
    · simp [sw, a, h y a]
    · by_cases b : y - s ∈ B
      · simp [sw, a, b]
      · simp [sw, a, b]
  · rintro ⟨y, β⟩
    by_cases a : y ∈ B
    · simp [sw, a, s0]
    · by_cases b : y - s ∈ B
      · simp [sw, a, b, s0]
      · simp [sw, a, b]

/-- A bundle of `g` tours: `ν` goes to the next place, `L` numbers the tours. The step `s` goes from
a tour to the next one. -/
structure Bundle (s : A) (ν : Equiv.Perm A) (g : ℕ) (L : A → ZMod g) : Prop where
  comm : ∀ x, ν (x + s) = ν x + s
  next : ∀ x, L (ν x) = L x
  add : ∀ x, L (x + s) = L x + 1
  tour : ∀ P : A → Bool, (∀ x, P (ν x) = P x) → ∀ x x', L x = L x' → P x = P x'

variable {g : ℕ} {L : A → ZMod g}

omit [DecidableEq A] in
theorem Bundle.add_nsmul (H : Bundle s ν g L) (x : A) (n : ℕ) : L (x + n • s) = L x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, H.add, ih]; push_cast; ring

omit [DecidableEq A] in
theorem Bundle.add_zsmul (H : Bundle s ν g L) (x : A) (z : ℤ) : L (x + z • s) = L x + z := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using H.add_nsmul x n
  · have := H.add_nsmul (x + (-(n : ℤ)) • s) n
    rw [add_assoc, ← natCast_zsmul, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this]; simp

variable [NeZero g]

/-- **Switches at different tours join.** Not all tours have a switch, and no two switches start
at the same tour. What is constant after the switches was constant before. -/
theorem Bundle.inv_empty [Finite A] (H : Bundle s ν g L) (s0 : s ≠ 0) (free : Free s B)
    (inj : Set.InjOn L B) {l' : ZMod g} (hl : ∀ x ∈ B, L x ≠ l') {P : A × Bool → Bool}
    (hP : Inv ν (sw s B) P) : Inv ν (sw s ∅) P := by
  induction B using Finset.induction_on with
  | empty => exact hP
  | insert x B hx ih =>
    have free' := free.mono (Finset.subset_insert x B)
    refine ih free' (inj.mono (by simp)) (fun y hy => hl y (Finset.mem_insert_of_mem hy)) ?_
    rw [sw_insert free] at hP
    have h1 := free x (Finset.mem_insert_self x B)
    simp only [Finset.mem_insert, not_or] at h1
    have h2 : x - s ∉ B := fun h => by
      have := free _ (Finset.mem_insert_of_mem h)
      rw [sub_add_cancel] at this
      exact this (Finset.mem_insert_self x B)
    have hj := joining_sw free' s0
    obtain ⟨O, hO⟩ := hj.exists_orient (π := ν)
    have nL : ∀ y ∈ B, L y ≠ L x := fun y hy e => hx (by
      have := inj (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self x B) e
      rwa [← this])
    have hx' := hl x (Finset.mem_insert_self x B)
    -- the tours after `x`, up to `l'`
    let I : ZMod g → Prop := fun j => (j - L x - 1).val ≤ (l' - L x - 1).val
    have step : ∀ j, j ≠ L x → j ≠ l' → (I (j + 1) ↔ I j) := by
      intro j j1 j2
      have a1 : (j - L x - 1).val ≠ (l' - L x - 1).val := fun h => j2 (by
        have := ZMod.val_injective g h
        simpa using this)
      have a2 : (j + 1 - L x - 1).val = (j - L x - 1).val + 1 := by
        rw [show j + 1 - L x - 1 = (j - L x - 1) + 1 by ring]
        have g1 : g ≠ 1 := by rintro rfl; exact hx' (Subsingleton.elim _ _)
        have h1 := ZMod.val_one'' g1
        rw [ZMod.val_add_of_lt, h1]
        rw [h1]
        by_contra h
        have h2 := ZMod.val_lt (j - L x - 1)
        have h3 : ((j - L x - 1).val + 1 : ℕ) = g := by omega
        have h4 := congrArg (Nat.cast : ℕ → ZMod g) h3
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel,
          ZMod.natCast_self, sub_eq_zero] at h4
        exact j1 h4
      simp only [I, a2]
      omega
    classical
    refine Inv.of_merge hj hO (whole_of hx h2) (whole_of h1.2 (by simpa using hx))
      (Z := fun e => decide (I (L e.1))) ⟨?_, ?_⟩ ?_ hP
    · rintro ⟨y, _ | _⟩
      · have := H.next (ν.symm y)
        rw [Equiv.apply_symm_apply] at this
        simp [tie, this]
      · simp [tie, H.next]
    · rintro ⟨y, β⟩
      by_cases a : y ∈ B
      · simp only [sw, a, ite_true, H.add]
        exact decide_eq_decide.2 (step _ (nL y a) (hl y (Finset.mem_insert_of_mem a)))
      · by_cases b : y - s ∈ B
        · simp only [sw, a, b, ite_true, ite_false]
          have := step _ (nL _ b) (hl _ (Finset.mem_insert_of_mem b))
          rw [← H.add, sub_add_cancel] at this
          exact decide_eq_decide.2 this.symm
        · simp [sw, a, b]
    · have i1 : I (L x + 1) := by simp [I]
      have i2 : ¬ I (L x) := fun h => by
        have h3 : (-1 : ZMod g).val + 1 = g := by
          have h4 := ZMod.val_lt (-1 : ZMod g)
          by_contra h5
          have g1 : g ≠ 1 := by rintro rfl; exact hx' (Subsingleton.elim _ _)
          have h6 := ZMod.val_one'' g1
          have h7 := ZMod.val_add_of_lt (a := (-1 : ZMod g)) (b := 1) (by omega)
          rw [neg_add_cancel, ZMod.val_zero] at h7
          omega
        have h4 := ZMod.val_lt (l' - L x - 1)
        simp only [I, sub_self, zero_sub] at h
        have h5 : l' - L x - 1 = -1 := ZMod.val_injective g (by omega)
        exact hx' (by linear_combination -h5)
      simp [H.add, i1, i2]

/-- **All tours but one have one switch**: one tour is left. -/
theorem Bundle.one_of_injOn [Finite A] (H : Bundle s ν g L) (s0 : s ≠ 0) (free : Free s B)
    (inj : Set.InjOn L B) (card : B.card + 1 = g) : One ν (sw s B) := by
  classical
  have card' : (B.image L).card + 1 = g := by rw [Finset.card_image_of_injOn inj, card]
  obtain ⟨l', hl'⟩ : ∃ l', l' ∉ B.image L := by
    by_contra h
    push Not at h
    have := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, ZMod.card] at card'
    omega
  have full : ∀ l, l ≠ l' → l ∈ B.image L := fun l hl => by
    have : insert l' (B.image L) = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_insert_of_notMem hl', card', ZMod.card]
    have h := Finset.mem_univ l
    rw [← this, Finset.mem_insert] at h
    exact h.resolve_left hl
  intro P hP
  have h0 := H.inv_empty s0 free inj (l' := l')
    (fun x hx h => hl' (Finset.mem_image.2 ⟨x, hx, h⟩)) hP
  have flat : ∀ x β, P (x, β) = P (x, false) := fun x β => by
    cases β
    · rfl
    · rw [← h0.2 (x, false), sw_empty]; rfl
  have nx : ∀ x, P (ν x, false) = P (x, false) := fun x => by
    rw [← flat x true, ← h0.1 (x, true)]; rfl
  have lab := H.tour (fun x => P (x, false)) nx
  -- from a tour to the next one
  have up : ∀ x, L x ≠ l' → P (x + s, false) = P (x, false) := fun x hx => by
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (full _ hx)
    have h1 := hP.2 (y, false)
    simp only [sw, hy, ite_true] at h1
    rw [lab (x + s) (y + s) (by rw [H.add, H.add, e]), h1]
    exact lab y x e
  have all : ∀ (n : ℕ) x x', L x = l' + 1 → L x' = l' + 1 + n → n < g →
      P (x', false) = P (x, false) := by
    intro n
    induction n with
    | zero => intro x x' h1 h2 _; exact lab _ _ (by rw [h1, h2]; simp)
    | succ n ih =>
      intro x x' h1 h2 hn
      have h3 : L (x' - s) = l' + 1 + n := by
        have := H.add (x' - s)
        rw [sub_add_cancel, h2] at this
        push_cast at this
        have h4 := add_right_cancel (this.symm.trans (add_assoc _ _ _).symm)
        exact h4
      rw [← ih x (x' - s) h1 h3 (by omega), ← up (x' - s), sub_add_cancel]
      rw [h3]
      intro h
      have h5 : ((n + 1 : ℕ) : ZMod g) = 0 := by
        push_cast
        linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h5
      exact absurd (Nat.le_of_dvd (by omega) h5) (by omega)
  have low : ∀ x x', P (x, false) = P (x', false) := by
    intro x x'
    have h1 : L (x + (l' + 1 - L x).val • s) = l' + 1 := by rw [H.add_nsmul]; simp
    have h2 : ∀ z, P (z, false) = P (x + (l' + 1 - L x).val • s, false) := fun z =>
      all (L z - (l' + 1)).val _ z h1 (by simp) (ZMod.val_lt _)
    rw [h2 x, h2 x']
  rintro ⟨x, β⟩ ⟨x', β'⟩
  rw [flat x β, flat x' β', low]

/-- **One more switch.** One tour, and in the column of `x₀` no strand is cut. The order of `s` is
odd. Then a switch in this column, next to no other one, leaves one tour. -/
theorem One.exists_insert [Finite A] (h1 : One ν (sw s B)) (comm : ∀ x, ν (x + s) = ν x + s)
    (s0 : s ≠ 0) (free : Free s B) {k : ℕ} (odd : Odd k) (hk : k • s = 0) (x₀ : A)
    (col : ∀ n : ℕ, x₀ + n • s ∉ B) : ∃ n : ℕ, One ν (sw s (insert (x₀ + n • s) B)) ∧
      Free s (insert (x₀ + n • s) B) ∧ ν (x₀ + n • s) ∉ B ∧ ν.symm (x₀ + n • s) ∉ B := by
  obtain ⟨O, hO⟩ := (joining_sw free s0).exists_orient (π := ν)
  have k1 := odd.pos
  have out : ∀ n : ℕ, x₀ + n • s - s ∉ B := fun n h => col (n + (k - 1)) (by
    have : x₀ + (n + (k - 1)) • s = x₀ + n • s - s := by
      have h1 : k • s = (k - 1) • s + s := by rw [← succ_nsmul, Nat.sub_add_cancel k1]
      rw [hk] at h1
      rw [add_nsmul, eq_neg_of_add_eq_zero_left h1.symm]
      abel
    rwa [this])
  have wh : ∀ n : ℕ, Whole (sw s B) (x₀ + n • s) := fun n => whole_of (col n) (out n)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, O (x₀ + n • s, false) = O (x₀ + n • s + s, false) := by
    by_contra h
    push Not at h
    have alt : ∀ j : ℕ, O (x₀ + (2 * j) • s, false) = O (x₀, false) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := h (2 * j)
        have h2 := h (2 * j + 1)
        rw [succ_nsmul, ← add_assoc] at h2
        rw [← ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, succ_nsmul, succ_nsmul, ← add_assoc,
          ← add_assoc]
        revert h1 h2
        generalize O (x₀ + (2 * j) • s, false) = u
        generalize O (x₀ + (2 * j) • s + s, false) = v
        generalize O (x₀ + (2 * j) • s + s + s, false) = w
        revert u v w; decide
    obtain ⟨j, rfl⟩ := odd
    have h1 := h (2 * j)
    rw [add_assoc, ← succ_nsmul, hk, add_zero, alt] at h1
    exact h1 rfl
  have fr : Free s (insert (x₀ + n • s) B) := by
    intro y hy h
    rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 h with h | h
    · exact s0 (by simpa using h)
    · refine col (n + 1) ?_
      rwa [succ_nsmul, ← add_assoc]
    · exact out n (by rw [← h, add_sub_cancel_right]; exact hy)
    · exact free y hy h
  have w1 := wh n
  have w2 : Whole (sw s B) (x₀ + n • s + s) := by
    have := wh (n + 1)
    rwa [succ_nsmul, ← add_assoc] at this
  refine ⟨n, fun P hP => ?_, fr, fun h => ?_, fun h => ?_⟩
  · rw [sw_insert fr] at hP
    exact h1 P (hP.of_same (joining_sw free s0) hO w1 w2 (fun h => s0 (by simpa using h.symm)) hn)
  · have e1 := hO.2 (ν (x₀ + n • s), false)
    have pass : ∀ a, Whole (sw s B) a → O (ν a, false) = O (a, false) := fun a ha => by
      have h1 := hO.1 (a, true)
      have h2 := hO.2 (a, false)
      rw [ha] at h2
      simp only [tie, reduceIte] at h1
      rw [h1]; simpa using h2
    simp only [sw, h, ite_true] at e1
    rw [← comm, pass _ w1, pass _ w2, hn] at e1
    simp at e1
  · have e1 := hO.2 (ν.symm (x₀ + n • s), true)
    have pass : ∀ a, O (ν.symm a, true) = !O (a, false) := fun a => hO.1 (a, false)
    simp only [sw, h, ite_true] at e1
    rw [show ν.symm (x₀ + n • s) + s = ν.symm (x₀ + n • s + s) by
      rw [Equiv.eq_symm_apply, comm, Equiv.apply_symm_apply], pass, pass, hn] at e1
    simp at e1

end Strands
