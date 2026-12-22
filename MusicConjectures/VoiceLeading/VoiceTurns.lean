module

public import MusicConjectures.VoiceLeading.VoiceTours
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Voices in turn: no round-robin tour of three voices, except perhaps on eleven notes

A variant of the voice-leading tours of `VoiceTours` (every chord once, one
voice a half step at a time): **the voices move strictly in turn**. Label the three voices
`0, 1, 2` in their order round the note clock (a move never changes it). A *round-robin tour*
(`IsRoundRobinTour`) plays all `C(n, 3)` three-note chords, each once, and step `t` moves voice
`t mod 3` (or `-t mod 3`, the other order). A labelled chord is `v : ZMod 3 → ZMod n`, its gaps
`gap v j` (from voice `j` up to voice `j + 1`) are positive and make one turn (`IsLabelled`).

The argument is ours (PR #4 note `notes/problems/voice-leading-tours.md`, section
"Voices in turn: a counting obstruction"); the proof here is ours too.

* `pat_move`: moving voice `i` flips the parities of the two gaps beside it, and no other.
* `IsRoundRobinTour.pat_mod`: in a round-robin tour the parities of the gaps at step `t` depend
  only on `t mod 3`; `IsRoundRobinTour.pat_inj`: the three patterns of a round are distinct.
* `IsRoundRobinTour.card_filter`: hence a kind of chord that a single pattern describes (all gaps
  odd, `AllOdd`; all gaps even, `AllEven`; both said of the notes alone) is played exactly at the
  steps of one residue mod 3: there are as many such chords as such steps.
* `card_allOdd`, `card_allEven`: on `2m + 1` notes `6 · #AllOdd = n (m + 1) m`; on `2m` notes
  `6 · #AllEven = n (m - 1)(m - 2)`. Counted through the chords that contain `0`
  (`card_filter_mul_three`, every note is in as many) and an explicit list of those.
* **`no_roundRobin_three`**: no round-robin tour of three voices on `n ≥ 5` notes unless
  `n = 11`, for every `n` (no computation), in either order.

On 11 notes the count fits (55 chords with all gaps odd, 165 steps); that case is left to a SAT
search (the note above), not settled here.

Context, not used in the proof: the tours without the order condition exist exactly when `n` and
`k` are not both even (T. C. Enns, "Hamiltonian circuits and paths in subset graphs with circular
adjacency", *Discrete Math.* 122 (1993) 153–165, Thm 2 p. 164); the nearest variant found in the
literature are single-track Gray codes, where one block of steps is repeated up to a rotation
(T. Mütze, "Combinatorial Gray codes, an updated survey", *Electron. J. Combin.* DS26 (2023),
arXiv:2202.01280v4, §3.12 pp. 17–18); nothing was found on a prescribed order of the moving
elements.
-/

@[expose] public section

namespace VoiceTurns

open Finset

variable {n : ℕ}

/-- Three labelled voices on the `n`-note clock: `v j` is the note of voice `j`. -/
abbrev Voices (n : ℕ) := ZMod 3 → ZMod n

/-- The gap from voice `j` up to voice `j + 1`, a number in `[0, n)`. -/
def gap (v : Voices n) (j : ZMod 3) : ℕ := (v (j + 1) - v j).val

/-- The voices are on three distinct notes, in the order `0, 1, 2` going up round the note clock: no
gap is zero, and the gaps make one turn. -/
def IsLabelled (v : Voices n) : Prop :=
  (∀ j, v (j + 1) - v j ≠ 0) ∧ gap v 0 + gap v 1 + gap v 2 = n

/-- Voice `i` moves a half step, up or down; the other voices stay. -/
def MovesVoice (i : ZMod 3) (v w : Voices n) : Prop :=
  ∃ δ : ZMod n, (δ = 1 ∨ δ = -1) ∧ w = Function.update v i (v i + δ)

/-- The parities of the three gaps. -/
def pat (v : Voices n) : ZMod 3 → ZMod 2 := fun j => (gap v j : ZMod 2)

/-- The change of the parities when voice `i` moves: the gaps on both sides of it. -/
def flip (i : ZMod 3) : ZMod 3 → ZMod 2 := Pi.single (i - 1) 1 + Pi.single i 1

theorem val_add_one_of_ne_zero [NeZero n] {x : ZMod n} (h : x + 1 ≠ 0) :
    (x + 1).val = x.val + 1 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : n = 1 := by have := NeZero.ne n; omega
    subst this
    exact absurd (Subsingleton.elim _ _) h
  · have : Fact (1 < n) := ⟨hn⟩
    rw [ZMod.val_add, ZMod.val_one]
    have hx := ZMod.val_lt x
    rcases Nat.lt_or_ge (x.val + 1) n with h' | h'
    · exact Nat.mod_eq_of_lt h'
    · exfalso
      apply h
      rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_one, show x.val + 1 = n by omega,
        Nat.mod_self]

/-- A difference that changes by one, and is never zero, changes the parity of its value. -/
theorem cast_val_flip [NeZero n] {a b : ZMod n} (h : b = a + 1 ∨ a = b + 1) (ha : a ≠ 0)
    (hb : b ≠ 0) : ((b.val : ℕ) : ZMod 2) = (a.val : ZMod 2) + 1 := by
  rcases h with rfl | rfl
  · rw [val_add_one_of_ne_zero hb]; push_cast; ring
  · rw [val_add_one_of_ne_zero ha]; push_cast
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

theorem zmod3_cases (i j : ZMod 3) : j = i - 1 ∨ j = i ∨ j = i + 1 := by
  revert i j; decide

theorem zmod3_facts (i : ZMod 3) :
    i - 1 + 1 = i ∧ i - 1 ≠ i ∧ i + 1 ≠ i ∧ i ≠ i - 1 ∧ i + 1 + 1 ≠ i ∧ i + 1 ≠ i - 1 := by
  revert i; decide

theorem flip_round (a d : ZMod 3) (hd : d ≠ 0) : flip a + flip (a + d) + flip (a + d + d) = 0 := by
  revert a d; decide

theorem flip_ne (d : ZMod 3) (hd : d ≠ 0) :
    flip 0 ≠ 0 ∧ flip d ≠ 0 ∧ flip 0 + flip d ≠ 0 := by
  revert d; decide

/-- **Moving one voice flips the parities of the two gaps beside it**, and of no other. -/
theorem pat_move [NeZero n] {i : ZMod 3} {v w : Voices n} (hv : IsLabelled v) (hw : IsLabelled w)
    (h : MovesVoice i v w) : pat w = pat v + flip i := by
  obtain ⟨δ, hδ, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zmod3_facts i
  funext j
  simp only [pat, gap, Pi.add_apply, flip]
  rcases zmod3_cases i j with hj | hj | hj <;> rw [hj]
  · rw [h1, Function.update_self, Function.update_of_ne h2, Pi.single_eq_same,
      Pi.single_eq_of_ne h2, add_zero]
    have := hw.1 (i - 1)
    rw [h1, Function.update_self, Function.update_of_ne h2] at this
    have hv' := hv.1 (i - 1)
    rw [h1] at hv'
    refine cast_val_flip ?_ hv' this
    rcases hδ with rfl | rfl
    · left; ring
    · right; ring
  · rw [Function.update_self, Function.update_of_ne h3, Pi.single_eq_same,
      Pi.single_eq_of_ne h4, zero_add]
    have := hw.1 i
    rw [Function.update_self, Function.update_of_ne h3] at this
    refine cast_val_flip ?_ (hv.1 i) this
    rcases hδ with rfl | rfl
    · right; ring
    · left; ring
  · rw [Function.update_of_ne h5, Function.update_of_ne h3, Pi.single_eq_of_ne h6,
      Pi.single_eq_of_ne h3, add_zero, add_zero]


/-! ### Labelled chords: the gaps and the notes -/

theorem zmod3_eq (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

theorem IsLabelled.gap_ne_zero {v : Voices n} (hv : IsLabelled v) (j : ZMod 3) : gap v j ≠ 0 := by
  unfold gap; rw [Ne, ZMod.val_eq_zero]; exact hv.1 j

/-- The gaps make one turn, starting from any voice. -/
theorem IsLabelled.gap_sum {v : Voices n} (hv : IsLabelled v) (a : ZMod 3) :
    gap v a + gap v (a + 1) + gap v (a + 2) = n := by
  have h := hv.2
  rcases zmod3_eq a with rfl | rfl | rfl
  · rw [zero_add, zero_add]; exact h
  · rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl]; omega
  · rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl]; omega

/-- From voice `a`, the voice after next is two gaps up. -/
theorem IsLabelled.val_two [NeZero n] {v : Voices n} (hv : IsLabelled v) (a : ZMod 3) :
    (v (a + 2) - v a).val = gap v a + gap v (a + 1) := by
  have e : v (a + 2) - v a = (v (a + 1 + 1) - v (a + 1)) + (v (a + 1) - v a) := by
    rw [show a + 1 + 1 = a + 2 by ring]; ring
  have hs := hv.gap_sum a
  have h2 := hv.gap_ne_zero (a + 2)
  have g1 : (v (a + 1 + 1) - v (a + 1)).val = gap v (a + 1) := rfl
  have g0 : (v (a + 1) - v a).val = gap v a := rfl
  rw [e, ZMod.val_add_of_lt] <;> rw [g1, g0] <;> omega

theorem zmod3_ne (a b : ZMod 3) (h : a ≠ b) : b = a + 1 ∨ b = a + 2 := by revert a b; decide

/-- The three voices are on three different notes. -/
theorem IsLabelled.injective [NeZero n] {v : Voices n} (hv : IsLabelled v) :
    Function.Injective v := by
  intro a b hab
  by_contra hne
  rcases zmod3_ne a b hne with rfl | rfl
  · exact hv.1 a (by rw [hab, sub_self])
  · have := hv.val_two a
    rw [← hab, sub_self, ZMod.val_zero] at this
    exact hv.gap_ne_zero a (by omega)

theorem IsLabelled.card_image [NeZero n] {v : Voices n} (hv : IsLabelled v) :
    #(univ.image v) = 3 := by
  rw [card_image_of_injective _ hv.injective, card_univ, ZMod.card]


/-! ### Chords whose gaps are all odd, or all even -/

/-- **All gaps odd**, said of the notes alone: from each note, the distances up to the two
others add up to an odd number (on a labelled chord they are `g_j` and `g_j + g_{j+1}`). -/
def AllOdd (s : Finset (ZMod n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → Odd ((y - x).val + (z - x).val)

/-- **All gaps even**, said of the notes alone: all distances between them are even. -/
def AllEven (s : Finset (ZMod n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Even (y - x).val

instance (s : Finset (ZMod n)) : Decidable (AllOdd s) := by unfold AllOdd; infer_instance
instance (s : Finset (ZMod n)) : Decidable (AllEven s) := by unfold AllEven; infer_instance

theorem zmod3_three (a b c : ZMod 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  revert a b c; decide

theorem zmod3_three' (a : ZMod 3) : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧ a - 1 + 1 = a := by
  revert a; decide

theorem pat_eq_one_iff {v : Voices n} : pat v = (fun _ => 1) ↔ ∀ j, Odd (gap v j) := by
  simp only [funext_iff, pat, ZMod.natCast_eq_one_iff_odd]

theorem pat_eq_zero_iff {v : Voices n} : pat v = 0 ↔ ∀ j, Even (gap v j) := by
  simp only [funext_iff, pat, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

theorem IsLabelled.allOdd_iff [NeZero n] {v : Voices n} (hv : IsLabelled v) :
    AllOdd (univ.image v) ↔ pat v = (fun _ => 1) := by
  rw [pat_eq_one_iff]
  simp only [AllOdd, forall_mem_image, mem_univ, forall_const]
  constructor
  · intro H j
    obtain ⟨h1, h2, h3, h4⟩ := zmod3_three' (j - 1)
    have := @H (j - 1) (j - 1 + 1) (j - 1 + 2)
      (hv.injective.ne h1) (hv.injective.ne h2) (hv.injective.ne h3)
    rw [hv.val_two] at this
    change Odd (gap v (j - 1) + _) at this
    rw [sub_add_cancel] at this
    rw [Nat.odd_iff] at this ⊢; omega
  · intro H a b c hab hac hbc
    have hab' : a ≠ b := fun e => hab (by rw [e])
    have hac' : a ≠ c := fun e => hac (by rw [e])
    have hbc' : b ≠ c := fun e => hbc (by rw [e])
    have hodd := H (a + 1)
    rw [Nat.odd_iff] at hodd ⊢
    rcases zmod3_three a b c hab' hac' hbc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hv.val_two]; change (gap v a + _) % 2 = 1; omega
    · rw [hv.val_two]; change (_ + gap v a) % 2 = 1; omega

theorem IsLabelled.allEven_iff [NeZero n] {v : Voices n} (hv : IsLabelled v) :
    AllEven (univ.image v) ↔ pat v = 0 := by
  rw [pat_eq_zero_iff]
  simp only [AllEven, forall_mem_image, mem_univ, forall_const]
  constructor
  · intro H j
    exact @H j (j + 1)
  · intro H a b
    by_cases hab : a = b
    · rw [hab, sub_self, ZMod.val_zero]; exact ⟨0, rfl⟩
    · rcases zmod3_ne a b hab with rfl | rfl
      · exact H a
      · rw [hv.val_two]; exact (H a).add (H (a + 1))

theorem allOdd_translate (s : Finset (ZMod n)) (c : ZMod n) (h : AllOdd s) :
    AllOdd (s.image (· + c)) := by
  simp only [AllOdd, forall_mem_image, add_sub_add_right_eq_sub, ne_eq, add_left_inj] at h ⊢
  exact h

theorem allEven_translate (s : Finset (ZMod n)) (c : ZMod n) (h : AllEven s) :
    AllEven (s.image (· + c)) := by
  simp only [AllEven, forall_mem_image, add_sub_add_right_eq_sub] at h ⊢
  exact h


/-! ### Counting the chords whose gaps are all odd, or all even -/

/-- Voice `0` on `x`, voice `1` on `y`, voice `2` on `z`. -/
def tri (x y z : ZMod n) : Voices n := fun j => if j = 0 then x else if j = 1 then y else z

theorem image_tri (x y z : ZMod n) : univ.image (tri x y z) = {x, y, z} := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  simp [tri, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
    show (2 : ZMod 3) ≠ 1 by decide]

/-- The chord `{0, a, b}` with `0 < a < b` (as numbers in `[0, n)`), labelled from `0`: its gaps
are `a`, `b - a` and `n - b`. -/
theorem tri_spec [NeZero n] {a b : ZMod n} (ha : 0 < a.val) (hab : a.val < b.val) :
    IsLabelled (tri 0 a b) ∧ gap (tri 0 a b) 0 = a.val ∧ gap (tri 0 a b) 1 = b.val - a.val ∧
      gap (tri 0 a b) 2 = n - b.val := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have : NeZero b := ⟨hb⟩
  have hbn := ZMod.val_lt b
  have g0 : gap (tri 0 a b) 0 = a.val := by
    change (a - 0).val = _; rw [sub_zero]
  have g1 : gap (tri 0 a b) 1 = b.val - a.val := by
    change (b - a).val = _; rw [ZMod.val_sub hab.le]
  have g2 : gap (tri 0 a b) 2 = n - b.val := by
    change (0 - b).val = _; rw [zero_sub, ZMod.val_neg_of_ne_zero]
  refine ⟨⟨fun j h => ?_, by omega⟩, g0, g1, g2⟩
  have : gap (tri 0 a b) j = 0 := by unfold gap; rw [h, ZMod.val_zero]
  rcases zmod3_eq j with rfl | rfl | rfl <;> omega

theorem card_tri [NeZero n] {a b : ZMod n} (ha : 0 < a.val) (hab : a.val < b.val) :
    #({0, a, b} : Finset (ZMod n)) = 3 := by
  rw [← image_tri]; exact (tri_spec ha hab).1.card_image

theorem allOdd_tri_iff [NeZero n] {a b : ZMod n} (ha : 0 < a.val) (hab : a.val < b.val) :
    AllOdd ({0, a, b} : Finset (ZMod n)) ↔ Odd a.val ∧ Odd (b.val - a.val) ∧ Odd (n - b.val) := by
  obtain ⟨hl, g0, g1, g2⟩ := tri_spec ha hab
  rw [← image_tri, hl.allOdd_iff, pat_eq_one_iff]
  constructor
  · intro H; exact ⟨g0 ▸ H 0, g1 ▸ H 1, g2 ▸ H 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    rcases zmod3_eq j with rfl | rfl | rfl
    · rwa [g0]
    · rwa [g1]
    · rwa [g2]

theorem allEven_tri_iff [NeZero n] {a b : ZMod n} (ha : 0 < a.val) (hab : a.val < b.val) :
    AllEven ({0, a, b} : Finset (ZMod n)) ↔
      Even a.val ∧ Even (b.val - a.val) ∧ Even (n - b.val) := by
  obtain ⟨hl, g0, g1, g2⟩ := tri_spec ha hab
  rw [← image_tri, hl.allEven_iff, pat_eq_zero_iff]
  constructor
  · intro H; exact ⟨g0 ▸ H 0, g1 ▸ H 1, g2 ▸ H 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    rcases zmod3_eq j with rfl | rfl | rfl
    · rwa [g0]
    · rwa [g1]
    · rwa [g2]

/-- A three-note chord through `0` is `{0, a, b}` with `0 < a < b`. -/
theorem exists_tri_of_mem [NeZero n] {s : Finset (ZMod n)} (hs : #s = 3) (h0 : (0 : ZMod n) ∈ s) :
    ∃ a b : ZMod n, 0 < a.val ∧ a.val < b.val ∧ s = {0, a, b} := by
  have h2 : #(s.erase 0) = 2 := by rw [card_erase_of_mem h0, hs]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h2
  have ha : a ≠ 0 := (mem_erase.1 (he ▸ mem_insert_self a {b})).1
  have hb : b ≠ 0 := (mem_erase.1 (he ▸ mem_insert_of_mem (mem_singleton_self b))).1
  have hs' : s = {0, a, b} := by rw [← insert_erase h0, he]
  have hv : a.val ≠ b.val := fun e => hab (ZMod.val_injective n e)
  rcases Nat.lt_or_gt_of_ne hv with h | h
  · exact ⟨a, b, ZMod.val_pos.2 ha, h, hs'⟩
  · exact ⟨b, a, ZMod.val_pos.2 hb, h, by rw [hs', pair_comm]⟩

theorem sum_range_eq_card_sigma (M : ℕ) :
    ∑ q ∈ range M, q = #((range M).sigma fun q => range q) := by
  rw [card_sigma]; simp

/-- **The odd chords through `0`** on `2m + 1` notes: `{0, 2p + 1, 2q}` with `p < q ≤ m`. -/
theorem card_allOdd_zero [NeZero n] (m : ℕ) (hn : n = 2 * m + 1) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllOdd s ∧ 0 ∈ s} = ∑ q ∈ range (m + 1), q := by
  rw [sum_range_eq_card_sigma]
  symm
  have hv : ∀ k < n, ((k : ℕ) : ZMod n).val = k := fun k hk => ZMod.val_cast_of_lt hk
  refine card_bij (fun x _ => ({0, ((2 * x.2 + 1 : ℕ) : ZMod n), ((2 * x.1 : ℕ) : ZMod n)} :
    Finset (ZMod n))) ?_ ?_ ?_
  · rintro ⟨q, p⟩ hx
    simp only [mem_sigma, mem_range] at hx
    have hA := hv (2 * p + 1) (by omega)
    have hB := hv (2 * q) (by omega)
    have ha : 0 < ((2 * p + 1 : ℕ) : ZMod n).val := by rw [hA]; omega
    have hab : ((2 * p + 1 : ℕ) : ZMod n).val < ((2 * q : ℕ) : ZMod n).val := by
      rw [hA, hB]; omega
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_tri ha hab⟩,
      (allOdd_tri_iff ha hab).2 ?_, mem_insert_self _ _⟩
    rw [hA, hB, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]; omega
  · rintro ⟨q, p⟩ hx ⟨q', p'⟩ hx' he
    simp only [mem_sigma, mem_range] at hx hx'
    have hA := hv (2 * p + 1) (by omega)
    have hB := hv (2 * q) (by omega)
    have hA' := hv (2 * p' + 1) (by omega)
    have hB' := hv (2 * q') (by omega)
    have mA : ((2 * p + 1 : ℕ) : ZMod n) ∈ ({0, ((2 * p' + 1 : ℕ) : ZMod n),
        ((2 * q' : ℕ) : ZMod n)} : Finset (ZMod n)) := by
      rw [← he]; simp
    have mB : ((2 * q : ℕ) : ZMod n) ∈ ({0, ((2 * p' + 1 : ℕ) : ZMod n),
        ((2 * q' : ℕ) : ZMod n)} : Finset (ZMod n)) := by
      rw [← he]; simp
    simp only [mem_insert, mem_singleton] at mA mB
    have e1 : p = p' := by
      rcases mA with h | h | h <;> have := congrArg ZMod.val h <;>
        simp only [hA, hA', hB', ZMod.val_zero] at this <;> omega
    have e2 : q = q' := by
      rcases mB with h | h | h <;> have := congrArg ZMod.val h <;>
        simp only [hB, hA', hB', ZMod.val_zero] at this <;> omega
    subst e1 e2; rfl
  · intro s hs
    obtain ⟨hs3, hodd, h0⟩ := mem_filter.1 hs
    obtain ⟨a, b, ha, hab, rfl⟩ := exists_tri_of_mem (mem_powersetCard.1 hs3).2 h0
    obtain ⟨h1, h2, h3⟩ := (allOdd_tri_iff ha hab).1 hodd
    rw [Nat.odd_iff] at h1 h2 h3
    have hbn := ZMod.val_lt b
    refine ⟨⟨b.val / 2, (a.val - 1) / 2⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]; omega
    · simp only
      rw [show 2 * ((a.val - 1) / 2) + 1 = a.val by omega, show 2 * (b.val / 2) = b.val by omega,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- **The even chords through `0`** on `2m` notes: `{0, 2p + 2, 2q + 2}` with `p < q < m - 1`. -/
theorem card_allEven_zero [NeZero n] (m : ℕ) (hn : n = 2 * m) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllEven s ∧ 0 ∈ s} =
      ∑ q ∈ range (m - 1), q := by
  rw [sum_range_eq_card_sigma]
  symm
  have hv : ∀ k < n, ((k : ℕ) : ZMod n).val = k := fun k hk => ZMod.val_cast_of_lt hk
  refine card_bij (fun x _ => ({0, ((2 * x.2 + 2 : ℕ) : ZMod n), ((2 * x.1 + 2 : ℕ) : ZMod n)} :
    Finset (ZMod n))) ?_ ?_ ?_
  · rintro ⟨q, p⟩ hx
    simp only [mem_sigma, mem_range] at hx
    have hA := hv (2 * p + 2) (by omega)
    have hB := hv (2 * q + 2) (by omega)
    have ha : 0 < ((2 * p + 2 : ℕ) : ZMod n).val := by rw [hA]; omega
    have hab : ((2 * p + 2 : ℕ) : ZMod n).val < ((2 * q + 2 : ℕ) : ZMod n).val := by
      rw [hA, hB]; omega
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_tri ha hab⟩,
      (allEven_tri_iff ha hab).2 ?_, mem_insert_self _ _⟩
    rw [hA, hB, Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega
  · rintro ⟨q, p⟩ hx ⟨q', p'⟩ hx' he
    simp only [mem_sigma, mem_range] at hx hx'
    have hA := hv (2 * p + 2) (by omega)
    have hB := hv (2 * q + 2) (by omega)
    have hA' := hv (2 * p' + 2) (by omega)
    have hB' := hv (2 * q' + 2) (by omega)
    have mA : ((2 * p + 2 : ℕ) : ZMod n) ∈ ({0, ((2 * p' + 2 : ℕ) : ZMod n),
        ((2 * q' + 2 : ℕ) : ZMod n)} : Finset (ZMod n)) := by
      rw [← he]; simp
    have mB : ((2 * q + 2 : ℕ) : ZMod n) ∈ ({0, ((2 * p' + 2 : ℕ) : ZMod n),
        ((2 * q' + 2 : ℕ) : ZMod n)} : Finset (ZMod n)) := by
      rw [← he]; simp
    simp only [mem_insert, mem_singleton] at mA mB
    have hpq : p = p' ∧ q = q' := by
      rcases mA with h | h | h <;> rcases mB with h' | h' | h' <;>
      · have e := congrArg ZMod.val h
        have e' := congrArg ZMod.val h'
        simp only [hA, hB, hA', hB', ZMod.val_zero] at e e'
        omega
    obtain ⟨rfl, rfl⟩ := hpq; rfl
  · intro s hs
    obtain ⟨hs3, hev, h0⟩ := mem_filter.1 hs
    obtain ⟨a, b, ha, hab, rfl⟩ := exists_tri_of_mem (mem_powersetCard.1 hs3).2 h0
    obtain ⟨h1, h2, h3⟩ := (allEven_tri_iff ha hab).1 hev
    rw [Nat.even_iff] at h1 h2 h3
    have hbn := ZMod.val_lt b
    refine ⟨⟨b.val / 2 - 1, a.val / 2 - 1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]; omega
    · simp only
      rw [show 2 * (a.val / 2 - 1) + 2 = a.val by omega, show 2 * (b.val / 2 - 1) + 2 = b.val by omega,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- **Each note is in as many chords of a translation-invariant kind as `0` is**, so these chords,
three notes each, number `n / 3` times those through `0`. -/
theorem card_filter_mul_three [NeZero n] (Q : Finset (ZMod n) → Prop) [DecidablePred Q]
    (hQ : ∀ s c, Q s → Q (s.image (· + c))) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s} * 3 =
      n * #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s ∧ 0 ∈ s} := by
  have hc : ∀ (s : Finset (ZMod n)) (c : ZMod n), #(s.image (· + c)) = #s :=
    fun s c => card_image_of_injective _ (add_left_injective c)
  have key : ∀ a : ZMod n, #{b ∈ {s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s} | a ∈ b} =
      #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s ∧ 0 ∈ s} := by
    intro a
    rw [filter_filter]
    refine card_nbij' (fun s => s.image (· + -a)) (fun s => s.image (· + a)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [coe_filter, mem_powersetCard] at hs ⊢
      refine ⟨⟨subset_univ _, by rw [hc]; exact hs.1.2⟩, hQ _ _ hs.2.1, ?_⟩
      exact mem_image.2 ⟨a, hs.2.2, add_neg_cancel a⟩
    · intro s hs
      simp only [coe_filter, mem_powersetCard] at hs ⊢
      refine ⟨⟨subset_univ _, by rw [hc]; exact hs.1.2⟩, hQ _ _ hs.2.1, ?_⟩
      exact mem_image.2 ⟨0, hs.2.2, zero_add a⟩
    · intro s _
      simp only [image_image, Function.comp_def, neg_add_cancel_right, image_id']
    · intro s _
      simp only [image_image, Function.comp_def, add_neg_cancel_right, image_id']
  have hsum := sum_card (B := {s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s}) key
  rw [ZMod.card, sum_const_nat (fun s hs => (mem_powersetCard.1 (mem_filter.1 hs).1).2)] at hsum
  exact hsum

/-! ### Counting the steps of one residue -/

theorem card_range_mod_three (r : ℕ) (hr : r < 3) :
    ∀ T, #{t ∈ range T | t % 3 = r} = (T + 2 - r) / 3 := by
  intro T
  induction T with
  | zero => simp; omega
  | succ T ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

/-! ### Round-robin tours -/

/-- **A round-robin tour of three voices** on `n` notes: `C(n, 3)` labelled chords, one after the
other; step `t` moves voice `d * t` (so `d = 1` moves the voices in the order `0, 1, 2, 0, …` and
`d = -1` in the reverse order); the chords, as sets of notes, are pairwise distinct, so each of the
`C(n, 3)` chords is played exactly once. -/
structure IsRoundRobinTour (n : ℕ) (d : ZMod 3) (tour : ℕ → Voices n) : Prop where
  labelled : ∀ t < n.choose 3, IsLabelled (tour t)
  moves : ∀ t, t + 1 < n.choose 3 → MovesVoice (d * t) (tour t) (tour (t + 1))
  distinct : ∀ s < n.choose 3, ∀ t < n.choose 3,
    univ.image (tour s) = univ.image (tour t) → s = t

section Tour

variable [NeZero n] {d : ZMod 3} {tour : ℕ → Voices n} (h : IsRoundRobinTour n d tour)
include h

theorem IsRoundRobinTour.pat_succ {t : ℕ} (ht : t + 1 < n.choose 3) :
    pat (tour (t + 1)) = pat (tour t) + flip (d * t) :=
  pat_move (h.labelled t (by omega)) (h.labelled (t + 1) ht) (h.moves t ht)

/-- After a full round every gap has changed parity twice. -/
theorem IsRoundRobinTour.pat_add_three (hd : d ≠ 0) {t : ℕ} (ht : t + 3 < n.choose 3) :
    pat (tour (t + 3)) = pat (tour t) := by
  rw [h.pat_succ (by omega), h.pat_succ (by omega), h.pat_succ (by omega)]
  push_cast
  rw [show d * (↑t + 1) = d * ↑t + d by ring, show d * (↑t + 2) = d * ↑t + d + d by ring,
    add_assoc, add_assoc, ← add_assoc (flip (d * ↑t)), flip_round _ _ hd, add_zero]

/-- **The parities of the gaps at step `t` depend only on `t mod 3`.** -/
theorem IsRoundRobinTour.pat_mod (hd : d ≠ 0) :
    ∀ t < n.choose 3, pat (tour t) = pat (tour (t % 3)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
      rw [h.pat_add_three hd ht, ih s (by omega) (by omega), Nat.add_mod_right]

/-- **The three patterns of a round are distinct.** -/
theorem IsRoundRobinTour.pat_inj (hd : d ≠ 0) (hT : 3 ≤ n.choose 3) {r r' : ℕ} (hr : r < 3)
    (hr' : r' < 3) (he : pat (tour r) = pat (tour r')) : r = r' := by
  have h1 := h.pat_succ (t := 0) (by omega)
  have h2 := h.pat_succ (t := 1) (by omega)
  simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, zero_add] at h1 h2
  rw [h1] at h2
  obtain ⟨f1, f2, f3⟩ := flip_ne d hd
  interval_cases r <;> interval_cases r' <;> first
    | rfl
    | (exfalso; simp only [h1, h2] at he
       first
        | exact f1 (by simpa using he.symm)
        | exact f3 (by rw [add_assoc] at he; simpa using he.symm)
        | exact f2 (by simpa using he.symm))

/-- **A chord property seen by one pattern is met at one residue of the steps.** Let `Q` be a
property of chords that, on labelled chords, says exactly that the parities of the gaps are `P`.
In a round-robin tour the chords with `Q` are then the chords played at the steps `t ≡ r (mod 3)`
for one `r`, so there are as many of them as such steps (or none at all). -/
theorem IsRoundRobinTour.card_filter (hd : d ≠ 0) (hT : 3 ≤ n.choose 3)
    (Q : Finset (ZMod n) → Prop) [DecidablePred Q] (P : ZMod 3 → ZMod 2)
    (hQ : ∀ v : Voices n, IsLabelled v → (Q (univ.image v) ↔ pat v = P)) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s} = 0 ∨
      ∃ r < 3, #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | Q s} =
        #{t ∈ range (n.choose 3) | t % 3 = r} := by
  set T := n.choose 3
  have hmem : ∀ t < T, univ.image (tour t) ∈ powersetCard 3 (univ : Finset (ZMod n)) :=
    fun t ht => mem_powersetCard.2 ⟨subset_univ _, (h.labelled t ht).card_image⟩
  -- every chord is played
  have hsurj : ∀ s ∈ powersetCard 3 (univ : Finset (ZMod n)), ∃ t < T, univ.image (tour t) = s := by
    have hsub : (range T).image (fun t => univ.image (tour t)) ⊆ powersetCard 3 univ := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      exact hmem t (mem_range.1 ht)
    have hcard : #((range T).image (fun t => univ.image (tour t))) = T := by
      rw [card_image_of_injOn, card_range]
      intro a ha b hb hab
      exact h.distinct a (mem_range.1 ha) b (mem_range.1 hb) hab
    have heq := eq_of_subset_of_card_le hsub (by
      rw [hcard, card_powersetCard, card_univ, ZMod.card])
    intro s hs
    rw [← heq] at hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    exact ⟨t, mem_range.1 ht, rfl⟩
  rcases (filter Q (powersetCard 3 (univ : Finset (ZMod n)))).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · left; rw [he, card_empty]
  right
  obtain ⟨hs3, hQs⟩ := mem_filter.1 hs
  obtain ⟨t0, ht0, rfl⟩ := hsurj _ hs3
  have hP : pat (tour t0) = P := (hQ _ (h.labelled t0 ht0)).1 hQs
  refine ⟨t0 % 3, Nat.mod_lt _ (by norm_num), ?_⟩
  symm
  refine card_bij (fun t _ => univ.image (tour t)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hr⟩ := mem_filter.1 ht
    have ht := mem_range.1 ht
    refine mem_filter.2 ⟨hmem t ht, (hQ _ (h.labelled t ht)).2 ?_⟩
    rw [h.pat_mod hd t ht, hr, ← h.pat_mod hd t0 ht0, hP]
  · intro a ha b hb hab
    exact h.distinct a (mem_range.1 (mem_filter.1 ha).1) b (mem_range.1 (mem_filter.1 hb).1) hab
  · intro s hs
    obtain ⟨hs3, hQs⟩ := mem_filter.1 hs
    obtain ⟨t, ht, rfl⟩ := hsurj _ hs3
    refine ⟨t, mem_filter.2 ⟨mem_range.2 ht, ?_⟩, rfl⟩
    have h1 := (hQ _ (h.labelled t ht)).1 hQs
    rw [h.pat_mod hd t ht, ← hP, h.pat_mod hd t0 ht0] at h1
    exact h.pat_inj hd hT (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h1

end Tour

/-! ### No round-robin tour of three voices, except perhaps on eleven notes -/

theorem choose_three_mul_six (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial, Nat.factorial, Nat.succ_eq_add_one] at this
  rw [show n - 0 = n by omega] at this
  linarith

/-- **The chords with all three gaps odd** on `2m + 1` notes: `6 · #S = n (m + 1) m`. -/
theorem card_allOdd [NeZero n] (m : ℕ) (hn : n = 2 * m + 1) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllOdd s} * 6 = n * ((m + 1) * m) := by
  have h1 := card_filter_mul_three (n := n) AllOdd allOdd_translate
  rw [card_allOdd_zero m hn] at h1
  have h2 := sum_range_id_mul_two (m + 1)
  rw [Nat.add_sub_cancel] at h2
  rw [← h2, show #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllOdd s} * 6 =
    (#{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllOdd s} * 3) * 2 by ring, h1]
  ring

/-- **The chords with all three gaps even** (all notes of one parity) on `2m` notes:
`6 · #S = n (m - 1)(m - 2)`, that is `#S = 2 C(m, 3)`. -/
theorem card_allEven [NeZero n] (m : ℕ) (hn : n = 2 * m) :
    #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllEven s} * 6 = n * ((m - 1) * (m - 2)) := by
  have h1 := card_filter_mul_three (n := n) AllEven allEven_translate
  rw [card_allEven_zero m hn] at h1
  have h2 := sum_range_id_mul_two (m - 1)
  rw [show m - 1 - 1 = m - 2 by omega] at h2
  rw [← h2, show #{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllEven s} * 6 =
    (#{s ∈ powersetCard 3 (univ : Finset (ZMod n)) | AllEven s} * 3) * 2 by ring, h1]
  ring

theorem arith_even (n m S T : ℕ) (hn : n = 2 * m) (h5 : 5 ≤ n)
    (hc : S * 6 = n * ((m - 1) * (m - 2))) (hT6 : T * 6 = n * (n - 1) * (n - 2))
    (hS : S = 0 ∨ ∃ r < 3, S = (T + 2 - r) / 3) : False := by
  subst hn
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at hc
  rw [show 2 * (j + 3) - 1 = 2 * j + 5 by omega, show 2 * (j + 3) - 2 = 2 * j + 4 by omega] at hT6
  rcases hS with rfl | ⟨r, hr, rfl⟩
  · have : 0 < 2 * (j + 3) * ((j + 2) * (j + 1)) := by positivity
    omega
  · have hle : T ≤ 3 * ((T + 2 - r) / 3) + 2 := by omega
    generalize (T + 2 - r) / 3 = S at hc hle
    nlinarith [Nat.zero_le (j * j * j), Nat.zero_le (j * j)]

theorem arith_odd (n m S T : ℕ) (hn : n = 2 * m + 1) (h5 : 5 ≤ n) (h11 : n ≠ 11)
    (hc : S * 6 = n * ((m + 1) * m)) (hT6 : T * 6 = n * (n - 1) * (n - 2))
    (hS : S = 0 ∨ ∃ r < 3, S = (T + 2 - r) / 3) : False := by
  subst hn
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega] at hT6
  rcases hS with rfl | ⟨r, hr, rfl⟩
  · have : 0 < (2 * m + 1) * ((m + 1) * m) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  · have hle : T ≤ 3 * ((T + 2 - r) / 3) + 2 := by omega
    have hge : 3 * ((T + 2 - r) / 3) ≤ T + 2 := by omega
    generalize (T + 2 - r) / 3 = S at hc hle hge
    rcases Nat.lt_or_ge m 7 with hm7 | hm7
    · interval_cases m <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 7 := ⟨m - 7, by omega⟩
      rw [show 2 * (j + 7) - 1 = 2 * j + 13 by omega] at hT6
      nlinarith [Nat.zero_le (j * j * j), Nat.zero_le (j * j)]

/-- **No round-robin tour of three voices on any note clock of `n ≥ 5` notes but `11`**, in either
order of the voices (`d = 1` or `d = -1`). The chords with all gaps odd (odd `n`) or all even
(even `n`) would have to be exactly the chords at the steps of one residue mod 3
(`IsRoundRobinTour.card_filter`); there are `n (n² - 1) / 24`, resp. `2 C(n/2, 3)`, of them, and
`C(n, 3) / 3` steps of a residue up to rounding: the two agree only for `n = 11`. -/
theorem no_roundRobin_three (n : ℕ) (h5 : 5 ≤ n) (h11 : n ≠ 11) (d : ZMod 3) (hd : d ≠ 0) :
    ¬ ∃ tour : ℕ → Voices n, IsRoundRobinTour n d tour := by
  rintro ⟨tour, h⟩
  have : NeZero n := ⟨by omega⟩
  have hT6 := choose_three_mul_six n
  have hT : 3 ≤ n.choose 3 := by
    have := Nat.choose_le_choose 3 h5
    have : Nat.choose 5 3 = 10 := by decide
    omega
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · -- even note clock: the chords with all gaps even
    have hS := h.card_filter hd hT AllEven 0 (fun v hv => hv.allEven_iff)
    refine arith_even n m _ _ hm h5 (card_allEven m hm) hT6
      (hS.imp id fun ⟨r, hr, e⟩ => ⟨r, hr, ?_⟩)
    rw [e, card_range_mod_three r hr]
  · -- odd note clock: the chords with all gaps odd
    have hS := h.card_filter hd hT AllOdd (fun _ => 1) (fun v hv => hv.allOdd_iff)
    refine arith_odd n m _ _ hm h5 h11 (card_allOdd m hm) hT6
      (hS.imp id fun ⟨r, hr, e⟩ => ⟨r, hr, ?_⟩)
    rw [e, card_range_mod_three r hr]

end VoiceTurns
