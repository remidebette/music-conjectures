module

public import MusicConjectures.VoiceLeading.VoiceToursInduction

/-!
# The four-note chords on an odd note clock, and Enns's two theorems

**`hasClosedTour_four_add_two`**: if the four-note chords on `m` notes (`m` odd, `m ≥ 9`) have a
closed tour, so do the four-note chords on `m + 2` notes. With the nine-note case
(`VoiceToursSmall`) this gives every odd note clock from 9 notes on, the base the induction of
`VoiceToursInduction` was missing, and so **`ennsClosedTours`** and **`ennsTours`**: Enns's
Theorems 1 and 2 in full.

The step of `VoiceToursSquare` widens the top note of `m` notes into a window of three. The
chords with at most one window note come from a closed tour of the four-note chords on `m` notes,
lifted; the others are the complements of the cells of the `(m - 2)`-note chords, that is, of the
dyads (two-note chords) on `m` notes. The dyads have no closed tour from 7 notes on
(`not_hasClosedTour_two`), so they are taken in blocks instead (Enns, Lemma 6 pp. 158–160): on
`m = 2M + 1` notes, block `j` holds the dyads whose two notes lie `2j + 1` or `2j + 2` steps
apart round the note clock, played as a closed tour that moves the two voices down in turn
(`block`); when `M` is odd the last block holds the dyads `M` steps apart only, half as long.
Each block is lifted on its own, and the lifted blocks are joined one to the next by a square:
the fifth and sixth dyads of block `j`, `{m - 3, m - 4 - 2j}` and `{m - 3, m - 5 - 2j}`, lie a move
away from the fifth dyad of block `j + 1`, and their columns are crossed whole in the lifts
(`TourLift.lift_two_cols`). The first block holds `{m - 4, m - 3}`, the complement of the chord
`z` where `hasClosedTour_add_two_of_path` joins the lifted four-note tour.

Enns joins every block to the lifted four-note tour, which needs the shape of that tour carried
through his induction ("Property C"); joining the blocks to each other, so that only the first
one meets the four-note tour, at the place the step of `VoiceToursSquare` already uses, is ours.
-/

@[expose] public section

namespace VoiceTours

/-! ### Two whole columns side by side -/

namespace TourLift

open List

variable {α : Type*}

/-- **Open a closed chain at a column and keep the next one**: a closed chain that crosses the
columns `f` and then `g` whole reads, from row `2` of `f` to its row `1`, with rows `2` and `1` of
`g` side by side. -/
theorem open_two {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {C Q₁ Q₂ : List α}
    (hC : CChain R C) {f g : Fin 3 → α} {e : Fin 3} (he : e ≠ 1)
    (hCeq : C = Q₁ ++ f e :: f 1 :: f (flip e) :: g (flip e) :: g 1 :: g e :: Q₂) :
    ∃ X Y, IsChain R (f 2 :: X ++ g 2 :: g 1 :: Y ++ [f 1]) ∧
      (f 2 :: X ++ g 2 :: g 1 :: Y ++ [f 1]) ~ C := by
  have key : ∀ e : Fin 3, e ≠ 1 → e = 0 ∨ e = 2 := by decide
  rcases key e he with rfl | rfl
  · have h' : C = (Q₁ ++ [f 0]) ++ f 1 :: f 2 :: (g 2 :: g 1 :: g 0 :: Q₂) := by
      rw [hCeq]; simp [flip]
    rw [h'] at hC ⊢
    refine ⟨[], g 0 :: Q₂ ++ (Q₁ ++ [f 0]), ?_, ?_⟩
    · simpa using hC.open
    · simpa using (perm_open (l₁ := Q₁ ++ [f 0]) (l₂ := g 2 :: g 1 :: g 0 :: Q₂) (u := f 1)
        (v := f 2))
  · have h' : C = Q₁ ++ f 2 :: f 1 :: (f 0 :: g 0 :: g 1 :: g 2 :: Q₂) := by
      rw [hCeq]; simp [flip]
    rw [h'] at hC ⊢
    refine ⟨Q₁.reverse ++ Q₂.reverse, [g 0, f 0], ?_, ?_⟩
    · simpa using hC.open' hR
    · have h1 : (f 2 :: (Q₁.reverse ++ Q₂.reverse) ++ g 2 :: g 1 :: [g 0, f 0] ++ [f 1]) ~
          (f 2 :: Q₁.reverse ++ (f 0 :: g 0 :: g 1 :: g 2 :: Q₂).reverse ++ [f 1]) :=
        Perm.of_eq (by simp)
      refine h1.trans ?_
      have h2 : (f 2 :: Q₁.reverse ++ (f 0 :: g 0 :: g 1 :: g 2 :: Q₂).reverse ++ [f 1]) ~
          (f 2 :: Q₁ ++ (f 0 :: g 0 :: g 1 :: g 2 :: Q₂) ++ [f 1]) :=
        (((reverse_perm Q₁).cons _).append (reverse_perm _)).append_right _
      refine h2.trans ?_
      have h3 : (f 2 :: Q₁ ++ (f 0 :: g 0 :: g 1 :: g 2 :: Q₂) ++ [f 1]) ~
          (f 1 :: f 2 :: (Q₁ ++ (f 0 :: g 0 :: g 1 :: g 2 :: Q₂))) := by
        simpa using perm_append_comm (l₁ := f 2 :: (Q₁ ++ f 0 :: g 0 :: g 1 :: g 2 :: Q₂))
          (l₂ := [f 1])
      refine h3.trans ((Perm.swap (f 2) (f 1) _).trans ?_)
      exact (perm_middle.trans (perm_middle.cons _)).symm

/-- **Splice a path into a chain** between two neighbours `b, c` related to its ends. -/
theorem isChain_splice {R : α → α → Prop} {a b c d u v : α} {X Y P : List α}
    (h : IsChain R (a :: X ++ b :: c :: Y ++ [d])) (hP : IsChain R (u :: P ++ [v]))
    (hbu : R b u) (hvc : R v c) :
    IsChain R (a :: X ++ b :: u :: P ++ v :: c :: Y ++ [d]) := by
  have h' : IsChain R ((a :: X) ++ b :: c :: (Y ++ [d])) := by simpa using h
  rw [isChain_append_cons_cons] at h'
  have hP' : IsChain R ((u :: P) ++ [v]) := by simpa using hP
  have : IsChain R ((a :: X) ++ b :: u :: (P ++ v :: c :: (Y ++ [d]))) := by
    rw [isChain_append_cons_cons]
    refine ⟨h'.1, hbu, ?_⟩
    have : IsChain R ((u :: P) ++ v :: c :: (Y ++ [d])) := by
      rw [isChain_append_cons_cons]
      exact ⟨hP', hvc, h'.2.2⟩
    simpa using this
  simpa using this

theorem perm_splice {a b c d u v : α} {X Y P : List α} :
    (a :: X ++ b :: u :: P ++ v :: c :: Y ++ [d]) ~
      (a :: X ++ b :: c :: Y ++ [d]) ++ (u :: P ++ [v]) := by
  have e1 : (a :: X ++ b :: u :: P ++ v :: c :: Y ++ [d]) =
      (a :: X ++ [b]) ++ ((u :: P ++ [v]) ++ (c :: Y ++ [d])) := by simp
  have e2 : (a :: X ++ b :: c :: Y ++ [d]) ++ (u :: P ++ [v]) =
      (a :: X ++ [b]) ++ ((c :: Y ++ [d]) ++ (u :: P ++ [v])) := by simp
  rw [e1, e2]
  exact perm_append_comm.append_left _

variable {S V : Type*} (blown : S → Bool) (cell : S → Fin 3 → V) (single : S → V)
  (side : S → S → Fin 3)

/-- Two columns three places or more into a run are crossed whole, one after the other. -/
theorem grid_two_cols {z w x y : S} {T : List S} {e : Fin 3} (he : e ≠ 1) (f : Fin 3) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ grid cell (z :: w :: x :: y :: T) e f =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: cell y (flip e') :: cell y 1 ::
        cell y e' :: Q₂ := by
  simp only [grid]
  have hA : ∃ Q₁ Q₂ e', e' ≠ 1 ∧ cols cell (z :: w :: x :: y :: T) e =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: cell y (flip e') :: cell y 1 ::
        cell y e' :: Q₂ :=
    ⟨[cell z e, cell z 1, cell z (flip e), cell w (flip e), cell w 1, cell w e],
      cols cell T e, e, he, by simp [cols, flip_flip]⟩
  have hB : ∃ Q₁ Q₂ e', e' ≠ 1 ∧ cell z e :: cell w e :: cell w 1 :: cell z 1 ::
      cell z (flip e) :: cell w (flip e) :: cols cell (x :: y :: T) (flip e) =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: cell y (flip e') :: cell y 1 ::
        cell y e' :: Q₂ :=
    ⟨[cell z e, cell w e, cell w 1, cell z 1, cell z (flip e), cell w (flip e)],
      cols cell T (flip e), flip e, flip_ne_one he, by simp [cols, flip_flip]⟩
  split_ifs
  · exact hA
  · exact hB
  · exact hA
  · exact hB

theorem six_mid {a b : V} {L R : List V} {x y : Fin 3 → V}
    (h : ∃ Q₁ Q₂ e', e' ≠ 1 ∧
      L = Q₁ ++ x e' :: x 1 :: x (flip e') :: y (flip e') :: y 1 :: y e' :: Q₂) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧
      a :: b :: (L ++ R) = Q₁ ++ x e' :: x 1 :: x (flip e') :: y (flip e') :: y 1 :: y e' :: Q₂ := by
  obtain ⟨Q₁, Q₂, e', he', rfl⟩ := h
  exact ⟨a :: b :: Q₁, Q₂ ++ R, e', he', by simp⟩

/-- **Two whole columns side by side**: a closed tour that starts with two chords not blown up,
then four blown up, crosses the columns of the fifth and sixth whole, one after the other. -/
theorem lift_two_cols (hs : ∀ x y, side x y ≠ 1) {p q z w x y : S} (hq : blown q = false)
    (hz : blown z = true) (hw : blown w = true) (hx : blown x = true) (hy : blown y = true)
    (B : List S) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ lift blown cell single side (p :: q :: z :: w :: x :: y :: B) =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: cell y (flip e') :: cell y 1 ::
        cell y e' :: Q₂ := by
  simp only [lift]
  rw [liftAux_cons_of_false _ _ _ _ hq, liftAux_cons_of_true _ _ _ _ hz]
  have ht : (w :: x :: y :: B).takeWhile blown = w :: x :: y :: B.takeWhile blown := by
    simp [hw, hx, hy]
  rw [ht]
  exact six_mid (grid_two_cols cell (hs z q) _)

end TourLift

/-! ### The dyads in blocks -/

namespace Four

open Finset SimpleGraph Window TourLift

variable {m : ℕ}

/-- The first voice at step `s` of a block: `m - 1 - s`. -/
def lo (m s : ℕ) : ZMod m := ((m - 1 - s : ℕ) : ZMod m)

/-- The second voice at step `(s, p)` of block `j`: `-2 - s - 2j - p`. -/
def hi (m j s p : ℕ) : ZMod m := ((2 * m - 2 - s - 2 * j - p : ℕ) : ZMod m)

/-- **The dyad at step `2s + p` of block `j`**, `{-1 - s, -2 - s - 2j - p}`: its notes lie
`2j + 1 + p` steps apart (`d` is never used). -/
def dy (d : Chord m 2) (j s p : ℕ) : Chord m 2 := pairOf d (lo m s) (hi m j s p)

/-- The length of block `j` on `2M + 1` notes: two dyads per note, or one for the last block
when `M` is odd. -/
def len (m M j : ℕ) : ℕ := if 2 * j + 2 ≤ M then 2 * m else m

/-- **Block `j`**: the dyads whose notes lie `2j + 1` or `2j + 2` steps apart, the two voices
moving down in turn. -/
def block (d : Chord m 2) (M j : ℕ) : List (Chord m 2) :=
  (List.range (len m M j)).map fun t => dy d j (t / 2) (t % 2)

/-- Block `j` as the complements, chords of `m - 2` notes. -/
def cb [NeZero m] (d : Chord m 2) (hK : 2 + (m - 2) = m) (M j : ℕ) : List (Chord m (m - 2)) :=
  (block d M j).map fun c => co c hK

theorem lt_len_iff {M j t : ℕ} : t < len m M j ↔
    (2 * j + 2 ≤ M ∧ t < 2 * m) ∨ (M < 2 * j + 2 ∧ t < m) := by
  unfold len; split_ifs <;> omega

theorem cast_succ' {a b : ℕ} (h : a = b + 1) : (a : ZMod m) = (b : ZMod m) + 1 := by
  subst h; push_cast; ring

theorem add_one_ne (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x := fun h =>
  natCast_ne_zero (n := m) (c := 1) Nat.one_pos (by omega) (by push_cast; linear_combination h)

variable {M : ℕ} (hmM : m = 2 * M + 1) (hM : 4 ≤ M) (d : Chord m 2)
include hmM hM

theorem lo_ne_hi {j s p : ℕ} (hs : s + 1 ≤ m) (hjp : 2 * j + p ≤ M) : lo m s ≠ hi m j s p :=
  natCast_ne (by omega) (by omega) (by omega)

theorem top_mem_dy {j p : ℕ} (hjp : 2 * j + p ≤ M) : top m ∈ (dy d j 0 p).1 := by
  rw [dy, pairOf_val d (lo_ne_hi hmM hM (by omega) hjp)]
  simp [lo, top]

theorem top_not_mem_dy {j s p : ℕ} (hs : 1 ≤ s) (hjp : 2 * j + p ≤ M) (h : s + 2 * j + p + 2 ≤ m) :
    top m ∉ (dy d j s p).1 := by
  rw [dy, pairOf_val d (lo_ne_hi hmM hM (by omega) hjp)]
  simp only [mem_insert, mem_singleton, lo, hi, top, not_or]
  constructor <;> intro h' <;> have := natCast_eq_cases h' (by omega) (by omega) <;> omega

/-- Step `(s, 0)` to `(s, 1)`: the second voice down. -/
theorem adj_step₀ {j s : ℕ} (hs : s + 1 ≤ m) (hj : 2 * j + 1 ≤ M) :
    (voiceGraph m 2).Adj (dy d j s 0) (dy d j s 1) := by
  have e : hi m j s 0 = hi m j s 1 + 1 := cast_succ' (by omega)
  have := adj_pairOf_right d (x := lo m s) (y := hi m j s 1) (lo_ne_hi hmM hM hs hj)
    (by rw [← e]; exact lo_ne_hi hmM hM hs (by omega)) (add_one_ne (by omega) _)
  rw [← e] at this
  exact this.symm

/-- Step `(s, 1)` to `(s + 1, 0)`: the first voice down. -/
theorem adj_step₁ {j s : ℕ} (hs : s + 2 ≤ m) (hj : 2 * j + 1 ≤ M) :
    (voiceGraph m 2).Adj (dy d j s 1) (dy d j (s + 1) 0) := by
  have e : lo m s = lo m (s + 1) + 1 := cast_succ' (by omega)
  have e' : hi m j (s + 1) 0 = hi m j s 1 := by unfold hi; congr 1; omega
  have := adj_pairOf_left d (x := lo m (s + 1)) (y := hi m j (s + 1) 0)
    (lo_ne_hi hmM hM (by omega) (by omega))
    (by rw [← e, e']; exact lo_ne_hi hmM hM (by omega) hj) (add_one_ne (by omega) _)
  rw [← e, e'] at this
  rw [dy, dy, e']
  exact this.symm

/-- The end of a whole block, back to its start: the first voice from `0` down to `m - 1`. -/
theorem adj_close {j : ℕ} (hj : 2 * j + 2 ≤ M) :
    (voiceGraph m 2).Adj (dy d j (m - 1) 1) (dy d j 0 0) := by
  have e : lo m (m - 1) = lo m 0 + 1 := by
    unfold lo
    rw [show m - 1 - (m - 1) = 0 by omega, Nat.cast_zero, Nat.sub_zero, ← cast_succ' rfl,
      show m - 1 + 1 = m by omega, ZMod.natCast_self]
  have e' : hi m j 0 0 = hi m j (m - 1) 1 := by
    unfold hi
    rw [show 2 * m - 2 - 0 - 2 * j - 0 = (2 * m - 2 - (m - 1) - 2 * j - 1) + m by omega,
      natCast_add_self]
  have := adj_pairOf_left d (x := lo m 0) (y := hi m j 0 0)
    (lo_ne_hi hmM hM (by omega) (by omega))
    (by rw [← e, e']; exact lo_ne_hi hmM hM (by omega) (by omega)) (add_one_ne (by omega) _)
  rw [← e, e'] at this
  rw [dy, dy, e']
  exact this.symm

/-- The end of the half block, back to its start: the second voice from `0` down to `m - 1`. -/
theorem adj_close_half {j : ℕ} (hj : 2 * j + 1 = M) :
    (voiceGraph m 2).Adj (dy d j M 0) (dy d j 0 0) := by
  have hM' : ((m - 1 : ℕ) : ZMod m) + 1 = hi m j M 0 := by
    unfold hi
    rw [← cast_succ' rfl, show m - 1 + 1 = m by omega,
      show 2 * m - 2 - M - 2 * j - 0 = 0 + m by omega, natCast_add_self, Nat.cast_zero,
      ZMod.natCast_self]
  have hlo : lo m M = (M : ZMod m) := by unfold lo; congr 1; omega
  have hne : (M : ZMod m) ≠ ((m - 1 : ℕ) : ZMod m) := natCast_ne (by omega) (by omega) (by omega)
  have := adj_pairOf_right d (x := (M : ZMod m)) (y := ((m - 1 : ℕ) : ZMod m)) hne
    (by rw [hM', ← hlo]; exact lo_ne_hi hmM hM (by omega) (by omega)) (add_one_ne (by omega) _)
  have e : pairOf d (M : ZMod m) ((m - 1 : ℕ) : ZMod m) = dy d j 0 0 := by
    apply Subtype.ext
    rw [pairOf_val d hne, dy, pairOf_val d (lo_ne_hi hmM hM (by omega) (by omega)), pair_comm]
    unfold lo hi
    rw [show 2 * m - 2 - 0 - 2 * j - 0 = M + m by omega, natCast_add_self, Nat.sub_zero]
  rw [← e, dy, hlo, ← hM']
  exact this.symm

/-- **Each block is a closed tour of its dyads.** -/
theorem block_cchain {j : ℕ} (hj : 2 * j + 1 ≤ M) :
    TourLift.CChain (voiceGraph m 2).Adj (block d M j) := by
  set g : ℕ → Chord m 2 := fun t => dy d j (t / 2) (t % 2) with hg
  obtain ⟨N, hN⟩ : ∃ N, len m M j = N + 1 := ⟨len m M j - 1, by unfold len; split_ifs <;> omega⟩
  have hNl := hN; rw [len] at hNl
  have e : (List.range (N + 1)).map g = g 0 :: (List.range N).map (g ∘ Nat.succ) := by
    rw [List.range_succ_eq_map]; simp
  unfold block; rw [hN, ← hg, e]
  show List.IsChain _ (g 0 :: (List.range N).map (g ∘ Nat.succ) ++ [g 0])
  rw [← e]
  refine List.IsChain.append ?_ (.singleton _) ?_
  · rw [List.isChain_map, List.isChain_range_succ]
    intro t ht
    obtain ⟨s, rfl | rfl⟩ : ∃ s, t = 2 * s ∨ t = 2 * s + 1 := ⟨t / 2, by omega⟩
    · simp only [hg, Nat.succ_eq_add_one, show 2 * s / 2 = s by omega,
        show 2 * s % 2 = 0 by omega, show (2 * s + 1) / 2 = s by omega,
        show (2 * s + 1) % 2 = 1 by omega]
      exact adj_step₀ hmM hM d (by split_ifs at hNl <;> omega) hj
    · simp only [hg, Nat.succ_eq_add_one, show (2 * s + 1) / 2 = s by omega,
        show (2 * s + 1) % 2 = 1 by omega, show (2 * s + 1 + 1) / 2 = s + 1 by omega,
        show (2 * s + 1 + 1) % 2 = 0 by omega]
      exact adj_step₁ hmM hM d (by split_ifs at hNl <;> omega) hj
  · intro x hx y hy
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx hy
    simp only [hg, Nat.zero_div, Nat.zero_mod]
    split_ifs at hNl with h
    · rw [show N / 2 = m - 1 by omega, show N % 2 = 1 by omega]
      exact adj_close hmM hM d h
    · rw [show N / 2 = M by omega, show N % 2 = 0 by omega]
      exact adj_close_half hmM hM d (by omega)

/-- **No dyad in two places**: the step and the block are read off the dyad. -/
theorem dy_inj {j s p j' s' p' : ℕ} (hp : p < 2) (hj : 2 * j + 1 ≤ M)
    (hs : 2 * s + p < len m M j) (hp' : p' < 2) (hj' : 2 * j' + 1 ≤ M)
    (hs' : 2 * s' + p' < len m M j') (h : dy d j s p = dy d j' s' p') :
    j = j' ∧ s = s' ∧ p = p' := by
  rw [lt_len_iff] at hs hs'
  have h1 := lo_ne_hi hmM hM (j := j) (s := s) (p := p) (by omega) (by omega)
  have h2 := lo_ne_hi hmM hM (j := j') (s := s') (p := p') (by omega) (by omega)
  have heq := congrArg Subtype.val h
  rw [dy, dy, pairOf_val d h1, pairOf_val d h2] at heq
  have hx : lo m s ∈ ({lo m s', hi m j' s' p'} : Finset (ZMod m)) := heq ▸ mem_insert_self _ _
  have hy : hi m j s p ∈ ({lo m s', hi m j' s' p'} : Finset (ZMod m)) := heq ▸ (by simp)
  simp only [mem_insert, mem_singleton, lo, hi] at hx hy h1
  obtain ⟨a, ha⟩ : ∃ a, m - 1 - s = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 * m - 2 - s - 2 * j - p = b := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', m - 1 - s' = a' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', 2 * m - 2 - s' - 2 * j' - p' = b' := ⟨_, rfl⟩
  have ea : a + s + 1 = m := by omega
  have eb : b + s + 2 * j + p + 2 = 2 * m := by omega
  have ea' : a' + s' + 1 = m := by omega
  have eb' : b' + s' + 2 * j' + p' + 2 = 2 * m := by omega
  simp only [ha, hb, ha', hb'] at hx hy h1
  clear ha hb ha' hb' heq h h2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) h1
  · have := natCast_eq_cases hx (by omega) (by omega)
    have := natCast_eq_cases hy (by omega) (by omega)
    omega
  · have := natCast_eq_cases hx (by omega) (by omega)
    have := natCast_eq_cases hy (by omega) (by omega)
    omega
  · exact absurd (hx.trans hy.symm) h1

omit hmM hM in
theorem mem_block {j : ℕ} {c : Chord m 2} (hc : c ∈ block d M j) :
    ∃ t, t < len m M j ∧ c = dy d j (t / 2) (t % 2) := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  exact ⟨t, List.mem_range.1 ht, rfl⟩

theorem block_nodup {j : ℕ} (hj : 2 * j + 1 ≤ M) : (block d M j).Nodup := by
  refine List.nodup_range.map_on fun t ht t' ht' heq => ?_
  rw [List.mem_range] at ht ht'
  have := dy_inj hmM hM d (Nat.mod_lt _ (by omega)) hj (by omega) (Nat.mod_lt _ (by omega)) hj
    (by omega) heq
  omega

theorem block_disjoint {j j' : ℕ} (hj : 2 * j + 1 ≤ M) (hj' : 2 * j' + 1 ≤ M) (hne : j ≠ j') :
    (block d M j).Disjoint (block d M j') := by
  intro c hc hc'
  obtain ⟨t, ht, rfl⟩ := mem_block d hc
  obtain ⟨t', ht', heq⟩ := mem_block d hc'
  exact hne (dy_inj hmM hM d (Nat.mod_lt _ (by omega)) hj (by omega) (Nat.mod_lt _ (by omega))
    hj' (by omega) heq).1

/-- The number of blocks: `M / 2` whole ones, and a half one when `M` is odd. -/
def nb (M : ℕ) : ℕ := (M + 1) / 2

omit hmM hM in
theorem length_blocks (q : ℕ) (hq : 2 * q ≤ M) :
    ((List.range q).flatMap (block d M)).length = q * (2 * m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    have hl : len m M q = 2 * m := by unfold len; split_ifs <;> omega
    simp only [List.flatMap_singleton, block, List.length_map, List.length_range, hl]; ring

/-- **The blocks hold every dyad once.** -/
theorem blocks_nodup : ((List.range (nb M)).flatMap (block d M)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j hj => block_nodup hmM hM d (by rw [List.mem_range, nb] at hj; omega), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hab
  rw [List.mem_range, nb] at ha hb
  exact block_disjoint hmM hM d (by omega) (by omega) hab

theorem mem_blocks [NeZero m] (c : Chord m 2) : c ∈ (List.range (nb M)).flatMap (block d M) := by
  have hlen : ((List.range (nb M)).flatMap (block d M)).length = Fintype.card (Chord m 2) := by
    rw [Fintype.card_finset_len, ZMod.card, Nat.choose_two_right,
      show m - 1 = 2 * M by omega, show m * (2 * M) = 2 * (m * M) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    rcases Nat.even_or_odd M with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show nb M = q by unfold nb; omega, length_blocks d q (by omega), hq]; ring
    · rw [show nb M = q + 1 by unfold nb; omega, List.range_succ, List.flatMap_append,
        List.length_append, length_blocks d q (by omega)]
      have hl : len m M q = m := by unfold len; split_ifs <;> omega
      simp only [List.flatMap_singleton, block, List.length_map, List.length_range, hl]
      rw [hq]; ring
  have hnd := blocks_nodup hmM hM d
  have : ((List.range (nb M)).flatMap (block d M)).toFinset = univ :=
    eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen])
  rw [← List.mem_toFinset, this]; exact mem_univ _

/-! ### The lifted blocks, joined one to the next -/

omit hmM hM in
theorem cchain_map {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop} {f : α → β}
    (hf : ∀ a b, R a b → R' (f a) (f b)) {l : List α} (h : TourLift.CChain R l) :
    TourLift.CChain R' (l.map f) := by
  cases l with
  | nil => exact h.elim
  | cons a t =>
    show List.IsChain R' (f a :: t.map f ++ [f a])
    have := (List.isChain_map f).2 ((show List.IsChain R (a :: t ++ [a]) from h).imp hf)
    simpa using this

omit hmM hM in
theorem range_six (N : ℕ) : List.range (N + 6) = 0 :: 1 :: 2 :: 3 :: 4 :: 5 :: List.range' 6 N := by
  rw [List.range_eq_range']
  simp [List.range'_succ, show N + 6 = N + 5 + 1 by omega]

variable [NeZero m] (hK : 2 + (m - 2) = m)

/-- Where block `j` meets block `j - 1` (or, for the first block, the four-note tour): the
complement of its fifth dyad, `{m - 3, m - 4 - 2j}`. -/
def cA (j : ℕ) : Chord m (m - 2) := co (dy d j 2 0) hK

omit hmM hM in
theorem blown_co (c : Chord m 2) : blown (co c hK) = !decide (top m ∈ c.1) := by
  simp [blown, co]

include hK in
theorem cb_eq {j : ℕ} (hj : 2 * j + 1 ≤ M) : ∃ p q z w B, cb d hK M j =
    p :: q :: z :: w :: cA d hK j :: co (dy d j 2 1) hK :: B ∧ blown p = false ∧
      blown q = false ∧ blown z = true ∧ blown w = true ∧ blown (cA d hK j) = true ∧
      blown (co (dy d j 2 1) hK) = true := by
  obtain ⟨N, hN⟩ : ∃ N, len m M j = N + 6 := ⟨len m M j - 6, by unfold len; split_ifs <;> omega⟩
  refine ⟨co (dy d j 0 0) hK, co (dy d j 0 1) hK, co (dy d j 1 0) hK, co (dy d j 1 1) hK,
    (List.range' 6 N).map fun t => co (dy d j (t / 2) (t % 2)) hK, ?_, ?_⟩
  · simp [cb, block, hN, range_six, cA]
  · simp only [blown_co, Bool.not_eq_false', Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, cA]
    refine ⟨top_mem_dy hmM hM d (by omega), top_mem_dy hmM hM d (by omega), ?_, ?_, ?_, ?_⟩ <;>
      exact top_not_mem_dy hmM hM d (by omega) (by omega) (by omega)

omit [NeZero m] in
/-- The sixth dyad of block `j` and the fifth of block `j + 1`, a move apart. -/
theorem adj_join {j : ℕ} (hj : 2 * j + 3 ≤ M) :
    (voiceGraph m 2).Adj (dy d j 2 1) (dy d (j + 1) 2 0) := by
  have e : hi m j 2 1 = hi m (j + 1) 2 0 + 1 := cast_succ' (by omega)
  have := adj_pairOf_right d (x := lo m 2) (y := hi m (j + 1) 2 0)
    (lo_ne_hi hmM hM (by omega) (by omega))
    (by rw [← e]; exact lo_ne_hi hmM hM (by omega) (by omega)) (add_one_ne (by omega) _)
  rw [← e] at this
  exact this.symm

/-- **The path through the lifted blocks `j, j + 1, …`**, from row `2` of `cA j` to its row
`1`. -/
theorem path (r : ℕ) : ∀ j, j + r + 1 = nb M → ∃ P : List (Chord (m + 2) (m - 2)),
    List.IsChain (voiceGraph (m + 2) (m - 2)).Adj
        (cell (cA d hK j) 2 :: P ++ [cell (cA d hK j) 1]) ∧
      List.Perm (cell (cA d hK j) 2 :: P ++ [cell (cA d hK j) 1])
        (((List.range' j (r + 1)).flatMap (cb d hK M)).flatMap fib) := by
  have hm : 3 ≤ m := by omega
  have symm : ∀ {n j : ℕ} (a b : Chord n j), (voiceGraph n j).Adj a b →
      (voiceGraph n j).Adj b a := fun _ _ h => h.symm
  have hco : ∀ a b : Chord m 2, (voiceGraph m 2).Adj a b →
      (voiceGraph m (m - 2)).Adj (co a hK) (co b hK) := fun _ _ h => co_adj hm hK h
  -- the lift of block `j`, a closed tour of its cells
  have hlift : ∀ j, 2 * j + 1 ≤ M → ∃ p q z w B, cb d hK M j =
      p :: q :: z :: w :: cA d hK j :: co (dy d j 2 1) hK :: B ∧ blown q = false ∧
      blown z = true ∧ blown w = true ∧ blown (cA d hK j) = true ∧
      blown (co (dy d j 2 1) hK) = true ∧
      TourLift.CChain (voiceGraph (m + 2) (m - 2)).Adj
        (lift blown cell (fun y => cell y 0) side (cb d hK M j)) ∧
      List.Perm (lift blown cell (fun y => cell y 0) side (cb d hK M j)) ((cb d hK M j).flatMap fib) := by
    intro j hj
    obtain ⟨p, q, z, w, B, heq, hp, hq, hz, hw, hx, hy⟩ := cb_eq hmM hM d hK hj
    have hQ : TourLift.CChain (voiceGraph m (m - 2)).Adj (cb d hK M j) :=
      cchain_map hco (block_cchain hmM hM d hj)
    have hnd : (cb d hK M j).Nodup := (block_nodup hmM hM d hj).map (co_injective hK)
    rw [heq] at hQ hnd
    obtain ⟨h1, h2⟩ := lift_facts hm hp hQ hnd (by simp)
    exact ⟨p, q, z, w, B, heq, hq, hz, hw, hx, hy, heq ▸ h1, heq ▸ h2⟩
  induction r with
  | zero =>
    intro j hj
    obtain ⟨p, q, z, w, B, heq, hq, hz, hw, hx, hy, hC, hP⟩ := hlift j (by unfold nb at hj; omega)
    obtain ⟨Q₁, Q₂, e, he, hL⟩ := lift_full_of_three blown cell (fun y => cell y 0) side
      side_ne_one (p := p) (A := [q]) (B := co (dy d j 2 1) hK :: B) hz hw hx
    rw [heq] at hC hP
    obtain ⟨P, hPc, hPp⟩ := path_of_full symm hC (f := cell (cA d hK j)) he (by simpa using hL)
    refine ⟨P, hPc, hPp.trans (hP.trans ?_)⟩
    rw [← heq]; simp
  | succ r ih =>
    intro j hj
    obtain ⟨p, q, z, w, B, heq, hq, hz, hw, hx, hy, hC, hP⟩ := hlift j (by unfold nb at hj; omega)
    obtain ⟨Q₁, Q₂, e, he, hL⟩ := lift_two_cols blown cell (fun y => cell y 0) side
      side_ne_one (p := p) hq hz hw hx hy B
    rw [heq] at hC hP
    obtain ⟨X, Y, hXc, hXp⟩ := open_two symm hC (f := cell (cA d hK j))
      (g := cell (co (dy d j 2 1) hK)) he hL
    obtain ⟨P', hP'c, hP'p⟩ := ih (j + 1) (by omega)
    have hj3 : 2 * j + 3 ≤ M := by unfold nb at hj; omega
    have hb : blown (cA d hK (j + 1)) = true := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := cb_eq hmM hM d hK (j := j + 1) (by omega)
      exact h
    have hcross : ∀ r : Fin 3, (voiceGraph (m + 2) (m - 2)).Adj (cell (co (dy d j 2 1) hK) r)
        (cell (cA d hK (j + 1)) r) := fun r =>
      cell_adj_cell hm (hco _ _ (adj_join hmM hM d hj3)) (hy.trans hb.symm) r
    refine ⟨X ++ cell (co (dy d j 2 1) hK) 2 :: cell (cA d hK (j + 1)) 2 :: P' ++
      cell (cA d hK (j + 1)) 1 :: cell (co (dy d j 2 1) hK) 1 :: Y, ?_, ?_⟩
    · have := isChain_splice hXc hP'c (hcross 2) (symm _ _ (hcross 1))
      simpa using this
    · have h1 := (perm_splice (a := cell (cA d hK j) 2) (X := X)
        (b := cell (co (dy d j 2 1) hK) 2) (c := cell (co (dy d j 2 1) hK) 1) (Y := Y)
        (d := cell (cA d hK j) 1) (u := cell (cA d hK (j + 1)) 2) (P := P')
        (v := cell (cA d hK (j + 1)) 1))
      have h2 := h1.trans ((hXp.trans hP).append hP'p)
      rw [List.range'_succ, List.flatMap_cons, List.flatMap_append, heq]
      simpa using h2

end Four

/-! ### The step, and Enns's two theorems -/

open Four Window Finset in
/-- **Enns's Lemma 6** (pp. 158–160; the joining of the blocks ours): a closed tour of the
four-note chords on an odd note clock of `m ≥ 9` notes gives one on `m + 2` notes. -/
theorem hasClosedTour_four_add_two {m : ℕ} [NeZero m] (hodd : m % 2 = 1) (h9 : 9 ≤ m)
    (hA : HasClosedTour m 4) : HasClosedTour (m + 2) 4 := by
  obtain ⟨M, hmM⟩ : ∃ M, m = 2 * M + 1 := ⟨m / 2, by omega⟩
  have hM : 4 ≤ M := by omega
  have hK : 2 + (m - 2) = m := by omega
  have hK' : m - 2 + 2 = m := by omega
  have h01 : (0 : ZMod m) ≠ 1 := fun h =>
    natCast_ne_zero (n := m) (c := 1) Nat.one_pos (by omega) (by push_cast; exact h.symm)
  set d : Chord m 2 := dyad 0 1 h01
  obtain ⟨P, hPc, hPp⟩ := path hmM hM d hK (nb M - 1) 0 (by unfold nb; omega)
  have hQB : (List.range' 0 (nb M - 1 + 1)).flatMap (cb d hK M) =
      ((List.range (nb M)).flatMap (block d M)).map fun c => co c hK := by
    rw [show nb M - 1 + 1 = nb M by unfold nb; omega, ← List.range_eq_range', List.map_flatMap]
    rfl
  rw [hQB] at hPp
  have hz : (cA d hK 0).1 = zSet m (m - 2) := by
    have e1 : lo m 2 = ((m - 3 : ℕ) : ZMod m) := by unfold lo; congr 1
    have e2 : hi m 0 2 0 = ((m - 4 : ℕ) : ZMod m) := by
      unfold hi; rw [show 2 * m - 2 - 2 - 2 * 0 - 0 = (m - 4) + m by omega, natCast_add_self]
    have hne := lo_ne_hi hmM hM (m := m) (j := 0) (s := 2) (p := 0) (by omega) (by omega)
    have hval : (dy d 0 2 0).1 = {((m - 3 : ℕ) : ZMod m), ((m - 4 : ℕ) : ZMod m)} := by
      rw [dy, pairOf_val d hne, e1, e2]
    ext b
    have := b.val_lt
    simp only [cA, co, hval, zSet, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
      mem_filter, val_eq_iff, ZMod.val_cast_of_lt (show m - 3 < m by omega),
      ZMod.val_cast_of_lt (show m - 4 < m by omega)]
    omega
  refine hasClosedTour_add_two_of_path (k := 4) (K := m - 2) (by norm_num) (by omega) (by omega)
    hA (((blocks_nodup hmM hM d).map (co_injective hK))) (fun c => ?_) hz hPc hPp
  rw [← co_co hK' hK c]
  exact List.mem_map_of_mem (mem_blocks hmM hM d _)

/-- **The four-note chords on every odd note clock of 9 notes or more have a closed tour.** -/
theorem hasClosedTour_four (q : ℕ) : HasClosedTour (2 * q + 9) 4 := by
  induction q with
  | zero => exact (ennsClosedTours_of_le_nine 9 4 le_rfl (by norm_num) (by norm_num)
      (by norm_num)).2 ⟨by decide, by omega⟩
  | succ q ih =>
    have : NeZero (2 * q + 9) := ⟨by omega⟩
    have := hasClosedTour_four_add_two (by omega) (by omega) ih
    rwa [show 2 * q + 9 + 2 = 2 * (q + 1) + 9 by ring] at this

theorem hasClosedTour_four_of_odd (n : ℕ) (hn : Odd n) (h11 : 11 ≤ n) : HasClosedTour n 4 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 9 := by obtain ⟨r, hr⟩ := hn; exact ⟨r - 4, by omega⟩
  exact hasClosedTour_four q

/-- **Enns's Theorem 1** (*Discrete Math.* 122 (1993) 153–165, p. 154): for `1 ≤ k < n`,
`n ≥ 3`, the `k`-note chords on `n` notes have a closed tour iff `n` and `k` are not both even
and, from 7 notes on, `k` is neither 2 nor `n - 2`. -/
theorem ennsClosedTours : EnnsClosedTours :=
  ennsClosedTours_iff_four.2 hasClosedTour_four_of_odd

/-- **Enns's Theorem 2** (p. 164): for `1 ≤ k < n`, the `k`-note chords on `n` notes have a tour
iff `n` and `k` are not both even. -/
theorem ennsTours : EnnsTours := ennsTours_of_four hasClosedTour_four_of_odd

end VoiceTours
