module

public import MusicConjectures.Grammar.Steedman1984
public import PaperLib.Logic.ProofTheory.Rewriting
import Mathlib.Tactic.Ring

/-!
# Steedman's grammar stops when read forward

**In music.** Steedman's rules (`Steedman1984.lean`) elaborate a twelve-bar blues: they split a
chord's time in two, put a dominant before a dominant seventh, replace a dominant by its tritone
substitute, put passing minor chords or a diminished seventh between equal chords, and finally
write each chord on the surface. This file shows that **however the rules are applied, the
elaboration always stops** (`isTerminating_step`): there is no endless chain of rewrites, from the
start symbol or from any other sentential form. On twelve notes with the fifth as generator this
holds (`isTerminating_step_twelve`).

It holds exactly when six generators do not add up to `0` in the note clock
(`not_isTerminating_step`): otherwise the tritone substitute of a dominant seventh before its
target is that same dominant seventh, and rule 4 rewrites it into itself forever.

**Why it stops.** A measure goes down at each step, compared lexicographically:

1. the levels: a chord of level `l` in the metric tree weighs `3 ^ l`, the start symbol more than
   its six chords of level `3`, a surface chord nothing; the splitting rules 1 and 2 replace
   `3 ^ l` by `2 · 3 ^ (l - 1)`, rule 0 and the realisations lower it too, rules 3 to 6 keep it;
2. the chords whose root no substitution changed: rule 3 lowers it (it reads such a chord and
   marks it), rules 4 to 6 do not raise it;
3. the chords that are not diminished sevenths: rule 6 lowers it, rules 3 to 5 keep it (no rule
   rewrites a diminished seventh);
4. the chords that are not minor: rule 5 lowers it, rule 4 does not raise it;
5. the places where rule 4 applies, the place `j` from the left weighing `2 ^ j`: rule 4 clears
   its own place (the substitute is not again the dominant of the same target, since six
   generators are not `0`) and can change only the place on its left, which weighs half.

The last item is the measure that depends on context: rule 4 reads the chord to the right, and
the order of places makes the information flow one way.

**Sources.** M. J. Steedman, "A generative grammar for jazz chord sequences", *Music Perception*
2(1) (1984) 52–77: the rules (31), p. 68, and the realisations (32), p. 69, as formalised in
`Steedman1984.lean`. The rewriting vocabulary (`Relation.IsTerminating`) is PaperLib's
(`Logic/ProofTheory/Rewriting.lean`, AI-written and agent-reviewed). The measure and the proofs are
ours.
-/

@[expose] public section

namespace Steedman1984

open Relation ProgressionClock

variable {n : ℕ} (g : ZMod n)

/-- The weight of a letter for the splitting rules: a chord of level `l` weighs `3 ^ l`, the start
symbol more than its six chords of level `3`, a surface chord nothing. -/
def wLevel : Form n → ℕ
  | .start _ _ => 163
  | .item a => 3 ^ a.lvl
  | .surface _ => 0

/-- `1` on a chord whose root was not changed by a substitution. -/
def wUnmoved : Form n → ℕ
  | .item a => if a.moved then 0 else 1
  | _ => 0

/-- `1` on a chord that is not a diminished seventh. -/
def wNonDim : Form n → ℕ
  | .item a => if a.c.dim then 0 else 1
  | _ => 0

/-- `1` on a chord that is not minor. -/
def wNonMinor : Form n → ℕ
  | .item a => if a.c.minor then 0 else 1
  | _ => 0

/-- Rule 4 applies to the two chords `d x`: `d` is the dominant seventh of `x`, not diminished. -/
def r4Ready (d x : Item n) : Bool :=
  decide (d.c = ⟨x.c.root + iv g 1, false, true, false⟩) && !x.c.dim

/-- `1` where rule 4 applies to two adjacent letters. -/
def r4Flag : Form n → Form n → ℕ
  | .item d, .item x => if r4Ready g d x then 1 else 0
  | _, _ => 0

/-- The places where rule 4 applies, the place `j` weighing `2 ^ j`. -/
def r4Weight : List (Form n) → ℕ
  | a :: b :: t => r4Flag g a b + 2 * r4Weight (b :: t)
  | _ => 0

/-- The sum of a weight over the letters of a form. -/
def total (w : Form n → ℕ) (u : List (Form n)) : ℕ := (u.map w).sum

theorem total_append (w : Form n → ℕ) (u v : List (Form n)) :
    total w (u ++ v) = total w u + total w v := by
  simp [total]

variable {g}

theorem three_pow_pred_add_lt {l : ℕ} (h : 1 ≤ l) : 3 ^ (l - 1) + 3 ^ (l - 1) < 3 ^ l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  have := Nat.one_le_pow k 3 (by decide)
  omega

/-- What one rule does to the weights of its window. -/
theorem fire_weights {m : Move} {l r : List (Form n)} (h : fire g m l = some r) :
    total wLevel r < total wLevel l ∨
      (total wLevel r = total wLevel l ∧ total wUnmoved r ≤ total wUnmoved l ∧
        (total wUnmoved r < total wUnmoved l ∨ total wNonDim r < total wNonDim l ∨
          (total wNonDim r = total wNonDim l ∧ total wNonMinor r < total wNonMinor l) ∨
          (total wNonDim r = total wNonDim l ∧ total wNonMinor r ≤ total wNonMinor l ∧
            ∃ d x d', l = [.item d, .item x] ∧ r = [.item d', .item x] ∧ r4Ready g d x ∧
              d'.c = ⟨x.c.root + iv g (-5), x.c.minor, x.c.sev, false⟩))) := by
  fun_cases fire g m l <;> simp_all [fire] <;> subst_vars <;>
    simp_all [total, wLevel, wUnmoved, wNonDim, wNonMinor, r4Ready, skeleton, lineChords, wOk,
      SChord.plain, three_pow_pred_add_lt]
  split_ifs <;> simp

theorem r4Flag_le_one (a b : Form n) : r4Flag g a b ≤ 1 := by
  unfold r4Flag
  split <;> (try split) <;> omega

theorem r4Weight_cons_lt (a : Form n) {l l' : List (Form n)} (hl : l ≠ []) (hl' : l' ≠ [])
    (h : r4Weight g l' < r4Weight g l) : r4Weight g (a :: l') < r4Weight g (a :: l) := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨b', t', rfl⟩ := List.exists_cons_of_ne_nil hl'
  have := r4Flag_le_one (g := g) a b'
  simp only [r4Weight] at h ⊢
  omega

theorem iv_six (g : ZMod n) : iv g 1 - iv g (-5) = iv g 6 := by
  simp only [iv]
  push_cast
  ring

/-- Rule 4 clears the place where it applies and changes only the place to its left, so the
weight of the places where it applies goes down, when six generators are not `0`. -/
theorem r4Weight_lt (h6 : iv g 6 ≠ 0) {d x d' : Item n} (hd : r4Ready g d x)
    (hd' : d'.c = ⟨x.c.root + iv g (-5), x.c.minor, x.c.sev, false⟩) (p s : List (Form n)) :
    r4Weight g (p ++ [.item d', .item x] ++ s) < r4Weight g (p ++ [.item d, .item x] ++ s) := by
  induction p with
  | nil =>
    have h0 : r4Ready g d' x = false := by
      simp only [r4Ready, hd', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      intro h
      apply h6
      have := add_left_cancel (congrArg SChord.root h)
      rw [← iv_six, this, sub_self]
    simp only [List.nil_append, List.cons_append, r4Weight, r4Flag, hd, h0, ite_true,
      Bool.false_eq_true, ite_false]
    omega
  | cons a p ih =>
    exact r4Weight_cons_lt a (by simp) (by simp) ih

/-- The measure: lexicographically, the levels, the unmoved chords, the chords that are not
diminished, the chords that are not minor, the places where rule 4 applies. -/
def measure (g : ZMod n) (u : List (Form n)) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))) :=
  toLex (total wLevel u, toLex (total wUnmoved u, toLex (total wNonDim u,
    toLex (total wNonMinor u, r4Weight g u))))

/-- **Each step lowers the measure**, when six generators are not `0`. -/
theorem measure_lt_of_step (h6 : iv g 6 ≠ 0) {u v : List (Form n)} (h : Step g u v) :
    measure g v < measure g u := by
  obtain ⟨p, l, r, s, m, hf, rfl, rfl⟩ := h
  simp only [measure, Prod.Lex.toLex_lt_toLex, total_append]
  rcases fire_weights hf with
    h1 | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩ | ⟨h3, h4, d, x, d', rfl, rfl, hd, hd'⟩⟩
  · omega
  · omega
  · omega
  · omega
  · have := r4Weight_lt h6 hd hd' p s
    simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 h3 h4 ⊢
    omega

/-- **Steedman's grammar stops when read forward**: every derivation is finite, whatever it is
applied to, when six generators are not `0` in the note clock. -/
theorem isTerminating_step (h6 : iv g 6 ≠ 0) : IsTerminating (Step g (n := n)) :=
  isTerminating_iff.mpr <| Subrelation.wf (fun h ↦ measure_lt_of_step h6 h)
    (InvImage.wf (measure g) wellFounded_lt)

/-- When six generators are `0`, rule 4 makes a dominant seventh before its target its own
tritone substitute, and the grammar loops. -/
theorem not_isTerminating_step (h6 : iv g 6 = 0) : ¬ IsTerminating (Step g (n := n)) := by
  set u : List (Form n) := [.item ⟨⟨iv g 1, false, true, false⟩, 0, true⟩,
    .item ⟨⟨0, false, true, false⟩, 0, true⟩]
  have hstep : Step g u u := by
    refine ⟨[], u, u, [], .r4, ?_, by simp, by simp⟩
    have h5 : iv g (-5) = iv g 1 := by
      have := iv_six g
      rw [h6, sub_eq_zero] at this
      exact this.symm
    simp [u, fire, h5]
  intro h
  have hacc := (isTerminating_iff.mp h).apply u
  exact Acc.rec (motive := fun x _ ↦ x = u → False) (fun x _ ih hx ↦ ih u (hx ▸ hstep) rfl)
    hacc rfl

/-- On twelve notes with the fifth as generator, Steedman's grammar stops. -/
theorem isTerminating_step_twelve : IsTerminating (Step (7 : ZMod 12)) :=
  isTerminating_step (by decide)

end Steedman1984
