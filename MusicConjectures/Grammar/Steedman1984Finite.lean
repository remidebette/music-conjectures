module

public import MusicConjectures.Grammar.Steedman1984
public import KnownResultsPaperLib.Computability.FiniteLanguage
public import Mathlib.Data.Set.Finite.List

/-!
# Steedman's 1984 twelve-bar blues are finitely many, hence a context-free language

`Steedman1984.lean` shows that rules 3 to 6 of Steedman's grammar are not context-free as written.
That is a fact about the rules. About the language the answer is short: a chord's time is halved
by rules 1 and 2 down to the beat and no further, and no other rule adds a chord, so a sequence of
the grammar has at most 48 chords (twelve bars of four beats). On a note clock of finitely many
notes there are then finitely many sequences, and a finite language is context-free (and regular).

So the context-sensitive look of the rules costs nothing in generative power, which is what
Steedman later says of them (M. Steedman, "The blues and the abstract truth: music and mental
models", draft of 5 November 1999, p. 3: the look is only apparent and equivalent context-free
rules exist; the draft does not write them). What this module does **not** give is such rules: the
grammar that the proof yields has one rule per sequence, and says nothing of structure. A
context-free grammar of reasonable size with the same sequences, or with the same trees, is still
to be written.

* `weight`, `wsum`: a letter weighs the number of beats it spans, a surface chord `1`.
* `wsum_le_of_derives`: no rule adds weight.
* `length_le_of_mem_language`: a sequence of the grammar has at most 48 chords.
* `finite_language`, `isContextFree_language`: on a note clock of `n ≠ 0` notes.

The bound and the proofs are ours.
-/

@[expose] public section

namespace Steedman1984

open Progression (Quality)
open ProgressionClock (iv Chord)

variable {n : ℕ} (g : ZMod n)

/-- The beats a letter spans at most: 48 for the twelve bars, `2 ^ lvl` for a chord at level
`lvl` of the metric tree, `1` for a surface chord. -/
def weight : Form n → ℕ
  | .start _ _ => 48
  | .item a => 2 ^ a.lvl
  | .surface _ => 1

/-- The weight of a sentential form. -/
def wsum (u : List (Form n)) : ℕ := (u.map weight).sum

theorem wsum_append (u v : List (Form n)) : wsum (u ++ v) = wsum u + wsum v := by
  simp [wsum]

theorem length_le_wsum (u : List (Form n)) : u.length ≤ wsum u := by
  induction u with
  | nil => simp [wsum]
  | cons a u ih =>
    have : 1 ≤ weight a := by cases a <;> simp [weight, Nat.one_le_two_pow]
    simp only [wsum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem wsum_surface (w : List (Chord n)) : wsum (w.map Form.surface) = w.length := by
  induction w with
  | nil => simp [wsum]
  | cons a w ih => simp only [wsum, List.map_cons, List.sum_cons, weight, List.length_cons] at ih ⊢; omega

theorem two_pow_pred {l : ℕ} (h : 1 ≤ l) : 2 ^ (l - 1) + 2 ^ (l - 1) = 2 ^ l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp [pow_succ]; omega

/-- **No rule adds weight.** -/
theorem wsum_le_of_fire {m : Move} {l r : List (Form n)} (h : fire g m l = some r) :
    wsum r ≤ wsum l := by
  unfold fire at h
  split at h <;> (try split_ifs at h) <;> simp_all <;> subst h <;>
    simp [wsum, weight, skeleton, Nat.one_le_two_pow, two_pow_pred, *]

theorem wsum_le_of_step {u v : List (Form n)} (h : Step g u v) : wsum v ≤ wsum u := by
  obtain ⟨p, l, r, s, m, hf, rfl, rfl⟩ := h
  have := wsum_le_of_fire g hf
  simp only [wsum_append]
  omega

theorem wsum_le_of_derives {u v : List (Form n)} (h : Derives g u v) : wsum v ≤ wsum u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (wsum_le_of_step g hs).trans ih

/-- **A twelve-bar blues of the grammar has at most 48 chords.** -/
theorem length_le_of_mem_language {k : ZMod n} {m : Bool} {w : List (Chord n)}
    (h : w ∈ language g k m) : w.length ≤ 48 := by
  have := wsum_le_of_derives g h
  rw [wsum_surface] at this
  simpa [wsum, weight] using this

instance [NeZero n] : Finite (Chord n) :=
  Finite.of_injective (fun c : Chord n => (c.root, c.q)) fun a b h => by
    cases a; cases b; simp_all

/-- **On a finite note clock the grammar has finitely many sequences.** -/
theorem finite_language [NeZero n] (k : ZMod n) (m : Bool) :
    (language g k m : Set (List (Chord n))).Finite :=
  (List.finite_length_le (Chord n) 48).subset fun _ h => length_le_of_mem_language g h

/-- **Steedman's 1984 language is context-free** on a finite note clock, though rules 3 to 6 are
not context-free as written. -/
theorem isContextFree_language [NeZero n] (k : ZMod n) (m : Bool) :
    (language g k m).IsContextFree :=
  Language.isContextFree_of_finite (finite_language g k m)

end Steedman1984
