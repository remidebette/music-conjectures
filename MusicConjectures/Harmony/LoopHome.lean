module

public import MusicConjectures.Harmony.LoopRotation

/-!
# The home of a loop, from its arrivals and its metre

A loop is a list of chords, each with the strength of the beat it starts on. A chord `t` of the loop
collects a vote each time a chord that leads to it is followed by it, and the vote is worth more
when `t` lands on a stronger beat (`arrivals`). The loop is read as a cycle: its last chord is
followed by its first. Which chord leads to which (`lead`) and what a strength is worth (`w`) are
left open; the example `leads` takes the major chord a fifth above, and the major or minor chord a
fourth above.

* `arrivals_rotate` : **the votes do not depend on where the loop is cut.**
* `arrivals_cons` : the votes are those of the arrivals inside the list, and one more for the last
  chord leading to the first. So one cyclic rule counts the arrivals inside a stretch and its ending
  together. A rule that rewards an ending without looking at the chord that follows it differs from
  this one exactly when the loop does not open on the chord it waits for.
* `arrivals_two` : **in a loop of two chords that lead to each other, such as C and F, each gets the
  vote of its own beat**: the metre alone decides, and on equal beats the loop has two homes.
* `fourChords_home`, `twoHomes` : examples, with four chords of one bar each.

Whether listeners hear the home this way is not claimed here: these are properties of the rule.
-/

@[expose] public section

namespace Progression

/-- A chord and the strength of the beat it starts on. -/
abbrev TimedChord := Chord × ℕ

/-- The vote of a step from one chord to the next for the chord `t`. -/
def stepVote (lead : Chord → Chord → Bool) (w : ℕ → ℕ) (t : Chord) (p : TimedChord × TimedChord) :
    ℕ :=
  if p.2.1 = t ∧ lead p.1.1 t = true then w p.2.2 else 0

/-- The votes for the chord `t` of the steps inside a list. -/
def innerArrivals (lead : Chord → Chord → Bool) (w : ℕ → ℕ) (t : Chord) (l : List TimedChord) : ℕ :=
  ((l.zip l.tail).map (stepVote lead w t)).sum

/-- The votes for the chord `t` of the steps of a loop, the step from the last chord to the first
included. -/
def arrivals (lead : Chord → Chord → Bool) (w : ℕ → ℕ) (t : Chord) (l : List TimedChord) : ℕ :=
  ((l.zip (l.rotate 1)).map (stepVote lead w t)).sum

variable (lead : Chord → Chord → Bool) (w : ℕ → ℕ)

/-- **The votes do not depend on where the loop is cut.** -/
theorem arrivals_rotate (t : Chord) (l : List TimedChord) (n : ℕ) :
    arrivals lead w t (l.rotate n) = arrivals lead w t l := by
  have h : (l.rotate n).zip ((l.rotate n).rotate 1) = (l.zip (l.rotate 1)).rotate n := by
    rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
    exact zip_rotate _ _ (by simp) _
  rw [arrivals, h, List.map_rotate, (List.rotate_perm _ _).sum_eq, arrivals]

/-- The votes of a loop are those of the steps inside the list and that of the last chord leading to
the first. -/
theorem arrivals_cons (t : Chord) (a : TimedChord) (l : List TimedChord) :
    arrivals lead w t (a :: l) = innerArrivals lead w t (a :: l) +
      stepVote lead w t ((a :: l).getLast (by simp), a) := by
  have key : ∀ (l : List TimedChord) (b : TimedChord),
      (b :: l).zip (l ++ [a]) = (b :: l).zip l ++ [((b :: l).getLast (by simp), a)] := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons c l ih => intro b; simp [ih c]
  rw [arrivals, innerArrivals, List.rotate_cons_succ, List.rotate_zero, key]
  simp

/-- **In a loop of two chords that lead to each other, each gets the vote of its own beat.** -/
theorem arrivals_two {a b : Chord} (hab : a ≠ b) (h : lead a b = true) (h' : lead b a = true)
    (i j : ℕ) :
    arrivals lead w a [(a, i), (b, j)] = w i ∧ arrivals lead w b [(a, i), (b, j)] = w j := by
  constructor <;> simp [arrivals, stepVote, h, h', hab, hab.symm]

/-- The chord `a` leads to `t`: it is a major chord a fifth above `t`, or a major or minor chord a
fourth above. -/
def leads (a t : Chord) : Bool :=
  (a.root == t.root + 7 && a.q.family == Family.major) ||
    (a.root == t.root + 5 && (a.q.family == Family.major || a.q.family == Family.minor))

/-- The loop C G Am F, one bar each, on beats of strength 3, 1, 2, 1, and the same chords started
from Am: C gets the vote of its own beat, from F, and the only other vote is for the chord after C. -/
theorem fourChords_home :
    ([C, G, Am, F].map fun t => arrivals leads id t [(C, 3), (G, 1), (Am, 2), (F, 1)]) =
        [3, 1, 0, 0] ∧
      ([C, G, Am, F].map fun t => arrivals leads id t [(Am, 3), (F, 1), (C, 2), (G, 1)]) =
        [2, 1, 0, 0] := by
  decide

/-- The loop G F C C has two candidates: C, reached from F, and G, reached from C. With G on the
strongest beat the rule prefers G, and on equal beats it does not choose. -/
theorem twoHomes :
    ([C, G].map fun t => arrivals leads id t [(G, 3), (F, 1), (C, 2), (C, 1)]) = [2, 3] ∧
      ([C, G].map fun t => arrivals leads id t [(G, 1), (F, 1), (C, 1), (C, 1)]) = [1, 1] := by
  decide

end Progression
