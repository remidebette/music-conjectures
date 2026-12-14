module

public import MusicConjectures.Grammar.GreedyParse

/-!
# The head-final grammar is ambiguous; the pile picks one reading

The pile closes exactly on what the tonic derives (`GreedyParse.lean`), but a progression can
have several derivations, that is, several ways of hearing which chord waits for which.
`Pile.count waits h w` counts them, following the two rules of `Derives`: `w = [h]` alone, or a
split `w = u ++ v` where `u` ends on a chord `y` that may wait for `h`, `u` derived from `y`
and `v` from `h`.

In C major, without the pop rules:

* I–IV–V–I has two readings: IV prepares V, or IV waits for the final I itself;
* I–V–I–V–I has three, since the first V may settle on either tonic;
* ii–V–I and V–I have one.

The pile settles each chord by the first later chord it may wait for, so it builds one of these
readings. Whether that reading is the one a listener prefers is a
question for the corpus, not for the grammar.
-/

@[expose] public section

namespace Pile

variable {α : Type} [DecidableEq α] (waits : α → α → Bool)

/-- The number of derivations of `h` over `w` (the fuel is the length of `w`, which bounds the
depth). -/
def count (h : α) (w : List α) : ℕ :=
  go w.length h w
where
  go : ℕ → α → List α → ℕ
  | 0, _, _ => 0
  | fuel + 1, h, w =>
    (if w = [h] then 1 else 0) +
      ((List.range (w.length - 1)).map fun i =>
        match (w.take (i + 1)).getLast? with
        | some y => if waits y h then go fuel y (w.take (i + 1)) * go fuel h (w.drop (i + 1))
          else 0
        | none => 0).sum

end Pile

namespace Progression

/-- I–IV–V–I has two readings, I–V–I–V–I three; ii–V–I and V–I one. -/
theorem ambiguity_examples :
    Pile.count (waits false cMajor) C [C, F, G, C] = 2 ∧
      Pile.count (waits false cMajor) C [C, G, C, G, C] = 3 ∧
      Pile.count (waits false cMajor) C [⟨2, .min⟩, G, C] = 1 ∧
      Pile.count (waits false cMajor) C [G7, C] = 1 := by
  decide +kernel

end Progression
