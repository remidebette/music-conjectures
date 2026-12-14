module

public import MusicConjectures.Regions.StepsOneTwo
public import KnownResults.Combinatorics.Enumerative.TransferMatrix

/-!
# Steps 1 and 2 through the general transfer-matrix lemma

`MusicConjectures.StepsOneTwo` counts the connected words of bits with a three-state automaton
read along the word (`st`), refined by the last bit into six states (`full`, moved by `Δ`). Here
that automaton is written as a Mathlib `DFA` (`stepsDFA`), and the general lemma
`DFA.isSolution_card_accepts` (`KnownResults.Combinatorics.Enumerative.TransferMatrix`) gives at
once that the count `runCount (n + 1)` follows a linear recurrence of order 6, that of the
characteristic polynomial of the transfer matrix (`runCount_succ_isSolution_transfer`). This is a
check that the general lemma reaches our case; the sharper order-3 tribonacci recurrence is
`runCount_isSolution`, proved in `StepsOneTwo` by hand.

Source of the method: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed. (2012), §4.7;
P. Raff, "Spanning trees in grid graphs", arXiv:0809.2551 (2008), Thm 6.1 and Cor 6.2, p. 10.
-/

@[expose] public section

namespace MusicConjectures.StepsOneTwo

instance : Fintype St :=
  ⟨{.conn, .split, .dead}, fun x => by cases x <;> simp⟩

/-- The automaton of `StepsOneTwo` as a Mathlib `DFA` on bits: states are a state of `st` and the
last bit, moves are `Δ`, it starts at `(conn, true)` (so that one bit gives `full [d]`) and
accepts the states `(conn, _)`. -/
def stepsDFA : DFA Bool (St × Bool) where
  step := Δ
  start := (.conn, true)
  accept := {x | x.1 = .conn}

instance : DecidablePred (· ∈ stepsDFA.accept) :=
  fun x => inferInstanceAs (Decidable (x.1 = .conn))

theorem stepsDFA_eval_of_ne_nil {w : List Bool} (hw : w ≠ []) : stepsDFA.eval w = full w := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton v d ih =>
    rw [DFA.eval_append_singleton]
    by_cases hv : v = []
    · subst hv
      cases d <;> decide
    · rw [ih hv, full_append v d hv]
      rfl

theorem eval_mem_accept_iff (w : List Bool) :
    stepsDFA.eval w ∈ stepsDFA.accept ↔ st (bw w) w.length = .conn := by
  by_cases hw : w = []
  · subst hw
    simp [stepsDFA, st]
  · rw [stepsDFA_eval_of_ne_nil hw]
    rfl

/-- `stepsDFA` accepts a word exactly when its state is `conn`. -/
theorem mem_accepts_iff (w : List Bool) :
    w ∈ stepsDFA.accepts ↔ st (bw w) w.length = .conn :=
  eval_mem_accept_iff w

/-- The words of `n` bits accepted by `stepsDFA` number `runCount (n + 1)`. -/
theorem card_accepts_stepsDFA (n : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool =>
      stepsDFA.eval (List.ofFn w) ∈ stepsDFA.accept).card = runCount (n + 1) := by
  rw [← card_words_conn n]
  refine Finset.card_bij (fun w _ => List.ofFn w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨mem_words.mpr (List.length_ofFn), ?_⟩
    have := (eval_mem_accept_iff _).mp hw.2
    rwa [List.length_ofFn] at this
  · intro w _ w' _ h
    exact List.ofFn_injective h
  · intro l hl
    rw [Finset.mem_filter, mem_words] at hl
    refine ⟨fun i => l[i.1]'(by omega), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (eval_mem_accept_iff _).mpr ?_⟩
      have hl' : List.ofFn (fun i : Fin n => l[i.1]'(by omega)) = l :=
        List.ext_getElem (by simp [hl.1]) fun i _ _ => by simp
      rw [hl', hl.1]
      exact hl.2
    · exact List.ext_getElem (by simp [hl.1]) fun i _ _ => by simp

/-- **The general transfer-matrix lemma reaches our count**: `runCount (n + 1)` follows the
linear recurrence of order 6 given by the characteristic polynomial of the transfer matrix of
`stepsDFA`. -/
theorem runCount_succ_isSolution_transfer :
    stepsDFA.transferMatrix.charpolyRecurrence.IsSolution fun n => (runCount (n + 1) : ℤ) := by
  have h := stepsDFA.isSolution_card_accepts
  simp only [card_accepts_stepsDFA] at h
  exact h

theorem stepsDFA_recurrence_order : stepsDFA.transferMatrix.charpolyRecurrence.order = 6 := rfl

end MusicConjectures.StepsOneTwo
