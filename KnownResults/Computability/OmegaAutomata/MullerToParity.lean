module

public import KnownResults.Computability.OmegaAutomata.LatestAppearance
public import KnownResults.Computability.OmegaAutomata.UltimatelyPeriodic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# From a Muller condition to a deterministic parity automaton

**`DFA.exists_parityLanguage_eq_muller`** (target 3.1 of the Tau Ceti roadmap 3371,
`notes/known/roadmap-3371/`). For a finite automaton `A` with `n` states and a family `F` of sets
of states, there is a deterministic parity automaton with at most `(n + 1)!` states and
priorities between `1` and `2 n` that accepts exactly the words whose run visits infinitely often
a set of states in `F`.

The automaton runs `A` together with the latest appearance record of its states (a list of all
`n` states, the most recent first); the priority of a pair is the one of
`OmegaAutomata.parityWins_latestAppearance_iff`, which proves the two conditions agree. There are
`n · n!` pairs, at most `(n + 1)!`.

## Source

T. Wilke, *ω-Automata*, https://arxiv.org/abs/1609.03062, §4.5 p. 12 and Theorem 5 p. 13 (a
Muller automaton with `n` states gives a parity automaton with `(n + 1)!` states and at most `2 n`
priorities), as the roadmap cites it. The statement is the roadmap's (Brett Koonce, Apache-2.0);
the proof is ours.
-/

@[expose] public section

open Filter OmegaAutomata

namespace DFA

universe u v

/-- **Target 3.1 of roadmap 3371.** For a finite automaton `A` with `n` states and a family `F`
of sets of states, there is a deterministic parity automaton with at most `(n + 1)!` states and
priorities between `1` and `2 * n` that accepts exactly the words whose run visits, infinitely
often, a set of states belonging to `F`. -/
theorem exists_parityLanguage_eq_muller {α : Type u} {σ : Type v} [Finite σ] (A : DFA α σ)
    (F : Set (Set σ)) :
    ∃ (σ' : Type v) (_ : Finite σ') (A' : DFA α σ') (Ω' : σ' → ℕ),
      Nat.card σ' ≤ (Nat.card σ + 1).factorial ∧ (∀ q, Ω' q ∈ Set.Icc 1 (2 * Nat.card σ)) ∧
        parityLanguage A' Ω' = {x | {q | ∃ᶠ n in atTop, dfaRun A x n = q} ∈ F} := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let L : List σ := Finset.univ.toList
  let S : Finset (List σ) := L.permutations.toFinset
  have memS : ∀ r, r ∈ S ↔ r.Perm L := fun r => by simp [S, List.mem_permutations]
  have memr : ∀ r, r ∈ S → ∀ q, q ∈ r := fun r hr q =>
    (List.Perm.mem_iff ((memS r).1 hr)).2 (by simp [L])
  have hlen : ∀ r, r ∈ S → r.length = Nat.card σ := fun r hr => by
    rw [((memS r).1 hr).length_eq, Finset.length_toList, Finset.card_univ,
      Nat.card_eq_fintype_card]
  -- run `A` and move the state read to the front of the record
  let step' : σ × S → α → σ × S := fun p a =>
    (A.step p.1 a, ⟨p.1 :: p.2.1.erase p.1, (memS _).2
      ((List.perm_cons_erase (memr _ p.2.2 p.1)).symm.trans ((memS _).1 p.2.2))⟩)
  let A' : DFA α (σ × S) :=
    { step := step', start := (A.start, ⟨L, (memS L).2 (List.Perm.refl L)⟩), accept := ∅ }
  let pr : σ → List σ → ℕ := fun q r =>
    if {b | b ∈ r.take (r.idxOf q + 1)} ∈ F then 2 * r.idxOf q + 2 else 2 * r.idxOf q + 1
  refine ⟨σ × S, inferInstance, A', fun p => pr p.1 p.2.1, ?_, ?_, ?_⟩
  · -- `n · n!` states
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := S), Fintype.card_coe,
      Nat.factorial_succ]
    have : S.card ≤ (Nat.card σ).factorial := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_permutations, Finset.length_toList, Finset.card_univ,
        Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_left _ this).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · -- priorities between `1` and `2 n`
    rintro ⟨q, r, hr⟩
    have hq : r.idxOf q < Nat.card σ := hlen r hr ▸ List.idxOf_lt_length_of_mem (memr r hr q)
    simp only [Set.mem_Icc, pr]
    split_ifs <;> omega
  · ext x
    let s : ℕ → σ := dfaRun A x
    let r : ℕ → List σ := fun k => (dfaRun A' x k).2.1
    have hfst : ∀ k, (dfaRun A' x k).1 = s k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [dfaRun_succ, show s (k + 1) = A.step (s k) (x k) from dfaRun_succ A x k, ← ih]
    have hr : ∀ k, r (k + 1) = s k :: (r k).erase (s k) := fun k => by
      simp only [r]; rw [dfaRun_succ, ← hfst k]
    have hr₀ : (r 0).Nodup ∧ ∀ b, b ∈ r 0 :=
      ⟨Finset.nodup_toList _, fun b => by simp [r, dfaRun_zero, A', L]⟩
    have hfun : (fun n => pr (dfaRun A' x n).1 (dfaRun A' x n).2.1) = fun k => pr (s k) (r k) :=
      funext fun n => by rw [hfst n]
    show ParityWins 0 (fun n => pr (dfaRun A' x n).1 (dfaRun A' x n).2.1) ↔ _
    rw [hfun]
    exact parityWins_latestAppearance_iff F s r hr₀ hr

end DFA
