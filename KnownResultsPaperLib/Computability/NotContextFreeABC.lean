module

public import KnownResultsPaperLib.Computability.ContextFreePumping
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# The language `aⁿ bⁿ cⁿ` is not context-free

Over the three-letter alphabet `Fin 3` (letters `0`, `1`, `2` for `a`, `b`, `c`), the language
`Language.anbncn` of words made of `n` letters `0`, then `n` letters `1`, then `n` letters `2`,
is not context-free (`Language.not_isContextFree_anbncn`).

The proof uses the pumping lemma (`Language.IsContextFree.pumping`,
`ContextFreePumping.lean`). For `aᵖ bᵖ cᵖ`, pumping down (`i = 0`)
must remove as many letters of each kind, so `u v` holds both an `a` and a `c`; the window
`u w v` then spans all `p` letters `b`, and is longer than `p`.

Musical reading: context-free harmony grammars can nest (one prolongation inside another) but
cannot match three equal-length parts.

**Sources.** J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
Computation* (Addison-Wesley, 1979), Example 6.1, p. 127.
-/

@[expose] public section

namespace Language

variable {T : Type*}

/-- The language `{aⁿ bⁿ cⁿ}` over `Fin 3`: `n` letters `0`, then `n` letters `1`, then `n`
letters `2`. -/
def anbncn : Language (Fin 3) :=
  {w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2}

theorem mem_anbncn {w : List (Fin 3)} :
    w ∈ anbncn ↔ ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 :=
  Iff.rfl

private lemma count_sum (s : List (Fin 3)) : s.count 0 + s.count 1 + s.count 2 = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => fin_cases a <;> simp <;> omega

private lemma count_block (n : ℕ) (k : Fin 3) :
    (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n (2 : Fin 3)).count k = n := by
  fin_cases k <;> simp [List.count_replicate]

/-- A word of `anbncn` has as many letters of each kind. -/
private lemma count_eq_of_mem {w : List (Fin 3)} (hw : w ∈ anbncn) (k : Fin 3) :
    w.count k = w.count 0 := by
  obtain ⟨n, rfl⟩ := hw
  rw [count_block, count_block]

/-- **`{aⁿ bⁿ cⁿ}` is not context-free** (Hopcroft and Ullman 1979, Example 6.1, p. 127). -/
theorem not_isContextFree_anbncn : ¬ anbncn.IsContextFree := by
  intro h
  obtain ⟨p, hp⟩ := h.pumping
  set z := List.replicate (p + 1) 0 ++ List.replicate (p + 1) 1 ++ List.replicate (p + 1) (2 : Fin 3)
  have hz : z ∈ anbncn := ⟨p + 1, rfl⟩
  obtain ⟨x, u, w, v, y, hzeq, huv, hlen, hpump⟩ := hp z hz (by simp [z]; omega)
  have h0 := hpump 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at h0
  -- counts of `u ++ v` are all equal, and positive
  have hcz : ∀ k, z.count k = p + 1 := count_block (p + 1)
  have hsplit : ∀ k, z.count k = (x ++ w ++ y).count k + (u ++ v).count k := by
    intro k; rw [hzeq]; simp only [List.count_append]; omega
  have huv0 : ∀ k, (u ++ v).count k = (u ++ v).count 0 := by
    intro k
    have h1 := hsplit k; have h2 := hsplit 0
    rw [hcz] at h1 h2
    have h3 := count_eq_of_mem h0 k
    omega
  have hpos : 0 < (u ++ v).count 0 := by
    have hs := count_sum (u ++ v)
    have hl : 0 < (u ++ v).length := List.length_pos_iff.mpr huv
    rw [huv0 1, huv0 2] at hs
    omega
  have hmem0 : (0 : Fin 3) ∈ u ++ w ++ v := by
    have := List.count_pos_iff.mp hpos
    simp only [List.mem_append] at this ⊢; tauto
  have hmem2 : (2 : Fin 3) ∈ u ++ w ++ v := by
    have := List.count_pos_iff.mp (huv0 2 ▸ hpos)
    simp only [List.mem_append] at this ⊢; tauto
  -- `z` is sorted, so the letters `1` all lie in the window `u ++ w ++ v`
  set s := u ++ w ++ v
  have hsorted : z.Pairwise (· ≤ ·) := by
    simp [z, List.pairwise_append, List.pairwise_replicate, List.mem_replicate]
  have hz' : z = x ++ s ++ y := by rw [hzeq]; simp only [s, List.append_assoc]
  rw [hz', List.pairwise_append, List.pairwise_append] at hsorted
  obtain ⟨⟨_, _, hxs⟩, _, hxsy⟩ := hsorted
  have hx1 : x.count 1 = 0 := by
    refine List.count_eq_zero.mpr fun hx => ?_
    have := hxs 1 hx 0 hmem0
    exact absurd this (by decide)
  have hy1 : y.count 1 = 0 := by
    refine List.count_eq_zero.mpr fun hy => ?_
    have := hxsy 2 (List.mem_append_right _ hmem2) 1 hy
    exact absurd this (by decide)
  have hs1 : s.count 1 = p + 1 := by
    have := hcz 1
    rw [hz'] at this; simp only [List.count_append] at this; omega
  have hs0 : 0 < s.count 0 := List.count_pos_iff.mpr hmem0
  have hs2 : 0 < s.count 2 := List.count_pos_iff.mpr hmem2
  have := count_sum s
  omega

end Language
