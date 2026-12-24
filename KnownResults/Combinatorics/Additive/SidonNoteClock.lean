module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import TauCeti.Combinatorics.Additive.Sidon.Singer

/-!
# Note clocks have large Sidon sets

For every `n ≥ 1` the note clock of `n` notes has a chord `S` in which no interval occurs twice,
with `n ≤ 8 |S| ^ 2`, so with at least `√n / (2 √2)` notes. There is no bound on `n`.

The proof goes from a small clock to a large one. Singer's theorem gives a Sidon set of `q + 1`
notes on the clock of `m = q ^ 2 + q + 1` notes, for a prime `q`. When `2 m ≤ n + 1`, number the notes of
the small clock from `0` to `m - 1` and read these numbers on the clock of `n` notes: no sum of two
of them reaches `n`, so equal sums on the large clock are equal sums of natural numbers, and then
equal sums on the small clock. Bertrand's postulate gives a prime `q` that is large enough.

* `Finset.IsBabaiSosSidon.image_val_cast`: from the clock of `m` notes to the clock of `n` notes;
* `ZMod.exists_isBabaiSosSidon_le_eight_mul_sq`: `n ≤ 8 |S| ^ 2` for some `S`;
* `ZMod.exists_isBabaiSosSidon_sqrt_le`: the weaker form `0.01 √n ≤ |S|`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Remarks 5.5–5.6 p. 107. The constant `8` is written here.
* B. Green, *100 open problems*, problem 31, for the question with `0.01 √n` in every finite abelian
  group.

## Lean: what exists

* Tau Ceti has Singer's theorem, `TauCeti.exists_perfect_difference_set`
  (`TauCeti/Combinatorics/Additive/Sidon/Singer.lean`, which cites Singer's paper), and the
  Erdős–Turán set (`TauCeti.isSidon_erdosTuranSet`), which gives `16` instead of `8` here.
-/

@[expose] public section

namespace Finset

/-- **From a small clock to a large one.** Number the notes of the clock of `m` notes from `0` to
`m - 1` and read the numbers on the clock of `n` notes. If `2 m ≤ n + 1`, a Sidon set in the sense
of Babai and Sós goes to a Sidon set with as many elements. -/
theorem IsBabaiSosSidon.image_val_cast {m n : ℕ} [NeZero m] (hmn : 2 * m ≤ n + 1)
    {A : Finset (ZMod m)} (hA : A.IsBabaiSosSidon) :
    (A.image fun a => (a.val : ZMod n)).IsBabaiSosSidon ∧
      #(A.image fun a => (a.val : ZMod n)) = #A := by
  have hm := NeZero.pos m
  have hinj {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b :=
    Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h) ha hb
  refine ⟨hA.image fun a _ b _ c _ d _ h => ?_, card_image_of_injective _ fun a b h => ?_⟩
  · have ha := a.val_lt
    have hb := b.val_lt
    have hc := c.val_lt
    have hd := d.val_lt
    have h' : a.val + b.val = c.val + d.val :=
      hinj (by omega) (by omega) (by push_cast; exact h)
    simpa using congrArg (Nat.cast : ℕ → ZMod m) h'
  · have ha := a.val_lt
    have hb := b.val_lt
    exact ZMod.val_injective m (hinj (by omega) (by omega) h)

end Finset

namespace ZMod

open Finset

/-- **Every note clock has a Sidon set of size at least `√n / (2 √2)`**, in the sense of Babai and
Sós: `n ≤ 8 |S| ^ 2`. -/
theorem exists_isBabaiSosSidon_le_eight_mul_sq (n : ℕ) [NeZero n] :
    ∃ S : Finset (ZMod n), S.IsBabaiSosSidon ∧ n ≤ 8 * #S ^ 2 := by
  have hn := NeZero.pos n
  rcases lt_or_ge n 13 with h13 | h13
  · interval_cases n <;> exact ⟨{0, 1}, by decide, by decide⟩
  -- `Q` is the largest number with `2 (Q ^ 2 + Q + 1) ≤ n + 1`.
  let P : ℕ → Prop := fun Q => 2 * (Q ^ 2 + Q + 1) ≤ n + 1
  obtain ⟨Q, hQ2, hQ, hQ'⟩ : ∃ Q, 2 ≤ Q ∧ P Q ∧ ¬ P (Q + 1) := by
    refine ⟨Nat.findGreatest P n, Nat.le_findGreatest (by omega) (by simp only [P]; omega),
      Nat.findGreatest_spec (m := 2) (by omega) (by simp only [P]; omega), fun h => ?_⟩
    have hle : Nat.findGreatest P n + 1 ≤ n := by
      generalize Nat.findGreatest P n = k at h
      simp only [P] at h
      nlinarith
    exact absurd (Nat.le_findGreatest hle h) (by omega)
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Q / 2) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨A, hAcard, hA, -⟩ := TauCeti.exists_perfect_difference_set (ZMod q)
  have hqQ : q ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [P] at hQ hQ'
  have hm : 2 * (Nat.card (ZMod q) ^ 2 + Nat.card (ZMod q) + 1) ≤ n + 1 := by
    rw [Nat.card_zmod]
    omega
  obtain ⟨hS, hcard⟩ := hA.isBabaiSosSidon.image_val_cast hm
  refine ⟨_, hS, ?_⟩
  rw [hcard, hAcard, Nat.card_zmod]
  have : (Q + 3) ^ 2 ≤ (2 * (q + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- Every note clock has a Sidon set in the sense of Babai and Sós with at least `0.01 √n`
elements. -/
theorem exists_isBabaiSosSidon_sqrt_le (n : ℕ) [NeZero n] :
    ∃ S : Finset (ZMod n), S.IsBabaiSosSidon ∧ 0.01 * √(n : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_le_eight_mul_sq n
  refine ⟨S, hS, ?_⟩
  have : √(n : ℝ) ≤ 100 * #S := Real.sqrt_le_iff.2 ⟨by positivity, by
    exact_mod_cast h.trans (by nlinarith [Nat.zero_le (#S ^ 2)])⟩
  linarith

end ZMod
