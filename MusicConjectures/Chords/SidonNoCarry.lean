module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Data.ZMod.Basic

/-!
# Sidon sets of words with small letters: no carries, and binary digits

A *word* here is a vector of natural numbers `ι → ℕ`, added letter by letter. A set of words is
a Sidon set in the sense of Babai and Sós when the sums of two of its words are all distinct, up
to the order of the two words (coding theory calls such a set a `B₂` code). Two elementary
links between words and the groups `(ℤ / n) ^ k`, used in
`notes/problems/green31-above-cube-root.md`:

1. **No carries** (`Finset.IsBabaiSosSidon.image_natCast_zmod`,
   `Finset.card_image_natCast_zmod`). If every letter is at most `b` and `2 b < n`, reducing the
   letters modulo `n` keeps a Sidon set a Sidon set, with as many elements: a sum of two letters
   is below `n`, so it is read off its class. With `b = 3` and `n = 8`
   (`Finset.IsBabaiSosSidon.image_natCast_zmod_eight`): a Sidon set of words over the letters
   `0, 1, 2, 3` of length `k` is a Sidon set of `(ℤ / 8) ^ k`.

2. **Binary digits** (`Finset.IsBabaiSosSidon.image_binaryDigits`). Writing each letter `x` as
   `a + 2 b` with `a = x % 2` and `b = x / 2` turns a Sidon set of words of length `k` into one
   of words of length `2 k` with as many elements; letters at most `3` become letters `0` and
   `1`. So an upper bound for Sidon sets of words of `0` and `1` of length `2 k` is one for words
   over `0, 1, 2, 3` of length `k` (`Finset.IsBabaiSosSidon.card_le_of_binary`).

Together: a Sidon set of `(ℤ / 8) ^ k` built without carries is never larger than the largest
Sidon set of words of `0` and `1` of length `2 k`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Def. 1.1 p. 102 (the notion).
* B. Lindström, *Determination of two vectors from the sum*, J. Combin. Theory 6 (1969), 402–407
  (words of `0` and `1` whose sums of two are distinct).
* I. Z. Ruzsa, *An infinite Sidon sequence*, J. Number Theory 68 (1998), 63–71, Lemma 2.2 (sums
  of digits without carries).
-/

@[expose] public section

namespace Chords

variable {ι : Type*}

/-- The binary digits of a word with letters `0, 1, 2, 3`: the word of the low digits `x i % 2`
followed by the word of the high digits `x i / 2`, so that `x i = x i % 2 + 2 * (x i / 2)`. -/
def binaryDigits (x : ι → ℕ) : ι ⊕ ι → ℕ :=
  Sum.elim (fun i => x i % 2) (fun i => x i / 2)

theorem binaryDigits_injective : Function.Injective (binaryDigits : (ι → ℕ) → ι ⊕ ι → ℕ) := by
  intro a c h
  funext i
  have hl : a i % 2 = c i % 2 := congrFun h (Sum.inl i)
  have hr : a i / 2 = c i / 2 := congrFun h (Sum.inr i)
  omega

/-- Letters at most `3` have binary digits `0` and `1`. -/
theorem binaryDigits_le_one {x : ι → ℕ} (hx : ∀ i, x i ≤ 3) (j : ι ⊕ ι) :
    binaryDigits x j ≤ 1 := by
  rcases j with i | i
  · have h : binaryDigits x (Sum.inl i) = x i % 2 := rfl
    rw [h]
    omega
  · have h : binaryDigits x (Sum.inr i) = x i / 2 := rfl
    have h3 := hx i
    rw [h]
    omega

end Chords

namespace Finset

variable {ι : Type*}

/-- **No carries.** If every letter of every word of a Sidon set `A` is at most `b`, and
`2 b < n`, then reducing the letters modulo `n` gives a Sidon set of `(ℤ / n) ^ ι`. -/
theorem IsBabaiSosSidon.image_natCast_zmod {n b : ℕ} [DecidableEq (ι → ZMod n)]
    {A : Finset (ι → ℕ)} (hA : IsBabaiSosSidon A) (hb : 2 * b < n)
    (hAb : ∀ x ∈ A, ∀ i, x i ≤ b) :
    IsBabaiSosSidon (A.image fun x i => (x i : ZMod n)) := by
  refine hA.image fun a ha c hc d hd e he h => ?_
  funext i
  have hi : ((a i + c i : ℕ) : ZMod n) = ((d i + e i : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_add]
    exact congrFun h i
  have h1 := hAb a ha i
  have h2 := hAb c hc i
  have h3 := hAb d hd i
  have h4 := hAb e he i
  have hi' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hi
  rw [Nat.mod_eq_of_lt (show a i + c i < n by omega),
    Nat.mod_eq_of_lt (show d i + e i < n by omega)] at hi'
  exact hi'

/-- Reducing modulo `n` words whose letters are below `n` loses no word. -/
theorem card_image_natCast_zmod {n b : ℕ} [DecidableEq (ι → ZMod n)] {A : Finset (ι → ℕ)}
    (hb : b < n) (hAb : ∀ x ∈ A, ∀ i, x i ≤ b) :
    #(A.image fun x i => (x i : ZMod n)) = #A := by
  refine card_image_of_injOn fun a ha c hc h => ?_
  funext i
  have hi : ((a i : ℕ) : ZMod n) = ((c i : ℕ) : ZMod n) := congrFun h i
  have h1 := hAb a (mem_coe.mp ha) i
  have h2 := hAb c (mem_coe.mp hc) i
  have hi' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hi
  rw [Nat.mod_eq_of_lt (show a i < n by omega), Nat.mod_eq_of_lt (show c i < n by omega)] at hi'
  exact hi'

/-- A Sidon set of words over the letters `0, 1, 2, 3` is, read modulo 8, a Sidon set of
`(ℤ / 8) ^ ι` with as many elements. -/
theorem IsBabaiSosSidon.image_natCast_zmod_eight [DecidableEq (ι → ZMod 8)]
    {A : Finset (ι → ℕ)} (hA : IsBabaiSosSidon A) (h3 : ∀ x ∈ A, ∀ i, x i ≤ 3) :
    IsBabaiSosSidon (A.image fun x i => (x i : ZMod 8)) ∧
      #(A.image fun x i => (x i : ZMod 8)) = #A :=
  ⟨hA.image_natCast_zmod (n := 8) (b := 3) (by norm_num) h3,
    card_image_natCast_zmod (n := 8) (b := 3) (by norm_num) h3⟩

/-- **Binary digits.** The binary digits of the words of a Sidon set form a Sidon set: equal sums
of the low digits and of the high digits give equal sums of the letters. -/
theorem IsBabaiSosSidon.image_binaryDigits [DecidableEq (ι ⊕ ι → ℕ)] {A : Finset (ι → ℕ)}
    (hA : IsBabaiSosSidon A) : IsBabaiSosSidon (A.image Chords.binaryDigits) := by
  refine hA.image fun a _ c _ d _ e _ h => ?_
  funext i
  have hl : a i % 2 + c i % 2 = d i % 2 + e i % 2 := congrFun h (Sum.inl i)
  have hr : a i / 2 + c i / 2 = d i / 2 + e i / 2 := congrFun h (Sum.inr i)
  have hg : (a + c) i = a i + c i := rfl
  have hg' : (d + e) i = d i + e i := rfl
  rw [hg, hg']
  omega

/-- A bound `M` on the Sidon sets of words of `0` and `1` indexed by `ι ⊕ ι` is a bound on the
Sidon sets of words over `0, 1, 2, 3` indexed by `ι`. -/
theorem IsBabaiSosSidon.card_le_of_binary {M : ℕ}
    (hM : ∀ T : Finset (ι ⊕ ι → ℕ), (∀ y ∈ T, ∀ j, y j ≤ 1) → IsBabaiSosSidon T → #T ≤ M)
    {A : Finset (ι → ℕ)} (hA : IsBabaiSosSidon A) (h3 : ∀ x ∈ A, ∀ i, x i ≤ 3) : #A ≤ M := by
  classical
  rw [← card_image_of_injective A Chords.binaryDigits_injective]
  refine hM _ (fun y hy j => ?_) hA.image_binaryDigits
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact Chords.binaryDigits_le_one (h3 x hx) j

end Finset
