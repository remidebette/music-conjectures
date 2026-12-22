module

public import MusicConjectures.Chords.SandpileH2Chain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Finset.Nat

/-!
# H₂: the types of the torus levels, raised, have the shape H₂ asks for

`notes/problems/sandpile-tonnetz.md` states Conjecture H₂: for a generating pair of an abelian
3-group of rank two and order `3^n`, the 3-part of the triads' sandpile group has type
`(n + 1, n, n, n − 1, n − 1)` followed by a tail of smaller parts in which each value occurs a
multiple of six times, and the notes' group the same tail after `(n + 1, n, n − 1, n − 1, n − 1)`.

`notes/problems/sandpile-h2-torus.md` gives the types at the level `a ≥ 2` of the Tonnetz torus
(its Result, and its Theorem for odd levels): the head above with `n = a`, then for
`ℓ = 1, …, ⌊a/2⌋ − 1` the values `a − 2ℓ` and `a − 2ℓ − 1`, `2·3^ℓ` times each, and at odd `a`
also `2·3^⌊a/2⌋` parts equal to 1 (`Sandpile.torusTail`). `notes/problems/sandpile-h2-pairs.md`
raises every part by `n − m` (`m` the valuation of the lattice of relations). This file checks
the arithmetic of that last step:

* `Sandpile.branchOrder a` is `d_a` (`3^(a/2)` for even `a`, `2·3^((a−1)/2)` for odd `a`), the
  order of `g^φ − 1` on each branch; it is monotone, `d_(a+2) = 3 d_a`, and a step that keeps
  the valuation `m` has `d_m < 2 d_(v₁)` (`Sandpile.branchOrder_lt_two_mul`, the condition of
  Propositions 1–2 of the pairs note).
* `Sandpile.card_triadHead_add_torusTail`: the torus level `a` has `2 d_a − 1` parts, the count
  of Proposition 3 of the pairs note.
* `Sandpile.isH2Tail_map_add_torusTail`: the torus tail at level `a`, raised by `k`, is a tail
  as H₂ asks at `n = a + k`: every value is at least 1 and below `n − 1`, and occurs a multiple
  of six times.
* `Sandpile.card_torsionBy_chain_triads`, `…_notes`: along a chain of steps
  (`Sandpile.card_torsionBy_chain_eq_typeCount`) from a group with the counts of the torus
  level `a`, the group after `k` steps has the counts of `head (a + k)` plus that raised tail.

Ours (elementary). The types at the torus levels and the steps are the hypotheses: they are
the content of the two notes, still on paper (`notes/problems/sandpile-h2-lean.md`).
-/

@[expose] public section

open AddSubgroup Multiset

namespace Sandpile

/-- `d_a`: `3^(a/2)` for even `a`, `2·3^((a−1)/2)` for odd `a`. -/
def branchOrder (a : ℕ) : ℕ := if Even a then 3 ^ (a / 2) else 2 * 3 ^ (a / 2)

theorem branchOrder_add_two (a : ℕ) : branchOrder (a + 2) = 3 * branchOrder a := by
  unfold branchOrder
  have h : (a + 2) / 2 = a / 2 + 1 := by omega
  simp only [Nat.even_add, even_two, iff_true, h, pow_succ]
  split_ifs <;> ring

theorem branchOrder_pos (a : ℕ) : 0 < branchOrder a := by
  unfold branchOrder; split_ifs <;> positivity

theorem branchOrder_le_succ (a : ℕ) : branchOrder a ≤ branchOrder (a + 1) := by
  unfold branchOrder
  rcases Nat.even_or_odd a with h | h
  · have h' : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
    have : (a + 1) / 2 = a / 2 := by obtain ⟨r, rfl⟩ := h; omega
    simp only [h, h', this, ↓reduceIte]; omega
  · have h' : Even (a + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h
    have : (a + 1) / 2 = a / 2 + 1 := by obtain ⟨r, rfl⟩ := h; omega
    simp only [Nat.not_even_iff_odd.2 h, h', this, ↓reduceIte, pow_succ]; omega

theorem branchOrder_mono : Monotone branchOrder :=
  monotone_nat_of_le_succ branchOrder_le_succ

/-- A step whose larger lattice keeps the valuation `m` (`v₂ = m ≤ v₁`) has
`d_(v₂) < 2 d_(v₁)`: Proposition 4 of the pairs note. -/
theorem branchOrder_lt_two_mul {m v₁ : ℕ} (h : m ≤ v₁) :
    branchOrder m < 2 * branchOrder v₁ := by
  have := branchOrder_mono h
  have := branchOrder_pos v₁
  omega

/-- The head of the triads' type at order `3^n`: `(n + 1, n, n, n − 1, n − 1)`. -/
def triadHead (n : ℕ) : Multiset ℕ := {n + 1, n, n, n - 1, n - 1}

/-- The head of the notes' type at order `3^n`: `(n + 1, n, n − 1, n − 1, n − 1)`. -/
def noteHead (n : ℕ) : Multiset ℕ := {n + 1, n, n - 1, n - 1, n - 1}

/-- The tail at the torus level `a`: for `ℓ = 1, …, ⌊a/2⌋ − 1`, `2·3^ℓ` parts `a − 2ℓ` and
`2·3^ℓ` parts `a − 2ℓ − 1`; at odd `a`, also `2·3^⌊a/2⌋` parts equal to 1. -/
def torusTail (a : ℕ) : Multiset ℕ :=
  (∑ l ∈ Finset.Ico 1 (a / 2),
      (replicate (2 * 3 ^ l) (a - 2 * l) + replicate (2 * 3 ^ l) (a - 2 * l - 1))) +
    if Even a then 0 else replicate (2 * 3 ^ (a / 2)) 1

private theorem sum_Ico_four_mul_pow (h : ℕ) (hh : 1 ≤ h) :
    ∑ l ∈ Finset.Ico 1 h, 4 * 3 ^ l + 6 = 2 * 3 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ h hh ih =>
    rw [Finset.sum_Ico_succ_top hh, add_right_comm, ih, pow_succ]; ring

/-- The torus level `a ≥ 2` has `2 d_a − 1` parts: the count of Proposition 3 of the pairs
note, so no part equal to 1 is added along a chain of steps that keeps the valuation. -/
theorem card_triadHead_add_torusTail {a : ℕ} (ha : 2 ≤ a) :
    Multiset.card (triadHead a + torusTail a) = 2 * branchOrder a - 1 := by
  have hsum := sum_Ico_four_mul_pow (a / 2) (by omega)
  have hcard : Multiset.card (∑ l ∈ Finset.Ico 1 (a / 2),
      (replicate (2 * 3 ^ l) (a - 2 * l) + replicate (2 * 3 ^ l) (a - 2 * l - 1))) =
      ∑ l ∈ Finset.Ico 1 (a / 2), 4 * 3 ^ l := by
    rw [Multiset.card_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Multiset.card_add, Multiset.card_replicate]; ring
  simp only [torusTail, triadHead, branchOrder, Multiset.card_add, hcard, Multiset.insert_eq_cons,
    Multiset.card_cons, Multiset.card_singleton]
  split_ifs <;> simp <;> omega

/-- The same count for the notes. -/
theorem card_noteHead_add_torusTail {a : ℕ} (ha : 2 ≤ a) :
    Multiset.card (noteHead a + torusTail a) = 2 * branchOrder a - 1 := by
  rw [← card_triadHead_add_torusTail ha]
  simp [noteHead, triadHead]

/-- A tail as H₂ asks at order `3^n`: every part is at least 1 and below `n − 1`, and each
value occurs a multiple of six times. -/
def IsH2Tail (n : ℕ) (t : Multiset ℕ) : Prop :=
  ∀ x ∈ t, 1 ≤ x ∧ x < n - 1 ∧ 6 ∣ t.count x

theorem mem_torusTail {a x : ℕ} (ha : 2 ≤ a) (hx : x ∈ torusTail a) : 1 ≤ x ∧ x + 2 ≤ a := by
  unfold torusTail at hx
  rw [Multiset.mem_add] at hx
  rcases hx with hx | hx
  · obtain ⟨l, hl, hx⟩ := Multiset.mem_sum.1 hx
    rw [Finset.mem_Ico] at hl
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx <;> rw [Multiset.eq_of_mem_replicate hx] <;> omega
  · split_ifs at hx with ha'
    · simp at hx
    · rw [Multiset.eq_of_mem_replicate hx]
      have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 ha')
      omega

theorem six_dvd_count_torusTail (a x : ℕ) (ha : 2 ≤ a) : 6 ∣ (torusTail a).count x := by
  unfold torusTail
  rw [Multiset.count_add, Multiset.count_sum']
  refine dvd_add (Finset.dvd_sum fun l hl => ?_) ?_
  · rw [Finset.mem_Ico] at hl
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    have : 6 ∣ 2 * 3 ^ l := by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact ⟨3 ^ l', by ring⟩
    split_ifs <;> simp [this, dvd_add]
  · split_ifs
    · simp
    · rw [Multiset.count_replicate]
      obtain ⟨l', hl'⟩ : ∃ l', a / 2 = l' + 1 := ⟨a / 2 - 1, by omega⟩
      split_ifs
      · exact ⟨3 ^ l', by rw [hl']; ring⟩
      · simp

/-- **The raised torus tail has the shape of H₂.** -/
theorem isH2Tail_map_add_torusTail {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    IsH2Tail (a + k) ((torusTail a).map (· + k)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  have := mem_torusTail ha hx
  refine ⟨by omega, by omega, ?_⟩
  rw [Multiset.count_map_eq_count' _ _ (add_left_injective k)]
  exact six_dvd_count_torusTail a x ha

theorem triadHead_map_add {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (triadHead n).map (· + k) = triadHead (n + k) := by
  simp only [triadHead, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    show n - 1 + k = n + k - 1 by omega, add_right_comm n 1 k]

theorem noteHead_map_add {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (noteHead n).map (· + k) = noteHead (n + k) := by
  simp only [noteHead, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    show n - 1 + k = n + k - 1 by omega, add_right_comm n 1 k]

theorem zero_notMem_add_torusTail {a : ℕ} (ha : 2 ≤ a) {h : Multiset ℕ}
    (hh : ∀ x ∈ h, a - 1 ≤ x) : 0 ∉ h + torusTail a := by
  intro h0
  rcases Multiset.mem_add.1 h0 with h0 | h0
  · have := hh 0 h0; omega
  · have := (mem_torusTail ha h0).1; omega

/-- **The triads, along a chain of steps.** If level `0` has the counts of the torus level
`a ≥ 2`, then after `k` steps (onto, kernel the 3-torsion, as many parts) the counts are those of
`triadHead (a + k)` followed by a tail as H₂ asks. -/
theorem card_torsionBy_chain_triads (Q : ℕ → Type*) [∀ i, AddCommGroup (Q i)]
    (f : ∀ i, Q (i + 1) →+ Q i) (hf : ∀ i, Function.Surjective (f i))
    (hker : ∀ i, (f i).ker = torsionBy (Q (i + 1)) (3 : ℕ))
    (hp : ∀ i, Nat.card (torsionBy (Q (i + 1)) (3 : ℕ)) = Nat.card (torsionBy (Q i) (3 : ℕ)))
    {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ j, Nat.card (torsionBy (Q 0) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (triadHead a + torusTail a) j) (k : ℕ) :
    ∃ t, IsH2Tail (a + k) t ∧ ∀ j,
      Nat.card (torsionBy (Q k) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (triadHead (a + k) + t) j := by
  have hl : 0 ∉ triadHead a + torusTail a :=
    zero_notMem_add_torusTail ha (by simp [triadHead]; omega)
  refine ⟨(torusTail a).map (· + k), isH2Tail_map_add_torusTail ha k, fun j => ?_⟩
  rw [card_torsionBy_chain_eq_typeCount Q 3 f hf hker hp hl h0, Multiset.map_add,
    triadHead_map_add (by omega)]

/-- **The notes, along a chain of steps**: the same with `noteHead`. -/
theorem card_torsionBy_chain_notes (Q : ℕ → Type*) [∀ i, AddCommGroup (Q i)]
    (f : ∀ i, Q (i + 1) →+ Q i) (hf : ∀ i, Function.Surjective (f i))
    (hker : ∀ i, (f i).ker = torsionBy (Q (i + 1)) (3 : ℕ))
    (hp : ∀ i, Nat.card (torsionBy (Q (i + 1)) (3 : ℕ)) = Nat.card (torsionBy (Q i) (3 : ℕ)))
    {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ j, Nat.card (torsionBy (Q 0) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead a + torusTail a) j) (k : ℕ) :
    ∃ t, IsH2Tail (a + k) t ∧ ∀ j,
      Nat.card (torsionBy (Q k) ((3 ^ j : ℕ) : ℤ)) = typeCount 3 (noteHead (a + k) + t) j := by
  have hl : 0 ∉ noteHead a + torusTail a :=
    zero_notMem_add_torusTail ha (by simp [noteHead]; omega)
  refine ⟨(torusTail a).map (· + k), isH2Tail_map_add_torusTail ha k, fun j => ?_⟩
  rw [card_torsionBy_chain_eq_typeCount Q 3 f hf hker hp hl h0, Multiset.map_add,
    noteHead_map_add (by omega)]

end Sandpile
