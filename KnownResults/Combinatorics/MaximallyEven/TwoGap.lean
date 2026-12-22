/-
Copyright the contributors to TauCetiProject/TauCetiRoadmap.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.
-/
module

public import TauCeti.Dynamics.Rotation.ThreeGap.ContFract
public import Mathlib.Tactic.IntervalCases

/-!
# Two step sizes exactly at the semiconvergent denominators

Stack `N` copies of an irrational generator `α` (in turns, so `α = log₂ 3/2` for the fifth) and
take the points `{k α}`, `0 ≤ k < N`, on the circle. By the three-gap theorem the arcs between
them take at most three lengths; `card_toFinset_gaps_eq_two_iff` says they take exactly two (the
scale is *well-formed*, with a large and a small step) exactly when, for some `k`,
`qₖ < N ≤ qₖ₊₁` and `N ≡ qₖ₋₁ (mod qₖ)`, where `qₖ` are the denominators of the convergents of
`α` (Tau Ceti's `Real.convDen`, with `q₋₁ = 0`). Equivalently, `N ≥ 2` is a denominator
`qₖ₋₁ + j qₖ`, `1 ≤ j ≤ aₖ₊₁`, of a convergent or semiconvergent of `α`. For the fifth these are
`2, 3, 5, 7, 12, 17, 29, 41, 53, …`: the pentatonic, diatonic and chromatic scales among them.
The statement holds for every `N`: for `N ≤ 1` there is at most one arc and no `k` qualifies.

Sources:

* V. T. Sós, *On the distribution mod 1 of the sequence nα*, Ann. Univ. Sci. Budapest. Eötvös
  Sect. Math. 1 (1958) 127–134: Thm I pp. 128–129; the lengths (4.1) p. 131; the longest arc
  vanishes exactly when `N + 1 = s_{ν+1}`, (4.2) p. 132; §5 p. 132 identifies the `s_ν` as the
  denominators of the convergents and intermediate convergents. Her `N` leaves out the point `0`,
  so she has `N + 1` points where we have `N`.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*, Enseign.
  Math. 44 (1998) 103–132, author copy https://www.irif.fr/~berthe/Articles/3d.pdf, theorem p. 11
  and its precise form p. 12 (pages of the author copy): two lengths exactly when
  `n + 1 = (m + 1) qₖ + qₖ₋₁` with `1 ≤ m ≤ cₖ₊₁`, for the `n + 1` points `i α`, `0 ≤ i ≤ n`;
  equivalent to the statement here.
* The musical case: E. Clader and V. Jelmyer, *The two-step property and the mathematics of
  musical scale size*, https://arxiv.org/abs/2512.09956v2, Thm 1 p. 2 (for `α = log₂ 3`,
  `n ≥ 2`), whose Remark 2 p. 2 credits N. Carey and D. Clampitt, *Aspects of well-formed
  scales*, Music Theory Spectrum 11 (1989).

The proof is copied, with only its namespace and imports changed, from the Tau Ceti roadmap pull
request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456 (*Maximally even sets and
well-formed scales*, by Brett Koonce, file `Suggested.lean` at commit `f330626`, Apache-2.0;
`notes/known/roadmap-3456/`), which proved it from Tau Ceti's three-gap theorem
(`TauCeti.Dynamics.Rotation.ThreeGap`) in five steps: two lengths exactly when the two return
indices add up to `N`; that sum below `q₁` and between consecutive convergent denominators; then a
congruence.
-/

@[expose] public section

noncomputable section

namespace MaximallyEven

open Finset

section TwoGap

open TauCeti.Rotation

variable {α : ℝ} {N : ℕ}

/-- 4.2, step 1: for irrational `α` and `N ≥ 2`, two gap lengths exactly when `r⁺ + r⁻ = N`. -/
private theorem card_toFinset_gaps_eq_two_iff_add (hα : Irrational α) (hN : 2 ≤ N) :
    (gaps α N).toFinset.card = 2 ↔ returnPos α N + returnNeg α N = N := by
  have hc := card_orbitFract_of_irrational hα N
  have h1 := returnPos_lt α (N := N) (by omega)
  have h2 := returnNeg_lt α (N := N) (by omega)
  have h3 := le_returnPos_add_returnNeg (α := α) (N := N) (by omega)
  have hp := etaPos_pos (α := α) (N := N) (by omega)
  have hn := etaNeg_pos α N
  have hne := etaPos_ne_etaNeg hα N
  rw [hc] at h3
  rw [gaps_eq_replicate_add (by omega), hc, Multiset.toFinset_add, Multiset.toFinset_add,
    Multiset.toFinset_replicate, Multiset.toFinset_replicate, Multiset.toFinset_replicate,
    ite_eq_right_of_eq_false _ _ (by simp; omega),
    ite_eq_right_of_eq_false _ _ (by simp; omega)]
  split_ifs with h0
  · simp [card_pair hne]; omega
  · have h4 : etaPos α N + etaNeg α N ∉ ({etaPos α N} ∪ {etaNeg α N} : Finset ℝ) := by
      simp only [mem_union, mem_singleton, not_or]; constructor <;> intro h <;> linarith
    rw [card_union_of_disjoint (disjoint_singleton_right.2 h4), union_comm, card_singleton,
      ← insert_eq, card_pair hne.symm]
    omega

/-- 4.2, step 2: for irrational `α` and `2 ≤ N ≤ q₁`, the return indices add up to `N`. -/
private theorem returnPos_add_returnNeg_of_le_convDen_one (hα : Irrational α) (h2 : 2 ≤ N)
    (hN : N ≤ α.convDen 1) : returnPos α N + returnNeg α N = N := by
  have h := Real.not_terminatedAt_of_convDen_lt (n := 0) (ξ := α)
    (by rw [Real.convDen_zero, zero_add]; omega)
  have hf := Real.abs_convErr_pos h
  have hq := Real.abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
  rw [Real.convErr_zero, abs_of_nonneg (Int.fract_nonneg α)] at hf hq
  have hf1 : Int.fract α * α.convDen 1 ≤ 1 := by
    nlinarith [abs_nonneg (α.convErr 1), Real.cast_convDen_pos α 0]
  have hpt : ∀ n < N, Int.fract (n * α) = n * Int.fract α := fun n hn => by
    refine Int.fract_eq_iff.2 ⟨by positivity, ?_, n * ⌊α⌋, ?_⟩
    · have : (n : ℝ) + 1 ≤ α.convDen 1 := by exact_mod_cast (show n + 1 ≤ α.convDen 1 by omega)
      nlinarith
    · push_cast
      rw [← mul_sub, Int.self_sub_fract]
  have hpos := etaPos_eq_of_forall_le (α := α) (N := N) (n₀ := 1) (by omega) (by simp)
    hf.ne' fun n hn hnN => by
      rw [hpt n hnN]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hr : returnPos α N = 1 :=
    ((eq_returnPos_iff (by rw [card_orbitFract_of_irrational hα]; omega)).2
      (by simpa using hpos.symm)).symm
  have := returnNeg_lt α (N := N) (by omega)
  have := le_returnPos_add_returnNeg (α := α) (N := N)
    (by rw [card_orbitFract_of_irrational hα]; omega)
  rw [card_orbitFract_of_irrational hα] at this
  omega

/-- 4.2, step 3: for `qₖ₊₁ < N ≤ qₖ₊₂`, the return indices add up to `qₖ + (m + 1) qₖ₊₁`. -/
private theorem returnPos_add_returnNeg_of_convDen_lt {k : ℕ} (hk : α.convDen (k + 1) < N)
    (hN : N ≤ α.convDen (k + 2)) :
    returnPos α N + returnNeg α N = α.convDen k +
      ((N - 1 - α.convDen k) / α.convDen (k + 1) + 1) * α.convDen (k + 1) := by
  rcases k.even_or_odd with he | ho
  · rw [returnPos_eq_convDen_add_mul_of_even hk hN he, returnNeg_eq_convDen_succ_of_even hk hN he]
    ring
  · rw [returnPos_eq_convDen_succ_of_odd hk hN ho, returnNeg_eq_convDen_add_mul_of_odd hk hN ho]
    ring

/-- 4.2, step 4: for `P ≤ Q < N`, `N = P + (⌊(N − 1 − P)/Q⌋ + 1) Q` iff `N ≡ P (mod Q)`. -/
private theorem add_succ_div_mul_eq_iff_mod_eq {P Q N : ℕ} (hPQ : P ≤ Q) (hQ : Q < N)
    (hQ0 : 0 < Q) : P + ((N - 1 - P) / Q + 1) * Q = N ↔ N % Q = P % Q := by
  constructor
  · intro h; rw [← h, Nat.add_mul_mod_self_right]
  · intro h
    obtain ⟨j, hj⟩ : Q ∣ N - P := (Nat.modEq_iff_dvd' (by omega)).1 h.symm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by rcases j with _ | j <;> simp_all; omega⟩
    have hj' : N - P = i * Q + Q := by rw [hj]; ring
    have hm : (N - 1 - P) / Q = i :=
      Nat.div_eq_of_lt_le (by omega) (by rw [add_one_mul]; omega)
    rw [hm, add_one_mul]
    omega

/-- 4.2, step 5: for irrational `α` and `N ≥ 2` there is `k` with `qₖ < N ≤ qₖ₊₁`. -/
private theorem exists_convDen_lt_and_le_convDen_succ (hα : Irrational α) (hN : 2 ≤ N) :
    ∃ k, α.convDen k < N ∧ N ≤ α.convDen (k + 1) := by
  have hex : ∃ n, N ≤ α.convDen (n + 1) :=
    ⟨N, (Real.strictMono_convDen_succ hα).le_apply.trans' (by omega)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · rw [Real.convDen_zero]; omega
  · exact not_le.1 (Nat.find_min hex (by omega))

/-- 4.2 **Two step sizes exactly at the semiconvergent denominators** (Carey–Clampitt). For
irrational `α`, the `N` points `{k α}`, `0 ≤ k < N`, cut the circle into arcs of exactly two
lengths if and only if, for some `k`, `qₖ < N ≤ qₖ₊₁` and `N ≡ qₖ₋₁ (mod qₖ)`, that is, `N ≥ 2`
is a denominator `qₖ₋₁ + j qₖ` (`1 ≤ j ≤ aₖ₊₁`) of a convergent or semiconvergent of `α` (with
`q₋₁ = 0`; at `k = 0` the congruence modulo `q₀ = 1` is no condition). A consequence of Tau Ceti,
proved here. -/
theorem card_toFinset_gaps_eq_two_iff (hα : Irrational α) (N : ℕ) :
    (TauCeti.Rotation.gaps α N).toFinset.card = 2 ↔
      ∃ k : ℕ, α.convDen k < N ∧ N ≤ α.convDen (k + 1) ∧
        N % α.convDen k = α.convDen (k - 1) % α.convDen k := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp [gaps_zero]
    · simp only [gaps_one, Multiset.toFinset_singleton, card_singleton, OfNat.one_ne_ofNat,
        false_iff, not_exists, not_and]
      intro k hk; have := Real.convDen_pos α k; omega
  rw [card_toFinset_gaps_eq_two_iff_add hα hN]
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := exists_convDen_lt_and_le_convDen_succ hα hN
    refine ⟨k, hk1, hk2, ?_⟩
    rcases k with _ | k
    · simp [Real.convDen_zero, Nat.mod_one]
    · rw [returnPos_add_returnNeg_of_convDen_lt hk1 hk2] at h
      simpa using (add_succ_div_mul_eq_iff_mod_eq (Real.monotone_convDen α k.le_succ) hk1
        (Real.convDen_pos α _)).1 h
  · rintro ⟨k, hk1, hk2, hmod⟩
    rcases k with _ | k
    · exact returnPos_add_returnNeg_of_le_convDen_one hα hN hk2
    · rw [returnPos_add_returnNeg_of_convDen_lt hk1 hk2]
      exact (add_succ_div_mul_eq_iff_mod_eq (Real.monotone_convDen α k.le_succ) hk1
        (Real.convDen_pos α _)).2 (by simpa using hmod)

end TwoGap

end MaximallyEven

end
