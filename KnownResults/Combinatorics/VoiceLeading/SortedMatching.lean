module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith

/-!
# On the line, the sorted voice leading is the smallest

**In music.** A *voice leading* from a chord of `k` notes to another chord of `k` notes sends each
note of the first to one note of the second, one to one: `k` voices, each moving from its note to
its new note. Its *size in L1* (the "taxicab" size, the "smoothness" of the source below) is the
sum of the distances the voices move; its size in L2 adds up their squares. Two voices *cross*
when the lower one ends above the higher one. On the line of pitches (the integers, in steps of
the note clock; no octave equivalence), sorting both chords and sending the lowest note to the
lowest, the next to the next, and so on, gives a voice leading without crossings, and it is a
smallest one, in L1 and in L2. This is the line case of D. Tymoczko's theorem that a smallest
voice leading can always be taken without crossings.

**The mathematics.** Both are instances of one exchange statement about *Monge* cost arrays: an
array `f i j` (rows and columns in a linear order) is Monge when, for `i ≤ i'` and `j ≤ j'`,
`f i j + f i' j' ≤ f i j' + f i' j` (uncrossing two assignments never costs more). Then the
diagonal assignment is a cheapest one: `∑ i, f i i ≤ ∑ i, f i (σ i)` for every permutation `σ`
(`VoiceLeading.sum_le_sum_perm_of_isMonge`). For sorted `a`, `b`, the arrays `|a i - b j|`
(`isMonge_abs_sub`) and `(a i - b j) ^ 2` (`isMonge_sq_sub`) are Monge.

The proof is the source's: remove one crossing at a time. Take the first voice `i` that the
permutation moves; it sends `i` to some `σ i > i`, while a later voice `j > i` is sent to `i`;
swapping these two targets removes the crossing, does not increase the cost (the Monge
inequality), and fixes one more voice. Induction on the number of voices not fixed.

## Sources

* D. Tymoczko, *The geometry of musical chords*, Science 313 (2006) 72–74, supporting online
  material, §4, Theorem 1, p. 4 (proof pp. 4–5): for any method of comparing voice leadings
  satisfying his *distribution constraint* (§3, p. 2; L1, L2 and L∞ do, Table S1, p. 3) there is
  a smallest bijective voice leading without crossings. His proof removes one crossing at a
  time, as here. Stated there for multisets of pitches (real numbers); here the pitches are
  integers (steps of a note clock) and the sizes are L1 and L2.
* D. Tymoczko, *A Geometry of Music*, Oxford University Press (2011), §2.7, pp. 49–50 (the two
  requirements on a reasonable size: depends only on how far each voice moves, and crossings
  never make a voice leading smaller), Appendix A, pp. 397–400.
* The Monge form of the exchange is classical in the assignment problem (R. E. Burkard,
  B. Klinz, R. Rudolf, *Perspectives of Monge properties in optimization*, Discrete Appl. Math.
  70 (1996) 95–161, https://doi.org/10.1016/0166-218X(95)00103-X); our statement and proof are
  written here.

## Lean: what exists

Mathlib's rearrangement inequality (`Mathlib/Algebra/Order/Rearrangement.lean`,
`Monovary.sum_smul_comp_perm_le_sum_smul`) gives the L2 case at once (expand the square), but not
L1; no Monge arrays or assignment problem were found in Mathlib, Tau Ceti or PaperLib. PaperLib has weak submajorization (`WeakSubmajorizes`,
`PaperLib/Analysis/MeanInequalities/MajorizationSchur/HardyPolyaMuirhead.lean`), the order behind
Tymoczko's "reasonable" sizes (Appendix A, p. 398, n. 6): the statement for every such size is
not attempted here.
-/

@[expose] public section

namespace VoiceLeading

open Finset Equiv

/-- A cost array is **Monge** when uncrossing two assignments never costs more: for `i ≤ i'` and
`j ≤ j'`, `f i j + f i' j' ≤ f i j' + f i' j`. -/
def IsMonge {ι : Type*} [LinearOrder ι] (f : ι → ι → ℤ) : Prop :=
  ∀ i i' j j', i ≤ i' → j ≤ j' → f i j + f i' j' ≤ f i j' + f i' j

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Exchanging the targets of voices `i` and `j` changes the total cost only at these two
voices. -/
theorem sum_swap_trans_sub (f : ι → ι → ℤ) (σ : Perm ι) {i j : ι} (hij : i ≠ j) :
    ∑ x, f x (((swap i j).trans σ) x) - ∑ x, f x (σ x)
      = (f i (σ j) - f i (σ i)) + (f j (σ i) - f j (σ j)) := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem i j (mem_univ i) (mem_univ j) hij]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · intro c _ hc
    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self]

/-- The induction behind `sum_le_sum_perm_of_isMonge`, on the number of voices the permutation
moves. -/
theorem sum_le_sum_perm_of_isMonge_aux (f : ι → ι → ℤ) (hf : IsMonge f) (m : ℕ) :
    ∀ σ : Perm ι, (univ.filter fun x => σ x ≠ x).card ≤ m →
      ∑ i, f i i ≤ ∑ i, f i (σ i) := by
  induction m with
  | zero =>
    intro σ hσ
    have hfix : ∀ x, σ x = x := by
      intro x
      by_contra hx
      have hmem : x ∈ univ.filter fun x => σ x ≠ x := mem_filter.mpr ⟨mem_univ x, hx⟩
      have := card_pos.mpr ⟨x, hmem⟩
      omega
    exact le_of_eq (sum_congr rfl fun i _ => by rw [hfix i])
  | succ m ih =>
    intro σ hσ
    by_cases hfix : ∀ x, σ x = x
    · exact le_of_eq (sum_congr rfl fun i _ => by rw [hfix i])
    obtain ⟨x0, hx0⟩ := not_forall.mp hfix
    have hne : (univ.filter fun x => σ x ≠ x).Nonempty :=
      ⟨x0, mem_filter.mpr ⟨mem_univ x0, hx0⟩⟩
    -- the first voice that moves
    obtain ⟨i, hiS, hmin⟩ : ∃ i ∈ univ.filter (fun x => σ x ≠ x),
        ∀ y ∈ univ.filter (fun x => σ x ≠ x), i ≤ y :=
      ⟨_, min'_mem _ hne, fun y hy => min'_le _ y hy⟩
    have hi : σ i ≠ i := (mem_filter.mp hiS).2
    have hbelow : ∀ y, y < i → σ y = y := by
      intro y hy
      by_contra hy'
      exact absurd (hmin y (mem_filter.mpr ⟨mem_univ y, hy'⟩)) (not_le.mpr hy)
    -- the voice that is sent to `i`
    obtain ⟨j, hj⟩ : ∃ j, σ j = i := ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hij : i < j := by
      rcases lt_trichotomy i j with h | h | h
      · exact h
      · subst h
        exact absurd hj hi
      · exact absurd ((hbelow j h).symm.trans hj) (ne_of_lt h)
    have hsi : i < σ i := by
      rcases lt_trichotomy i (σ i) with h | h | h
      · exact h
      · exact absurd h.symm hi
      · exact absurd (σ.injective (hbelow (σ i) h)) hi
    -- after the exchange, one more voice is fixed
    have hcard : (univ.filter fun x => ((swap i j).trans σ) x ≠ x).card ≤ m := by
      have hsub : (univ.filter fun x => ((swap i j).trans σ) x ≠ x) ⊆
          (univ.filter fun x => σ x ≠ x).erase i := by
        intro x hx
        have hx' := (mem_filter.mp hx).2
        rw [Equiv.trans_apply] at hx'
        have hxi : x ≠ i := by
          intro h
          rw [h, Equiv.swap_apply_left, hj] at hx'
          exact hx' rfl
        refine mem_erase.mpr ⟨hxi, mem_filter.mpr ⟨mem_univ x, ?_⟩⟩
        by_cases hxj : x = j
        · rw [hxj]
          intro h
          exact (ne_of_lt hij) (hj.symm.trans h)
        · rwa [Equiv.swap_apply_of_ne_of_ne hxi hxj] at hx'
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hiS] at h1
      omega
    have hstep := sum_swap_trans_sub f σ (ne_of_lt hij)
    rw [hj] at hstep
    have hm := hf i j i (σ i) (le_of_lt hij) (le_of_lt hsi)
    have := ih ((swap i j).trans σ) hcard
    linarith

/-- **The diagonal assignment is cheapest for a Monge array**: for every permutation `σ`,
`∑ i, f i i ≤ ∑ i, f i (σ i)`. -/
theorem sum_le_sum_perm_of_isMonge (f : ι → ι → ℤ) (hf : IsMonge f) (σ : Perm ι) :
    ∑ i, f i i ≤ ∑ i, f i (σ i) :=
  sum_le_sum_perm_of_isMonge_aux f hf _ σ le_rfl

/-- Two voices, in L1: for `x ≤ x'` and `y ≤ y'`, the uncrossed pair `x → y`, `x' → y'` moves no
more than the crossed pair `x → y'`, `x' → y`. -/
theorem abs_sub_add_abs_sub_le {x x' y y' : ℤ} (hx : x ≤ x') (hy : y ≤ y') :
    |x - y| + |x' - y'| ≤ |x - y'| + |x' - y| := by
  rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (x' - y') with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x - y') with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (x' - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  linarith

/-- Two voices, in L2 (squares). -/
theorem sq_sub_add_sq_sub_le {x x' y y' : ℤ} (hx : x ≤ x') (hy : y ≤ y') :
    (x - y) ^ 2 + (x' - y') ^ 2 ≤ (x - y') ^ 2 + (x' - y) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

omit [Fintype ι] in
theorem isMonge_abs_sub {a b : ι → ℤ} (ha : Monotone a) (hb : Monotone b) :
    IsMonge fun i j => |a i - b j| := fun _ _ _ _ hi hj =>
  abs_sub_add_abs_sub_le (ha hi) (hb hj)

omit [Fintype ι] in
theorem isMonge_sq_sub {a b : ι → ℤ} (ha : Monotone a) (hb : Monotone b) :
    IsMonge fun i j => (a i - b j) ^ 2 := fun _ _ _ _ hi hj =>
  sq_sub_add_sq_sub_le (ha hi) (hb hj)

/-- **Sorted is smallest, in L1** (Tymoczko 2006, SOM Theorem 1, p. 4, on the line): two chords
of pitches listed upward, `a` and `b`; sending the `i`-th note of `a` to the `i`-th note of `b`
moves the voices no more in all than any other one-to-one voice leading `a i ↦ b (σ i)`. -/
theorem sum_abs_sub_le_sum_abs_sub_perm {a b : ι → ℤ} (ha : Monotone a) (hb : Monotone b)
    (σ : Perm ι) : ∑ i, |a i - b i| ≤ ∑ i, |a i - b (σ i)| :=
  sum_le_sum_perm_of_isMonge _ (isMonge_abs_sub ha hb) σ

/-- **Sorted is smallest, in L2** (the same; also a case of Mathlib's rearrangement
inequality). -/
theorem sum_sq_sub_le_sum_sq_sub_perm {a b : ι → ℤ} (ha : Monotone a) (hb : Monotone b)
    (σ : Perm ι) : ∑ i, (a i - b i) ^ 2 ≤ ∑ i, (a i - b (σ i)) ^ 2 :=
  sum_le_sum_perm_of_isMonge _ (isMonge_sq_sub ha hb) σ

end VoiceLeading
