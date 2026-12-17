module

public import MusicConjectures.Harmony.AlteredScales
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lowering and raising the notes of a scale: the order it makes

D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975, §3.3
(pp. 14–25), lowers the notes of a scale, each by less than the step from the note below (a flat
deformation), or raises them, each by less than the step to the note above (a sharp one). He orders
the deformations of one scale note by note, and draws an arrow from a scale to each of its
deformations. He leaves the arrows without a composition (p. 20).

**His statements.**

* `gamma` : the sharp deformations of a scale, in the reversed order, are its flat ones
  (Proposition 3.1, p. 17). There are as many as the product of the steps (`card_sharp`).
* `Scale.sharpStep_iff_flatStep` : a sharp deformation from `σ` to `τ` is a flat one from `τ` to
  `σ`.
* `parallelMinor_eq`, `addOrderOf_parallelMinor` : his Example 3.2 (p. 19). Going to the parallel
  minor moves the major scale up by 3 notes and its degrees by 5, and comes back after 28 times.

**The order behind the arrows (ours).** Write a scale as its notes on an endless keyboard, a
strictly increasing `σ : ℤ → ℤ` with `σ (i + d) = σ i + N` (`Scale`). Order the scales note by note.

* `Scale.flatStep_trans_iff` : two flat deformations in a row make one exactly when no note comes
  down to the old note below it. `not_flat_lydian_locrian` : from Lydian to Ionian and from Ionian
  to Locrian are flat deformations, from Lydian to Locrian is not.
* `Scale.reflTransGen_flatStep_iff`, `Scale.reflTransGen_lowerOne_iff` : **the scales reached
  from `σ` by flat deformations, or by lowering one note by one step at a time, are exactly the scales
  below `σ`**, when some note of the note clock is left out (`d < N`). So the arrows do compose, to the
  order.
* `Scale.connected` : any two scales with as many notes are joined by lowering, then raising, one
  note at a time.
* `flat_major_iff` : of the 32 flat deformations of the major scale, 6 give a major scale again,
  and they form a chain: the key signatures, one flat at a time.
-/

@[expose] public section

open Finset

namespace DeformationOrder

/-! ### The deformations of one scale -/

section Vectors

variable {d : ℕ}

/-- Sharp deformations of a scale with steps `g`: the note on degree `i` goes up by less than
`g i`. -/
def Sharp (g : ZMod d → ℤ) : Set (ZMod d → ℤ) := {δ | ∀ i, 0 ≤ δ i ∧ δ i < g i}

/-- Flat deformations: the note on degree `i` goes down by less than `g (i - 1)`. -/
def Flat (g : ZMod d → ℤ) : Set (ZMod d → ℤ) := {δ | ∀ i, δ i ≤ 0 ∧ -g (i - 1) < δ i}

/-- **The sharp deformations, in the reversed order, are the flat ones**: to raise the note on `i`
corresponds lowering the one on `i + 1` by as much. -/
def gamma (g : ZMod d → ℤ) : Sharp g ≃o (Flat g)ᵒᵈ where
  toFun δ := OrderDual.toDual ⟨fun i => -δ.1 (i - 1), fun i => by
    have := δ.2 (i - 1); constructor <;> linarith⟩
  invFun δ := ⟨fun i => -(OrderDual.ofDual δ).1 (i + 1), fun i => by
    have := (OrderDual.ofDual δ).2 (i + 1)
    rw [add_sub_cancel_right] at this
    constructor <;> linarith⟩
  left_inv δ := by ext i; simp
  right_inv δ := by
    apply OrderDual.ofDual.injective
    ext i
    simp
  map_rel_iff' {a b} := by
    change (∀ i, -b.1 (i - 1) ≤ -a.1 (i - 1)) ↔ ∀ i, a.1 i ≤ b.1 i
    refine ⟨fun h i => ?_, fun h i => neg_le_neg (h _)⟩
    have := h (i + 1)
    rw [add_sub_cancel_right] at this
    exact neg_le_neg_iff.mp this

/-- There are as many sharp deformations as the product of the steps. -/
theorem card_sharp [NeZero d] (g : ZMod d → ℤ) :
    Nat.card (Sharp g) = ∏ i, (g i).toNat := by
  have : Sharp g = ↑(Fintype.piFinset fun i => Ico 0 (g i)) := by
    ext δ; simp [Sharp]
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp

end Vectors

/-! ### The order of all scales -/

/-- A scale with `d` degrees on `N` notes, on an endless keyboard: `σ i` is the note on degree `i`,
and `d` degrees further is an octave higher. -/
def Scale (d N : ℕ) := {σ : ℤ → ℤ // StrictMono σ ∧ ∀ i, σ (i + d) = σ i + N}

namespace Scale

variable {d N : ℕ}

instance : CoeFun (Scale d N) fun _ => ℤ → ℤ := ⟨Subtype.val⟩

/-- Scales are ordered note by note, and two scales have a highest one below both and a lowest one
above both. -/
instance : Lattice (Scale d N) :=
  Subtype.lattice
    (fun {σ τ} h h' => ⟨fun i j hij => max_lt_max (h.1 hij) (h'.1 hij), fun i => by
      change max _ _ = max _ _ + _
      rw [h.2, h'.2, max_add_add_right]⟩)
    (fun {σ τ} h h' => ⟨fun i j hij => min_lt_min (h.1 hij) (h'.1 hij), fun i => by
      change min _ _ = min _ _ + _
      rw [h.2, h'.2, min_add_add_right]⟩)

theorem le_iff {σ τ : Scale d N} : σ ≤ τ ↔ ∀ i, σ i ≤ τ i := Iff.rfl

theorem add_mul (σ : Scale d N) (i k : ℤ) : σ (i + k * d) = σ i + k * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_one_mul, ← add_assoc, σ.2.2, ih]; ring
  | pred k ih =>
    have := σ.2.2 (i + (-k - 1) * d)
    rw [show i + (-(k : ℤ) - 1) * d + d = i + -k * d by ring, ih] at this
    linarith

/-- `τ` is a flat deformation of `σ`: each note comes down, and stays above the old note below. -/
def FlatStep (σ τ : Scale d N) : Prop := ∀ i, σ (i - 1) < τ i ∧ τ i ≤ σ i

/-- `τ` is a sharp deformation of `σ`: each note goes up, and stays below the old note above. -/
def SharpStep (σ τ : Scale d N) : Prop := ∀ i, σ i ≤ τ i ∧ τ i < σ (i + 1)

/-- **Every arrow can be walked back**: `τ` is a sharp deformation of `σ` when `σ` is a flat
deformation of `τ`. -/
theorem sharpStep_iff_flatStep (σ τ : Scale d N) : SharpStep σ τ ↔ FlatStep τ σ := by
  constructor
  · intro h i
    have := (h (i - 1)).2
    rw [sub_add_cancel] at this
    exact ⟨this, (h i).1⟩
  · intro h i
    have := (h (i + 1)).1
    rw [add_sub_cancel_right] at this
    exact ⟨(h i).2, this⟩

theorem FlatStep.le {σ τ : Scale d N} (h : FlatStep σ τ) : τ ≤ σ := fun i => (h i).2

/-- Two flat deformations in a row make a flat deformation exactly when no note has come down to the
old note below it. -/
theorem flatStep_trans_iff {σ τ ρ : Scale d N} (h : FlatStep σ τ) (h' : FlatStep τ ρ) :
    FlatStep σ ρ ↔ ∀ i, σ (i - 1) < ρ i :=
  ⟨fun H i => (H i).1, fun H i => ⟨H i, (h'.le i).trans (h.le i)⟩⟩

/-- `τ` is `σ` with one note, in every octave, lowered by one step. -/
def LowerOne (σ τ : Scale d N) : Prop :=
  ∃ i₀ : ℤ, ∀ j, τ j = if (d : ℤ) ∣ j - i₀ then σ j - 1 else σ j

theorem LowerOne.flatStep (hN : d < N) {σ τ : Scale d N} (h : LowerOne σ τ) :
    FlatStep σ τ := by
  obtain ⟨i₀, h⟩ := h
  intro i
  have h1 := h i
  have h2 := h (i - 1)
  have h3 : σ (i - 1) < σ i := σ.2.1 (by linarith)
  have h4 : τ (i - 1) < τ i := τ.2.1 (by linarith)
  split_ifs at h1 h2 with ha hb hb
  · -- both lowered: one degree to the octave
    have h5 : (d : ℤ) ∣ 1 := by simpa using dvd_sub ha hb
    have hd : (d : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h5
    have h6 : σ i = σ (i - 1) + N := by
      rw [← σ.2.2 (i - 1)]
      exact congrArg σ.1 (by omega)
    constructor <;> omega
  all_goals constructor <;> omega

/-- There is always a note with room to come down towards a lower scale. -/
theorem exists_room (hN : d < N) {σ τ : Scale d N} (h : τ ≤ σ) (hne : τ ≠ σ) :
    ∃ i, τ i < σ i ∧ σ (i - 1) + 1 < σ i := by
  by_contra! H
  obtain ⟨i₀, hi₀⟩ : ∃ i, τ i < σ i := by
    by_contra! H'
    exact hne (le_antisymm h H')
  have key : ∀ k : ℕ, τ (i₀ - k) < σ (i₀ - k) ∧ σ i₀ = σ (i₀ - k) + k := by
    intro k
    induction k with
    | zero => simpa using hi₀
    | succ k ih =>
      have h1 := H _ ih.1
      have h2 : σ (i₀ - k - 1) < σ (i₀ - k) := σ.2.1 (by linarith)
      have h3 : τ (i₀ - k - 1) < τ (i₀ - k) := τ.2.1 (by linarith)
      have e : i₀ - ((k + 1 : ℕ) : ℤ) = i₀ - k - 1 := by push_cast; ring
      rw [e]
      push_cast
      constructor <;> omega
  have h1 := (key d).2
  have h2 := σ.2.2 (i₀ - d)
  rw [sub_add_cancel] at h2
  omega

/-- Lower the note on degree `i₀` by one step. -/
def lower (σ : Scale d N) (i₀ : ℤ) (h : σ (i₀ - 1) + 1 < σ i₀) : Scale d N :=
  ⟨fun j => if (d : ℤ) ∣ j - i₀ then σ j - 1 else σ j, by
    constructor
    · refine strictMono_int_of_lt_succ fun j => ?_
      have h1 : σ j < σ (j + 1) := σ.2.1 (by linarith)
      by_cases hj : (d : ℤ) ∣ j + 1 - i₀
      · obtain ⟨k, hk⟩ := hj
        have e1 := σ.add_mul i₀ k
        have e2 := σ.add_mul (i₀ - 1) k
        rw [show i₀ + k * d = j + 1 by linarith] at e1
        rw [show i₀ - 1 + k * d = j by linarith] at e2
        simp only [show (d : ℤ) ∣ j + 1 - i₀ from ⟨k, hk⟩, ite_true]
        split_ifs <;> omega
      · simp only [hj, ite_false]
        split_ifs <;> omega
    · intro i
      have : (d : ℤ) ∣ i + d - i₀ ↔ (d : ℤ) ∣ i - i₀ := by
        rw [show i + d - i₀ = i - i₀ + d by ring]
        exact dvd_add_self_right
      simp only [this, σ.2.2]
      split_ifs <;> ring⟩

/-- **The scales reached by lowering one note by one step at a time are all the lower scales.** -/
theorem reflTransGen_lowerOne_iff (hN : d < N) {σ τ : Scale d N} :
    Relation.ReflTransGen LowerOne σ τ ↔ τ ≤ σ := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      exact (h.flatStep hN).le.trans ih
  · intro h
    induction hn : ∑ j ∈ range d, (σ j - τ j).toNat using Nat.strong_induction_on
      generalizing σ with
    | _ n ih =>
      by_cases hne : τ = σ
      · rw [hne]
      obtain ⟨i₀, h1, h2⟩ := exists_room hN h hne
      have hle : τ ≤ σ.lower i₀ h2 := by
        intro j
        change τ j ≤ if (d : ℤ) ∣ j - i₀ then σ j - 1 else σ j
        split_ifs with hj
        · obtain ⟨k, hk⟩ := hj
          have e1 := σ.add_mul i₀ k
          have e2 := τ.add_mul i₀ k
          rw [show i₀ + k * d = j by linarith] at e1 e2
          omega
        · exact h j
      refine Relation.ReflTransGen.head ⟨i₀, fun j => rfl⟩ (ih _ ?_ hle rfl)
      rw [← hn]
      have hd' : (0 : ℤ) < d := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · have h3 := σ.2.2 0
          have h4 : σ (0 + (d : ℤ)) = σ 0 := congrArg σ.1 (by omega)
          omega
        · exact_mod_cast hd
      have m0 := Int.emod_nonneg i₀ hd'.ne'
      have m1 := Int.emod_lt_of_pos i₀ hd'
      refine sum_lt_sum (fun j _ => ?_) ⟨(i₀ % d).toNat, by rw [mem_range]; omega, ?_⟩
      · have : σ.lower i₀ h2 j ≤ σ j := by
          change (if (d : ℤ) ∣ j - i₀ then σ j - 1 else σ j) ≤ σ j
          split_ifs <;> omega
        omega
      · rw [Int.toNat_of_nonneg m0]
        have hdvd : (d : ℤ) ∣ i₀ % d - i₀ := by
          rw [← dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod
        have e : σ.lower i₀ h2 (i₀ % d) = σ (i₀ % d) - 1 := ite_eq_left hdvd
        have e' : τ (i₀ % d) ≤ σ.lower i₀ h2 (i₀ % d) := hle _
        omega

/-- **The scales reached by flat deformations are all the lower scales.** -/
theorem reflTransGen_flatStep_iff (hN : d < N) {σ τ : Scale d N} :
    Relation.ReflTransGen FlatStep σ τ ↔ τ ≤ σ := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact h.le.trans ih
  · intro h
    have h' := (reflTransGen_lowerOne_iff hN).mpr h
    clear h
    induction h' with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (h.flatStep hN)

/-- Any two scales are joined by lowering one note at a time, then raising one note at a time. -/
theorem connected (hN : d < N) (σ τ : Scale d N) :
    ∃ ρ, Relation.ReflTransGen LowerOne σ ρ ∧ Relation.ReflTransGen LowerOne τ ρ :=
  ⟨σ ⊓ τ, (reflTransGen_lowerOne_iff hN).mpr inf_le_left,
    (reflTransGen_lowerOne_iff hN).mpr inf_le_right⟩

end Scale

/-! ### The major scale -/

open AlteredScales

/-- The steps of the Lydian mode: 2 2 2 1 2 2 1. -/
def lydianSteps : ZMod 7 → ℤ := ![2, 2, 2, 1, 2, 2, 1]

/-- The steps of the Ionian mode (the major scale): 2 2 1 2 2 2 1. -/
def ionianSteps : ZMod 7 → ℤ := ![2, 2, 1, 2, 2, 2, 1]

/-- From Lydian to Ionian: the fourth note comes down. -/
def lydianToIonian : ZMod 7 → ℤ := ![0, 0, 0, -1, 0, 0, 0]

/-- From Ionian to Locrian: all but the first and fourth notes come down. -/
def ionianToLocrian : ZMod 7 → ℤ := ![0, -1, -1, 0, -1, -1, -1]

/-- **Flat deformations do not compose**: the fifth note of Locrian is the old fourth note of
Lydian. -/
theorem not_flat_lydian_locrian :
    lydianToIonian ∈ Flat lydianSteps ∧ ionianToLocrian ∈ Flat ionianSteps ∧
      lydianToIonian + ionianToLocrian ∉ Flat lydianSteps := by
  change (∀ i, _ ∧ _) ∧ (∀ i, _ ∧ _) ∧ ¬ ∀ i, _ ∧ _
  decide

/-- The flat deformations of the major scale lower by one step any of the notes 2, 3, 5, 6, 7. Those
that give a major scale again are the key signatures, one flat at a time: B, then E, A, D and G for
C major. -/
theorem flat_major_iff : ∀ s : Finset (ZMod 7),
    ((fun i => if i ∈ s then (-1 : ℤ) else 0) ∈ Flat ionianSteps ∧
      ∃ g : ZMod 12 × ZMod 7, alter cMajor (fun i => if i ∈ s then -1 else 0) = g +ᵥ cMajor) ↔
    s ∈ ({∅, {6}, {6, 2}, {6, 2, 5}, {6, 2, 5, 1}, {6, 2, 5, 1, 4}} :
      Finset (Finset (ZMod 7))) := by
  change ∀ s : Finset (ZMod 7), ((∀ i, _ ∧ _) ∧ ∃ g : ZMod 12 × ZMod 7,
    (fun i => cMajor i + if i ∈ s then -1 else 0) = fun i => cMajor (i + g.2) + g.1) ↔ _
  simp only [funext_iff]
  decide +kernel

/-- C major from B, the order in which the source writes it. -/
def cMajorFromB : Mode 7 12 := ![11, 0, 2, 4, 5, 7, 9]

/-- Lower the third, sixth and seventh notes of the major scale. -/
def parallelMinor : ZMod 7 → ZMod 12 := ![-1, 0, 0, -1, 0, 0, -1]

/-- Going to the parallel minor moves the major scale up by 3 notes and its degrees by 5. -/
theorem parallelMinor_eq :
    alter cMajorFromB parallelMinor = ((3, 5) : ZMod 12 × ZMod 7) +ᵥ cMajorFromB := by
  have key : ∀ i : ZMod 7, cMajorFromB i + parallelMinor i = cMajorFromB (i + 5) + 3 := by decide
  exact funext key

/-- So it comes back to the same scale and the same degrees after 28 times, and no sooner. -/
theorem addOrderOf_parallelMinor : addOrderOf ((3, 5) : ZMod 12 × ZMod 7) = 28 := by
  rw [addOrderOf_eq_iff (by norm_num)]
  decide

end DeformationOrder
