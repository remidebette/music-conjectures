module

public import KnownResults.Combinatorics.MaximallyEven.Count
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

/-!
# The count `c / gcd(c, d)` as a count of sets of notes

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811: **Thm 1.9, pp. 113–114**, there are
exactly `c / gcd(c, d)` maximally even sets of `d` pitch classes on a note clock of `c` notes.

`Count.lean` states it up to the starting note of the endless scale. Here the scale is replaced
by its set of notes, `Set.range a ⊆ ℤ` (the pitch classes, repeated in every octave). For scales
that rise at each step (`d ≤ c`), two scales have the same notes exactly when one is the other
read from another note (`range_eq_range_iff_exists_add`, for any two strictly increasing
`ℤ → ℤ`). So:

* `IsMaximallyEven.range_add_eq_range_iff`: transposing a maximally even scale by `u` keeps its
  set of notes exactly when `c / gcd(c, d)` divides `u`;
* `ncard_range_maximallyEven`: the sets of notes of the maximally even scales of `d` notes on a
  note clock of `c` notes (`0 < d ≤ c`) are `c / gcd(c, d)` in number (**Thm 1.9**).

The proofs are ours.
-/

@[expose] public section

namespace MaximallyEven

/-- Re-indexing does not change the set of values (Mathlib's `Function.Surjective.range_comp`,
with `add_right_surjective`). -/
theorem range_comp_add (f : ℤ → ℤ) (t : ℤ) : Set.range (fun i => f (i + t)) = Set.range f :=
  (add_right_surjective t).range_comp f

section StrictMono

variable {f h : ℤ → ℤ} (hf : StrictMono f) (hh : StrictMono h) (e : Set.range h = Set.range f)
include hf hh e

theorem step_up_of_range_eq {x t : ℤ} (hx : h x = f (x + t)) : h (x + 1) = f (x + 1 + t) := by
  obtain ⟨j, hj⟩ := Set.mem_range.mp
    (show h (x + 1) ∈ Set.range f by rw [← e]; exact Set.mem_range_self _)
  obtain ⟨k, hk⟩ := Set.mem_range.mp
    (show f (x + t + 1) ∈ Set.range h by rw [e]; exact Set.mem_range_self _)
  have h1 : x + t < j := by
    have : f (x + t) < f j := by rw [hj, ← hx]; exact hh (lt_add_one x)
    exact hf.lt_iff_lt.mp this
  have h2 : x < k := by
    have : h x < h k := by rw [hk, hx]; exact hf (lt_add_one _)
    exact hh.lt_iff_lt.mp this
  have h3 : j ≤ x + t + 1 := by
    have : f j ≤ f (x + t + 1) := by rw [hj, ← hk]; exact hh.monotone (by omega)
    exact hf.le_iff_le.mp this
  rw [← hj, show x + 1 + t = j by omega]

theorem step_down_of_range_eq {x t : ℤ} (hx : h x = f (x + t)) : h (x - 1) = f (x - 1 + t) := by
  obtain ⟨j, hj⟩ := Set.mem_range.mp
    (show h (x - 1) ∈ Set.range f by rw [← e]; exact Set.mem_range_self _)
  obtain ⟨k, hk⟩ := Set.mem_range.mp
    (show f (x + t - 1) ∈ Set.range h by rw [e]; exact Set.mem_range_self _)
  have h1 : j < x + t := by
    have : f j < f (x + t) := by rw [hj, ← hx]; exact hh (sub_one_lt x)
    exact hf.lt_iff_lt.mp this
  have h2 : k < x := by
    have : h k < h x := by rw [hk, hx]; exact hf (sub_one_lt _)
    exact hh.lt_iff_lt.mp this
  have h3 : x + t - 1 ≤ j := by
    have : f (x + t - 1) ≤ f j := by rw [hj, ← hk]; exact hh.monotone (by omega)
    exact hf.le_iff_le.mp this
  rw [← hj, show x - 1 + t = j by omega]

/-- Two strictly increasing `ℤ → ℤ` with the same values differ by a re-indexing. -/
theorem exists_add_of_range_eq : ∃ t, ∀ i, h i = f (i + t) := by
  obtain ⟨t, ht⟩ := Set.mem_range.mp
    (show h 0 ∈ Set.range f by rw [← e]; exact Set.mem_range_self 0)
  refine ⟨t, fun i => ?_⟩
  induction i with
  | zero => rw [zero_add]; exact ht.symm
  | succ n ih => exact step_up_of_range_eq hf hh e ih
  | pred n ih => exact step_down_of_range_eq hf hh e ih

end StrictMono

/-- Two strictly increasing `ℤ → ℤ` have the same values exactly when one is the other
re-indexed. -/
theorem range_eq_range_iff_exists_add {f h : ℤ → ℤ} (hf : StrictMono f) (hh : StrictMono h) :
    Set.range h = Set.range f ↔ ∃ t, ∀ i, h i = f (i + t) := by
  constructor
  · exact exists_add_of_range_eq hf hh
  · rintro ⟨t, ht⟩
    rw [show h = fun i => f (i + t) from funext ht, range_comp_add]

variable {c d : ℤ} {a : ℤ → ℤ}

/-- A maximally even scale with `d ≤ c` rises at each step. -/
theorem IsMaximallyEven.strictMono (hme : IsMaximallyEven a) (hd : 0 < d) (hdc : d ≤ c)
    (hc : IsCyclic c d a) : StrictMono a := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
  rw [show a = jFun c d m from funext hm]
  exact strictMono_int_of_lt_succ fun i => jFun_lt_jFun_add_one hd hdc m i

/-- A transposition of a scale going round in `d` steps goes round in `d` steps. -/
theorem IsCyclic.add_const (hc : IsCyclic c d a) (u : ℤ) : IsCyclic c d (fun i => a i + u) := by
  intro i
  simp only
  rw [hc i]
  ring

/-- A transposition of a maximally even scale is maximally even. -/
theorem IsMaximallyEven.add_const (hme : IsMaximallyEven a) (u : ℤ) :
    IsMaximallyEven (fun i => a i + u) := by
  intro k i j
  have := hme k i j
  show a (i + k) + u - (a i + u) ≤ a (j + k) + u - (a j + u) + 1
  unfold span at this
  linarith

/-- **Transpositions that keep the notes** (Clough and Douthett, Thm 1.9 and the remark after
it, pp. 113–114): transposing a maximally even scale by `u` keeps its set of notes exactly when
`c / gcd(c, d)` divides `u`. -/
theorem IsMaximallyEven.range_add_eq_range_iff (hme : IsMaximallyEven a) (hd : 0 < d)
    (hdc : d ≤ c) (hc : IsCyclic c d a) (u : ℤ) :
    Set.range (fun i => a i + u) = Set.range a ↔ c / Int.gcd c d ∣ u := by
  have hs := hme.strictMono hd hdc hc
  have hsu : StrictMono (fun i => a i + u) := fun i j hij => by simpa using hs hij
  rw [range_eq_range_iff_exists_add hs hsu]
  exact hme.exists_reindex_iff hd hc u

/-- **Clough and Douthett, Thm 1.9** (1991, pp. 113–114), as sets of notes: on a note clock of `c` notes
notes, the maximally even scales of `d` notes (`0 < d ≤ c`) have `c / gcd(c, d)` different sets
of notes. -/
theorem ncard_range_maximallyEven (hd : 0 < d) (hdc : d ≤ c) :
    {S : Set ℤ | ∃ b : ℤ → ℤ, IsCyclic c d b ∧ IsMaximallyEven b ∧ Set.range b = S}.ncard =
      (c / Int.gcd c d).toNat := by
  classical
  have hc0 : 0 < c := lt_of_lt_of_le hd hdc
  have hJc := isCyclic_jFun hd c 0
  have hJm := isMaximallyEven_jFun hd c 0
  have hJs := hJm.strictMono hd hdc hJc
  have hset : {S : Set ℤ | ∃ b : ℤ → ℤ, IsCyclic c d b ∧ IsMaximallyEven b ∧ Set.range b = S} =
      ↑((Finset.Ico 0 (c / Int.gcd c d)).image
        (fun u => Set.range (fun i => jFun c d 0 i + u))) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨b, hbc, hbm, rfl⟩
      obtain ⟨u, hu0, hu1, t, ht⟩ := hJm.exists_transpose_lt hbm hc0 hd hJc hbc
      refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
      rw [show b = fun i => jFun c d 0 (i + t) + u from funext ht]
      exact (range_comp_add (fun i => jFun c d 0 i + u) t).symm
    · rintro ⟨u, -, rfl⟩
      exact ⟨_, hJc.add_const u, hJm.add_const u, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Int.card_Ico, sub_zero]
  intro u hu v hv huv
  simp only [Finset.coe_Ico, Set.mem_Ico] at hu hv
  have hsu : StrictMono (fun i => jFun c d 0 i + u) := fun i j hij => by simpa using hJs hij
  have hsv : StrictMono (fun i => jFun c d 0 i + v) := fun i j hij => by simpa using hJs hij
  obtain ⟨t, ht⟩ := (range_eq_range_iff_exists_add hsv hsu).1 huv
  exact hJm.eq_of_transpose hd hJc hu.1 hu.2 hv.1 hv.2 ⟨t, fun i => ht i⟩

end MaximallyEven
