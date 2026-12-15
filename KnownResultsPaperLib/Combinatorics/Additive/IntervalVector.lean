module

public import KnownResultsPaperLib.Combinatorics.Additive.HexachordTheorem
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# The interval vector, and the hexachord theorem for it

In music: the *interval vector* of a chord on twelve notes lists, for each interval class from
the semitone (1) to the tritone (6), how many pairs of its notes lie that far apart, an interval
and its inversion counting as the same class (a fifth is a fourth upside down). Babbitt's
hexachord theorem is usually stated with it: six notes and the six notes left out have the same
interval vector. For the diatonic hexachord `{0, 2, 4, 5, 7, 9}` (C D E F G A) it is
`⟨1, 4, 3, 2, 5, 0⟩`, and so it is for its complement `{1, 3, 6, 8, 10, 11}`.

## Statement here

* `Finset.intervalClassCount s d`: the number of two-note subsets `{a, b}` of `s` with
  `a - b = d` in one of the two orders, that is the unordered pairs of `s` a class `±d` apart.
  For `d ≠ 0` this is the usual entry of the interval vector for the class of `d`.
* `Finset.intervalClassCount_eq_addConvolution_neg`: when `d ≠ -d`, it is the number of ordered
  pairs at interval `d` (the value at `d` of the interval function `s.addConvolution (-s)`).
* `Finset.two_mul_intervalClassCount_of_eq_neg`: when `d = -d ≠ 0` (the tritone on an even
  note clock), twice it is that number (each pair is counted in both orders).
* `Finset.intervalClassCount_compl_eq`: for every finite group, a set holding half the group and
  its complement have the same count for every class `d ≠ 0`.
* `Finset.intervalClassCount_compl_add`, `Finset.two_mul_intervalClassCount_compl_add`: for a set
  of any size, the complement's count exceeds the set's by `|G| - 2|s|` (half of it at a class
  `d = -d ≠ 0`); `Finset.intervalClassCount_compl_add_eq_of_card_eq`: so that difference depends
  only on the size (Blau's generalisation, p. 313).
* `ZMod.intervalVector`: the six entries on the twelve-note clock, and
  `ZMod.intervalVector_compl`: the hexachord theorem in its usual form.
* Two checks by `decide +kernel`: the vector of the diatonic hexachord, and of its complement.

## Sources

* S. K. Blau, "The hexachordal theorem: a mathematical look at interval relations in twelve-tone
  composition", *Math. Magazine* 72 (1999) 310-313,
  doi:[10.1080/0025570X.1999.11996754](https://doi.org/10.1080/0025570X.1999.11996754).
  The interval multiset of a hexachord (intervals between 1 and 6, an
  interval and its complement to 12 identified) and the theorem p. 310; a proof by swapping
  neighbouring notes pp. 312-313; the general form for any size `a` on `N` notes p. 313 (the
  differences `A(i) - B(i)` do not depend on the set). Our proof is not Blau's: it goes through
  the interval function of `HexachordTheorem.lean`.
* E. Amiot, *Music Through Fourier Space* (Springer, 2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): p. 15, the
  interval vector keeps half of the interval content, the other values being redundant
  (`IC(n - k) = IC(k)`, `IC(0) = #A`).
* The values of the two example vectors were computed here (a short script), not taken from a
  table.

Ours: the definition as a count of two-note subsets, the Lean statements and proofs.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The number of two-note subsets `{a, b}` of `s` whose notes lie `d` apart in one of the two
orders (`a - b = d`). For `d ≠ 0` it is the entry of the interval vector of `s` for the class of
`d`. -/
def intervalClassCount (s : Finset G) (d : G) : ℕ :=
  #{t ∈ s.powersetCard 2 | ∃ a ∈ t, ∃ b ∈ t, a - b = d}

omit [AddGroup G] in
/-- A two-element set holding `a ≠ b` is `{a, b}`. -/
private theorem pair_eq_of_card_two {t : Finset G} {a b : G} (ht : #t = 2) (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) : ({a, b} : Finset G) = t := by
  refine eq_of_subset_of_card_le ?_ (le_of_eq (by rw [ht, card_pair hab]))
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Away from the classes equal to their own inverse, each unordered pair at class `±d` is one
ordered pair at interval `d`. -/
theorem intervalClassCount_eq_addConvolution_neg (s : Finset G) {d : G} (hd : d ≠ -d) :
    s.intervalClassCount d = s.addConvolution (-s) d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd neg_zero.symm
  have key : ∀ x y : G, x + -y = d → y + -x = d → d = -d := fun x y h1 h2 => by
    calc d = x + -y := h1.symm
      _ = -(y + -x) := by rw [neg_add_rev, neg_neg]
      _ = -d := by rw [h2]
  rw [← card_add_neg_eq_addConvolution_neg, intervalClassCount]
  symm
  refine card_bij (fun p _ => ({p.1, p.2} : Finset G)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    have hne : a ≠ b := by
      rintro rfl
      exact hd0 (hab.symm.trans (by simp))
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, card_pair hne⟩, a, by simp, b, by simp, by rw [sub_eq_add_neg]; exact hab⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
    have heq' : ({a, b} : Finset G) = {a', b'} := heq
    simp only [mem_filter, mem_product] at hp hp'
    have ha : a ∈ ({a', b'} : Finset G) := by rw [← heq']; simp
    have hb : b ∈ ({a', b'} : Finset G) := by rw [← heq']; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd (hp.2.symm.trans (by simp)) hd0
    · rfl
    · exact absurd (key _ _ hp.2 hp'.2) hd
    · exact absurd (hp.2.symm.trans (by simp)) hd0
  · intro t ht
    simp only [mem_filter, mem_powersetCard] at ht
    obtain ⟨⟨hts, htc⟩, a, ha, b, hb, hab⟩ := ht
    have hne : a ≠ b := by
      rintro rfl
      exact hd0 (hab.symm.trans (sub_self a))
    refine ⟨(a, b), ?_, pair_eq_of_card_two htc ha hb hne⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨hts ha, hts hb⟩, by rw [← sub_eq_add_neg]; exact hab⟩

/-- For a class equal to its own inverse (the tritone on an even note clock), each unordered pair
is two ordered pairs at interval `d`. -/
theorem two_mul_intervalClassCount_of_eq_neg (s : Finset G) {d : G} (hd0 : d ≠ 0)
    (hd : d = -d) : 2 * s.intervalClassCount d = s.addConvolution (-s) d := by
  have hmaps : (({p ∈ s ×ˢ s | p.1 + -p.2 = d} : Finset (G × G)) : Set (G × G)).MapsTo
      (fun p : G × G => ({p.1, p.2} : Finset G))
      ({t ∈ s.powersetCard 2 | ∃ a ∈ t, ∃ b ∈ t, a - b = d} : Finset (Finset G)) := by
    rintro ⟨a, b⟩ hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    have hne : a ≠ b := by
      rintro rfl
      exact hd0 (hab.symm.trans (by simp))
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, card_pair hne⟩, a, by simp, b, by simp, by rw [sub_eq_add_neg]; exact hab⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← card_add_neg_eq_addConvolution_neg, intervalClassCount,
    card_eq_sum_card_fiberwise hmaps, sum_const_nat (m := 2), mul_comm]
  intro t ht
  simp only [mem_filter, mem_powersetCard] at ht
  obtain ⟨⟨hts, htc⟩, a, ha, b, hb, hab⟩ := ht
  have hne : a ≠ b := by
    rintro rfl
    exact hd0 (hab.symm.trans (sub_self a))
  have hba : b + -a = d := by
    rw [hd, ← hab, neg_sub, sub_eq_add_neg]
  have hpair := pair_eq_of_card_two htc ha hb hne
  subst hpair
  have hfib : {p ∈ {p ∈ s ×ˢ s | p.1 + -p.2 = d} | ({p.1, p.2} : Finset G) = {a, b}} =
      ({(a, b), (b, a)} : Finset (G × G)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hxy⟩, hset⟩
      have hx : x ∈ ({a, b} : Finset G) := by rw [← hset]; simp
      have hy : y ∈ ({a, b} : Finset G) := by rw [← hset]; simp
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd (hxy.symm.trans (by simp)) hd0
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd (hxy.symm.trans (by simp)) hd0
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hts ha, hts hb⟩, by rw [← sub_eq_add_neg]; exact hab⟩, rfl⟩
      · exact ⟨⟨⟨hts hb, hts ha⟩, hba⟩, pair_comm _ _⟩
  have hne' : (a, b) ≠ (b, a) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact hne h.1
  exact (congrArg Finset.card hfib).trans (card_pair hne')

variable [Fintype G]

/-- **The hexachord theorem for interval classes**, on every finite group: a set holding half
the group and its complement have, for every class `d ≠ 0`, as many unordered pairs at that
class. -/
theorem intervalClassCount_compl_eq (s : Finset G) (h : 2 * s.card = Fintype.card G) {d : G}
    (hd0 : d ≠ 0) : sᶜ.intervalClassCount d = s.intervalClassCount d := by
  have hIC := addConvolution_neg_compl_eq s h
  by_cases hdd : d = -d
  · have h1 := two_mul_intervalClassCount_of_eq_neg sᶜ hd0 hdd
    have h2 := two_mul_intervalClassCount_of_eq_neg s hd0 hdd
    rw [hIC] at h1
    omega
  · rw [intervalClassCount_eq_addConvolution_neg _ hdd,
      intervalClassCount_eq_addConvolution_neg _ hdd, hIC]

/-- The complement form for a set of any size, away from the self-inverse classes: the
complement has `|G| - 2|s|` more pairs at class `±d` than the set (written without
subtraction). -/
theorem intervalClassCount_compl_add (s : Finset G) {d : G} (hd : d ≠ -d) :
    sᶜ.intervalClassCount d + 2 * s.card = Fintype.card G + s.intervalClassCount d := by
  have h1 := intervalClassCount_eq_addConvolution_neg sᶜ hd
  have h2 := intervalClassCount_eq_addConvolution_neg s hd
  have h3 := addConvolution_neg_compl_add s d
  omega

/-- The complement form for a set of any size, at a self-inverse class `d = -d ≠ 0` (the
tritone): there the difference is half as large, `(|G| - 2|s|) / 2`. -/
theorem two_mul_intervalClassCount_compl_add (s : Finset G) {d : G} (hd0 : d ≠ 0)
    (hd : d = -d) :
    2 * sᶜ.intervalClassCount d + 2 * s.card = Fintype.card G + 2 * s.intervalClassCount d := by
  have h1 := two_mul_intervalClassCount_of_eq_neg sᶜ hd0 hd
  have h2 := two_mul_intervalClassCount_of_eq_neg s hd0 hd
  have h3 := addConvolution_neg_compl_add s d
  omega

/-- **Blau's generalisation** (Blau 1999, p. 313): for two sets of the same size, the
difference between the complement's count and the set's count at a class `d ≠ 0` is the same
(written without subtraction). Blau states it on the note clock `{1, ..., N}`, comparing every set of
size `a` with the block `{1, ..., a}`; here it holds on every finite group. -/
theorem intervalClassCount_compl_add_eq_of_card_eq (s t : Finset G) (hst : s.card = t.card)
    {d : G} (hd0 : d ≠ 0) :
    sᶜ.intervalClassCount d + t.intervalClassCount d =
      tᶜ.intervalClassCount d + s.intervalClassCount d := by
  by_cases hdd : d = -d
  · have h1 := two_mul_intervalClassCount_compl_add s hd0 hdd
    have h2 := two_mul_intervalClassCount_compl_add t hd0 hdd
    omega
  · have h1 := intervalClassCount_compl_add s hdd
    have h2 := intervalClassCount_compl_add t hdd
    omega

end Finset

namespace ZMod

/-- The interval vector on the twelve-note clock: entry `i` (from `0` to `5`) counts the pairs
of notes of `s` in the interval class `i + 1` (semitone, whole tone, minor third, major third,
fourth, tritone). -/
def intervalVector (s : Finset (ZMod 12)) : Fin 6 → ℕ :=
  fun i => s.intervalClassCount ((i.val + 1 : ℕ) : ZMod 12)

/-- **Babbitt's hexachord theorem**, in its usual form: six notes and the six notes left out
have the same interval vector. -/
theorem intervalVector_compl (s : Finset (ZMod 12)) (h : s.card = 6) :
    intervalVector sᶜ = intervalVector s := by
  funext i
  refine Finset.intervalClassCount_compl_eq s (by rw [ZMod.card]; omega) ?_
  fin_cases i <;> decide +kernel

/-- The diatonic hexachord C D E F G A. -/
example : intervalVector {0, 2, 4, 5, 7, 9} = ![1, 4, 3, 2, 5, 0] := by decide +kernel

/-- Its complement, the five black keys with B, computed directly. -/
example : intervalVector ({0, 2, 4, 5, 7, 9}ᶜ) = ![1, 4, 3, 2, 5, 0] := by decide +kernel

end ZMod
