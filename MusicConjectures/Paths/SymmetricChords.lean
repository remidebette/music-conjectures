module

public import KnownResults.Combinatorics.Graph.ArcTransitiveHaar
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Set.Card

/-!
# A conjecture: the chords whose notes are all interchangeable

Take a chord `S` on `n` notes, and join each of its transpositions `x + S` to the notes it contains:
this is the cyclic Haar graph of `S` (`SimpleGraph.cyclicHaar`). For three notes it is also the graph
of the triads (`FairClock.triadIsoCyclicHaar`). The notes of the chord are interchangeable when this
graph is arc-transitive. Which chords have this property? To list all of them is
an open problem, as it is for all the Cayley graphs of dihedral groups.

One reason for it is an affine map `x ↦ r x + t` that goes round all the notes of the chord
(`IsAffineOrbit`), and it is always enough (`IsAffineOrbit.isArcTransitive`).

**The conjecture** (`PrimeChordConjecture`): when the number `p` of notes is prime and the chord is
connected, this is the only reason, except on a few numbers of notes `n` that depend on `p`
(`IsExceptional p n`):

* `n = (p + 1) r` with `r` a divisor of `p - 1`;
* `n = 1 + q + ... + q ^ m` when `p = 1 + q + ... + q ^ (m - 1)` for a prime power `q` and `m ≥ 2`,
  the number of points of a projective space whose hyperplanes have `p` points.

**Proved here**: the case of three notes (`primeChordConjecture_three`), where the exceptions are
`n = 4`, `n = 8`, and `n = 7`, which has the affine reason too.

**Not proved**: `p = 5`, which should follow from the classification of I. Antončič, A. Hujdurović
and K. Kutnar, "A classification of pentavalent arc-transitive bicirculants", J. Algebraic Combin.
41 (2015) 643–668 (the comparison is not done), and all `p ≥ 7`. Computed by
`scripts/symmetric_chords.js` and `scripts/symmetric_chords.py`, not proved: there is no
counterexample for `p = 3` and `n ≤ 200`, `p = 5` and `n ≤ 100`, `p = 7` and `n ≤ 49`, `p = 11` and
`n ≤ 26`, `p = 13` and `n ≤ 28`, and every exceptional `n` in these ranges does have a chord.

**Sources.** A. Devillers, M. Giudici, W. Jin, "Arc-transitive bicirculants", J. London Math. Soc.
105 (2022), arXiv:1904.06467, Corollary 6.1, p. 19: an arc-transitive bicirculant of prime valency
is a normal cover of a graph in a short list; which covers occur is not said. The statement of the
conjecture is ours.
-/

@[expose] public section

namespace SymmetricChords

open SimpleGraph SimpleGraph.CyclicHaar

variable {n : ℕ}

/-- The chord is the orbit of one of its notes under an affine map `x ↦ r x + t`, `r` invertible. -/
def IsAffineOrbit (S : Set (ZMod n)) : Prop :=
  ∃ (r : (ZMod n)ˣ) (t a : ZMod n), S = Set.range fun i : ℕ => (fun x => r * x + t)^[i] a

/-- The numbers of notes `n` where chords of `p` notes have other reasons to be symmetric. -/
def IsExceptional (p n : ℕ) : Prop :=
  (∃ r, r ∣ p - 1 ∧ n = (p + 1) * r) ∨
  ∃ q m, IsPrimePow q ∧ 2 ≤ m ∧ p = ∑ i ∈ Finset.range m, q ^ i ∧
    n = ∑ i ∈ Finset.range (m + 1), q ^ i

/-- The conjecture for chords of `p` notes. -/
def ChordConjecture (p : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (S : Set (ZMod n)), S.ncard = p →
    AddSubgroup.closure {d | ∃ s ∈ S, ∃ t ∈ S, d = s - t} = ⊤ →
    (cyclicHaar S).IsArcTransitive → IsAffineOrbit S ∨ IsExceptional p n

/-- **The conjecture**: for a prime number of notes, the notes of a connected chord are
interchangeable only when an affine map goes round its notes, but for the exceptional `n`. -/
def PrimeChordConjecture : Prop := ∀ p : ℕ, p.Prime → ChordConjecture p

/-- An affine map that goes round the notes is enough, whatever their number. -/
theorem IsAffineOrbit.isArcTransitive [NeZero n] {S : Set (ZMod n)} (h : IsAffineOrbit S) :
    (cyclicHaar S).IsArcTransitive := by
  obtain ⟨r, t, a, rfl⟩ := h
  set f : ZMod n → ZMod n := fun x => r * x + t with hf
  have hinj : Function.Injective f := fun x y hxy =>
    r.isUnit.mul_left_cancel (add_right_cancel hxy)
  -- the map keeps the orbit
  have hS : ∀ x, x ∈ Set.range (fun i : ℕ => f^[i] a) ↔ f x ∈ Set.range fun i : ℕ => f^[i] a := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, Function.iterate_succ_apply' f i a⟩
    · rintro ⟨i, hi⟩
      obtain ⟨m, hm, hper⟩ := hinj.mem_periodicPts a
      refine ⟨i + (m - 1), hinj ?_⟩
      change f (f^[i + (m - 1)] a) = f x
      rw [← Function.iterate_succ_apply' f, show (i + (m - 1)).succ = i + m by omega,
        Function.iterate_add_apply, hper.eq]
      exact hi
  refine isArcTransitive_of_neighbours a ?_
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => exact ⟨RelIso.refl _, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨φ, h0, h1⟩ := ih
    refine ⟨φ.trans (affineIso r t 0 hS), ?_, ?_⟩
    · rw [RelIso.trans_apply, h0]
      exact congrArg Sum.inl (by simp)
    · rw [RelIso.trans_apply, h1]
      exact congrArg Sum.inr ((add_zero _).trans (Function.iterate_succ_apply' f i a).symm)

/-- **The case of three notes.** -/
theorem primeChordConjecture_three : ChordConjecture 3 := by
  intro n _ S hS hgen h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hS
  have hgen' : AddSubgroup.closure {b - a, c - a} = ⊤ := by
    rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
    have hb : b - a ∈ AddSubgroup.closure {b - a, c - a} :=
      AddSubgroup.subset_closure (by simp)
    have hc : c - a ∈ AddSubgroup.closure {b - a, c - a} :=
      AddSubgroup.subset_closure (by simp)
    have key : ∀ s ∈ ({a, b, c} : Set (ZMod n)), s - a ∈ AddSubgroup.closure {b - a, c - a} := by
      rintro s (rfl | rfl | rfl)
      · rw [sub_self]; exact zero_mem _
      · exact hb
      · exact hc
    rintro d ⟨s, hs, t, ht, rfl⟩
    rw [← sub_sub_sub_cancel_right s t a]
    exact sub_mem (key s hs) (key t ht)
  rcases (isArcTransitive_cyclicHaar_iff hab hbc hac hgen').mp h with h1 | ⟨h1 | h1, -⟩
  · refine Or.inl ?_
    obtain ⟨U, V, hUV⟩ := AddSubgroup.mem_closure_pair.mp
      (show (1 : ZMod n) ∈ AddSubgroup.closure {b - a, c - a} by rw [hgen']; trivial)
    obtain ⟨d, z, hd⟩ := exists_affine_of_eq_zero (c := ![a, b, c]) (u := U) (v := V)
      (by simpa [zsmul_eq_mul] using hUV) (by
        change (b - a) ^ 2 - (b - a) * (c - a) + (c - a) ^ 2 = 0
        linear_combination h1)
    have d0 : (d : ZMod n) * a + z = b := hd 0
    have d1 : (d : ZMod n) * b + z = c := hd 1
    have d2 : (d : ZMod n) * c + z = a := hd 2
    refine ⟨d, z, a, Set.Subset.antisymm ?_ ?_⟩
    · rintro x (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, d0⟩
      · exact ⟨2, (congrArg (fun y => (d : ZMod n) * y + z) d0).trans d1⟩
    · rintro _ ⟨i, rfl⟩
      induction i with
      | zero => exact Or.inl rfl
      | succ i ih =>
        simp only [Function.iterate_succ_apply'] at ih ⊢
        rcases ih with h2 | h2 | h2 <;> rw [h2]
        · exact Or.inr (Or.inl d0)
        · exact Or.inr (Or.inr d1)
        · exact Or.inl d2
  · exact Or.inr (Or.inl ⟨1, by decide, h1⟩)
  · exact Or.inr (Or.inl ⟨2, by decide, h1⟩)

end SymmetricChords
