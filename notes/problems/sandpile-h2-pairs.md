# Conjecture H₂ for other generating pairs: what the computations say

Item f of `sandpile-tonnetz.md`, continued from `sandpile-h2-torus.md` (which proves H₂ for the
square groups with standard generators, the lattices `π^a O`). Exploration only: nothing here is
proved, and nothing is in Lean.

## Setting

A pair `g, h` generating a non-cyclic 3-group `G` of rank two is the same as a lattice
`L ⊂ ℤ²` of relations (`(e, f) ∈ L` when `g^e h^f = 1`) of index `|G|`, with `ℤ²/L` not cyclic.
Write `L` in Hermite form `(A, B, C)`: basis `(A, 0)`, `(B, C)`, `AC = |G|`, `0 ≤ B < A`.
A **step** is a pair `L' ⊂ L` with `[L : L'] = 3` and `3L ⊂ L'`. For each step and each of the
modules of §3–§4 of `sandpile-h2-torus.md` (`𝔹`, the notes' `𝔸`, the triads' `M`), the step
**holds** when `3 I_L N ⊂ I_(L') N`, so that the parts at `L'` are those at `L` plus one, then
parts equal to 1. When it holds for both notes and triads, and both have the same number of
parts at `L'`, H₂ (one box more) passes from `L` to `L'`.

## Data

`explore.py` (scratch, to go into `scripts/sandpile.py` if this is kept) tests every step from
every non-cyclic `L` of index 9, 27 and 81, to index 27, 81 and 243 by the
inclusion itself, modulo `3^(3m + 12)`: 4 + 16 + 52 steps.

* The steps that fail for `𝔹` fail for notes and triads too (3 at index 81, 12 at 243).
* The steps that fail for the notes only are `(3, 0, 3) → (9, 3, 3)` and
  `(9, 0, 9) → (27, 9, 9)`: from `π²O` to `π³O` and from `π⁴O` to `π⁵O`, the even-level failure
  of §4′.
* **Every non-cyclic lattice of index at most 243 has a parent by a step that holds for notes and
  triads**, except `π³O = (9, 3, 3)` and `π⁵O = (27, 9, 9)`, which §4″ treats directly.
  Following such parents always ends at a level `π^a O` (`(3, 0, 3)` is `3O = π²O`). So, at
  index ≤ 243, H₂ for every generating pair follows from the square case and these steps.

## A criterion for the step (conjecture)

For a step `L' ⊂ L` let

    v₁ = max { v_π(f) : f ∈ L, f ∉ L' },    v₂ = min { v_π(f) : f ∈ L', f ∉ 3L },

with `f = (e, f₂)` read as `e + f₂(1 + ω)` in `O` (§4), and `d_v` as in §2 (`3^(v/2)` for even
`v`, `2·3^((v−1)/2)` for odd `v`). **The step holds for `𝔹` exactly when `2d_(v₁) ≥ d_(v₂)`.**
This is the inequality behind Lemma 2 (`x₂²` against `y₁'`): `v₁` is the order of the best
generator lost, `v₂` of the worst one gained. It agrees with all 72 steps above (`crit.py`).

What is left:
1. prove the criterion, by Lemma 2's argument with the two generators of `L'` in place of
   `y₁, y₂` (the linkage of §3 needs only that both ideals are complete intersections primary to
   `𝔪`, which holds for every `L`);
2. the notes' version, by §4′'s criterion `j̄₁ + j̄₂ ∈ 3O` with the leading coefficients of the
   new generators;
3. show that every non-cyclic `L` not of the form `π^a O` has a good parent (true to index 243);
   with §4″ that gives H₂ for every generating pair.
