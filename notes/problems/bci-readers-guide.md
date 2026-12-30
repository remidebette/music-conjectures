# A guide for an outside reader: which cyclic groups are BCI

One page for a reader who knows finite groups or Cayley graphs and wants to check the result without the rest of the
repository. The question and its history: [`bci-note-clocks.md`](bci-note-clocks.md). The full account of the proof:
[`bci-cyclic-step.md`](bci-cyclic-step.md).

## The statement, without music

For `A ⊆ Z_n`, let `H(A)` be the cyclic Haar graph (bi-Cayley graph): two copies of `Z_n`, with `(0, i)` joined to `(1, i + a)` for
`a ∈ A`. The group `Z_n` is *BCI* when `H(A) ≅ H(B)` implies `B = uA + t` for a unit `u`.

> **Theorem** (given the classification of finite simple groups). For `n ≥ 1`, `Z_n` is BCI if and only if `n = 9`, or `n` is `k`, `2k` or `4k` with
> `k` odd and squarefree.

The numbers `k`, `2k`, `4k` of the theorem are called *admissible* below. It is the cyclic case of Problem 2.13 of T. Dobson and G. Robson, "On the BCI problem", arXiv:2411.07652, p. 7.

| part | assumes | where a machine checks it |
|---|---|---|
| "only if" | nothing | the main library, built by CI |
| "if", for the admissible `n ≤ 300` and some infinite families | nothing | the main library, built by CI |
| "if", for every `n` | the classification, the orders of the sporadic groups and a case of a theorem of Maróti | the main library, built by CI |
| "if", for every `n` | the classification alone | the separate project [`join/`](../../join/README.md), built on a PC and not by CI |

## What only a reader can check

Lean checks the proofs, not that the statements say what is meant. These are the places to look at, in this order.

1. **The definition of BCI** (`IsBCI` in `Chords/BCINoteClocks.lean`; `NerveIso`, `OrbitCover.AffineEquiv`, not Mathlib's, and
   `nerveIso_iff_blocks` in `Chords/OrbitCover.lean`). Lean compares sets of one size, and asks for a permutation of `Z_n` that carries the sets
   `x − A` onto the sets `y − B`. Is that the BCI property of the literature? Two remarks, on paper and not in Lean:
   - *From sets to graphs.* If `A` has a period, the sets `x − A` repeat, all of them equally often; as many different ones for `A` as for `B`
     means the same number of repeats. So the permutation gives an isomorphism of `H(A)` and `H(B)` that keeps the sides, and conversely.
   - *Sides.* Let `A` be nonempty. Each connected part of `H(A)` has an automorphism that exchanges its two sides, `(i, x) ↦ (i + 1, −x)` followed by a
     translation. So any isomorphism can be corrected part by part until it keeps the sides.
2. **The conjecture itself** (`BCINoteClockConjecture`, same file): two lines.
3. **The classification as assumed** (`TauCeti.ClassificationStatement`, in the Tau Ceti library): each finite simple group is
   isomorphic to one of a list of groups built there. If the list missed a group, by a wrong construction for instance, the hypothesis would be
   false, and the theorem would say nothing. Axiom Math's CFSG proves this same statement in Lean; `join/` does not use that proof yet.
4. **Whether it was known.** The papers are listed in [`bci-note-clocks.md`](bci-note-clocks.md), "What is known". For `n` odd and squarefree
   it follows from I. Kovács and G. Somlai, "Dihedral groups of square-free order are DCI-groups", arXiv:2509.02778 (preprint), Theorem 1.3, p. 2,
   so this half is not new here. A reference for `2k` or `4k`, `k` with two primes or more, would be welcome.

## The proof in six steps

1. *Only if.* A divisor of a BCI number is BCI. Two explicit sets on each of 8, 18, 27, `p²` (`p ≥ 5`) and `9p` elements exclude the rest
   (`IsBCI.eq_nine_or_exists`, `BCISlides`).
2. *Babai's idea.* `Z_n` acts on `H(A)`, regularly on each side. It is enough to conjugate two such cyclic groups in the group of automorphisms of
   `H(A)` that keep the sides. After L. Babai, Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1.
3. *The cyclic step.* Let a permutation group `H` on `N` points hold two full cycles `c` and `c'`, and let `ℓ` be the largest prime of `N`. Some
   conjugate of `c'` in `H` has the same orbits as `c` for the subgroups of order `ℓ` (`CyclicStep`, `BCICyclicStep`). For an admissible `n`, this for all
   the divisors of `n` is enough (`isBCI_of_cyclicStep`, `BCIOfCyclicStep`). To go from equal orbits to conjugate groups is a proof of its own:
   sections 3 to 5 of [`bci-cyclic-step.md`](bci-cyclic-step.md).
4. *Minimal groups.* The step holds if a minimal subgroup that controls the full cycles is solvable (`MinimalSolvable`, `BCIOfSolvable`). This is
   Theorem 1.8 (p. 593) of M. Muzychuk, Discrete Math. 197/198 (1999), 589–606. For admissible `N`, Lean proves it from step 5, after his proof
   (`BCIMinimalSolvable`).
5. *One prime.* Let `G` be primitive on `n` points with a full cycle, `n > 4` admissible and not a prime. Then `G` holds all the even permutations,
   or some prime `r` divides `n` while `r²` does not divide `|G|` (`PrimitivePrimeOnce`, `BCIMinimalSolvable`).
6. *Simple groups.* `G` is 2-transitive, with a simple normal subgroup `T` whose centraliser is trivial. Step 5 is then checked for each family of the
   classification (`SimplePrimeOnce`, `BCISimpleGroups`): the table in section 7 of [`bci-cyclic-step.md`](bci-cyclic-step.md) names the theorem
   and the file for each. The two facts on the sporadic groups are used here, and only here.

The classification comes in at step 6 only. A reader who prefers the literature can stop at step 4 and use Muzychuk's theorem instead
(`bciNoteClockConjecture_of_minimalSolvable`); its proof uses the classification too.

## Checking it by machine

- *Main library:* `lake exe cache get`, then `lake build MusicConjectures.Chords.BCIChevalleyLie`. Then, in a Lean file that imports this module,
  `#print axioms OrbitCover.Squarefree.bciNoteClockConjecture_of_classification` should print `propext`, `Classical.choice` and
  `Quot.sound` only.
- *From the classification alone:* [`join/README.md`](../../join/README.md). It needs a large part of Axiom Math's CFSG to be compiled.
- *Without Lean:* `node scripts/bci_note_clocks.js 3 30` tests every set of at most `n/2` elements (the complements cover the others).
