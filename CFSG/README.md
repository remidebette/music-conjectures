# CFSG (vendored slice)

These files are copied unchanged from Axiom Math's Lean formalisation of the Classification of
Finite Simple Groups, <https://github.com/AxiomMath/CFSG>, commit
`b74053fde8c09f763d5537cedc5270ef8a8676b0` (Lean 4.36.0, Mathlib `fc4f59e`, Tau Ceti `d91980b`:
the same pins as this repository), under the Apache License 2.0 (`LICENSE` here).

Two results are taken. The first is the Burnside–Schur theorem: `CFSG.burnside_schur` in
`CFSG/Permutation/BurnsideSchur/Main.lean`. A primitive permutation group containing a regular
cyclic subgroup is 2-transitive, or its degree is a prime p and it acts by affine maps of ZMod p
(H. Wielandt, *Finite Permutation Groups*, Academic Press 1964, Theorem 25.3, p. 65). It
imports Mathlib only.

The second, copied later, from commit `a41915e0ff87cecea74bdae2913db9b498a39c90` (Lean 4.37.0, our pins), is the group of
automorphisms of the alternating group `A_n`, `n ≥ 5`, `n ≠ 6`: it is the symmetric group
(`CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj` in
`CFSG/ThirdParty/QiuzhenCFSG/Theory/AutAlternating.lean`), with the seven files of general lemmas that it imports
(`CFSG/Mathlib/`, `CFSG/Shared/`). They import Mathlib only, and nothing of the classification.

The module names and paths are those of the original, so that this folder can be deleted and
replaced by a `[[require]]` of the whole repository later (about 12 GB to clone today). Do not edit
these files; update them by copying again from a newer commit.
