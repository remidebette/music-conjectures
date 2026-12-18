# CFSG (vendored slice)

These files are copied unchanged from Axiom Math's Lean formalisation of the Classification of
Finite Simple Groups, <https://github.com/AxiomMath/CFSG>, commit
`b74053fde8c09f763d5537cedc5270ef8a8676b0` (Lean 4.36.0, Mathlib `fc4f59e`, Tau Ceti `d91980b`:
the same pins as this repository), under the Apache License 2.0 (`LICENSE` here).

Only the Burnside–Schur theorem is taken: `CFSG.burnside_schur` in
`CFSG/Permutation/BurnsideSchur/Main.lean`. A primitive permutation group containing a regular
cyclic subgroup is 2-transitive, or its degree is a prime p and it acts by affine maps of ZMod p
(H. Wielandt, *Finite Permutation Groups*, Academic Press 1964, Theorem 25.3, p. 65). The slice
imports Mathlib only.

The module names and paths are those of the original, so that this folder can be deleted and
replaced by a `[[require]]` of the whole repository later (about 12 GB to clone today). Do not edit
these files; update them by copying again from a newer commit.
