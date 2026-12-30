# Maroti (vendored slice)

One file from Mahdi JafariRaviz's Lean formalisation of the orders of primitive permutation groups,
<https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups>, commit
`024b9e6b063e6f74f60025cf52f70a0578f1eca0`, under the Apache License 2.0 (`LICENSE` here).

`Maroti/Alternating/Bochert.lean` proves Bochert's theorem (`Maroti.bochert`): a primitive group of
permutations of `m` points that does not contain the alternating group has index at least
`⌊(m + 1) / 2⌋!` in the symmetric group (A. Bochert, Math. Ann. 33 (1889) 572–583; H. Wielandt,
*Finite Permutation Groups*, Academic Press 1964, Theorem 14.2), and the bound 30 for `m = 8`. It
imports Mathlib only, and nothing of the classification of finite simple groups.

**Changed here:** the file was ported to Lean 4.37 (deprecated Mathlib names replaced: `support`
by `supportFinset` and its lemmas, `Finset.nonempty_iff_ne_empty` by `Finset.ne_empty_iff_nonempty`)
and the lines this made too long were broken. Statements and proofs are otherwise those of the
original.

The module name and path are those of the original, so that this folder can be deleted and replaced
by a `[[require]]`, or by Mathlib's version if it gains one.
