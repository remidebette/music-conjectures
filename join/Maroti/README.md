# Maróti's bound for eleven sporadic groups (copied files)

22 files from Mahdi JafariRaviz's Lean formalisation of the orders of primitive permutation groups,
<https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups>, commit
`024b9e6b063e6f74f60025cf52f70a0578f1eca0`, under the Apache License 2.0 (`LICENSE` here).

The theorem is A. Maróti, *On the orders of primitive groups*, J. Algebra 258 (2002), 631–640,
Theorem 1.1. These files are the part on the sporadic groups `J2`, `HS`, `McL`, `He`, `Ru`, `Th`,
`Co1`, `J4`, `Fi24'`, `B` and `M` (`Sporadic/`), and what it imports. They need Axiom Math's CFSG
(Lean 4.37), but not the classification itself. Mahdi JafariRaviz's repository proves the whole
theorem from the classification, on Lean 4.36.

**Changed here**, to compile with Lean 4.37 and commit `a41915e0` of CFSG. The files changed say so
at their head; the others are the original ones. No statement of a theorem was changed.

| file | change |
|---|---|
| `MinDegree/Heisenberg.lean` | two deprecated names of Mathlib |
| `Sporadic/Co1.lean` | a lemma that CFSG no longer has (two elements of an extraspecial group that do not commute) is proved in place |
| `Sporadic/Fi24.lean` | a lemma that is no longer imported (elements of order 2 commute) is proved in place |
| `Sporadic/He.lean` | `SecS.andT` replaced by `CFSG.KS.Mat3.andB_true3`; one more import |
| `Sporadic/HS.lean` | the certificate has another name and module; a lemma on normalisers is proved in place; one name made unambiguous |
| `Sporadic/J2.lean` | the certificate has another name and module |
| `Sporadic/McL.lean` | another module is imported |
| `Sporadic/MonsterSimple.lean` | the two theorems on the monster have another name and module |
| `Sporadic/Ru.lean` | one more import |
| `Sporadic/Th.lean` | a lemma that CFSG no longer has (an element of `ZMod 2` is 0 or 1) is proved in place |

One more file of the same repository, on alternating groups, is in [`../../Maroti`](../../Maroti/README.md).
