# The join with Axiom Math's classification

A Lean project of its own. It imports this repository's proof of the BCI note clock conjecture and
Axiom Math's formalisation of the classification of finite simple groups
([AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), Apache-2.0, commit `a41915e0`), and removes
hypotheses of `bciNoteClockConjecture_of_classification` that Axiom Math proves.

| hypothesis | here |
|---|---|
| `SporadicOrders`: the orders of the 26 sporadic groups, and at most twice as many automorphisms | proved, `sporadicOrders` (`BCIJoin/Sporadic.lean`) |
| `TauCeti.ClassificationStatement`: the classification | still a hypothesis |
| `SporadicOrderBound`: Maróti's bound on the order of a 2-transitive group, for eleven sporadic groups | still a hypothesis |

`bciNoteClockConjecture_of_classification'` is the conjecture from the last two. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`.

It is not part of the main build, and CI does not check it: Axiom Math's repository is about 13 GB to
clone, and the part used here is 25,492 modules. Compiling them took about 16 hours on a PC shared
with other work, with 12 modules at a time, then fewer for those that need much memory (one was killed
at 35 GB). The copies of its files in `../CFSG` are not used here: they are replaced by Axiom Math's own.

To build it, with the caches of Mathlib and enough memory: `lake build` in this folder. To reuse a
clone of CFSG that is already compiled, replace the `git` and `rev` of `cfsg` in `lakefile.toml` by
`path`; this is how it was checked.
