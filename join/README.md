# The join with Axiom Math's classification

Here the conjecture holds for every number of notes given the classification of finite simple groups alone. With nothing
assumed, the main library has it for every number up to 300.

A Lean project of its own. It imports this repository's proof of the BCI note clock conjecture and
Axiom Math's formalisation of the classification of finite simple groups
([AxiomMath/CFSG](https://github.com/AxiomMath/CFSG), Apache-2.0, commit `a41915e0`), and removes
hypotheses of `bciNoteClockConjecture_of_classification` that Axiom Math proves.

| hypothesis | here |
|---|---|
| `SporadicOrders`: the orders of the 26 sporadic groups, and at most twice as many automorphisms | proved, `sporadicOrders` (`BCIJoin/Sporadic.lean`) |
| `TauCeti.ClassificationStatement`: the classification | still a hypothesis |
| `SporadicOrderBound`: Maróti's bound on the order of a 2-transitive group, for eleven sporadic groups | proved, `sporadicOrderBound` (`BCIJoin/SporadicBound.lean`), from Mahdi JafariRaviz's proof ([`Maroti/`](Maroti/README.md)) |

`bciNoteClockConjecture_of_classificationStatement` is the conjecture from the classification alone. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`. Axiom Math's repository also proves the
classification; that part (about 200,000 more modules) is not compiled here.

It is not part of the main build, and CI does not check it: Axiom Math's repository is about 13 GB to
clone, and the part used here is about 26,000 modules. Compiling them took about 16 hours on a PC shared
with other work, with 12 modules at a time, then fewer for those that need much memory (one was killed
at 35 GB). The copies of its files in `../CFSG` are not used here: they are replaced by Axiom Math's own.

To build it, with the caches of Mathlib and enough memory: `lake build` in this folder. To reuse a
clone of CFSG that is already compiled, replace the `git` and `rev` of `cfsg` in `lakefile.toml` by
`path`; this is how it was checked. One module of CFSG (`Fi22CentLines`) reads a data file by a path
from the folder of the build: a link `Certificates` here, to the folder `Certificates` of CFSG, is
needed.
