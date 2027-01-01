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

## The last step: remove the classification hypothesis

Not done, and **the Lean below is not yet built**. It needs `CFSG.Statement` of Axiom Math's repository compiled (226,266
modules, in place of about 26,000).

**The theorem to use** is in `CFSG/Statement.lean`, at the commit above:

```lean
theorem CFSG.classification_finite_simple_groups
    (G : Type) [Group G] [Finite G] [IsSimpleGroup G] :
    ∃ i : TauCeti.CFSGIndex, Nonempty (G ≃* i.Group)
```

It says the same as `TauCeti.ClassificationStatement.{0}`, but Lean does not accept one for the other directly: Tau Ceti
does not expose the body of that definition to other modules. `TauCeti.classificationStatement_iff` goes from one to the
other. This passage was checked on its own, with the theorem's statement as a hypothesis.

**The file to add**, `join/BCIJoin/Final.lean` (draft, not yet built):

```lean
module

public import BCIJoin.SporadicBound
import CFSG.Statement

/-!
# The BCI note clock conjecture, with no hypothesis

The classification of finite simple groups is Axiom Math's theorem
`CFSG.classification_finite_simple_groups` (github.com/AxiomMath/CFSG, Apache-2.0,
`CFSG/Statement.lean`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

/-- Axiom Math's theorem, in the form that Tau Ceti states. -/
theorem classificationStatement : TauCeti.ClassificationStatement.{0} :=
  TauCeti.classificationStatement_iff.2 CFSG.classification_finite_simple_groups

/-- **The conjecture**: a note clock is BCI exactly for the numbers of notes it names. -/
theorem bciNoteClockConjecture : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_classificationStatement classificationStatement

end OrbitCover.Squarefree
```

and the line `public import BCIJoin.Final` in `join/BCIJoin.lean`.

**To check it**, in this folder:

1. `lake build --wfail BCIJoin` (the strict build: a warning fails it).
2. `lake env lean axioms.lean`, where `axioms.lean` is a file, not to commit, that holds

   ```lean
   import BCIJoin
   #print axioms OrbitCover.Squarefree.bciNoteClockConjecture
   #check (OrbitCover.Squarefree.bciNoteClockConjecture :
     OrbitCover.BCINoteClockConjecture)
   ```

   Expected: `propext`, `Classical.choice` and `Quot.sound`, and nothing else. `sorryAx`, `Lean.ofReduceBool` or any other
   name means that the conjecture is not proved yet.

Two things may go wrong. Importing all of `CFSG.Statement` may bring a declaration that has the same name as one of ours or
of `Maroti/`: the error names both, and ours is the one to rename. And the import itself may need much memory, which has
not been measured.

**To update afterwards**, in the same change:

- this file: the opening lines, the row of `TauCeti.ClassificationStatement` in the table, the paragraph on the axioms, the
  sizes and the compile time, and this section, which goes;
- [`notes/problems/bci-readers-guide.md`](../notes/problems/bci-readers-guide.md): the words "given the classification" in the
  theorem, the last row of the table, point 3 of "What only a reader can check" (the hypothesis becomes a theorem, and the
  list of groups no longer needs to be trusted), and "Checking it by machine";
- [`notes/problems/bci-cyclic-step.md`](../notes/problems/bci-cyclic-step.md): a row in the table of results, and the
  paragraph on `SporadicOrders` and `SporadicOrderBound`, which says that one hypothesis is left;
- [`notes/problems/bci-note-clocks.md`](../notes/problems/bci-note-clocks.md): the rows of the "if" half;
- the docstring of `BCINoteClockConjecture` (`MusicConjectures/Chords/BCINoteClocks.lean`), which says what is proved.

`README.md` at the root and `notes/known/README.md` need no change: neither says what the conjecture still assumes.
