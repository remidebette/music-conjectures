module

public import KnownResultsPaperLib.Combinatorics.MaximallyEven.ChristoffelScales
public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons
public import KnownResultsPaperLib.Combinatorics.Additive.GoodClocks
public import KnownResultsPaperLib.Combinatorics.Additive.VuzaConstruction
public import KnownResultsPaperLib.Combinatorics.Additive.HexachordDiffCount
public import KnownResultsPaperLib.Computability.FiniteLanguage

/-!
# KnownResultsPaperLib

Results that are already in the literature and were not found in Lean, like those of
`KnownResults`, but whose proofs use PaperLib (Google DeepMind's formal-papers, AI-written and
only agent-reviewed). They cannot be offered to Tau Ceti or Mathlib as they are: a file here
moves to `KnownResults` (and its PaperLib imports are swapped) once the PaperLib lemmas it uses
are in Tau Ceti or Mathlib. `notes/known/README.md` lists them with their sources and says which
library each is in.

The rules are those of `KnownResults`, except for PaperLib:

* a file here imports Mathlib, Tau Ceti, PaperLib and `KnownResults`, never `MusicConjectures`
  (CI checks); `MusicConjectures` may import it, `KnownResults` may not;
* one result (or one small family) per file, in the folder of its field as Mathlib names it, the
  same folders as `KnownResults`;
* the module docstring names the source with pages, the PaperLib statements it relies on (read
  for that use), and what differs from the source's statement. Anything depending on a PaperLib
  `@[megatheorem]` axiom fails `scripts/CheckAxioms.lean`.

Files moved here from `MusicConjectures/` keep their namespaces (`ChristoffelScales`,
`MusicConjectures.TilingCanons`), so the names of their declarations did not change.
-/

@[expose] public section
