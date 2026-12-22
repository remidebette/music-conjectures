module

public import PaperLibDropped.Combinatorics.SimpleGraph.CayleyEdgeHamiltonian
public import PaperLibDropped.Combinatorics.Words.SturmianRotation
public import PaperLibDropped.Computability.ContextFree.Weighted

/-!
# Copies of code PaperLib dropped: the ones we use

Modules PaperLib (google-deepmind/formal-papers) dropped at release v4.37.0 and did not
reinstate, copied from its `v4.36.0` tag (Apache-2.0; AI-written and agent-reviewed). This root,
in the default target, imports the three our libraries use (`CayleyEdgeHamiltonian`,
`SturmianRotation`, `Weighted`); the other copies, kept for later use, are in the on-demand
target `PaperLibDroppedUnused` (`PaperLibDroppedUnused.lean`, `PaperLibDropped/README.md`).
Delete each once upstream has it.
-/
