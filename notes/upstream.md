# What we have sent to other libraries

Issues, comments and pull requests opened under the maintainer's GitHub handle in other Lean
projects (Mathlib, Tau Ceti, PaperLib, cslib, Left to Solve and others), with their state when last
checked. Add a row in the same change that sends one; refresh the states when looking again.

Work by others that we only follow (for instance Tau Ceti roadmap PR 3456, or the Left to Solve
proofs listed in each problem's note) stays in the note of its subject.

| Date | Where | What | Why | State (checked) |
|---|---|---|---|---|
| 2026-12-06 | Tau Ceti roadmap, [issue 4459](https://github.com/TauCetiProject/TauCetiRoadmap/issues/4459) | Issue: should leaf exchange and the tree graph of a multigraph be a new layer of an existing roadmap, or a roadmap of its own? | Where to offer our tree-graph results | Open, label `roadmap-feedback`, no reply (2026-12-12) |
| 2026-12-12 | cslib-frontier, [issue 14813](https://github.com/cslib-community/cslib-frontier/issues/14813#issuecomment-7651564467) | Comment on their issue about name clashes with Tau Ceti: `ContextFreeGrammar.derives_append_iff` is declared by both cslib-frontier and PaperLib, which itself requires cslib-frontier | It kept us from importing cslib-frontier's proved CYK next to PaperLib's parse trees (`MusicConjectures/Grammar/GrammarCNF.lean`) | Closed (not planned) after a re-run of their collision scan: the `derives_append_iff` clash with PaperLib is resolved on cslib-frontier `main`; it reaches us with a PaperLib release built on that `main` (2026-12-21) |
| 2026-12-18 | Tau Ceti roadmap, [PR 3456](https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456#issuecomment-7834068883) (not ours; closed, then reopened) | Comment: asks the author whether the roadmap or its 4.2 proof is meant to go elsewhere; says we host a copy (`notes/known/roadmap-3456/`) and the targets we proved, and that we aim to contribute them back to Tau Ceti | The roadmap was closed as outside Tau Ceti's scope | Reopened by the maintainer who closed it; reply: we may use the code and text of the pull request as we like, and our copy and its credit are fine as they are; scope left to the other maintainers (2026-12-21) |
