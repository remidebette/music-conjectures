# Closed Tau Ceti roadmaps

Roadmap pull requests of https://github.com/TauCetiProject/TauCetiRoadmap that were closed
unmerged and touch this library's subjects. For the roadmaps kept here, `roadmap-<n>/` holds a
credited copy of their `Suggested.lean` (Apache-2.0, not built) and a summary in our own words
with routes and sources; the status columns there match the tables below. Offering any of this
back to Tau Ceti is the maintainer's decision.

## Kept here

### 3456, maximally even sets and well-formed scales (`roadmap-3456/`)

Reopened since; kept here all the same (`notes/upstream.md`).

Ten targets as statements and one proof (4.2).

| # | Target | State |
|---|---|---|
| 1.2 | maximally even ⇔ a J-set | proved: `MaximallyEven.isMaximallyEven_iff_exists_jFun` (`KnownResults/Combinatorics/MaximallyEven/Characterisation.lean`) |
| 1.3 | two maximally even sets of one size are rotations | proved: `exists_transpose`, `ncard_range_maximallyEven` |
| 2.1 | maximally even ⇔ mechanical step word | proved: `isMaximallyEven_iff_exists_mechanical` (`Mechanical.lean`) |
| 2.2 | the same for the 0/1 indicator word | proved: `isMaximallyEven_tfae` (`IndicatorWord.lean`) |
| 2.3 | complement; maximally even supersets | proved: `IsMaximallyEven.compl` (`Complement.lean`), `ncard_maximallyEven_superset` (`Supersets.lean`) |
| 2.4 | cardinality equals variety | proved: `IsMaximallyEven.ncard_range_stepRun` (`Variety.lean`) |
| 2.5 | the mechanical word gives a Lyndon word | proved: `ChristoffelScales.isLyndon_lowerMechanical`, `ChristoffelScales.isLyndon_modeSteps_jFun_zero` (`LyndonStepWord.lean`) |
| 3.1 | maximally even ⇔ preimage of an interval | proved: `isMaximallyEven_iff_preimage` (`Preimage.lean`) |
| 3.2 | maximally even ⇔ largest Fourier coefficient at `d` | proved: `MaximallyEven.isMaximallyEven_iff_forall_norm_dft_le` (`Fourier.lean`) |
| 4.2 | two-gap theorem | built here, `KnownResults/Combinatorics/MaximallyEven/TwoGap.lean` |

### 2712, formal languages and automata (`roadmap-2712/`)

Statements only (20 `sorry`).

| # | Target | State |
|---|---|---|
| 1.1 | regular languages closed under concatenation and star | in PaperLib: `Language.IsRegular.mul`, `.kstar` |
| 1.2 | a regular expression's language is regular | in PaperLib: `matches'_isRegular` |
| 1.3 | regular ⇒ some regular expression | in cslib: `Cslib.Language.IsRegular.iff_regex`, on Mathlib's `Language.IsRegular` and `RegularExpression` |
| 2.1–2.3 | minimal automaton: existence, size, uniqueness | proved: `DFA.exists_reindex_eq_of_accepts_eq`, `DFA.isMinimal_iff`, `DFA.IsMinimal.card_eq`, `DFA.IsMinimal.exists_reindex_eq`, `Language.exists_isMinimal` (`KnownResultsCslib/Computability/MinimalDFA.lean`, on cslib-frontier's Myhill–Nerode file) |
| 3.1 | Chomsky normal form | in PaperLib: `Language.IsContextFree.exists_CNF` |
| 3.2 | pumping lemma | in PaperLib on grammars (`ContextFreeGrammar.pumping_lemma`); on languages proved: `Language.IsContextFree.pumping` (`KnownResultsPaperLib/Computability/ContextFreePumping.lean`) |
| 3.3 | `aⁿbⁿcⁿ` is not context-free | proved: `Language.not_isContextFree_anbncn` (`NotContextFreeABC.lean`) |
| 4.1 | context-free closed under union, concatenation, star | in PaperLib: `Language.IsContextFree.add`, `.mul`, `.kstar` |
| 4.2 | regular ⇒ context-free | in PaperLib: `Language.IsRegular.isContextFree` |
| 4.3 | context-free ∩ regular | in PaperLib: `Language.IsContextFree.inf_isRegular` |
| 4.4 | not closed under intersection or complement | proved: `Language.exists_isContextFree_inf_not_isContextFree`, `Language.exists_isContextFree_compl_not_isContextFree` (`ContextFreeNotClosed.lean`) |

### 3379, context-free normal forms and representations (`roadmap-3379/`)

Statements only (12 `sorry`).

| # | Target | State |
|---|---|---|
| 1.1 | Greibach normal form | in PaperLib: `Language.IsContextFree.exists_greibachNormalForm` |
| 2.1 | Dyck language, context-free | in PaperLib: `dyckLanguage`, `isContextFree_dyckLanguage` |
| 2.2 | substitution by context-free languages | proved: `Language.IsContextFree.subst` (`ContextFreeSubstitution.lean`) |
| 2.3 | inverse homomorphic images | in PaperLib: `Language.IsContextFree.preimage_flatMap` |
| 3.1 | Shamir's theorem | proved: `Language.IsContextFree.exists_shamir` (`Shamir.lean`); converse and iff over a finite alphabet, `Language.isContextFree_iff_exists_shamir` (`ShamirConverse.lean`) |
| 3.2 | Chomsky–Schützenberger representation | in cslib-frontier: `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular` (our proof, deleted for it, was `Language.isContextFree_iff_exists_dyckLanguage_inf`) |
| 4.1–4.3 | the hardest context-free language | proved: `Language.isContextFree_ndVersion`, `Language.exists_ndVersion_dyckLanguage_eq_preimage`, `Language.IsContextFree.exists_hardestLanguage`, `Language.isContextFree_of_hardestLanguage` (`HardestContextFree.lean`) |

## Looked at

| PR | Subject | Relevance here |
|---|---|---|
| 3377 | term rewriting and completion | kept in `roadmap-3377/`: 4 targets in PaperLib or cslib (Newman's lemma, critical pairs, Knuth–Bendix criterion, path order), Birkhoff in rewriting form, the ten group rules (termination, confluence) and the word problem for groups proved here (`KnownResultsPaperLib/Computability/TermRewriting/`); confluence of chord-progression rewriting rules |
| 3371 | ω-automata and parity games | kept in `roadmap-3371/`: positional and finite-memory determinacy partly in PaperLib (finite arenas), parity hierarchy partly in cslib, 6 targets missing; looping progressions read forever |
| 3425 | signal detection in Gaussian noise | kept in `roadmap-3425/`: Gaussian ROC area in PaperLib, Neyman–Pearson and the Marcum function partly, the phase-averaged and phase-maximised likelihood ratios missing; the matched filter, for Hearsight's Transcriptor |
| 3311 | expander graphs | superseded: its author resubmitted it as Part II, merged as roadmap PR 3460 (beside 3069, spectral graph theory); nothing to keep. Of possible use for the spectral gap of Tonnetz-like Cayley graphs |
| 717 | certified permutation-group computation | low: closed after reviews went unanswered; Schreier–Sims for chord symmetry groups |
