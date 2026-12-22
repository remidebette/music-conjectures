# Tau Ceti roadmap 2712: formal languages and automata (closed)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/2712
(*FormalLanguagesAndAutomata*, by Brett Koonce, branch `formal-languages` of
brettkoonce/TauCetiRoadmap, last head `defb2e4`) was closed unmerged on 2026-12-17 as outside
Tau Ceti's scope, with the branch kept. Its `Suggested.lean` is copied in this folder under its
Apache-2.0 licence, not built here. **Every target there is a `sorry`: nothing is proved.** Its
README (proof routes) is not copied; below, in our words, are its targets, how it planned to prove
them, and where they stand at our pin (Mathlib, PaperLib, cslib, our library).

Sources it names: J. Gallier and J. Quaintance, *Introduction to the Theory of Computation:
Languages, Automata and Grammars*, CIS5110 notes, University of Pennsylvania (2026): Prop. 5.6
p. 140, Props 6.9–6.10 p. 165, Thms 6.13 p. 169 and 6.14 p. 171, Props 7.4 p. 218 and 7.6
p. 222, Thm 7.15 p. 246, Prop. 7.16 p. 250, Ex. 7.26 p. 251, §7.16 p. 275. J. Watrous,
*Introduction to the Theory of Computing*, CS 360 notes, University of Waterloo (2020): Thm 4.2
p. 32, Prop. 4.8 p. 41, Thm 4.9 p. 42, Thm 8.2 p. 83, Thms 9.1 p. 87, 9.2 p. 90, 9.3 p. 92,
Lemma 10.1 p. 97, Prop. 10.2 p. 101, §10.3 p. 105. (Which theorem goes with which target: see
the roadmap's README at the commit above.)

PaperLib is AI-written and agent-reviewed; its statements below were matched by name and should be
checked before relying on them.

| # | Target (our summary) | Planned route (our summary) | At our pin |
|---|---|---|---|
| 1.1 | regular languages are closed under concatenation and Kleene star | product and star constructions on ε-NFAs | have: PaperLib `Language.IsRegular.mul`, `IsRegular.kstar` (`Automata/KleeneClosure.lean`); cslib also |
| 1.2 | the language of a regular expression is regular | induction on the expression with 1.1 | have: PaperLib `matches'_isRegular` |
| 1.3 | every regular language over a finite alphabet is the language of a regular expression | state elimination (McNaughton–Yamada paths through states `< k`) | have: cslib `Cslib.Language.IsRegular.iff_regex` (`Computability/Languages/RegularLanguage.lean`), on Mathlib's `Language.IsRegular` and `RegularExpression`, through `nfa_eq_regex` |
| 2.1 | accessible (cslib-frontier: reachable) and reduced automata; a reduced accessible DFA is a reindexing of the quotient automaton | quotient by the Nerode congruence | proved: `DFA.exists_reindex_eq_toDFA` (`KnownResultsCslib/Computability/MinimalDFA.lean`) |
| 2.2 | a minimal DFA exists, and it has as many states as the language has left quotients | the left-quotient automaton | proved: `Language.exists_isMinimal`, `DFA.IsMinimal.card_eq`, `DFA.isMinimal_iff` (`MinimalDFA.lean`) |
| 2.3 | two minimal DFAs of one language are isomorphic | both are isomorphic to the left-quotient automaton | proved: `DFA.IsMinimal.exists_reindex_eq`, `DFA.exists_reindex_eq_of_accepts_eq` (`MinimalDFA.lean`) |
| 3.1 | every context-free language has a Chomsky normal form grammar (empty word apart) | remove ε- and unit rules, then split long rules | have: PaperLib `IsContextFree.exists_CNF` (`ContextFree/GreibachNormalForm.lean`) |
| 3.2 | pumping lemma for context-free languages | a long word has a parse tree with a repeated nonterminal on one path | have (grammar form): PaperLib `pumping_lemma` (`ContextFree/Basic.lean`); on languages proved: `Language.IsContextFree.pumping` (`KnownResultsPaperLib/Computability/ContextFreePumping.lean`) |
| 3.3 | `aⁿbⁿcⁿ` is not context-free | pumping | proved: `Language.not_isContextFree_anbncn` (`KnownResultsPaperLib/Computability/NotContextFreeABC.lean`) |
| 4.1 | context-free languages are closed under union, concatenation and star | disjoint grammars with a new start symbol | have: PaperLib `Language.IsContextFree.add`, `.mul`, `.kstar` (`ContextFree/Closure.lean`) |
| 4.2 | regular languages are context-free | a right-linear grammar from a DFA | have: PaperLib `IsRegular.isContextFree` |
| 4.3 | context-free ∩ regular is context-free | product of a grammar (or PDA) with a DFA | have: PaperLib `IsContextFree.inf_isRegular` |
| 4.4 | context-free languages are not closed under intersection or complement | `aⁿbⁿcᵐ ∩ aᵐbⁿcⁿ`, then De Morgan with 4.1 | proved: `Language.exists_isContextFree_inf_not_isContextFree`, `Language.exists_isContextFree_compl_not_isContextFree` (`KnownResultsPaperLib/Computability/ContextFreeNotClosed.lean`) |

Ours, for comparison: `MusicConjectures/Grammar/` proves harmony grammars context-free
(`isContextFree_language`, `closes_isContextFree`), one deterministic context-free
(`closes_isDeterministicContextFree`), and a language not regular (`not_isRegular_language`).
