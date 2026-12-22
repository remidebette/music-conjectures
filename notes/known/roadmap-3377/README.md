# Tau Ceti roadmap 3377: term rewriting and completion (closed)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3377
(*TermRewritingAndCompletion*, by Brett Koonce, branch `term-rewriting-completion` of
brettkoonce/TauCetiRoadmap, last head `23a1fb2`) was closed unmerged on 2026-12-17 as outside
Tau Ceti's scope. Its `Suggested.lean` is copied in this folder under its Apache-2.0 licence, not
built here. **Every target there is a `sorry`: nothing is proved.** Its README (proof routes) is
not copied; below, in our words, are its targets, how it planned to prove them, and where they
stand at our pin (Mathlib, PaperLib, cslib, Tau Ceti, our library).

Sources it names: J. W. Klop, *Term rewriting systems: from Church–Rosser to Knuth–Bendix and
beyond*, CWI report CS-R9013 (1990): §1, 1.3.1, §2.1 with Table 5, Thm 2.1.1 (with Table 4),
Def. 2.2.1, 2.2.2 with Figure 3, Thm 2.2.3. J. W. Klop, *Term rewriting systems: a tutorial*, CWI
note CS-N8701 (1987): §2.1, §4 with Table 12, Thms 4.1 and 4.2. J. Endrullis, C. Kop,
F. van Raamsdonk, *ISR 2026 basic track*, Part 6 (slides on recursive path orders): slide 7.
Cited through Klop and those slides: D. E. Knuth and P. B. Bendix, *Simple word problems in
universal algebras* (1970); G. Huet, *Confluent reductions*, J. ACM 27 (1980); S. Kamin and
J.-J. Lévy on the lexicographic path order (1980). (Which theorem goes with which target: see the
roadmap's README at the commit above.)

Sources for what is proved here (printed pages): Klop 1990, Thm 2.1.1, p. 7, Tables 4 and 5, p. 8, Def. 2.2.1, 2.2.2 and Thm 2.2.3, p. 10; Klop 1987, §4, p. 23, Table 12, p. 25, Thms 4.1 and 4.2, p. 26.

Its definitions (numbered 1.1, 2.1, 3.1, 4.1) are the one-step rewrite relation of a rule set on
Mathlib's first-order terms, critical pairs, the lexicographic path order (the first and third
copied from another roadmap, WellQuasiOrdersAndKruskal), and the ten group rules of Knuth and
Bendix. PaperLib has its own versions of the first three: `TermRewriteStep`,
`IsFirstOrderCriticalPair` (built from most general unifiers of renamed-apart rules) and `Lpo`, all
in `Computability/TermRewriting/ConfluenceCriticalPairs/NewmanKnuthBendixRpo.lean`, on Mathlib's
`FirstOrder.Language.Term`.

PaperLib is AI-written and agent-reviewed; its statements below were matched by name and should be
checked before relying on them.

| # | Target (our summary) | Planned route (our summary) | At our pin |
|---|---|---|---|
| 1.2 | two terms are equal by the equations used both ways exactly when they agree in every model of the equations (Birkhoff, in rewriting form) | soundness by induction on the conversion; completeness through the term model, the quotient by convertibility | proved: `Computability.RewritingLambda.eqvGen_termRewriteStep_iff` (`KnownResultsPaperLib/Computability/TermRewriting/BirkhoffConversion.lean`), through PaperLib's congruence quotients; PaperLib's `derives_iff_forall_modelsFinEquations` is the same theorem for its derivation calculus |
| 1.3 | Newman's lemma: a terminating, locally confluent relation is confluent | well-founded induction along the converse relation | have: PaperLib `newmanLemma_confluent_of_sn_local` (`NewmanKnuthBendixRpo.lean`) and `Relation.isConfluent_of_isTerminating_of_isLocallyConfluent` (`Logic/ProofTheory/Rewriting.lean`); cslib `LocallyConfluent.terminating_toConfluent` (`Foundations/Relation/Confluence.lean`, no longer a dependency of PaperLib at Lean 4.37) |
| 2.2 | critical pair lemma: local confluence of rewriting exactly when every critical pair is joinable | case analysis on where the two redexes sit: apart, nested inside a variable, or overlapping | have (for its own critical pairs, variables an infinite type): PaperLib `firstOrderCriticalPairs_joinable_iff_local` |
| 2.3 | Knuth–Bendix criterion: a terminating rewrite relation is confluent exactly when every critical pair is joinable | 2.2 with Newman's lemma | have: PaperLib `knuthBendix_confluent_iff_criticalPairs_of_sn` |
| 3.2 | for a strict precedence on symbols, the lexicographic path order is a strict order on terms | transitivity by induction on the sum of the three term sizes; irreflexivity by induction on the term | have: PaperLib `lpo_trans`, `lpo_irrefl` (also `wellFounded_lpo`) |
| 4.2 | the ten group rules terminate and are confluent | termination by the path order with a precedence on the symbols; confluence by checking every critical pair (2.3) | proved: `isStrongNormalizing_groupRules`, `isConfluent_groupRules` (`KnownResultsPaperLib/Computability/TermRewriting/GroupRules.lean`); confluence through the normal forms (terms of reduced words) rather than case by case on the critical pairs, which are then joinable by the Knuth–Bendix criterion (`allFirstOrderCriticalPairsJoinable_groupRules`) |
| 4.3 | the word problem for groups: two group terms agree in every group exactly when they have a common reduct under the ten rules | 4.2 gives unique normal forms; Birkhoff's theorem (1.2) links them to the group axioms | proved: `group_identity_iff_joinable` (`KnownResultsPaperLib/Computability/TermRewriting/GroupWordProblem.lean`), through the free group on the variables |

Nearby, not targets: PaperLib also has the string rewriting form of the critical pair theorem
(`GroupTheory/Monoid/Rewriting/KnuthBendix.lean`) and further term rewriting files in
`Computability/TermRewriting/`.

**Relevance here.** Rules that rewrite chord progressions (a dominant replaced by its tritone
substitute, a chord split into its own approach chord, as in Steedman's grammar,
`MusicConjectures/Grammar/Steedman1984.lean`) form a rewriting system. Confluence would say the
order in which rules are applied does not change what can be reached in the end; termination
that reduction toward a plainer progression always stops. With both, each progression has one
normal form, and two progressions are related by the rules exactly when their normal forms agree.
`MusicConjectures/Harmony/DeformationOrder.lean` already proves a joinability statement of this
kind for its own one-step relation. `MusicConjectures/Grammar/SteedmanReduction.lean` shows it for
Steedman's rules 1 and 2 run backwards on the metric tree (one plainest form), and says why the
whole grammar is not confluent forward and why rules 3 to 6 are not rules on terms.
