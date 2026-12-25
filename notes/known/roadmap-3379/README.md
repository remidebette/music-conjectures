# Tau Ceti roadmap 3379: context-free normal forms and representations (closed)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3379
(*ContextFreeNormalFormsAndRepresentations*, by Brett Koonce, branch `context-free-normal-forms`
of brettkoonce/TauCetiRoadmap, last head `477160f`) was closed unmerged on 2026-12-17 as outside
Tau Ceti's scope, with the branch kept. It builds on roadmap 2712 (`../roadmap-2712/`). Its
`Suggested.lean` is copied in this folder under its Apache-2.0 licence, not built here. **Every
target there is a `sorry`: nothing is proved.** Its README is not copied; below, in our words, are
its targets, routes, and where they stand at our pin.

Sources it names: J.-M. Autebert, J. Berstel, L. Boasson, *Context-free languages and pushdown
automata*, Handbook of Formal Languages vol. 1, Springer (1997) (preprint pages): §1.2 (Dyck
languages), Thm 3.2 p. 16, Thm 4.1 (Shamir), Thm 4.2 (Chomsky–Schützenberger), Fact 4.1,
Lemma 4.1, Thm 4.3 (Greibach), §§4.1–4.3 pp. 25–28. R. Koch, N. Blum, *Greibach normal form
transformation, revisited*, Inform. and Comput. 150 (1999) 112–118, §2 Thm 1.

PaperLib is AI-written and agent-reviewed; the matches below were found by name and should be
checked before relying on them.

| # | Target (our summary) | Planned route (our summary) | At our pin |
|---|---|---|---|
| 1.1 | every context-free language (empty word apart) has a Greibach normal form grammar: each rule starts with a terminal | from Chomsky normal form, remove left recursion (Koch–Blum) | have: PaperLib `IsContextFree.exists_greibachNormalForm` |
| 2.1 | the Dyck language of well-nested brackets; cancelling a matched pair keeps membership; it is context-free | the free reduction of brackets; the grammar `S → ε | S a S ā` | have: PaperLib `dyckLanguage`, `mem_dyckLanguage_iff` (`ContextFree/Dyck.lean`), `isContextFree_dyckLanguage` |
| 2.2 | substituting a context-free language for each letter keeps context-freeness | replace each terminal by the start symbol of its grammar | proved: `Language.IsContextFree.subst` (`KnownResultsPaperLib/Computability/ContextFreeSubstitution.lean`) |
| 2.3 | the preimage of a context-free language under a homomorphism is context-free | a PDA reading the image letter by letter | have: PaperLib `IsContextFree.preimage_flatMap` |
| 3.1 | Shamir: a context-free language is the set of words whose image, in a free group-like bracket monoid, reaches a Dyck word | Greibach normal form; each letter is sent to its rules written as bracket words | proved: `Language.IsContextFree.exists_shamir` (`KnownResultsPaperLib/Computability/Shamir.lean`); converse and iff over a finite alphabet, `Language.isContextFree_iff_exists_shamir` (`ShamirConverse.lean`) |
| 3.2 | Chomsky–Schützenberger: context-free exactly when the image under a homomorphism of a Dyck language cut by a regular language | Shamir, then encode | in cslib-frontier: `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular` (our proof on PaperLib was deleted for it); PaperLib's `chomsky_schutzenberger_regular` is the other Chomsky–Schützenberger theorem, on generating series |
| 4.1 | the nondeterministic version of a context-free language is context-free | a grammar that marks the guessed choices | proved: `Language.isContextFree_ndVersion` (`KnownResultsPaperLib/Computability/HardestContextFree.lean`) |
| 4.2 | the hardest context-free language and the encoding of brackets | an explicit grammar for the nondeterministic Dyck version | proved: `Language.exists_ndVersion_dyckLanguage_eq_preimage` (`HardestContextFree.lean`) |
| 4.3 | Greibach: every context-free language is an inverse homomorphic image of the hardest one | Shamir with 4.1, 4.2 | proved: `Language.IsContextFree.exists_hardestLanguage`, `Language.isContextFree_of_hardestLanguage` (`HardestContextFree.lean`) |
