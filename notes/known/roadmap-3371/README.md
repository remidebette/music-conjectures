# Tau Ceti roadmap 3371: omega-automata and parity games (closed)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3371
(*OmegaAutomataAndParityGames*, by Brett Koonce, branch `omega-automata-parity-games` of
brettkoonce/TauCetiRoadmap, last head `c772262`) was closed unmerged on 2026-12-17 as outside
Tau Ceti's scope. Its `Suggested.lean` is copied in this folder under its Apache-2.0 licence, not
built here. **Every target there is a `sorry`: nothing is proved.** Its README (proof routes) is
not copied; below, in our words, are its targets, how it planned to prove them, and where they
stand at our pin (Mathlib, PaperLib, cslib, Tau Ceti, our library).

Sources it names: T. Wilke, *ω-Automata*, in J.-É. Pin (ed.), *Handbook of Automata Theory*,
arXiv:1609.03062: §4.5, Remark 3, Thm 5. S. Le Roux, *Memoryless determinacy of infinite parity
games: another simple proof*, arXiv:1803.00655: Lemma 1, Thm 3. A. Casares, T. Colcombet,
N. Fijalkow, K. Lehtinen, *From Muller to parity and Rabin automata: optimal transformations
preserving (history-)determinism*, arXiv:2305.04323: §1, §2.2. C. Dittmann, *Positional
determinacy of parity games*, Archive of Formal Proofs, entry Parity_Game (2015). (Which theorem
goes with which target: see the roadmap's README at the commit above.)

Its definitions (1.0, 2.0): the parity condition on a sequence of priorities (the largest one seen
infinitely often decides the winner), arenas with an owner for each vertex, plays, positional
strategies and strategies with memory, and parity acceptance of infinite words by a Mathlib `DFA`
with a priority on each state. PaperLib has its own arenas, parity games and deterministic parity
automata (`Computability/Automata/ParityGame/`), with the opposite convention: there the smallest
priority seen infinitely often decides.

PaperLib is AI-written and agent-reviewed; its statements below were matched by name and should be
checked before relying on them.

| # | Target (our summary) | Planned route (our summary) | At our pin |
|---|---|---|---|
| 1.1 | for a winning condition unchanged by dropping the first vertex, each player has one positional strategy winning from every vertex where some positional strategy wins | well-order the vertices; at each vertex follow the strategy of the least vertex it is won from | proved here: `KnownResults/Computability/OmegaAutomata/UniformPositional.lean` (`OmegaAutomata.Arena.exists_uniform_winsFrom_of_shift_invariant`) |
| 1.2 | parity games with boundedly many priorities are positionally determined, on any arena, finite or not | Le Roux's induction on the number of relevant priorities, using 1.1 | partly: finite arenas only, PaperLib `ParityGame.isPositionallyDetermined_of_finite` (`ParityGame/Determinacy.lean`, by Zielonka's algorithm), restated in the roadmap's terms (largest priority) here: `KnownResultsPaperLib/Computability/OmegaAutomata/PositionalDeterminacy.lean` (`OmegaAutomata.Arena.exists_positional_determinacy_of_finite`) |
| 1.3 | on a finite arena a positional strategy wins the parity condition exactly when every cycle it allows has a largest priority of the right parity | repeat a bad cycle forever to get a losing play; conversely the priorities seen infinitely often are those of cycles | proved here: `KnownResults/Computability/OmegaAutomata/ParityCycles.lean` (`OmegaAutomata.Arena.winsFrom_parity_iff`) |
| 2.1 | the latest appearance record turns a Muller condition into a parity condition | track the order of latest visits; the priority comes from the position of the current element and whether the front block is in the family | proved here: `KnownResults/Computability/OmegaAutomata/LatestAppearance.lean` (`OmegaAutomata.parityWins_latestAppearance_iff`) |
| 2.2 | games whose winning condition is the language of a deterministic parity automaton are determined, with the automaton's states as memory | product of the arena with the automaton, then 1.2 | partly: finite arenas and automata only, PaperLib `TurnArena.winsObjectiveFrom_or_opp_of_dpa_product`, `TurnArena.winsObjectiveFrom_eve_iff_exists_positional_product` (`ParityGame/Product.lean`); in the roadmap's terms here, from the finite case of 1.2: `KnownResultsPaperLib/Computability/OmegaAutomata/MemoryDeterminacy.lean` (`OmegaAutomata.Arena.exists_determinacy_parityLanguage_of_finite`, and `OmegaAutomata.Arena.exists_determinacy_memory` for any finite memory) |
| 2.3 | Muller games on a finite arena are determined with memory of size at most `(card V)!` | product with the latest appearance record (2.1), then 1.2 | proved here, from the finite case of 1.2 (so on PaperLib): `KnownResultsPaperLib/Computability/OmegaAutomata/MullerGames.lean` (`OmegaAutomata.Arena.exists_determinacy_muller`) |
| 3.1 | a Muller condition on an `n`-state automaton becomes a deterministic parity automaton with at most `(n + 1)!` states and priorities up to `2n` | the latest appearance record of the states (2.1) | proved here: `KnownResults/Computability/OmegaAutomata/MullerToParity.lean` (`DFA.exists_parityLanguage_eq_muller`) |
| 3.2 | two finite deterministic parity automata with the same ultimately periodic words have the same language | a word on which they differ yields, by a repeated pair of states, an ultimately periodic word on which they differ | proved here, for every acceptance condition that depends on the states seen infinitely often: `KnownResults/Computability/OmegaAutomata/UltimatelyPeriodic.lean` (`DFA.parityLanguage_eq_of_ultimatelyPeriodic`) |
| 3.3 | the parity hierarchy is strict: priorities `1..k+1` do not suffice for the words whose largest letter seen infinitely often is even | build, letter by letter, loops of higher and higher priority until one exceeds the bound | partly: the case `k = 1` for Büchi automata, cslib `ωLanguage.IsRegular.not_da_buchi` (`Languages/OmegaRegularLanguage.lean`) |

**Relevance here.** A looping progression, a vamp or a twelve-bar cycle repeated without end, is an
infinite word of chords, and a pattern a listener tracks while it plays can be read as an automaton
that never stops reading. A parity or Muller condition says which chords keep coming back forever,
a property of the long run rather than of any prefix. The words built from an introduction
followed by one block repeated forever are the ultimately periodic words of 3.2, and that theorem
says deterministic parity automata are told apart by such words alone.
