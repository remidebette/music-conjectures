# Voice-leading tours: every chord once, one voice a half step at a time

| | |
|---|---|
| Id | none: our own question. Nearest on Left to Solve: [mo-306781](https://lefttosolve.com/p/mo-306781), "Gray codes for combinations", solved on the site (PR #246674) |
| Kind | the basic question is **solved** (Enns 1993, below); the variant "voices move in turn" is open as far as we found |
| Graph | the k-token graph F_k(C_n) of the cycle; on 12 notes, 3 voices: 220 chords |
| Script | [`scripts/voice_tours.py`](../../scripts/voice_tours.py) (Python, computed, nothing proved) |
| Anchors | [`../music-anchors/voice-leading-tours.md`](../music-anchors/voice-leading-tours.md) |

## The question

Take a note clock of n notes and every chord of k distinct notes on it (C(n, k) chords; voices may
not double). A *move* takes one note of the chord a half step up or down onto a note not
already in the chord. Can you play every chord exactly once, each step one move (a *tour*)?
And can you come back to the first chord at the end (a *closed tour*)?

Small example, 12 notes, 3 voices: G-A-A♯, G♯-A-A♯, G♯-A-B, G♯-A-C, G♯-A-C♯ … is the start of
one closed tour of all 220 three-note chords found by the script (`show`; the walk is random,
so another run may print another tour).

## What is known (sources)

- **The cyclic case is solved.** T. C. Enns, "Hamiltonian circuits and paths in subset graphs
  with circular adjacency", *Discrete Math.* 122 (1993) 153–165,
  doi:[10.1016/0012-365X(93)90292-2](https://doi.org/10.1016/0012-365X(93)90292-2).
  Thm 1 p. 154, a Hamiltonian cycle exists iff not (n and k both even) and
  not (n ≥ 7 and k = 2 or n − 2); Thm 2 p. 164, a Hamiltonian path exists iff n and k are not
  both even; Lemma 1 p. 154, the both-even case by the parity imbalance. Both proofs are
  constructive, by induction from G(w, p) to G(w − 2, p − 2) and G(w − 2, p), starting from
  circuits with a "Property C" for k = 1, n − 1 and, n odd ≥ 7, k = 4, n − 4. Lemma 2 p. 154 is
  printed without the n ≥ 7 that Fig. 1 p. 155 ((5, 2), (5, 3)) shows it needs. Every case
  computed here (n ≤ 12) agrees.
  It completes J. Joichi, D. White, "Gray codes in graphs of subsets", *Discrete Math.* 31
  (1980) 29–41, p. 29: not Hamiltonian when n, k are both even
  or k = 2, n − 2 with n odd ≥ 7; Hamiltonian for k = 3, for k = 4 with n odd, for k = 5 with
  n ≠ 7.
- **Why k = 2 fails to close** (our argument; Enns gives none, his Lemma 2 p. 154 only cites
  Joichi–White): a dyad of two neighbouring notes {a, a + 1} has only two moves, so a closed
  tour uses both; following these forced steps closes a ring through the dyads of span 1 and 2
  only, which leaves out the wider ones as soon as n ≥ 6 (n = 6 is excluded anyway, both even).
  Proved in Lean (`not_hasClosedTour_two`, section Lean).
- **The parity half** (our argument; standard): when n is even, the parity of the sum of the
  notes is well defined and every move changes it (by 1 or n − 1). The graph is bipartite, so a
  tour needs the two sides to differ by at most one. The difference is ± the Gaussian binomial
  [n choose k] at q = −1: 0 for k odd, ±C(n/2, k/2) for k even (identity checked numerically by
  a search agent for n ≤ 10; the q = −1 value of the q-binomial is classical). The same number is
  in Enns's Lemma 1, p. 154: for n and k both even, any list of all the chords needs at least
  C(n/2, k/2) − 1 steps beyond single moves, which is this imbalance less one. On 12 notes: 4-note chords split 255 / 240, so **no tour of the 495
  four-note chords** (seventh chords and all), and likewise for 2, 6, 8, 10 notes.
- **The straight case** (a keyboard with ends, no wrap-around), the "adjacent interchange" Gray
  code for combinations: a tour exists iff k ∈ {0, 1, n − 1, n} or n is even and k odd; no
  closed tour for 2 ≤ k ≤ n − 2 (the two extreme clusters have one move each). P. Eades,
  M. Hickey, R. Read, *J. ACM* 31 (1984) 19–29, and independently M. Buck, D. Wiedemann,
  *Discrete Math.* 48 (1984) 163–171 (Thm 1 p. 164, a path for n even, k odd, proof by induction
  p. 168), the iff from T. Mütze, "Combinatorial Gray codes, an
  updated survey", *Electron. J. Combin.* DS26 (2023), arXiv:2202.01280v4, §4.1 pp. 24–25,
  and R. Fabila-Monroy et al., "Token graphs", *Graphs Combin.* 28 (2012) §6, Thm 15
  (a Hamiltonian path in G gives one in F_k(G) when n is even and k odd).
- **k = 2 alone**: F_2(C_n) is not Hamiltonian for n = 4 or n ≥ 6 (Y. Alavi, M. Behzad,
  P. Erdős, D. Lick, "Double vertex graphs", 1991; see also L. Adame, L. M. Rivera,
  A. L. Trujillo-Negrete, arXiv:2101.01855).
- **In music theory nothing found** on tours of this graph: G. Akhmedov, M. Winter (*J. Math.
  Music* 8 (2014)) and Wixey–Sturman (arXiv:1602.04137) use other chord graphs;
  Albini–Antonini (MCM 2009) the dual of the Tonnetz; G. Albini and M. P. Bernardi, "Hamiltonian
  graphs as harmonic tools", MCM 2017, LNCS 10527, pp. 215–226, Hamiltonian cycles of note graphs
  (twelve-tone rows, p. 221) and of chord graphs built from the Tonnetz (its line graphs and its
  graph of triangles, pp. 219–225), not of this graph. J. Douthett,
  P. Steinbach, *J. Music Theory* 42(2) (1998): the only
  "every chord" statements are p. 249, the alternating L R cycle is Hamiltonian on the 24 triads,
  and p. 251, on the 36 seventh chords of the Towers Torus (pp. 249–252) the chains L*P*R* and
  P*L*R* give 36-cycles that they call Hamiltonian (L*L*R* gives two cycles of 18). Those graphs
  are not the half-step graph of all chords studied here.

- **Close relatives for the variants**: S. Felsner, L. Kleist, T. Mütze, L.
  Sering, *SIAM J. Discrete Math.* 34 (2020), arXiv:1712.07421: for odd n, the 2-note chords have a
  tour using each transposition exactly once, made of n blocks each a transposition of the last (a
  *single-track* code); Mütze's open problem P21 (survey p. 24) asks the same for k notes.
  Single-track codes: survey §3.12 pp. 17–18. Chords up to transposition (fixed-density necklaces):
  a cyclic tour exists for all n, k (Wang–Savage 1996; Ueda 2000), survey §4.3. Nothing on voices
  moving in a fixed order.

## Computed here (`voice_tours.py`, not proved)

- `table`: for every n ≤ 12 and 2 ≤ k ≤ n − 2, a closed tour is found by a random backbite walk
  exactly where Enns's theorems above say one exists, and checked move by move; where the
  sides differ the script says so. Closed tours found: 220 three-note and 792 five-note chords
  of 12 notes; also the 2 024 three-note chords of 24 notes (separate run, same code).
- `round-robin`, **our variant: voices move strictly in turn** (label the voices in their
  order round the note clock, which a move never changes; step t moves voice t mod k, or the reverse
  order). Exhaustive over every starting chord class and both orders: **no open and no closed
  tour** for 3 voices on n = 5 … 9 and for 4 voices on n = 6 … 8. n = 10 … 12 with 3 voices ran
  out of its budget. A closed one on 12 notes with 3 voices cannot exist anyway: 220 is not a
  multiple of 3, and the labels come back in place only after a multiple of 3 steps (our
  argument). Nothing found in the literature (a thin search on
  this point).

## Voices in turn: a counting obstruction (our own, on paper)

Label the voices 0 … k − 1 in their order round the note clock (a move never changes it) and let
g_j be the gap from voice j up to voice j + 1 (indices mod k; the gaps add up to n). Moving
voice j by a half step, up or down, changes g_{j−1} and g_j by one each: it flips the parity of
exactly those two gaps.

1. In a round-robin tour step t moves voice t mod k (or −t mod k), so after a full round every
   gap has been flipped twice: the parity pattern of the gaps at step t depends only on t mod k
   and on the first chord. The k patterns of one round are distinct (two of them differ by the
   flips of a run of consecutive gaps, e_{s−1} + e_{t−1}, never zero).
2. A pattern that every rotation fixes (all gaps odd, or all gaps even) is therefore met at one
   residue of t mod k only. Every chord whose gaps are all odd (resp. all even) must be visited,
   and only at that residue; and every step of that residue visits such a chord. So their
   number equals the size of one residue class of the tour: ⌊T/k⌋ or ⌈T/k⌉, T = C(n, k).
3. Counts: chords with all k gaps odd (n ≡ k mod 2): n·C((n − k)/2 + k − 1, k − 1)/k; with all
   gaps even (n even): n·C(n/2 − 1, k − 1)/k (compositions of n into k odd or even parts, n
   positions, each chord counted k times). Checked against brute force for 3 voices, n ≤ 13.

**3 voices.** Odd n: the all-odd count n(n + 1)(n − 1)/24 must equal C(n, 3)/3 up to rounding,
i.e. 3(n + 1) = 4(n − 2) up to rounding: **only n = 11** (55 = 165/3). Even n: 2·C(n/2, 3)
(all notes of one parity) against C(n, 3)/3: never. So **no round-robin tour of 3 voices on
any note clock but 11 notes**, and in particular none on 12 or 24. **Proved in Lean** for every n ≥ 5, both orders
(`VoiceTurns.no_roundRobin_three`, section Lean below).

**Conclusion for 3 voices: no round-robin tour on any note clock of 5 notes or more** (on 3 notes the
one chord is a trivial tour; 4 notes is not looked at here): every n ≠ 11 by the counting argument,
proved in Lean; n = 11 by the SAT computation below, whose UNSAT answers are certified by DRAT
proofs checked by drat-trim (computed and checked, not Lean).

**More voices** (`voice_tours.py round-robin-count`, formula checked to n = 400 by the
closed forms): 5 voices pass the test only on 8 notes, 7 voices on 10 and 12, 9 voices on
12, 14, 16 (when the note clock is too small for any all-even chord the test says nothing). Even
numbers of voices on odd note clocks are not touched by this test (no pattern is fixed by every
rotation); there other patterns (0101…) give weaker conditions, not worked out.

**The cases the test leaves** (computed): 3 voices on 11 notes, by SAT. **3 voices in turn on
11 notes: no open tour**, hence no closed one.

- *First run* (not certified): CaDiCaL 1.9.5 via python-sat on a one-hot encoding,
  one voice order and start patterns 010, 111, 100, all UNSAT (010 in 144 s and 111 in 629 s in
  the cloud, 100 in 2 528 s on the PC); no certificate was produced. Its script is not in the
  repository.
- *Certified run*: [`scripts/voice_turns_cnf.py`](../../scripts/voice_turns_cnf.py)
  (plain Python) writes the DIMACS files; its docstring says exactly what a CNF states. In short:
  C(11, 3) = 165 steps, step t holding exactly one labelled chord (voice 0, 1, 2 in this order
  round the clock), step t moving voice d·t mod 3 by ±1 onto a free note (clauses both forwards
  and backwards), every note set exactly once (sequential counters), the first chord with voice 0
  on note 0 and given gap parities P; only the labelled chords with the gap parities that step t
  must have get a variable (a move of voice i flips gaps i − 1 and i). It covers every tour:
  relabel the voices so the first to move is voice 0, transpose so it starts on note 0; the
  first chord has one of the patterns 100, 010, 001, 111 (an odd number of odd gaps, as the gaps
  add up to 11), and both orders d = ±1 are written, so no mirror argument is used. Two of the
  eight cases need no solver: for d = 1, P = 001 and for d = −1, P = 100 the pattern of a step
  never becomes 111, so the 55 chords with all gaps odd are never played (this is why the first
  run needed only three patterns). The other six, solved by CaDiCaL 3.1.0 (commit
  `6b3d70b9ce00ecbce3f829bab76d185f0e92618c`, tag rel-3.1.0, built from source in WSL Ubuntu
  24.04, `cadical -q inst.cnf inst.drat`, binary DRAT), each checked by drat-trim (commit
  `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`, `drat-trim inst.cnf inst.drat`), all
  `s UNSATISFIABLE` and `s VERIFIED`:

  | d | P | CNF sha256 | variables / clauses | solve | DRAT proof | check |
  |---|---|---|---|---|---|---|
  | +1 | 010 | `f100121a848d6aa97764f85c0a586e7e18bd9389ee9fe1ca0df272c832896314` | 62 895 / 167 490 | 0.11 s | 0.27 MB | 0.13 s |
  | +1 | 100 | `8555e3dce85b97524c8958a6e9f1f24b3292eaf4316dbcf000b01f9402a6df74` | 62 895 / 167 435 | 6.3 s | 34 MB | 1.7 s |
  | +1 | 111 | `97e469068cd8b7f280ab960ce521f2348d68cf4b1049acd5d8a7f7f2cb6f3438` | 62 745 / 167 085 | 0.71 s | 0.73 MB | 0.21 s |
  | −1 | 001 | `bc05a37fe6cb4916ef9286556909cd119caf11d4105e6fddb1c2fc1987fc70f6` | 62 895 / 167 435 | 7.8 s | 63 MB | 2.9 s |
  | −1 | 010 | `1b81bc9f6a7dbd1790d191e66195e6796e89336f562b2047899e33f6d1e51d9d` | 62 895 / 167 490 | 0.68 s | 1.3 MB | 0.14 s |
  | −1 | 111 | `7d863104fde06501d780361753aa334eb6f3da2071afdfa7210eb5ef95123cd6` | 62 745 / 167 085 | 0.22 s | 0.33 MB | 0.17 s |

  Memory at most 61 MB per solve, 121 MB per check. The files are written by
  `python scripts/voice_turns_cnf.py --n 11 --out out/sat11`; the proofs (about 100 MB together)
  are kept on the PC under `out/sat11/`, not in git. The new encoding is far faster than the
  first (seconds instead of 40 minutes), mostly from the backward move clauses and the variables
  left out by the gap patterns.
- *Checks of the encoding*: random round-robin walks on 11 notes satisfy every step
  and move clause; and on 7 and 8 notes the same encoding over L steps with "each note set at most
  once" is SAT exactly up to the longest such walk found by exhaustive search and UNSAT one step
  further, for both orders and every pattern (32 of 32 agree).

This is a computation checked by an independent checker, not a Lean proof (drat-trim's verdict
is trusted, and so is the reduction above, written here, not formalised).

5 voices on 8 notes: none (exhaustive
search, `round-robin`). Not yet: 7 voices on 10 and 12 notes, 9 voices on 12 to 16.

Not found in the literature (Mütze's survey §3.12 single-track codes and §4.3 necklaces are the
nearest; nothing on a prescribed order of the moving elements).

## Lean

Proved, Mathlib only, no `sorry`, no `native_decide`; `#print axioms` gives
`propext`, `Classical.choice`, `Quot.sound` for each main theorem.

- [`MusicConjectures/VoiceLeading/VoiceTours.lean`](../../MusicConjectures/VoiceLeading/VoiceTours.lean): `Chord n k`
  (k-subsets of `ZMod n`), `MoveRel`, `voiceGraph n k`, `HasTour`, `HasClosedTour`. Enns's two
  theorems are stated as `EnnsTours` and `EnnsClosedTours` (definitions of propositions, **not
  proved**).
  - `neg_one_pow_adj`: on an even note clock every move changes the sign `(-1)^(sum of the notes)`.
  - `sum_eq_zero_or_of_isHamiltonian`: on any graph with such a sign, a Hamiltonian path makes
    the sum of the signs `0` or the sign of its first vertex (general lemma, Mathlib's
    `Walk.IsHamiltonian`).
  - `sum_sign_two_mul`: on `2m` notes the signs of the `2j`-note chords add up to
    `(-1)^j · C(m, j)`; `sum_sign_two_mul_add_one`: `0` for `2j + 1` notes;
    `sum_sign_eq_card_sub`: that sum is the even side minus the odd side. Proof by the signed
    Pascal rule `signedCount_succ_succ` on subsets of `{0, …, n − 1}`: the general count, for
    every `m` and `j`, not only 12 notes.
  - **`no_tour_of_even`**: `n`, `k` even, `2 ≤ k ≤ n − 2` → no Hamiltonian path (Enns's
    Lemma 1). `HasTour.not_even`: the "only if" of `EnnsTours`.
  - `hasClosedTour_of_list`: a closed tour from a list checked by `decide`, the
    list made a cycle by PaperLib's `isHamiltonian_of_cyclic_chain` (`HypercubeGray`;
    AI-written, agent-reviewed). It replaces our own `exists_walk_of_isChain`
    and `exists_isHamiltonianCycle_of_list`, and needs no check of the closing edge (a list of at
    least 3 chords is enough). `hasClosedTour_iff_isHamiltonian`: `HasClosedTour n k` is Mathlib's
    `SimpleGraph.IsHamiltonian` of `voiceGraph n k` when there is more than one chord. The
    definitions `HasTour`, `HasClosedTour` and the statements `EnnsTours`, `EnnsClosedTours` are
    unchanged.
- [`MusicConjectures/VoiceLeading/VoiceToursTokens.lean`](../../MusicConjectures/VoiceLeading/VoiceToursTokens.lean):
  `voiceGraph_eq_tokenGraph`, the voice-leading graph is PaperLib's token graph of the note clock;
  `voiceGraphIsoOfClock`, symmetries of the note clock act on chords. **`hasTour_compl_iff`,
  `hasClosedTour_compl_iff`**: for `k ≤ n`, `n ≠ 0`, the `k`-note chords have a
  tour (a closed tour) iff the `(n − k)`-note chords do: a chord goes to the notes it leaves out
  (PaperLib's `tokenGraphComplIso`, through `voiceGraphComplIso`), and Mathlib's
  `Walk.isHamiltonian_map`, `Walk.IsHamiltonianCycle.map` carry the tour. So the closed tours of
  3 and 5 notes on 12 give those of 9 and 7 notes.
- [`MusicConjectures/VoiceLeading/VoiceToursEnns.lean`](../../MusicConjectures/VoiceLeading/VoiceToursEnns.lean),
  **Enns's theorems in part, for every note clock** (proofs ours):
  - **`not_hasClosedTour_two`**: `6 ≤ n → ¬ HasClosedTour n 2`, by the forced steps above
    (`adj_step_one`: `{a, a + 1}` has the two moves only; `near_closed`: in a closed tour, from a
    dyad of span 1 or 2 the next one has span 1 or 2, through Mathlib's
    `IsCycle.ncard_neighborSet_toSubgraph_eq_two`; then `{0, 3}` is never reached).
    `not_hasClosedTour_sub_two` by complements.
  - **`HasClosedTour.conditions`**: the whole "only if" of `EnnsClosedTours`
    (`HasClosedTour.hasTour`, then `HasTour.not_even` and the above).
  - `hasClosedTour_one`, `hasClosedTour_sub_one` (`n ≥ 3`), `hasTour_one`, `hasTour_sub_one`
    (`n ≥ 2`): one voice round the note clock, from the list `{0}, {1}, …` (`hasClosedTour_of_list`,
    and `hasTour_of_list`, the open version through PaperLib's
    `exists_walk_isHamiltonian_of_chain`).
  - **`hasTour_two_of_odd`**: `1 ≤ M → HasTour (2M + 1) 2`, Enns's construction for the dyads
    (pp. 164–165; for n = 7 it prints his Fig. 8 step for step): step `t = 2n·j + 2i + p` is the
    dyad `{i − j, i + j + 1 + p}` (`twoTour`); no dyad twice and every step a move are checked by
    arithmetic on `j, i, p` (`natCast_eq_cases`: two numbers below `3n` naming the same note
    differ by 0, n or 2n). `hasTour_sub_two_of_odd` by complements.
  - **`ennsTours_of_small`**: `EnnsTours` for `k ≤ 2` or `k ≥ n − 2`.
  - `#print axioms` of the main theorems: `propext`, `Classical.choice`, `Quot.sound`.
- [`MusicConjectures/VoiceLeading/VoiceToursSmall.lean`](../../MusicConjectures/VoiceLeading/VoiceToursSmall.lean):
  **`ennsTours_of_le_nine`**, **`ennsClosedTours_of_le_nine`**: both theorems, in full, for
  `n ≤ 9`; the cases not covered above come from six closed tours (2 notes of 5; 3 notes of 6, 7,
  8, 9; 4 notes of 9) printed by `voice_tours.py lean-small` into
  [`Data/VoiceToursSmallData.lean`](../../MusicConjectures/VoiceLeading/Data/VoiceToursSmallData.lean)
  and checked by `decide +kernel`, with their complements. **`hasClosedTour_two_iff`**: from 3
  notes on, the dyads have a closed tour exactly on 3 and 5 notes. Build: `VoiceToursEnns` 9 s,
  `VoiceToursSmallData` 5 s, `VoiceToursSmall` 10 s (one `lake build` on the Windows PC).
- **Enns's step from `n − 2` notes to `n`** (December 2026; the joining is ours, see the last
  section):
  - [`VoiceToursLift.lean`](../../MusicConjectures/VoiceLeading/VoiceToursLift.lean), lists only:
    `lift` lifts a closed tour run by run (`grid`: whole columns, a zigzag through the first two
    when the parity asks); `lift_cchain` (every step a move), `lift_perm` (every cell once),
    `lift_full_of_three`, `lift_full_of_two` (where a column is crossed whole), `CChain.orient`
    (a chord with two neighbours put at the end), `path_of_full`, `CChain.join`.
  - [`VoiceToursWindow.lean`](../../MusicConjectures/VoiceLeading/VoiceToursWindow.lean): the
    window `m − 1, m, m + 1` of `m + 2` notes; `cell x r`, the moves between cells
    (`cell_adj_cell`, `cell_adj_up`, `cell_exit`, `side_inj`), every chord with at most one window
    note once (`nodup_flatMap_fib`, `exists_fib`), complements `co` for the others.
  - [`VoiceToursSquare.lean`](../../MusicConjectures/VoiceLeading/VoiceToursSquare.lean):
    **`hasClosedTour_add_two`**: `3 ≤ k ≤ m − 2`, closed tours of `G(m, k)` and `G(m, m + 2 − k)`
    give one of `G(m + 2, k)`. The clusters `x = {m − k, …, m − 1}` and
    `z = {m − 2, m − 1, 0, …, m − k − 1}` have two moves each (`x_adj`, `z_adj`), which puts their
    columns whole in the lifts; the square `cross₁`, `cross₂` joins the two lifted tours.
  - [`VoiceToursInduction.lean`](../../MusicConjectures/VoiceLeading/VoiceToursInduction.lean):
    **`hasClosedTour_of_even`**, **`hasTour_of_even`** (every even note clock, every odd `k`);
    **`ennsClosedTours_iff_four`**: `EnnsClosedTours ↔ ∀ n odd ≥ 11, HasClosedTour n 4`;
    **`ennsTours_of_four`**. `hasClosedTour_of_four` is the induction.
  - [`VoiceToursFour.lean`](../../MusicConjectures/VoiceLeading/VoiceToursFour.lean):
    **`hasClosedTour_four_add_two`** (`m` odd, `m ≥ 9`: G(m, 4) to G(m + 2, 4)), and with it
    **`ennsClosedTours`**, **`ennsTours`**: Enns's Theorems 1 and 2 in full (axioms: propext,
    Classical.choice, Quot.sound). The dyads on `m = 2M + 1` notes in blocks (`block`: spans
    2j + 1 and 2j + 2, the voices down in turn; a half block of span M when M is odd), each a
    closed tour (`block_cchain`), every dyad once (`blocks_nodup`, `mem_blocks`); their lifted
    complements joined block to block by squares at the fifth and sixth dyads
    (`lift_two_cols`, `open_two`, `path`), the first block to the lifted G(m, 4) by
    `hasClosedTour_add_two_of_path` (`VoiceToursSquare`, the join split out of
    `hasClosedTour_add_two`).
  - Build, one `lake build` of the five (Windows PC): `VoiceToursLift` 3 s, `VoiceToursWindow` 5 s, `VoiceToursSquare` 6 s, `VoiceToursInduction` 5 s, `VoiceToursFour` 8 s.
- [`MusicConjectures/VoiceLeading/VoiceToursTwelve.lean`](../../MusicConjectures/VoiceLeading/VoiceToursTwelve.lean):
  **`hasClosedTour_twelve_three`**, a closed tour of the 220 three-note chords of 12 notes,
  the tour printed by `voice_tours.py lean --n 12 --k 3` into
  [`VoiceToursData.lean`](../../MusicConjectures/VoiceLeading/VoiceToursData.lean) and checked by
  `decide +kernel` (every move, the closing move, no repeat, 220 chords).
- [`MusicConjectures/VoiceLeading/VoiceTurns.lean`](../../MusicConjectures/VoiceLeading/VoiceTurns.lean),
  **voices in turn**, the counting obstruction above for 3 voices, for every note clock:
  - `IsRoundRobinTour n d tour`: `C(n, 3)` labelled chords `ZMod 3 → ZMod n` (gaps positive,
    one turn), step `t` moves voice `d·t` by ±1 (`d = 1` or `-1`, the two orders), the chords as
    note sets pairwise distinct.
  - `pat_move`: a move of voice `i` flips the parities of gaps `i − 1` and `i`, no other;
    `IsRoundRobinTour.pat_mod`: the parity pattern at step `t` depends only on `t mod 3`;
    `pat_inj`: the three patterns of a round are distinct.
  - `IsRoundRobinTour.card_filter`: a kind of chord described by one pattern (`AllOdd`,
    `AllEven`, both stated on the notes alone) is met exactly at the steps of one residue.
  - `card_allOdd`: on 2m + 1 notes, 6·#(all gaps odd) = n(m + 1)m; `card_allEven`: on 2m
    notes, 6·#(all gaps even) = n(m − 1)(m − 2). General proofs (pointed at `0`, then every note
    is in as many chords), no computation.
  - **`no_roundRobin_three`**: `5 ≤ n → n ≠ 11 → d ≠ 0 → ¬ ∃ tour, IsRoundRobinTour n d tour`.
    `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`. General k not attempted.
  - A first try counting the odd chords by `decide +kernel` took about 170 s for n = 11 alone,
    hence the general counts.
- [`MusicConjectures/VoiceLeading/VoiceToursTwelveFive.lean`](../../MusicConjectures/VoiceLeading/VoiceToursTwelveFive.lean):
  **`hasClosedTour_twelve_five`**, a closed tour of the 792 five-note chords of
  12 notes, printed by `voice_tours.py lean --n 12 --k 3 5` (seed 0) into `VoiceToursData.lean`
  next to the three-note one and checked the same way, except for **no repeat**: each chord is
  read as its 12-bit mask `∑ 2^x` (`mask`), and one pass over the list keeps the masks seen as
  the bits of one number (`nodupBits`, 792 steps on numbers the kernel handles with GMP).
  `nodupBits_spec` (a list that passes has no repeat) is proved once, and `List.Nodup.of_map`
  brings it back to the chords. The moves, the closing move and the length (`C(12, 5) = 792`)
  are still `decide +kernel` on the note sets: they are linear in the tour.
  `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.
- Build on a Windows PC: `VoiceTours` 11 s, `VoiceToursData` 4 s, `VoiceToursTwelve` 19 s, `VoiceTurns` 15 s; peak
  working set of the `lean` process about 5 GB (most of it Mathlib's mapped `.olean` files).
  With the five-note tour added, `VoiceToursData` 24 s; `VoiceToursTwelveFive` 17 s in
  `lake build` (kernel type checking 7 s), peak working set 4.15 GB against 3.07 GB for its
  imports alone, so about 1.1 GB for the checks. After the switch to PaperLib's
  list lemma (no closing-edge check), in one `lake build` of the four modules: `VoiceTours`
  11 s, `VoiceToursTokens` 13 s, `VoiceToursTwelve` 23 s, `VoiceToursTwelveFive` 21 s (the last
  two in parallel); that build peaked at 3.45 GB per `lean` process.
- **Five voices, first try**: the same proof with `decide` on `List.Nodup`
  of the chords checked in 164 s but peaked at about 28 GB. The quadratic `Nodup` (313 236
  comparisons of note sets) was the cost: with the mask pass it is 17 s and about 1 GB.

## Open, for us

1. **Voices in turn.** Done in Lean for 3 voices (`VoiceTurns`). Left: the same for k voices; the small
   cases it leaves (7 voices on 10 and 12 notes, 9 voices on 12 to 16); even numbers of voices
   on odd note clocks.
2. **Lean.** Done: both "only if" halves for every note clock (parity, and the k = 2
   obstruction); the "if" halves for one or two voices and their complements, for n ≤ 9 and
   for every even n; the step from n − 2 notes to n; the closed tours of 3 and 5 voices on 12
   notes (section Lean above), and G(n, 4) on odd note clocks (Enns's Lemma 6): both theorems
   in full (`ennsTours`, `ennsClosedTours`). Nobody's Lean found for Enns's theorem (search not
   yet done for this point).
3. **Left to Solve**: nothing left to offer for mo-306781, solved there (PR #246674).
4. **Hearsight**: a figure playing a closed tour of the 220 three-note chords on the Tonnetz or
   the pads (not started; not yet heard).

## Enns's constructions: what is done, what is not, and why

**Done** (December 2026, section Lean above). The step from `m` notes to `m + 2`
(`hasClosedTour_add_two`), the induction on `n` from the small cases (`n ≤ 9`, one voice,
complements), every even note clock in full, and the four-note chords on odd note clocks
(`VoiceToursFour`, below): Enns's two theorems in full.

How the step goes (ours; Enns, pp. 155–157 and 162–164, does it with Property C and his Lemma 8).
The three notes m − 1, m, m + 1 of m + 2 notes are a window. The chords with at most one window
note are the chords of G(m, k), each chord holding note m − 1 blown up into a column of three
(that voice on m − 1, m or m + 1); the others are the complements of the same for
G(m, m + 2 − k). A closed tour lifts run by run, with no condition on it: each run of blown-up
chords is a grid of three rows entered and left on the outer rows; a grid of one column is never
entered and left on the same row (the chords before and after would be the same). To join the two
lifted tours we use clusters: a chord of k consecutive notes has only two moves, so a closed tour
takes both. With x = {m − k, …, m − 1} in G(m, k) and z = {m − 2, m − 1, 0, …, m − k − 1} in
G(m, m + 2 − k), the tours are forced around x and z so that their columns are crossed whole, and
rows 1 and 2 of x and of the complement of z form a square (the voice on m − 2 steps to m − 1).
Computed first in `voice_tours.py lift` and on random tours (81 cases, all joined), then proved
for every m.

**Not done, and why** (in case we change our mind):

- **G(n, 4), n odd, n ≥ 11** (Enns's Lemma 6, pp. 158–160): **done since**, in
  `VoiceToursFour`. The step alone cannot make them (it needs a closed tour of G(n − 2, 2), and
  there is none from 7 notes on). Enns splits the dyads into blocks of spans 2j + 1, 2j + 2, each
  a closed tour, lifts each and joins *each* to the lifted G(n − 2, 4) tour, which needs the shape
  of that tour carried through his induction (Property C, Figs. 3–5). We did not do that: we
  join the lifted blocks *to each other* (the sixth dyad of block j and the fifth of block j + 1
  are a move apart, and their columns are whole in the lifts), and only the first block to the
  four-note tour, at the square the general step already uses (its fifth dyad is {m − 4, m − 3},
  the complement of `z`). No shape invariant is needed. Tried before, and dropped:
  - Joining a *tour* of the dyads instead of a closed one: the natural ends of `twoTour` do not
    fit, and every cross move joins a middle cell of one lift to an outer cell of the other, so
    two tours meeting at their natural ends fail by parity.
  - Inserting the dyads through clusters: only spans 1 and 3 are reached that way.
  - Endpoint conditions for "tour + tour gives tour": fail already for G(6, 3).
  - Enns's own invariant (Property C): not formalised, not needed.
- **Tours on odd note clocks for even k ≥ 4**: no separate construction needed, they come from
  the closed tours (done with G(n, 4)).
- **The script's `lift`** keeps its own grid (two columns at a time, the last by hand); the Lean
  `grid` uses whole columns with one zigzag at the start, simpler to prove. Both pass the same
  checks; they were not unified.
