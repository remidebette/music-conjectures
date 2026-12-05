# Voice-leading tours: every chord once, one voice a half step at a time

| | |
|---|---|
| Id | none: our own question (chosen 2026-12-04). Nearest on Left to Solve: [mo-306781](https://lefttosolve.com/p/mo-306781), "Gray codes for combinations", which only asks for a Lean statement |
| Kind | the basic question is **solved** (Enns 1993, below); the variant "voices move in turn" is open as far as we found |
| Graph | the k-token graph F_k(C_n) of the cycle; on 12 notes, 3 voices: 220 chords |
| Script | [`scripts/voice_tours.py`](../../scripts/voice_tours.py) (Python, computed, nothing proved) |
| Anchors | [`../music-anchors-voice-leading-tours.md`](../music-anchors-voice-leading-tours.md) |

## The question

Take a clock of n notes and every chord of k distinct notes on it (C(n, k) chords; voices may
not double). A *move* takes one note of the chord a half step up or down onto a note not
already in the chord. Can you play every chord exactly once, each step one move (a *tour*)?
And can you come back to the first chord at the end (a *closed tour*)?

Small example, 12 notes, 3 voices: G-A-A♯, G♯-A-A♯, G♯-A-B, G♯-A-C, G♯-A-C♯ … is the start of
one closed tour of all 220 three-note chords found by the script (`show`; the walk is random,
so another run may print another tour).

## What is known (sources, with what was read)

- **The cyclic case is solved.** T. C. Enns, "Hamiltonian circuits and paths in subset graphs
  with circular adjacency", *Discrete Math.* 122 (1993) 153–165,
  doi:[10.1016/0012-365X(93)90292-2](https://doi.org/10.1016/0012-365X(93)90292-2).
  **Read by the bibliography search** (2026-12-04, from a copy
  of the paper): Thm 1 p. 154, a Hamiltonian cycle exists iff not (n and k both even) and
  not (n ≥ 7 and k = 2 or n − 2); Thm 2 p. 164, a Hamiltonian path exists iff n and k are not
  both even; Lemma 1 p. 154, the both-even case by the parity imbalance. Both proofs are
  constructive, by induction from G(w, p) to G(w − 2, p − 2) and G(w − 2, p), starting from
  circuits with a "Property C" for k = 1, n − 1 and, n odd ≥ 7, k = 4, n − 4. Lemma 2 p. 154 is
  printed without the n ≥ 7 that Fig. 1 p. 155 ((5, 2), (5, 3)) shows it needs. Every case
  computed here (n ≤ 12) agrees.
  It completes J. Joichi, D. White, "Gray codes in graphs of subsets", *Discrete Math.* 31
  (1980) 29–41 (read by the bibliography search, p. 29): not Hamiltonian when n, k are both even
  or k = 2, n − 2 with n odd ≥ 7; Hamiltonian for k = 3, for k = 4 with n odd, for k = 5 with
  n ≠ 7.
- **Why k = 2 fails to close** (our argument, to compare with the paper): a dyad of two
  neighbouring notes {a, a + 1} has only two moves, so a closed tour uses both; following
  these forced steps closes a ring through the dyads of span 1 and 2 only, which leaves out the
  wider ones as soon as n ≥ 7.
- **The parity half** (our argument; standard): when n is even, the parity of the sum of the
  notes is well defined and every move changes it (by 1 or n − 1). The graph is bipartite, so a
  tour needs the two sides to differ by at most one. The difference is ± the Gaussian binomial
  [n choose k] at q = −1: 0 for k odd, ±C(n/2, k/2) for k even (identity checked numerically by
  a search agent for n ≤ 10, no written source found; the q = −1 value of the q-binomial is
  classical, recalled). On 12 notes: 4-note chords split 255 / 240, so **no tour of the 495
  four-note chords** (seventh chords and all), and likewise for 2, 6, 8, 10 notes.
- **The straight case** (a keyboard with ends, no wrap-around), the "adjacent interchange" Gray
  code for combinations: a tour exists iff k ∈ {0, 1, n − 1, n} or n is even and k odd; no
  closed tour for 2 ≤ k ≤ n − 2 (the two extreme clusters have one move each). P. Eades,
  M. Hickey, R. Read, *J. ACM* 31 (1984) 19–29, and independently M. Buck, D. Wiedemann,
  *Discrete Math.* 48 (1984) 163–171 (**read** by the bibliography search: Thm 1 p. 164, a path
  for n even, k odd, proof by induction p. 168; Eades–Hickey–Read not obtained), the iff from T. Mütze, "Combinatorial Gray codes, an
  updated survey", *Electron. J. Combin.* DS26 (2023), arXiv:2202.01280v4, §4.1 pp. 24–25
  (**read**), and R. Fabila-Monroy et al., "Token graphs", *Graphs Combin.* 28 (2012) §6, Thm 15
  (**read**: a Hamiltonian path in G gives one in F_k(G) when n is even and k odd).
- **k = 2 alone**: F_2(C_n) is not Hamiltonian for n = 4 or n ≥ 6 (Y. Alavi, M. Behzad,
  P. Erdős, D. Lick, "Double vertex graphs", 1991, second hand from L. Adame, L. M. Rivera,
  A. L. Trujillo-Negrete, arXiv:2101.01855).
- **In music theory nothing found** on tours of this graph: G. Akhmedov, M. Winter (*J. Math.
  Music* 8 (2014), read) and Wixey–Sturman (arXiv:1602.04137, read) use other chord graphs;
  Albini–Antonini (MCM 2009) the dual of the Tonnetz (metadata only). J. Douthett,
  P. Steinbach, *J. Music Theory* 42(2) (1998), read by the bibliography search: the only
  "every chord" statement is p. 249, the alternating L R cycle is Hamiltonian on the 24 triads;
  on the seventh chords' Towers Torus (pp. 249–252) cycles of 18 and 36 chords are named, with no
  question of a Hamiltonian one. Cohn, Tymoczko not checked for this point.

- **Close relatives for the variants** (bibliography search, 2026-12-04; abstract and theorem
  list only): S. Felsner, L. Kleist, T. Mütze, L. Sering, *SIAM J. Discrete Math.* 34 (2020),
  arXiv:1712.07421: for odd n, the 2-note chords have a tour using each transposition exactly
  once, made of n blocks each a transposition of the last (a *single-track* code); Mütze's open
  problem P21 (survey p. 24) asks the same for k notes. Single-track codes: survey §3.12
  pp. 17–18. Chords up to transposition (fixed-density necklaces): a cyclic tour exists for all
  n, k (Wang–Savage 1996; Ueda 2000), survey §4.3. Nothing on voices moving in a fixed order.

## Computed here (`voice_tours.py`, not proved)

- `table`: for every n ≤ 12 and 2 ≤ k ≤ n − 2, a closed tour is found by a random backbite walk
  exactly where the reading of Enns above says one exists, and checked move by move; where the
  sides differ the script says so. Closed tours found: 220 three-note and 792 five-note chords
  of 12 notes; also the 2 024 three-note chords of 24 notes (separate run, same code).
- `round-robin`, **our variant: voices move strictly in turn** (label the voices in their
  order round the clock, which a move never changes; step t moves voice t mod k, or the reverse
  order). Exhaustive over every starting chord class and both orders: **no open and no closed
  tour** for 3 voices on n = 5 … 9 and for 4 voices on n = 6 … 8. n = 10 … 12 with 3 voices ran
  out of its budget. A closed one on 12 notes with 3 voices cannot exist anyway: 220 is not a
  multiple of 3, and the labels come back in place only after a multiple of 3 steps (our
  argument, not checked against a source). Nothing found in the literature (search of
  2026-12-04, thin on this point: Mütze's survey not yet read for rotation-order Gray codes).

## Voices in turn: a counting obstruction (our own, on paper, 2026-12-04)

Label the voices 0 … k − 1 in their order round the clock (a move never changes it) and let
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
any clock but 11 notes**, and in particular none on 12 or 24. **Proved in Lean** for every n ≥ 5, both orders
(`VoiceTurns.no_roundRobin_three`, section Lean below).

**Conclusion for 3 voices: no round-robin tour on any clock of 5 notes or more** (on 3 notes the
one chord is a trivial tour; 4 notes is not looked at here): every n ≠ 11 by the counting argument,
proved in Lean; n = 11 by the SAT computation below (not checked by a proof).

**More voices** (`voice_tours.py round-robin-count`, formula checked to n = 400 by the
closed forms): 5 voices pass the test only on 8 notes, 7 voices on 10 and 12, 9 voices on
12, 14, 16 (when the clock is too small for any all-even chord the test says nothing). Even
numbers of voices on odd clocks are not touched by this test (no pattern is fixed by every
rotation); there other patterns (0101…) give weaker conditions, not worked out.

**The cases the test leaves** (computed): 3 voices on 11 notes, CaDiCaL SAT solver on a
one-hot encoding (each step one labelled chord, each chord exactly once, steps joined by the
right voice's move; the parity pattern of each step fixed from one of the starting patterns,
the reverse order being the mirror image): **3 voices in turn on 11 notes: no open tour** (all three start patterns UNSAT: 010 in 144 s and 111 in 629 s in the cloud; 100 took 0.7 h on the PC (2 528 s, 2026-12-05), CaDiCaL 1.9.5 via python-sat, first chord fixed with voice 0 on note 0; the cloud had not finished 100 after about 2 h with several encodings). This is a computation, not a proof: no UNSAT certificate was produced or checked. A closed tour on 11 notes is excluded with the open one. 5 voices on 8 notes: none (exhaustive
search, `round-robin`). Not yet: 7 voices on 10 and 12 notes, 9 voices on 12 to 16.

Not found in the literature (Mütze's survey §3.12 single-track codes and §4.3 necklaces are the
nearest, read by the bibliography search; nothing on a prescribed order of the moving elements).

## Lean

Proved (2026-12-04), Mathlib only, no `sorry`, no `native_decide`; `#print axioms` gives
`propext`, `Classical.choice`, `Quot.sound` for each main theorem.

- [`MusicConjectures/VoiceTours.lean`](../../MusicConjectures/VoiceTours.lean): `Chord n k`
  (k-subsets of `ZMod n`), `MoveRel`, `voiceGraph n k`, `HasTour`, `HasClosedTour`. Enns's two
  theorems are stated as `EnnsTours` and `EnnsClosedTours` (definitions of propositions, **not
  proved**).
  - `neg_one_pow_adj`: on an even clock every move changes the sign `(-1)^(sum of the notes)`.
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
  - `exists_isHamiltonianCycle_of_list`: a Hamiltonian cycle from a list checked by `decide`.
- [`MusicConjectures/VoiceToursTwelve.lean`](../../MusicConjectures/VoiceToursTwelve.lean):
  **`hasClosedTour_twelve_three`**, a closed tour of the 220 three-note chords of 12 notes,
  the tour printed by `voice_tours.py lean --n 12 --k 3` into
  [`VoiceToursData.lean`](../../MusicConjectures/VoiceToursData.lean) and checked by
  `decide +kernel` (every move, the closing move, no repeat, 220 chords).
- [`MusicConjectures/VoiceTurns.lean`](../../MusicConjectures/VoiceTurns.lean) (2026-12-05),
  **voices in turn**, the counting obstruction above for 3 voices, for every clock:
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
- Build on a Windows PC: `VoiceTours` 11 s, `VoiceToursData` 4 s, `VoiceToursTwelve` 19 s, `VoiceTurns` 15 s; peak
  working set of the `lean` process about 5 GB (most of it Mathlib's mapped `.olean` files).
- **Five voices** (792 chords) was tried the same way: it checks (164 s) but peaks at about
  28 GB, over the 8 GB budget, so it is **not** in the library. To try next: check the repeats
  through a bitmask of the 4 096 note sets instead of the quadratic `Nodup`, which is the likely
  cost.

## Open, for us

1. **Voices in turn.** Done in Lean for 3 voices (`VoiceTurns`). Left: the same for k voices; the small
   cases it leaves (7 voices on 10 and 12 notes, 9 voices on 12 to 16); even numbers of voices
   on odd clocks.
2. **Lean.** Done: the parity half for every clock and the closed tour of 3 voices on 12 notes
   (section Lean above). Left: 5 voices on 12 notes within the memory budget; the k = 2
   obstruction for every n ≥ 7; Enns's constructions (`EnnsTours`, `EnnsClosedTours`). Nobody's Lean found for
   Enns's theorem (search not yet done for this point).
3. **Left to Solve**: a faithful statement for mo-306781 (needs the go-ahead).
4. **Hearsight**: a figure playing a closed tour of the 220 three-note chords on the Tonnetz or
   the pads (not started; not yet heard).
