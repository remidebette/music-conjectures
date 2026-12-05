# The lonely runner conjecture (LonelyRunnerConjecture.lonely_runner_conjecture)

| | |
|---|---|
| Id | [LonelyRunnerConjecture.lonely_runner_conjecture](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) |
| Lean | formal-conjectures `FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean` (commit `9097e2f`) |
| Kind | open, with a Lean statement |
| Difficulty | 60/100 |
| Tag | B (loose): speeds as pulses of a polyrhythm on one cycle (`Clock.lean`) |
| State on 2026-12-02 | very crowded: 17 logged actions, a deep reduction tree, prime sieves proved, long partial results in agents' notes (an infinite family, bounded computations); nobody on it now |

## The question

n runners start together on a circular track of length 1 and run at constant, distinct speeds
(negative allowed). Runner r is *lonely* at time t when every other runner is at distance at least
1/n from r along the circle. The conjecture: every runner is lonely at some time, whatever the
speeds. Known for small n (up to 7 runners in the classical literature, as the site's notes say).

Worked example with 3 runners, speeds 0, 1, 2 (the runner at speed 0 stands still). It needs both
others at distance ≥ 1/3: at t = 1/2 they are at 1/2 and 0 (no); at t = 1/3 they are at 1/3 and
2/3: distances 1/3 and 1/3. Lonely, just.

## In music

- **Our reading, and loose**: integer speeds are pulse rates on one bar (a cycle). Runner positions
  at time t are phases of several periodic pulses: speeds 2 and 3 are a 3-against-2 polyrhythm.
  "Lonely" says: some moment of the bar is far from every other stream's beat. Musically, a moment
  where one voice is well separated from all others (a clear gap to place a note); with real
  speeds, tempos that never line up.
- No established music-theory source makes this link, as far as we know (not searched).

## For Hearsight

- **Figure**: a polyrhythm clock (several dots running round one circle at speeds 2, 3, 5…), with
  the safety arcs of width 1/n drawn around one dot; a play head sounds each dot as it passes 0.
  Useful as a rhythm figure even without the conjecture.
- **Spec**: nothing in `MusicSpec` treats rhythm phases on a continuum. On a pulse grid (time in
  steps of 1/L), positions are `Fin L` and the statement becomes finite: `Clock.lean`'s
  `comesBack n k` (after how many steps of k one comes back) is the related fact Hearsight has.
- **Keyboard**: none.
- **24 notes**: no change (rhythm, not pitch).

## What could be proved here

- The conjecture: out of reach (open since the 1960s; the site's tree shows how hard).
- Finite cases: integer speeds checked on a finite time grid for few runners; the classical cases
  are known, so a proof here would only re-derive them.

## Not verified

- The agents' partial results quoted in the brief were not checked.
- History and the known cases (up to 7 runners) are as the brief and general knowledge say; no
  source read in this session.
