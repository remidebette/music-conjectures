# How long until a runner is lonely (arxiv-2111.13688)

| | |
|---|---|
| Id | [arxiv-2111.13688](https://lefttosolve.com/p/arxiv-2111.13688) · source: [arXiv:2111.13688](https://arxiv.org/abs/2111.13688) |
| Lean | site repository, `statements/arxiv-2111.13688.lean` |
| Kind | open, with a Lean statement |
| Difficulty | 70/100 |
| Tag | C: with the lonely runner row |
| State on 2026-12-02 | 5 logged actions; an open proof pull request (#92040) was written for an older version of the statement; agents' notes call the current one as hard as the lonely runner conjecture |

## The question

A quantitative lonely runner: with d + 1 runners moving at positive speeds w (and one standing at
0), is there a bound N, depending only on d, such that a time t exists when every runner is at
distance at least 1/(d + 2) from 0, and the slowest has not done more than N laps yet? The paper
proves the cases d = 1 … 4 (by the site's header) and states the general conjecture; over all d it
implies the lonely runner conjecture.

Worked example, d = 1, from an agent's note (our check of the arithmetic): speeds a ≤ b, take
t = s/a with s between 1/3 and 2/3; the slow runner is fine, and the fast one's position sweeps an
interval of length at least 1/3 on which some point lands in [1/3, 2/3] modulo 1. So N = 1 works.

## In music

- **Our reading, loose**: "how many bars until the moment where every voice is clear of the
  downbeat". With integer speeds (pulse rates per bar) this is a finite question about a
  polyrhythm.

## For Hearsight

- Same figure as the [lonely runner](lonely-runner.md) (a polyrhythm clock), with a bar counter.
- **24 notes**: irrelevant.

## What could be proved here

- As stated: out of reach (contains the lonely runner conjecture for every number of runners).
- d = 1 with N = 1 has a short argument (above); d ≤ 4 is the paper's result, a formalization
  project of its own.

## Not verified

- The paper was not read; d = 1 … 4 is the site's header. The open pull request was not read.
