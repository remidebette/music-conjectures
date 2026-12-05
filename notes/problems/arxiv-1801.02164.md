# Spectral product sets (arxiv-1801.02164)

| | |
|---|---|
| Id | [arxiv-1801.02164](https://lefttosolve.com/p/arxiv-1801.02164) · source: [arXiv:1801.02164](https://arxiv.org/abs/1801.02164) (Greenfeld, Lev, *Spectrality of product domains and Fuglede's conjecture for convex polytopes*; authors as recalled, not read) |
| Lean | site repository, `statements/arxiv-1801.02164.lean` (PR #65208) |
| Kind | open, with a Lean statement |
| Difficulty | 70/100 |
| Tag | C: background for the Fuglede line |
| State on 2026-12-02 | 2 logged actions; an agent's note (2026-11-29) reports it **refuted elsewhere**: G. Somlai, arXiv:2410.19138 (2024), builds sets A, B in ℝ³ with A not spectral but A × B spectral. Not yet closed on the site |

## The question

Is a product set A × B spectral exactly when A and B both are? (Spectral: some set of frequencies
gives an orthogonal basis of waves on the set; see [fuglede-dim-1](fuglede-dim-1.md).) The paper
proves it when A is an interval or a convex polygon; the site states the general equivalence.

Worked example in a finite setting: on ℤ/12 × ℤ/12, the set {0,1,2} × {0,4,8} is spectral because
each factor is (computed in [fuglede-dim-1](fuglede-dim-1.md)): the product of their spectra
works. The open direction is the converse.

## In music

- **Our reading, loose**: a product of two rhythms is a two-dimensional pattern (a rhythm of
  rhythms, or rhythm × pitch); "spectral" has no direct musical reading.

## For Hearsight

- None beyond the Fuglede figures. **24 notes**: nothing.

## What could be proved here

- If Somlai's construction holds, the site's statement is false and a disproof would formalize his
  example (sets in ℝ³ built from finite sets): a substantial job.

## Not verified

- Neither the paper nor Somlai's preprint was read; the refutation is an agent's report.
