# Is harmonic syntax finite-state on the surface?

| | |
|---|---|
| Kind | our question; a fragment proved, the rest computed |
| Lean | [`MusicConjectures/HarmonySyntax.lean`](../../MusicConjectures/HarmonySyntax.lean) |
| Computed | `scripts/harmony_syntax.py` |
| Anchors | [`../music-anchors.md`](../music-anchors.md), section "Unresolved dominants are a debt" |

## The question, in our words

Rohrmeier's grammar of tonal and jazz harmony derives a chord sequence from its final tonic. Every
rule puts a dependent chord before its head: prolongation (`X → X X`) and preparation
(`X → Prep/X X`, where the preparing chord is the diatonic fifth, the applied dominant `V/X`,
`vii°/X`, `ii/X` or the plagal `IV/X`). It is a context-free grammar over finitely many chords.
Rohrmeier argues in words that harmony needs this memory and that Markov tables lack it. The
question is whether the *surface* strings, the chord sequences with no trees attached, could
still be exactly the strings some finite automaton accepts, which would make the difference
between the two models one of explanation and not of the sequences allowed.

## Answer so far

- **Proved (Lean), for every note clock:** with chords named by their roots, prolongation and
  the applied dominant alone (`D(X) = {X, X + fifth}`) generate a language that is *not
  regular*. A rising chain of fifths leaves every chord waiting for a resolution; the grammar
  accepts the rising chain followed by a falling chain back home, and refuses it when the
  falling chain is shorter, however many times the rising chain has gone round the circle
  (`not_isRegular_language`; on 12 notes `not_isRegular_twelve`).
- **Computed, not proved:** with the other preparations added, the fewest chords needed to
  close an opening still grows without bound, so those languages are not regular either (a
  finite automaton with `N` states always closes within `N` chords). Fewest closing chords after
  a rising chain of 5, 9, ..., 25 chords:

  | Rules (roots only) | rising fifths | rising whole tones |
  |---|---|---|
  | prolongation, `V/X` | 4, 8, 12, 16, 20, 24 | 8, 16, 24, 32, 40, 48 |
  | + `IV/X` (plagal) | 4, 4, 0, 4, 4, 0 | 8, 16, 24, 32, 40, 48 |
  | + `vii°/X`, `ii/X` | 2, 4, 6, 8, 10, 12 | 4, 8, 12, 16, 20, 24 |
  | all of these | 2, 3, 0, 2, 3, 0 | 3, 6, 8, 11, 14, 16 |

  The plagal rule lets a rising fifth resolve backwards, so rising fifths stop counting; rising
  whole tones still count with every rule set tried.

The greedy parser behind these numbers: reading left to right with a stack of finished subtrees,
each new chord takes as dependents the longest run on top of the stack that it may govern. Taking
fewer is never better (dropping a stack element never removes a completion), so the greedy parse
accepts exactly the derived strings. The script checks this against a CYK parse for 30 random
grammars on 4 chords, every string up to length 7. The argument is ours and not yet in Lean.

## Lean

Only `propext`, `Classical.choice`, `Quot.sound`.

- `Gen g r w`: derivation trees of the two-rule grammar, written as an inductive predicate
  (the rules themselves). `language g r`. Not linked yet to Mathlib's `ContextFreeGrammar`.
- `Lift`: heights (fifths above the final chord), rising freely and falling by at most one;
  `Gen.exists_lift` (every derivation has heights ending at 0), `Lift.add_le_of_asc`,
  `Lift.le_add_length`.
- `gen_asc_append_down`, `not_gen_asc_append_down`, then Myhill–Nerode:
  `not_isRegular_language`, `not_isRegular_twelve`.

Reused from Mathlib: `Language.IsRegular`, `Language.leftQuotient`,
`Language.IsRegular.finite_range_leftQuotient`. Rebuilt: nothing.

## Still to do

- The full rule set (with keys, chord qualities and the diatonic fifth) in Lean: the height
  argument needs every preparation to go up, which the plagal rule breaks; whole tones may need
  a potential of their own.
- The greedy-parse lemma in Lean, and Hearsight's applied-chord finder (`Moves.lean`) as that
  parse.
- A literature search for a proof of non-regularity (Steedman 1984, Harasim, Rohrmeier and
  O'Donnell 2018, Katz and Pesetsky).

## Sources

- M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  *Music Theory and Analysis* 7(1) (2020): §3.1, rules (1) p. 16, (4) p. 17, (5)–(9) p. 18,
  (10)–(13) p. 19.
- M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011):
  pp. 49–50, Markov models against context-free dependencies.
- D. Harasim, M. Rohrmeier, T. J. O'Donnell, "A generalized parsing framework for generative
  models of harmonic syntax", ISMIR 2018: abstract context-free grammars, Def. 1.
