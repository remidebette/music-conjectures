# Is harmonic syntax finite-state on the surface?

| | |
|---|---|
| Kind | our question; a fragment proved, the rest computed |
| Lean | [`MusicConjectures/Grammar/HarmonySyntax.lean`](../../MusicConjectures/Grammar/HarmonySyntax.lean) |
| Computed | `scripts/harmony_syntax.py` |
| Anchors | [`../music-anchors/README.md`](../music-anchors/README.md), section "Unresolved dominants are a debt" |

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

## Rohrmeier's 2020 grammar in full (`MusicConjectures/Grammar/RohrmeierGrammar.lean`)

The direction that matters for Hearsight is the context-free one: trees, not automata.
`RohrmeierGrammar.lean` writes down all the rules of Rohrmeier (2020, §3.1–3.2, rules (1)–(20),
pp. 16–23) as a Mathlib `ContextFreeGrammar` on every note clock. The symbols are the seven
degrees of every key, so `V/V` is the fifth degree of the key of `V`, and modulation, tritone
substitution, the backdoor dominant and borrowing are one-for-one rewrites that change the key.
On a clock of `n ≠ 0` notes the instances of his rule schemas are finitely many, so his
"abstract" grammar (p. 16) is an ordinary context-free grammar. `PTree` is a derivation tree
drawn as he draws them, and a valid tree is a derivation (`PTree.derives`). His Figures 4, 6, 8,
9 (top) and 15 are valid trees, on 12 notes and, written on the chain of fifths, on 19 and 31.

Left out so far: the empty tonic (p. 35), the length features of the form templates and the
relaxed blues typing.

## Rohrmeier's 2011 grammar (`MusicConjectures/Grammar/Rohrmeier2011.lean`)

The earlier grammar (Rohrmeier 2011, rules (1)–(28), pp. 39–44) has four levels: phrases, the
functional regions and Riemannian functions (tonic, dominant and subdominant regions, `t s d` and
their parallels `tp tcp sp dp`), scale degrees with their applied dominants and diatonic fifths,
and the surface. It is a Mathlib grammar too, with the same keys and chords, and his Figures 2, 4
(both analyses) and 5 are valid trees on 12, 19 and 31 notes. Figures 3 and 6 derive one pivot
chord from two branches, which is not a tree. Both grammars share `GrammarTree.lean`: a grammar
given by its right sides and its derivation trees.

The trees are PaperLib's parse trees (`ContextFreeGrammar.ParseTree`, AI-written, the statements
used read): `PTree` is a PaperLib tree with its proofs taken out, so that it can be computed,
printed and compared. A valid `PTree` gives a PaperLib tree (`toParseTree`) and every PaperLib tree
gives a valid `PTree` (`ofParseTree`), so a chord sequence is in the language exactly when it is
the leaves of a valid `PTree` (`mem_language_iff`). A node has any number of children, so rule
(28) of 2011, a surface chord repeated, is a tree too. Nothing in Mathlib, PaperLib, Tau Ceti or
cslib was about harmony; cslib-frontier's proved CYK parser needs Chomsky normal form, which
these grammars are not in.

## A parser (`GrammarParse.lean`, `RohrmeierParse.lean`)

A chart parser, bottom up, for any grammar given by its right sides, ranking trees by size; every
tree it returns is checked against the grammar, so it is sound (`mem_language_of_mem_parse`). On
the chords of Rohrmeier's 2020 Fig. 4 (right) and Fig. 15, the smallest tree it finds is the one he
draws (`scripts/RohrmeierParseDemo.lean`); on Fig. 9 (top) it is not: he prepares the second `V`
by `IV` (rule 6), where the smallest tree prolongs the tonic over `F`. (An earlier version of this
note said Fig. 9 matched; it does not.) For the 2011 grammar the smallest trees stay at
the scale-degree level, which shows how far its functional and degree levels overlap. The trees
come out as JSON for drawing.

## A complete recogniser (`GrammarCNF.lean`, `RohrmeierRecognise.lean`)

Any grammar given by its right sides, with no empty right side, is put into Chomsky normal form (a
new nonterminal is a list of old symbols; one-for-one rules removed through their closure, proved
exact; long right sides split) and decided by the Cocke–Younger–Kasami table. `recognise_iff`: the
table accepts a word exactly when it is in the language. For Rohrmeier's two grammars, on every
note clock: `recognise2020_iff`, `recognise2011_iff`. The table and its proof follow cslib-frontier's
CYK, which cannot be imported next to PaperLib's parse trees (both declare
`ContextFreeGrammar.derives_append_iff`). The smallest-tree parser stays for readings; the
recogniser answers whether a sequence is grammatical at all (`scripts/RohrmeierParseDemo.lean`, on
12 notes). The 2020 grammar accepts his Figures 4 (right), 6 and 8 and rejects each without its
final chord, and rejects Figures 6 and 8 reversed (Figure 4 reversed still ends on the tonic and
is accepted). The 2011 grammar accepts his Figures 2, 4 and 5 but also each without its final
chord and each reversed: its half-cadence rule `TR → TR DR` and its modulations by `ψ` let almost
any sequence through, so the ranking of readings matters more there than membership.

## Ranking readings by cost (`GrammarWeight.lean`, `RohrmeierWeight.lean`)

A rule gets a cost in ℕ (`-log` of a probability) and a tree the sum of its rules' costs. This is a
weighted grammar of PaperLib over Mathlib's min-plus semiring `MinTropical ℕ∞`
(`weight_toParseTree`: PaperLib's weight of a tree is its cost; the semiring's sum is `min`, so the
best reading is the cheapest tree). The parser ranks by any such cost. For Rohrmeier's 2020 grammar:
`schemaOf` reads his rule schema (1), (5)–(20) or a surface chord off each rule; `uniformCost` is the
grammar with every right side of a symbol equally likely, the uniform prior of Harasim, Rohrmeier
and O'Donnell (ISMIR 2018, §6.2); `schemaCost` gives each schema one cost in every key, their
key-independent model (§3.1); `fitCosts` estimates those costs from trees by counting schemas.

`GrammarViterbi.lean` keeps only the cheapest tree per symbol and span (Viterbi; Goodman,
"Semiring parsing", 1999), in arrays indexed by symbol: all five figures, Fig. 8's twelve chords
included, take well under a second each in the interpreter, where the list-based chart needed over
90 minutes for Fig. 8. It is sound (`mem_language_of_best`). That its tree is the cheapest is
proved by checking its answer rather than its loop (`GrammarOptimal.lean`): the chart's costs are
read as a table of lower bounds; if no rule beats the table (`feasible`, a finite check), every
valid tree costs at least the table's entry (`bound_le_cost`), so the tree returned by
`bestCertified` is a cheapest one (`bestCertified_optimal`; for the 2020 grammar and any costs,
`RohrmeierWeight.cheapest2020`). The check passes on all fifteen runs below, so each line of the
table is a theorem's instance: for Fig. 8, for example, no tree of the grammar has fewer than 24
rules, and the one Rohrmeier draws has 25. `scripts/RohrmeierWeightDemo.lean`, on 12 notes, compares the cheapest tree with the one
Rohrmeier draws, with schema costs fitted on his other figures (each left out in turn):

| Figure | one per rule | uniform grammar | schema costs from the other figures |
|---|---|---|---|
| 4 (right) | his | other (48193 < 48821) | his |
| 6 | tie (20) | other | tie |
| 8 | other (24 < 25) | other | other |
| 9 (top) | tie (21) | other | other |
| 15 | his | his | his |

"Tie": his tree costs as little as the one returned. Five figures are far
too few to fit costs; the point is the machinery. Learning them needs a corpus of trees: the Jazz
Harmony Treebank (Harasim, Finkensiep, Ericson, O'Donnell and Rohrmeier, ISMIR 2020) holds such
analyses; only schema counts drawn from it, not its pieces, would go into this repository.

## Costs for the 2011 grammar (`Rohrmeier2011Weight.lean`)

The same machinery for Rohrmeier's 2011 grammar. `Schema` lists his rules (1)–(18) and (20)–(28)
by number ((19) only defines `D(X)`), with the surface rule and a catch-all `other`; `schemaOf` reads
the schema off a rule from its shape, telling (17), an applied dominant, from (18), the diatonic
fifth, by `dominants` (the `V` of a major key is both; (17) is taken). It is proved that no rule of
the grammar is `other`, on every note clock (`schemaOf_ne_other`). The uniform grammar, the schema
counts and the fit are now written once for any grammar in `RohrmeierWeight.lean` (`uniformOf`,
`stepLabels`, `labelCounts`, `fitLabelCosts`) and used by both. `cheapest2011` certifies the tree of
`bestCertified` for a piece in a key, for any costs.

`scripts/Rohrmeier2011WeightDemo.lean`, on 12 notes, as for 2020 (fitted costs leave out the figure,
and for Fig. 4 both its analyses, which have the same chords). The certificate check passes on all
twelve runs, each in under 5 seconds in the interpreter (51 · 12 symbols, ternary rule (21)
included):

| Figure | one per rule | uniform grammar | schema costs from the other figures |
|---|---|---|---|
| 2 | other (14 < 16) | other | other |
| 4, analysis 1 | other (16 < 17) | other | other |
| 4, analysis 2 | other (16 < 25) | other | other |
| 5 | other (27 < 31) | other | other |

None of his 2011 trees is the cheapest under any of the three costs. The cheapest trees lean on the
scale-degree level: in Fig. 4 the whole chain of fifths hangs from `t → i` as (18) steps (one of
them a (17) under the fitted costs), so the regions (`TR → DR t`, `DR → d`) and the modulation of
his second analysis are never paid for; in Fig. 5 the opening `C` becomes a diatonic fifth (18) or
an applied dominant (17) of `IV`, not a tonic region of its own. Every one of his steps has a
schema (the demo checks it on the four trees too). Two limits: the chart's index only takes right
sides of one chord or of one to three symbols, so it never uses rule (28) (a repeated chord, whose
right sides hold two chords or a chord and a symbol; none of the figures repeats one; the
certificate still covers it, since the check runs over every rule); and four trees are far too few
to fit thirty schema costs.

## Against the Jazz Harmony Treebank (`scripts/TreebankEval.lean`)

The treebank (Harasim, Finkensiep, Ericson, O'Donnell and Rohrmeier, ISMIR 2020; CC BY-NC-SA 4.0)
holds 150 expert tree analyses of jazz chord sequences. It is not in this repository:
`scripts/jht_convert.py` turns it into numbered lines (no titles) outside it, and the Lean script
prints totals only. Chord forms map to our qualities; 127 of 4049 chords are approximated (`m6`,
`m^7` as minor). Five folds: the tunes numbered `f` mod 5 are tested, the others train. On 12 notes,
with the tune's key:

- **in the language**: 140 of 150 tunes have a tree in Rohrmeier's 2020 grammar;
- **coverage**: 106 of 150 have a tree with exactly the experts' brackets (the Viterbi chart
  restricted to their spans). The other 44 use a step the grammar lacks;
- **span precision** of the cheapest tree (share of its inner spans that are the experts'), over the
  3623 spans of the 150 tests:

| Costs | spans right |
|---|---|
| one per rule (smallest tree) | 38.0% |
| uniform grammar | 38.5% |
| schema costs over all symbols, fitted on the training folds | 46.3% |
| schema costs per class of symbol (degree and mode), fitted likewise | 47.0% |

Each tree scored is proved the cheapest: the test trees come from `bestCertified`, whose certificate
check passed on every tune that is in the language, under all four costs, and the figures above are
unchanged from the uncertified run. The training trees (cheapest within the experts' brackets) are
not certified: the certificate has no bracket-restricted form yet.

Training uses, for each training tune that fits the experts' brackets, the cheapest such tree under
the uniform grammar, and counts its schemas. For comparison only (other data, other test set):
Harasim, Rohrmeier and O'Donnell (ISMIR 2018, §6.2, p. 157) report 36.3% under a uniform prior and
45.95% after training their key-independent model on iRealPro sequences, tested on 13 hand-annotated
tunes.

## From 2011 trees to 2020 trees (`MusicConjectures/Grammar/Rohrmeier2011To2020.lean`)

Rohrmeier (2020, §4.2, p. 28, and Fig. 9, p. 29) says what the 2020 grammar does to the 2011 one:
the phrase level goes to form, and the functional regions and Riemannian functions go, leaving
Roman numerals throughout. `translate` does that to trees: a piece, phrase or tonic region becomes
`I`, a dominant region `V`, a subdominant region `IV`, a function the degree it names first; a
step that then keeps its symbol disappears; a step that changes it becomes a 2020 one-for-one step;
`TR → DR t` becomes `I → V I` (rule 5) and `DR → SR d` becomes `V → IV V` (rule 6). The 2011 `V/X`
of a minor `X` is the `V` of the major key on `X`, the 2020 one the `V` of its minor key: the same
chord, joined by a borrowing node.

- **Proved, every tree:** the translation keeps the chords (`yield_translate`).
- **Proved, every note clock:** a tree whose steps all become 2020 rules (`frag`, a decidable
  condition; `okSteps` for a valid 2011 tree, `frag_of_okSteps`) translates to a valid 2020 tree;
  topped by a piece in `k`, to a tree topped by the tonic of `k`, so its chords are a 2020 piece
  (`translate_spec`). The steps that do: rules (1)–(5), (7)–(10), (11) in minor, (15), (16) on
  `t s d`, (18), `V/X` of a non-diminished `X`, (20)–(22), `d → V`, (24)–(27), surface chords and
  repeated chords (`okStep_*`).
- **Proved, 12 notes, every key:** the steps that do not: the half cadence (6), the deceptive
  `t → tp` in major, the parallels (12)–(14), `d → VII`, the Neapolitan, (16) on the parallels,
  `VII/X` and the dominants of a diminished `X` (`not_okStep_*`, `okStep_dominants`). His 2011
  Figs. 2 and 4 (first analysis) translate; Fig. 4 (second analysis, `s → sp`) and Fig. 5 (`t → tp`
  in C, `VII/V`) do not (`okSteps_figures`).
- **His 2020 Fig. 9:** the 2011-style tree there uses three steps rules (1)–(10) lack (a piece as two
  phrases side by side, `TR → DR TR`, and functions preparing functions, `d → s d`, `t → d t`).
  Written with the nearest 2011 rules (`Examples.fig9`), it translates to his 2020 tree except that
  the last `G⁷` prolongs the `V` before it instead of preparing the final tonic (`translate_fig9`).
- **The languages, 12 notes:** `C G` (a half cadence) is a 2011 piece in C and not a 2020 one
  (`halfCadence_separates`, proved: the last chord of a 2020 tree is written by a symbol its top
  reaches by one-for-one rules, `last_chord`, and from the tonic of C those reach only the tonics of
  C, E♭, F♯, A and their relative majors). **Correction to the earlier note:** the deceptive ending
  is *not* a separation on 12 notes: `C G Am` is a piece of both (`deceptive_both`), the 2020 tree
  reaching the tonic of A by relative major, modulation and change of mode three times over (a
  minor third each turn) and preparing it by its backdoor dominant `G`. On 19 notes six such turns
  make a fifth, and `C G` is a 2020 piece as well (`halfCadence_nineteen`): iterating rules 14–16
  makes any tonic reachable where the minor third generates the note clock.
- `scripts/Rohrmeier2011To2020Demo.lean` prints each 2011 figure, its translation, whether it is a
  valid 2020 tree and which steps have no counterpart (evidence; the theorems are above).

## A correction to the 2011 module: rule (23) in minor

Until this change `Rohrmeier2011.rhs` wrote the `VII` of rule (23), `d → V | VII`, in a minor key
as the seventh degree of that key, which in this module is its `♭VII`: the same chord as the
dominant parallel of rule (25), and not a leading-tone chord. It is now the seventh degree of the
parallel major (the leading-tone chord, as `VII/X` already was in rule (17)); `d → ♭VII` in minor
is reached only through `d → dp` (14), as in the paper. The paper writes `VII` in both rules
without saying which; this reading is the one under which they differ. The figures and every
theorem still hold; `not_okStep_leadingTone_minor` adds the new step to the list of 2011 steps with
no 2020 counterpart. Our kinds write the leading-tone chord as half-diminished or as a diminished
triad, not as a diminished seventh: a limit of `Kind.admits`, left as it is.

## Steedman's 1984 blues grammar (`MusicConjectures/Grammar/Steedman1984.lean`)

Steedman (*Music Perception* 2(1), 1984, rules (31) p. 68 and (32) p. 69) derives every jazz
twelve-bar blues from a six-chord skeleton (rule 0, `I I⁷ IV I V⁷ I`, two bars each). Only rules 0,
1 (a chord as two halves of itself) and 2 (a chord, then its subdominant) are context-free, as he
says himself (p. 62). Rules 3a/3b (the chord before a dominant seventh becomes that seventh's
dominant), 4 (a dominant seventh becomes the chord a half step above its target), 5 (`x x x →
x IIm IIIm` of `x`) and 6 (a passing `♯x°⁷` between two chords) rewrite a chord in the context of
its neighbours, which need not be its sisters in the metric tree (his (12)–(13)), and rule 3
restricts its `w` by derivation history (no affix, root not changed by an earlier substitution).
Every rule is non-contracting, so the grammar is monotone (type 1). Neither Mathlib nor PaperLib
has unrestricted or context-sensitive grammars, so the module defines the whole system as a
string-rewriting relation (`fire`, `Step`, `Derives`, `language`): letters are chords with his
annotations (minor, seventh, `°7`), their level in the metric tree, and the history mark.

- **Proved:** the basic twelve-bar blues, major or minor, is in the language in every key, on every
  note clock and for every generator (`basic_mem_language`); his derivations (1), (2), (8),
  (12)–(15), (17)–(19), (24) and Coker's blues (b) of his Fig. 1 are checked step by step on 12, 19
  and 31 notes (`Examples.allCheck_*`), using all of rules 0–6. In minor, rule 0 as printed
  makes bar 3 a major `I` (it comes from `I⁷`).
- **The context-free core** (rules 0–2 and the realisations (32), rule 0 through its three
  four-bar lines) is a `GrammarTree` grammar, sound for the whole system (`core_subset`), with the
  basic blues in it on every finite clock (`basic_mem_core`), a parser index and a complete
  recogniser (`recognise_iff`). Computed on 12 notes (`scripts/SteedmanHarmTraceDemo.lean`): the
  core accepts (1) and (2) and rejects (8), (15), (24) and Fig. 1 (b): the substitution rules are
  what makes the jazz blues. The smallest core tree of (1) does not follow the bars (one chord
  for bars 1–2, the next two-bar chord cut to quarter notes): the surface chords carry no time,
  so the levels of the tree are not tied to the bar lines.
- Left out: ternary metres (his note 10), his variant (38) of rule 2, the plagal extension (43),
  and the enharmonic changes of (21), (22), (34), (35): on the chain of fifths `♯IV` and `♭V` are
  different places, the same chord on 12 notes only.

## HarmTrace (`MusicConjectures/Grammar/HarmTrace.lean`)

The model of de Haas, Magalhães, Wiering and Veltkamp (ISMIR 2011; tech report UU-CS-2011-023,
Specs. 1–25, pp. 7–10), printed as specifications in a grammar-like syntax, as a context-free
grammar on every note clock, major and minor: pieces as rows of tonic, dominant and
subdominant-dominant categories, scale degrees with a chord class (major, minor, dominant seventh,
diminished seventh), secondary dominants and the `ii` of a dominant (16–17), chains of fifths
(18–19), tritone substitution (20), diminished sevenths (21–22), borrowing from the parallel key
(23–24) and the Neapolitan (25). Left out: the bound on repeated Specs. 16–20, the preferences
between specifications, footnote 3's exception and the error correction.

- **Proved:** the trees of the report's Figs. 1 and 2 and of the ISMIR Fig. 2 are valid on 12, 19
  and 31 notes; the ISMIR Fig. 2 chords are a piece in C minor (`fig2_mem`); the language is
  decided (`recognise_iff`).
- **Computed** (`scripts/SteedmanHarmTraceDemo.lean`, 12 notes): the smallest trees are not the
  papers'. They read the whole of the report's Fig. 1 as one tonic `I IV I`, the last `I` prepared
  by `G⁷` (Spec. 16 on the tonic), because HarmTrace's preference for Specs. 4–11 over 16–17 is not
  part of the grammar. The figures end on a tonic but a piece may end on a dominant: the
  sequences without their last chord are accepted too; reversed, they are rejected.
- **The preference as a cost** (`MusicConjectures/Grammar/HarmTraceWeight.lean`): each rule has
  the specification it comes from (`specOf`, never `other`: `specOf_ne_other`, every note
  clock); `prefer` charges one for each use of Spec. 16 or 17 and nothing else, after the
  report's rule that these apply only where Specs. 4–11 do not (pp. 6, 9); the cheapest tree
  is certified (`cheapestHarmTrace`). **Computed** (same demo script): with a thousand per use
  of Spec. 16 or 17 and one per rule, the cheapest tree found is the figure's tree, for the
  report's Figs. 1 and 2 and the ISMIR Fig. 2, node for node. The order of the specifications
  as a tie-break is not a cost and is left out.
- **Against the experts' trees** (`scripts/TreebankHarmTrace.lean`, 12 notes, keys from the
  heads of the trees): 34 of the 150 tunes of the Jazz Harmony Treebank are pieces of the
  grammar. On those, the share of the spans found that are the experts' is 590 of 826 (71%)
  with one per rule, 588 of 826 with the uniform grammar, and 433 of 843 (51%) with the
  preference: charging the secondary dominants, which makes the cheapest tree the papers' on
  their figures, moves it away from the experts' brackets on these tunes. In the other 116
  tunes some chord lies in no stretch that the grammar reads as one category
  of the key (`JHT_GAPS=1`). The commonest, by tunes: the dominant seventh on the tonic in major
  (32), on the lowered seventh degree (29), the major seventh chord on the fourth degree not
  followed by a dominant (27), the dominant seventh on the third degree (24), the minor seventh
  on the fifth degree (22). The grammar as the report prints it has no modulation and a
  subdominant only before a dominant; HarmTrace itself gets through such chords with its
  error correction, which deletes and inserts chords.
- **With chords left out** (`MusicConjectures/Grammar/GrammarSkip.lean`, for any grammar): one
  more symbol, the skip, writes any one chord, and every symbol may take a skip on either side;
  a tree of the grammar is a tree of the new one with the same chords and cost (`valid_keep`,
  `yield_keep`, `cost_keep`). The deletions of HarmTrace's error correction become a price per
  chord skipped, and the cheapest tree is certified as before. **Computed**
  (`scripts/TreebankHarmTraceSkip.lean`, 12 notes, keys from the heads, costs not fitted): all
  150 tunes get a certified cheapest tree. With one per rule and ten per chord skipped, 421 of
  the 4049 chords are skipped (34 tunes skip none) and 2189 of the 3826 spans found are the
  experts' (57%); without the spans that only hang a skipped chord on a symbol, 2098 of 3405
  (62%). With the preference (a thousand per use of Spec. 16 or 17, one per rule) and three
  thousand per chord skipped: 441 chords skipped, 1988 of 3872 (51%), and 1898 of 3431 (55%).
  For comparison, on the same tunes Rohrmeier's 2020 grammar, extended, gets 36% with one per
  rule and 57% with fitted costs that see the rule above. The two are not the same test: a
  piece of HarmTrace is a row of categories nested to the right here, and its skipped chords
  are read by no rule. Not done: insertions.
- **Costs fitted from the experts' trees** (`scripts/jht_harmtrace_fit.js`, on the rules printed
  by `scripts/HarmTraceDump.lean`; a test bench, **not certified**; with one per rule it gives
  2187 of 3826, the certified run 2189). Only 24 of the 150 experts' trees are trees of the
  grammar with skips, so a training tune gives the tree that is cheapest with a price per span
  that is not the experts'; with a high price those trees have 88% of their spans right, which
  bounds what any costs could reach here. Five folds (tune number mod 5); the price of a wrong
  span and the extra price of a skip are chosen inside the training tunes.

  | Costs | Spans right | Folds |
  |---|---|---|
  | one per rule, ten per skip (not fitted) | 57.2% | 63.4 57.8 55.1 56.2 53.7 |
  | by specification | 57.2% | 63.6 57.1 55.5 55.8 54.5 |
  | by specification, per kind of symbol | 55.6% | 59.1 59.5 52.5 54.0 53.3 |
  | by specification, per symbol | 56.7% | 59.9 58.8 53.9 55.6 55.5 |
  | by specification and place | 58.5% | 64.1 59.2 56.6 56.3 56.6 |
  | the same, per kind of symbol | 59.2% | 65.5 60.2 57.8 57.2 55.8 |
  | the same, per symbol | 60.0% | 65.2 61.7 57.8 59.3 56.1 |

  The place of a symbol is whether it is the only, left, middle or right child of the rule above,
  and whether that rule only hangs a skipped chord. Without the place, fitting gains nothing;
  with it, about three points, in every fold. The best model was picked from six after seeing
  these folds. For scale: the tree nested to the right has 16.2% of its spans right, the one
  nested to the left 13.9%; Rohrmeier's extended grammar with fitted costs of the same sort,
  57.3% on the same bench measure.

## Costs that see the rhythm

`scripts/jht_rhythm.js`, with the metrical strength of each chord from `scripts/jht_metre.py`; a
test bench, **not certified** (the certified run is below). The strength of a chord is 0 off the first beat of a bar, 1 on it, and one
more for each time 2 divides the number of bars before it, 5 at most. Where a span is split in two,
the chord that starts the second part is compared with the strongest chord the span could be split
at; the cost is `-log₂` of how often the experts split at such a chord when they could. Over the
experts' spans of three chords or more (139 tunes whose chords line up at once), a chord as strong
as the strongest is the split 1008 times of 2239 (45%), one degree weaker 495 of 2617 (19%), then
10%, 6%, 3% and 2%.

Five folds (tune number mod 5); the way to describe the split, the weight of the rhythm and the
price of a skip are chosen inside the training tunes.

| Grammar | without rhythm | with rhythm | Folds with rhythm |
|---|---|---|---|
| none: any two neighbours join | 16.2% | 52.8% | 52.7 55.1 54.3 52.1 49.4 |
| Rohrmeier 2020, extended | 56.3% | 70.8% | 70.9 75.1 67.2 74.0 66.5 |
| HarmTrace, with skips | 60.2% | 61.6% | 66.5 60.7 61.2 62.1 57.7 |

- **Rhythm and harmony add up in Rohrmeier's grammar**: 2736 of 3867 spans, against 2178 without
  the rhythm; each fold gains between 12 and 19 points. One tune of the 150 is not read.
- **The rhythm alone**, blind to the chords, does nearly as well as the harmony alone.
- HarmTrace gains little (2388 of 3876 against 2328 of 3870). Its trees cannot follow the bars
  freely: a piece is a row of categories nested to the right. We did not test that this is the
  reason.
- Without the rhythm, 56.3% here and 57.3% in `scripts/jht_explore.py` for the same kind of model:
  that bench also backs off from rare contexts.
- **Limits.** Bars are counted from the start of the tune, so a section of an odd length shifts the
  strengths after it. In four tunes some leaves are not the treebank's first chords, and seven
  chords there get the strength 0. The experts saw the rhythm, or not, as they drew the trees;
  the figures say that their trees follow it, not why.

**Certified.** `Grammar/GrammarCut.lean` lets a step over a span also pay a free number at each
place where it cuts the span; `bestCut_optimal`: the tree returned is a cheapest one, rules and cuts
together. `Grammar/RohrmeierCut.lean` joins this to the costs that see the rule above
(`cheapestCut`). The theorem holds for any such numbers, so another reading of the rhythm needs no
new proof. Measured by `scripts/TreebankRhythm.lean` (extended grammar, keys from the heads, five
folds, each tree certified): **2720 of 3867 spans right, 70.3%** (by fold 70.0 71.7 70.2 72.1 67.4),
against 2198 of 3867, 56.8%, for the certified run without the rhythm; 149 of 150 tunes parsed. The
description of the cut and the weight of the rhythm were, for each fold, those the test bench had
chosen inside the training tunes (`start` 1, `gap` 1, `start` 2, `start` 1, `start` 0.5); they were
not chosen again with the certified parser. A tune of 12 chords takes about 25 seconds, one of 38
about four minutes.

## What the 2020 grammar lacks for the experts' trees (`MusicConjectures/Grammar/RohrmeierExtension.lean`)

`scripts/TreebankGaps.lean` fills the chart restricted to the experts' brackets and lists, for each
tune that does not fit, the smallest spans no symbol derives; `scripts/jht_gaps.py` names the step
at each (the heads of its two parts, by interval and chord form). Of the 44 tunes outside the
grammar, 37 fail at 60 such steps and 7 only at the top.

- **About twenty steps are the blues lexicon**: `IV⁷ → I` and `I⁷`, the subdominant and the tonic
  written as dominant sevenths. Rohrmeier allows this for the blues in prose (2020, §5.5, p. 42)
  without a numbered rule, so `RohrmeierGrammar.rhs` lacked it: an omission of our reading.
- **About twenty-five are diminished chords bracketed otherwise than his rules (8), (10), (11)
  do.** His rules put a diminished chord before the chord it prepares. The experts often bracket a
  passing diminished chord with the chord before it, headed by that chord (`X ♯X°`) or by the
  diminished chord (`iii ♭iii°`, `IV ♯IV°`, `I ♭iii°`). The strings are in his language; the
  trees are not.
- **Four tunes are headed by a chord that is not the tonic of their key field.** This is how the
  data is read, not a rule: `jht_convert.py --key-from-head` takes the key from the head of the
  experts' tree.

`RohrmeierExtension.rhsExt g e` adds, by switch: `blues` (his, from the prose); `dimAfter`, `X → X °`
with the diminished chord a half step above; `dimHead`, `° → Y °` with `Y` a half step away;
`dimCommon`, `° → Y °` with `Y` a minor third or a tritone away. **The three diminished rules are
ours.** Every tree of the 2020 grammar is a tree of the extension (`valid_rhsExt`). Tunes with a
tree having exactly the experts' brackets (`scripts/TreebankExt.lean`), and span precision with
certified cheapest trees, five folds as above, keys from the heads:

| | 2020 grammar | all four switches |
|---|---|---|
| fit the experts' brackets | 110 of 150 | 147 of 150 |
| in the language | 144 | 149 |
| one per rule | 38.1% | 36.4% |
| uniform grammar | 38.6% | 37.3% |
| schema costs | 46.3% | 47.4% |
| schema costs per class | 47.4% | 45.1% |

(Switch by switch: `blues` 127, `dimAfter` 121, `dimHead` 123, both diminished 125, those three 145.
With the key field as key: 106 for the 2020 grammar and 141 for the first three switches.) The
three tunes left: two sus chords a half step apart; a half-diminished chord on the fifth going to
the tonic; a dominant seventh going down a minor third to a half-diminished chord. No rule was
added for these.

**What this shows and does not.** The added rules were chosen after looking at these 150 analyses,
so 147 says they suffice here, not that they would on other tunes; only the costs are
cross-validated. And coverage is not accuracy: with almost every expert tree now in the grammar,
the cheapest tree is no closer to it. The rule set is not what limits the 47%; the ranking is. For
scale, on the same treebank a supervised neural parser reaches 63% of the spans (F. Foscarin, D.
Harasim and G. Widmer, "Predicting music hierarchies with a graph-based neural decoder",
arXiv:2306.16955, 2023) and a grammar induced with no rules and no trees 49% F1 on trees without
repeated chords (R. Cartuyvels, J. Koslovsky and M.-F. Moens, "The potential of unsupervised
induction of harmonic syntax for jazz", *TISMIR* 8(1), 2025, pp. 165–178, Table 3); the measures
differ from ours.


## Costs that depend on the rule above (`GrammarContext.lean`, `RohrmeierContext.lean`)

A cost per rule cannot tell two trees that use the same rules the same number of times: whether a
repeated chord groups to the left or to the right, or whether a preparation hangs on the head of a
prolongation or under another preparation. So the cost of a step is made to depend also on the
**context** of the symbol expanded: the top of the tree, or its place in the rule above (left
part, right part, only symbol of a substitution) together with whether that rule is a
prolongation; seven contexts. This is parent annotation (M. Johnson, "PCFG models of linguistic
tree representations", *Computational Linguistics* 24(4), 1998, pp. 613–632) written for costs.

- **Proved, any grammar** (`GrammarContext.lean`): such costs are the costs of the grammar on
  pairs (symbol, context), whose trees are the trees of the grammar with the contexts written in
  (`lift`, `erase`, `lift_erase`, `valid_lift`, `valid_erase`, `cost_lift`); a cheapest tree of
  that grammar, contexts erased, is a cheapest tree under the context-dependent costs
  (`ccost_erase_le`). The chart and the certificate apply unchanged.
- **Proved, 2020 grammar and its extension** (`RohrmeierContext.cheapestContext`): the tree
  `bestCertified` returns, contexts erased, is a tree of the grammar for the chords and no tree
  of the grammar has a smaller context-dependent cost.
- **Measured** (`scripts/TreebankContext.lean`; extended grammar, keys from the heads, five folds,
  each tree certified): the cost of a step fitted by (rule kind, class of symbol) within each
  context, smoothed towards the share over all contexts. **2198 of 3867 spans right, 56.8%**,
  against 47.4% for schema costs and 45.1% for schema costs per class without contexts; 149 of
  150 tunes parsed.
- **How the context was chosen** (`scripts/jht_explore.py`, a quick test bench reading the rules
  from `scripts/GrammarDump.lean`; not certified; it gives 48.0% where the certified run gives
  47.4%, ties being broken differently): rule kind alone 48.0%; with class 44.2%; rule kind by
  position 47.6%, by kind of the rule above 46.9%, by both 51.7%, by position and prolongation
  above 51.9%; rule kind and class by position 47.3%, by position and kind of the rule above
  56.5%, **by position and prolongation above 57.3%**. The class of the symbol hurts alone and
  helps most once the context is known. Changing the smoothing (1, 5 or 20 steps' worth) or
  choosing the training trees again under the fitted costs changes nothing of note.

- **The choice redone inside each fold** (test bench): for each fold, the context is chosen among
  the ten by five-fold scoring within the other four folds, then scored on the fold left out.
  Every fold chooses the same context, so the figure is unchanged (57.3% on the test bench).
- **Without our added rules** (test bench, the 2020 grammar as numbered, 110 tunes to fit costs
  on): 47.5% for rule kind alone, 56.7% with class, position and prolongation above. The gain is
  the context's, not the extension's.
- **Two rules above** (test bench `scripts/jht_explore_states.py`; three variants fixed before
  any was run, against 57.3% there): the rule above in four kinds (prolongation, fifth, applied
  dominant, other) instead of two, 57.4%; position and prolongation for the rule above and for
  the rule above that, 58.5%; four kinds above and position and prolongation above that, 58.8%.
  A gain of a point or so, of the size of the differences between folds, for 85 and 169 contexts
  instead of 7. Not run certified: with 85 contexts the certified run would take days. Deeper
  context of this kind is not where the next ten points are.

**What this shows and does not.** Costs and choice of context are both cross-validated, but the
ten contexts tried were thought of while looking at these 150 tunes; only other tunes can test
that. It is still
the grammar's rules with nothing learned but a table of counts; the supervised neural parser
quoted above reaches 63% of the spans, on a measure that differs from ours.

## Still to do

- Costs for the 2011 grammar that make his figures the cheapest trees: per-symbol schema costs, or
  a prior that charges the scale-degree shortcuts (18) more than the functional regions; a corpus
  of 2011-style trees to fit them.

- The other direction: does every 2020 piece have a 2011 tree (tritone substitution, backdoor,
  diminished preparations)? The recogniser accepts almost anything for 2011, so a separating
  sequence, if any, needs a proof like `last_chord` for the 2011 grammar.
- Whether Rohrmeier means rules 14–16 to be iterated: iterated, they make every tonic reachable on
  19 notes (`halfCadence_nineteen`) and, the minor third generating that note clock too, on 31;
  on 12 they reach four tonics.
  What the literature says: D. Harasim, *The learnability of the grammar of jazz* (PhD thesis,
  EPFL, 2020, thesis 10404) composes modulations in his analyses (pp. 19–20) and builds his
  parsing framework to allow unary rules applied in a loop, naming modulation as the example
  (§6.3, pp. 84–85). So loops of reinterpretation are accepted by design in that line of work, and
  nothing there restricts rules 14–16; on our reading, ranking by cost is what keeps them in check. A
  critique of the 2011 grammar from another side: S. Mukherji, "Rules and representations in a
  generative syntax of tonal harmony", *Perspectives of New Music* 62(1), 2024, pp. 157–202
  (doi:10.1353/pnm.2024.a966473), who argues that the functional level makes the phrase-level
  rules partly redundant and that coding the half cadence by its own rule (6) shuts out other
  analyses of it (p. 178). The half cadence is exactly what separates the two languages here
  (`halfCadence_separates`).
- The three treebank analyses outside the extended grammar; and whether the added rules hold on
  analyses not used to choose them.
- Past 57%: costs on larger combinations of rules (as the learned patterns of Z. Ren, M. Bowers,
  X. Guan and M. Rohrmeier, "Library learning with e-graphs on jazz harmony", arXiv:2605.04622,
  2026); a choice of context made on tunes other than those it is scored on; the same contexts
  for the 2011 grammar.
- Granroth-Wilding and Steedman's categorial grammar in the same frame (Steedman 1984 and
  HarmTrace are done).
- HarmTrace's bound on Specs. 16–20; insertions in its error correction (deletions are done);
  that a tree with skips, its skips taken out, is a tree of the grammar for the chords kept.
- Steedman's 1984 *language* is context-free, for a reason that says little
  (`Grammar/Steedman1984Finite.lean`): rules 1 and 2 halve a chord's time down to the beat and no
  rule adds a chord otherwise, so a sequence has at most 48 chords
  (`length_le_of_mem_language`); on a finite note clock the sequences are finitely many
  (`finite_language`) and a finite language is context-free (`isContextFree_language`). So the
  context-sensitive look of rules 3 to 6 costs nothing in generative power, as Steedman later
  says (M. Steedman, "The blues and the abstract truth: music and mental models", draft of 5
  November 1999, pp. 3 and 11; announced there for A. Garnham and J. Oakhill (eds.), *Mental
  Models in Cognitive Science*, Erlbaum). The draft does not write the equivalent context-free
  rules it speaks of: it turns to a categorial grammar, which it calls unfinished. Still to do: a
  context-free grammar of reasonable size for the same sequences (rules 3 to 6 rewrite a chord
  from the chords next to it, which a finite-state pass over the core's sequences can do), and
  whether it can keep his trees.
  A first measure of that size (`scripts/steedman84_count.js`, a test bench, 12 notes, C major,
  chords of two bars or one bar, before the realisations): with at most 6, 7, 8, 9 chords the
  rules give 288, 8587, 154861 and 1845383 sequences, and the smallest deterministic automaton
  that recognises them has 13, 49, 143 and 298 states over 18, 34, 47 and 53 chords. The
  sequences multiply by about twelve for each chord added, the automaton grows by a hundred or
  two states: the language has a short regular description, which nobody has written by hand
  yet. Ten chords and more were not listed: nine already take 4.6 million forms.
- Steedman 1984 with timed chords (bar lines in the input), and the rest of Coker's corpus (his
  Fig. 1), including the derivations that need enharmonic changes.
- How the pile's single reading sits among the grammar's trees.

## Sources

- M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  *Music Theory and Analysis* 7(1) (2020): §3.1, rules (1) p. 16, (4) p. 17, (5)–(9) p. 18,
  (10)–(13) p. 19.
- M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011):
  pp. 49–50, Markov models against context-free dependencies.
- D. Harasim, M. Rohrmeier, T. J. O'Donnell, "A generalized parsing framework for generative
  models of harmonic syntax", ISMIR 2018: abstract context-free grammars, Def. 1.
- M. J. Steedman, "A generative grammar for jazz chord sequences", *Music Perception* 2(1)
  (1984) 52–77: rules (31) p. 68, (32) p. 69, examples pp. 60–66, Fig. 1 p. 54.
- W. B. de Haas, J. P. Magalhães, F. Wiering, R. C. Veltkamp, "HarmTrace: automatic functional
  harmonic analysis", tech report UU-CS-2011-023 (2011), Specs. 1–25 pp. 7–10; and their ISMIR
  2011 paper, Fig. 2 p. 69.

## Progressions and loops (`MusicConjectures/Harmony/Progression.lean`)

The sketchpads of the page, in Lean. Chords are roots on the note clock with a quality; keys
have five modes (major, minor, Mixolydian, Dorian, Lydian). `dep pop k y x` names the rule by
which `y` waits for `x`; `pop` adds the cadential approaches of pop (plagal, ♭VII → I,
♭VI → ♭VII, II → IV, ♭VII → IV; Open Music Theory pp. 605, 626–631). `pileOf` is the greedy
pushdown reading; `Closes` and `leftOpen` describe endings; a loop is read cyclically
(`cyclicPairs`), and `homeScore` is our heuristic for the home a loop points to.

Proved: the rules and the pile commute with transposition, on every note clock
(`ProgressionClock.dep_transpose`, `ProgressionClock.pileOf_transpose`); the endings of the page
on every note clock whose generator goes round in at least 4 moves
(`ProgressionClock.endingsByOrder`); the loop scores by evaluation.

`GreedySound` and `GreedyComplete` (the pile against the head-final grammar `Derives`) are
proved in `MusicConjectures/Grammar/GreedyParse.lean`, for any relation of waiting: the pile closes on a
progression exactly when the tonic derives it. `ResolutionsRotationInvariant` is proved in
`MusicConjectures/Harmony/LoopRotation.lean`. The grammar is ambiguous (`MusicConjectures/Grammar/Ambiguity.lean`):
I–IV–V–I has two derivations, I–V–I–V–I three; the pile builds one of them. Jazz on the chain
(`MusicConjectures/Harmony/JazzClock.lean`): guide tones as identities between places on every clock,
Coltrane's cycle closing in three moves exactly when the generator's order divides 12, Levine's
pentatonic shortcut, and the neutral third of 31 notes between ♭3 and 3. On jazz and blues forms the
pile (with the pop rules) closes rhythm changes and its bridge, but leaves chords waiting in the
jazz blues (the passing ♯iv°⁷), the bird blues (the chromatic ii–V chain) and Coltrane's changes
(key centres by thirds), the same on 12, 19 and 31 notes: three moves the rules do not cover. The
avoid notes of each mode are places (11 in major and Mixolydian, ♭9 and ♭13 in Phrygian, ♭13 in
minor), so the same on every clock; inside a mode the half step never splits, since no two places
of a 7-place window are 7 apart. Levine's nine upper structures over V⁷ are exactly the triads of his three
scales holding an altered tension; on 19 and 31 notes, with his spellings, only II is left.
Gollin's three-note flip (`MusicConjectures/Harmony/GollinClock.lean`): the half-diminished seventh on the
major third of a dominant seventh shares three of its notes on every clock (a major third and a
minor seventh make two fifths), and it is the only such neighbour on 12, 19, 24, 31 and 53 notes.
Three jazz moves added to the rules (`MusicConjectures/Harmony/JazzRules.lean`): passing ♯iv°⁷ → I,
a dominant waiting for the dominant a half step below, and major seventh chords a major third
apart. With them the jazz blues and the bird blues close on 12, 19 and 31 notes; Coltrane's
changes close on 12 notes only, because A♭ → E is a diminished fourth on the chain.
Half a fifth (`MusicConjectures/Microtonal/NeutralThird.lean`): a neutral third `h` with `2h = g` has the
order of the fifth or twice it; when twice, the fifths are the even places of its chain. On 24
notes that is the case (7 steps, order 24): two 12-note chains of fifths, which is why the
24-note results equal the 12-note ones. On 31 notes the neutral third (9 steps) has the order of
the fifth. Quarter-tone neighbours of C major and C neutral are listed: P splits in two through
the neutral triad. Not done here: which intervals generate all 24 steps (Mathlib's
`ZMod.addOrderOf_coe`), and the neutral-triad PLR facts of Flynn and Rovi (arXiv:2506.17778,
Lemma 4.5, Lemma 5.6, Thms 5.7–5.8), which are known results for `KnownResults/`.
Lerdahl's regional distance (`MusicConjectures/Harmony/LerdahlRegions.lean`), as shortest sums of pivot
steps (1988, pp. 331–336): on 12 notes it gives 23 of the 24 values of his Fig. 22a, and 28
rather than the printed 30 for ♯IV (through ♯iv). On 19 and 31 notes the enharmonic regions
split, matching his two readings of one region on p. 335: ♯i 23 and ♭ii 30.
The metre-weighted homes hold on every clock (`MusicConjectures/Metre/MetreByOrder.lean`,
`metreHomes_of_order`): for any generator going round in at least 8 moves, the six loops find
the same homes as on 12 notes. The proof carries every score along the injective map from the
clock of the generator's order, bounds the keys with no chord on their tonic, reads every order
from 61 on like 61, and computes orders 8 to 60.
The 25 form examples (bass, sections, phrase endings, loop readings) hold on every clock too,
for any generator going round in at least 9 moves (`MusicConjectures/Metre/FormByOrder.lean`,
`form_of_order`). Here every function is read through an additive map from a small clock that
keeps all the tests between nearby places; keys whose scale holds no chord root score at most 2
and lose. The small clocks are the clocks of 9 to 45 notes (the chain of the generator), and the
integers when the generator takes 46 moves or more.

Modes (`MusicConjectures/Harmony/Modes.lean`): the six modes as rotations of the major scale, their
colour notes, their triads, and their characteristic cadences closing the pile. Metre
(`MusicConjectures/Metre/Metre.lean`): beat weights on a pulse cycle of 2ⁿ beats (periodic, the start
strongest, 2^(n−j) beats above weight j on 16 beats), chord onsets, arrival on a downbeat, a
harmonic rhythm that speeds up. The home score was corrected on a real ii–V–I loop (only
dominant-type cadences count as strong; a modal home pays a charge); it still misses the
Mixolydian loops (`homeScore_mixolydian_miss`).

Bass (`MusicConjectures/Harmony/Bass.lean`): slash chords, the cadential six-four read with its
dominant, reading over a pedal, the weight of a tonic by inversion (fragile tonics). Colour
(`MusicConjectures/Harmony/Colour.lean`): sus chords prolong their root, added sixth and ninth end as the
tonic, the 12-bar blues closes with the blues V → IV and not without it.

Modulation (`MusicConjectures/Harmony/Modulation.lean`): pivot chords as the triads two keys share
(7 with itself and the relative key, 4 a fifth away, 2 two fifths away, none further), a piece
read section by section in its own keys, and an emergent tonic (a verse loop pointing to the
relative minor, a chorus closing in the major). Form (`MusicConjectures/Metre/Form.lean`): songs as
loop and phrase sections with durations; `timedHomeScore` weighs the tonic chord by how long it
lasts and whether it starts the cycle, which fixes the subtonic shuttle and the double plagal
(C Mixolydian, not F major) while the ii–V–I loop stays in C major. The hopscotch loop
(IV–V–vi–I) is still read in F: open.

Loops (`MusicConjectures/Harmony/Loops.lean`): three readings of a loop side by side. Where it rests
(Hearsight's loop shape, after the chord-loop model of the 12tone video channel, which is not a
reference of music theory: strong and weak are meant in its sense only); which steps settle (the
rules here: every settling step except a prolongation and the pop II → IV is a strong root move,
`settles_strong`, not conversely); and where home is (Hearsight's home rule, measured on the
McGill Billboard labels: opens the section, then lasts longest, then V → I and IV → I arrivals).
On those labels, counting only dominant arrivals finds 56 % of homes alone against 68 % for
V → I and IV → I alike: better between I and V, much worse between I and IV. Inside the ordered
test the arrival cue moves the result by about one point. The position cue gets the double
plagal wrong (B♭, where Open Music Theory hears C Mixolydian).

Metre-weighted home and phrase endings (`MusicConjectures/Metre/Form.lean`): the metric mass of a
tonic (the metrical weights of the beats on which it sounds) decides first, the chords choose
the mode. On the McGill Billboard labels the mass alone finds 77–78 % of homes against 71–74 %
for duration alone (Hearsight's cue data). It reads the subtonic shuttle and the double plagal
in C Mixolydian and vi–IV–I–V in A minor; it misses a home never played or played last in a loop
that opens elsewhere. Phrase endings: authentic, plagal, half, deceptive, with the pile closing
on the first two and leaving the dominant waiting on the last two; the period (half cadence,
then a closing authentic cadence).

Bridges to the libraries (2026-12-10). `MusicConjectures/Grammar/SyntaxDCFL.lean`: the progressions that
close in a key form a deterministic context-free language (the pile is the stack of a PaperLib
deterministic pushdown automaton), hence context-free. `MusicConjectures/Harmony/Pivots.lean`: keys are
windows along the chain of a generator; two windows `t` places apart share `d - w - t`
placements of a chord of width `w`, which gives 7, 4, 2, 0 shared triads on 12, 19 and 31
notes alike. `MusicConjectures/Metre/Metre.lean`: the metrical weight is the 2-adic valuation, and
`weightIn` gives any metre (the waltz). The scale side on any clock was already here
(`KnownResults/Combinatorics/MaximallyEven/`, `KnownResultsPaperLib/.../ChristoffelScales.lean`)
and in Hearsight (`MusicSpec/ModeChain.lean`).

Any note clock (2026-12-10). `MusicConjectures/Harmony/Pile.lean`: the pile, on any finite set of chords
and any relation of waiting, is a deterministic pushdown reading, so its closing progressions form
a deterministic context-free language; `SyntaxDCFL.lean` is now its 12-note case.
`MusicConjectures/Harmony/ProgressionClock.lean`: the rules written on the chain of a generator (V → I is
"the root falls one generator"), equal to `Progression.lean`'s on 12 notes with the fifth of 7
(`depRel_twelve`, `pileOf_twelve`); the endings close and stay open the same way on 19 and 31
notes. Evaluated on every clock up to 39 notes, they hold exactly when the generator has additive
order at least 4 (`EndingsByOrder`, proved in `MusicConjectures/Harmony/EndingsByOrder.lean`: past order 30 no difference the rules compare is a multiple of the order, below it each order is computed): the model reads the chain, not the tuning.
`MusicConjectures/Harmony/HarmonyClock.lean`: the home score (equal to the old one on 12 notes), the strong
move of the loop shapes (places ±1, ±2, ±5 of the chain; every settling step other than a
prolongation and the pop II → IV is strong on every clock and for every generator), and the
metre-weighted home, which finds the same homes on 19 and 31 notes as on 12; the blues, sus and
colour chords and the modal cadences close alike. `MusicConjectures/Metre/FormClock.lean`: the rest
(triads of a mode read on the chain without any tuning, the colour notes as one degree moved by 7
places, slash chords and pedals, pivots and sections, cadence types and the period, `restsOn` and
the ordered home test); every example of those files holds on 12, 19 and 31 notes. Only the
12-note examples and the scripts' measurements stay on 12. `MusicConjectures/Harmony/LerdahlClock.lean`: Lerdahl's chord
distance `i + j + k` (Music Perception 1988) written on the chain; it gives his Fig. 10 and
Fig. 16 values on 12 notes and the same values on 19, 31 and 53 notes. `MusicConjectures/Harmony/ClockByOrder.lean`: on every clock, the
colour chords and modal cadences behave as on 12 notes exactly when the generator has order at
least 3, and Lerdahl's values come out exactly when the order is at least 11. On 24 notes (quarter tones)
the fifth of 14 steps has order 12: its chain is a copy of 12 notes that never reaches the
quarter tones, and the endings, colour chords, Lerdahl's values and metre homes are those of 12
(`twentyFour`; the metre homes by `metreHomes_of_order`, the order being 12). `MusicConjectures/Harmony/LerdahlMore.lean`:
sevenths and borrowed chords (iv in major, the Neapolitan) in Lerdahl's distance, his Fig. 16i, l,
m on 12 notes and the same on 19, 31 and 53. Not yet: his regional space (pp. 331–333).

The metrical grid as nested cyclic groups (`MusicConjectures/Metre/MetreGrid.lean`). A metre is its
list of groupings, innermost first (`[2, 2, 2, 2]` for four bars of 4/4, `[3, 2]` for a bar of
6/8 in eighths); its levels are the subgroups of multiples in the pulse cycle `ZMod N`, nested
and equally spaced (`level_antitone`, `card_level`), the beat in its bar a quotient
(`ker_castHom`). The strength of a beat (Lerdahl and Jackendoff's column of dots, less one) is
computed mixed-radix and equals the group picture (`le_strength_iff`, `le_strength_iff_mem`);
it is kept by shifts of whole bars and of the cycle (`strength_add_of_dvd`,
`strength_add_period`), and a bar inside a phrase is the product of the two grids
(`strength_append`). Uneven bars (5/4 as 3+2, 7/4 as 2+2+3 or 4+3) mark each group start
(`barStrength`). Hearsight's `Heard.strength` is this strength read from the bar line up
(`hearsight_strength`), so its thresholds 1, 2, 3 are the bar, two-bar and four-bar levels. The
arrival test of Hearsight's key path (the tonic triad after V, IV, iv or ♭VII, on a level at
least `j`) does not depend on pitch (`arrivals_transpose`) nor on which chord of the loop is
written first (`arrivalsFrom_rotate`); with the threshold at the two-bar
level it misses the cadence on the downbeat of bar 4 in vi–IV–V–I (`cadence_bar_four`; GTTM
pp. 31–32, figure 2.19), and in vi–IV–I–V it finds an arrival for both C major and A minor
(`arrival_not_mass`).

Next directions, for Lean here and for Hearsight's sketchpads: metre and harmonic rhythm; the
bass and inversions (fragile tonics, pedal points); modes beyond major and minor; modulation and
emergent tonics; colour chords that ask for no resolution (blues sevenths, sus, add9, borrowed
chords); phrase form (loop sections and goal-directed phrases in one song); rule probabilities
from a corpus.

Out of scope: the melody. The tools do not choose or harmonize melodies. They show which notes
and chords could work (candidate next chords, the notes of the key or mode on the Tonnetz), and
the player decides by playing.
