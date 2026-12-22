# Tau Ceti roadmap 3456: maximally even sets and well-formed scales (closed, then reopened)

The Tau Ceti roadmap pull request https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456
(*MaximallyEvenSetsAndWellFormedScales*, by Brett Koonce, branch
`maximally-even-sets-well-formed-scales` of brettkoonce/TauCetiRoadmap, last head `f330626`) was
closed unmerged by its author as outside Tau Ceti's scope, with the branch kept, then reopened by
the author, its scope left to the other maintainers. The author wrote that we may use its code
and text as we like, and that this copy and its credit are fine as they are (`notes/upstream.md`). Its
`Suggested.lean` is copied in this folder under its Apache-2.0 licence, not built here: it holds the
target statements (with `sorry`) and the one proof, 4.2. Its README is not copied; below, in our
words, are its targets, how it planned to prove them, and where we stand. Numbers are the
roadmap's.

Conventions there: `A : Finset (ZMod c)`, `d = |A|`, `g = gcd(c, d)`, `d = g d′`, `c = g c′`;
`noteSeq A` lists `A` upwards from its smallest residue and continues it by `+ c` every `d` terms;
the step word is its sequence of differences; `jSet c d m = {⌊(ck + m)/d⌋ mod c}`.

Sources it names (pages where it gives them, otherwise theorem numbers only; to check before
citing in Lean):

- E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210v1
  (2006): Def. 2, Prop. 1, Thms 6 to 12, Lemmas 1 to 3, Prop. 2, Remarks 2 and 3.
- E. D. Demaine et al., *The distance geometry of music*, Comput. Geom. 42 (2009),
  arXiv:0705.4085: §4, Thms 4.1, 4.5.
- N. Bushaw, B. Cody, L. Freeman, T. Whitaker, *The music and mathematics of maximal evenness in
  graphs*, arXiv:2407.18768v2: Def. 1 and the paragraph after Thm 1.
- J.-P. Borel, C. Reutenauer, *On Christoffel classes*, RAIRO Theor. Inform. Appl. 40 (2006)
  15–27: §2, Thms 4.1, 5.1, Cor. 5.1.
- P. Alessandri, V. Berthé, *Three distance theorems and combinatorics on words*, Enseign. Math.
  44 (1998) 103–132: §3, pp. 11–12.
- E. Clader, V. Jelmyer, *The two-step property and the mathematics of musical scale size*,
  arXiv:2512.09956v2: Thm 1, Remark 2.
- Clough–Douthett (J. Music Theory 35, 1991), Clough–Myerson (J. Music Theory 29, 1985),
  Carey–Clampitt (Music Theory Spectrum 11, 1989), cited through the texts above.

## Targets, routes, and where we stand

| # | Target (our summary) | Planned route (our summary) | Here |
|---|---|---|---|
| 1.2 | `A` is maximally even iff `A = jSet c d m` | (⇐) the floors `⌊(ck+m)/d⌋` are strictly increasing and gain `c` every `d` steps, so every span is a difference of floors of reals differing by `ℓc/d`. (⇒) the defect `d bᵢ − c i` lies in a window of width less than `d`; take `m` its maximum | proved: `MaximallyEven.isMaximallyEven_iff_exists_jFun` (on `ℤ → ℤ`); `Finset` form in the maintainer's fork |
| 1.3 | two maximally even sets of one size are rotations; there are `c / g` of size `d` | `jSet c d m` only changes at multiples of `g` in `m`; with Bézout `g = xc + yd`, a shift of `m` by `g` is a rotation by `y`. Count: orbit of `jSet c d 0` under rotation, stabiliser of order `g` (rotation by `c/g` fixes it; the stabiliser divides both `c` and `d`) | proved: `exists_transpose`, `ncard_range_maximallyEven` |
| 2.1 | maximally even ⇔ step word balanced ⇔ step word lower mechanical of slope `c/d` | (1 ⇒ 3) by 1.2 the notes are `⌊(ci + M)/d⌋`; (3 ⇒ 2) sums of a factor telescope to a floor difference; (2 ⇒ 1) averaging the spans of one length over a period gives `ℓc`, so balanced spans sit at `⌊ℓc/d⌋`, `⌈ℓc/d⌉` | proved: `isMaximallyEven_iff_exists_mechanical` (`Mechanical.lean`) |
| 2.2 | the same three-way equivalence for the 0/1 indicator word, slope `d/c` | (1 ⇒ 3) count the multiples of `c` in a window of `d`; (2 ⇒ 1) windows contain `⌊sd/c⌋` or `⌈sd/c⌉` points, which pins each span within 1 of `ℓc/d` | proved: `isMaximallyEven_tfae` (`IndicatorWord.lean`; balanced ⇒ maximally even needs neither periodicity nor `d ≤ c`) |
| 2.3 | the complement of a maximally even set is maximally even; for `1 ≤ d`, `2d ≤ c`, there are `(c − 2d)/g + 1` maximally even sets of size `c − d` containing `A` (Amiot Prop. 2 for `g = 1`) | complement: the indicator word of `Aᶜ` is `1 −` that of `A`, balance kept, then 2.2. Supersets: their complements are the rotations `A + r` disjoint from `A`; `A + r` meets `A` iff `r ∈ A − A`, which has `2d − g` elements (spans of lengths `< d`, two values unless `d′ ∣ ℓ`, all distinct as `c ≥ 2d`); divide by the stabiliser `g` | proved: `IsMaximallyEven.compl`, `range_jFun_compl` (`Complement.lean`); `ncard_maximallyEven_superset` (`Supersets.lean`), by another route: reduce to coprime, then the translates `a + u` disjoint from `a` are those with `d′ ≤ d′u mod c′ ≤ c′ − d′` |
| 2.4 | for nonempty maximally even `A`, the step word has `min(n + 1, d′)` factors of length `n` (cardinality equals variety) | through 2.1 the word is mechanical of slope `c/d`; its factors of length `n` are read at the `n + 1` points `{−jα}`, `min(n + 1, d′)` distinct ones, and distinct points give distinct factors | proved: `IsMaximallyEven.ncard_range_stepRun` (`Variety.lean`), by an integer route: reduce to coprime `c, d`, then count the break points of the run as the offset grows |
| 2.5 | for coprime `p`, `q ≥ 1`, the first `q` letters of the mechanical word of slope `p/q` form a Lyndon word | rotations are the same word at other intercepts `{iα}`; the word grows with the intercept, strictly as no rotation fixes a coprime word | proved: `ChristoffelScales.isLyndon_lowerMechanical`, `ChristoffelScales.isLyndon_modeSteps_jFun_zero` (`KnownResultsPaperLib/Combinatorics/MaximallyEven/LyndonStepWord.lean`, on PaperLib `List.isLyndon_lowerChristoffel`) |
| 3.1 | maximally even iff `A` is the preimage under `x ↦ d x` of `d′` consecutive multiples of `g` (`g = 1`: generated by `d⁻¹`, the fifth for the diatonic) | for `A = jSet c d m`, `d ⌊(ck + m)/d⌋ ≡ m − ((ck + m) mod d)`, and `ck mod d` runs over the multiples of `g` below `d`, each `g` times | proved for every `g`: `isMaximallyEven_iff_preimage` (`Preimage.lean`); `g = 1` also as a stack, `IsMaximallyEven.isGeneratedBy` |
| 3.2 | maximally even iff `‖𝓕 1_A (d)‖` is largest among sets of size `d` | write `𝓕 1_B (d)` as a sum over `gℤ/cℤ` with weights at most `g`; a fractional knapsack bound shows consecutive points are best; equality only for them | proved: `MaximallyEven.isMaximallyEven_iff_forall_norm_dft_le` (`Fourier.lean`) |
| 4.2 | for irrational `α` and every `N`, the gaps of `{0, α, …, (N−1)α} mod 1` take exactly two values iff `qₖ < N ≤ qₖ₊₁` and `N ≡ qₖ₋₁ mod qₖ` (Alessandri–Berthé §3 p. 12; Clader–Jelmyer Thm 1) | proved in `Suggested.lean` from Tau Ceti's three-gap theorem: two lengths exactly when the two return indices add to `N`, then the convergent denominators | built here: `KnownResults/Combinatorics/MaximallyEven/TwoGap.lean` (`MaximallyEven.card_toFinset_gaps_eq_two_iff`), the roadmap's proof on Tau Ceti v4.37 |
