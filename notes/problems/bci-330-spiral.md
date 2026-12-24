# The spiral case at 330 = 2·3·5·11

Working note. `q = 3`, `r = 5`, `p = 11`; `r | p − 1`, and
`Z_11^×` has the elements of order 5 `3, 9, 5, 4` (the squares other than 1). Coordinates as in
`notes/problems/bci-210-proof.md`: `Z_330 = Z_6 × Z_5 × Z_11`, points `(d, s, x)`, rows
`A_D ⊂ Z_5 × Z_11`, slices `A_{D,s} ⊂ Z_11`.

Status words: **proved** (argument written out here), **sketched**, **open**. A referee read this
note against `bci-210-proof.md`; its findings are in the last section.

## 1. Spiral rows

Let `λ` have order 5 in `Z_11^×`, `z ∈ Z_11`, `f(y) = λ(y − z) + z`. A *spiral row* is
`A_{D,s} = f^{ks}(X)` (`k ∈ Z_5^×`, `X` non-trivial and not `f`-invariant). It is kept by
`ψ = (e ↦ e + k^{-1}, y ↦ f(y))` in `AGL(1,5) × AGL(1,11)`, of order 5; no power of `ψ` is an
`s`-translation, so the row is in `N*` (not constant in `s`) and all its slices are non-trivial.
At 210 no such row exists: an element `(e + δ, φ)` with `δ ≠ 0` keeping a row has `φ^5`
keeping every slice, and `φ = (φ^5)^k` when `5 ∤ ord φ`, which always holds when `ord φ | 6`.

**Explicit chord.** `A = {(0, s, 0), (0, s, 3^s), (1, s, 0) : s ∈ Z_5}`, as integers
`[0,36,42,55,66,114,121,132,187,198,210,253,258,264,319]` (row 0 a spiral, row 1 the constant
row `{0}`; `c = 6`, `B ≠ ∅`). The map `note (d,s,x) ↦ (d, s, 3x)`, `block (d,s,x) ↦ (d, s+1, 3x)`
is a web automorphism (checked by computer); `|G| = 5,156,250 = 330 · 5^6`. It fixes the note
`rp`-fibre 0 and the block `rp`-fibre 0 and acts on them by the `s`-translations 0 and 1.

## 2. Steps of the 210 proof, read at 330

Only one statement of the 210 proof is false at 330: **Lemma 4.4** (one `s`-shift between two
rows). The chord above contradicts its second sentence (`ζ_2 = id`, `a = 0 ≠ a' = 1`). Its
proof fails at "`φ` has order dividing 6, so `φ = (φ^5)^5`": `φ` may have order 5 (or 10). The
"spiral argument" remark after it is exactly the place.

**Lemma 4.4' (repaired; proved).** Same hypotheses, and moreover the `x`-multipliers `λ_1`,
`λ_2` of `ζ_1`, `ζ_2` on the two pairs satisfy `5 ∤ ord(λ_1/λ_2)` (in particular
`λ_1 = λ_2`). Then `a'_1 − a_1 = a'_2 − a_2`. *Proof:* the 210 proof verbatim; `φ` is a
translation or has order `ord(λ_1/λ_2)`, prime to 5, so `φ = (φ^5)^j` with `5j ≡ 1`.
*Without the extra hypothesis:* `δ ≠ 0` forces `A_D` to be a spiral row with the spiral
symmetry `(e + δ, φ)`, `ord(λ_1/λ_2) ∈ {5, 10}`.

Uses of Lemma 4.4, and what happens at 330:

- Lemma 6.2 (`c'^6`, `ζ_2 = id`): holds, one added line (below).
- Lemma 6.3 (`h = c'^R`): holds: `h` has `x`-multiplier 1 on both pairs.
- Sec. 5 (S), first part (`Δ` on pairs of the `Y`-half): holds: the pairs lie in one `p`-component
  when `Y` has a non-trivial slice (so one `x`-multiplier); trivial slices need no hypothesis.
- Sec. 5 (S), second part (`Δ^2`, `ζ_2 = id`): **fails** when the `NC` row used has non-trivial
  slices and there are several `p`-components (sub-case `Y = S_0 × Z_p`); holds in sub-case `Per(Y)
  = 0` (one `p`-component, multiplier 1).
- Sec. 5 case (c), rows in `N*` (`c'^2`): holds: one `p`-component on the pairs, and `c'^2` has
  multiplier `λ_0 λ_1 = 1`.
- Sec. 5 Gap A, last branch: holds: only rows `S_w × Z_p` (trivial slices) enter.

**Lemma 6.2 at 330 (proved).** For `D ∈ N*`, if `j_d ≠ j_{d+D}` then all slices of `D` are
non-trivial, so the ten `p`-fibres of the pair are joined, and `c'^{30} = (c'^6)^5` (a
translation `ρ ≠ 0` on each, after the normalisation in `K_1`) has one `ρ` on them. `c'^6`
commutes with `c'^{30}` and maps these fibres among themselves, so its multiplier `λ`
satisfies `λρ = ρ`: `λ = 1`, and Lemma 4.4' applies.

Other changes, all routine (proved):
- Lemmas 4.2, 4.3: characters with values in `F_11` (it holds the fifth roots of unity);
  `Hom(Z_5, Z_11) = 0`.
- Lemma 5.1: cube roots of unity in `F_25` and `F_121` (`11 ≡ 2 mod 3`).
- Lemma 4.5 (`Hom` of a group of order dividing 15 into `Z_11`), F1, F2 (`o | 4`, 11 odd),
  `c = 6` (`ord φ | 20`, prime to 11), (X) (`Δ^{40}`), Gap A (`Δ_5^2`): 11 is prime to 2·3·5.
- Case (c): `3` is a unit mod `55`; Gap A exponents: `c'^{10}`, `c'^{42}` unchanged
  (`42 ≡ 12 mod 30`), `c'^{14}` becomes `c'^{22}` (shifts `w` by `11u = −u`), and `c'^{42}`
  in its item 3 becomes `c'^{66}` (order 5).
- Twist lemma, fibre lemma, Lemma 4.1 (`m = 165`, then 15, then 3): unchanged.
- Section 3: divisors 2, 6, 10, 22, 30, 66 by the `2m` theorem (`gcd(m, φ(m)) = 1` for
  `m = 1, 3, 5, 11, 15, 33`); 110 = 2·5·11 is **not** covered by it (`gcd(55, 40) = 5`), but by
  the `2qp` result of `bci-2qp-draft.md` (every `n = 2qp`, given its citations); odd divisors
  by Kovács–Somlai. (The `6p` route also gives 66.)
- Level `r` (section 7): the multipliers live in `Z_5^×`; `p` enters only through F1, F2 and
  the `c = 6` order argument. Unchanged.
- "Layer multipliers of order 5" under Gap A (the draft's residual): they occur, but every use
  is of a product around an orbit (`c'^5` on a layer, Lemma 6.2 at level `p`), which is 1.

## 3. The failing sub-case and its repair

**Setting.** Section 5, case (b): half `η` constant with row `Y = S_0 × Z_11` (`S_0` non-trivial),
half `η'` not constant, some `NC` row in `N*`. Then `H = Z_6`, one `r`-component, `Δ = c' t^{-1}`
has `s`-multiplier 1 (`(M)`), and by (S), first part (valid: `Y` has only trivial slices),
`Δ`'s `s`-shift is one value `σ_ε` on note class `ε` and `σ'_ε` on block class `ε`. The
`Y`-edges give `σ'_{ε+η} = σ_ε` (`S_0` has no period). At 210 the proof used `Δ^2` and
Lemma 4.4 to show `σ_1 = σ'_η` (= `σ_0`), then `Ψ = tr_{−θ} ∘ Δ` on `M`. At 330 that step
fails when every `NC` row of `N*` is a spiral row: `σ_1 ≠ σ_0` is then possible, with the
difference absorbed by an `x`-multiplier of order 5 of `Δ^2`.

**Repair (proved, not refereed).** Take `Ψ = Δ^5` on `M` (note class 1 and block class `η`),
the identity elsewhere.
- `Δ^5` fixes every class and acts on `y` by a reflection on each (odd power), so `Ψ` has
  `y`-multiplier `−1` exactly on `M`, and it kills the class as in the 210 text.
- `Δ^5 = Δ ∘ (Δ^2)^2`; on an `rp`-fibre of class `ε` its `s`-map is a translation by
  `5σ_ε = 0` (multiplier 1, shift constant on the class). So `Ψ` does not move `s` at all.
- Edges inside `M` and outside `M` are kept (`Δ^5` is an automorphism; the identity).
  Edges between `M` and the rest are `Y`-edges (note class 1 → block class `1 + η`, note class
  0 → block class `η`). `Y` does not see `y` (the half is constant: every row of half `η` is
  `Y`) nor `x` (`Y = S_0 × Z_11`), and `Ψ` does not move `s`; so they are kept.

No statement about the `NC` rows is needed, so the spiral does not matter. (The same `Ψ`
works at 210.) The branch "no `NC` row in `N*`" is unchanged: the `NC` rows are `Z_5 × X_w`, do
not see `s`, and the 210 `Ψ` (the `y`- and `x`-parts of `Δ`) has no `s`-part to control.

**Census check of the repair.** `bci_330_census.js` builds this `Ψ` from every regular `c'`
with `y`-multiplier `−1` on a chord of this sub-case and checks that it is a web automorphism
(counts in section 4).

## 4. Tests by computer

`scripts/bci_330_census.js` (adapted from `bci_210_census.js`; `BCI_P=7` runs it on 210, where
all its new checks passed on 75 chords). Families as at 210, plus `sp1, sp2, sp3, sp6` (`c` as
named, `N*` rows mostly spirals), `spall` (every row a spiral, one `λ`), `sptie` (rows tied by
`Φ` with `x`-part of order 5 or 10), `spsym` (spiral chords symmetrised by a multiplier with
`x`-part of order 5 or 10), `spmixed` (case (b) with a spiral `Y`), `spB` (the failing
sub-case: `Y = S_0 × Z_11`, spiral `NC` rows), `gapAmul` (Gap A with layer slices kept by `λ`).
New checks: Lemma 4.4 on `Δ` and on uniform elements of `G` (failures split into `L44spiral`,
ratio of order 5 or 10, and `L44`, any other: the latter would contradict Lemma 4.4'), Lemma 6.2,
the level-`q` class (some class-fixing element with `y`-multiplier products `−1` on notes and
on blocks), and the `Δ^5` repair.

## 5. Results

Two rounds of six processes (each about 13 minutes), seeds 101–114, 205, 306, 407, 508, 609,
701–706; the run outputs are not kept in the repository.

- **4,821 aperiodic chords**, 737 of them with group `T` alone; 3,471 checked exhaustively
  (every regular cyclic subgroup), the rest with 2,000 sampled regular elements; **4.41 million
  regular elements**, 4.36 million of them keeping the three fibre systems (so tested on the
  lemma checks); 1.23 million uniform elements of `G` for Lemma 4.4.
- **Babai: no failure.** No failure either of the twist lemma, section 6 (`α = β`), Lemma 5.2,
  Lemma 4.3 (row lemma), the fibre lemma's multipliers, Lemma 4.2, Lemma 6.2 (4.32 million
  elements), the level-`q` class (372 chords with `y`-multiplier `−1` elements, 18,029 such
  elements; a killing class-fixing element found on each), or Lemma 4.4' (no `L44` failure with
  a ratio of order prime to 5).
- **Lemma 4.4 fails** (`L44spiral`, 909,158 instances, on chords of every spiral family and of
  `mixed`): always with an `x`-multiplier ratio of order 5 or 10, as Lemma 4.4' predicts.
- **The 210 step (S), second part, fails** in the sub-case `Y = S_0 × Z_11` (`spB`, `spBsym`):
  5,772 regular elements with `σ_1 ≠ σ_0`; the 210 map (`Δ` on `M` with its `s`-part dropped
  class by class) is not an automorphism for 5,755 of them. **`Ψ = Δ^5` on `M` is an
  automorphism for all 13,436 elements of the sub-case** (all 5,772 with `σ_1 ≠ σ_0` included).
  Example chord (`spBsym`, `|G| = 217,800`, `σ_1 = 0`, `σ_0 = 4`): in the run of seed 9, family
  `spBsym`, first `step210S` line.
- Thin coverage: `random`, `nested` (all 196 chords have group `T`); `kindper`, `symm`, `six`,
  `spsym`, `sptie`, `spall` (14–36 chords each, many with group `T` or skipped); 42 chords
  skipped by the group's time or node budget (very symmetric ones, e.g. orbits of multipliers
  inside `30Z`). Gap A with `y`-multiplier `−1`: none met. Case (c) and mixed halves: as at 210,
  not reached (no element of `mixed` type found).
- Sanity on 210 (`BCI_P=7`): 78 chords, about 25,000 regular elements, no failure of any check,
  Lemma 4.4 included.

## 6. What is proved, sketched, open

- **Proved here (on paper, not refereed):** Lemma 4.4 is false at 330 (explicit chord,
  checked); Lemma 4.4' holds; Lemma 6.2 holds (one added line); the failing sub-case of section
  5 is closed by `Ψ = Δ^5`; the numeric changes of section 2.
- **Sketched:** that the table of section 2 lists every use of Lemma 4.4 and that the uses
  marked "holds" have the pairs in one `p`-component (or `x`-multiplier 1). With these, the 210
  proof would give **BCI for 330**, given the cited results and the `2qp` result for the
  divisor 110.
- **Open:** a referee of sections 2–3; under Gap A with `Y ∩ V` non-trivial, whether (S) first
  part is used with pairs in two layer pieces (the 210 text uses `Δ_5` there, which does not
  need it); general `r | p − 1` (other `q`, other `p`), and `q | r − 1` (462).

## Referee

A cold referee read this note against `bci-210-proof.md`, on paper. Its verdict: **BCI holds for
330, given the cited results and the `2qp` result for 110.** The repairs needed are in the wording
only.

- **Lemma 4.4.** The counterexample is right. The proof's first step shows that `δ ≠ 0` forces
  every slice of `D` to be non-trivial, so Lemma 4.4 holds verbatim when `D` has a trivial slice.
  State Lemma 4.4' as: "`D` has a trivial slice, or `5 ∤ ord(λ_1/λ_2)`".
- **Uses of Lemma 4.4.** The list is complete once one more use is added: case (c), rows
  `S_w × Z_p`. That use holds, because its slices are trivial.
  - In (S) part 2 with `Per(Y) = 0`, write out the dichotomy. If the NC row has a trivial slice,
    Lemma 4.4' applies. If all its slices are non-trivial, then `H_p = Z_30`, there is one
    `p`-component, and the multiplier is 1.
- **The repair `Ψ = Δ^5` on `M`** holds, using:
  - `μ = 1` by (M);
  - `σ` constant on each class, by (S) part 1, which needs no extra hypothesis here because
    `Y = S_0 × Z_11` has trivial slices;
  - edges between `M` and the rest are `Y`-edges, which see neither `y` nor `x`.
- **Multipliers of order 5 that vary across layers** break neither the twist lemma nor the fibre
  lemma, which work one `p`-component at a time.
- **The open Gap A point is closed.** Under Gap A no row has a non-trivial slice at every `s`, so
  Lemma 4.4 holds verbatim there.
- **Residual risk.**
  - The divisor 110 rests on the `2qp` result with `q = 5 | p − 1 = 10`. The `q | p − 1` part of
    that proof deserves a separate look before the 330 result is stated firmly.
    *Done afterwards.* A check on paper found no step of the `2qp` proof that needs
    `q ∤ p − 1`. Tests with spiral families on 42, 110 and 310 (`scripts/bci_2qp_spiral.js`)
    found no failure, so 110 is a sound divisor.
  - Lemma 4.1 at `m = 165` was not re-checked.

