# Conjecture H: the 3-parts on the note clocks of `3^a` notes (proved on paper)

This note proves Conjecture H of [`sandpile-tonnetz.md`](sandpile-tonnetz.md) ("The factor
three", §4). With §3 of that note it gives **pattern 3 for every note clock and every chord
shape**: the invariant factors of the triads' sandpile group are those of the notes' group with
exactly one of them multiplied by 3. The proof is ours; no source was found for it. In Lean so far:
Step 1 and the group-theoretic last step (below, "Lean").

Words: a **note clock** of `n` notes is `Z/n` (pitch). The **sandpile group** `K(·)` of a
connected graph is the torsion of the cokernel of its Laplacian over ℤ (N. Biggs, *Chip-firing
and the critical group of a graph*, J. Algebraic Combin. 9 (1999), Thm 4.2 p. 31). The
**triad graph** of offsets `0, t, t'` joins the major triad `g` to the minor triads `g`, `g + t`,
`g + t'`; the **note graph** is its two-move graph (same note). A 3-group
`Z/3^i × Z/3^j × Z/3^k` is written `(i, j, k)`.

## Statement

> **Theorem H.** Let `a ≥ 1`, `N = 3^a`, and `t ≡ 1`, `t' ≡ 2 (mod 3)`. On the note clock of `N`
> notes with offsets `0, t, t'`, the 3-part of the sandpile group is
> `(a + 1, a, a)` for the triads and `(a + 1, a, a − 1)` for the notes.

Up to exchanging `t` and `t'` (which does not change the graphs) these are all the offsets of
the order-two case of §4 of the main note (the three offsets distinct modulo 3). The offsets in arithmetic progression (for the
triads A. D. Mednykh, I. A. Mednykh, Doklady Math. 94 (2016), Cor. 4 p. 448) are the case
`t' = 2t`; the proof below does not treat them apart.

## Setting

`y` is the step of the note clock, `z = y − 1`, and `D = ℤ₃[[z]]`. The group ring
`Λ = ℤ₃[y]/(y^N − 1)` is local with maximal ideal `(3, z)`, and `z^N ∈ 3Λ`, so
`Λ = D / ((1 + z)^N − 1)`. Put

    b = 1 + y^t + y^t',   b* = 1 + y^-t + y^-t',   w = ((1 + z)^N − 1) / z.

Over `Λ` the Laplacian of the triads is `L_G = [[3, −b], [−b*, 3]]` and that of the notes is
`L_H = 9 − b b*` (§3 of the main note). The 3-parts asked for are the torsion of
`Λ² / L_G Λ²` and of `Λ / L_H Λ`.

## Step 1. The symbol `9 − b b*` is `z²` times an Eisenstein quadratic

Write `b = 3 + c` and `b* = 3 + c*`, with `c = (y^t − 1) + (y^t' − 1)` and `c*` its image under
`y ↦ y⁻¹`. Then

    b b* − 9 = 3 (c + c*) + c c*.

* `c + c* = y^-t (y^t − 1)² + y^-t' (y^t' − 1)² = z² e(z)` with `e(0) = t² + t'² ≡ 2 (mod 3)`.
* `c = (t + t') z + (C(t,2) + C(t',2)) z² + …`. Here `3 | t + t'`, and
  `C(t,2) ≡ 0`, `C(t',2) ≡ 1 (mod 3)`, so `c ≡ z² · (unit) (mod 3)` with unit `≡ 1` at `z = 0`.
  The same holds for `c*` (exponents `−t ≡ 2`, `−t' ≡ 1`). Hence `c c* = z² h(z)` with
  `h(0) = −(t + t')² ≡ 0 (mod 9)`, `h ≡ z² · (unit) (mod 3)`, that unit `≡ 1` at `z = 0`.

So `(b b* − 9) / z² = 3 e(z) + h(z)` has constant term `≡ 6 (mod 9)`, a coefficient of `z`
divisible by 3, and a coefficient of `z²` that is `≡ 1 (mod 3)`. By the Weierstrass preparation
theorem in `ℤ₃[[z]]` (R. Sharifi, *Iwasawa Theory*, lecture notes, Thm 2.2.3 p. 44),

    9 − b b* = (unit of D) · z² · Q(z),   Q(z) = z² + α z + β,   3 | α,   β ≡ 6 (mod 9).

`Q` is an Eisenstein polynomial, so `K = ℚ₃[z]/(Q)` is a totally ramified quadratic extension of
`ℚ₃`, its ring of integers is `O = ℤ₃[π]` with `π` the class of `z`, and `π` is a uniformizer:
`v(π) = 1`, `v(3) = 2` (J. S. Milne, *Algebraic Number Theory*, v3.08, Prop. 7.55 p. 129 and
Rem. 7.56 p. 130). From `π² = −απ − β`:

    π² ≡ −6 (mod π³),   so   3 / π² ≡ 1 (mod π).                                   (1)

(A check, not part of the proof: `python scripts/sandpile.py --symbol 200` finds the three
congruences on `3e + h` for all 4422 pairs `t, t' < 200`.)

## Step 2. The powers of `1 + π`

`(1 + π)³ − 1 = π³ (1 + 3/π²) + 3π² ≡ 2π³ (mod π⁴)` by (1). If `x = 1 + δ` with `v(δ) ≥ 3`,
then `x³ − 1 = 3δ + 3δ² + δ³ ≡ 3δ` modulo `π^(v(δ) + 3)`. By induction

    (1 + π)^N − 1 ≡ 2 · 3^(a−1) π³   (mod π^(2a+2)),   of valuation 2a + 1,          (2)

and `w(π) = ((1 + π)^N − 1)/π` has valuation `2a`, with

    3^a / w(π) ≡ 3 / (2π²) ≡ 2 (mod π).                                             (3)

## Step 3. The notes: `(a + 1, a, a − 1)`

The cokernel is `Λ / L_H = D / (z² Q, z w)`. The ideal is `z · (zQ, w)` and `z` is not a zero
divisor, so there is an exact sequence `0 → D/(zQ, w) → Λ/L_H → D/(z) = ℤ₃ → 0`: the torsion is

    T = A / wA,   A = D / (zQ) = ℤ₃[z] / (zQ).

`A` embeds in `ℤ₃ × O` by `z ↦ (0, π)`, with image `{(m, x) : m ≡ x (mod π)}` (both have index
`|ℤ₃/β| = 3`), and `w ↦ (N, w(π))`. Let `B = ℤ₃ × O`. Both components of `w` are divisible by
`π`, so `wB ⊂ A`, and

    wA ⊂ wB ⊂ A ⊂ B,   [B : A] = [wB : wA] = 3,   B / wB = Z/3^a × O/π^(2a) = (a, a, a)

(`w` is not a zero divisor on `B`, so `[wB : wA] = [B : A]`; `O/π^(2a) = O/3^a` is `(a, a)`).

So `T` has a subgroup `wB/wA` of order 3 whose quotient `A/wB` is a subgroup of index 3 of
`(a, a, a)`, that is `(a, a, a − 1)` (a subgroup of index `p`, and dually a quotient by a subgroup
of order `p`, of a finite abelian `p`-group has the type with one box removed); and `T` needs at
most three generators (`A` has rank 3). Adding one box to `(a, a, a − 1)` without a fourth row,
`T` is `(a + 1, a, a − 1)` or `(a, a, a)`, and it is the second exactly when `3^a`
kills it, that is when `3^a / w = (1, 3^a / w(π))` lies in `A`, that is when
`3^a / w(π) ≡ 1 (mod π)`. By (3) it is `≡ 2`. **The notes: `(a + 1, a, a − 1)`.** ∎

## Step 4. The triads: `(a + 1, a, a)`

Let `M = D² / L_G D²`, with generators `e₁, e₂` and relations `3e₁ = b* e₂`, `3e₂ = b e₁`; the
cokernel wanted is `M / ((1 + z)^N − 1) M`.

`M` is a free `ℤ₃`-module of rank 4. It has no 3-torsion: if `3m = 0` with `m` the class of
`x ∈ D²`, then `3x = L_G x'`, so `L_G x' ≡ 0 (mod 3)`; modulo 3 the matrix is
`[[0, −b], [−b*, 0]]` with `b, b* ≠ 0` in the domain `F₃[[z]]`, so `x' = 3x''`, and
`x = L_G x''` because 3 is not a zero divisor: `m = 0`. It is finitely generated over `ℤ₃`
because `z² Q` kills it (`det L_G` times the identity factors through `L_G`), and
`M/3M = (F₃[z]/z²)²` since `b ≡ b* ≡ z² · unit (mod 3)`. So `M` is a lattice in
`M ⊗ ℚ₃`, a module over `ℚ₃[z]/(z² Q) = ℚ₃[z]/(z²) × K`, of rank one over each factor:

* in `ℚ₃[z]/(z²)`: `b ≡ 3(1 + σz)`, `b* ≡ 3(1 − σz)` with `t + t' = 3σ`, so `e₁ = (1 − σz) e₂`;
* in `K`: `e₁ = ε e₂` with `ε = b*(π)/3`. As `b*(π) ≡ 3 + π² (mod π³)` (Step 1, the coefficient of
  `z²` in `c*` is `≡ 1`), (1) gives `ε ≡ 1 + π²/3 ≡ 2 (mod π)`.

So `M` is the `D`-submodule of `ℤ₃[z]/(z²) × O` generated by `e₂ = (1, 1)` and
`e₁ = (1 − σz, ε)`. It contains `e₂ − e₁ = (σz, η)` with `η = 1 − ε` a unit of `O`; then
`z (σz, η) = (0, πη)`, so `(0, πO) ⊂ M`; then `(z, 0) = z e₂ − (0, π)`; then `(0, η)`, so `(0, O)`;
then `(1, 0)`. **`M` is the whole of `ℤ₃[z]/(z²) × O`**, and

    M / ((1 + z)^N − 1) M = ℤ₃[z]/(z², N z) × O / π^(2a+1) = ℤ₃ × Z/3^a × (Z/3^(a+1) × Z/3^a)

by (2). **The triads: `(a + 1, a, a)`.** ∎

## What it gives

* **Pattern 3 for every note clock.** By §3 of the main note ((R1)–(R3)) the 3-parts of the two
  groups of `(n, t, f)` differ exactly as on the note clock of `3^a` notes, `3^a` the 3-part of
  `n`; the cases of order one at `y = 1` are §4 there, and the case of order two is Theorem H:
  one box more for the triads. So `OneFactorTripled` holds for all `n`; in Lean this is
  `Sandpile.oneFactorTripled` (below).
* The same proof works word for word for the Haar graph of any finite abelian group whose Sylow
  3-subgroup is cyclic (§3 reduces to it), which settles Conjecture C of the main note for the
  generalized dihedral groups of those groups.
* **Why three.** Three facts carry the proof: the Laplacian symbol has a zero of order exactly
  four at `y = 1` modulo 3 (three offsets, all different modulo 3); its 3-adic quadratic factor
  is Eisenstein with `β ≡ 6 (mod 9)` whatever the offsets; and the triads' module is the
  **maximal** order `ℤ₃[z]/(z²) × O`, while the notes' ring `A` is an order of index 3 in
  `ℤ₃ × O`. The one box is that index.

## Checks

`python scripts/sandpile.py --hard A` (exact Smith normal forms) agrees for `A = 2, 3, 4, 5`:
every kind of hard offsets on 9, 27, 81 and 243 notes.

## Lean: what is done, what it would take

**Referee check.** Steps 1 to 4 and the case `a = 1` were checked line by line (all the
congruences, the chain `wA ⊂ wB ⊂ A ⊂ B`, the dichotomy, and `M = ℤ₃[z]/(z²) × O` through the
generators `(0, πη)`, `(z, 0)`, `(0, η)`, `(1, 0)`); Step 1 was also checked as an exact polynomial
identity in `t = 3u + 1`, `t' = 3v + 2` (it is the Lean proof below).

**Done**, in [`MusicConjectures/Chords/SandpileThreePart.lean`](../../MusicConjectures/Chords/SandpileThreePart.lean):

* `Sandpile.exists_injective_zmod_prod_index`: for every `p ≥ 1`, `(a + 1, a, a − 1)` embeds in
  `(a + 1, a, a)` with index `p`, in the shape of `OneFactorTripled`.
* `Sandpile.symbol_eq_X_sq_mul`: Step 1 over `ℤ[z]`: `y^(t + t') (b b* − 9) = z² R` with
  `R₀ ≡ 6 (mod 9)`, `3 ∣ R₁`, `R₂ ≡ 1 (mod 3)`, for every `t ≡ 1`, `t' ≡ 2 (mod 3)`. The proof
  works modulo `(9z², 3z³, z⁵)`, where `y³ = 1 + d` with `d² = 0`.
* `Sandpile.oneFactorTripled_of_card_torsionBy`, in
  [`MusicConjectures/Chords/SandpileUlm.lean`](../../MusicConjectures/Chords/SandpileUlm.lean):
  on any note clock, if the triads' group has as many elements killed by `3^j` as
  `(b + 2, b + 1, b + 1)` and the notes' group as many as `(b + 2, b + 1, b)`, for every `j`, then
  the conclusion of `OneFactorTripled` holds. It goes through PaperLib's Ulm–Kaplansky invariants
  (`ulmInvariant`, `nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq`), with
  `AddCommGroup.ulmInvariant_eq_of_card_torsionBy_eq` (counts give the invariants) and
  `sameAwayFromThree` for the other primes. This is lemma 2 of the list below, done; what remains
  is to compute the two counts.

**Done, the rest: `Sandpile.oneFactorTripled`** (every note clock, every connected shape; only
`propext`, `Classical.choice` and `Quot.sound`). The route taken was the finite ring one, with
`ZMod (3^j)` for every `j` in place of a fixed `ZMod (3^m)`, and the 3-adic ring only where the
Weierstrass factor `Q` is needed. Files in `MusicConjectures/Chords/`:

* `SandpileCirculant.lean`: circulant matrices as polynomials modulo `yⁿ − 1`
  (`IsCircSymbol`), and the notes' cokernel as `ℤ[z]/(z w, z² R)` (`intCokernelLapNoteEquiv`,
  `z = y − 1`, `w = ((1 + z)ⁿ − 1)/z`).
* `SandpileThreeAdic.lean`: the notes over `ℤ₃` (Steps 2 and 3): `nonempty_notesThreeAdicEquiv`.
* `SandpileNoteCount.lean`: the count for the notes. For a group `G`, the index of `3^j G`
  counts the elements killed by `3^j` when `G` is finite, and it can be read on any presentation
  reduced modulo `3^j`: so the integer side (`card_torsionBy_lapNote_mul_eq`, any note clock) and
  the 3-adic side (`card_quotient_notes_three_pow`, on `3^a` notes) meet in `(ZMod 3^j)[z]`.
* `SandpileTriadThreeAdic.lean`, `SandpileTriadCount.lean`: the same for the triads, over pairs
  of polynomials. The 3-adic side (Step 4) is the factorization `G · L = diag(z², Q) · K` with
  `G`, `K` invertible modulo `z w` (`triadThreeAdicEquiv`); the counts are
  `card_torsionBy_lapTriad_three_pow`, which with `oneFactorTripled_of_card_torsionBy` give
  Theorem H on `3^a` notes (stated with a factor `n'` prime to 3 as
  `oneFactorTripled_three_pow_mul`, `SandpileReduction.lean`).
* `SandpileReduction.lean`: (R1) `one_mem_span_rowSum`; (R2) `index_sup_smulRange_mul`, the
  Chinese remainder theorem for quotients of a module; (R3) `index_span_quad_eq_index_det`; the
  reduction itself, `counts_mul_of_counts`: on `N n'` notes, `3 ∤ n'`, the two groups differ at 3
  as on `N` notes. `exists_injective_index_three` turns "one box moved" into the embedding.
* `SandpileGeneral.lean`: a subgroup of index `p` of a finite abelian group moves one box
  (`AddCommGroup.exists_card_torsionBy_mul_eq_of_index_eq_prime`, a known result, in
  `KnownResults/GroupTheory/FiniteAbelian/IndexPrimeOneBox.lean`); the cases of order one
  and `3 ∤ n` through §2 on `3^a` notes (`X_sub_one_mem_span_three_pow`); a translation of the
  shape (`tripled_add`); and `oneFactorTripled`.

The Lean proof differs from the plan above in two places: the triads' module is not shown equal
to `ℤ₃[z]/(z²) × O` by generators but through the factorization above, and lemma 2 of the plan
was not needed in general (the Ulm invariants of PaperLib do it). About 3000 lines in all.

## Sources

* N. Biggs, *Chip-firing and the critical group of a graph*, J. Algebraic Combin. 9 (1999)
  25–45: Thm 4.2 p. 31.
* A. D. Mednykh, I. A. Mednykh, *On the structure of the Jacobian group for circulant graphs*,
  Doklady Math. 94(1) (2016) 445–449: Cor. 4 p. 448 (the triads with offsets in progression).
* R. Sharifi, *Iwasawa Theory*, lecture notes (UCLA),
  [math.ucla.edu/~sharifi/notes/iwasawa.html](https://www.math.ucla.edu/~sharifi/notes/iwasawa.html):
  Thm 2.2.3 p. 44 (Weierstrass preparation in `O[[T]]`, `O` a complete noetherian local ring) and
  Cor. 2.2.6.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. II,
  (3.1) p. 186 (the type of a subgroup and that of its quotient both fit inside the type of the
  group), with §1 p. 181 for the quotient's type and the order count (1.4): a quotient of order
  `p` moves one box. `KnownResults/GroupTheory/FiniteAbelian/IndexPrimeOneBox.lean` proves this case
  directly.
* D. B. Glass, C. Merino, *Critical groups of graphs with dihedral actions*, arXiv 1304.6011:
  Thm 1.3 pp. 2–3 and Thm 5.4 p. 13 (embeddings with cokernel `Z/n`, up to extension at the
  primes dividing `n`); no 3-part, and no comparison with the note graph.
* J. S. Milne, *Algebraic Number Theory*, course notes v3.08 (2020),
  [jmilne.org/math/CourseNotes/ant.html](https://www.jmilne.org/math/CourseNotes/ant.html):
  Prop. 7.55 p. 129 (a root of an Eisenstein polynomial is a uniformizer of a totally ramified
  extension) and Rem. 7.56 p. 130 (the ring of integers is generated by it).
