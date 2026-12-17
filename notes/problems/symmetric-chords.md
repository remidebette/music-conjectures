# Which chords have all their notes interchangeable? (symmetric-chords)

| | |
|---|---|
| Id | ours; not found on Left to Solve or in formal-conjectures (searched 2026-12-17) |
| Lean | `MusicConjectures/Paths/SymmetricChords.lean` (`SymmetricChords.PrimeChordConjecture`), `MusicConjectures/Paths/SymmetricTetrads.lean` (four notes), `MusicConjectures/Paths/PrimeSymmetricChords.lean` (two steps for a prime number) |
| Kind | conjecture, with an argument that rests on published classifications |
| Tag | B: chords, and the triad graph of P, L, R |
| State | proved in Lean for 3 notes; four notes (not prime) solved in full, in Lean; for every prime from 5, an argument on paper from published theorems, below, not formalised and not yet checked by a specialist |

## The general problem

Join each transposition of a chord `S` on `n` notes to the notes it contains. The graph is
*arc-transitive* when its symmetries carry any step along an edge to any other, so that no note of
the chord plays a special part. Which chords have such a graph? More generally, which Cayley graphs of
dihedral groups are arc-transitive? A complete list is not known ([arXiv:2604.04366](https://arxiv.org/abs/2604.04366)
says so in 2026). For Cayley graphs of cyclic groups it is: Kovács and Li,
`KnownResultsPaperLib/Combinatorics/CirculantList.lean`.

Asking for a list is not a statement that can be proved or refuted, so we conjecture one for a
prime number of notes.

## The conjecture

Let `p` be prime and `S` a chord of `p` notes whose intervals generate all `n` notes. If its graph is
arc-transitive, then

- an affine map `x ↦ r x + t` goes round the `p` notes of the chord (this is always enough, proved:
  `IsAffineOrbit.isArcTransitive`), or
- `n = (p + 1) r` with `r` a divisor of `p − 1`, or
- `n = 1 + q + ... + q^m` and `p = 1 + q + ... + q^(m−1)`, with `q` a prime power and `m ≥ 2`.

So for each `p` only finitely many `n` are exceptional.

Example: `{0, 1, 4}` on 13 notes. The map `x ↦ 3x + 1` goes `0 → 1 → 4 → 13 = 0`.

**Why a prime number.** With a composite number of notes there are more reasons. A chord may be a
product: on 28 notes, the product of a symmetric chord of 3 notes on 7 and one of 2 notes on 4 has 6
notes. Multiplying an exceptional chord by `{0, 1}` on `l` notes, `l` coprime to `n`, gives infinitely
many exceptions. We have no statement to propose there, but for four notes the answer is complete.

## Four notes: the complete answer

**Theorem** (`isArcTransitive_tetrad_iff`, proved). Let `S` be a chord of four notes whose intervals
generate all `n` notes. Its notes are interchangeable exactly when

- the affine maps `x ↦ r x + t` that keep the chord carry any of its notes to any other, or
- `n` is 7, 13 or 14 and `S` is an affine image of `{0, 1, 2, 4}`, `{0, 1, 3, 9}` or `{0, 1, 4, 6}`.

**On 12 notes** the connected ones are the transpositions of three chords
(`isArcTransitive_twelve_iff`):

| Chord | On C | What it is |
|---|---|---|
| `{0, 3, 4, 7}` | C E♭ E G | a triad with both its thirds |
| `{0, 2, 3, 5}` | C D E♭ F | the first four notes of the Dorian mode |
| `{0, 1, 6, 7}` | C D♭ F♯ G | two semitones a tritone apart |

The diminished seventh chord `{0, 3, 6, 9}` and the French sixth `{0, 2, 6, 8}` are not connected, and
have the affine reason too (`isAffineHomogeneous_twelve_iff`). The major, dominant and minor seventh
chords do not have interchangeable notes (`not_isArcTransitive_sevenths`).

Example: `x ↦ 5x + 4` keeps `{0, 3, 4, 7}`. It exchanges 0 with 4 and 3 with 7.

**Source.** I. Kovács, B. Kuzman, A. Malnič, "On non-normal arc-transitive 4-valent dihedrants", Acta
Math. Sinica (Engl. Ser.) 26 (2010) 1485–1498,
[doi:10.1007/s10114-010-8271-8](https://doi.org/10.1007/s10114-010-8271-8), Theorem 1.1, pp. 1486–1487.
They list the graphs where the transpositions are not a normal subgroup of the symmetries: the family
`{0, 1, n/2, n/2 + 1}` and five graphs, on 5, 7, 13, 14 and 15 notes. The family and the graphs on 5 and
15 notes have the affine reason as well, which leaves three exceptions.

**Our proof is another one.** Theirs goes through permutation groups, covers, the list of the
arc-transitive circulants and some computer algebra. Ours reuses the 177 patterns of four-note chords
(`Chords/TetradPatterns.lean`), made for the theorem of Koike and Kovács on chords with the same nerve:
in 146 of them every symmetry is affine, 3 have a period and affine maps enough, in 23 the numbers of
walks tell two notes apart, and the 5 left are the five graphs of the list.

**Computed as well** (not needed for the proof): the statement agrees with a search for symmetries on
every chord of four notes, for `n` from 4 to 60.

## What supports it

- **3 notes**: proved (`primeChordConjecture_three`), from D. Marušič and T. Pisanski, Croat. Chem.
  Acta 73 (2000) 969–981, Theorem 1 (`KnownResults/Combinatorics/Graph/ArcTransitiveHaar.lean`).
- **5 notes**: I. Antončič, A. Hujdurović, K. Kutnar, J. Algebraic Combin. 41 (2015) 643–668,
  [doi:10.1007/s10801-014-0548-z](https://doi.org/10.1007/s10801-014-0548-z), classify the graphs, with
  seven exceptions. The list is quoted in Devillers, Giudici and Jin (below), Theorem 6.6. The graphs
  in it that can come from a chord have `n` = 6, 12, 21 or 24, the four exceptional `n` of the
  conjecture, or belong to the family of an affine map.
- **Any prime**: A. Devillers, M. Giudici, W. Jin, "Arc-transitive bicirculants",
  [arXiv:1904.06467](https://arxiv.org/abs/1904.06467), Corollary 6.1, p. 19: such a graph is a normal
  cover of one in a short list. Which covers occur is not said: that is what the conjecture adds.
- **Computed, not proved** (`scripts/symmetric_chords.js`, then `scripts/symmetric_chords.py`): no
  counterexample, and every exceptional `n` in the range has a chord.

| Notes | `n` up to | Exceptional `n` found | Allowed by the conjecture |
|---|---|---|---|
| 3 | 200 | 4, 8 (7 is also affine) | 4, 7, 8 |
| 5 | 100 | 6, 12, 21, 24 | 6, 12, 21, 24 |
| 7 | 49 | 8, 15, 16, 24, 48 | 8, 15, 16, 24, 48 |
| 11 | 26 | 12, 24 | 12, 24, 60, 120 |
| 13 | 28 | 14, 28 | 14, 28, 40, 42, 56, 84, 168 |

## An argument for every prime number of notes

It rests on three published theorems, two of which use the classification of finite simple groups. The
steps marked *Lean* are proved in `PrimeSymmetricChords.lean`. The rest is on paper only.

**Theorems used.**

- **[DGJ]** A. Devillers, M. Giudici, W. Jin, "Arc-transitive bicirculants",
  [arXiv:1904.06467](https://arxiv.org/abs/1904.06467), Corollary 6.1: an arc-transitive bicirculant of
  prime valency `p ≥ 3` is a normal cover of `K_{p,p}`, of `K_{p+1}`, of `K_{p+1,p+1}` minus a perfect
  matching, of a graph `G(2q, p)` on `2q` vertices with `q` prime and `p` dividing `q − 1`, of the graph
  of points and hyperplanes of a projective space whose hyperplanes have `p` points, or of the Petersen
  graph (`p = 3`) or the folded 5-cube (`p = 5`; 16 vertices. The corollary calls it the Clebsch graph,
  a name the same paper gives to its complement in section 2.2).
- **[J]** W. Jin, "Two-arc-transitive bicirculants", [arXiv:2211.14520](https://arxiv.org/abs/2211.14520),
  Theorem 1.1: the list of those where symmetries carry any path of two edges to any other. For graphs
  with a dihedral group as ours, it extends S. F. Du, A. Malnič, D. Marušič, J. Combin. Theory Ser. B 98
  (2008) 1349–1372.
- **[JL]** G. A. Jones, and C. H. Li, quoted as Lemma 2.9 of [DGJ]: a primitive group of degree `b` that
  contains a cyclic regular subgroup is inside `AGL(1, b)` with `b` prime, or is 2-transitive and one of
  `A_b`, `S_b`, a group between `PGL(d, r)` and `PΓL(d, r)`, or `PSL(2, 11)`, `M_11`, `M_23`.

**Setting.** `p ≥ 5`, `Γ` the graph of `S`, `A` its symmetries, `A⁺` those that keep the two sides
(chords and notes), `C` the `n` transpositions. `C` is cyclic and regular on each side.

**Step 1. If paths of two edges are all alike**, `Γ` is in the list of [J]. Keep the bipartite graphs of
valency `p`, and read off `n`, half the number of vertices:

| In [J] | `n` | In the conjecture |
|---|---|---|
| `K_{p,p}` | `p` | `S` is all the notes: `x ↦ x + 1` |
| `K_{p+1,p+1}` minus a matching | `p + 1` | `r = 1` |
| points and hyperplanes | `1 + q + ... + q^m` | the second kind |
| `X_1(4, p)` | `2(p + 1)` | `r = 2` |
| `K_{p+1}^{2d}`, `AT_Q(1+p, 2d)`, `AT_D(1+p, 2d)` | `(p + 1) d`, `d` divides `p − 1` | `r = d` |
| `Γ(2, p, r)` | `(p + 1) r`, `r` divides `p − 1` | the first kind |
| `B(H(11))`, `p = 5` | 11 | computed: every symmetric chord of 5 notes on 11 is affine |

The others have another valency (the complement of points and hyperplanes has valency `q^m`, not a
prime for `m ≥ 2`) or are not bipartite.

**Step 2. Otherwise**, let `N` be the normal subgroup given by [DGJ], and `N' = N ∩ A⁺`. If `N ≤ A⁺`, the
quotient by `N' = N` is bipartite. If not, the quotient by `N'` is the bipartite double of the quotient
by `N`; it is connected, so the quotient by `N` is not bipartite, and it is `K_{p+1}` or the folded
5-cube. So `Γ` is a normal cover, by `N'`, of one of: `K_{p,p}`; `K_{p+1,p+1}`
minus a matching; `G(2q, p)`; points and hyperplanes; for `p = 5`, the 5-cube.

**Step 3. `N'` is made of transpositions.** Let `b` be the number of vertices on a side of the quotient.
`N'` moves every vertex, so it has `n / b` elements. `C` acts on each side of the quotient as a cyclic
transitive group, hence with `b` elements, and the kernel is the subgroup of `C` of order `n / b`, the
same for both sides. So `C ∩ N'` has `n / b` elements and is all of `N'`. This excludes the 5-cube:
`C / N'` would have an element of order 16 among its symmetries, whose orders are at most 12.

**Step 4. It is enough to find** a group `M` with `C ≤ M ≤ A⁺`, where `C` is normal, such that the
symmetries in `M` that fix a vertex permute its neighbours transitively. They are then affine maps that
keep `S` (*Lean*: `NormalizesTranspositions.carries`), and since `p` is prime one of them goes round all
the notes (*Lean*: `IsAffineHomogeneous.isAffineOrbit`): this is the affine reason
(*Lean*: `isAffineOrbit_of_normalizes`). Let `H = A⁺ / N'`, acting on the quotient. The symmetries that
fix a vertex act on its neighbours as in `Γ`, so in this step not 2-transitively. `H` is faithful on the
quotient: a symmetry that keeps every orbit of `N'` and fixes a vertex fixes its neighbours, hence all.

- **`K_{p,p}`.** The group fixing a vertex is transitive on the whole other side, so `p²` divides the
  order of `H`, which lies in `S_p × S_p`. So a Sylow `p`-subgroup of `H`
  that contains `C / N'` is `C_p × C_p`, which is abelian. Take for `M` its preimage.
- **`K_{p+1,p+1}` minus a matching.** `H` is faithful and 2-transitive on one side, with a cyclic regular
  subgroup, of degree `p + 1`, not a prime. By [JL] it contains `A_{p+1}` or `PGL(2, p)` (for
  `(r^d − 1)/(r − 1) = p + 1`, `r` divides `p`). Then fixing a point leaves a 2-transitive group on the
  `p` others: excluded.
- **`G(2q, p)`.** `H` is faithful on a side, since two vertices of the same side have different
  neighbours. The degree `q` is prime, so [JL] applies. Inside `AGL(1, q)`, the subgroup `C / N'` of
  order `q` is normal: take `M = A⁺`. Otherwise `H` is 2-transitive on each side. Look at the group
  fixing a vertex `v`, and at its orbits on the other side, one of which is the `p` neighbours:
  - if `H` acts in the same way on both sides, the orbits have 1 and `q − 1` vertices, and `p` is
    neither;
  - if not, `H` has two different actions of degree `q`. Among the groups of [JL] these are `PSL(2, 11)`
    on 11, where the orbits have 5 and 6 vertices and the action on the 5 is that of `A_5`, 2-transitive;
    and `PGL(d, r) ≤ H ≤ PΓL(d, r)` with `d ≥ 3`, on points and on hyperplanes. There the orbits are the
    hyperplanes through a point, on which the action is 2-transitive, and the `r^(d−1)` others, not a
    prime number.

  All are excluded.
- **Points and hyperplanes.** Say the hyperplanes have `p = 1 + q + ... + q^(m−1)` points, so that
  `b = 1 + q p`, and let `λ < p` be the number of hyperplanes through two points. `H` is primitive on the
  points. For let `D` be a block of imprimitivity with `v` in `D`. The `p` hyperplanes through `v` are
  carried to each other by symmetries fixing `v`, so each has the same number `x` of points in `D`, and
  `λ (|D| − 1) = p (x − 1)`. So `p` divides `|D| − 1`. As `b − 1 = q p`, it also divides `b / |D| − 1`. If
  neither is zero, `b ≥ (1 + p)²`, but `b = 1 + q p < (1 + p)²`. So [JL] applies, and the cases are as for
  `G(2q, p)`: here `b − 1 = q p` is not `p`, and `b` is not 6, the degree where the symmetric group has
  a second action.

So outside Step 1 the chord always has the affine reason. ∎

**What it rests on.** The lists of [DGJ], [J] and [JL], and the known fact that the groups of [JL] have
no other 2-transitive action of the same degree than those named. The steps were reread against the
definitions in both papers. Three facts were also checked by computer: the orders of the symmetries
of the 5-cube, the orbits of `PSL(2, 11)`, and the inequalities for projective spaces. The result agrees
with the computations above, which do not use it. A specialist has not read it.
