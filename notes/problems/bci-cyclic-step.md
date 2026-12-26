# The proof that a web fixes its chord on 9, `k`, `2k` and `4k` notes

The question, what was known and the computations are in [`bci-note-clocks.md`](bci-note-clocks.md). This note is
the account of the proof in Lean: what is proved, what rests on what, and what is left. The files are in
`MusicConjectures/Chords/`, and each one gives the details of its part in its docstring.

## 1. What is proved

Call `n` *admissible* when it is `k`, `2k` or `4k` with `k` odd and squarefree (`AlmostSquarefree n`).

| statement | hypothesis | Lean |
|---|---|---|
| a BCI note clock has 9 notes or an admissible number | none | `IsBCI.eq_nine_or_exists` (`BCISlides`) |
| 9 notes is BCI | none | `isBCI_nine` (`BCISmall`, by computation) |
| an admissible `n` is BCI | the *cyclic step* for the divisors of `n` | `isBCI_of_cyclicStep` (`BCIOfCyclicStep`) |
| the whole conjecture | one published theorem: a minimal group is solvable (section 7) | `bciNoteClockConjecture_of_minimalSolvable` (`BCIOfSolvable`) |
| `p`, `2p`, `4p`, `pq` notes; `pqr` with `pq < r`; `4pq` with `5 ≤ p`, `4p < q`; `12p` with `p ≥ 13` | none | `BCINumbers` |
| 30, 70, 84, 132, 154, 165, 182, 195, 380 notes | none | `BCINumbers` |

Of the 142 admissible numbers up to 200, three are left: **60, 105 and 140** (section 8).

The proof uses, from libraries: Sylow's theorems and Burnside's transfer theorem (Mathlib); theorems of Jordan on primitive groups
(Mathlib and Tau Ceti); the Burnside–Schur theorem (Axiom Math's CFSG formalisation, copied in `CFSG/`); PaperLib's definition of a
difference set (AI-written, agent-reviewed). No classification of finite simple groups is used, except through the hypothesis of the fourth line.

## 2. From chords to permutations

**The web.** The *web* of a chord `A` joins the note `y` to the block `z` when `z − y ∈ A`. An isomorphism from the web of `A` to that of
`B` is a pair `(a, b)` of permutations of `Z_n`, on the notes and on the blocks (`WebIso`). The symmetries of the web of `A` form the group
`G = webGroup A`. It holds the translation `t = (r, r)`, where `r` is `x ↦ x + 1`.

**Periods.** If `A` has a period, it comes from a chord on a proper divisor of `n`. So it is enough to treat, for each divisor of `n`, two
chords `A`, `B` without period (`isBCI_of_aperiodic`, `BCIWeb`).

**Babai's idea.** Let `(a, b)` be an isomorphism from the web of `A` to that of `B`. Then `c = (a⁻¹ r a, b⁻¹ r b)` is in `G`. If some `g ∈ G` makes
`g c g⁻¹` a power of `t`, then `a g⁻¹` and `b g⁻¹` are affine maps, with the same multiplier, and `B` is an affine image of `A`. This is after
L. Babai, "Isomorphism problem for a class of point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1.
So the proof has to conjugate `c` to a power of `t` in `G`. It does so in three moves: block systems (section 3), uniform maps (section 4), translations (section 5).

## 3. A common chain of block systems

A *full cycle* is a permutation that moves all the `N` points in one cycle. The orbits of the powers of a full cycle `c` are its *block systems*. `Aligned H c c' M`
says that a conjugation of `c'` in the group `H` makes the orbits of `c'^M` equal to those of `c^M`.

**The cyclic step** (`CyclicStep N`, `BCICyclicStep`). *Let `c` and `c'` be two full cycles of `N` points in a group `H`, and `ℓ` the largest prime of `N`. Then `Aligned H c c' (N/ℓ)`:
the subgroups of order `ℓ` of `⟨c⟩` and `⟨c'⟩` have the same orbits, after a conjugation in `H`.*

**The chain** (`exists_chain`, `BCIBlockChain`). Order the levels `p_0, p_1, …` so that `p_1 < p_2 < ⋯` are the odd primes of `n`, and `p_0` is 4, 2 or absent. The step for `N = n` gives common blocks
of `ℓ` points. The group that keeps them acts on the `n/ℓ` blocks, and the step for `n/ℓ` gives the next blocks, and so on. In the end all the block systems of `c'` with `p_l p_{l+1} ⋯` points are those of `c`.

**The two sides** (`exists_webIso_orbKeep`, `BCIOfCyclicStep`). The chain is made on the notes, in the group of the first components of `G`. Then it is made on the blocks, in the group of the second components of the elements of `G` that
keep all the block systems found on the notes. So nothing is lost on the notes.

*For the web of a chord less is enough.* At the top level `N = n` the step is needed only for the groups of symmetries of webs, and only for chords not yet known to be affine images of each other (`WebStep n`, `isBCI_of_webStep`).

## 4. Uniform maps

Write a note as its coordinates `x = (x_0, x_1, …)`, `x_i ∈ Z_{p_i}` (Chinese remainder theorem). An *`m`-fibre* is the set of the points with given coordinates before the level `m`. After section 3, `c` carries `m`-fibres to `m`-fibres for each `m`, on both sides.
A map is *uniform* when, moreover, the coordinate `i` of the image of `x` is `μ x_i + ν`, with `μ` invertible, and `μ`, `ν` depending only on the coordinates of `x` before `i` (`Uniform`, `BCIUniform`).

**Proposition** (`exists_uniform_of_layered`, `BCILayeredUniform`). *A conjugate of `c` in `G` is uniform on both sides.* One level at a time: the power of `c` that keeps the `i`-fibres and has order `p_i` is moved by Sylow's theorem into a `p_i`-group that holds the matching translation.
On `q` points, `q` prime, a `q`-group that holds a translation has only translations. On 4 points a 2-group may have more, but its elements with one cycle are translations. What commutes with an invertible translation is affine.

## 5. From a uniform symmetry to a translation

Now `c` is a uniform symmetry of the web, with one cycle on the notes and one on the blocks. The *row* of `A` at the position `d` and the level `m` is the part of `A` in the `m`-fibre of `d`. It *sees* a level `l` when it is not constant in the coordinate `l`.
`Nstar A l` is the set of the positions whose row at the level `l` sees `l`. As `A` has no period, it is not empty.

1. **Lemma T** (`sees_map_iff`, `BCIWebRows`). *A uniform symmetry carries rows that see `l` to rows that see `l`.* If a row does not see `l`, a translation of the coordinate `l` keeps it, and so does its image.
2. **Lemma S** (`eq_of_row_shift`, `BCIWebRows`, with `BCISliceShift`). *Let a uniform symmetry add `a` to the coordinate `j` of a note fibre and `a'` to that of a block fibre joined to it by a row that sees `j`. If its multiplier is 1 at each later level that the row sees, then `a = a'`.* Otherwise, by Sylow's theorem for the prime `p_j`,
   the row would be kept by a translation of the coordinate `j`.
3. **Telescoping** (`rho_eq_of_nstar`, `BCITelescoping`). Let `cnt i = p_0 ⋯ p_{i−1}`. The power `c^{cnt i}` keeps each `i`-fibre and adds to the coordinate `i` a number `rho ≠ 0`, that depends on the fibre. *It is the same on a note fibre and on a block fibre joined by a row that sees `i`.*
4. **The class step** (`exists_rho_const`, `BCIClassStep`, `BCIResidueGlue`, `BCILevelStep`). *A conjugation that keeps the `i`-fibres makes `rho` one constant, on the notes and on the blocks.* The values of `rho` are in the cyclic group of the units of `Z_{p_i}`. One prime `q` is removed from their order at a time, with products of the *slips* `(+k) c^{−k}`:
   - **Lemma Tr**: averaging the slips makes the power of `rho` in question constant if `q` is not a prime of an earlier level, and otherwise a function of the coordinate of `q` alone;
   - **Lemma Q**: in the second case another power of a slip is used on each residue modulo `q`, at the levels where this keeps the web. If the earlier level is 4, two such steps are made, modulo 4 and modulo 2.
5. **Up the levels** (`Good.exists_conj_pow_eq_shift`, `BCIRegularConj`). If `c` is `x ↦ x + 1` before the level `i` and `rho` is constant, a conjugation and a power of `c` make it `x ↦ x + 1` at the level `i` too.
6. **The level 4** (`exists_flip`, `BCIFlip`). On the classes modulo 4, `c` adds a unit `r` on the notes and `r'` on the blocks, and `r' = −r` can happen (there are examples on 20 notes). Then the web has a symmetry that keeps the classes of the notes and changes the sign of those of the blocks. A conjugation by it makes `r' = r`.

The result (`exists_conj_pow_eq_shift`): *a power of `c`, with exponent prime to `n`, is conjugate to `t` in `G`.* With section 2 this proves that `B` is an affine image of `A`. ∎

*Why this does not prove too much.* On 24 = 8·3 notes section 4 fails: on 8 points a 2-group with `y ↦ y + 1` can have other full cycles, such as `y ↦ 5y + 1`. On 18, 25, 27 and 36 notes a level would be 9, 25 or 27: the statement on `q`-groups fails, and a non-zero translation need not be invertible.

## 6. The cyclic step, where it is proved

**6.1 `N < ℓ²`, and powers of a prime** (`cyclicStep_of_lt_sq`, `cyclicStep_prime_pow`, `BCICyclicStepSylow`). Let `u = c^{N/ℓ}` and `u'` be the elements of order `ℓ`. By Sylow's theorem, after a conjugation, they are in one `ℓ`-group `Q ≤ H`.
If `N < ℓ²`, an orbit of `Q` has a power of `ℓ` points, less than `ℓ²`, so `ℓ` points: the orbits of `u`, of `u'` and of `Q` are the same. If `N` is a power of `ℓ`, take `c` and `c'` themselves in `Q`. A central element of order `ℓ` of `Q` has the orbits of `u` and those of `u'`.

**6.2 With a partition kept by `H`** (`BCICyclicStep`, `BCICyclicStepBlocks`). The parts are the orbits of `c^M` and of `c'^M` for one `M`.
- *If `ℓ` divides the size `d` of a part*, `CyclicStep d` makes the step in one part after the other. At each part one works in the group that keeps what was obtained before (`exists_step_partwise`).
- *If `ℓ` divides `M`*, the step for the group on the `M` parts gives common parts of `ℓd` points (`exists_step_quotient`), and `CyclicStep (ℓd)` ends as above.

So for `N = ℓm` with `m < 2ℓ` and `ℓ ∤ m`, all the numbers met are below `ℓ²`, except when there are `ℓ` parts of `m` points. This case is `BlockStep ℓ m` (6.3), and `exists_step_of_blocks` gathers the three.

**6.3 `ℓ` blocks of `m` points** (`BCIBlockStep`, with the groups on one block in `BCIBlockDegree`).

> **Proposition.** *Let `ℓ < m < 2ℓ`, `m` not a power of a prime, and, if `m = ℓ + 2`, `ℓ + 1` not a power of a prime. Then the step holds for `ℓ` blocks of `m` points.*

*Setting.* Let `u = c^m`, `z = c^ℓ`, and `w`, `z'` in the same way for `c'`. After a conjugation and a change of generator, `u` and `w` have order `ℓ`, are in one `ℓ`-group `P ≤ H`, and move the blocks in the same way. The elements `z`, `z'` turn each block in one cycle; `u` commutes with `z` and `w` with `z'`.
Let `K` be the group of the elements of `H` that keep each block, and `v = w u⁻¹ ∈ K ∩ P`. If `v = 1` there is nothing to prove. Let `v ≠ 1`. Then on each block `K` induces a transitive group `Γ` with an element `a` of order `ℓ`.

*Facts on `Γ`.* As `m < 2ℓ`, `ℓ²` does not divide `m!`: an `ℓ`-group on a block has order 1 or `ℓ`, and `a` is one cycle of length `ℓ` with `m − ℓ` fixed points.
- (F1) *`Γ` is primitive*: a partition with parts of `b` points, `1 < b < m`, has less than `ℓ` parts, of less than `ℓ` points, so `a` would be the identity. *It is 2-transitive*, by a theorem of Jordan (H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.2), as the elements that fix the fixed points of `a` are transitive on the others.
- (F2) *If `x, y ≠ 1` are in `Γ`, some conjugate of `y` does not commute with `x`.* Otherwise the centraliser of the normal subgroup generated by `y` is a normal subgroup `≠ 1`. In a 2-transitive group this makes a commutative regular normal subgroup, and `m` a power of a prime.
- (F3) *A normal subgroup `M ≠ 1` of `Γ` has all its elements of order `ℓ`*, because `ℓ` divides the order of `M`. For `m = ℓ + 1` this is a theorem of Tau Ceti. For `m = ℓ + 2`, it is that theorem for the stabiliser of a point, on `ℓ + 1` points. For `m ≥ ℓ + 3`, `a` has three fixed points or more, so `Γ` contains the
  alternating group (Jordan; Wielandt, Theorem 13.9), which is simple.
- (F4) *Some element of `Γ` normalises `⟨a⟩` and does not commute with `a`.* Otherwise, by Burnside's transfer theorem, `Γ` has a normal subgroup of index `ℓ` and of order prime to `ℓ`. It is 1 by (F3), and `Γ`, with `ℓ` elements, is not transitive.

*First case: some element `≠ 1` of `K` is the identity on a block.* Take a set `S` of blocks, as small as possible, such that some element `≠ 1` of `K` moves only points of the blocks of `S`. If `S` met one of its images by a power of `u` in a set smaller than `S` and not empty, commutators given by (F2) would be `≠ 1` and move only the common blocks.
So the images are disjoint or equal to `S`, and as `ℓ` is prime `S` is one block. By (F3), for `k ∈ K ∩ P`, the map equal to `k` on one block and to the identity elsewhere is in `K`. Let `h` be `w^i u^{−i}` on the block `i`, `0 ≤ i < ℓ`. Then `h ∈ K` and `h u h⁻¹ = w`.

*Second case: `K` is faithful on each block.* We show that `v ≠ 1` is impossible. Here `K ∩ P = ⟨v⟩` has order `ℓ`, so `u` and `w` commute with `v`.
- *`m ≥ ℓ + 3`.* The groups `⟨z, v⟩` and `⟨z', v⟩` induce at least the alternating group on a block `B`. As `K` is faithful on `B`, both contain the group `A_B` of the elements of `K` that are even on `B`. So `u` and `w` commute with `A_B`, and `v = w u⁻¹` too. Only the identity commutes with all even permutations: `v = 1`.
- *`m = ℓ + 1` or `ℓ + 2`.*
  1. By (F4) for `⟨z, v⟩`, some `n ∈ ⟨z, v⟩` normalises `⟨v⟩` and does not commute with `v`; it commutes with `u`. In the same way some `n' ∈ ⟨z', v⟩` does this and commutes with `w`.
  2. *`w` commutes with every `k ∈ K` that commutes with `v`.* On a block, `k` is a power of `v` on the cycle of `v`, and keeps the set of its one or two fixed points. So `k²` is a power of `v`, and `k^ℓ` is the identity or exchanges the two fixed points. In the second case `w k^ℓ w⁻¹` does the same, so it is `k^ℓ`. As `ℓ` is odd, `k` is a product of powers of `k²` and `k^ℓ`.
  3. Let `s = n⁻¹ v n v⁻¹`, a power of `v`, `s ≠ 1`. As `w = v u`, `w n w⁻¹ = v n v⁻¹ = n s`.
  4. Let `n' n n'⁻¹ = n k`. The automorphisms of a cyclic group commute, so `k` commutes with `v`, and with `w` by 2. Conjugate by `w`: `n' n s n'⁻¹ = n s k`, so `n' s n'⁻¹ = s`. As `ℓ` is prime, `n'` commutes with `v`: contradiction. ∎

**6.4 Twelve points** (`cyclicStep_twelve`, `BCICyclicStepTwelve`).
- *`H` keeps a partition*: 6.2, and `BlockStep 3 4`. Here 4 is a power of a prime, and the proof is another one (`blockStep_three_four`, `BCICyclicStepThree`). With `v ≠ 1` as above, some `q ∈ K` of order 3 on each block commutes with `u` and `w`. On four points, a word in a 4-cycle and `q` inverts `q`: this gives `m` that commutes with `u` and `m'` that commutes with `w`, both inverting `q`.
  The elements of `K` that commute with `q` are powers of `q` on each block, so they commute with each other and `m` inverts them. With `s = m⁻¹ m'` one finds `s⁻² u s² = w`.
- *`H` is primitive.* It is 2-transitive (Burnside–Schur), and a 12-cycle is odd. After a conjugation `x = c⁴` and `y = c'⁴` are in one 3-group, which has an orbit of three points. There `y = x^{±1}`. So `x` and `y` have the same orbits, or some `v` of order 3 in `H` fixes three points. In that case `H` has an element of order 11, conjugate to its inverse because `H` has an odd element. So `H` has the 11
  reflections `j ↦ i − j` of 11 points. A finite check on the 5768 permutations of order 3 that fix three given points (`BCITwelveCycles`, about 40 s) finds a cycle of length 2, 3, 5 or 7 in `H`. By Jordan's theorem `H` has all the permutations, and `c`, `c'` are conjugate.

**6.5 Solvable groups, any `N`** (`stepIn_of_isSolvable`, `BCICyclicStepSolvable`). Take a smallest partition kept by the solvable group `H`. The group of a part is primitive and solvable, with a full cycle, so the part has `d` points with `d` a prime or 4 (`KnownResults/GroupTheory/GroupAction/SolvableRegularCyclic.lean`).
If `ℓ | d`, 6.2 with `CyclicStep d`. If not, induction for the solvable group on the parts, then `CyclicStep (ℓd)`: `d < ℓ`, or `ℓd = 12`.

## 7. The numbers, and the general case

**Separated primes** (`isBCI_of_separatedPrimes`). Suppose that each prime `ℓ ≥ 5` of the admissible number `n` is larger than each divisor of `n` made of smaller primes. Then each divisor of `n` is below the square of its largest prime, or divides 12, so the cyclic step holds for all of them.

**`n = ℓm` with `ℓ < m < 2ℓ`** (`isBCI_of_blockStep`). Here `ℓ ≥ 5` is the largest prime of `n`, and `m` has separated primes. The proper divisors of `n` have the cyclic step. For `n` itself, let `K` be a group of symmetries of the web of `A`, seen on the notes, that holds the translation.
- *`K` keeps a partition.* 6.2, with `BlockStep ℓ m`.
- *`K` is primitive.* It is 2-transitive (Burnside–Schur), so all intervals occur the same number `λ` of times in `A`: it is a *difference set* (`exists_isDifferenceSet`, `BCIPrimitive`), and `|A|(|A| − 1) = λ(n − 1)`. If the only difference sets on `n` notes have at most one note or at least `n − 1`, then `A` and `B` are affine images of each other because they have the same size.

*Difference sets* (`KnownResultsPaperLib/Combinatorics/Additive/CyclicDifferenceSets.lean`). There are only the trivial ones when `n − 1` is prime (30, 84, 132, 182, 380), and on 70, 154, 165 and 195 notes. For these four the sizes left by the count are 24, 18, 41 and 97, and their complements.
- *70 and 154, `n = 2w`.* On the even notes, let `F(x)` be the indicator of `A` at `x` minus the one at `x + w`. Its correlations are 16 at 0 and 0 elsewhere. A translate of `F` is constant on the orbits of `x ↦ 2x` in `Z_w` (multipliers, `KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`), its sum is `±4`, and it is `±1` on 16 points. For `w = 35` the sizes of the orbits exclude this. For `w = 77` they leave one form, and its correlation at 7 is 9, not 0.
- *165.* A translate of `A` is kept by `x ↦ 31x`, so the number `d` of its notes in a class modulo 15 is 0 or 1 modulo 5, and `(d − 1)(d − 5) ≥ 0`. The sum over the classes is `141 − 6·41 + 5·15 = −30`.
- *195.* `7⁶ ≡ −1` modulo 65. Let `E(x)` be the number of notes of `A` in the class `x` modulo 65. The correlations of `E − 3` are 196 and 147, multiples of 7, so the values of `E − 3` are multiples of 7 (`KnownResults/Combinatorics/Additive/SelfConjugatePrime.lean`). So `E = 3` everywhere, and `A` would have 195 notes.

**Every admissible number, given one theorem** (`BCIOfSolvable`). A subgroup `F` of `G` *controls* the full cycles of `G` when each of them is conjugate in `G` to one in `F`. `G` is *minimal* when no proper subgroup does. M. Muzychuk, "On the isomorphism problem for cyclic combinatorial objects", Discrete Math. 197/198 (1999), 589–606, Theorem 1.8, p. 593:
*a minimal group is solvable*. Given this, let `F` be a minimal group that controls the full cycles of `H`. Conjugates of `c` and `c'` are in `F`, which is solvable, and 6.5 gives the step. The theorem is a hypothesis in Lean (`MinimalSolvable`), never an axiom. `scripts/bci_minimal_groups.cpp` tests its content on examples.

*Why it is not proved here.* Its proof uses the classification of finite simple groups, through a list of primitive groups with a full cycle (G. A. Jones, "Cyclic regular subgroups of primitive permutation groups", J. Group Theory 5 (2002), 403–407). Axiom Math's formalisation has the classification, but the way from there to such a list was not found in any Lean library searched: it needs the
subgroups of small index of each simple group.

## 8. What is left up to 200

For these three numbers the primitive case is no obstacle: 59 and 139 are prime, and on 105 notes the sizes 40 and 65 are excluded as for 195, with `5³ ≡ −1` modulo 21. What is missing is on partitions:

| `n` | missing | why the proofs above do not apply |
|---|---|---|
| 60 | 5 blocks of 12 points; 30 points | an element of order 5 can have two cycles on a block |
| 105 | 7 blocks of 15 points | an element of order 7 can have two cycles on a block |
| 140 | 7 blocks of 20 points; 70 points | the same, and a primitive group on 70 points is not excluded |

"30 points" and "70 points" are `CyclicStep 30` and `CyclicStep 70`, for the groups on parts or on sets of parts: these are not groups of webs, so difference sets say nothing on them directly.
