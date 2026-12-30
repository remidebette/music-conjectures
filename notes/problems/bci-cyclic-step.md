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
| the whole conjecture | the list of the primitive groups with a full cycle (section 7) | `bciNoteClockConjecture_of_primitiveFullCycle` (`BCIMinimalSolvable`) |
| the whole conjecture | the classification of finite simple groups, the orders of the sporadic ones, and a bound on the orders of 2-transitive groups (section 7) | `bciNoteClockConjecture_of_classification` (`BCIChevalleyLie`) |
| the whole conjecture | the classification of finite simple groups alone | `bciNoteClockConjecture_of_classificationStatement` (in the separate project [`join/`](../../join/README.md), which CI does not build) |
| `p`, `2p`, `4p`, `pq` notes; `pqr` with `pq < r`; `4pq` with `5 ≤ p`, `4p < q`; `12p` with `p ≥ 13` | none | `BCINumbers` |
| 30, 70, 84, 132, 154, 165, 182, 195, 220, 231, 260, 273, 286, 380 notes | none | `BCINumbers` |
| 105 notes | none | `isBCI_105` (`BCINumbers`; `BCIBlockStepFifteen`, section 6.3) |
| 60 and 140 notes | none | `isBCI_60`, `isBCI_140` (`BCIFourPQ`, section 8) |
| 210 notes | none | `isBCI_210` (`BCITwoTen`, section 9) |

These are all the admissible numbers up to 300. With no hypothesis, the first one left is 308 (section 10).

The proof uses, from libraries: Sylow's theorems and Burnside's transfer theorem (Mathlib); theorems of Jordan on primitive groups
(Mathlib and Tau Ceti); the Burnside–Schur theorem (Axiom Math's CFSG formalisation, copied in `CFSG/`); PaperLib's definition of a
difference set (AI-written, agent-reviewed). No classification of finite simple groups is used, except through the hypotheses of the fourth to seventh lines.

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

So for `N = ℓm`, when each divisor of `m` other than `m` is less than `ℓ`, and `ℓ ∤ m`, all the numbers met are below `ℓ²`, except when there are `ℓ` parts of `m` points. This case is `BlockStep ℓ m` (6.3), and `exists_step_of_blocks` gathers the three.

**6.3 `ℓ` blocks of `m` points** (`BCIBlockStep`, with the groups on one block in `BCIBlockDegree`, and `BCIBlockStepFifteen` for 15 points).

> **Proposition.** *Let `ℓ` be a prime and `m > ℓ` not a power of a prime. Suppose that `m < 2ℓ`, or that `ℓ = 7` and `m = 15`. Then the step holds for `ℓ` blocks of `m` points: if `H` keeps the partition in the orbits of `c^ℓ`, and these are the orbits of `c'^ℓ`, then `Aligned H c c' m`.*

In both cases (D) *each divisor of `m` other than `m` is less than `ℓ`*, so `ℓ ∤ m` and `m < ℓ²`. Also `ℓ ≥ 5`.

*Setting.* Let `u = c^m`, `z = c^ℓ`, and `w`, `z'` in the same way for `c'`. After a conjugation and a change of generator, `u` and `w` have order `ℓ`, are in one `ℓ`-group `P ≤ H`, and move the blocks in the same way. The elements `z`, `z'` turn each block in one cycle; `u` commutes with `z` and `w` with `z'`.
Let `K` be the group of the elements of `H` that keep each block, and `v = w u⁻¹ ∈ K ∩ P`. If `v = 1` there is nothing to prove. Let `v ≠ 1`. As `m < ℓ²`, an element of an `ℓ`-group has cycles of 1 or `ℓ` points on a block: there it has order 1 or `ℓ`. As `v` is not the identity on some block, one of its conjugates by the powers of `u` is not the identity on a given block. So on each block `K` induces a transitive group `Γ` with an element `a` of order `ℓ`.

*Remark (R).* If a permutation of order 1 or `ℓ` keeps a partition with less than `ℓ` parts, of less than `ℓ` points each, it is the identity: it keeps each part, then each point.

*Facts on `Γ`.* Here `Γ` is any group on one block with an element `a` of order `ℓ` and one that turns the block in one cycle.
- (F1) *`Γ` is primitive*, by (D) and (R). *It is 2-transitive*, by the theorem of Burnside and Schur, as `m` is not a prime.
- (F2) *If `x, y ≠ 1` are in `Γ`, some conjugate of `y` does not commute with `x`.* Otherwise the centraliser of the normal subgroup generated by `y` is a normal subgroup `≠ 1`. In a 2-transitive group this makes a commutative regular normal subgroup, and `m` a power of a prime.
- (F3) *A normal subgroup `M ≠ 1` of `Γ` contains all the elements of `Γ` of order `ℓ`.*
  - *If `m < 2ℓ` and `m ≥ ℓ + 3`*, `a` is one cycle of length `ℓ` with three fixed points or more, so `Γ` contains the alternating group (Jordan; H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.9), which is simple. So `M` contains it, and it contains all the elements of odd order.
  - *If `ℓ = 7`, `m = 15` and 49 divides `|Γ|`*, the same: `Γ` has a subgroup `S` of order 49, which is commutative. Let `S` move the point `x`. The orbit of `x` has 7 points, and the elements of `S` that fix `x` fix it. Let `g ≠ 1` be one of them. It moves at most 8 points, so it is one cycle of 7 points with 8 fixed points.
  - *In the other cases `ℓ²` does not divide `|Γ|`, and it is enough that `ℓ` divides `|M|`*, by Sylow's theorem. Suppose that it does not. Let `p` be a prime divisor of `m`, with `p = 5` if `ℓ = 7`. Let `S` be a Sylow `p`-subgroup of `M`. By Frattini's argument `Γ = M N(S)`, where `N(S)` is the normaliser of `S` in `Γ`. So `ℓ` divides `|N(S)|`, and some `a'` of order `ℓ` normalises `S` and permutes its orbits.
    As `Γ` is primitive, `M` is transitive. The orbits of `S` have a power of `p` points; not 1, as otherwise `S` is in the stabiliser of a point in `M`, whose index `m` is a multiple of `p`; and not `m`. So there are at most `m/p < ℓ` orbits. A power of `p` that is less than `m`, and not less than `ℓ`, can only be `ℓ`, or `ℓ + 1` when `m = ℓ + 2` (for `ℓ = 7` and `m = 15`, the powers of 5 less than 15 are 1 and 5). But `p` divides `m`, so it is not `ℓ`, and it does not divide `ℓ + 1` when `m = ℓ + 2`.
    So the orbits have less than `ℓ` points, and `a' = 1` by (R): contradiction.
- (F4) *If `ℓ²` does not divide `|Γ|`, some element of `Γ` normalises `⟨a⟩` and does not commute with `a`.* Otherwise, by Burnside's transfer theorem, `Γ` has a normal subgroup of index `ℓ` and of order prime to `ℓ`. It is 1 by (F3), and `Γ`, with `ℓ` elements, is not transitive.
- (F5) *Suppose that `ℓ²` does not divide `|Γ|`, and that `m ≤ ℓ + 2`, or `ℓ = 7` and `m = 15`. If `k, k' ∈ Γ`, equal or not, commute with `a` and are not powers of `a`, then `k k'` is a power of `a`.*
  - *If `m ≤ ℓ + 2`*, `k` is a power of `a` on the cycle of `a`, and `k` permutes the one or two fixed points of `a`. So `k` is a power of `a` times the exchange of the two fixed points, and so is `k'`.
  - *If `ℓ = 7` and `m = 15`*, `a` has 1 or 8 fixed points. It does not have 8: it would be one cycle of 7 points, and `Γ` would contain the alternating group, whose order is a multiple of 49. So `a` has two cycles of 7 points. It is enough that *`k` exchanges them if it is not a power of `a`*. If it does not, multiply `k` by a power of `a` so that it fixes a point `x` of one cycle, and so all this cycle. It is a power of `a` on the other one, and it fixes the last point. So `k⁷ = 1`. If `k ≠ 1`, `k` is not a power of `a`, as it fixes `x`; so `⟨a, k⟩` has 49 elements: excluded.

*First case: some element `≠ 1` of `K` is the identity on a block.* Take a set `U` of blocks, as small as possible, such that some element `≠ 1` of `K` moves only points of the blocks of `U`. If `U` met one of its images by a power of `u` in a set smaller than `U` and not empty, commutators given by (F2), on a common block, would be `≠ 1` and move only the common blocks.
So the images are disjoint or equal to `U`, and as `ℓ` is prime `U` is one block. By (F3), for `k ∈ K ∩ P`, the map equal to `k` on one block and to the identity elsewhere is in `K`. Let `h` be `w^i u^{−i}` on the block `i`, `0 ≤ i < ℓ`. Then `h ∈ K` and `h u h⁻¹ = w`.

*Second case: `K` is faithful on each block.* We show that `v ≠ 1` is impossible.
- *`m ≤ ℓ + 2`, or `ℓ = 7`, `m = 15` and 49 does not divide `|K|`* (`eq_of_faithful`). Here `K ∩ P = ⟨v⟩` has order `ℓ`, so `u` and `w` commute with `v`.
  1. By (F4) for `⟨z, v⟩`, some `n ∈ ⟨z, v⟩` normalises `⟨v⟩` and does not commute with `v`; it commutes with `u`. In the same way some `n' ∈ ⟨z', v⟩` does this and commutes with `w`.
  2. *`w` commutes with every `k ∈ K` that commutes with `v`.* This is clear if `k` is a power of `v`. If not, neither are `k⁻¹` and `w k w⁻¹`, which commute with `v` too. By (F5) `k²` is a power of `v`, and `w k w⁻¹ = s k` with `s` a power of `v`. So `k² = w k² w⁻¹ = s² k²`, `s² = 1`, and `s = 1` as `ℓ` is odd.
  3. Let `s = n⁻¹ v n v⁻¹`, a power of `v`, `s ≠ 1`. As `w = v u`, `w n w⁻¹ = v n v⁻¹ = n s`.
  4. Let `n' n n'⁻¹ = n k`. The automorphisms of a cyclic group commute, so `k` commutes with `v`, and with `w` by 2. Conjugate by `w`: `n' n s n'⁻¹ = n s k`, so `n' s n'⁻¹ = s`. As `ℓ` is prime, `n'` commutes with `v`: contradiction.
- *`ℓ + 3 ≤ m < 2ℓ`* (`eq_of_faithful_of_large`). Again `K ∩ P = ⟨v⟩`, and `u` and `w` commute with `v`. The groups `⟨z, v⟩` and `⟨z', v⟩` induce at least the alternating group on a block `B`. As `K` is faithful on `B`, both contain the group `A_B` of the elements of `K` that are even on `B`. So `u` and `w` commute with `A_B`, and `v = w u⁻¹` too. Only the identity commutes with all even permutations: `v = 1`.
- *`ℓ = 7`, `m = 15` and 49 divides `|K|`* (`eq_of_faithful_fifteen`). By (F3), on each block `K` induces at least the alternating group.
  1. *Let `y` be a point, `J = K_y` its stabiliser in `K`, and `B` a block. Then `J` fixes exactly one point of `B`.* The index of `J` in `K` is 15, and `|K|` is `15!` or `15!/2`, so 49, 11 and 13 divide `|J|`. On `B`, `J` is faithful. An element `e ∈ J` of order 13 is one cycle on `B`, with two fixed points `p`, `q`. If the `J`-orbits of `p` and of `q` both meet the cycle of `e`, `J` is transitive on `B`, and primitive by (R) with 11 in the place of 7; as `11 + 3 ≤ 15 < 2·11` and `J` has an element of order 11, it contains the alternating group of `B`,
     and its index in `K` is at most 2: excluded. So one of these two orbits is in `{p, q}`. If it is not one point, both orbits are `{p, q}`, and a subgroup of order 49 of `J` fixes `p` and `q`. This is impossible: 49 does not divide `13!`. For the same reason `J` does not fix two points of `B`.
  2. So `x ∼ y` when `K_x = K_y` is an equivalence relation, and each class has exactly one point in each block (if `K_y` fixes `x`, `K_y ≤ K_x`, and they have the same order). As `H` normalises `K`, it permutes the classes.
  3. On the 15 classes, `z` is one cycle, and `u` commutes with `z`, so `u` is a power of `z` there. As `u⁷ = 1` and 7 is prime to 15, `u` keeps each class. In the same way `w` does. So `v = w u⁻¹` keeps each class and each block, and `v = 1`. ∎

**6.4 Twelve points** (`cyclicStep_twelve`, `BCICyclicStepTwelve`).
- *`H` keeps a partition*: 6.2, and `BlockStep 3 4`. Here 4 is a power of a prime, and the proof is another one (`blockStep_three_four`, `BCICyclicStepThree`). With `v ≠ 1` as above, some `q ∈ K` of order 3 on each block commutes with `u` and `w`. On four points, a word in a 4-cycle and `q` inverts `q`: this gives `m` that commutes with `u` and `m'` that commutes with `w`, both inverting `q`.
  The elements of `K` that commute with `q` are powers of `q` on each block, so they commute with each other and `m` inverts them. With `s = m⁻¹ m'` one finds `s⁻² u s² = w`.
- *`H` is primitive.* It is 2-transitive (Burnside–Schur), and a 12-cycle is odd. After a conjugation `x = c⁴` and `y = c'⁴` are in one 3-group, which has an orbit of three points. There `y = x^{±1}`. So `x` and `y` have the same orbits, or some `v` of order 3 in `H` fixes three points. In that case `H` has an element of order 11, conjugate to its inverse because `H` has an odd element. So `H` has the 11
  reflections `j ↦ i − j` of 11 points. A finite check on the 5768 permutations of order 3 that fix three given points (`BCITwelveCycles`, about 40 s) finds a cycle of length 2, 3, 5 or 7 in `H`. By Jordan's theorem `H` has all the permutations, and `c`, `c'` are conjugate.

**6.5 Solvable groups, any `N`** (`stepIn_of_isSolvable`, `BCICyclicStepSolvable`). Take a smallest partition kept by the solvable group `H`. The group of a part is primitive and solvable, with a full cycle, so the part has `d` points with `d` a prime or 4 (`KnownResults/GroupTheory/GroupAction/SolvableRegularCyclic.lean`).
If `ℓ | d`, 6.2 with `CyclicStep d`. If not, induction for the solvable group on the parts, then `CyclicStep (ℓd)`: `d < ℓ`, or `ℓd = 12`.

## 7. The numbers, and the general case

**Separated primes** (`isBCI_of_separatedPrimes`). Suppose that each prime `ℓ ≥ 5` of the admissible number `n` is larger than each divisor of `n` made of smaller primes. Then each divisor of `n` is below the square of its largest prime, or divides 12, so the cyclic step holds for all of them.

**`n = ℓm`, with `ℓ < m < 2ℓ` or `n = 7·15`** (`isBCI_of_blockStep`). Here `ℓ ≥ 5` is the largest prime of `n`, larger than each divisor of `m` other than `m`, and `m` has separated primes. The proper divisors of `n` have the cyclic step. For `n` itself, let `K` be a group of symmetries of the web of `A`, seen on the notes, that holds the translation.
- *`K` keeps a partition.* 6.2, with `BlockStep ℓ m`.
- *`K` is primitive.* It is 2-transitive (Burnside–Schur), so all intervals occur the same number `λ` of times in `A`: it is a *difference set* (`exists_isDifferenceSet`, `BCIPrimitive`), and `|A|(|A| − 1) = λ(n − 1)`. `B` is one too, with the same numbers (`isDifferenceSet_of_webIso`). If the only difference sets on `n` notes have at most one note or at least `n − 1`, then `A` and `B` are affine images of each other because they have the same size. On 273 notes there are others, and they are all affine images of each other or of the complement (`affineDifferenceSets_273`).

*Difference sets* (`KnownResultsPaperLib/Combinatorics/Additive/CyclicDifferenceSets.lean`). There are only the trivial ones when `n − 1` is prime (30, 84, 132, 182, 380), and on 70, 105, 154, 165 and 195 notes. For these five the sizes left by the count are 24, 40, 18, 41 and 97, and their complements.
- *70 and 154, `n = 2w`.* On the even notes, let `F(x)` be the indicator of `A` at `x` minus the one at `x + w`. Its correlations are 16 at 0 and 0 elsewhere. A translate of `F` is constant on the orbits of `x ↦ 2x` in `Z_w` (multipliers, `KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`), its sum is `±4`, and it is `±1` on 16 points. For `w = 35` the sizes of the orbits exclude this. For `w = 77` they leave one form, and its correlation at 7 is 9, not 0.
- *165.* A translate of `A` is kept by `x ↦ 31x`, so the number `d` of its notes in a class modulo 15 is 0 or 1 modulo 5, and `(d − 1)(d − 5) ≥ 0`. The sum over the classes is `141 − 6·41 + 5·15 = −30`.
- *105.* `5³ ≡ −1` modulo 21. Let `E(x)` be the number of notes of `A` in the class `x` modulo 21. The correlations of `E` are 100 at 0 and 75 elsewhere, multiples of 5, so the values of `E` are multiples of 5 (as for 195). A class has 5 notes, so `E` is 0 or 5 everywhere, and the sum of its squares is `5·40 = 200`, not 100.
- *195.* `7⁶ ≡ −1` modulo 65. Let `E(x)` be the number of notes of `A` in the class `x` modulo 65. The correlations of `E − 3` are 196 and 147, multiples of 7, so the values of `E − 3` are multiples of 7 (`KnownResults/Combinatorics/Additive/SelfConjugatePrime.lean`). So `E = 3` everywhere, and `A` would have 195 notes.

*Difference sets on 220, 231, 260, 273 and 286 notes* (`CyclicDifferenceSetsTwo.lean`, same folder). The sizes left by the count, up to half of the notes, are 73 for 220; 46, 70 and 115 for 231; 112 for 260; 17 for 273; 76, 96 and 115 for 286.
- *220.* `7⁵ ≡ −1` modulo 44. As for 195, each class modulo 44 would have 5 notes, 220 in all.
- *260.* `2⁶ ≡ −1` modulo 65. The numbers `E` of notes in the classes modulo 65 are even; the correlations of `E/2` are 64 and 48, so `E/2` is even too. So `E` is 0 or 4, and the sum of its squares would be `4·112 = 448`, not 256.
- *286, `n = 2·143`.* With `F` as for 70, the square of the sum of `F` is `k − l`, which is 56, 64 or 69. 56 and 69 are not squares. For 64, a translate of `F` is constant on the orbits of `x ↦ 2x`, of 1, 12, 10, 60 and 60 elements, and no part of these sizes adds up to 64.
- *231 with 46 notes.* A translate is kept by `x ↦ 37x`, and `37 ≡ 1` modulo 3. So the numbers of notes in the classes modulo 77, from 0 to 3, are constant on nine orbits. Their sum is 46 and the sum of their squares 64, which has no solution.
- *231 with 115 notes.* The three classes modulo 3 have odd numbers of notes, `2e + 1`, with `∑ e = 56` and `∑ e² = 1055`. But `e² − e` is even.
- *231 with 70 notes.* Let `D(y, t)` be the number of notes in the class of `(y, t)` in `Z_11 × Z_7`, from 0 to 3. Its correlations are 112 and 63, multiples of 7, and `7⁵ ≡ −1` modulo 11, but 7 divides 77. Take the moments `M_i(y) = ∑_t D(y, t) tⁱ` modulo 7. The sum over `s` of `s^{2i}` times the correlation at `(d, s)` is, by the binomial formula, `±C(2i, i) ∑_y M_i(y + d) M_i(y)` once the moments before `i` vanish. So `M_0, …, M_3` vanish one after the other (`dvd_moment_of_dvd_correlations`). Seven numbers from 0 to 3 with these four moments zero are equal. So `D` does not depend on `t`, and its correlation at `(0, 1)` would be 112, not 63.
- *273 with 17 notes.* A translate is a union of orbits of `x ↦ 2x`. The sizes of the orbits and the intervals 1, 3 and 5 leave twelve such unions, all multiples of one of them: a line of the projective plane over the field with 16 elements (J. Singer, "A theorem in finite projective geometry and some applications to number theory", Trans. Amer. Math. Soc. 43 (1938), 377–385).

**Every admissible number, given one theorem** (`BCIOfSolvable`). A subgroup `F` of `G` *controls* the full cycles of `G` when each of them is conjugate in `G` to one in `F`. `G` is *minimal* when no proper subgroup does. M. Muzychuk, "On the isomorphism problem for cyclic combinatorial objects", Discrete Math. 197/198 (1999), 589–606, Theorem 1.8, p. 593:
*a minimal group is solvable*. Given this, let `F` be a minimal group that controls the full cycles of `H`. Conjugates of `c` and `c'` are in `F`, which is solvable, and 6.5 gives the step. The theorem is a hypothesis in Lean (`MinimalSolvable`), never an axiom. `scripts/bci_minimal_groups.cpp` tests its content on examples.

**That theorem, from a list of groups** (`BCIMinimal`, `BCIMinimalBlocks`, `BCIMinimalSolvable`). For the numbers of the conjecture, Lean proves it from
the list of the primitive groups with a full cycle: G. A. Jones, "Primitive permutation groups containing a cycle", Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160. On `n` points, `n` not a prime, such a group contains all the even
permutations, or it lies between `PGL(d, q)` and `PΓL(d, q)`, with `n = (q^d − 1)/(q − 1)`. The hypothesis in Lean (`PrimitiveFullCycle n`) keeps only the
order from the second case: it divides that of `PΓL(d, q)`. For `n = 1` it is trivially true. The proof follows Muzychuk's, pp. 598–602.

Let `G` be minimal on `N` points, with a full cycle `c`. It is solvable by induction on `N`. Take a partition kept by `G`, with parts (*blocks*) of the
least size `k > 1`. They are the cycles of `c^(N/k)`. The *kernel* `K` is the group of the elements of `G` that keep each block. The group that `G`
induces on the set of blocks is minimal too (`IsMinimal.quotient`), so solvable, and it is enough that `K` is solvable. The group of one block is
primitive with a full cycle, and the groups of all the blocks are conjugate under `c`.
- *`k = 4`.* `K` is solvable, as the permutations of 4 points are.
- *`k` is a prime.* The elements of `K` that commute with `c^(N/k)` form a normal subgroup of `G`. This is by Sylow's theorem, and by minimality, as its
  normaliser controls the full cycles. So `K` acts on each block by affine maps, and is solvable (`IsMinimal.isSolvable_partKer`).
- *Other `k`, the order divides that of `PΓL(d, q)`.* By Zsigmondy's theorem (Tau Ceti) some prime `r` divides `k`, and `r²` does not divide the order of
  the group of a block. The exception, 63 points, is not a number of the conjecture. By Sylow's theorem, `G` keeps the partition in the cycles of
  `c^(N/r)` (`IsMinimal.le_orbKeep_of_not_sq_dvd`). Its parts have `r < k` points: a contradiction.
- *Other `k`, all the even permutations of a block.* Let `r` be an odd prime divisor of `k`, and `c'` another full cycle of `G`. On each block
  `c^(N/r)` and `c'^(N/r)` are products of `k/r ≥ 2` cycles of `r` points, so an even permutation conjugates one to the other. An element of `K` does so
  on all blocks at once: this is by induction on the blocks, as the alternating group is simple. So `G` keeps the partition in the cycles of
  `c^(N/r)`: the same contradiction.

*Down to the simple groups* (`BCISimpleGroups`). The proof uses less than the list: some prime divides `n` and divides the order of the group only once
(`PrimitivePrimeOnce n`), or the group contains all the even permutations. A primitive group with a full cycle, `n` not a prime, is 2-transitive
(Burnside–Schur). By a theorem of Burnside (Tau Ceti), it then has a normal subgroup that is elementary abelian and regular, or simple with trivial
centraliser. The first is impossible for the numbers of the conjecture above 4. So the conjecture follows from the classification of finite simple groups
(Tau Ceti's statement, a hypothesis) and one statement on each simple group of its list (`SimplePrimeOnce`). It is proved for the alternating groups
(`BCIAlternating`), for `PSL(d, q)` (`BCIPSLTwo` for `d = 2`, `BCIPSL` for `d ≥ 3`), for `PSp(2m, q)` (`BCISymplectic` for `q` odd, `BCISymplecticEven` for `q` even), for `PSU(N, q)`, `N ≥ 3` (`BCIUnitaryLie`), and, from two more hypotheses, for the sporadic ones (`BCISporadic`), for all the other groups of Lie type, by one argument and a separate one for the small fields and the Tits group ([bci-lie-type-argument.md](bci-lie-type-argument.md), `BCIChevalleyLie`, `BCIChevalleySmall`, `BCITwistedLie`, `BCITwistedTwo`, `BCITwistedSmall`, `BCITrialityTwo`, `BCISuzukiRee`, `BCIReeF4Family`, `BCITitsGroup`). So no statement on a group of Lie type is left as a hypothesis (`bciNoteClockConjecture_of_classification`).

*State, family by family.* The rows are the constructors of Tau Ceti's index of the classification, `CFSGIndex`, in the ranges it uses. No row of Lie type is a hypothesis of `bciNoteClockConjecture_of_classification`.

| constructor of `CFSGIndex` | groups | state in Lean | statement (file) |
|---|---|---|---|
| `cyclic p` | cyclic, of prime order | no statement needed: the normal subgroup is not commutative | `bciNoteClockConjecture_of_lie_of_sporadic` (`BCIAlternating`) |
| `alternating m`, `m ≥ 5` | `A_m` | proved | `simplePrimeOnce_alternatingGroup` (`BCIAlternating`) |
| `sporadic s` | the 26 sporadic groups | proved from two hypotheses, `SporadicOrders` and `SporadicOrderBound`; both are proved in the separate project [`join/`](../../join/README.md) | `simplePrimeOnce_sporadic` (`BCISporadic`), `sporadicOrders`, `sporadicOrderBound` (`join/BCIJoin/`) |
| `lie (A r q)` | `PSL(r + 1, q)` | proved, all of them | `simplePrimeOnce_lie_A` (`BCIPSL`) |
| `lie (twistedA r q)` | `PSU(r + 1, q)` | proved, all of them | `simplePrimeOnce_lie_twistedA` (`BCIUnitaryLie`) |
| `lie (B 2 q)` | `PSp(4, q)` | proved, all of them | `simplePrimeOnce_lie_B_two_all` (`BCISymplecticEven`) |
| `lie (B r q)`, `r ≥ 3` | orthogonal, dimension `2r + 1`; for `q` even it is `PSp(2r, q)` | proved, all of them | `simplePrimeOnce_lie_B` (`BCIChevalleyLie`; for `q` even, `simplePrimeOnce_psp_two` in `BCISymplecticEven`) |
| `lie (C r q)`, `r ≥ 3`; the index has `q` odd only | `PSp(2r, q)` | proved, all of them | `simplePrimeOnce_lie_C` (`BCISymplectic`) |
| `lie (D r q)`, `r ≥ 4` | orthogonal, dimension `2r` | proved, all of them | `simplePrimeOnce_lie_D` (`BCIChevalleyLie`) |
| `lie (twistedD r q)`, `r ≥ 4` | orthogonal, dimension `2r` | proved, all of them | `simplePrimeOnce_lie_twistedD` (`BCITwistedLie`, with `BCITwistedTwo` and `BCITwistedSmall` for `q = 2`) |
| `lie (E6 q)`, `lie (E7 q)`, `lie (E8 q)` | exceptional | proved, all of them | `simplePrimeOnce_lie_E6`, `_E7`, `_E8` (`BCIChevalleyLie`) |
| `lie (F4 q)` | exceptional | proved, all of them | `simplePrimeOnce_lie_F4` (`BCIChevalleyLie`) |
| `lie (G2 q)` | exceptional | proved, all of them | `simplePrimeOnce_lie_G2` (`BCIChevalleyLie`) |
| `lie (twistedE6 q)`, `lie (trialityD4 q)` | twisted exceptional | proved, all of them | `simplePrimeOnce_lie_twistedE6`, `simplePrimeOnce_lie_trialityD4` (`BCITwistedLie`, with `BCITrialityTwo` for `³D₄(2)`) |
| `lie (suzuki m)`, `lie (reeG2 m)` | Suzuki groups `Sz(q)`, Ree groups `²G2(q)` | proved, all of them | `simplePrimeOnce_lie_suzuki`, `simplePrimeOnce_lie_reeG2` (`BCISuzukiRee`) |
| `lie (reeF4 m)` | Ree groups `²F4(q)`, `q > 2` | proved, all of them | `simplePrimeOnce_lie_reeF4` (`BCIReeF4Family`) |
| `lie tits` | Tits group `²F4(2)'` | proved | `simplePrimeOnce_lie_tits` (`BCITitsGroup`) |

*The identifications.* The index has the groups `PSp(2r, q)`, `r ≥ 3` and `q` even, under `B r q`. That these are the same groups is proved in `KnownResults/GroupTheory/SpecificGroups/ChevalleyTypeBCSimple.lean`, with the special isogeny from type `B` to type `C` in characteristic 2.
Tau Ceti does not identify its groups `B r q`, `q` odd, `D r q` and `twistedD r q` with groups of matrices; the proofs here use their root groups instead.

*Towards the statement on each simple group `T`* (a plan, but for `PSL(d, q)`, `PSp(2m, q)`, `PSU(N, q)`, the alternating and the sporadic groups; only what is named here as a Lean statement is in Lean, in `BCISimpleGroupOrders` if no other file is given). Let `G` be 2-transitive on
`n` points, with a full cycle `c` and `T` as normal subgroup with trivial centraliser.
- If a prime `p` with `n < 2p` divides the order of `T`, then `n` is `p`, `p + 1` or `p + 2`, or `G` contains all the even permutations
  (`simplePrimeOnce_of_prime_dvd_card`; Jordan's theorem).
- `T` of Lie type in characteristic `p`, `p` not a divisor of `n`: the stabiliser of a point in `T` contains a Sylow `p`-subgroup, so it is in a proper
  parabolic subgroup (Tits). A primitive prime divisor `r` of the largest factor `q^e − 1` of the order of `T` divides the order of no proper parabolic
  subgroup, nor the number of outer automorphisms. So `r` divides `n`, and only once the order of `G`. The exceptions to Zsigmondy's theorem are treated apart.
- `T` of Lie type in characteristic `p`, `p` odd and a divisor of `n`, `u = c^(n/p)` in `T`: a plan only. `u` fixes no point.
  - Two steps are in Lean (`BCIFrattini`), for any group with a full cycle and `p` dividing `n` only once: the Frattini subgroup of a `p`-group of permutations
    fixes a point (`exists_forall_mem_frattini_apply_eq`), so `u` has no conjugate in the Frattini subgroup of a Sylow `p`-subgroup of `T`; and a `p`-group that contains `u` and commutes
    with `c^p` has order `p` (`IsFullCycle.card_eq_of_commute_pow`).
  - By theorems of Steinberg and Lang on the automorphisms of `T`, the second step makes `u` a root element of the centraliser of `s`, the part of `c` of order prime to `p`.
    Then `u` is conjugate into the Frattini subgroup, but for `PSL(2, q)`, `PSL(3, q)`, `PSU(3, q)`, `PSp(4, q)` and `G2(3^f)` with a graph automorphism.
  - There, with `q = p^f`, `n` is `pf`, `2pf`, `2pf`, `pfd` with `d` a divisor of `p − 1` or `p + 1`, and `12f`. The least number of points is larger, but for `PSL(2, 9)` on 6 points, which is `A_6`;
    for `PSp(4, p)` and `G2(3)`, `n(n − 1)` does not divide the order of `G`.
- The same with `u` not in `T`: `u` is then a field automorphism, or a triality for `p = 3`, and the order of `c` is compared with the least number of points. A plan only.
- `T = PSL(2, q)`, `q = p^f`: proved in Lean with no hypothesis (`simplePrimeOnce_pslTwo`, `BCIPSLTwo`). Three steps.
  - *The automorphisms* (`exists_eq_conjGL_mul_mapAut`, `KnownResults/GroupTheory/SpecificGroups/PSLTwoAutomorphisms.lean`; O. Schreier and B. L. van der Waerden, 1928): each one is the conjugation by a matrix `g` after an automorphism `σ`
    of the field. After a conjugation it carries `u(x)`, upper with 1 on the diagonal, to `u(α(x))`, and the lower ones to lower ones. The relation between them gives `γ(zy²) = γ(z)γ(y)²` for `γ = α/α(1)`, and as each element of the field is a square or a difference of two squares, `γ` is multiplicative.
  - *`n` is large*: the diagonal matrices permute the characters of the group of the `u(x)`, and `n` is at least the number of characters trivial on some stabiliser. So `n ≥ (q + 1)/2`, and `n ≥ q` for `q` even (`card_squares_lt`).
  - *`n` is small*: let `c` act by `(g, σ)`, `e` the order of `σ` and `q = k^e`. Then `c^e` is the conjugation by a matrix `B` with trace and determinant in the field with `k` elements. The powers of `B` are combinations of `B` and 1 over this field, so one of the first `k + 1` is scalar, and `n ≤ e(k + 1)`.
    For `e ≥ 2` only `n = 6` is left, with `q` = 4 or 9. For `e = 1`, `n` is `q + 1`, `(q + 1)/2` or `q − 1`. In the first two cases a prime `r` for which `p` has order `2f` divides `n`, and the order of `G` only once. In the last one `n(n − 1)` does not divide `q(q² − 1)f`.
- `T = PSL(d, q)`, `d ≥ 3`, `q = p^f`: proved in Lean with no hypothesis (`simplePrimeOnce_psl`, `BCIPSL`). Suppose that the square of each prime of `n` divides the order of `G`.
  - *The automorphisms* (`exists_eq_conjGL_mul_mapAut_or`, `KnownResults/GroupTheory/SpecificGroups/PSLAutomorphisms.lean`): the conjugation by a matrix `g`, after an automorphism `σ` of the field and possibly the inverse transpose.
    Their number divides `2 |SL(d, q)| f` (`card_mulAut_dvd_two_mul`).
  - *`n` is large* (`card_pow_le_of_rankOne_ne`, `BCIPSLDegree`): the transvections with one centre have `q^(d−1) − 1` characters other than the trivial one, all conjugate, so `n ≥ q^(d−1)`.
  - *`p` divides `n`*, but for `(d, q) = (6, 2)` (`dvd_card_of_primitive`). Let `r` be a prime of `q^d − 1` and of no `q^i − 1`, `0 < i < d` (Bang and Zsigmondy). As `r²` does not divide `n`, `r` divides the order of the stabiliser of
    each point. An element of order `r` keeps no subspace, so a stabiliser that contains all the transvections with one axis is the whole group. These form a `p`-group, which then has no fixed point.
  - *The orders of the matrices* (`BCIPSLOrders`, `KnownResults/FieldTheory/Finite/ReciprocalOrder.lean`), from the degrees of the irreducible factors of the characteristic polynomial. Let `e` be the order of `σ`, and `q = k^e`.
    Without the inverse transpose, `n < e k^d`. This excludes `e ≥ 2`. For `e = 1` and `p` odd, `n < q^(d−1)`. For `e = 1` and `p = 2`, `c^(q−1)` is in `T` and is an odd permutation, which is impossible as `T` is simple.
    With the inverse transpose, `n` is even. If `σ² = 1`, `c²` is an isometry of a bilinear or of a hermitian form, and its order is about `q^(d/2)` at most, up to small factors.
  - *Small cases* (`BCIPSLArithmetic`): the bounds leave finitely many `(d, q)`. For these, no `n` between the bounds has `n(n − 1)` and the squares of its primes dividing the order of `Aut T`.
- `T = PSp(2m, q)`, `m ≥ 2`, `q = p^f` odd: proved in Lean with no hypothesis (`simplePrimeOnce_psp`, `BCISymplectic`). The proof uses neither the full cycle nor a bound on `n`.
  Suppose that the square of each prime of `n` divides the order of `G`. For a vector `v`, let `P v` be the image in `T` of the group of the transvections with centre `v`.
  - *The groups `P v`* (`BCISymplecticSylow`): a Sylow `p`-subgroup `U` of the symplectic group fixes a vector `v`. The transvections with centre `v` are the centre of `U`, up to scalars, and they are commutators of elements of `U`.
    So conjugation by any element of `G` permutes the groups `P v`.
  - *A prime `r`* for which `p` has order `2mf` (Bang and Zsigmondy). An element of `G` of order `r` that keeps one `P v` commutes with `T` (`commute_of_map_conj_eq`, `BCISymplecticAutomorphisms`), so it is 1.
    As `G` is the product of `T` and of the normaliser of `P v`, `r` does not divide the index of `T` in `G`. So `r` divides the order of the stabiliser of each point in `T`.
  - *A point fixed by some `P v`*: `U` has an orbit of 1 or `p` points, as `p²` does not divide `n`, and the commutators of `U` fix them (`IsPGroup.exists_forall_commutator_smul_eq`).
  - *The end* (`mem_of_irreducible`, `BCISymplecticSets`): the stabiliser of this point has the transvections with one centre and an element of order `r`, which keeps no subspace. So it has all the transvections, and it is the whole group.
- `T = PSp(2m, q)`, `m ≥ 2`, `q = 2^f ≥ 4`: proved in Lean with no hypothesis (`simplePrimeOnce_psp_two`, `BCISymplecticEven`). With `q` odd, these are all the groups `B_2(q)`.
  The plan is that for `q` odd, with `r` a prime for which 2 has order `2mf`, but two of its steps fail for `q` even. They are replaced in `BCISymplecticEvenGroup`.
  - *`r` does not divide the index of `T` in `G`* (`not_dvd_index_range_of_two`). The graph automorphism of `PSp(4, q)` does not permute the groups `P v`. But `G` permutes the Sylow 2-subgroups. One of them, `U`, fixes a vector `v`,
    and an element of its centre is determined by its value at one vector, so the centre has fewer than `q^(2m)` elements. If an element of order `r` normalises `U`, it commutes with its centre.
    So it commutes with the elements of `P v`, and then it permutes the groups `P u`, which are conjugate in `T`.
  - *A point fixed by some `P v`*. The group of the isometries that fix `v` and act trivially on the vectors orthogonal to `v`, modulo `v`, is commutative, so a larger 2-group is used:
    that group with the transvections with centres in a space `E` orthogonal to `v`, on which the form is 0. It has an orbit of at most 4 points, as 8 does not divide `n`. The commutators of any subgroup of index 2 contain `P v`,
    if `E` is a line and `q ≥ 8` (`symplecticTransvection_mem_of_commutator_mem`), or if `E` is a plane, for which `m ≥ 3` is needed (`symplecticTransvection_mem_of_commutator_mem_of_plane`).
  - *For `PSp(4, 4)`* the orders are enough: `n` divides 60, is at least 17, and `n − 1`, which is 19, 29 or 59, does not divide the order of `G`.
- `T = PSp(2m, 2)`, `m ≥ 3`: proved in Lean with no hypothesis (`simplePrimeOnce_psp_two`, as above; `simplePrimeOnce_of_isometryGroup_of_card_eq_two`). Here the full cycle is used. There is one transvection for each vector.
  - *`G = T`* (`BCISymplecticTwo`). Every automorphism of `T` is inner (`exists_forall_eq_conj`): it maps the centre of a Sylow 2-subgroup to the centre of another one. The elements of such a centre that are not transvections have a conjugate
    such that the product has order 4, and the product of two transvections has order 1, 2 or 3. So the automorphism permutes the transvections, and it gives a permutation of the vectors that keeps the form, whose values are 0 and 1. This one is linear.
  - *`n` is odd.* `T` has no subgroup of index 2, so its elements are even permutations. A full cycle on an even number of points is an odd permutation.
  - *The end* (`eq_top_of_siegelGroup_le`, over any field). A Sylow 2-subgroup fixes a point. The stabiliser has the group of the isometries that fix `v` and act trivially on the vectors orthogonal to `v`, modulo `v`, for some `v`.
    An element of order `r` in the stabiliser moves `v` to vectors that span the space, and the stabiliser has the group of each vector not orthogonal to one of them, then of all the vectors.
  - *For `m = 3`* there is no prime `r`. The order is `2^9 · 3^4 · 5 · 7`, so `n` divides 3, which is too small.
- `T = PSU(N, q)`, `N ≥ 3`, `q = p^f > 2`: proved in Lean with no hypothesis (`simplePrimeOnce_lie_twistedA`, `BCIUnitaryLie`; `simplePrimeOnce_of_isUnitaryGroup`, `BCIUnitary`, for a unitary group given by its properties).
  The proof uses neither the full cycle nor a bound on `n`. Suppose that the square of each prime of `n` divides the order of `G`. The field has `q²` elements. For an isotropic vector `v`, let `Q v` be the group of the
  elements that fix `v` and act trivially on the vectors orthogonal to `v`, modulo `v` (`BCIUnitaryGroup`).
  - *A prime `r`* for which `p` has order `2fM`, `M` the odd one of `N` and `N − 1` (Bang and Zsigmondy). It divides `q^M + 1`, so the number of isotropic vectors other than 0,
    which is `(q^N − (−1)^N)(q^(N−1) + (−1)^N)` (`card_isotropic`, `BCIUnitaryCount`), and so the order of the unitary group.
  - *`r` does not divide the index of `T` in `G`* (`BCIUnitarySylow`): conjugation by an element of `G` permutes the images of the groups `Q v`, and the step for any family below applies.
    So `r` divides the order of the stabiliser of each point in `T`.
  - *A small orbit*: `Q v` has an orbit of 1 or `p` points, or of 4 if `p = 2`. The stabiliser `H` of such a point has the commutators of a subgroup of `Q v` of index 1 or 2.
    So it has all the transvections with centre `v` (`transvection_mem_of_commutator`, `BCIUnitaryStabilizer`); and it meets `Q v` in a subgroup of index less than `q²`.
  - *The end* (`eq_top_of_index_lt`, `BCIUnitaryStabilizer`): an element of order `r` in `H` moves `v` to a vector not orthogonal to `v`. The set of the centres of the transvections of `H` is closed under these
    transvections, and is then the set of all isotropic vectors (`mem_of_forall`, `BCIUnitarySets`). So `H` is the whole group.
  - *For `q = 2`* the last step fails: the stabiliser of a vector that is not isotropic meets `Q v` in a subgroup of index 4. The next item is for these groups.
- `T = PSU(N, 2)`, `N ≥ 4`: proved in Lean for `n > 4` with no other hypothesis (`simplePrimeOnce_lie_twistedA`, as above; `simplePrimeOnce_of_isUnitaryGroup_all`, `BCIUnitaryTwo`).
  - *`N ≥ 5`* (`eq_top_of_flag`, `BCIUnitaryFlag`). A larger 2-group `P` is used: `Q v` with the elements of `Q v₁` that fix `v`, for `v₁` isotropic, orthogonal to `v` and not a multiple of it. As 8 does not divide `n`, the stabiliser `H`
    of some point meets `P` in a subgroup of index at most 4. If `H` is not the whole group, `Q v` already meets all the classes, so `P` keeps the set `D` of the vectors `y` for which `H` has the elements of `Q v` that add `y`.
    Then `D` is the space orthogonal to `v` and `v₁`, and either `H` has all the transvections, or it keeps a line, which the element of order `r` does not.
  - *`N = 4`* (`simplePrimeOnce_of_isUnitaryGroup_four`). There is no prime `r`. If 4 does not divide `n`, either `H` is the whole group or it keeps a totally isotropic space of dimension 1 or 2; counting the 135 isotropic vectors, 9 divides `n`.
    If 4 divides `n`, the orders leave 12, 20, 60, 68, 204, 340 and 1020, and `n − 1` does not divide the order of `G`.
- *One argument for the untwisted groups of rank at least 2, not of type `A`* (in Lean): [bci-lie-type-argument.md](bci-lie-type-argument.md). It uses only that `G` is 2-transitive and `n` almost squarefree. Some groups over the fields with 2, 3 and 4 elements have proofs of their own, in the same note.
- *Another way to the groups of Lie type*, not used. If the order of each automorphism of `T` is less than the index of each proper subgroup, there is no such `G` at all:
  `T` is transitive, so `n` is the index of a subgroup, and it is the order of `c`.
  - *A step for any family* (`not_dvd_index_of_opposite`, `BCIOpposite`, in Lean): let `U` be a Sylow `p`-subgroup of `T`, and `r ≠ p` a prime such that an element of order `r` that normalises `U` commutes with it.
    If the normaliser of `U` permutes a set of conjugates of `U`, a power of `p` in number, each of which generates `T` with `U`, then `r` does not divide the index of `T` in `G`. It is used for the unitary groups (`BCIUnitarySylow`).
  - *What a proof needs, for each family*, with a field of `q = p^f` elements:
    (1) the automorphisms: an inner or diagonal one, after one of the field or of the diagram;
    (2) a lower bound for the index of a proper subgroup;
    (3) an upper bound for the order of an inner or diagonal automorphism, about `(q + 1)^r` times a power of `p`, `r` the rank, and the same over smaller fields for the others (as in `BCIPSLOrders`).
    Since `n` is almost squarefree, the power of `p` counts at most once if `p` is odd, and at most as 4 if `p = 2`.
  - *When `T` has no outer automorphism of order 2*, the parity of the full cycle gives that `n` is odd, as for `PSp(2m, 2)`. So a Sylow 2-subgroup of `T` fixes a point. This is also the case of `E7(2)` and `E8(2)`.
  - *Orthogonal groups* of dimension `N ≥ 7`. For (2), at least about `q^(N−3)`, by the characters of the unipotent radical of the stabiliser of a singular line. For (3), `ReciprocalOrder.lean` gives `4p(q + 1)^(N/2)` at most. (1) is missing.
  - *Exceptional groups.* (2) V. Landazuri and G. M. Seitz, J. Algebra 32 (1974), 418–443, gives more than is needed. (1) R. Steinberg, Canad. J. Math. 12 (1960), 606–615. (3) is the orders of the maximal tori, at most `(q + 1)^r`, and the exponent of a Sylow `p`-subgroup.
  - *In public Lean code*, by its file names and statements: Axiom Math's CFSG and LeanEval-solutions (Apache-2.0) have (1) for the classical groups, in the form of bounds on the outer automorphisms.
    For (2) they have `q^r ≤ 4 m²` for `PSp(2r, q)`, `q^(d−1) ≤ 4 m²` for `PSU(d, q)`, `q^r ≤ 4 m²` for the orthogonal groups of rank `r`, and `m ≥ q/2` for the exceptional ones with `q > 10`, `m` the index.
    These are about the square root of what is needed here, or less. No file on (3) was found.
- `T = A_m`: proved in Lean (`simplePrimeOnce_alternatingGroup`, `BCIAlternating`). Let `m ≥ 9`, and `r` a prime with `m/2 < r ≤ m` (Bertrand). If `r` does not divide `n`, it divides the order of the
  stabiliser of a point. This one either fixes one of the `m` points, and `n = m`, or it is primitive on them. Then Bochert's bound on its index
  (`Maroti.bochert`, `Maroti/`) is more than twice the largest order of a permutation of `m` points, and `n` is such an order. For `m ≤ 8` the orders are enough.
- `T` sporadic: proved in Lean (`simplePrimeOnce_sporadic`, `BCISporadic`) from two hypotheses. `SporadicOrders`: the orders of the 26 groups are those of
  Tau Ceti's table, and each has at most twice as many automorphisms; Axiom Math's formalisation of the classification has both facts, and `join/` puts them in this form (`sporadicOrders`). `SporadicOrderBound`:
  the bound of A. Maróti, *On the orders of primitive groups*, J. Algebra 258 (2002), 631–640, Theorem 1.1, for 2-transitive groups with one of eleven sporadic groups as `T`, `|G| ≤ n(n − 1)(n − 2)(n − 4)⋯`
  but for four Mathieu groups; M. JafariRaviz has a Lean proof of that theorem from the classification, and his part on the sporadic groups, which does not need it, is used in `join/` (`sporadicOrderBound`), so there the conjecture has one hypothesis left, the classification (`bciNoteClockConjecture_of_classificationStatement`). If each prime of `n` divides `|G|` twice, `n` divides `60060`,
  `n(n − 1)` divides `2|T|`, `|T|` divides `n!`, and for the eleven groups `|T|` is at most the bound: only 12 points are left, for `M11` and `M12`.
- 12 points, for any `T`: proved in Lean with no hypothesis (`primitivePrimeOnce_twelve`). If 9 divides `|G|`, an element of order 3 fixes at least three points,
  and `G` has all the permutations (`eq_top_of_two_pretransitive_twelve`).
- For `n` even, no odd power of `c` is in `T` (`IsFullCycle.pow_notMem_of_simple`): it is an odd permutation. So for `p = 2` and `n` even, `c` always acts on
  `T` by an outer automorphism, of even order. If `n = 2m`, `m` odd, the elements of `T` that commute with `c²` form a group of odd order
  (`IsFullCycle.odd_natCard_centralizer`). What is left is to compare `n`, the order of `c`, with the index of a subgroup of `T`. The index is bounded below by a
  count of characters (`MulAction.card_le_of_forall_exists_conj`, `BCIIndexBound`): at least `q^(d−1)` for `PSL(d, q)`. The order of `c` is bounded by twice or four times
  the odd orders in the centraliser of an outer involution. On paper this settles `p = 2` but for small groups, treated by their orders; not in Lean.

*What is not proved here* is the list. It rests on the classification of finite simple groups. Axiom Math's formalisation has the classification, but the
way from there to such a list was not found in any Lean library searched: it needs the subgroups of small index of each simple group.

## 8. 60 and 140 notes

60 = 4·3·5 and 140 = 4·5·7 (`isBCI_60`, `isBCI_140`, `BCIFourPQ`). Here the step is not proved for every group (`CyclicStep 30`, `CyclicStep 70`, `BlockStep 5 12` and `BlockStep 7 20` are not proved without the hypothesis of section 7): it is proved for the groups that come from a web, and the chords where this fails are treated directly.
One proof serves for both numbers, but for one case (parts of two notes): `n = 4pℓ` with `(p, ℓ) = (3, 5)` or `(5, 7)`. What it uses of them: `p < ℓ` are odd primes, every divisor of `4p` other than `2p` and `4p` is less than `ℓ`, `BlockStep ℓ 2p` holds (6.2, 6.3), `4p − 1` is a prime larger than `ℓ` (11, 19), the only difference sets on `4pℓ` notes (59 and 139 are primes) and on `2pℓ` notes (section 7) are the trivial ones, and `w = 2pℓ` satisfies the arithmetic condition of Lemma 9 (`FourPQ`).

**Setting.** Let `A` be a chord on `Z_n`. The *web* of `A` is written here with the points `x ∈ Z_n` and the translates `A + t` (called *lines* here), with `x` on `A + t` when `x − t ∈ A` (this is the web of section 2 for `−A`; nothing changes, as one can replace `A`, `B` by `−A`, `−B`). `R(d)` is the number of lines through `x` and `x + d`, for any `x`; `R(−d) = R(d)`. Let `K` be a group of permutations of the points that come from
symmetries of the web, with `c ∈ K`, where `c` is `x ↦ x + 1`. A *system* of `K` with parts of `j` points is a partition kept by `K`; its parts are the cosets of `MZ_n`, `M = n/j`. They are written `X_i`, `i ∈ Z_M`. `A_r = A ∩ X_r` is the *piece* of `A` in the class `r`; the line `A + t` meets `X_i` in `A_{i−t} + t`.
We suppose that `A` is aperiodic (no translation `≠ 0` keeps it), and `1 < |A| < n − 1`.

**Lemma 5 (pieces)** (`piece_cases`, `BCIMarkedNotes`)**.** *Let `K` have a system with `M` parts of `j` points, where `j − 1` is a prime larger than `M`, and suppose that the stabiliser of `X_0` in `K` is 2-transitive on `X_0`. Then every piece of `A` has 0, 1, `j − 1` or `j` notes.*

*Proof.* Let `s` be a number, and let `e` be the number of classes `r` with `|A_r| = s`. The number of lines through two points `p ≠ q` of `X_0` that meet `X_0` in `s` points is the same for all `p, q`; call it `λ`. Count the pairs `(q, line)` for a fixed `p`: the lines that contain `p` and meet `X_0` in `s` points are `es` in number, so
`es(s − 1) = λ(j − 1)`. If `e ≠ 0`, then `1 ≤ e ≤ M < j − 1`, so the prime `j − 1` divides `s` or `s − 1`, with `0 ≤ s ≤ j`. ∎

In the situation of Lemma 5, call the class `r` *marked* if `A_r` has 1 or `j − 1` notes, and let `a_r` be the only note of `A_r`, or the only point of `X_r` that is not in `A_r`. Let `D` be the set of marked classes. The marked point of the line `A + t` in the part `X_i`, when `i − t ∈ D`, is `t + a_{i−t}`. Symmetries of the web that keep the system carry marked points to marked points.
A point is the marked point of `|D| ≤ M` lines, one for each `r ∈ D`: the line `A + (p − a_r)`.

**Lemma 6 (marked points)** (`not_dvd_of_marked`, `keeps_nsmul_of_marked`, `BCIMarkedNotes`)**.** *In Lemma 5 let `M` be prime and `|D| ≥ 2`. Then `M` does not divide `j`, the differences `a_r − a_{r'}` are multiples of `j`, and the cosets of `jZ_n` are a system of `K`, with parts of `M` points.*

*Proof.* Let `q = j − 1`, a prime.
1. Let `p ∈ X_0`. The stabiliser of `p` in `K` is transitive on the `q` other points of `X_0`, so `q` divides the order of the group that it induces there. So it has an element `z`, of order a power of `q`, that is not the identity on `X_0`. As `M < q`, `z` keeps every part. On a part, which has `q + 1` points, `z` is the identity or has exactly one fixed point.
2. *If `z` fixes a point `x`, it fixes every line with marked point `x`.* The images of such a line by the powers of `z` have the marked point `x`, so there are at most `M < q` of them, and their number is a power of `q`.
3. Let `r ≠ r'` be in `D`. If `z` is the identity on `X_i`, it is on `X_{i + r' − r}`: a point `y` of the second part is the marked point of a line `A + (y − a_{r'})`, whose marked point in `X_i` is fixed; so the line is fixed by 2, and `y` too. As `M` is prime, `z` would be the identity on all the parts, `X_0` included. So `z` has exactly one fixed point in each part. Let `F` be the set of these `M` points.
4. Let `x ∈ F` and `δ = a_{r'} − a_r`. The line `A + (x − a_r)` has the marked point `x`, so it is fixed, and its marked point `x + δ` is fixed. So `F + δ = F`. As `δ` is not 0 modulo `M` and `M` is prime, the multiples of `δ` take the `M` classes modulo `M`. So `F` is a coset of the group generated by `δ`, which has `M` elements: it is `jZ_n`. As `δ ∈ jZ_n` is not a multiple of `M`, `M` does not divide `j`.
5. Two points `x`, `x'` are marked points of one line in two different parts exactly when `x' − x = a_{r'} − a_r` for some `r ≠ r'` in `D`. This relation is kept by `K`, and the equivalence that it generates has the cosets of `jZ_n` as classes. ∎

**Lemma 7 (pairs)** (`exists_isHalfChord`, `BCINotePairs`)**.** *Let `n = 2w` with `w ≡ 2` modulo 4, `w > 2`, `A` as in the setting, and suppose that the only difference sets on `w` notes are the trivial ones. Let `K` have a system with parts of 2 points, `{x, x + w}`, and be 2-transitive on the `w` parts. Then, for one class `r_0` modulo `w`, each other pair `{x, x + w}`
has exactly one note of `A`, and the pair `r_0` has none or two. Also `R(d) = R(d + w)` for every `d` other than `0` and `w`.*

*Proof.* Let `T_s ⊆ Z_w`, `s` = 0, 1, 2, be the set of the pairs with `s` notes of `A`. For two parts `P ≠ Q`, the number of lines that meet both in `s` points depends on `s` only. So `T_s` is a difference set, and `|T_s|` is 0, 1, `w − 1` or `w`. The three numbers have the sum `w`.
- `|T_1| = 0`: `A` is kept by `x ↦ x + w`. Excluded.
- `|T_1| = 1`: one of `T_0`, `T_2` has `w − 1` elements, so `|A|` is 1 or `n − 1`. Excluded.
- `|T_1| = w − 1`: this is the statement on the pairs.
- In every case, the set of the two numbers `R(d)`, `R(d + w)`, for `d ≠ 0, w`, is the same for all `d`, as an element of `K` carries the parts of `0` and `d` to those of `0` and `d'`. So `|R(d) − R(d + w)|` is a constant. Take `d = w/2`: `R(w/2 + w) = R(−w/2) = R(w/2)`. So the constant is 0.
- `|T_1| = w`. Let `g(x) = 1` if `x ∈ A` and `−1` if not; `g(x + w) = −g(x)`. For `d ≠ 0, w`, the sum of `g(x) g(x + d)` over `x` in `Z_n` is `n − 4|A| + 4R(d)`, with the same value for `d + w` and the opposite one, so it is 0; it is twice the sum over `0 ≤ x < w`. So, `0`, `1`, `2` being different modulo `w`,
  `Σ_{0 ≤ x < w} (g(x) + g(x + 1))(g(x) + g(x + 2)) = w`, and each term is a multiple of 4. So `w` is a multiple of 4: excluded. ∎

**60 notes: the pair case.** Let `w = 30`, and let `A` be as in the conclusion of Lemma 7. Replacing `A` by its complement if needed, and by a translate, `r_0 = 0` and the pair `{0, 30}` has no note: `|A| = 29`. Two different classes `P`, `P + d` of pairs are both other than `r_0` for 28 classes `P`, so `R(d) + R(d + 30) = 28`: `R(d) = 14` for `d ≠ 0, 30`, and `R(30) = 0`. Call such a chord a *conference chord*
(the signs `g` below are the first row of a conference matrix of order 30).

**Lemma 8** (`affineEquiv_of_isHalfChord`, `BCIConferenceSixty`)**.** *Any two conference chords on 60 notes are affine images of each other.*

*Proof.* Let `g(x) = 1` for `x ∈ A`, `−1` for `x + 30 ∈ A`, and 0 for the two notes left, which can be taken to be 0 and 30. In the group ring of `Z_60`, with `ε = δ_30`, `gε = −g` and `g g⁻ = 58(δ_0 − ε)`.
1. By the multiplier argument of section 7 with the prime `29` (`exists_sign_mul_eq`, `BCIConference`), `29` divides `σ_29(g) g⁻`. The values of this product are even too: they are sums over `Z_60` of terms that are equal at `x` and `x + 30`. So `σ_29(g) g⁻ = 58G`, with `Gε = −G`. Then `58² G G⁻ = σ_29(g g⁻) g g⁻ = 58² (δ_0 − ε)²`, as `29·30 = 30` modulo 60; so `G G⁻ = 2(δ_0 − ε)`, and the sum of the squares of the values of `G` is 2. As `Gε = −G`, `G = ±δ_s(δ_0 − ε)`.
2. Multiply `σ_29(g) g⁻ = 58G` by `g`: `σ_29(g)(δ_0 − ε) = G g`, that is, `2σ_29(g) = ±2 δ_s g`. So `g(29x) = ±g(x − s')` for some `s'`. Both sides vanish at 0 and 30 only, so `s'` is 0 or 30, and `g(29x) = ±g(x)`, with one sign for all `x`. For `x = 15`, `29·15 = 15` modulo 60, and `g(15) ≠ 0`: the sign is `+`.
3. So `g` is given by the 15 signs `g(1), …, g(15)`. *Finite check:* of these `2^15` functions, 16 have `Σ_x g(x) g(x + d) = 0` for `1 ≤ d ≤ 15`, and they are the functions `x ↦ ±g(tx)` for one of them, with `t` prime to 60. The sign is the translation by 30. ∎

**Lemma 9 (two halves)** (`exists_marked_of_halves`, `BCITwoParts`)**.** *Let `n = 2w` with `w > 2` even and `A` as in the setting (without period, in particular). Let the only difference sets on `w` notes be the trivial ones, and suppose that no `s` with `0 < s < w` has both `w | 2s²` and `w − 1 | 2s(s − 1)`. Let `K` have the system of the two classes `X_0`, `X_1` modulo 2, and let the stabiliser of `X_0` in `K` be 2-transitive on `X_0`. Then
one of the pieces `A_0`, `A_1` has 1 or `w − 1` notes, and the other 0 or `w`.*

*Proof.* Let `k_0`, `k_1` be the numbers of notes of the pieces. The indices `y` below run over the odd elements of `Z_n`, and `s` over the even ones.
1. An element of `K` carries `R(y − x)` to itself: `R(gy − gx) = R(y − x)`. So for `x ≠ x'` in `X_0`, `Σ_{y ∈ X_1} R(y − x) R(y − x')` is a number `β` that does not depend on `x, x'` (use an element of `K` that keeps `X_0`, so `X_1` too). Put `T(s) = Σ_y R(y) R(y − s)`. Then `T(s) = β` for `s ≠ 0`; let `T(0) = β + α`.
2. As 4 divides `n`, `χ(s) = 1` for `s ≡ 0`, `−1` for `s ≡ 2` modulo 4 is well defined on the even elements of `Z_n`, and its sum is 0. So `Σ_s χ(s) T(s) = α`. This sum is also `(U_1 − U_3)²`, where `U_i` is the sum of the `R(y)` for `y ≡ i` modulo 4. As `R(−y) = R(y)`, `U_1 = U_3`. So `α = 0`.
3. So `Σ_y (R(y) − R(y − s))² = 2T(0) − 2T(s) = 0` for every even `s`: `R` has one value `μ` on the odd elements. The number of pairs of notes of `A` with an odd difference gives `wμ = 2k_0k_1`. So `w` divides `2k_0k_1`.
4. *Let `k_0 ≠ k_1`.* The line `A + t` meets `X_0` in `k_0` points if `t` is even, `k_1` if `t` is odd. So the symmetries of the web that keep `X_0` keep the parity of the lines. The number of even lines through 0 and `x` is then the same for all even `x ≠ 0`; it is the number of times that `x` is a difference of two notes of `A_0`. So `A_0`, seen in `2Z_n ≅ Z_w`, is a difference set, and `A_1`, moved by 1, is another one, with the odd lines. So `k_0` and `k_1` are in
`{0, 1, w − 1, w}`. As `w` divides `2k_0k_1`, one of them is 0 or `w`, as `2`, `2(w − 1)` and `2(w − 1)²` are not multiples of `w`. If the other one is also 0 or `w`, `A` is kept by `x ↦ x + 2`: excluded.
5. *Let `k_0 = k_1 = s`.* Then `w | 2s²`. The number of lines through 0 and `x` is a number `λ` for all even `x ≠ 0`, so `λ(w − 1) = 2s(s − 1)`. So `s` is 0 or `w`, and `A` is empty or full: excluded. ∎

For `w` = 30 and 70, `w/2` is squarefree, so `w | 2s²` gives `s = 0`, `w/2` or `w`; and `w − 1` = 29, 69 does not divide `2·15·14 = 420` nor `2·35·34 = 2380`.

**Lemma 10 (two squares)** (`IsHalfChord.exists_sq_add_sq`, `BCINotePairs`)**.** *Let `n = 2w` with `w ≡ 2` modulo 4. If `A` is as in the conclusion of Lemma 7, `w − 1` is a sum of two squares.*

*Proof.* Move `r_0` to 0. Let `g(x) = 1` if `x` is in `A` and `x + w` is not, `−1` if `x + w` is in `A` and `x` is not, and 0 if both are or none is (for `x = 0, w`). So `g(x + w) = −g(x)`, and `Σ_x g(x) g(x + d) = 2(R(d) − R(d + w))` is 0 for `d ≠ 0, w`; for `d = 0` it is `2(w − 1)`. Let `S_i` be the sum of the `g(x)` for `x ≡ i` modulo 4. The sum of the `S_i²` is the sum of
`Σ_x g(x) g(x + d)` over the multiples `d` of 4; `w` is not one, so it is `2(w − 1)`. As `w ≡ 2` modulo 4, `S_2 = −S_0` and `S_3 = −S_1`. So `S_0² + S_1² = w − 1`. ∎

For `w = 70` this is impossible: `69 = 3·23` is 6 modulo 9, and a sum of two squares is not. For `w = 30`, `29 = 25 + 4`, and there are such chords.

**The step** (`webStep_of_fourPQ`)**.** *Let `n = 4pℓ` be 60 or 140, `A` aperiodic with `1 < |A| < n − 1`, and let `c' ∈ K` be another cycle of length `n`. One of the following holds.*
- *(i) Some `h ∈ K` carries the orbits of `c'^{4p}` to those of `c^{4p}`.*
- *(ii) `n = 60`, and `A` or its complement is a conference chord.*
- *(iii) For `M` = 2 or `ℓ`, `K` has the system of the `M` parts of `j = n/M` points; one piece of `A` has 1 or `j − 1` notes, and the others have 0 or `j`.*

*Proof.* If `K` is primitive, `A` is a difference set: excluded. Take a system with parts of `j` points, `1 < j < n`, `j` as small as possible. Then the stabiliser of a part is primitive on it. If `j` is not a prime, it is 2-transitive there, by the theorem of Burnside and Schur, as `c^M` turns the part in one cycle. The parts are the orbits of `c^M` and of `c'^M`.
- `j = ℓe` with `e < ℓ`: (i), one part at a time (6.1).
- `j = 2pℓ`, `M = 2`: Lemma 9 gives (iii).
- `ℓ` does not divide `j`, and `2 < j < 2p`: `M = ℓe` with `e = 4p/j < ℓ`. First on the `M` parts (6.1), which gives parts of `n/e = jℓ` points; then on these, one at a time, as `j < ℓ`.
- `j = 2p`: first on the `2ℓ` parts. This gives 2 parts of `2pℓ` points. They are treated one at a time, in a group that keeps the partition in blocks of `2p` points: 6.2, with `BlockStep ℓ 2p`.
- `j = 2`: `K` acts on the `2pℓ` parts. If this action is not primitive, 6.2 with `BlockStep ℓ 2p` gives the step for `ℓ` there, and then the parts of `2ℓ` points are treated one at a time. If it is primitive, it is 2-transitive, and Lemma 7 applies, as `2pℓ ≡ 2` modulo 4. By Lemma 10 `n` is not 140, and (ii) holds.
- `j = 4p`, `M = ℓ`: `j − 1` is a prime larger than `ℓ`. By Lemma 5 the pieces have 0, 1, `j − 1` or `j` notes. If `D` is empty, `A` is kept by `x ↦ x + ℓ`: excluded. If `|D| = 1`, (iii). If `|D| ≥ 2`, Lemma 6 says that the cosets of `4pZ_n` are a system of `K`, with parts of `ℓ` points. They are the orbits of `c^{4p}` and of `c'^{4p}`: (i) with `h = 1`. ∎

**Lemma 11 (digraphs on a prime number of points)** (`unitOnClasses_of_prime`, `BCIMarkedAffine`)**.** *Let `M` be a prime, `S, S'` sets of elements `≠ 0` of `Z_M`, and `β` a permutation of `Z_M` with `β(r) − β(s) ∈ S ⇔ r − s ∈ S'` for `r ≠ s`. Then `S = tS'` for some `t ≠ 0`.* (This is the case of prime order of a lemma of L. Babai, Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336.)

*Proof.* Let `G` be the group of the permutations `g` of `Z_M` such that `g(r) − g(s) ∈ S' ⇔ r − s ∈ S'` for `r ≠ s`. It contains `ρ: x ↦ x + 1` and `β⁻¹ρβ`, of order `M`. As `M²` does not divide `M!`, the groups that they generate are Sylow subgroups of `G`: for some `g ∈ G`, `g⟨ρ⟩g⁻¹ = ⟨β⁻¹ρβ⟩`. So `γ = βg` has `γργ⁻¹ = ρ^t` with `t ≠ 0`, that is, `γ(x) = tx + γ(0)`. As `γ(r) − γ(s) ∈ S ⇔ r − s ∈ S'`, `S = tS'`. ∎

**Theorem.** *`Z_60` and `Z_140` are BCI, with no hypothesis.*

*Proof.* By section 2 we can suppose that `A` and `B` are aperiodic with isomorphic webs, on a divisor `n'` of `n`. For `n' < n` sections 6 and 7 apply. Let `n' = n`. If `|A| ≤ 1` or `|A| ≥ n − 1`, the chords are affine images of each other.
Section 3 needs the step for the groups of webs at the top level only: the levels below are divisors of `4p`, where `CyclicStep` holds. So it is enough to look at one group `K` of symmetries of the web of `A`, seen on the notes, with `c'` the copy of `c` by the isomorphism (the case of the lines is this one for `−A` and `−B`). If (i) holds there is nothing more to prove. Let (ii) or (iii) hold.
- *(ii).* The isomorphism keeps the number of lines through two points. If `A` is a conference chord, `|B| = 29`, and `R_B` is 0 for one interval `d_0`, and 14 for the 58 other intervals `≠ 0`. As `R_B(−d_0) = 0`, `d_0 = 30`. So each pair `{x, x + 30}` has at most one note of `B`, and `B` is a conference chord. Lemma 8 applies. If the complement of `A` is one, the same holds for the complements.
- *(iii).* (`affineEquiv_of_marked`, `BCIMarkedAffine`.) The two cycles `c` and `c'`, in `K`, have the same system. So the isomorphism carries the classes modulo `M` to the classes modulo `M`; let `α` be the permutation of `Z_M` that it gives. A line and its image meet corresponding parts in the same number of points. So `B` has pieces of the same sizes as `A`: one, `B_{r'}`, of 1 or `j − 1` notes, and the others of 0 or `j` notes.
  After translations, we can suppose that the marked class is 0 for `A` and for `B`, and that the marked point is 0. Let `τ(r) = |A_r|` and `τ'(r) = |B_r|`. The line `A + t` has its marked part at `t`, so its image has its marked part at `α(t)`, and `τ'(α(i) − α(t)) = τ(i − t)` for `i, t ∈ Z_M`. By Lemma 11 there is a `t_0 ≠ 0` in `Z_M` with `τ'(t_0 r) = τ(r)` for every `r ≠ 0`.
  Take `t` prime to `n` with `t ≡ t_0` modulo `M`. Then `B = tA`: the pieces are all or nothing, or the point 0, or all but the point 0. ∎

## 9. 210 notes

210 = 2·3·5·7 (`isBCI_210`, `BCITwoTen`). `BlockStep 7 30` and `CyclicStep 30` are not proved here for every group. As in section 8, the step is proved for the groups that come from a web, and the chords where this fails are treated directly.
The setting and the notation are those of section 8: `n = 210`, `A` aperiodic, `1 < |A| < n − 1`, `K` a group of symmetries of the web that contains `c` and the copy `c'`. On 30, 70, 105 and 210 notes the only difference sets have at most one note or at least `n − 1` (`CyclicDifferenceSetsTwo.lean` for 210, where the count leaves 77 notes: excluded as 70 notes among 231).

**Lemma 12 (large parts)** (`affineEquiv_of_largeParts`, `BCILargeSystem`)**.** *Let `K` have a system with `M` = 2, 3 or 7 parts of `j = n/M` points, and let the stabiliser of `X_0` be 2-transitive on `X_0`. Then `A` and `B` are affine images of each other.*

*Proof.*
- *`M = 7`.* 29 is a prime, and by Lemma 5 the pieces have 0, 1, 29 or 30 notes.
- *`M` = 2 or 3, pieces of different sizes* (`BCILargeParts`). Then `K` keeps the classes of lines too, and each piece is a difference set of `Z_j` after a translation: it has 0, 1, `j − 1` or `j` notes.
- *`M` = 2 or 3, all pieces of `s` notes* (`BCIEqualPieces`). This is impossible. Take `2s ≤ j`. `R` has one value on the even part `X_0` without 0, so `(j − 1)λ = Ms(s − 1)`. On `X_1`, the notes with a given value of `R` are a difference set of `Z_j` after a translation, so `R` has one value `μ` on `X_1` but for one note `d_1` at most, and `(j − 1)μ + R(d_1) = Ms²`.
  As `d_1` is not a period, this leaves `s = 52` for `M = 2`, and `s` = 23 or 24 for `M = 3`, with `Md_1 = 0`. The numbers of notes in the classes modulo 6 then give integers `u`, `v` with `u² + uv + v²` equal to 105 or 70: impossible modulo 25 and modulo 4.
- *The end* (`affineEquiv_of_isTyped`, `BCITypedChords`). So `A` is *typed*: each piece is empty, full, one marked point, or all but one marked point, and the marked points are in one coset of `jZ_n`. `B` is typed too. By the argument of Lemma 11, with the four types as colours, the types of `B` are those of `A` after an affine map of `Z_M`, and `B` is an affine image of `A`. ∎

**Small parts.** Let now `K` have a system with `N` parts of `q` points, `(N, q)` = (105, 2), (70, 3) or (30, 7), and let it be 2-transitive on the parts. Let `u = c^N` and `V = NZ_n`.

1. *Sizes* (`BCIPieceSizes`). The classes where `A` has a given number of notes are a difference set of `Z_N`. So all the pieces but at most one have the same size `s`. If `s` is 0 or `q`, then `A` and `B` are affine images, by the result for `q` notes. Let `0 < s < q`.
2. *A commuting subgroup* (`exists_commuting`, `BCIPartKernel`). Let `P ∋ u` be a Sylow `q`-subgroup of the group of the elements of `K` that keep each part. An element of `P` is a translation in each part, and these translations are the same for all the parts, so `P = ⟨u⟩`. After a conjugation `c'^N ∈ P`, and `c`, `c'` are in the group `C` of the elements that commute with `u`.
   By Frattini's argument the normaliser of `P` is 2-transitive on the parts; `C` is normal in it, with a cyclic quotient of order dividing `q − 1`, which is prime to `N − 1`. So `C` is 2-transitive on the parts.
3. *A graph* (`BCISectionGraph`). Suppose that for some `r ∉ V` the function `v ↦ R(r + v)` on `V` is not constant. It has no period, as `q` is a prime. So `C` keeps a graph `y − x ∈ S`, where `S = −S` has exactly one element in each class modulo `N` other than `V`. The number `c_v` of common neighbours of two notes at the interval `d + v`, `d ∈ S`, depends on `v ∈ V` only, and `Σ c_v = N − 2`.
   If `c_v = 0` for all `v ≠ 0`, `S ∪ {0} = qZ_n`: `C` has `q` parts of `N` points and is 2-transitive on each, and Lemma 12 applies.
4. *The other values of `c_v` do not occur* (`BCISectionCases`, `BCITwoEigenvalues`). Let `ψ ≠ 1` be a character of `V` in a field. The values of `ψ` on `S` give a function `T` on `Z_N` with `T(0) = 0` and `T * T = (N − 1)δ_0 + λT`, where `λ = Σ c_v ψ(v)`. So its character sums are roots `θ_1`, `θ_2` of `x² = λx + N − 1`. Their sum is 0: `mθ_1 + (N − m)θ_2 = 0` for some `0 ≤ m ≤ N`.
   For `N` = 30 and 70 this fails in one of the fields with 211, 421 and 631 elements, unless `c_v = 0` for `v ≠ 0` (a finite check). For `N = 105`, the sum of `T` is an integer root, and `λ` is odd, so `λ` is ±103 or ±5; ±5 is excluded by the sums of `T` over the classes modulo 5; if `λ = −103`, take `S + 105` for `S`.
5. *Constant counts* (`ConstCounts`, `BCIConstantCounts`). There remains the case where `R(r + v)` does not depend on `v ∈ V`, for each `r ∉ V`.
   - *`q` = 2 or 3.* With `u`, `v` from the numbers of notes in the classes modulo `q`, `u²` or `u² + uv + v²` is the number of pieces that are not empty and not full: 104 or 105, or 69 or 70. None of them has this form.
   - *`q = 7`.* An element of `C` whose order on the 30 parts is a power of 5, and that keeps one part, keeps them all. Indeed it keeps a second part. If it moved a class of lines, the pieces cut by the 28 classes of lines that are special for neither part would be 28 translates of one function on `Z_7` with a constant sum, so each translation would occur 4 times. But one of them occurs 5 times, on an orbit of 5 classes of lines.
     So the 5-subgroups of `C` move every part, and have at most 5 elements on the parts. By Sylow's theorem this gives the step for `ℓ = 5` on the 30 parts.

**The step.**
- *On the 30 parts of 7 points* (`webStepOn_210`). If `K` is not primitive on them, 6.2 with `BlockStep 5 6`. If it is, it is 2-transitive (Burnside–Schur), and the points above give the step, or that `A` and `B` are affine images.
- *On the notes* (`webStep_210`). Let `j > 1` be the least size of the parts of a system of `K`. If `j` is not a prime, `K` is 2-transitive on one part (Burnside–Schur).
  - `j = 210`: `A` is a difference set: excluded.
  - `j` = 30, 70, 105: Lemma 12.
  - `j` = 7, 14, 21, 35, 42: one part at a time (6.1, 6.2).
  - `j` = 5, 6, 10, 15: first on the parts, then on parts of `7j` points, with `BlockStep 7 10` and `BlockStep 7 15`.
  - `j` = 2, 3: the same if `K` is not primitive on the `n/j` parts. If it is, it is 2-transitive there, and the points above give affine images. ∎

The levels below are divisors of 6, and the proper divisors of 210 are treated in sections 6 and 7. So `Z_210` is BCI, with no hypothesis. The case left by point 5 for `q = 7` is not empty: a relative difference set with parameters (30, 7, 29, 4) (one note in each class but one) gives such a chord.

## 10. What is left

All the admissible numbers up to 300 are done. With no hypothesis, the first one left is 308 = 4·7·11, then 330, 340 and 357: `BlockStep 11 28` is missing, as the proof of 6.3 needs `m < 2ℓ`. The proofs of sections 8 and 9 use the small list of divisors of 60, 140 and 210; a proof for all numbers is the subject of section 7.
