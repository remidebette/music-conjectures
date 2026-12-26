# Removing the last hypothesis of the BCI theorem in Lean: `CyclicStep`

`bciNoteClockConjecture_of_cyclicStep` (`BCIOfCyclicStep.lean`) proves the whole conjecture of
[`bci-note-clocks.md`](bci-note-clocks.md) from one hypothesis, `CyclicStep N` (`BCICyclicStep.lean`), called
`(M_N)` in [`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md) (the *step note* below). This note says what a
proof of it in Lean would need, route by route, and which note clocks each piece frees.

**Verdict.**
- *For every `N`: not within reach now.* Every known proof goes through the list of primitive groups with a
  regular cyclic subgroup, or an equivalent. Axiom Math's formalisation gives the list of finite simple groups, but
  the way from there to the primitive groups is in no library searched (section 1).
- *For the sizes that come first: within reach, and with no classification.* Up to 200, 12 numbers were left at the start (section 0). Section 3 gives
  an elementary proof of the step for blocks of `ℓ + 1` points. With a counting argument on the web it frees
  **30 and 182, now in Lean with no hypothesis** (`isBCI_30`, `isBCI_182`, `BCIPrimeSucc.lean`).
- *`CyclicStep 12` is proved*, with no classification (section 5). It frees **132 and 156**, and every `12 p` with
  `p ≥ 13` prime (`BCITwelveMul.lean`).
- *The step for `ℓ` blocks of `ℓ + 3` to `2ℓ − 1` points is proved* (section 6, `BCICyclicStepLarge.lean`). With the two others it
  frees **84** (`isBCI_84`).
- *70, 154 and 165 have only the trivial cyclic difference sets* (section 7, `BCIDifferenceSets.lean`), so they are **BCI** too
  (`BCIThreePrimes.lean`).
- *The step for `ℓ` blocks of `ℓ + 2` points is proved* when neither `ℓ + 1` nor `ℓ + 2` is a power of a prime (section 8, `BCICyclicStepAddTwo.lean`). It frees
  **195** (`isBCI_195`, `BCIPrimeAddTwo.lean`). Three numbers up to 200 are left: 60, 105 and 140.
  (`BCIThreePrimes.lean`).
- *For every `N`, the hypothesis is now one published theorem.* The step is proved for every **solvable** group
  (`stepIn_of_isSolvable`, `BCICyclicStepSolvable.lean`), so the conjecture holds given that minimal groups are solvable,
  Muzychuk's Theorem 1.8 (`bciNoteClockConjecture_of_minimalSolvable`, `BCIOfSolvable.lean`; R2 in section 2).

## 0. What is left up to 200

`CyclicStep N` is in Lean for `N < ℓ²` (`ℓ` the largest prime of `N`) and for prime powers. The numbers of the
conjecture up to 200 that these cases do not reach are the following, with the steps each one needs. 30 and 182 are
now proved another way (section 3), 132 and 156 follow from section 5, which proves the step 12, 84 from section 6, 70, 154 and 165 from section 7, and 195 from section 8. The three others keep a
hypothesis: 60 (steps 30 and 60), 105 and 140 (steps 70 and 140).

| `n` | steps not proved | symmetric designs the size allows |
|---|---|---|
| 30 | 30 | none (`n − 1` prime) |
| 60 | 12, 30, 60 | none (`n − 1` prime) |
| 70 | 70 | (70, 24, 8) |
| 84 | 12, 84 | none (`n − 1` prime) |
| 105 | 105 | (105, 40, 15) |
| 132 | 12, 132 | none (`n − 1` prime) |
| 140 | 70, 140 | none (`n − 1` prime) |
| 154 | 154 | (154, 18, 2) |
| 156 | 12 | not needed |
| 165 | 165 | (165, 41, 10) |
| 182 | 182 | none (`n − 1` prime) |
| 195 | 195 | (195, 97, 48) |

The last column lists the `(v, k, λ)` with `v = n`, `2 ≤ k ≤ n/2`, `λ(v − 1) = k(k − 1)`, and `k − λ` a square when `v` is even
(Schützenberger's condition). It says when a chord can have a 2-transitive web group (section 2). It does not say that such
a design, or a cyclic one, exists.

## 1. What the libraries have

Searched: Mathlib, Tau Ceti and PaperLib at the pins of this repository, and AxiomMath/CFSG at commit `a41915e`
(Lean 4.37.0), through GitHub, by file names and code search. A code search can miss a statement.

| needed | found |
|---|---|
| classification of finite simple groups | AxiomMath/CFSG, `CFSG.Certified.classification_finite_simple_groups` (`CFSG/Certified/Classification.lean`); about 12 GB, and a build of the order of a day by its README |
| Burnside–Schur | `CFSG.burnside_schur`, copied here in `CFSG/Permutation/BurnsideSchur/` |
| list of 2-transitive groups, of primitive groups with a regular cyclic subgroup (Jones), Feit's or Kantor's theorems | **not found** in any of them |
| O'Nan–Scott | not found in general; AxiomMath/CFSG has the socle computations for one case (`CFSG/Holt/General/AltRecPrimitiveONanScott.lean`) |
| socle of a 2-transitive group: regular elementary abelian, or simple | Tau Ceti, `GroupTheory/GroupAction/Primitive/MultipleTransitivity.lean` |
| a transitive group with a cycle that fixes one point is 2-transitive | Tau Ceti, `Equiv.Perm.is_two_pretransitive_of_isCycle_mem_of_existsUnique_fixedPoint` (`GroupTheory/Perm/MultipleTransitivity.lean`) |
| Jordan: a primitive group with a `p`-cycle, `p` prime, and three fixed points or more contains the alternating group | Tau Ceti, `alternatingGroup_le_of_isPreprimitive_of_isCycle_mem` (`GroupTheory/Perm/Jordan.lean`); Mathlib has the cases of a transposition and a 3-cycle only |
| on `p + 1` points, not a prime power, each normal subgroup `≠ 1` of a transitive group with an element of order `p` has order divisible by `p` | Tau Ceti, `prime_dvd_natCard_of_normal_of_card_eq_succ` (`GroupTheory/GroupAction/Simple/PrimeSucc.lean`) |
| Burnside's transfer theorem | Mathlib, `GroupTheory/Transfer.lean` |
| Zsigmondy's theorem, Singer cycles | PaperLib (AI-written, agent-reviewed), `NumberTheory/Cyclotomic/Zsigmondy.lean`, `Combinatorics/DifferenceSet/Singer*.lean` |

*The missing link.* From the simple groups to the 2-transitive groups one needs, for each family of simple groups, its
subgroups of small index. AxiomMath/CFSG recognises simple groups from the inside (centralisers, local
subgroups); it does not list their maximal subgroups. For groups with a regular cyclic subgroup one
could ask less, the factorisations with a cyclic factor, but these are not there either. This is the hard core
of every route that aims at all `N`.

## 2. The routes

**R1. Muzychuk's theorem as cited** (step note, 2.3). Lean statement: *a minimal group is solvable* (Theorem 1.8, p. 593),
and the chain of blocks (Theorem 4.9, p. 603). The proof of 1.8 rests on the classification through the list above.
Not feasible now.

**R2. Theorem 1.8 as the only citation** (step note, 10 (a)). **Done**: `(M_n)` for every **solvable** `H`. Pieces:
- Lemma F, a solvable primitive group with a regular cycle has prime degree or degree 4
  (`KnownResults/GroupTheory/GroupAction/SolvableRegularCyclic.lean`; the minimal normal subgroup is from Tau Ceti);
- the smallest blocks have a prime number of points or 4 (`exists_prime_or_four_blocks`), and an induction on the group of
  the blocks alone. It is shorter than Theorem D of the step note: inside the blocks only `CyclicStep d` and
  `CyclicStep (ℓ d)` are used, `d` a prime or 4, and they are known for every group;
- the case `ℓ d = 12`: `cyclicStep_twelve`, section 5.

`CyclicStep` is replaced by the statement of Theorem 1.8 (`MinimalSolvable`), a hypothesis. **It
frees no number:** solvability of the group at hand is what the citation provides.

**R3. By size, from block systems.** By Theorem D, `(M_N)` needs only primitive groups and groups
with `ℓ` blocks of `N/ℓ > ℓ` points. For a web more is true:

- *Primitive groups never matter when `n − 1` is prime.* If the group of the web of a chord `A` on `n` notes is
  primitive, `n` composite, then `A` is a difference set (`exists_diffCount_eq_of_isPreprimitive`, in Lean here), so
  `|A|(|A| − 1) = λ(n − 1)`. If `n − 1` is prime, `|A|` is 0, 1, `n − 1` or `n`: such chords are affine images of each
  other when they have the same size. So at the top level `N = n` the group can be taken imprimitive. This does not apply to the lower levels, where
  the group is a quotient and not the group of a web; for `n = 30` and 182 they are covered by `N < ℓ²`.
- *Blocks of `ℓ + 1` points* need no list: section 3. This gives **30 = 5·6 and 182 = 13·14**, and the top level
  of 132 = 11·12.
- *Blocks of `m'` points with `ℓ + 3 ≤ m' < 2ℓ`*: an element of order `ℓ` of the block group is an `ℓ`-cycle with three fixed points or
  more, so the block group contains the alternating group by Jordan's theorem in Tau Ceti. This is the case of 70 (10 points,
  `ℓ = 7`), 84 (12, 7), 154 (14, 11) and 165 (15, 11). **Done**: section 6.
- *The primitive case for 70, 154, 165:* no cyclic difference set has the parameters of the table. **Done**: section 7.
- *What is left after that:* 60 (12 points, `ℓ = 5`), 140 (20, 7) and 105 (15, 7), where an element of order `ℓ`
  can have two cycles; 195 (15, 13), where a 13-cycle has two fixed points.

*Primitive of degree `d` with a `d`-cycle, for `d` = 6, 10, 12, …:* the list itself is not needed by the argument
above. For the degree 12 see R4.

**R4. `CyclicStep 12`.** It is a lower level of 60, 84, 132 and 156, so it is needed for every group. **Done**: section 5.
A computation on the 211,012 classes of pairs of cycles would not be reasonable in CI. The proof found splits the groups in two:
a group that keeps a partition needs no search, and a primitive group needs a check of 5768 permutations.

## 3. Blocks of `ℓ + 1` points

**Proposition** [in Lean: `exists_conj_eq_of_succ`, `blockStep_succ`]. *Let `ℓ ≥ 5` be prime, `ℓ + 1` not a prime power, `N = ℓ(ℓ + 1)`, and let `H` be a
group of permutations of `N` points with regular cyclic subgroups `⟨c⟩`, `⟨c'⟩` that have a common block system of `H` with `ℓ`
blocks of `ℓ + 1` points. Then some `h ∈ H` carries the orbits of the subgroup of order `ℓ` of `⟨c'⟩` to those of `⟨c⟩`.*

*Proof.* Put `u = c^(ℓ+1)`, `z = c^ℓ`, and `u'`, `z'` for `c'`. Let `K` be the group of the elements of `H` that keep each block. Then
`z, z' ∈ K` are `(ℓ+1)`-cycles on each block, and `u`, `u'`, of order `ℓ`, permute the `ℓ` blocks in one cycle.

1. *Sylow.* After a conjugation in `H`, `u` and `u'` lie in one Sylow `ℓ`-subgroup `P` of `H`. The action on the blocks has Sylow
   `ℓ`-subgroups of order `ℓ`, so, changing the generator `u'`, `u' = v u` with `v ∈ V = P ∩ K`. `V` is a Sylow `ℓ`-subgroup of `K`.
   If `V = 1`, `u' = u`. Let `V ≠ 1`.
2. *On one block.* `V` acts on a block as a group of order 1 or `ℓ`, since `ℓ² ∤ (ℓ+1)!`. As `u` normalises `V` and permutes the blocks in a cycle, the
   order is `ℓ` on every block, and an element of order `ℓ` is an `ℓ`-cycle that fixes one point. The group `G_B` that `K` induces on a
   block `B` is transitive (`z`), so it is 2-transitive.
3. *Two cases.* For a set `S` of blocks let `K_S` be the elements of `K` that are the identity outside `S`; it is normal in `K`. Take `S`
   of least size with `K_S ≠ 1`. By minimality `K_S` acts faithfully on each block of `S`. For `B ∈ S ∩ uS`, `K_S` and `K_{uS}` induce on `B`
   non-trivial normal subgroups of `G_B`. These do not commute: each is transitive, so if they commuted each would be regular, a regular
   normal subgroup of a 2-transitive group, and `ℓ + 1` would be a prime power. Their commutators lie in `K_{S ∩ uS}`, so `uS = S` by
   minimality. The same holds for the powers of `u`. So `S` is all the blocks, or its images by the powers of `u` are disjoint and `S`
   is one block.
4. *`S` is one block `B`.* `K_B` induces a non-trivial normal subgroup of `G_B`, of order divisible by `ℓ` (Tau Ceti's lemma of section 1).
   `K_B` is normal in `K`, so `V ∩ K_B` is a Sylow subgroup of it, of order `ℓ`, and induces on `B` the same group as `V`. Applying
   `u`, this holds for every block: for `x ∈ V`, the map equal to `x` on one block and to the identity elsewhere is in `V`. Fix a
   block `B`, and let `h` be the map equal to `(v u)^i u^(−i)` on `u^i B`, `0 ≤ i < ℓ`. Each of these lies in `V`, so `h ∈ V`. As `u` and `v u` have
   order `ℓ`, `h u h⁻¹ = v u = u'`.
5. *`S` is all the blocks.* `K` is faithful on each block, so `|V| = ℓ`, and `P`, of order `ℓ²`, is commutative. We show `v = 1`. Let `L = ⟨z, v⟩`, and suppose `v ≠ 1`.
   - *Some `m ∈ L` normalises `V` and does not commute with it.* `V` is a Sylow subgroup of `L`. Otherwise, by Burnside's transfer theorem, `L` has a normal
     subgroup `M` of index `ℓ` and order prime to `ℓ`. The order of `z` is prime to `ℓ`, so `z ∈ M`. Let `x` be the point of `B` that `V` fixes. `L_x` is transitive on the
     `ℓ` other points and `M_x` is normal in it, so the orbits of `M_x` on them have one size, which divides `ℓ` and `|M_x|`: `M_x` is trivial on `B`, so `M_x = 1`. So `|M| = ℓ + 1` and
     `M = ⟨z⟩`. `V` permutes the `ℓ` elements `≠ 1` of `M` in one cycle, so they have the same order; as `z` has order `ℓ + 1`, this makes
     `ℓ + 1` prime, against `ℓ ≥ 3`.
   - *`u` commutes with every `g ∈ K` that normalises `V`.* `u` commutes with `z` and `V`, so with `m`. Since `u` commutes with `V`, `g` and `u g u⁻¹` act in the same way on `V`, so
     `u g u⁻¹ = g b` with `b` in the centraliser of `V` in `K`, which is `V` (an `ℓ`-cycle on `ℓ + 1` points is its own centraliser, up to powers). The normaliser of `V` in `K` modulo `V` is commutative, so
     `g m g⁻¹ = m s` with `s ∈ V`. Conjugating by `u`, `g b m b⁻¹ g⁻¹ = m s` too. So `b` commutes with `m`, and `b = 1`.
   - *The same for `u'`,* with `L' = ⟨z', v⟩`: `u'` commutes with `z'`, and with `V`. So `v = u' u⁻¹` commutes with `m`: contradiction. So
     `v = 1` and `u' = u`. ∎

**Consequence** [in Lean: `isBCI_30`, `isBCI_182`]. `Z_30` and `Z_182` are BCI, with no classification of groups. The group of the web on either side is imprimitive or the chord is trivial (section 2). A
block system with blocks of `j` points is used so (step note, section 4): if `ℓ | j`, one block at a time with `(M_j)`; if not, and `jℓ < n`, first on the `n/j` blocks with
`(M_{n/j})`, then one block at a time with `(M_{jℓ})`; if `j = ℓ + 1`, the proposition. All the steps `(M_j)` used are below `ℓ²`.

## 4. Order of work

| milestone | frees, up to 200 | new dependency | estimate |
|---|---|---|---|
| A. The step for `n = ℓ(ℓ + 1)` and a given block system; the proposition of section 3; the web of a chord when `n − 1` is prime | 30, 182 | no | **done** |
| B. blocks of `ℓ + 3` to `2ℓ − 1` points | with C, 84; removes the block case of 70, 154, 165 | no | **done** |
| C. `CyclicStep 12` | 156; with A, 132; with B, 84 | no | **done** |
| D. `(M_n)` for solvable groups (R2) | none; the citation becomes Theorem 1.8 alone | no | **done** |
| E. all `N` | all | the classification, and a list derived from it | not feasible now |

**What comes next.** 60, 105 and 140 need other blocks (end of section 7). In A, the two general lemmas on a given block system (`exists_step_partwise`,
`exists_step_quotient`, `BCICyclicStepBlocks.lean`) are for every `N`; B uses them, and D would.

## 5. `CyclicStep 12`

[In Lean: `cyclicStep_twelve`, `BCITwelveMul.lean`.] Let `c`, `c'` be two cycles of length 12 on 12 points in a group `H`. Some `h ∈ H` makes
the orbits of `x = c⁴` and of `h c'⁴ h⁻¹` equal.

**`H` primitive** (`BCICyclicStepTwelve.lean`).
1. `H` is 2-transitive (Burnside–Schur). `c` is an odd permutation.
2. *Sylow.* After a conjugation, `x` and `y = c'⁴` are in one 3-group `P`. No point is fixed by `P`, so its orbits have 3 or 9 points, and
   one has 3 points, as 9 does not divide 12. On that orbit `y = x` or `y = x⁻¹`. So `v = y x⁻¹` or `v = y x` fixes three points. If `v = 1`, `x` and `y`
   have the same orbits. Otherwise a power of `v`, called `v` again, has order 3.
3. *`H` has all the permutations.* Let `x₀` be one of the three fixed points. The stabiliser of `x₀` is transitive on 11 points, so it has
   an element `w` of order 11. By Sylow's theorem in the group of the even elements of `H`, some odd `g ∈ H` has `g w g⁻¹ = w^m`. If `m⁵ = 1` modulo 11, `g⁵`
   commutes with `w`, so it is a power of `w`, which is even, while `g⁵` is odd. So `m⁵ = −1`, and `g⁵` inverts `w`.
4. Number the points so that `w` (or a power of it) is `j ↦ j + 1` modulo 11, `x₀` is the point 11, and the two other fixed points of `v` are 0
   and 1. Then `H` has the 11 reflections `j ↦ i − j`. *Finite check:* for each of the 5768 permutations `v` of order 3 that fix 0, 1 and 11, some power
   of the product of `v` or `v⁻¹` and a reflection is a cycle of length 2, 3, 5 or 7. By Jordan's theorem `H` contains the alternating group, and it
   has an odd element.
5. So `H` is the symmetric group, where `c` and `c'` are conjugate.

This separates the symmetric group from `M_12`: there an element of order 11 is not conjugate to its inverse, and step 3 uses the odd element.

**`H` keeps a partition.** Blocks of 2, 3 or 6 points follow from the steps below `ℓ²`, as in section 3. For three blocks of 4 points
(`BCICyclicStepThree.lean`), let `u`, `w` be the elements of order 3, in one 3-group `P`, that carry each block to the next, `z`, `z'` the cycles of length 4 on each block, which
commute with `u` and `w`, and `K` the elements of `H` that keep each block. Let `v = w u⁻¹ ≠ 1`.
1. `P ∩ K` is a normal subgroup `≠ 1` of `P`, so it has an element `q ≠ 1` that commutes with `u` and `w`. It has order 3 on each block.
2. On four points a word in a 4-cycle and an element of order 3 inverts the second. So some `m ∈ ⟨z, q⟩` inverts `q` and commutes with `u`, and
   some `m' ∈ ⟨z', q⟩` inverts `q` and commutes with `w`.
3. The elements of `K` that commute with `q` are powers of `q` on each block. So they commute with each other, their cubes are 1, and `m` inverts
   them. `v` and `s = m⁻¹ m'` are among them.
4. From `w (m s) = (m s) w` one gets `u s u⁻¹ = v² s`, and then `s⁻² u s² = v⁴ u = v u = w`. ∎

## 6. `ℓ` blocks of `m` points, `ℓ + 3 ≤ m < 2ℓ`, and 84 notes

[In Lean: `blockStep_of_large`, `BCICyclicStepLarge.lean`, with the facts on one block in `BCILargeBlock.lean`; `exists_step_of_blocks`, `BCICyclicStepBlocks.lean`; `isBCI_84`, `BCITwelveMul.lean`.] Here `ℓ` is a prime and `m` a number with `ℓ + 3 ≤ m < 2ℓ` (so `ℓ ≥ 5`): 7 blocks of 10 or 12 points, 11 blocks of 14 or 15 points.

**Facts on one block.** Let `X` have `m` points and let `G` be a transitive group of permutations of `X` with an element `a` of order `ℓ`.

- (F0) `ℓ²` does not divide `m!`, as `m < 2ℓ`. So an `ℓ`-group on `X` has order 1 or `ℓ`, and `a` is one cycle of length `ℓ`, with `m − ℓ ≥ 3`
  fixed points.
- (F1) *`G` is primitive.* Take a partition kept by `G`, with parts of `b` points, `1 < b < m`. It has `m/b ≤ m/2 < ℓ` parts, so `a` keeps each part; a part has
  `b ≤ m/2 < ℓ` points, so `a` is the identity on it. Then `a = 1`, a contradiction.
- (F2) *`G` contains the alternating group `A`*, by Jordan's theorem (`alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`).
- (F3) *Only the identity commutes with all of `A`*, as `m ≥ 4`.
- (F4) *A normal subgroup `M ≠ 1` of `G` contains `A`.* `M ∩ A` is normal in `A`, which is simple as `m ≥ 5`. If it were trivial, the commutators of `M` and `A`, which are in
  `M ∩ A`, would be 1, and `M = 1` by (F3). So `M` has all the elements of order `ℓ` of `G`: `ℓ` is odd, so they are even.
- (F5) *If `x, y ≠ 1` are in `G`, some conjugate of `y` in `G` does not commute with `x`.* Otherwise `x` commutes with the normal subgroup generated by `y`,
  so with `A` by (F4), and `x = 1` by (F3).

**Proposition.** *Let `H` be a group of permutations of `N = ℓm` points with regular cyclic subgroups `⟨c⟩`, `⟨c'⟩` that have a common block system of `H`
with `ℓ` blocks of `m` points. Then some `h ∈ H` carries the orbits of the subgroup of order `ℓ` of `⟨c'⟩` to those of `⟨c⟩`.*

*Proof.* Put `u = c^m`, `z = c^ℓ`, and `w`, `z'` in the same way for `c'`. Let `K` be the group of the elements of `H` that keep each block. As `ℓ ∤ m`, `u` and `w`
have order `ℓ` and permute the `ℓ` blocks in one cycle; `z` and `z'` are in `K` and are cycles of length `m` on each block. `u` commutes with `z`, and `w` with `z'`.

1. *Sylow*, as in section 3: after a conjugation in `H` and a change of the generator of `⟨u⟩`, `u` and `w` are in one `ℓ`-subgroup `P` of `H` and move the blocks in the same way. So `v = w u⁻¹`
   is in `K ∩ P`. If `v = 1` there is nothing to prove. Let `v ≠ 1`. The conjugates of `v` by powers of `u` show that `K` has, for each block, an element of `P` that is
   not the identity there; by (F0) it has order `ℓ` on that block. The group that `K` induces on each block is transitive (`z`), so (F1) to (F5) apply to it.
2. *Two cases*, as in section 3, step 3, with (F5) in place of the argument on regular normal subgroups: either `K` is faithful on each block, or for each block some element `≠ 1` of `K` moves
   the points of that block only.
3. *The second case*, as in section 3, step 4. The elements of `K` that move the points of one block `B` only induce on `B` a normal subgroup `≠ 1`, so by (F4) they give there all the
   elements of order `ℓ` that `K` induces. So for `k ∈ K ∩ P` the map equal to `k` on one block and to the identity elsewhere is in `K`. Let `h` be equal to `w^i u^(−i)` on the block `u^i B`,
   for `0 ≤ i < ℓ`. Then `h ∈ K`, and `h u h⁻¹ = w` because `u^ℓ = w^ℓ = 1`. So `h⁻¹`, after the conjugation of step 1, is the
   element asked for.
4. *`K` is faithful on each block.* This case cannot happen when `v ≠ 1`. By (F0), `K ∩ P` has order `ℓ`, so it is `⟨v⟩`. `u` normalises it and has order `ℓ`, so it
   commutes with `v`, and `w = v u` does too. Let `L = ⟨z, v⟩` and `L' = ⟨z', v⟩`: `u` commutes with `L` and `w` with `L'`. Let `B` be a block; `v` is not the identity on `B`, as `K` is faithful there. By (F2) for the groups that `L` and `L'` induce
   on `B`, both contain the alternating group of `B`. As `K` is faithful on `B`, the elements of `K` that induce an even permutation on `B` are a subgroup `A_B`, which induces all
   the even permutations of `B` and is contained in `L` and in `L'`.
   So `u` and `w` commute with `A_B`, and so does `v = w u⁻¹`. By (F3) `v` is the identity on `B`, so `v = 1`: contradiction. ∎

Step 4 needs no transfer theorem: here the group `⟨z, v⟩` is large, while for `m = ℓ + 1` it can be small.

**The step for a group that keeps a partition.** *Let `ℓ + 3 ≤ m < 2ℓ`, `m` not prime, and `N = ℓm`, so that `ℓ` is the largest prime of `N`. Let `H` have two cycles `c`, `c'` of length `N` and keep a partition with parts of `j` points, `1 < j < N`. Then
the conclusion of `CyclicStep N` holds for `H`.* The parts are the orbits of `c^M` and of `c'^M`, with `M = N/j`.
- If `ℓ | j`, then `j = ℓe` with `e | m`, `e ≠ m`, so `e ≤ m/2 < ℓ`: one part at a time with `CyclicStep j`, as `j < ℓ²`.
- If `ℓ ∤ j`, then `j | m`. For `j = m`, the proposition. For `j < m`, `j < ℓ`, and `M = ℓ (m/j)` with `m/j < ℓ`: first on the `M` parts with `CyclicStep M`, then on the `m/j` parts of `jℓ` points
  with `CyclicStep (jℓ)`. Both numbers are below `ℓ²`. The second use needs only that `c` and the conjugate of `c'` have the same parts of `jℓ` points, not that `H` keeps them.

For `m` prime, `N < m²` and `CyclicStep N` holds by Sylow's theorem.

**84 notes.** 84 = 7·12, 7 + 3 ≤ 12 < 14, and 83 is prime. The coordinates have the levels 4, 3, 7.
- *Top level.* The step is needed for the group of the web of a chord, not for every group. As 83 is prime, the chord is trivial or that group keeps a partition on each side (section 2), and the step above applies.
- *Lower levels:* `CyclicStep 12` (section 5) and `CyclicStep 4` (a power of a prime).
- *Proper divisors of 84* as numbers of notes need `CyclicStep d` for `d` = 6, 12, 14, 21, 28, 42 and the powers of primes: 6 < 9, 12 is section 5, and 14, 21, 28, 42 < 49.

So **`Z_84` is BCI with no hypothesis**. `CyclicStep 84` itself is not proved: a primitive group with a cycle of length 84 is not excluded.

**70, 154, 165.** 70 = 7·10, 154 = 11·14 and 165 = 11·15 satisfy `ℓ + 3 ≤ m < 2ℓ`, so for a group that keeps a partition the step holds. What is left is a chord whose web has a primitive group. That
chord is a difference set, with the parameters of the table in section 0 or those of the complement. Section 7 shows that there is none.
The proposition does not apply to 60 (12 > 10), 105 (15 > 14), 140 (20 > 14) or 195 (15 < 16).

## 7. 70, 154 and 165 notes: no difference set

[In Lean: `onlyTrivialDifferenceSets_70`, `_154`, `_165`, `BCIDifferenceSets.lean`; Lemmas 1 to 3 in `KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`; `isBCI_70`, `isBCI_154`, `isBCI_165`, `BCIThreePrimes.lean`. The part on 60, 105 and 140 is on paper only.] For these numbers section 6 gives the step for a group that keeps a partition. A web whose group is primitive comes from a chord `A` that is a
*difference set*: every interval `d ≠ 0` occurs the same number `λ` of times as a difference of two notes of `A` (`exists_diffCount_eq_of_isPreprimitive`, by the Burnside–Schur theorem).
We show that on 70, 154 and 165 notes the only difference sets are the trivial ones, with at most one note or at least `n − 1`.

**Sizes.** With `k` notes, `k(k − 1) = λ(n − 1)`. For `1 < k < n − 1` this leaves, for 70, `k` = 24 (`λ` = 8) and 46; for 154, 18 (`λ` = 2) and 136; for 165, 41 (`λ` = 10) and 124. The larger
one of each pair is the complement of the smaller one, and the complement of a difference set is a difference set. So `k` is 24, 18 or 41. In the three cases `k − λ` is a power of a prime: 16, 16 and 31.

**Setting.** For `w ≥ 1`, functions `f : Z_w → Z` are multiplied by convolution: this is the group ring `S = Z[Z_w]`. Write `f⁻(x) = f(−x)`, `J` for the function that is 1 everywhere, `δ_g` for the one that is 1 at `g` and 0 elsewhere (`δ_0` is
the unit of `S`), and `|f|` for the sum of the values. `f` *has the correlations* `(m, λ)` if `f f⁻ = m δ_0 + λ J`, that is, `Σ_x f(x + d) f(x)` is `m + λ` for `d = 0` and `λ` for `d ≠ 0`. For the indicator function of a
difference set, `m = k − λ`. For `t` prime to `w`, `σ_t` is the ring map of `S` that carries `δ_g` to `δ_{tg}`.

**Lemma 1.** *Let `p` be a prime that does not divide `w`, `σ = σ_p`, and `A, B ∈ S`. If `p^a` divides `A B`, it divides `σ(A) B`.*

*Proof.* `σ(x) ≡ x^p` modulo `p` for `x ∈ S`. Let `q = p^N` with `N ≥ 1` and `p^N ≡ 1` modulo `w`: then `x^q ≡ σ^N(x) = x` modulo `p`. Induction on `a`, for all `A`; `a = 0` is clear. Let `p^(a+1)` divide `A B`, and `e = A^((q−1)p^a)`.
- `e` is a multiple of `A`, so `p^(a+1)` divides `e B`.
- `A^q ≡ A` gives `A e ≡ A` modulo `p`: `A − A e = p A'`. Then `p^(a+1)` divides `p A' B`, so `p^a` divides `A' B`, and `σ(A') B` by induction. So `p^(a+1)` divides `σ(A) B − σ(A) σ(e) B`.
- `σ(A^(q−1)) ≡ A^((q−1)p)` modulo `p`. If `x ≡ y` modulo `p`, then `x^(p^a) ≡ y^(p^a)` modulo `p^(a+1)`. So `σ(e) ≡ e^p` modulo `p^(a+1)`, and `p^(a+1)` divides `σ(e) B`, as it divides `e B`.

So `p^(a+1)` divides `σ(A) B`. ∎

**Corollary.** *Let `p` be a prime that does not divide `w`, and let `f` have the correlations `(p^a, λ)`. Then the values of `σ_p(f) f⁻ − λJ` are multiples of `p^a`.*

*Proof.* `J² = wJ`, so `f f⁻ (w − J) = (p^a δ_0 + λJ)(w − J) = p^a (w − J)`. By Lemma 1 with `A = f` and `B = f⁻ (w − J)`, `p^a` divides `σ(f) f⁻ (w − J) = w σ(f) f⁻ − σ(f) f⁻ J`. As `σ(f) J = f J`,
`σ(f) f⁻ J = f f⁻ J = (p^a + λw) J`. So `p^a` divides `w (σ(f) f⁻ − λJ)`, and `w` is prime to `p`. ∎

**Lemma 2.** *Let `f` have the correlations `(m, λ)`, `m ≠ 0`, and let `σ = σ_t` with `t` prime to `w`. If all the values of `σ(f) f⁻ − λJ` are multiples of `m`, then `σ(f) = δ_g f` for some `g`.*

*Proof.* Let `s = |f|`: `s² = m + λw`. Write `σ(f) f⁻ = m G + λJ`. Taking sums, `s² = m|G| + λw`, so `|G| = 1`. The product of `σ(f) f⁻` and its image by `⁻` is `σ(f f⁻) f f⁻ = (m δ_0 + λJ)²`. It is also `(mG + λJ)(mG⁻ + λJ) = m² G G⁻ + 2mλJ + λ²wJ`,
as `G J = |G| J = J`. So `G G⁻ = δ_0`. Its value at 0 is the sum of the squares of the values of `G`: so `G = ±δ_g`, and `G = δ_g` as `|G| = 1`. Last, `m σ(f) + λ s J = σ(f) f⁻ f = m δ_g f + λ s J`. ∎

**Lemma 3.** *In Lemma 2, if `s` is prime to `w`, some translate `f'` of `f` has `σ(f') = f'`: `f'(tx) = f'(x)` for every `x`.*

*Proof.* Let `μ(f) = Σ f(x) x ∈ Z_w`. Then `μ(σ(f)) = t μ(f)` and `μ(δ_h f) = μ(f) + s h`. Take `f' = δ_h f` with `μ(f') = 0`. It has the same correlations and the same sum as `f`, and `σ(f') f'⁻ = δ_{(t−1)h} σ(f) f⁻` has the same values as `σ(f) f⁻` in another order. By Lemma 2 for `f'`, `σ(f') = δ_g f'`, so `0 = μ(f') + s g = s g` and `g = 0`. ∎

So when `m = p^a` with `p` prime to `w`, and `s` is prime to `w`, some translate of `f` is kept by `x ↦ px`, whatever `λ` is. This is after M. Newman, *Multipliers of difference sets*, Canad. J. Math. 15 (1963), 121–124, Theorem, p. 123 (`m = p`), and
R. J. Turyn, *The multiplier theorem for difference sets*, Canad. J. Math. 16 (1964), 386–388 (`m` a power of `p`; also T. Beth, D. Jungnickel, H. Lenz, *Design Theory I*, 2nd ed., Cambridge University Press, 1999, ch. VI, Example 4.8 (b), p. 327), for integer functions in place of sets.
Lemma 3 is after Lemma 2.5, p. 305, of the same chapter. The classical theorem, for a prime `p > λ` that divides `k − λ`, is M. Hall Jr., H. J. Ryser, *Cyclic incidence matrices*, Canad. J. Math. 3 (1951), 495–502, Theorem 3.1, p. 498.

**70 and 154 notes.** Let `n = 2w`, `w` = 35 or 77, and let `A` be a difference set with `k − λ = 16`. The even notes are a copy of `Z_w`: let `e : Z_w → Z_n` be the additive map `e(x) = 2x`. Let
`F(x)` be 1, −1 or 0: the indicator of `A` at `e(x)` minus the one at `e(x) + w`.
1. `F` has the correlations `(16, 0)`: `Σ_x F(x + d)F(x) = R(e(d)) − R(e(d) + w)`, with `R` the correlations of `A`, and `e(d) + w` is odd, so it is not 0. So `|F| = ±4`, which is prime to `w`, and the sum of the squares of the values of `F` is 16.
2. `F F⁻ = 16 δ_0`, so by the corollary with `p = 2` the values of `σ_2(F) F⁻` are multiples of 16. By Lemma 3 we can take `F(2x) = F(x)`: `F` is constant on the orbits of `x ↦ 2x`.
3. *`w = 35`.* The orbits have 1, 4, 3, 3, 12 and 12 elements. `F ≠ 0` on 16 elements: on orbits of sizes 12 + 4 or 12 + 3 + 1. The sum of the values is `±12 ± 4` or `±12 ± 3 ± 1`, never `±4`. So there is no `F`.
4. *`w = 77`.* The orbits have 1, 10, 3, 3, 30 and 30 elements. `F ≠ 0` on 16 elements: on the orbits of sizes 10, 3 and 3. As the sum is `±4`, `F = ε` on the ten multiples of 7 other than 0, and `F = −ε` on the six multiples of 11 other than 0. Then `Σ_x F(x + 7)F(x) = 9`,
   and not 0: for `x` and `x + 7` both among these 16 elements, both are multiples of 7, for 9 values of `x`. So there is no `F`.

**165 notes.** Let `f` be the indicator function of a difference set with 41 notes: `m = 31`, `λ = 10`. The corollary applies with `p = 31` and `a = 1`, and 41 is prime to 165. By Lemma 3 we can take the chord so that `x ∈ A` gives `31x ∈ A`.
Project on `Z_15`: let `d_j` be the number of notes of `A` that are `j` modulo 15. As `31 ≡ 1` modulo 15, `x ↦ 31x` keeps the 11 notes that are `j` modulo 15; it fixes one of them, the multiple of 11, and permutes the ten others in two cycles of 5, as 31 ≡ 9 has order 5 modulo 11. So `d_j` is 0 or 1 modulo 5, and
`(d_j − 1)(d_j − 5) ≥ 0`. But `Σ d_j = 41`, and `Σ d_j² = 31 + 10 · 11 = 141`, the number of pairs of notes of `A` with a difference that is a multiple of 15. So `Σ (d_j − 1)(d_j − 5) = 141 − 6 · 41 + 5 · 15 = −30 < 0`: contradiction. ∎

**Consequence.** *On 70, 154 and 165 notes a chord has at most one note, or at least `n − 1`, or the group of its web keeps a partition on each side.* So the proof for 30 and 182 (squarefree numbers of notes) applies, with 70 = 7·10, 154 = 11·14, 165 = 11·15 and the blocks of section 6. The lower levels, the parts of a partition and the proper divisors of `n` as numbers of notes
need `CyclicStep d` only for proper divisors `d` of `n = ℓm`. Those that divide `m` are 1, a prime, or 10, 14, 15, less than the square of their largest prime; those that `ℓ` divides are at most `ℓm/2 < ℓ²`. So **`Z_70`, `Z_154` and `Z_165` are BCI with no hypothesis.**

**The four others up to 200: 60, 105, 140, 195.** The primitive case at the top level is not an obstacle for them:
- 60 and 140: 59 and 139 are prime (section 2).
- 105: the sizes are 40 (`λ` = 15) and 65. Project the chord with 40 notes on `Z_21`: `E E⁻ = 25 δ_0 + 75 J ≡ 0` modulo 5, and `5³ ≡ −1` modulo 21, so `E^125 ≡ σ_125(E) = E⁻` and `E^126 ≡ 0`. As 5 does not divide 21, `x^q ≡ x` modulo 5 for some `q = 5^N > 1` (proof of Lemma 1), so `S` modulo 5 has no nilpotent element `≠ 0`, and `E ≡ 0` modulo 5. The values of `E` are between 0 and 5 and their sum is 40,
  so eight of them are 5, and the sum of their squares is 200, not `25 + 75 = 100`.
- 195: the sizes are 97 (`λ` = 48) and 98. Project the chord with 97 notes on `Z_65`: `E E⁻ = 49 δ_0 + 144 J`, and `7⁶ ≡ −1` modulo 65. Then `(E − 3J)(E − 3J)⁻ = 49 δ_0 + (144 − 582 + 585) J ≡ 0` modulo 7, so `E ≡ 3J` modulo 7 as above. The values of `E` are between 0 and 3, so they are all 3, and `|E| = 195 ≠ 97`.

What is missing is about partitions. The groups `CyclicStep 30` and `CyclicStep 70` speak of are those induced on parts or on sets of parts, not groups of webs:
- 105: the step on 7 blocks of 15 points. An element of order 7 can have two cycles on a block, so Jordan's theorem does not apply.
- 195: the step on 13 blocks of 15 points. A cycle of 13 points fixes two points, and Jordan's theorem asks for three. **Done**: section 8.
- 60: the step on 5 blocks of 12 points, and `CyclicStep 30`, for partitions with parts of 2, 6 or 30 points. For the second, blocks of 6 points are done (section 3) and a primitive group on 30 points is left.
- 140: the step on 7 blocks of 20 points, and `CyclicStep 70`, for partitions with parts of 2, 10 or 70 points. For the second, blocks of 10 points are done (section 6) and a primitive group on 70 points is left.

## 8. `ℓ` blocks of `ℓ + 2` points, and 195 notes

[In Lean: `blockStep_addTwo`, `BCICyclicStepAddTwo.lean`, with the facts on one block in `BCIDegreeAddTwo.lean`; Lemma 4 is `ZMod.dvd_of_dvd_correlations`, `KnownResults/Combinatorics/Additive/SelfConjugatePrime.lean`; `onlyTrivialDifferenceSets_195`, `isBCI_195`, `BCIPrimeAddTwo.lean`.] Here `ℓ` is an odd prime, and neither `ℓ + 1` nor `ℓ + 2` is a power of a prime: `ℓ` = 13 (13 blocks of 15 points), 19, 37, 43, 53, … An element of order `ℓ` on a block is
one cycle that fixes two points. Jordan's theorem does not apply, and no finite check is needed: the proof is that of section 3, with one more transitivity.

**Facts on one block.** Let `X` have `m = ℓ + 2` points and let `G` be a transitive group of permutations of `X` with an element `a` of order `ℓ`. As `ℓ > 2`, `m < 2ℓ`, so `ℓ²` does not divide `m!`,
an `ℓ`-group on `X` has order 1 or `ℓ`, and `a` is one cycle of length `ℓ` with two fixed points.

- (E1) *`G` is primitive*, by (F1) of section 6, which uses `m < 2ℓ` only.
- (E2) *`G` is 3-transitive.* Let `S` be the set of the two fixed points of `a`. The elements of `G` that fix both points of `S` are transitive on the `ℓ` other points, because of `a`; as `ℓ` is prime, they are
  primitive there. A primitive group with this property, for a set of `s` points with `1 ≤ s < m − 1`, is `(s + 1)`-transitive: this is a theorem of Jordan
  (H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.1; in Mathlib, `MulAction.IsPreprimitive.isMultiplyPreprimitive`).
- (E3) *If `x, y ≠ 1` are in `G`, some conjugate of `y` in `G` does not commute with `x`.* Otherwise the centraliser `C` of the normal subgroup `M` generated by `y` is a normal subgroup `≠ 1`.
  As `G` is 2-transitive, `C ⊆ M` (Tau Ceti, as in section 3), so `C` is commutative. A commutative normal subgroup `≠ 1` of a primitive group is regular, and in a 2-transitive group its number of elements, which is `m`, is then a power of a prime. This is excluded.
- (E4) *A normal subgroup `M ≠ 1` of `G` has all the elements of order `ℓ` of `G`.* `M` is transitive. Let `x` be a point. If the stabiliser `M_x` were trivial, `M` would be regular and `m` a power of a prime, as in (E3). So `M_x ≠ 1`. The point stabiliser `G_x`
  acts faithfully and transitively, by (E2), on the `ℓ + 1` other points. It has an element of order `ℓ`: a conjugate of `a` that fixes `x`. `M_x` is normal in it. As `ℓ + 1` is not a power of a prime, Tau Ceti's lemma of section 1 gives that `ℓ` divides the order of `M_x`, so that of
  `M`. As `ℓ²` does not divide the order of `G`, the index of `M` is prime to `ℓ`.
- (E5) *Some `g ∈ G` normalises `⟨a⟩` and does not commute with `a`.* `⟨a⟩` is a Sylow subgroup of `G`. Otherwise, by Burnside's transfer theorem, `G` has a normal subgroup `M` of index `ℓ` and of order prime to `ℓ`. By (E4) `M = 1`,
  so `G` has `ℓ` elements and is not transitive on `ℓ + 2` points.
- (E6) *Let `c`, `c'` be permutations of `X` that commute with `a`. Then `c²` is a power of `a`; and if `c^ℓ ≠ 1` and `c'^ℓ ≠ 1`, then `c^ℓ = c'^ℓ`.* `c` keeps the set `S` of the two fixed points of `a`, and on the cycle of `a` it is a power of `a`.
  So `c²` is the identity on `S` and a power of `a` on the cycle, and `c^ℓ` is the identity on the cycle. If `c^ℓ ≠ 1`, it exchanges the two points of `S`. The same holds for `c'`.

**Proposition.** *Let `H` be a group of permutations of `N = ℓm` points, `m = ℓ + 2`, with regular cyclic subgroups `⟨c⟩`, `⟨c'⟩` that have a common block system of `H` with `ℓ` blocks of `m` points. Then some `h ∈ H` carries the
orbits of the subgroup of order `ℓ` of `⟨c'⟩` to those of `⟨c⟩`.*

*Proof.* Take `u`, `z`, `w`, `z'`, `K`, `P` and `v = w u⁻¹` as in section 6. Steps 1 to 3 of section 6 use `m < 2ℓ`, (F1), and the two facts (F5) and "a normal subgroup `≠ 1` has all the elements of order `ℓ`", which are (E3) and (E4) here. So they hold here too, and what is left is the case where `v ≠ 1` and
`K` is faithful on each block. We show that it cannot happen.

1. As in section 6, step 4, `K ∩ P = ⟨v⟩` has order `ℓ`, and `u` and `w = v u` commute with `v`. Fix a block `B`; `v` has order `ℓ` on `B`.
2. `⟨z, v⟩` is transitive on `B`. By (E5), and because `K` is faithful on `B`, some `n ∈ ⟨z, v⟩` normalises `⟨v⟩` and does not commute with `v`. As `u` commutes with `z` and `v`, it commutes with `n`. In the same way some `n' ∈ ⟨z', v⟩` normalises `⟨v⟩`, does not commute with `v`, and commutes with `w`.
3. *`w` commutes with every `k ∈ K` that commutes with `v`.* By (E6) and faithfulness, `k²` is a power of `v`, so `w` commutes with it. The element `k₁ = w k w⁻¹` is in `K` and commutes with `v`. If `k^ℓ = 1`, then `w` commutes with `k^ℓ`. If not, `k₁^ℓ = w k^ℓ w⁻¹ ≠ 1`, so `k₁^ℓ = k^ℓ` by (E6): `w` commutes with `k^ℓ` again. As
   `ℓ` is odd, `k` is a product of powers of `k²` and `k^ℓ`.
4. Let `s = n⁻¹ v n v⁻¹`. It is a power of `v`, and `s ≠ 1`. As `w = v u` and `u` commutes with `n`, `w n w⁻¹ = v n v⁻¹ = n s`.
5. Let `k = n⁻¹ n' n n'⁻¹`, so that `n' n n'⁻¹ = n k`. `n` and `n'` act on the cyclic group `⟨v⟩` by automorphisms, which commute. So `k` commutes with `v`, and, by 3, with `w`. It also commutes with `s`.
6. Conjugate `n' n n'⁻¹ = n k` by `w`. The left side becomes `n' n s n'⁻¹ = n k · n' s n'⁻¹`, and the right side `n s k = n k s`. So `n' s n'⁻¹ = s`. As `ℓ` is prime, `v` is a power of `s`, so `n'` commutes with `v`: contradiction. ∎

**195 notes.** 195 = 13 · 15, and 14 and 15 are not powers of a prime.
- *Top level.* The only difference sets on 195 notes are the trivial ones (section 7, end; with the detail below). So the chord is trivial, or the group of its web keeps a partition on each side, and "the step for a group that keeps a partition" of section 6 applies: it uses `m < 2ℓ`, primes of `m` below `ℓ`, and the proposition.
- *Lower levels, parts of a partition, and proper divisors of 195:* `CyclicStep d` for `d` = 1, 3, 5, 13 (powers of primes), 15 < 25, 39 and 65 < 169.

So **`Z_195` is BCI with no hypothesis**. The step needed is `BlockStep 13 15` and not `CyclicStep 195`, which is not proved: a primitive group with a cycle of length 195 is not excluded.

*Detail for the difference sets.* A prime `p` is *self-conjugate* modulo `w` when some power `p^j ≡ −1` modulo `w`, with `j ≥ 1` (the term is from R. J. Turyn, *Character sums and difference sets*, Pacific J. Math. 15 (1965), 319–346, pp. 321–322; Lemma 4 is after the remark that follows his Lemma 3, p. 326, which uses characters).
**Lemma 4.** *Let `p` be a prime with `p^j ≡ −1` modulo `w`, `j ≥ 1`. If `p` divides all the correlations `Σ_x f(x + d) f(x)` of `f : Z_w → Z`, it divides all the values of `f`.*
*Proof.* In the group ring, `f^(p^j) ≡ σ(f) = f⁻` modulo `p`, with `σ = σ_(p^j)`. So `f^(p^j + 1) ≡ f f⁻ ≡ 0`. Then `f^(p^(2j)) ≡ 0`, as `p^(2j) ≥ p^j + 1`. But `p^(2j) ≡ 1` modulo `w`, so `f^(p^(2j)) ≡ f`. ∎

With 97 notes and `λ` = 48, let `E(x)` be the number of notes of the chord that are `x` modulo 65. The correlations of `E` are 97 + 2 · 48 = 193 at 0 and 3 · 48 = 144 elsewhere. Those of `E − 3` are smaller by 6 · 97 and larger by 9 · 65: 196 and 147. Both are multiples of 7, and `7⁶ = 117649 = 65 · 1810 − 1`. By Lemma 4, `E ≡ 3`
modulo 7. As `0 ≤ E ≤ 3`, `E = 3` everywhere, and the chord has 195 notes, not 97.
