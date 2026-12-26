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
  frees **84** (`isBCI_84`). Seven numbers up to 200 are left: 60, 70, 105, 140, 154, 165 and 195.

## 0. What is left up to 200

`CyclicStep N` is in Lean for `N < ℓ²` (`ℓ` the largest prime of `N`) and for prime powers. The numbers of the
conjecture up to 200 that these cases do not reach are the following, with the steps each one needs. 30 and 182 are
now proved another way (section 3), 132 and 156 follow from section 5, which proves the step 12, and 84 from section 6. The seven others keep a
hypothesis: 60 (steps 30 and 60), 70, 105, 140 (steps 70 and 140), 154, 165 and 195.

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

**R2. Theorem 1.8 as the only citation** (step note, 10 (a)). To formalise: `(M_n)` for every **solvable** `H`. Pieces:
- Theorem D of the step note, the induction on block systems (section 3, first two items), about 300 lines;
- Lemma F, a solvable primitive group with a regular cycle has prime degree or degree 4: about 150 lines; the regular normal
  subgroup is in Tau Ceti;
- the case `k = 12` with blocks of 4 points: done, for every group (`blockStep_three_four`, section 5).

Feasible, 600 to 800 lines, no new dependency. It would replace `CyclicStep` by the exact statement of Theorem 1.8. **It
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
- *What is left after that:* the primitive case for 70, 154, 165 (no cyclic difference set with the parameters of the
  table, or equivalence of those there are); 60 (12 points, `ℓ = 5`), 140 (20, 7) and 105 (15, 7), where an element of order `ℓ`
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
| D. `(M_n)` for solvable groups (R2) | none; the citation becomes Theorem 1.8 alone | no | 600 to 800 lines, half of it shared with A |
| E. all `N` | all | the classification, and a list derived from it | not feasible now |

**What comes next.** For 70, 154 and 165, only webs with a primitive group are left (end of section 6). 60, 105, 140 and 195 need other blocks. In A, the two general lemmas on a given block system (`exists_step_partwise`,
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
chord is a difference set, with the parameters of the table in section 0 or those of the complement. It is enough to show that there is none, or that two of them are always affine images of each other.
The proposition does not apply to 60 (12 > 10), 105 (15 > 14), 140 (20 > 14) or 195 (15 < 16).
