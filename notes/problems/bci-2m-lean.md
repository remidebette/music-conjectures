# BCI for squarefree note clocks in Lean: plan and status

The paper proof is `bci-2m-squarefree-proof.md` (every chord on `n = 2m` notes, `m` odd
squarefree, is determined by its web up to `x ↦ rx + t`). This note says what is formalised, in
which order, and what stays a hypothesis.

## What Lean proves, and what it assumes

`isBCI_of_dihedralStep` (`BCIOfDihedralStep.lean`): **for `n` squarefree, `Z_n` is BCI, given the
dihedral step for the divisors of `n` that are neither 1 nor prime.** The proof as Lean has it, with
the hypothesis set beside its sources, is in `bci-2m-uniform-route.md`.

The dihedral step (`DihedralStep N`, `BCIBlockChain.lean`) is the only hypothesis, and is never an
axiom. It is about two regular dihedral groups of order `2N`: DMMS Theorem 5.4 for `N` odd, its
adaptation to `D_{4m}` for `N = 2m`. Both use Muzychuk 1999, Theorem 4.9 (through his Theorem 1.8),
and DMMS Proposition 3.5, each of which rests on the classification of finite simple groups.

**From one cycle, and with no hypothesis for some `n`.** `dihedralStep_of_cyclicStep`
(`BCICyclicStep.lean`): the dihedral step for `N` follows from `CyclicStep N`, a statement on two regular
cyclic groups of `N` points, for every `N`. `BCICyclicStepSylow.lean` proves `CyclicStep N` when `N < ℓ²`,
`ℓ` the largest prime of `N`, and when `N` is a power of a prime, by Sylow's theorem. So `isBCI_of_lt`: for
`n` squarefree, **`Z_n` is BCI with no hypothesis when each prime of `n` is larger than the product of the
primes of `n` below it** (`pqr` with `p < q < r` and `pq < r`: `isBCI_mul_mul`). Up to 100 the new numbers
are 42, 66 and 78.

**30 and 182 notes, with no hypothesis.** `isBCI_30`, `isBCI_182` (`BCIPrimeSucc.lean`), from
`isBCI_of_prime_pred`: `n = ℓ(ℓ + 1)` squarefree, `ℓ` and `n − 1` prime, `ℓ + 1` not prime, and the cyclic step for
the divisors of `ℓ + 1`. `CyclicStep 30` itself is not proved: the first step is made in the group of the web,
which keeps a partition unless the chord is trivial. The proof on paper and what is left are in
`bci-cyclic-step-lean.md`.

**132, 156 and 380 notes, with no hypothesis.** `cyclicStep_twelve` (`BCITwelveMul.lean`) proves `CyclicStep 12`. It
gives BCI for `12 p` notes for every prime `p ≥ 13` (`isBCI_twelve_mul`: 156, 204, 228, …) and, with the theorem for
`n = ℓ(ℓ + 1)`, for 132 = 11·12 and 380 = 19·20 notes.

**84 notes, with no hypothesis.** `isBCI_84` (`BCITwelveMul.lean`): 84 = 7·12, from the step on `ℓ` blocks of `m` points
with `ℓ + 3 ≤ m < 2ℓ` (`blockStep_of_large`, `BCICyclicStepLarge.lean`) and `CyclicStep 12`. `CyclicStep 84` itself is
not proved.

**70, 154 and 165 notes, with no hypothesis.** `isBCI_70`, `isBCI_154`, `isBCI_165` (`BCIThreePrimes.lean`): the same step on
blocks, and no difference sets but the trivial ones (`BCIDifferenceSets.lean`), so that the group of the web is not
primitive. So every squarefree number up to 100 is done.

**195 notes, with no hypothesis.** `isBCI_195` (`BCIPrimeAddTwo.lean`): 195 = 13·15, from the step on `ℓ` blocks of `ℓ + 2` points when neither
`ℓ + 1` nor `ℓ + 2` is a power of a prime (`blockStep_addTwo`, `BCICyclicStepAddTwo.lean`), and no difference sets but the trivial ones. Up to 200 three
numbers keep a hypothesis: 60, 105 and 140.

**`4m` notes, and the whole conjecture.** `isBCI_four_mul_of_cyclicStep` (`BCIOfCyclicStep.lean`): for `m`
odd and squarefree, `Z_{4m}` is BCI given `CyclicStep d` for the divisors `d` of `4m` other than 1, 4 and the
primes. With the squarefree case, 9 notes and the "only if" half, `bciNoteClockConjecture_of_cyclicStep`:
**`BCINoteClockConjecture` holds given `CyclicStep`**, needed only for numbers that are squarefree, or 4 times
an odd squarefree number. This is a conditional result: on paper `CyclicStep` follows from Muzychuk's theorem
(`bci-4m-dihedral-step.md`, section 2.3), which is not in Lean.

**From one statement on solvable groups.** The cyclic step is proved for every solvable group, on any number of points
(`stepIn_of_isSolvable`, `BCICyclicStepSolvable.lean`). So the conjecture holds given that two cycles through all the points
of one group have conjugates in it that generate a solvable group (`bciNoteClockConjecture_of_solvableConj`,
`BCIOfSolvable.lean`). This follows from Theorem 1.8 of Muzychuk's paper, *minimal groups are solvable*, stated in Lean as
`MinimalSolvable N`, a hypothesis and not an axiom (`bciNoteClockConjecture_of_minimalSolvable`).

With no hypothesis, `isBCI_four_mul_mul`: `Z_{4pq}` is BCI for primes `p ≥ 5` and `q > 4p`; the first number
is 460. This road alone reaches no `4pq ≤ 200`: `4·3·q` asks for `CyclicStep 12`, where `12 > 3²`, now proved
another way (above), and 140 for `CyclicStep 140`.

The proof is the one of the squarefree case, in the same files, with levels that are pairwise coprime: primes,
except that the first may be 4 (`LevelSizes`, `Coprimes`). Four things are new at the level 4: multipliers are
units, not only non-zero; Lemma Q takes two uses of one gluing step; the classes modulo 4 of the notes and of
the blocks may move by opposite units, which `exists_flip` repairs; and a 2-group on 4 points need not be made
of translations, but its elements with one cycle are, when it holds the translation by 1.

Two weaker results are kept: `isBCI_two_mul_of_dihedralStep` (`n = 2m`, with `IsBCI m` as a second
hypothesis and the step for even `N` only) and `isBCI_of_normalForm` (from the normal form, now
proved from the dihedral step by `normalForm_of_squarefree`).

## A shorter road than the paper text

The paper treats the bottom level (`i = 1`, the two classes) apart: cases (a), (b), (c), statement
(K), Gap 1, Lemmas 5.1 and 5.2. Read closely, the later tools do not use `i ≥ 2`:

- the corollary of Lemma S (6.2\*\_j) holds at every level `j`, the bottom ones included: with
  `ζ = c'^{M_j}`, `M_j` the product of the primes before `j`, the power `ζ^N` moves a position by an
  element of `Z_{p_j}` only, and `Z_{p_j} ⊆ H_l` at each seen level `l`;
- the class step (Lemma Tr, Lemma Q) needs that `c'` acts as `t` on the coarser fibres, which at
  the bottom is empty or trivial;
- the equal translations follow from 6.2\*\_i at every level.

So one step, the same at every level, replaces the bottom level, the twist lemma and the fibre
lemma. It does not use `p_0 = 2` nor the order of the primes: it is stated for any finite family of
distinct primes. *Test before formalising:* `scripts/bci_2m_end_to_end.js` with its bottom block
removed and its level loop started at the bottom (6.2\* checked there too), on 3; 3,5; 5,7; 3,5,7;
5,11,31; 3,5,7,11: 2,186,197 instances, no failure. The paper text is not changed by this note.

Two more simplifications, checked by the formalisation itself:
- clusters are not needed in Lemma Q: rows are the same at every note fibre, so the levels seen by
  *within* rows and by *between* rows can be taken over all rows at once, and step 8 disappears;
- the class is killed by removing one prime factor `ℓ` of the exponent `d` at a time (`ρ^d`
  constant, from `d = p_i − 1` down to `d = 1`), which replaces the ℓ-part and ℓ′-part bookkeeping.

## Rows

Points are `Pt p = ∀ i : Fin n, ZMod (p i)`; `A : Set (Pt p)`; a symmetry of the web is a pair
`(σ, τ)` of permutations with `z − y ∈ A ↔ τ z − σ y ∈ A` (`KeepsWeb`, `BCITwoQP.lean`).
`Agree m x y`: equal coordinates before level `m` (same `m`-fibre). Files are in
`MusicConjectures/Chords/`. Every row is proved, with no `sorry`; the axioms are `propext`,
`Classical.choice` and `Quot.sound` only.

| # | Statement | Paper | File |
|---|---|---|---|
| 1 | Slices are constant: `slice_add_eq` | Lemma S (b) steps 2–3, (K) step 3 | `BCISliceShift` |
| 2 | Setting: `Agree`, `mu`, `Uniform`, the group `uniformWeb A` | section 4 | `BCIUniform` |
| 3 | Subgroups are products of coordinate groups; `Nstar`, `Hsub`, `rowPer`, `Sees` | section 1, (H) | `BCIUniform`, `BCIWebRows`, `BCITelescoping` |
| 4 | Lemma T: `sees_map_iff`, `note_twin`, `block_twin` | `bci-2m-k4-rest.md` section 0 | `BCIWebRows` |
| 5 | Unitriangular maps: `card_unip_coprime` | `W_{≥i}` in section 4 | `BCIWebRows` |
| 6 | Lemma S on the web: `eq_of_row_shift` | `bci-2m-k5.md` section 2 | `BCIWebRows` |
| 7 | Regular `c'` and cosets: `pow_sub_mem_iff` | regularity | `BCITelescoping` |
| 8 | 6.2\* at every level: `rho_eq_of_nstar` | corollary of Lemma S | `BCITelescoping` |
| 9 | Lemma Theta for powers of `c'`: `mu_pow_eq_one_of` | (F2), (F3) | `BCITelescoping` |
| 10 | Lemma Tr: `Good.exists_average` | `bci-2m-class-step-uniform.md` section 1 | `BCIClassStep` |
| 11 | Lemma Q: `Good.exists_glue`, `Good.exists_const_of_coordinate` | same, section 2 | `BCIResidueGlue` |
| 12 | Lemma Q at the level 4, class step: `Good.exists_const_of_coordinate_four`, `Good.exists_rho_const` | same, section 3; `bci-4m.md` sections 4.2, 4.3 | `BCILevelStep` |
| 13 | Equal translations: `Good.exists_translation` | section 8.3, end-to-end script | `BCIRegularConj` |
| 14 | Induction on levels: `Good.exists_conj_pow_eq_shift` | section 8.5 | `BCIRegularConj` |
| 15 | Periodic chords, Babai's reduction, `IsBCI` given the normal form: `isBCI_of_aperiodic`, `isBCI_of_normalForm`, `isBCI_two_mul_of_normalForm` | sections 1, 3 | `BCIOfNormalForm` |
| 16 | Sylow normalisations: `exists_affine_level`, `exists_uniform_of_layered` | section 4, fibre step items 1–3 | `BCILayeredUniform` |
| 17 | The chain from one step: `exists_chain` | section 4, "The chain" | `BCIBlockChain` |
| 18 | The two dihedral groups of a pair of webs, normal form, `IsBCI`: `exists_layered`, `normalForm_of_squarefree`, `isBCI_of_dihedralStep` | sections 1, 4 | `BCIOfDihedralStep` |
| 19 | The dihedral step from a step on one cycle: `dihedralStep_of_cyclicStep` | `bci-4m-dihedral-step.md` section 2 | `BCICyclicStep` |
| 20 | The cyclic step for `N < ℓ²` and for prime powers, BCI with no hypothesis: `cyclicStep_of_lt_sq`, `dihedralStep_of_lt_sq`, `cyclicStep_prime_pow`, `isBCI_of_lt`, `isBCI_mul_mul` | same, sections 1 and 2.4 | `BCICyclicStepSylow` |
| 21 | The repairing flip at the level 4, and the induction for all families of levels: `exists_flip`, `exists_conj_pow_eq_shift` | `bci-4m.md` section 9.3 | `BCIFlip` |
| 22 | BCI for `4m` notes, the whole conjecture given the cyclic step, `4pq` with no hypothesis: `isBCI_four_mul_of_cyclicStep`, `bciNoteClockConjecture_of_cyclicStep`, `isBCI_four_mul_of_lt`, `isBCI_four_mul_mul` | `bci-4m.md` | `BCIOfCyclicStep` |
| 23 | Transitive groups on `ℓ + 1` points with an element of order `ℓ`; the step on `ℓ` blocks of `ℓ + 1` points: `exists_normalizes_not_commute`, `exists_conj_eq_of_succ` | `bci-cyclic-step-lean.md` section 3 | `BCIDegreeSucc`, `BCICyclicStepSucc` |
| 24 | The step on `ℓ(ℓ + 1)` points for a group with a block system: `exists_step_of_blocks` | same, sections 2 and 3 | `BCICyclicStepBlocks` |
| 25 | BCI for 30 and 182 notes with no hypothesis: `isBCI_of_prime_pred`, `isBCI_30`, `isBCI_182` | same, sections 2 and 3 | `BCIPrimeSucc` |
| 26 | The cyclic step on 12 points for a primitive group: `exists_step_twelve_of_isPreprimitive`, with a finite check of 5768 permutations (`exists_isCycle_pow`) | same, section 5 | `BCITwelveCycles`, `BCITwelvePrimitive`, `BCICyclicStepTwelve` |
| 27 | The step on three blocks of four points: `blockStep_three_four` | same, section 5 | `BCICyclicStepThree` |
| 28 | `CyclicStep 12`; BCI for `12 p` notes, `p ≥ 13` prime, and for 132 and 380 notes, with no hypothesis: `cyclicStep_twelve`, `isBCI_twelve_mul`, `isBCI_156`, `isBCI_132`, `isBCI_380` | same, section 5 | `BCITwelveMul` |
| 29 | The step on `ℓ` blocks of `m` points, `ℓ + 3 ≤ m < 2ℓ`: `blockStep_of_large`, from `blockFacts_of_large` and `eq_of_faithful_of_large` | same, section 6 | `BCILargeBlock`, `BCICyclicStepLarge` |
| 30 | BCI for `4m = ℓb` notes given the step on `ℓ` blocks of `b` points, `4m − 1` prime; 84 notes with no hypothesis: `isBCI_four_mul_of_blockStep`, `isBCI_84` | same, section 6 | `BCITwelveMul` |
| 31 | Multipliers of integer functions on `ZMod w`: `ZMod.exists_forall_mul_add_eq_of_prime_pow` | same, section 7, Lemmas 1 to 3 | `KnownResults/Combinatorics/Additive/CyclicMultiplier` |
| 32 | Only trivial difference sets on 70, 154 and 165 notes: `onlyTrivialDifferenceSets_70`, `_154`, `_165` | same, section 7 | `BCIDifferenceSets` |
| 33 | BCI for squarefree `n = ℓm` given the step on `ℓ` blocks of `m` points and only trivial difference sets; 70, 154 and 165 notes with no hypothesis: `isBCI_of_blockStep`, `isBCI_mul_mul_of_large` | same, sections 6 and 7 | `BCIPrimeSucc`, `BCIThreePrimes` |
| 34 | A solvable primitive group with a cycle through all the points has prime degree or degree 4: `MulAction.IsPreprimitive.natCard_prime_or_eq_four` | `bci-4m-dihedral-step.md` section 10 (a), Lemma F | `KnownResults/GroupTheory/GroupAction/SolvableRegularCyclic` |
| 35 | The cyclic step for every solvable group: `stepIn_of_isSolvable` | same, Proposition G | `BCICyclicStepSolvable` |
| 36 | The whole conjecture, given that minimal groups are solvable: `bciNoteClockConjecture_of_solvableConj`, `bciNoteClockConjecture_of_minimalSolvable` | same, Theorem H | `BCIOfSolvable` |
| 37 | The step on `ℓ` blocks of `ℓ + 2` points, `ℓ + 1` and `ℓ + 2` not powers of a prime: `blockStep_addTwo` | same, section 8 | `BCIDegreeAddTwo`, `BCICyclicStepAddTwo` |
| 38 | A self-conjugate prime that divides the correlations of a function on `ZMod w` divides the function: `ZMod.dvd_of_dvd_correlations` | same, section 8, Lemma 4 | `KnownResults/Combinatorics/Additive/SelfConjugatePrime` |
| 39 | 195 notes with no hypothesis: `onlyTrivialDifferenceSets_195`, `isBCI_195` | same, section 8 | `BCIPrimeAddTwo` |

*Not formalised:* that minimal groups are solvable (Muzychuk 1999, Theorem 1.8, p. 593), which would give the cyclic step for the other `N`.
*Not needed on this road:* (K) as a separate statement, Gap 1, Lemmas 5.1 and 5.2, cases (a)–(c),
the twist and fibre lemmas, Kovács–Somlai for the odd divisors.
