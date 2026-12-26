# BCI for squarefree `n`: one step at every level (the route proved in Lean)

This is the proof of `bci-2m-squarefree-proof.md` in the shorter form that Lean has. Each statement is
followed by its Lean name; files are in `MusicConjectures/Chords/`, names in `OrbitCover.Squarefree`.

**Status.** Everything below is proved in Lean except one hypothesis, the *dihedral step*
(section 1). On paper it follows from one cited theorem, Theorem 4.9 of Muzychuk 1999. It covers every squarefree `n`, odd or even, with any number of primes.

**Theorem** (`isBCI_of_dihedralStep`). Let `n` be squarefree. If the dihedral step holds for each
divisor of `n` that is neither 1 nor a prime, every chord on `n` notes is determined by its web up to
`x ↦ rx + t`.

## 1. The hypothesis

**Dihedral step for `N`** (`DihedralStep N`, `BCIBlockChain`). Let `R = ⟨r, s⟩` and `R' = ⟨r', s'⟩` be
regular dihedral groups of order `2N` on one finite set, `r`, `r'` of order `N`, with the same two
sides (`⟨r⟩` and `⟨r'⟩` have the same orbits). Let `ℓ` be the largest prime of `N`. Then some
`g ∈ ⟨R, R'⟩` makes the orbits of the subgroup of order `ℓ` of `⟨r⟩` and of `⟨g r' g⁻¹⟩` the same.

It speaks of no chord and no web. Compare:

| Case | Source | Difference |
|---|---|---|
| `N` prime | proved (`dihedralStep_of_prime`): the orbits are the sides | — |
| `N` odd, squarefree | DMMS (arXiv:2602.08802), Theorem 5.4, pp. 12–15; `D_{2N}` is in their family (Definition 2.6, p. 4) | their conclusion is a block system of `⟨R, R'^g⟩` with blocks of size `ℓ`; a block is an orbit of its stabiliser in `R`, of order `ℓ`, and `D_{2N}` has only one such subgroup, so the blocks are the orbits of both. Same sides is not needed there |
| `N = 2m`, `m > 1` odd, squarefree | Lemma 4.1 of `bci-210-proof.md`: DMMS's proof run for `D_{4m}`, which is not in their family | an adaptation on paper, not a quotation |

**One citation is enough.** [`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md) proves on paper that
`DihedralStep N` holds for every `N`, squarefree or not, given Theorem 4.9 (p. 603) of Muzychuk 1999: the step
reduces to a statement on one cycle, used on one side and then on the other (Theorem B there), and that
statement follows from the cited theorem (Theorem E there). Two referees read that note, Theorem E by the second. So
`isBCI_of_dihedralStep` then needs only Muzychuk's theorem. The two sources in the table are kept as a
second route for squarefree `N`. They use DMMS's Proposition 3.5 as well, so that route needs more.

Both sources in the table use Theorem 4.9 (p. 603) of Muzychuk 1999 (Discrete Math. 197/198, 589–606), whose proof uses his
Theorem 1.8 (p. 593), and Proposition 3.5 (pp. 6–8) of DMMS on primitive groups. Each of the two rests
on the classification of finite simple groups.

*Tested* by `scripts/dihedral_step_check.js`: `N = 6`, every second group with the same sides
(86,400 cases once translations are divided out), no failure; samples for `N` = 10, 14, 15, 21, 30, 35, 42,
105, 210, no failure, but most of the larger samples were given up undecided (the orbit searched
grew past the limit).

## 2. From chords to the normal form

1. *No periods.* Chords without period on the divisors of `n` are enough: the two period groups have
   one order, so are equal, and units lift (`isBCI_of_aperiodic`).
2. *Coordinates.* `Z_n ≅ ∏ Z_{p_i}`, primes in increasing order (`exists_coordinates`). An `m`-fibre is
   the set of points with given coordinates before the level `m` (`Agree m`).
3. *Two dihedral groups.* An isomorphism `(e, f)` of the webs of `A` and `B` brings back the
   translation by 1 and the exchange `y ↔ −y` of notes and blocks of `B`. With those of `A` this gives
   `R` and `R'`, in the group of the web of `A`, with the same sides.
4. *The chain* (`exists_chain`). Apply the dihedral step to `N = n`, then to the action on the orbits
   found, with the next prime, and so on. Each conjugator lifts and keeps the earlier orbits. So a
   conjugate `c'` of the copy of the translation carries `m`-fibres to `m`-fibres for every `m`
   (`exists_layered`).
5. *Sylow, one level at a time* (`exists_affine_level`, `exists_uniform_of_layered`). The powers of
   `c'` and of `t` of order `p_i` keep the `i`-fibres. By Sylow a conjugation puts them in one
   `p_i`-group, which acts on the `p_i` points `y_i` of a fibre by translations
   (`eq_add_of_isPGroup`). What commutes with these is affine in `y_i`. So `c'` becomes *uniform*: at
   each level affine in `y_i`, with coefficients depending on the coordinates before `i`.

## 3. The level step

`A` has no period, `c'` is uniform. Assume `c'` acts as `+1` on the coordinates before `i`
(`Good A i c'`; for `i = 0` this says nothing). `N*_l` is the set of positions whose row is not
constant in `y_l` (`Nstar`), `H_l = ⟨N*_l − N*_l⟩` (`Hsub`), `M_l` the product of the primes before
`l` (`cnt`). `ρ_l(F)` is what `c'^{M_l}` adds to `y_l` on the `l`-fibre `F` (`rho`); it is not zero.

1. *Lemma T* (`sees_map_iff`): a symmetry of the web keeps "the row sees the level `l`".
2. *Lemma S* (`slice_add_eq`, `eq_of_row_shift`): if a symmetry shifts `y_j` by `a` on a note fibre and
   by `a'` on a block fibre joined by a row of `N*_j`, and has multiplier 1 at the levels the row
   sees after `j`, then `a = a'`.
3. *Lemma 6.2\** (`rho_eq_of_nstar`), at every level, by descent on `j`: `ρ_j` agrees on fibres joined by a
   row of `N*_j`. If not, `c'^{M_j}` moves a position by an element of `Z_{p_j}`, so `Z_{p_j} ⊆ H_l` at each
   later level `l` seen; there the power of `c'` that translates `y_j` alone has multiplier 1
   (`mu_pow_eq_one_of`), and Lemma S gives a contradiction.
4. *Class step* (`Good.exists_rho_const`): a conjugation that keeps the `i`-fibres makes `ρ_i` one
   constant. Some power `ρ_i^d` is constant (`d = p_i − 1`); remove one prime `ℓ` of `d` at a time.
   - *Lemma Tr* (`Good.exists_average`): with `Φ_x = t^x c'^{−x}`, a product of the `Φ_{su}` makes
     `ρ_i^{d/ℓ}` constant if `ℓ ∤ M_i` (`s = 1`), or a function of `y_j` alone if `ℓ = p_j`, `j < i`
     (`s = ℓ`).
   - *Lemma Q* (`Good.exists_const_of_coordinate`): in the second case use on the points with `y_j = r`
     a power of `Φ_{x_r}` of order a power of `ℓ`, on the levels seen by a row that joins equal
     residues and by no other row (`residueGlue`). On the levels seen by both kinds it is already the
     identity (`fix_of_seen`).
5. *Equal translations* (`Good.exists_translation`): with `ρ_i = C`, the multipliers of `c'` at level `i`
   are 1, and conjugating by `(∏_{x < M_i} Φ_x)^b`, `b M_i ≡ 1 (mod p_i)`, makes `c'` add `bC` to `y_i`
   everywhere, on notes and on blocks.
6. *Next level* (`Step.succ_pow`): a power of `c'`, prime to `n`, acts as `+1` before the level `i + 1`.

After the last level a power of `c'` is conjugate to `t` in the group of the web
(`exists_conj_pow_eq_shift`), which is Babai's criterion (`affineEquiv_of_normalForm`).

## 4. What this makes unnecessary

Kept in the older notes, not withdrawn, not needed here:
- the separate bottom level (section 8.4 of the main text): cases (a), (b), (c), statement (K), Gap 1,
  Lemmas 5.1 and 5.2;
- the twist lemma and the fibre lemma of the top level (section 8.1), and Schur–Zassenhaus;
- clusters and step 8 of Lemma Q: the levels seen are taken over all rows at once;
- Kovács–Somlai (arXiv:2509.02778) for the odd divisors, since the step above covers them
  (`isBCI_two_mul_of_dihedralStep` is the variant that uses it, and then the dihedral step only for
  `N = 2d`);
- the order of the primes and the prime 2: only the chain uses an order.

## 5. What it says for other `n`

- **`n` odd squarefree.** The theorem applies as it stands. Its hypothesis is then also DMMS's theorem
  for a group of their own family, with no adaptation.
- **`n = 4m`, `m` odd squarefree.** It does not apply. (`4p`, `p > 4` prime, and 12 are BCI in Lean:
  `isBCI_fourP`, `BCITwelve`; the first case not in Lean is 60.) A version with `Z_4` as one level, before
  the odd primes, would need the following. (Worked out on paper in [`bci-4m.md`](bci-4m.md): every step
  carries over once the level `Z_4` is repaired by a flip, its Proposition 9.3. With the hypothesis below
  now deduced, `Z_{4m}` is BCI given Muzychuk's Theorem 4.9; nothing of it is in Lean.)
  - *Hypothesis:* the dihedral step for `N = 4d`, `d | m`, `d > 1`. It holds given Muzychuk's Theorem 4.9
    ([`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md)); no adaptation of DMMS is needed.
  - *Survives, it seems:* Chinese remainders (moduli pairwise coprime), and the Sylow step at the level
    `Z_4`: a Sylow 2-subgroup of `Sym(4)` is the dihedral group `{x ↦ ±x + b}`, already affine, and its
    elements of order 4 are translations.
  - *Breaks:* every use of "non-zero, so invertible" at the level `Z_4`. A row can have the period 2
    there, so "sees the level" splits in two; a subgroup with a non-zero coordinate need only hold
    `2 Z_4` (`single_mem_of_mem`); a multiplier different from 1 need not have a fixed point
    (`mu_pow_cnt`); in Lemma Q with `ℓ = 2` the function depends on `y mod 4`, not `mod 2`.
- **Known failures.** No multiple of 8, 18, 25 or 27 is BCI (`BCINoteClocks.lean`), nor `p²` and `9p` for
  `p ≥ 5` prime (`BCISlides.lean`).
