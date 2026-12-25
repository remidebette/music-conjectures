# BCI for squarefree note clocks in Lean: plan and status

The paper proof is `bci-2m-squarefree-proof.md` (every chord on `n = 2m` notes, `m` odd
squarefree, is determined by its web up to `x ↦ rx + t`). This note says what is formalised, in
which order, and what stays a hypothesis.

## What Lean proves, and what it assumes

The cited chain of block systems (DMMS Theorem 5.4 with its `D_{4d}` adaptation, Muzychuk 1999
Theorems 1.8 and 4.9, which rest on the classification of finite simple groups) and the Sylow
normalisations of section 4 are **not** formalised. They enter as one explicit hypothesis, never as
an axiom:

> **Normal form.** Every regular `c'` in the group of the web of an aperiodic chord is conjugate,
> in that group, to a *uniform* one: in coordinates `Z_n = ∏ Z_{p_i}`, the `i`-th coordinate of the
> image is an affine function of the `i`-th coordinate, with coefficients that depend on the
> coordinates before `i` only.

What Lean proves is our own part: **a regular uniform `c'` that keeps the web of an aperiodic
chord has a power `c'^u`, `u` prime to `n`, conjugate in the group of the web to the translation
by 1** (`exists_conj_pow_eq_shift`), and hence BCI given the normal form
(`isBCI_two_mul_of_normalForm`).

In Lean the hypothesis (`NormalForm d`, `BCIOfNormalForm.lean`) is asked only of the `c'` that come
from an isomorphism of the webs of two aperiodic chords, as in the paper. For `n = 2m` it is asked
of the divisors `2d`, `d | m`; the odd divisors enter by `IsBCI m`, a second hypothesis
(Kovács–Somlai, arXiv:2509.02778, Theorem 1.3, p. 2).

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
| 11 | Lemma Q: `Good.exists_const_of_coordinate` | same, section 2 | `BCIResidueGlue` |
| 12 | Class step: `Good.exists_rho_const` | same, section 3 | `BCIResidueGlue` |
| 13 | Equal translations: `Good.exists_translation` | section 8.3, end-to-end script | `BCIRegularConj` |
| 14 | Induction on levels: `exists_conj_pow_eq_shift` | section 8.5 | `BCIRegularConj` |
| 15 | Periodic chords, Babai's reduction, `IsBCI` given the normal form: `isBCI_of_aperiodic`, `isBCI_of_normalForm`, `isBCI_two_mul_of_normalForm` | sections 1, 3 | `BCIOfNormalForm` |

*Not formalised:* the normal form itself (DMMS, Muzychuk, the Sylow normalisations).
*Not needed on this road:* (K) as a separate statement, Gap 1, Lemmas 5.1 and 5.2, cases (a)–(c),
the twist and fibre lemmas. Kovács–Somlai serves only for the odd divisors, and not at all if these
have the normal form too (`isBCI_of_normalForm`).
