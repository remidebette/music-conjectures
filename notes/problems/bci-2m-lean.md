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

What Lean is to prove is our own part: **a regular uniform `c'` that keeps the web of an aperiodic
chord is conjugate, in the group of the web, to a generator of the translations.**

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
5,11,31; 3,5,7,11: 2,186,187 instances, no failure. The paper text is not changed by this note.

Two more simplifications, checked by the formalisation itself:
- clusters are not needed in Lemma Q: rows are the same at every note fibre, so the levels seen by
  *within* rows and by *between* rows can be taken over all rows at once, and step 8 disappears;
- the class is killed by removing one prime factor `ℓ` of the exponent `d` at a time (`ρ^d`
  constant, from `d = p_i − 1` down to `d = 1`), which replaces the ℓ-part and ℓ′-part bookkeeping.

## Rows

Points are `V = ∀ i : Fin k, ZMod (p i)`; `A : Set V`; a symmetry of the web is a pair `(σ, τ)` of
permutations of `V` with `z − y ∈ A ↔ τ z − σ y ∈ A` (`KeepsWeb`, `BCITwoQP.lean`). `Agree m x y`:
equal coordinates before level `m` (same `m`-fibre). Files are in `MusicConjectures/Chords/`.

| # | Statement | Paper | What exists | Lines (estimate) | Needs | Status |
|---|---|---|---|---|---|---|
| 1 | Slices are constant: fibre maps in a group of order prime to `q`, layer shifts `a`, `a'` in a `q`-group: slices are invariant under `a' − a` | Lemma S (b) steps 2–3, (K) step 3 | Mathlib `Sylow`, `RegularWreathProduct` | 150 | — | planned |
| 2 | Setting: `Agree`, `mu`, `Uniform`; closed under product and inverse; the group `uniformWeb A` | section 4 | Mathlib `Pi`, `ZMod` | 200 | — | planned |
| 3 | Subgroups of `V` are products of coordinate groups; `Nstar`, `H_l`, periods of a row, `Sees` | section 1, (H) | Chinese remainders in Mathlib | 150 | 2 | planned |
| 4 | Lemma T: symmetries keep "row sees level `l`"; twins go to twins | `bci-2m-k4-rest.md` section 0 | — | 100 | 2, 3 | planned |
| 5 | Unitriangular maps: order prime to every other prime | `W_{≥i}` in section 4 | Mathlib Cauchy | 80 | 2 | planned |
| 6 | Lemma S (a), (b) on the web | `bci-2m-k5.md` section 2 | — | 200 | 1, 4, 5 | planned |
| 7 | Transitive `c'`: `c'^δ` keeps the cosets of `H` when `δ • 1 ∈ H` | regularity | Mathlib `IsCycleOn` | 80 | 2 | planned |
| 8 | 6.2\*\_j at every level `j` | corollary of Lemma S | — | 150 | 6, 7 | planned |
| 9 | Lemma Theta for `Φ_δ`, multipliers of words in `c'`, `t` | (F2), (F3) | — | 80 | 8 | planned |
| 10 | Lemma Tr | `bci-2m-class-step-uniform.md` section 1 | — | 150 | 9 | planned |
| 11 | Lemma Q | same, section 2 | — | 250 | 4, 5, 9 | planned |
| 12 | Class step: `ρ` constant | same, section 3 | — | 80 | 10, 11 | planned |
| 13 | Averaging word and equal translations | section 8.3, end-to-end script | — | 120 | 8, 12 | planned |
| 14 | Induction on levels: normal form ⇒ conjugate to a generator of `⟨t⟩` | section 8.5 | — | 80 | 13 | planned |
| 15 | From chords on `ZMod n` to `V`, Babai's reduction, periodic chords: `IsBCI n` given the normal form | sections 1, 3 | `BCINoteClocks.lean`, `NerveIso` | 250 | 14 | planned |

*Not planned now:* the normal form itself (DMMS, Muzychuk, the Sylow normalisations).
*Not needed on this road:* (K) as a separate statement, Gap 1, Lemmas 5.1 and 5.2, cases (a)–(c),
the twist and fibre lemmas, Kovács–Somlai for the odd divisors (the statement covers them, given
their normal form).
