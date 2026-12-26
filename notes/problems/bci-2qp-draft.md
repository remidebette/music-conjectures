# Draft: BCI for `2 q p` note clocks (42, 66, 78, …), paper first

## Current state, in five minutes

The question: is every chord on `n` notes an affine image of every chord with the same web (BCI),
for squarefree `n`? Equivalently (Babai), is every cyclic subgroup of the web group `G` that is
regular on notes and blocks conjugate in `G` to the adding maps `T` (`WebConjugacy`)?
Details are in the section "The two-sided statement" below.

**Summary in three parts:**
1. **Proved by us.**
   - The `2m` theorem (BCI for `n = 2m` with `gcd(m, φ(m)) = 1`), given the cited classical
     theorems listed below; its Lean pieces are in `BCITwoM.lean`.
   - The two-fibre reduction of the wreath case (Muzychuk 1995 §3 carried to notes and blocks),
     and the reduction of its Lemma 1.
   - The adaptation of DMMS Theorem 5.4 to `D_{4m}` for webs (an imprimitivity sequence ending at
     the sides, with no condition `3 ∤ m`), read by a cold referee and repaired.
   - That transitive 2-closed groups are 5/2-closed.
   - The fibre lemma (section "Assembly"), with no affine hypothesis (Sylow reduction), and
     its form for coloured webs under (H). It says: on the `p`-fibres, a regular cyclic `C'`
     that acts on the fibres as `T` is conjugate to `T`. This settles the "hard switch"
     (`q | p − 1`) at the bottom level.
   - The line-by-line check of the DMMS first step for webs.
   - Periodic chords reduce to aperiodic ones on a divisor.
   - A route with no lifting step: the fibre lemma run inside the image groups.
   - The twist lemma: a regular element of `L` that acts on the fibres by translations acts
     alike on notes and blocks (for aperiodic chords).
   - Each of these was read by a cold referee and repaired.
   - BCI for every `n = 2m`, `m` odd squarefree (every chord is determined by its web up to
     `x ↦ rx + t`), so with Kovács–Somlai for every squarefree `n`: proved on paper for every
     number `k` of odd primes given the cited results; read end to end by one referee (no gap;
     its two mathematical repairs were written in after the read and read by a further referee:
     they hold); not formalised in Lean; tested by computer on samples only (four odd primes: 2310,
     2730, 6006, 6090, 10374; five: 30030; the end-to-end runs of
     `scripts/bci_2m_end_to_end.js` for `k = 1, …, 5`), which check the proof's constructions and
     not the theorem itself for five or more odd primes (`bci-2m-squarefree-proof.md`, top,
     lists the passes). Item 3 has the steps on the way.
   - Since then a shorter form is proved in Lean given one hypothesis, the dihedral step
     (`isBCI_of_dihedralStep`, `bci-2m-uniform-route.md`). On paper that step follows, for every
     `N`, from one cited theorem, Theorem 4.9 (p. 603) of Muzychuk 1999
     (`bci-4m-dihedral-step.md`). So the squarefree case needs neither DMMS Theorem 5.4 with its
     adaptation nor Kovács–Somlai; these stay as a second route.
2. **Resting on steps of others that we could not verify** (a second route, not used by item
   1). BCI for every `n = 2m` (so with Kovács–Somlai for every squarefree `n`) would follow from Dobson–Morris Theorem 8.4 applied to
   webs. Three steps of its proof and of Theorem 8.2 we could not verify: the switchability of the
   smaller group in 8.2, one case of the "calculations show" step, and termination. They are listed
   in "Dobson–Morris Theorem 8.4 applied to webs".
3. **`n = 4m`** (60, 84, …), `m` odd squarefree: proved on paper given the same Theorem 4.9
   (`bci-4m.md`, read by one referee, its later repairs checked by a second; with
   `bci-4m-dihedral-step.md`, read by two). **Open:** the Lean proof of
   `4m`, and of the dihedral step.
   The steps to item 1 for `n = 2m` with `gcd(m, φ(m)) > 1` (42, 78, 114, 186, 210, 222, …)
   follow, from two odd primes up.
   For five or more, `bci-2m-k5.md` (on paper) proves the row calculus at every level (Lemma S)
   and leaves open one part of the class step only, (O\*) there; a referee read Lemma S, Lemma
   H\*, (K) and Gap 1 for every `k` and found that they hold. `bci-2m-ostar.md` (on paper, read
   by a second reader with no gap found) narrows (O\*) to (O\*\*): the class step closes with one
   base unless a level seen both inside and by a joining row has a bad multiplier, and in one more
   case with a nest. `bci-2m-ostar2.md` (on paper, not refereed) narrows it to (O\*\*\*). The class
   step closes when the classes of the non-global levels form a chain and the outside levels sit
   on joining rows that see the finest one. A second reader found Lemmas G and G\* sound.
   `bci-2m-ostar3.md` (on paper, not refereed) closes one shape of crossing classes, and the
   outside levels whose slices meet the chain at one place. Left: (O⁴) there.
   `bci-2m-class-step-uniform.md` (on paper) proves the class step at every middle level for
   every number of primes, by a transfer on the multiplier class (Lemma Tr) and one element per
   residue class of the components (Lemma Q), with no case analysis. A referee read it and repair
   A (main text 8.3) and found that both hold, with two wording repairs; tests on 30030 and 10374
   found no failure. The earlier narrowings are superseded as parts of the proof. So five or more
   primes are proved on paper, with the status of item 1.
   - For `n = 2qp`, a cold referee read the route end to end. Every link holds except one
     step: the class of `c̄'` in the multiplier group `Q` of `L/K` must vanish.
     - Regularity kills it on every component fixed by `t̄`.
     - It is open for a pair of components swapped by `t̄` whose `Q` is `t̄`-stable but not a
       product (diagonal or anti-diagonal).
     - The diagonal case occurs (6 chords on 42). For `q = 3` a proof shows that the class
       vanishes for every regular element. A third referee found that it holds with repairs.
       So **BCI holds for chords on `n = 6p`** (42, 78, 114, …), given the cited theorems.
     - For every odd `q < p`, a direct proof builds an automorphism that kills the class. An
       adversarial referee found that it holds with minor repairs. Tests on 110, 130 and 182
       gave no failure. So **BCI holds for chords on every `n = 2qp`**, given the cited
       theorems.
     - The `2qp` result also stands when `q | p − 1`. A check on paper found no step that
       needs `q ∤ p − 1`. In case (c), the multiplier 1 comes from `λ_A λ_B = 1`, even with
       two `p`-components. A test of spiral families (`scripts/bci_2qp_spiral.js`: 42, 110,
       310; about 2 million regular elements) found no failure.
     - Three odd primes:
       - **210:** a clean proof text in `bci-210-proof.md`.
         - It was refereed piece by piece, then end to end, then its repairs.
         - Status: proved on paper, refereed.
         - Tested by computer with no failure: a census of 8,728 chords and 2.8 million
           regular elements, and the proof's own maps built and checked on 84 chords.
       - **330**, the spiral case `r | p − 1`: `bci-330-spiral.md`.
         - Lemma 4.4 is false there; it is repaired, and one step is replaced by `Δ^5`.
         - A referee found that BCI holds given the cited results and the `2qp` result for 110.
         - A census of 4.4 million regular elements found no BCI failure.
       - **462**, the case `q | r − 1`: `bci-462-middle.md`.
         - Only the middle step with three components breaks; it is repaired by a general
           untwisting.
         - A referee found that BCI holds given the cited results, with three small fixes
           still to write in.
         - A census of 384,000 regular elements found no failure.
       - 330 and 462 are proved by adapting the 210 proof, but neither has a clean proof text
         of its own.
       - **Every `n = 2qrp`:** a clean general proof is in `bci-2qrp-proof.md`, with the
         numbers symbolic and the 330 and 462 repairs built in.
         - A cold adversarial referee read it end to end and found it proved given the
           citations; its wording fixes are written in.
         - A census (`scripts/bci_2qrp_census.js`) on the smallest `n` for every divisibility
           case (510, 546, 930, 1218, 1806) and for `q = 5` (770, 910, 3410) found no failure.
       - **Four odd primes** (`n = 2·p1p2p3p4`, first 2310): proved on paper given the cited
         results (`bci-2m-squarefree-proof.md`, with Lemma H and (O2) in `bci-2m-o123.md` and
         (O4) in `bci-2m-o4.md`, now also by the uniform class step), with the equal
         translations (section 8.3 there) in a new form, repair A, refereed with the uniform
         class step: a referee found the earlier form unproved at the levels two or more above
         the step.
         - Refereed: the main text end to end by one referee; Lemma H, (O2) and (O4) by a
           second, who found no mathematical gap there. The repairs made between the two
           referees were checked only in part; the main text says which ("What was refereed").
         - Tested on 2310, 2730, 6006 and 6090 with no failure, and Lemma Q on 10374 with
           odd `ℓ` (16 instances with `H_2 ≠ 0`).
         - Five or more odd primes: item 1.
     - Decomposability, asked for earlier, is false in general (one chord on 42) and not
       needed.
     - It held in every test: 145 random chords on 30, 42 and 70, and 40 chords on 42 of the
       twisted family, some with two components.
     - The twist lemma removed the need for (H) in the quotient.
   - With more odd primes, decomposability is needed at every level, and the twist lemma
     must be checked there. (Superseded: three or more odd primes were treated since by the
     proofs above, and tested from 210 to 30030.)

   Also open: the wreath lemmas 1–3 in general (not needed for item 1); a Lean proof of the
   whole.

**Proved, no citation needed.**
- In Lean (`MusicConjectures/Chords/BCITwoM.lean`, standard axioms only): Lemma 2's web part and
  conjugation (`keepsWeb_lemma2`, `classShift_conj_add`), the multiplier that removes a twist
  keeps the web (`keepsWeb_twistMul`, `exists_target`), `r α ∈ P ⇒ α ∈ P` for `r` prime to `m`, and
  Lemma 3's group step (`exists_conj_eq_of_coprime`, from PaperLib's Hall conjugacy theorem,
  AI-written and agent-reviewed).
- On paper: Lemma 2 (for `n = 2 m`, `m` odd, the odd part decides); case (ii a) (faithfulness
  by the cycle argument); the multiplier step; the Sylow-fibre step (`n = e d`, `d` prime,
  `d^2 ∤ |G|`: reduces to the quotient group on `ZMod e`); if `-A` is a union of orbits of a note
  stabilizer, `G` is 2-closed on the notes. Read by an independent referee agent (2m part).

**Proved given cited theorems** (Muzychuk 1995 Theorem 3.2; Muzychuk, Discrete Math. 197/198 (1999)
589–606, doi:10.1016/S0012-365X(98)00264-7, Theorem 1.8 p. 593 and Theorem 4.9 p. 603; Pálfy 1987; Babai's lemma; Kovács–Somlai 2025; Evdokimov–Ponomarenko
2013 Theorems 4.1–4.2).
- Odd squarefree `n`: BCI (Kovács–Somlai).
- `n = 2 m`, `m` odd, `gcd(m, φ(m)) = 1` (30, 66, 70, 102, 130, …): BCI for every chord.
- `n = 2 m`, `m` odd squarefree, any number of primes: BCI for every chord, with the status and
  the further citations (DMMS, Schur–Zassenhaus, Shapiro) of item 1 of the summary above.
- Any squarefree `n`: every chord whose web group is 2-closed on the notes (Muzychuk 1995).
- Any squarefree `n`: if the Schur ring of `G` on the notes has trivial radical and no rank-2
  factor, `G` is 2-closed, so the previous line applies.
- On 42 and 66, every non-2-closed chord of the samples (15 on 42: Fano plane or kind W; 5 on 66:
  Paley biplane), through the Sylow-fibre step.

**Proved by computation.** Of the 9 subgroups of `S_6` containing the 6-cycle, all but one (order
36) have conjugate regular cyclic subgroups (`scripts/bci_adam_small.js`); the quotient checks of
the 20 chords above (`scripts/bci_fibre_quotient.js`, `bci_fibre_step.js`).

**Tested, no failure** (`scripts/bci_web_conjugacy.js`): 30, 42 (400 chords each), 66, 70, 78
(200 each), and the chords with groups above `10^8` elements by sampling (42: 111, 78: 31). The
2-closure classification (`scripts/bci_web_twoclosure.js`): 30 (1000 chords), 42 (1500), 66 (400),
70 (400), 78 (200).

**Open.**
- The radical case (Schur ring a generalized wreath product). Run on notes and blocks together
  (section "The wreath case on notes and blocks together"), the three break points become: the
  quotient with `K^δ = C_k` (Muzychuk's Theorems 3.4–3.5 on two fibres, where faithfulness can
  be lost one level down); `k^2 | |K^δ|` for odd prime `k` (never seen); and the diagonal `S_k`
  for composite `k` (always seen). Blocks on one side are blocks on the other (duality), and
  Proposition 3.2 holds on the `2 n` points.
- The Sylow-fibre step when `d^2` divides `|G|`, or when `d < n/d` (then `d^2 ∤ |G|` is not
  automatic): the 5 non-2-closed chords of the 70 sample (rank 2 on `ZMod 7`, `7 < 10`) and 4 of
  the 30 sample (on `ZMod 5`) are of this kind; 30 is covered by the `2 m` theorem, 70 too.
- `n = 4 m` in Lean (on paper: `bci-4m.md`).
- A Lean proof of the assembled argument; Muzychuk, Pálfy and Babai are not in Lean.

**Counterexamples to intermediate claims.**
- `[0,1,10,17,19,20,23]` on 30: not 2-closed on the notes, with no rank-2 coordinate (radical case).
- `[0,3,6,8,9,12,14,15,18,20,21,23,24,27,30,32,33,36,38,39]` on 42, `L` of order 2: the image
  on the cosets (1029 elements) is not the group of the coloured quotient web (`3.8 · 10^11`).
- On 42, 30 of 50 wreath conditions have cosets of `L` that are not blocks on the block side.
- On 30, twists `λ` of order 2 (11, 4, 14): conjugating by powers of `τ c` cannot remove them
  (the multiplier does).
- The order-36 subgroup of `S_6`: regular cyclic subgroups not all conjugate.
- `{0,1,4,6,12}` on 18 (`gcd(9, 6) = 3`): fails at the Pálfy step, as the theory says it must.

Status: **draft, not proved**. A plan for `n = m p` with `m = 2 q` (`q` an odd prime) and `p > m`
a prime: 42 = 6·7, 66 = 6·11, 78 = 6·13, 110 = 10·11, …. 30 = 6·5 and 70 = 10·7 have `p < m`
and are left for later. Words as in `bci-note-clocks.md`: the classes are the residues modulo `m`
(each holds `p` notes), `G` is the group of bijections keeping the blocks `x - A` of a chord `A`,
`P` the group of order `p` generated by adding `m`.

## What carries over from `q p` and `4 p`

The Lean files for `q p` and `4 p` are written for any number `m < p` of classes where they can
be: `BCIFiberSylow.lean` (a `p`-group through adding `m` lies in the fiber translations; a fiber
translation keeping the blocks moves the split classes of every block by one amount),
`exists_skew_of_sq_dvd`, `exists_conj_fib'`, `cols`, and the endgame `affineEquiv_of_cols'`,
which needs `ZMod m` to be DCI and BCI. For `m = 6` both hold: DCI by a finite check (no failure
among the 64 × 120 cases, `node scripts/bci_2qp_dci.js 6`; a `decide` proof is cheap) and BCI by
`isBCI_six`.

## Case B: `p²` divides `|G|`

As for `4 p`: a skew fiber translation in `G` is invariant under adding any difference of split
classes, so the split classes lie in a coset of a proper subgroup `H` of `ZMod m`. For `m = 6`:

- `H = 0`: at most one split class; `affineEquiv_of_cols'` with Z6 DCI and `isBCI_six`. Closes.
- `H = {0, 3}`: split classes `i`, `i + 3`; the other four classes full or empty.
- `H = {0, 2, 4}`: split classes inside one parity; the other parity a union of full classes.

In the last two the split part lives in a smaller note clock (`2 p` and `3 p` notes), where
`isBCI_twicePrime` and `isBCI_primeProduct` give an affine map between the split parts. Unlike
`4 p`, the full classes are then **coupled** to it: for `H = {0, 2, 4}` the lift of the slope
from `ZMod (3 p)` to `ZMod (6 p)` is unique (one of `u`, `u + 3 p` is odd), so the full odd
classes must be matched by the map that the even part already fixes. What closes it is a
**coloured** BCI statement on the smaller note clock: a chord together with a set of marked
classes (the full classes of the other coset), the bijection keeping both. Babai's DCI theorem on
`ZMod 3` holds for coloured digraphs, so the `q p` proof should run with colours.

**The coloured statement, made precise** (case `H = {0, 2, 4}`; `{0, 3}` is the same with the
roles of 2 and 3 swapped). By the Chinese remainder theorem write a note of `ZMod (6 p)` as
`(ε, y)` with `ε ∈ ZMod 2` and `y ∈ ZMod (3 p)`, and `π : ZMod (3 p) → ZMod 3` for the class map.
The chord is `A = {0} × A' ∪ {1} × π⁻¹ F` with `A' ⊆ ZMod (3 p)` (the split part) and
`F ⊆ ZMod 3` (the full odd classes). The note `(ε, y)` lies in the block `(δ, z) - A` exactly when

- `ε = δ` and `y ∈ z - A'` (the web of `A'`), or
- `ε = δ + 1` and `π z - π y ∈ F` (the web of `F` on three notes, lifted through `π`).

So the web of `A` is **two copies of the web of `A'`**, one per parity, **joined crosswise by
the lifted web of `F`**. Up to complement and translation `F` is empty, full, or `{0}`, and only
`{0}` is not already handled by the `3 p` theorem. What is to be shown: if a bijection of notes and
one of blocks keep both relations from `(A', {0})` to `(B', {c})`, then some affine map
`y ↦ u y + b` of `ZMod (3 p)` with `u A' + b = B'` also has `b ≡ c` modulo 3. The affine maps
from `A'` to `B'` form a coset of the affine stabilizer of `A'`; the point is that the colour
picks out a class that this coset reaches.

**Proof of the one-map coloured statement (sketch).** Take the *one-map* form: the coloured
structure `X_A` on notes and blocks of `ZMod (3 p)` with two relations, the web of `A'`
(`y ∈ z - A'`) and the class pairing (`π y = π z`), and a single pair (bijection of notes,
bijection of blocks) from `X_A` to `X_B`, where `X_B` pairs `y` with `z` when `π z - π y = c`
(the 6p web gives exactly this pairing between notes of one parity and blocks of the other). Let
`K ≤ G(A')` be the group of `X_A`; it contains the adding maps of `ZMod (3 p)`.

1. *No skew fiber translation.* All three classes of `A'` are split (`{0, 2, 4}` is generated
   by any two of its elements, and a single split class is `H = 0`). A skew fiber translation in
   `K ≤ G(A')` would put the split classes in a coset of a proper subgroup of `ZMod 3`
   (`BCIFiberSylow`), so there is none, and `p²` does not divide `|K|`
   (`exists_skew_of_sq_dvd`, which works in any group of block-keeping maps containing the
   adding maps).
2. *Case A of `q p` inside `K`.* The Sylow step for `p` and the conjugation of the 3-cycle in
   the group induced on the three classes go through: the subgroups of `Sym(3)` containing a
   3-cycle are `A3` and `S3`, and in both every 3-cycle is conjugate to `x ↦ x + 1` or its
   inverse (the obstacle of order 36 needs six classes). Every conjugating element is taken in
   `K`, so the map obtained is an affine map `y ↦ u y + b` that is still an isomorphism
   `X_A → X_B`.
3. *Reading off the colour.* An affine map renames the note `y` as `u y + b` and the block
   `z - A'` as `(u z + 2 b) - B'` (as `u (z - A') + b = (u z + 2 b) - B'`). A pair with
   `π z - π y = d` goes to a pair with difference `ū d + b̄`, so the pairing `d = 0` of `X_A`
   goes to `d = b̄`; keeping it as the pairing `d = c` of `X_B` is exactly `b ≡ c` modulo 3. So
   `u A' + b = B'` and `b ≡ c`, as wanted.

So the coloured theorem holds in its one-map form, by the `q p` proof run in `K`; a Lean
version would reuse `exists_conj_fib'` and `exists_affine_of_conj` with `K` in place of the
group of the web.

**What remains for case B (`H = {0, 2, 4}`): reducing to one map.** An isomorphism of the
`6 p` webs gives, after the parity split, **four** maps: `(φ₀, ψ₀)` and `(φ₁, ψ₁)` keep the
two copies of the web of `A'`, while `(φ₀, ψ₁)` and `(φ₁, ψ₀)` keep the class pairing. The
one-map form needs `φ₀ = φ₁` and `ψ₀ = ψ₁` up to the group, that is an isomorphism of the
`6 p` webs commuting with adding `3 p`. Equivalently: `f ∘ (+3p) ∘ f⁻¹` is conjugate to
`+3p` in the group of the web of `B` (a Sylow 2 question in a group whose 2-part can be
large, since full classes give many automorphisms). **Open.** `H = {0, 3}` has the same gap
with `+2p` and Sylow 3.

Probe (`node scripts/bci_2qp_coupling.js N 2000`): chords with split classes in `{0, 2, 4}` or `{0, 3}` and a random pattern
of full classes, against the same split part with every other full pattern of the same size;
about 9 600 pairs each on 30, 42, 66 and 78, from 1 450 to 2 080 with one web, **every one of them
affine**. No counterexample.

Exhaustive check (`node scripts/bci_2qp_coset_exhaustive.js scripts/bci_families.js N H [max split notes]`):
every chord of at most `n/2` notes whose split classes are exactly a coset of `H`, up to affine
maps, grouped by a colour-refinement invariant of the web; every pair sharing an invariant tested
for a web isomorphism. No pair with the same web fails to be affine:

| n | H | chords | affine classes | pairs tested | same web, not affine |
|---|---|---|---|---|---|
| 30 | {0,3} | 7 950 | 168 | 2 | 0 |
| 30 | {0,2,4} | 114 750 | 1 100 | 46 | 0 |
| 42 | {0,3} | 137 298 | 1 180 | 32 | 0 |
| 42 | {0,2,4} | 1 183 693 | 4 930 | 200 | 0 |
| 66 | {0,3} | 1 177 935 | 3 546 | 128 | 0 |
| 78 | {0,3} | 3 362 931 | 7 064 | 340 | 0 |

(66 and 78 with `{0,2,4}` are too large for this loop: 33 and 39 split notes.)

## Case A: `p²` does not divide `|G|`: the obstacle

Babai's Sylow step for `p` works as before. The second step needs, inside the centralizer `C` of
`P` in `G`, the renamed copy `s` of adding `p` conjugate to a power of adding `p`. The kernel of
the action of `C` on the six classes is `P` (as `p²` does not divide `|G|`), so this is a
statement in the group `C̄ ≤ Sym(6)` induced on the classes: every 6-cycle of `C̄` should be
conjugate in `C̄` to a power of `x ↦ x + 1`. (Any lift then works: the remaining factor lies in
`P` and the orders force it to be `1`.)

**This fails for one group** (`node scripts/bci_2qp_class_groups.js 6`, all nine subgroups of `Sym(6)` containing the 6-cycle): a
group of order 36 inside `S3 ≀ Z2` (it keeps the two parities) has six 6-cycles not conjugate to
powers of `x ↦ x + 1`. For `m = 4` no subgroup fails, which is why `conj_four` closes.

The bad group of order 36 is **not 2-closed**: its 2-closure is `S3 ≀ Z2`, of order 72, where every
6-cycle is conjugate to a power of `x ↦ x + 1`. The eight others are 2-closed. So:

- `G` is 2-closed, as the group of the web (a graph on notes and blocks) that keeps the two sides.
- `C = C_G(P)` is 2-closed too: if `h` keeps every orbital of `C`, it keeps the orbital set
  `{(x, x + m)}`, so `h` commutes with adding `m`, and `h ∈ G^(2) = G`.
- **Open step**: is the group `C̄` that `C` induces on the classes (of notes and of blocks)
  2-closed, or can the conjugation be done in its 2-closure? With kernel `P` semiregular, a
  permutation of the classes keeping the orbitals of `C̄` lifts to the notes when a `ZMod p`-valued
  cocycle on pairs of classes is a coboundary; that is the point to settle.

The class group acts on twelve points: six classes of notes and six classes of blocks (the
blocks `x - A` grouped by `x` modulo `m`), adding `1` acting on both. With the bad group of order 36
on the notes and the same group, relabelled by a power of `x ↦ x + 1`, on the blocks (the six
relabellings that keep the group and adding `1`), the 2-closure on the twelve points has order 72
in every case (`node scripts/bci_2qp_twist.js`, about 2 min). So **if the class group on the
twelve points is 2-closed, the bad group cannot occur** (for these block actions; other
actions of the group on the blocks, not conjugate inside `Sym(6)`, are not checked yet).

The remaining lemma is then a lifting statement. Write each element of `C` as a permutation `ḡ`
of the twelve classes with offsets `a_g(i) ∈ ZMod p` (as `C` commutes with adding `m`). A
permutation `h̄` keeping the orbitals of `C̄` lifts to an element of `C^(2) = C` when offsets
`b(i)` exist with `b(j) - b(i)` equal to the offset difference of an element of `C` that sends
`(i, j)` like `h̄`, on every pair of classes where the orbital of `C` is a matching (the stabilizer
adds no offset). This is a `ZMod p` cochain problem on that graph of pairs: it is solvable when
the given differences add up to `0` around every cycle. Not settled.

**Data from the groups of webs** (`scripts/bci_web_aut.js` computes the order of the group of
a web by orbits along a base; `bci_2qp_aut_sample.js` samples chords built from classes modulo a
divisor, each class empty, full or random; `bci_2qp_centralizer.js` enumerates small groups and
the class group of the centralizer of adding 6):

- Case A is **not** trivial: on 42 about a third of the sampled structured chords with `49 ∤ |G|`
  have a group larger than its affine part (orders 126, 168, 252, 2 688, … and very large ones
  from wreath-like symmetries); on 30 likewise. Random unstructured chords never do (287 of 287
  on 42 are affine only).
- For every such group small enough to enumerate (up to 200 000 elements: 5 chords on 42, 2 on 66),
  the class group of the centralizer has order 6, 18 or 24 and is **never** the bad group of
  order 36; every 6-cycle in it is conjugate to a power of `x ↦ x + 1`.

So the obstacle has not been met on an actual chord, but the sample of small non-affine groups is
thin, and the large ones (where the group is a wreath-like product) are not covered.

**Where the extra symmetries come from: fibre kernels.** For a prime `r` dividing `n`, let `K_r`
be the subgroup of `G` keeping every class modulo `n / r` (of notes and of blocks); it contains
the `r` adding maps of multiples of `n / r`. On the sampled structured chords
(`node scripts/bci_2qp_fibre_kernel.js scripts/bci_web_aut.js N 1500`):

| n | groups larger than affine | some `K_r > r` | some `r²` divides `|K_r|` | split classes mod `n/r` in a coset |
|---|---|---|---|---|
| 42 | 87 | 87 | 87 | 87 |
| 30 | 131 | 131 | 130 | 130 |

The one exception on 30 (`[0,2,6,8,12,14,18,20,23,24,26,28]`, group of order 720) is a `p < m`
note clock (5 < 6), outside the `p > 2 q` family here. Examples on 42: `[3,6,8,29,30]` (order
168) keeps the classes modulo 21, with one full pair `{8, 29}` and three split classes
`{3, 6, 9}` inside the coset `3 ZMod 21`; `[2,3,4,9,10,16,17,18,23,24,25,30,31,32,37,38,41]`
(order 126) keeps the classes modulo 14, five full and two split.

This suggests the **reduction lemma** to prove: *if the group of the web of `A` on `2 q p` notes
is larger than its affine part, then for some prime `r` dividing `n`, `r²` divides `|K_r|`.*
Then for `r = 2, 3` every element of order `r` in `K_r` is a fibre translation (on a fibre of
2 or 3 notes the only `r`-cycles are adding `± n / r`), so `K_r` holds a skew fibre translation
and the split classes modulo `n / r` lie in a coset of a proper subgroup
(`BCIFiberSylow`, which does not need `r` to be large); for `r = p` it is case B. Either way
`A` is built from a smaller note clock, and the coupling between its split part and its full
classes is the coloured statement above. The lemma has the shape of the Schur ring dichotomy
over cyclic groups (a Schur ring over `ZMod n` is a tensor product, a generalized wreath product,
or cyclotomic up to small cases: Leung and Man, J. Algebra 183 (1996) and 197 (1997); Evdokimov
and Ponomarenko for its use on CI questions): the generalized wreath case is exactly a big fibre
kernel, and the cyclotomic case gives a group inside the affine maps. Whether it applies to the
group of a web (which acts on notes and blocks, not on one copy of `ZMod n`) is the point to
check; pages to add when it is used.

**The Schur ring of a web group, checked.** The group `G` of the web, restricted to the notes,
contains the adding maps as a regular subgroup, so the orbits of the stabilizer of note 0 form a
Schur ring over `ZMod n` (Schur's theorem; Wielandt, *Finite Permutation Groups*, Academic Press
1964, Theorem 24.1). In Lean the classification of Schur rings over cyclic groups is
`Algebra.SchurRing.isTraditional_of_isCyclic` (`KnownResultsPaperLib/Algebra/SchurRing/CyclicClassification.lean`),
and `KnownResultsPaperLib/Combinatorics/NormalCirculant.lean` already runs the same case split on
the Schur ring of the group of a circulant (`cayleySchurRing`), with
`ZMod.eq_self_of_sub_eq_mul_sub` for the orbit case. Computed for the sampled chords
(`node scripts/bci_2qp_schur.js scripts/bci_web_aut.js N 800`):

| n | `G` affine only, ring cyclotomic | `G` larger, ring a generalized wreath product | `G` larger, ring cyclotomic |
|---|---|---|---|
| 42 | 80 | 87 (27 of them not faithful on the notes) | 0 |
| 30 | 94 | 128 (39 not faithful) | 1 |

"Not faithful" means some symmetry moves only blocks (equal blocks, when the chord repeats under
some adding map). On 42 the dichotomy matches exactly: the ring is cyclotomic precisely when `G`
is affine, and a generalized wreath product (subgroups `L < U` of `ZMod n`, every basic set
outside `U` a union of cosets of `L`) precisely when `G` is larger. The exception on 30 is the
`p < m` chord above: its ring is cyclotomic (basic sets of sizes 1 and 4) but `G` has order 720,
because the ring is only the 2-closure on the notes and is coarser than `G`.

**The ring is not enough: two kinds of chords.** Two checks show that the Schur ring on the
notes does not decide whether `G` is affine, even for `p > 2 q`:

- On 42, the chord `[3,7,9,14,15,21,27,33,39]` has a cyclotomic ring (basic sets of sizes 1
  and 6) and a group of order 30 240. In coordinates `ZMod 6 × ZMod 7` it is
  `{1, 2} × {0} ∪ {3} × ZMod 7`: every fibre along `ZMod 7` is empty, the point `0`, or full, so
  every permutation of the `ZMod 7` coordinate (applied to notes and blocks at once) keeps the
  web. This is the normality failure of Evdokimov and Ponomarenko (the ring contains every unit
  that is `1` modulo `n / p`), and the 30 example above is the same thing with `p = 5`. So
  **"cyclotomic ⇒ affine" is false for `p > 2 q` as well**; step 1 below is replaced by
  the kind T.
- On 42, the chord `[2,4,7,8,16,22,32,35]` (group of order 2 016, affine part 252) is, in
  `ZMod 2 × ZMod 3 × ZMod 7`, `{0} × {1, 2} × {1, 2, 4} ∪ {1} × {1, 2} × {0}`: the fibres along
  `ZMod 7` are the Fano plane `{1, 2, 4}` or a point, and the group of the Fano plane's web
  (order 168, acting 2-transitively on the seven points) acts on that coordinate. Its ring is a
  generalized wreath product (`L` of order 2, `U` of order 6), but the chord has no wreath
  structure of its own: the ring is coarser than the chord.

So the reduction lemma is stated on the chord, not on the ring. Write `A` for the chord on
`ZMod n`.

- **Kind W** (wreath): subgroups `0 < L ≤ U < ZMod n` and a coset `t + U` such that `A` minus
  `t + U` is a union of cosets of `L`.
- **Kind T** (tensor): `n = d e` with `gcd(d, e) = 1` and `d ≥ 4`, and in the coordinates
  `ZMod e × ZMod d` every fibre `{y : (k, y) ∈ A}` is empty, all of `ZMod d`, one set `R`, or
  its complement, for one `R` whose web on `d` notes is larger than its affine part: a point
  (group `Sym(d)`), or a cyclic difference set whose design is 2-transitive (the Fano plane on 7,
  the projective plane on 13 for 78, the (11, 5, 2) biplane for 66; Kantor's list,
  W. M. Kantor, "Classification of 2-transitive symmetric designs", Graphs Combin. 1 (1985),
  165–166, main theorem, p. 165, of which the designs with a cyclic regular group on points are
  the projective spaces and the 11-point biplane).

**Easy half (proved; in Lean in `Chords/BCITwoQP.lean`).** Either kind makes `G` larger than
its affine part.

- *W:* let `K(U, L)` add an element `l_X ∈ L` on each coset `X` of `U`, the same `l_X` on the
  notes of `X` and on the blocks `z - A` with `z ∈ X` (write a block by its `z`, as in the web:
  note `y` lies in block `z` when `z - y ∈ A`). It keeps the web: when `z - y ∈ U` the two moves
  are equal and the difference is kept; otherwise `z - y` changes by an element of `L`, and it
  stays in `A` or out of it because `A` outside `t + U` (here `U`, after translating `A` by `-t`)
  is a union of cosets of `L`. `K(U, L)` has `|L| ^ (n / |U|) ≥ |L|²` elements. Not all of them
  need be outside the affine maps: on 4 notes, adding 2 on the odd notes is `x ↦ 3 x`. But when
  `U` has at least three cosets, adding `l ≠ 0` on one coset `g + U` alone is not affine: an
  affine map fixing `0` fixes a subgroup of notes, here one holding `U`, a third coset `h + U`
  and `g - h + U`, so also `g`, which is moved. (With two cosets, an affine `x ↦ u x` with
  `u - 1` killing `U` needs `u = 1 + n/2` to be a unit, so `4 | n`; for `2 q p` the case does not
  arise.) In Lean: `exists_nonaffine_of_isWreath` (`Chords/BCITwoQP.lean`).
- *T:* a symmetry `σ` of the web of `R` (a bijection of the `d` notes and one of the `d` blocks)
  acts on the `ZMod d` coordinate of notes and blocks; it keeps the relations "in `R`", "not in
  `R`", "always" and "never", so it keeps the web of `A`, and it is not affine since `σ` is not
  (`keepsWeb_prodMap_of_isTensor`, `KeepsWeb.comap`, `not_affine_of_crt`).

**Step 2, generalized wreath ⇒ big fibre kernel, is then immediate.** For a prime `r` dividing
`|L|`, the elements of `K(U, L)` that add multiples of `n / r` keep every class modulo `n / r`,
so they lie in the fibre kernel `K_r` and give `r ^ (n / |U|) ≥ r²` elements. More directly, the
classes modulo `n / r` outside `t + U` are full or empty, so **the split classes lie in the
coset `t + U`**: the coset structure of case B, for every prime `r` dividing `|L|`, without the
skew-translation argument.

**Hard half (tested, not proved): if `G` is larger than its affine part, `A` is of kind W or T.**
`node scripts/bci_2qp_reduction.js scripts/bci_web_aut.js N SAMPLES seed` samples five families
(classes modulo a divisor, kind-T fibres, nested wreaths, unions of orbits of a unit, random
chords) and reports every chord whose group is larger than affine with neither kind, and every
chord of either kind whose group is affine:

| n | distinct chords | larger than affine: W | larger: T | affine | exceptions |
|---|---|---|---|---|---|
| 42 | 624 (seed 5) | 309 | 24 | 291 | 0 |
| 42 | 800 (seed 21) | 395 | 38 | 367 | 0 |
| 30 | 759 (seed 13) | 390 | 31 | 338 | 0 |
| 66 | 441 (seed 7) | 224 | 13 | 204 | 0 |
| 78 | 381 (seed 9, first 600 samples; the run is slow) | 193 | 18 | 170 | 0 |

(Before kind T allowed difference sets, the first run on 42 flagged exactly the two Fano chords,
`[2,4,7,8,16,22,32,35]` and `[1,10,11,14,20,23,25,26,28,29,34,37,38,40]`, both of order 2 016.)

**Where this leaves the proof.** The two kinds are the two cases of Muzychuk's induction for
circulants (J. Combin. Theory Ser. A 72 (1995), Section 3): kind T is his primitive base, where
Burnside–Schur leaves a 2-transitive group of the `ZMod d` coordinate (Lemma 3.1), and kind W is
his imprimitive step, where the kernel on a block system is large. What BCI needs is the
two-sided form of his Theorem 3.2 (p. 123): *in a group of bijections of notes and of blocks
that is the group of a web (so 2-closed on notes and blocks together) and contains the adding
maps, every subgroup that adds like `ZMod n` on both sides (cyclic of order `n`, regular on the
notes and on the blocks) is conjugate to the adding maps.* For squarefree `n` this would give
BCI for every squarefree `n` at once, not only `2 q p`; it is not in the BCI literature listed in
`bci-note-clocks.md` (Dobson and Robson, 2024, still ask which groups are BCI). So the plan
becomes:

1. *Kind T:* reduce to a coloured statement on `ZMod e` (three colours of fibre) and to the
   uniqueness of `R` on `ZMod d` up to affine maps; for `R` a point this is trivial, for the
   Fano plane and the 13-point plane it is a finite check.
2. *Kind W:* the two-sided Theorem 3.2 by induction on `|G|`, following Muzychuk's imprimitive
   step, with the coloured statement for the coupling of `A` inside `t + U` with the full cosets
   of `L` outside it (for `2 q p` this is the coloured `q p` statement of case B, whose one-map
   form is sketched above and whose four-map → one-map step is open).
3. Both need the Sylow-type step that the conjugate of `K(U, L)` (or of the `ZMod d` symmetries)
   inside the group of `B` can be moved back by `G(B)`; that is the open four-map → one-map
   question again, now in its general form.

This is where Muzychuk's proof (J. Combin. Theory Ser. A 72 (1995), Section 3, Theorem 3.2, p. 123)
uses 2-closure throughout; his induction is on the order of a 2-closed group, and his composite
step (Theorem 3.6, pp. 131–134) shows the Schur ring is a tensor product.

## The two-sided statement, tested; odd `n` known; even `n = 2 m` reduced to the odd part

**Tested.** `scripts/bci_web_conjugacy.js` lists the group `G` of the web of a chord, finds its
cyclic subgroups that are regular on the notes and on the blocks, and checks that each is
conjugate in `G` to the adding maps (`WebConjugacy` in `BCITwoQP.lean`). When `G` has more than
a cap of elements it draws uniform elements from a stabilizer chain instead, and for each regular
one checks that the chord seen from it is an affine image of `A` (Babai's lemma); sampling can
miss a failure but not invent one. The checker fails where it must: every chord on 8 notes
(8 failures out of 63), samples on 16 and 24, and the known witnesses `{0,1,4,6,12}` on 18,
`{0,1,2,13}` on 24, `{0,1,4,9,18}` on 27. It passes on 6, 9, 10 (every chord) and 12.

| `n` | chords (seed 5, mixed samplers) | listed in full | sampled | failures |
|---|---|---|---|---|
| 30 | 400 | 285 | 115 (100 000 draws each) | 0 |
| 42 | 400 | 274 | 126 (100 000 draws each) | 0 |
| 66 | 200 (cap 100 000) | 113 | 87 (40 000 draws each) | 0 |
| 70 | 200 (cap 100 000) | 114 | 86 (40 000 draws each) | 0 |
| 78 | 200 (cap 100 000) | 116 | 84 (40 000 draws each) | 0 |

Every sampled chord met regular subgroups other than the adding maps, and all of them
were conjugate to it. The kind-T chords `[3,7,9,14,15,21,27,33,39]` and the two Fano chords on 42,
and the exception on 30, pass in full.

**Odd squarefree `n` is known.** I. Kovács and G. Somlai, "Dihedral groups of square-free order
are DCI-groups", arXiv:2509.02778 (2025), Theorem 1.3 (p. 2): for `n > 1` odd and squarefree,
the dihedral group of order `2 n` is DCI. The web of `A` is the Cayley graph of that group on the
reflections `r^a s`, `a ∈ A`, and its automorphisms send `r^a s` to `r^(u a + c) s`; so every odd
squarefree `n` is BCI (105, 165, 1155, …; Morris had two and three primes). This is a preprint.
It does not reach even `n`: Kovács and Somlai remark (p. 1, after their Theorem 1.2, which quotes
Dobson, Muzychuk and Spiga) that a non-abelian dihedral group of order `2 n` with `n` even is not
DCI, having involutions inside and outside its centre; its CI property for `n` = 30 or 42 was not
found anywhere. Their Theorem 3.1 (p. 5) allows any squarefree degree and Lemma 3.2 only needs
`4` not to divide it, but the regular action for `n = 2 m` has degree `4 m`, which is not
squarefree; Section 4 assumes `n` odd and squarefree (p. 9). What is open is therefore `n = 2 m`
and `n = 4 m` with `m` odd and squarefree, a product of at least two primes: 30, 42, 60, 66, 70,
78, 84, ….

*Coloured form (derived here from their statements, the proof not checked line by line).* Their
Theorem 2.3 (p. 4) gives the CI property of the Schur ring of every minimal group, in their sense
(p. 4), containing the right translations of the dihedral group. Let `K` be the group of a
coloured Cayley digraph of it; `K` is 2-closed. Take a minimal group `G ≤ K` complete in `K` (p. 4):
every regular copy of the dihedral group in `K` that is conjugate to the translations in the
symmetric group is conjugate in `K` into `G`. The 2-closure of `G` lies in `K` and has the same
Schur ring, so by Hirasaka and Muzychuk's Theorem 2.6 (as Kovács and Somlai quote it, p. 4) the
regular copies are conjugate there, hence in `K`; Babai's lemma (as quoted there, p. 4) gives CI for
coloured Cayley digraphs. In particular every odd squarefree `m` is BCI for pairs of chords (one
affine map taking `A_0` to `B_0` and `A_1` to `B_1`), which is the hypothesis of Lemma 1 below.

**Even `n = 2 m`, `m` odd: two lemmas.** Write `ZMod n = ZMod 2 × ZMod m` and `A_ε` for the
residues `x` with `(ε, x) ∈ A`. Note `(ε, y)` lies in block `(δ, z)` iff `z - y ∈ A_(δ - ε)`.
Let `τ` add `(1, 0)` (adding `m`), and `T_m` the adding maps of odd order (adding `(0, s)`).

*Lemma 1 (lifting).* If bijections `h` of the notes `ZMod m` and `h'` of the blocks keep both
webs, `A_0` and `A_1`, then `(ε, y) ↦ (ε, h y)` on notes and `(δ, z) ↦ (δ, h' z)` on blocks keep
the web of `A`. So if `ZMod m` is BCI for pairs of chords (one affine map `x ↦ u x + t` taking
`A_0` to `B_0` and `A_1` to `B_1` whenever one pair of bijections takes both webs to both), then
two chords on `n` notes whose webs correspond by such a lifted pair are affine images
(multiplier `(1, u)`, shift `(0, t)`).

*Lemma 2 (the odd part decides).* Let `C ≤ G` be cyclic of order `n`, regular on notes and on
blocks, with the same odd part as the adding maps (`C^2 = T_m`). Then `C` is conjugate to the
adding maps in `G`. Proof: `C = T_m × ⟨c⟩` with `c` of order 2. It commutes with `T_m` and swaps
the two `T_m`-orbits on each side, so `c` sends `(0, y) ↦ (1, y + a)`, `(1, y) ↦ (0, y - a)` on
notes and the same with some `b` on blocks. As `c` keeps the web, `b - a` keeps `A_0` and `a + b`
keeps `A_1` under adding. Let `β = (a - b) / 2` (`m` is odd), and `g` add `0` to the notes
`(0, y)`, `a` to the notes `(1, y)`, `β` to the blocks `(0, z)` and `β + b` to the blocks `(1, z)`.
The four shifts between note and block orbits are `β`, `β + b - a = -(a - b)/2` (both keep
`A_0`) and `β + b = (a + b)/2`, `β - a = -(a + b)/2` (both keep `A_1`), so `g ∈ G`; `g τ g⁻¹ = c`
and `g` commutes with `T_m`, so `g` conjugates the adding maps to `C`.
In Lean (`Chords/BCITwoM.lean`): the periods from `c` (`periods_of_keepsWeb_classSwap`), `g`
keeps the web (`keepsWeb_lemma2`) and conjugates adding `m` to `c` (`classShift_conj_add`).

So for `n = 2 m` the two-sided statement reduces to: *the odd parts `C^2` and `T_m` are conjugate
in `G`.* These are cyclic of order `m`, each with two orbits of notes and two of blocks; the web
of `A` seen from `T_m` is four webs over `ZMod m` (`A_0` twice, `A_1` twice) between the four
orbits. Lemma 2 needs only `m` odd, not squarefree.

What this leaves:

1. The odd parts. `T_m` and `C^2` both have odd squarefree order `m`. Not every group with two
   such subgroups conjugates them (on two orbits, `ZMod p × ZMod p` holds `(t, t)` and `(t, 2 t)`),
   so the proof has to use that the group is the group of a web.

   *Lemma 3 (Hall step).* If some conjugate `C' = C^g` (`g ∈ G`) makes `H = ⟨T, C'⟩` solvable
   with the `π(m)`-part of `|H|` equal to `m`, then `C` is conjugate to `T` in `G`. Indeed `T_m`
   and `C'^2` are then Hall `π(m)`-subgroups of `H`, conjugate in `H` by P. Hall's theorem (as
   Kovács and Somlai use it, Lemma 4.4, p. 11, citing Gorenstein, *Finite groups*, Theorem 6.1.4);
   conjugating `C'` so that its odd part is `T_m`, Lemma 2 applies.
   In Lean, the group step: `exists_conj_eq_of_coprime` (`Chords/BCITwoM.lean`), from PaperLib's
   Hall conjugacy theorem.

   For `H = ⟨T, C⟩` itself this often fails (`scripts/bci_2m_hall_probe.js`, the 400 chords on 30
   of the table above whose group has at most 20 000 elements, up to 20 subgroups `C` each): `H`
   was solvable with `π(m)`-part `m` in 1581 cases, solvable with a larger part in 676, and not
   solvable in 627 (for instance `|H| = 360` inside `|G| = 720` for
   `[0,2,3,5,8,9,10,14,15,21,26,27]`). But a conjugate always did
   (`scripts/bci_2m_hall_conjugate.js`, exact derived series): on 30, all 2084 subgroups `C`
   tested (chords whose group has at most 1500 elements, up to 20 each) have a conjugate `C'`
   with `⟨T, C'⟩` solvable and of `π(m)`-part `m`; on 42, all 2583 (group at most 2000 elements).

   So what is left for `2 m` is **the Hall claim**: every regular cyclic `C` has a `G`-conjugate
   `C'` with `⟨T, C'⟩` solvable of `π(m)`-part `m`. Kovács and Somlai's Sections 3 and 4 suggest
   the proof. Their Theorem 3.1 (p. 5), after Muzychuk (Discrete Math. 197/198 (1999), Theorem
   1.8, as they quote it, p. 5), makes the minimal overgroups of a regular dihedral group of
   squarefree degree solvable, and Proposition 3.7 (p. 8) then uses a Hall subgroup of odd order
   to make the orbits of the odd part a block system. Here: the web group is faithful on the notes
   when `A` is not periodic (two blocks with the same notes differ by a period of `A`), so it is a
   group of squarefree degree `2 m` holding the regular cyclic `T`; the overgroups to minimise are
   those into which every regular cyclic `C` (on notes and blocks) can be conjugated. Their
   proofs only move such subgroups by conjugation, and a smaller family of subgroups to move makes
   minimality easier, not harder; whether Theorem 3.1 and Lemma 3.2 go through for this family,
   and whether solvability then gives a `π(m)`-part `m` (their Lemma 4.4 (i), p. 11, gets the odd
   primes of `|G|` right, not their exponents; their Case 1, p. 10, allows `p²`), are the next
   questions. Their Remark (p. 10) shows the need for solvability with the incidence graph of a
   projective plane, which is the web of a difference set (on 7 notes, the set `R` of our Fano
   chords).
   *What the circulant-object theory gives, and why it is not enough by itself.* M. Muzychuk and
   I. Ponomarenko, "Testing isomorphism of circulant objects in polynomial time", arXiv:1812.06246
   (J. Combin. Theory Ser. A 169 (2020) 105128), Theorem 2.1 (p. 4), which collects Theorem 1.8
   (p. 593: `≼`-minimal groups containing a regular cyclic group are solvable, in any degree) and
   Theorem 4.9 (p. 603: a chain of block systems with prime ratios, the largest prime in the
   smallest blocks) of Muzychuk, Discrete Math. 197/198 (1999) 589–606,
   doi:10.1016/S0012-365X(98)00264-7 (`≼` defined p. 593; minimality passes to block quotients,
   Proposition 4.1, p. 598): for a cyclic group of
   order `n = p_1 ⋯ p_d` (`p_1 ≥ … ≥ p_d`), every group minimal for their order `≼` (p. 3) among
   the overgroups of the translations is solvable, and the cosets of the subgroups of orders
   `p_1 ⋯ p_i` are block systems of it. Corollary 2.4 (p. 5) puts every such minimal group inside
   an iterated wreath product `Wr(C)` of the groups `AGL(1, p_i)`, where all regular cyclic
   subgroups are conjugate (Lemma 2.3, p. 5). Their `≼` (p. 3) is a preorder, not required to
   compare a group with its subgroups only; the sense used here: take `L ≤ G` minimal under
   inclusion among the overgroups of `T` with `L ≼ G`. As `≼` is transitive, a subgroup
   `L' ≤ L` with `L' ≼ L` has `L' ≼ G`, so `L` is `≼`-minimal, and conjugating inside `G` keeps
   the conjugate in `G`, as in Muzychuk's definition of `≼` (p. 593). For a chord
   without a period the web group `G` is faithful on the notes (two blocks with the same notes
   differ by a period), so it is the group of a circulant object (the family of blocks) on `n`
   notes, and the proof of their Theorem 1.1 (p. 6) applies inside `G`: every regular cyclic `C`
   has a `G`-conjugate inside a minimal `L ≤ G`, with `T ≤ L ≤ Wr(T)` and `L` solvable. For
   `n = 2 m` the last block system is the cosets of the subgroup of order `m`, the parity classes:
   so `L` keeps even and odd notes as blocks, and `T_m` and the odd part of the conjugate of `C`
   (odd order, so fixing both classes) have the same orbits on the notes, which is all that is
   used below, `G` being faithful on the notes.

   This cannot prove too much: it holds for every circulant object, and gives an isomorphism
   inside `Wr(T)`, which is larger than the affine maps (for 8, 16, 18 the failing chords of the
   table above are circulant objects as well). What is left is where the web enters: inside
   `L`, conjugate the odd part of `C` to `T_m`. Seen from `T_m`, the web is four webs over
   `ZMod m` around a 4-cycle of orbits, `N_0 – B_0 – N_1 – B_1 – N_0`, carrying `A_0`, `A_1`,
   `A_0`, `A_1` (`N_ε`, `B_δ` the notes and blocks of parity `ε`, `δ`). On each edge of the cycle
   the two odd parts are conjugate by the odd squarefree result (Kovács and Somlai); the question
   is whether the four conjugating maps can be chosen to agree at the four vertices, a holonomy
   around the cycle. Lemma 2 is the case where the odd parts already coincide, and there the
   holonomy is killed by halving (`β = (a - b)/2`), which uses `m` odd.

   *The holonomy closes when `gcd(m, φ(m)) = 1`* (30, 66, 70, 102, …; not 42 or 78, where 3
   divides `p - 1`). Assume (F): `A_0` and `A_1` are aperiodic in `ZMod m` and `A_1` is not a
   translate of `A_0`. Then for every regular cyclic `C ≤ G`, `C` is conjugate in `G` to `T`.

   1. *Same note orbits.* By the step above (Muzychuk–Ponomarenko, Theorem 2.1, p. 4), a
      conjugate `C'` of `C` lies in a group `L ≤ G` keeping the two parity classes of notes as
      blocks; its odd part `C'^2` has odd order, so fixes both classes, and its orbits on the
      notes are the two classes, as for `T_m`.
   2. *Faithful on the even notes.* Let `K ≤ G` keep both parity classes of notes. An element of
      `K` fixing every even note fixes every block: block `(δ, z)` meets the even notes in
      `z - A_δ`, and under (F) these `2 m` sets are distinct. It then fixes every odd note, whose
      blocks `(δ, z)`, `z - y ∈ A_(δ - 1)`, determine it because `A` is aperiodic in `ZMod n`
      (which (F) implies: a period `(0, s)` would be one of `A_0`, a period `(1, s)` would make
      `A_1 = A_0 + s`).
   3. *Pálfy on `m` points.* `T_m` and `C'^2` lie in `K` and act on the `m` even notes as regular
      cyclic groups. Every permutation group on `m` points is the group of a relational structure
      (its orbits on `m`-tuples), so by Pálfy's theorem (European J. Combin. 8 (1987) 35–43, main
      theorem; see `bci-note-clocks.md`) and Babai's lemma, when `gcd(m, φ(m)) = 1` any two
      regular cyclic subgroups of a permutation group of degree `m` are conjugate in it. So some
      `k ∈ K` makes `(C'^2)^k` and `T_m` agree on the even notes, and by 2 they are equal.
   4. *Lemma 2* then conjugates `C'^k` to `T`.

   With Babai's lemma this proves, for `gcd(m, φ(m)) = 1`: *a chord `A` on `2 m` notes
   satisfying (F) is an affine image of every chord with the same web.* It rests on Muzychuk's
   Theorem 1.8 and 4.9 (Discrete Math. 197/198 (1999)) as Muzychuk and Ponomarenko quote them,
   and on Pálfy's theorem. Checked (`scripts/bci_2m_parity_check.js`, the mixed chords of the
   table above whose group has at most 20 000 elements, up to 20 subgroups `C` each): step 1 held
   for every `C` (256 chords on 30, 245 on 42), and under (F) the faithfulness of step 2 held for
   all 207 chords on 30 and 189 on 42; 49 and 56 chords fail (F).

   Left for `2 m`: (i) `gcd(m, φ(m)) > 1`, as 42 and 78, where step 3 needs the web, not only
   the group, since `ZMod 21` and `ZMod 39` are not CI for all relational structures; (ii) the
   chords outside (F). A chord with a period reduces to a smaller note clock (a chord with the
   same web has the same period, the webs of the quotients correspond, and a unit of the quotient
   lifts), so take `A` aperiodic in `ZMod n`.

   *(ii a) `A_1 = A_0 + s`, `s ≠ 0`, `A_0` aperiodic: closes.* Step 2 still holds. Label a block
   by its parts on the even and on the odd notes: block `(0, z)` has parts `z - A_0` and
   `z - s - A_0`, block `(1, z)` has `z - s - A_0` and `z - A_0`. So the blocks are the edges
   `a — a - s` and `a — a + s` of a bipartite graph on two copies of `ZMod m` (the labels `a`,
   `b` of the translates of `A_0`), each label on one side has the two neighbours `a ± s`, and
   the graph is a union of cycles of length `2 ord(s) ≥ 6` (`m` odd). An element fixing the even
   notes fixes every `a`, so it fixes every `b` (two consecutive `a` on a cycle of length at
   least 6 have one common neighbour), hence every block and every odd note. Checked: faithful
   for the 4 such chords of the 30 sample.

   *(ii b) A periodic half: breaks at a twist.* Step 2 fails (none of the 45 chords of the 30 sample
   with a periodic, empty or full half is faithful on the even notes), but step 3 can be done twice. Let `Q` be the elements of `K` fixing
   every even note. After step 3 on the even notes, the odd part `D` agrees with `T_m` there, so
   `D ≤ M = Q T_m`; Pálfy on the odd notes inside `M` (an element of `M` acts on the even notes
   as an element of `T_m`, which keeps the agreement) makes `D` agree with `T_m` on the odd notes
   too, as subgroups. Since `G` is faithful on the notes, what is left is a *twist*:
   `D = {(t_a on even notes, t_(λ a) on odd notes)}` for a unit `λ` of `ZMod m`. If `D = ⟨c^2⟩`
   with `c` regular, `c` sends the even notes to the odd ones by `y ↦ λ y + a` and back by
   `y ↦ λ⁻¹ y + b`, and `τ c` keeps both classes, multiplying by `λ` on one and `λ⁻¹` on the
   other; conjugating `D` by `(τ c)^j` turns `λ` into `λ^(1 - 2 j)`, which removes the twist when
   `λ` has odd order, not otherwise (superseded by the multiplier below, which removes every
   twist). On 30 (`scripts/bci_2m_twist.js`, chords of the sample whose
   group has at most 5000 elements) twists with `λ ≠ 1` occur: `λ = 11` in 13 chords, `4` in 5,
   `14` in 4, all of order 2 (`λ ≡ ±1` on each prime of 15). In the one examined,
   `[0,2,5,10,15,25]` (`A_0 = {0,2,10}`, `A_1 = {0,5,10}`, `|G| = 3600`), `G` holds an element
   multiplying the even notes by `λ = 11` (`y ↦ 10 - 4 y`) and fixing the odd notes, which
   conjugates `D` to `T_m`. It always exists when `gcd(m, φ(m)) = 1`:

   *(ii b, closed) The multiplier.* Let `D = ⟨d⟩`, `d = (t_1, t_λ)`, `λ ≠ 1`, be the odd part of a
   regular `C = ⟨c⟩ ≤ G`, and `P_ε` the group of periods of `A_ε` in `ZMod m`, `P = P_0 + P_1`.
   Note that `gcd(m, φ(m)) = 1` makes `m` squarefree (`p^2 | m` gives `p | φ(m)`), so a subgroup
   of `ZMod m` is the sum of its parts of prime order.
   - `d t_1⁻¹` translates the odd notes alone by `λ - 1`, so `G` holds the translations of the odd
     notes alone by `H = (λ - 1) ZMod m`. Such a map fixes the even part `z - A_δ` of each block
     `(δ, z)` and moves its odd part `z - A_(δ+1)` by `s ∈ H`; the image is a block of the same
     parity (a block of the other parity makes `A_0`, `A_1` translates: with a nonzero common
     period `A` would be periodic, and without one (ii a) gives `Q = 1`, so `λ = 1`), which forces
     `s ∈ P`. So `H ≤ P`, and `λ ≡ 1` modulo `P`.
   - `λ` is a multiplier of both halves: `c` sends the even part of a block, `z - A_δ`, to the odd
     part `λ (z - A_δ) + a` of a block, a translate of `A_0` or `A_1`; it is one of `A_δ`, since
     `P_0 ≠ P_1`: the subgroup of order `p` of `H`, for a prime `p` of `H` (one exists, as
     `λ ≠ 1`), lies in `P` (`m` squarefree), so in `P_0` or `P_1`, and not in both, else `A` has
     a period; and `λ A_(δ')` has period group `λ P_(δ') = P_(δ')`. Write `λ A_ε = A_ε + α_ε`
     (`α_ε` is defined modulo `P_ε`).
   - `λ^r = 1` with `r = ord(λ)`: applying `λ` `r` times gives `(1 + λ + ⋯ + λ^(r-1)) α_ε ∈ P_ε`.
     Since `(1 + λ + ⋯ + λ^(r-1)) - r = (λ - 1) + ⋯ + (λ^(r-1) - 1)` lies in `(λ - 1) ZMod m =
     H ≤ P`, `r α_ε ∈ P`. As `r` divides `φ(m)` and `gcd(m, φ(m)) = 1`, `r` is invertible modulo
     `m`, so `α_ε ∈ P`.
   - Let `μ` multiply the even notes by `λ` and fix the odd notes. It sends block `(δ, z)` to the
     note set with even part `λ z - α_δ - A_δ` and odd part `z - A_(δ+1)`, which is the block
     `(δ, z')` for any `z' ∈ (λ z - α_δ + P_δ) ∩ (z + P_(δ+1))`; that intersection is not empty
     because `(λ - 1) z - α_δ ∈ H + P = P`, and `z'` is unique because `P_0 ∩ P_1 = 0` (`A`
     aperiodic), so `μ` is a bijection of the blocks. So `μ ∈ G`, and `μ d μ⁻¹ = (t_λ, t_λ) ∈ T_m`;
     Lemma 2 applies to `μ C μ⁻¹`. In Lean (`Chords/BCITwoM.lean`): `μ` keeps the web given the
     multipliers and targets (`keepsWeb_twistMul`, `exists_target`), and `r α ∈ P` gives `α ∈ P`
     (`mem_of_nsmul_mem`).

   Checked (`scripts/bci_2m_multiplier.js`): on 30, all 22 twisted chords have `λ` a multiplier
   of both halves and such a `μ` in `G`; on 66, the one twisted chord of 300 (`λ = 23`) as well;
   on 70, no twisted chord among 300 (groups of at most 3000 elements).

   **So, on paper: for `n = 2 m` with `m` odd and `gcd(m, φ(m)) = 1` (30, 66, 70, 102, 130, …),
   every chord on `n` notes is an affine image of every chord with the same web.** For `A` without
   a period: (1) a conjugate of `C` has odd part with the parity classes as note orbits
   (Muzychuk–Ponomarenko); (2) Pálfy on the even notes inside `K`, then on the odd notes inside
   `Q T_m`, brings the odd part to `{(t_a, t_(λ a))}`; (3) `μ` removes `λ`; (4) Lemma 2. A chord with
   a period `U` reduces to `n / |U|`, which is again `m'` or `2 m'` with `m' | m`, and
   `gcd(m', φ(m')) = 1` as `φ(m') | φ(m)`: odd `m'` by Pálfy, `2 m'` by this argument, by induction
   on `n`. (A web isomorphism keeps twin blocks, so the other chord has the same period group; the
   quotient webs correspond, and the units of `ZMod n` map onto those of `ZMod (n / |U|)`.) With the step-2 faithfulness no longer needed, (F) and (ii a) become special cases
   (there `Q = 1`, so `λ = 1` at once). What it rests on: Muzychuk's Theorems 1.8 and 4.9 (Discrete
   Math. 197/198 (1999)), as Muzychuk and Ponomarenko state them (Theorem 2.1, p. 4), Pálfy's
   theorem, and Babai's lemma (for webs: an isomorphism swapping notes and blocks takes `A` to
   `-A`, an affine image). Where it fails for 18 = 2·9, as it must: the witness `{0,1,4,6,12}` has
   halves `A_0 = {0,3,4,6}`, `A_1 = {1}` in `ZMod 9`, aperiodic and of different sizes, so steps
   (1) and (4) hold for it; step (2) fails, since `ZMod 9` is not CI for all relational structures
   (`gcd(9, 6) = 3`). The multiplier step would fail too: the subgroups of `ZMod 9` form a chain,
   so its subgroup of order 3 lies in every nonzero period group, and `r` can be 3.
   The whole section was read by an independent referee (an agent given only this text and the
   cited statements); its repairs are in: the minimality in `G`, `m` squarefree in the multiplier
   step, the sum `1 + ⋯ + λ^(r-1)`, the uniqueness of `z'`, the induction on periods, and the place
   where 18 fails.
   Not covered: 42, 78 (3 divides `p - 1`) and `4 m`.

   **42 and 78: the web in place of Pálfy, through 2-closure.** Both uses of
   `gcd(m, φ(m)) = 1` fail for `m = 21, 39`. A route that needs no such condition, and no parity
   argument: for `A` without a period, `G` is faithful on the notes, so if `G` *restricted to the
   notes is 2-closed* (equal to the automorphism group of its orbitals on pairs of notes),
   Muzychuk's Theorem 3.2 (J. Combin. Theory Ser. A 72 (1995), p. 123: for squarefree `n`, in a
   2-closed group on `ZMod n` any two regular cyclic subgroups are conjugate) conjugates the
   restriction of `C` to that of `T` inside `G` on the notes; lifting the conjugating element
   (faithfulness), `C` and `T` are conjugate in `G`. This holds for every squarefree `n`, not only
   `2 m`. So the two-sided statement is open only for chords whose web group is **not 2-closed on
   the notes**, and that is where the web itself has to replace Pálfy.

   Tested (`scripts/bci_web_twoclosure.js`: orbitals of `G` on pairs of notes, then the order of
   their automorphism group; chords without a period whose web is connected, groups of at most
   10^8 elements; mixed samplers):

   | `n` | chords | 2-closed on the notes | not 2-closed | skipped (periodic / disconnected / large group) |
   |---|---|---|---|---|
   | 30 | 60 | 47 | 0 connected (2 disconnected) | 10 / – / 1 |
   | 42 | 1500 | 1013 | 15 | 137 / 224 / 111 |
   | 78 | 200 | 135 | 0 | 19 / – / 46 |

   (A disconnected web, `A` in a coset of a proper subgroup, reduces to that subgroup's note
   clock; the 30 and first 42 runs counted those among the non-2-closed.) Of the 15 on 42, 14 are
   **built on the Fano chord of `ZMod 7`**: writing `ZMod 42 = ZMod 6 × ZMod 7`, each nonempty
   fibre over `ZMod 6` is a line of the Fano plane (a translate of `{0,1,3}` or of `-{0,1,3}`) or
   the complement of one, for example `[0,10,17,22,24,28,29,35,36]` (`|G| = 2016`, 2-closure
   60480) and `[0,1,4,7,9,16,24,31,33,36,39,40]` (`|G| = 504`, fibres `{0,1,3}` and
   `{2,4,5} = 5 - {0,1,3}`, a twisted tensor). The group of the Fano web on the `ZMod 7`
   coordinate is `PSL(3, 2)`, 2-transitive on 7 points, whose 2-closure is `S_7`: that is what
   breaks 2-closure. The fifteenth, `[0,3,7,8,10,17,22,24,28,31,35,36,38]` (`|G| = 1959552`, 2-closure
   250822656), has `ZMod 7` fibres `{0,1,3}`, `{0,3}`, `{1,3}`, `{3}` (subsets of one line) and
   `ZMod 3` fibres empty, full or the complement of a point: it is of kind W, with `U` of order 6
   and `L` of order 3 (outside the multiples of 7, `A` is a union of cosets of `{0, 14, 28}`). All 15 pass the conjugacy checker (the
   42 runs above).

   **Where 42 stands.** Closed for every tested chord whose web group is 2-closed on the notes; open
   for chords built on the Fano plane (kind T and its twisted form) and for one chord of kind W.

   *The Sylow-fibre step.* Let `n = e d` with `d` prime, `gcd(e, d) = 1`, and `d^2 ∤ |G|`. Then the
   `d`-part of a regular cyclic `C ≤ G` and that of `T` (adding multiples of `e`, call it `T_d`) are
   Sylow `d`-subgroups, so after conjugating `C` in `G`, `C ≥ T_d`, and `C` lies in the centralizer
   `X` of `T_d` in `G`. `X` permutes the `e` cosets of the subgroup of order `d` on each side, and on
   each coset it commutes with the regular action of `T_d`, so acts there by a translation: an
   element of `X` is `(σ, t)` on notes, `(σ', t')` on blocks, `σ, σ'` permutations of `ZMod e`,
   `t, t'` maps `ZMod e → ZMod d`; with `F_k ⊆ ZMod d` the fibre of `A` over `k ∈ ZMod e`, it keeps
   the web iff `F_(σ' k' - σ k) = F_(k' - k) + t(k) - t'(k')` for all `k, k'`. Let `X̄` be the image
   of `X` on the cosets (pairs `(σ, σ')`).
   1. If `C̄` and `T̄` are conjugate in `X̄`, then after a second conjugation `C = ⟨T_d, c⟩` with
      `c = (k ↦ k + 1, t_c)` on notes and `(k' ↦ k' + 1, t'_c)` on blocks.
   2. As `c` keeps the web, `t_c(k) = t'_c(k + δ)` for every `δ` with `F_δ` neither empty nor full
      (a proper subset of `ZMod d`, `d` prime, has no period). Let `t_0` be the mean of `t_c`
      (`e` is invertible modulo `d`), `s(k) = Σ_(j < k) (t_0 - t_c(j))`, and `s'(k + δ) = s(k)` for one
      such `δ`; for a second one, `δ_2`, `t_c` has period `δ_2 - δ` and the sums over a period
      equal `t_0` times its length, so `s'` is well defined. Then `g = (id, s)`, `(id, s')` keeps the
      web and conjugates `c` to adding `(1, t_0)`, an element of `T` of order `n`. So `C` is
      conjugate to `T`.

   So, when `d^2 ∤ |G|`, the two-sided statement on `n` reduces to the regular cyclic subgroups of
   `X̄` on `ZMod e`. For `e = 6` this is a finite question (`scripts/bci_adam_small.js`): of the 9
   subgroups of `S_6` containing the 6-cycle, all but one have their regular cyclic subgroups
   conjugate; the exception has order 36 (an index-2 subgroup of `S_3 ≀ S_2`, keeping the two
   classes of 3, with no element of order 4). So for `n = 42`: if `7^2 ∤ |G|`, `X̄` is faithful on
   the six note cosets and is not that group of order 36, `C` is conjugate to `T`. Checked
   (`scripts/bci_fibre_step.js`) on the 14 chords whose group has at most 2·10^5 elements: `7^2 ∤
   |G|` for all 15, and `X̄` (of order 12 in 12 of them, 24 and 720 in the others) is faithful on the
   note cosets and 2-closed there, hence not the exception, and its regular cyclic subgroups are
   conjugate to `T̄`. The 15th (`|G| = 1959552`, kind W) is done with
   `scripts/bci_fibre_quotient.js`, which computes `X̄` from the fibres without listing `G` (the
   pairs `(σ, σ')` for which the shift equations have a solution, found by potentials; it agrees with
   the listing on the others: orders 12, 12, 720, 24): `X̄` is the cyclic group of order 6 itself.
   So all 15 non-2-closed chords of the 42 sample are proved, given Muzychuk's theorem (for `X̄` of
   order 12, 24, 720 on six points) and the degree-6 computation.

   The hypotheses of the step: `d` prime with `gcd(e, d) = 1`, so `e` is invertible modulo `d`
   (automatic for squarefree `n`, so no squarefree `n` is excluded), and `d^2 ∤ |G|`, a condition on
   the chord, not on `n`; it held for every one of the 15 (and fails, for example, for a chord whose
   web has a symmetry acting by independent translations on two cosets of order `d`, as kind W
   with `L` of order `d` gives).

   *What is still open on 42.* Whether every chord that is not 2-closed on the notes has `7^2 ∤ |G|`
   and a good `X̄` (or, more strongly, is of kind T or kind W): seen on all 15 examples, not proved.
   What a 2-closure element breaks is the blocks: it keeps every orbital of `G` on pairs of notes,
   so every circulant digraph `Cay(ZMod n, S)` with `S` a union of orbits of the stabilizer of note
   0, but not the family of translates of `-A`; when `-A` is itself such a union, the 2-closure
   keeps the blocks (the out-neighbourhoods of `Cay(ZMod n, -A)`) and `G` is 2-closed on the notes.
   So a non-2-closed `G` has `-A` not a union of orbits of the stabilizer of a note, which is the
   lead for the structure theorem.

   *Toward the structure theorem, through Schur rings.* Let `𝒜` be the Schur ring of `G` on the
   notes (its basic sets are the orbits of the stabilizer `G_0` of note 0), so that `G^(2) =
   Aut(𝒜)`. By Evdokimov and Ponomarenko (*Schurity of S-rings over a cyclic group and generalized
   wreath product of permutation groups*, St. Petersburg Math. J. 24 (2013), arXiv:1012.5393,
   Theorem 4.1, p. 12, from their earlier Corollaries 5.5 and 6.4), a Schur ring over a cyclic group
   either has a nontrivial radical, and is then a nontrivial generalized wreath product, or has a
   trivial radical, and is then a tensor product of a normal Schur ring and Schur rings of rank 2;
   a normal one is cyclotomic (their Theorem 4.2, p. 13).
   - *Trivial radical, no factor of rank 2: `G` is 2-closed.* Then `𝒜` is normal, `Aut(𝒜)` lies in
     the affine group and its stabilizer `K` of 0 is a group of multipliers; `G_0 ≤ K` is one too,
     with the same orbits. A group of multipliers acts freely on the units, so the orbit of 1 gives
     `|G_0| = |K|`, and `G = G^(2)`.
   - *A factor of rank 2 on a coprime coordinate `ZMod d`* (each basic set a union of the classes
     "given part in `ZMod (n/d)`, part in `ZMod d` zero" and "…, nonzero"): then `G^(2)` contains
     `Sym(ZMod d)` acting on that coordinate, and the chord can remember what the Schur ring
     forgets: a 2-transitive design on `ZMod d` (the Fano plane for `d = 7`). If moreover
     `Aut(𝒜)` is the product of the automorphism groups of the two factors (to be checked; true when
     `𝒜` is exactly the tensor product and the 2-closure of a product is the product of the
     2-closures), then for `d` prime and `d > n/d`, `d^2 ∤ |G|`, and the Sylow-fibre step applies with
     its quotient on `ZMod (n/d)`.
   - *Nontrivial radical:* a generalized wreath product, the Schur-ring form of kind W. Open.

   Checked on the 42 sample (`scripts/bci_web_twoclosure.js`, which also reports the coprime
   coordinates on which `𝒜` has rank 2): all 15 non-2-closed chords have such a coordinate (`ZMod 7`
   in 14, `ZMod 3` in the kind W one), and all 837 chords with none are 2-closed. So the open part of
   the structure theorem is: a generalized wreath product (nontrivial radical) with no factor of rank
   2 is 2-closed on the notes, or reduces; and the Sylow-fibre step when `d^2` divides `|G|` or
   `d < n/d`.

   *More data, and the radical case.* The same classification on 30 (1000 chords), 66 (400):
   - 66: 5 chords not 2-closed, all with a rank-2 coordinate `ZMod 11`, built on the Paley biplane
     (fibres translates of the quadratic residues `{1,3,4,5,9}` or of their complement;
     `|G| = 1320` in four, 7920 in one). `11 > 6` and `11^2 ∤ |G|`, and `scripts/bci_fibre_quotient.js`
     closes all 5 (`X̄` of order 12, faithful on the note cosets): proved, given Muzychuk.
   - 30: 5 not 2-closed; 4 with a rank-2 coordinate (`ZMod 5`, or `ZMod 3` and `ZMod 5`), and **one
     with none**: `[0,1,10,17,19,20,23]` (`|G| = 2160`, 2-closure about `1.45 · 10^10`), whose
     Schur ring is a generalized wreath product with `L` of order 3 (halves `A_0 = {0,5,10}`, the
     subgroup of order 3 of `ZMod 15`, and `A_1 = {1,2,4,8}`). So "not 2-closed ⇒ a rank-2
     coordinate" is false; the radical case is real. (30 itself is covered by the `2 m` theorem, and
     the chord passes the conjugacy checker.)

   For the radical case the natural induction passes to the cosets of `L`: if they are blocks of `G`
   on the notes and on the blocks, `G` acts on the quotient web on `n / |L|` notes, coloured by
   `|A ∩ (z - y + L)|`, and a coloured form of the statement on `n / |L|` would conjugate the image of
   `C` to that of `T`; then `C` lies in `K T`, `K` the kernel on the cosets, and one needs the
   conjugacy inside `K T` (Muzychuk's Proposition 3.2, p. 124, shows `K T` is 2-closed when `G` is;
   here `G` is not, so this kernel step has to use the web). Tested
   (`scripts/bci_web_quotient.js`, 300 chords of the 42 sample, groups of at most `10^5`
   elements), it **breaks in two places before the kernel step**:
   1. The cosets of `L` need not be blocks on the block side: in 30 of the 50 wreath conditions
      found, they are blocks on the notes (as `L` is a subgroup of the Schur ring) but not on the
      blocks. Then one must pass to the Schur ring of `G` on the blocks and find an `L` that works
      on both sides, or use the blocks' own radical.
   2. Where they are blocks on both sides, the image `Ḡ` was the full group of the coloured quotient
      web in 19 of 20 cases, but not in one: `[0,3,6,8,9,12,14,15,18,20,21,23,24,27,30,32,33,36,38,39]`,
      `L` of order 2, `|Ḡ| = 1029` against `3.8 · 10^11` for the full group. There the induction
      hypothesis gives a conjugating element in the wrong group.
   And the statement has to be carried in coloured form (multiplicities on the quotient), which is
   what Muzychuk's 2-closed setting gives for free.

   So (a) stands as: proved when the radical is trivial (2-closed, or a rank-2 coordinate handed to
   the Sylow-fibre step, under its two hypotheses); open when the radical is not trivial, at the two
   points above and at the kernel step.

   Safety net: the chords of the samples whose group is above the cap, checked by sampling
   (`scripts/bci_web_conjugacy.js`, 40000 draws each from a stabilizer chain): 42, 111 chords, 0
   failures; 78, 31 chords, 0 failures. For 78 = 6·13 the sample found no non-2-closed chord, but the analogue there is
   the 13-point plane (`{0,1,3,9}` in `ZMod 13`) on the `ZMod 13` coordinate, which the samplers
   rarely draw. Twelve chords built on it (each fibre over `ZMod 6` empty, a translate of
   `{0,1,3,9}` or of its negative, or a complement) are all 2-closed on the notes (one is
   disconnected), so on this evidence 78 has no chord left open.

2. Lemma 1's hypothesis, BCI for pairs of chords on odd squarefree `m`: from the coloured form of
   Kovács and Somlai's theorem, above (derived, to be checked against their proof).
3. `n = 4 m`: Lemma 2 uses that the 2-part of `ZMod n` has order 2; for `4 m` the 2-part is
   `ZMod 4` and a second step is needed (the `4 p` proof does it for one prime).

## The wreath case on notes and blocks together (2026-12-23)

The radical case broke at three points when the induction ran on the notes alone (see "the
radical-case induction" above). Here the induction runs on all `2 n` points, `Ω` = notes ⊔
blocks, following Muzychuk 1995 §3 (J. Combin. Theory Ser. A 72, pp. 123–127). The web group `G`
is the full automorphism group of a coloured structure on `Ω`, so it is 2-closed on `Ω` even when
it is not 2-closed on the notes.

**The statement for groups.** A *two-fibre group* is a group `K` of permutations of `Ω` that keeps
the notes and the blocks, contains the adding maps `T` and is 2-closed on `Ω`. Two-fibre
conjugacy for `n`: every cyclic subgroup of `K` regular on the notes and on the blocks is
conjugate in `K` to `T`. A chord's web group is a two-fibre group, so two-fibre conjugacy gives
BCI by Babai's lemma.

**It is false as it stands, even for squarefree `n`.** Take a structure whose coupling (the
colour of the pair note `y`, block `z`, a function of `z - y`) is constant. Then `K` is a product
of a group on the notes and a group on the blocks, and the pairs `(t_a, t_{λ a})` with `λ` a unit
are regular on both sides without being conjugate to `T`. The same happens when the coupling has
a period. `scripts/bci_twofibre.js` (`structured` mode) found such failures on 6, 14, 15, 21 and
30. The extra hypothesis that removes them:
- *faithful*: only the identity of `K` fixes every note, and only the identity fixes every block.

In every sample the failures are exactly the structures that are not faithful. Faithfulness
passes to subgroups, so it survives the step from `K` to `K_0 T` below.

**Self-duality.** For a chord, the map `d` (note `y` ↦ block `-y`, block `z` ↦ note `-z`) keeps
the web: `z - y ∈ A` iff `(-y) - (-z) ∈ A`. So `d` normalises `G`, and `d t_a d = t_{-a}`. The
subgroups the induction passes to (`K_0 T`, the quotients) are again normalised by `d` (or its
image), because the block systems used are `d`-invariant.

**Tested** (`scripts/bci_twofibre.js`, regular subgroups listed when `|K| ≤ 20000`, else 20000
random elements; coupling aperiodic):
- the counts of structures, with 0 failures in every case:
  - 6: 400;
  - 10: 300;
  - 14: 80;
  - 15: 80;
  - 21: 80;
  - 30: 380;
  - 42: 150;
  - 66: 60.
- non-squarefree `n`, where it must fail and does:
  - 8: 7 of 60;
  - 16: 10 of 60;
  - 18: 2 of 60;
  - chords `[0,1,2,5]` on 8 and `{0,1,4,6,12}` on 18.
- quotients, 48 of them: the 2-closures of the images of the web groups of the 40 chords on 30
  and 42 with a common subgroup `L` (block system on both sides), on the cosets. All pass, and all
  have an aperiodic coupling. They include `[0,1,10,17,19,20,23]` on 30 (`L` of order 3: image of
  order 240 on 10 + 10 points) and the 42 exception with `|Ḡ| = 1029`, which passes as it is.

**The three break points.**
1. *Cosets that are blocks on the notes but not on the blocks.* For chords this cannot happen:
   `d` carries a block system on the notes to one on the blocks, and `d (L + y) = L - y`. The
   earlier count (30 of 50) came from wreath conditions `L < U` where `L` was not a subgroup of the
   Schur ring. When `L` and `U` must be (`scripts/bci_web_radicals.js`), the chords with a wreath
   condition on the notes have one on the blocks with the same `L`: 114 of 114 (42: 17, 30: 97).
2. *The image too small.* The image `Ḡ` is not needed to be the group of a quotient web. Muzychuk
   chooses the block system with the fewest blocks `k`, and then needs nothing from the quotient
   but its own conjugacy property (Sylow when `k` is prime, `S_k` when `k` is composite). See
   below.
3. *Proposition 3.2* (`G_0 C_n` is 2-closed, p. 124). Its proof uses only two things: that
   `(K_0 T)^{(2)} ≤ K` keeps `δ`, and that the image of `T` on the blocks of `δ` is 2-closed. On
   `Ω` that image is `C_k` acting regularly on the `k` note cosets and on the `k` block cosets.
   This group is 2-closed. An element of its 2-closure keeps the orbital `(x, x + 1)` on the note
   cosets, so it is a translation there. It also keeps each crossing orbital `(x, x + j)`, so it is
   the same translation on the block cosets. So Proposition 3.2 holds on `Ω`. Theorem 3.3 (pass
   from `K` to `K_0 T`, by induction on `|K|`) then holds word for word, given the conjugacy
   property of the quotient `K^δ`.

**The quotient on the fewest blocks**, computed with `scripts/bci_twofibre.js` (`blocks` mode;
the order of `K^δ` by Schreier–Sims). On chords of 30 (182) and 42 (178), and on structures on
6, 10, 15, 21, 42 and 66:
- composite `k` (6, on 30, 42, 66): `K^δ` is `S_6` acting diagonally (order 720, the same on both
  sides). Its regular-on-both cyclic subgroups are `⟨(σ, σ)⟩`, all conjugate.
- odd prime `k`: `K^δ = C_k`, or `C_k` is a Sylow subgroup of `K^δ`. In no case does `k^2`
  divide `|K^δ|`.
- `k = 2`: `k^2` divides `|K^δ|` in a few cases, which is harmless: `Sym(2) × Sym(2)` has only one
  subgroup regular on both sides.

**What is left on paper.**
- *`k` odd prime, `k^2 ∤ |K^δ|`, `K^δ > C_k`*: done. `K^δ` has the conjugacy property by Sylow,
  and Theorem 3.3 applies.
- *`k` odd prime, `k^2` dividing `|K^δ|`*: never seen. A lift of `(1, c)` fixes every note coset
  and turns the block cosets. So every coupling colour is equidistributed modulo `k`. Open: rule
  this out, or show that the normaliser of a Sylow subgroup reaches every slope `λ`.
- *`K^δ = C_k`*: Muzychuk's Theorems 3.4–3.5 (pp. 126–130), the explicit wreath structure
  `[a, α]` and the conjugation of n-cycles through products `α(1) α(a) ⋯`. On `Ω` this needs the
  induction hypothesis for the structure on one note coset and one block coset. That restricted
  group is 2-closed and self-dual, but it need not be faithful. This is the twist again, one level
  down. Open.
- *`k` composite*: Muzychuk's Theorem 3.6 is a statement about the Schur ring on the notes. Its
  proof uses only Schur ring tools (multipliers, Lemmas 2.1–2.2), so it holds for `K` restricted
  to the notes, 2-closed or not. It gives the rank-2 factor `C_k`, and `K` restricted to each side
  lies in `S_k × (…)`. Muzychuk's Theorem 3.7 (`G^δ = S_k`) uses `G = Aut(V)` on the notes; on
  `Ω` it needs the coupling to be trivial on `C_k` as well. The samples say it is (diagonal `S_6`
  every time). Open on paper: the multiplier theorem for coupling sets, which have no product of
  their own.

### Lemma 1: the quotient is `C_k`, tested and reduced (2026-12-23)

Setting: `k` is prime, `n = k m` with `gcd(k, m) = 1`, `δ` is the block system with the fewest
blocks, and `K^δ = C_k`. Let `K_0` be the kernel of `K` on the `2 k` cosets. By the Chinese
remainder theorem, an `n`-cycle `c` is `c_k c_m`, a part of order `k` and a part of order `m`,
and `c_m` is a power of `c^k`. The same holds for `t = t_k t_m`.

**Reduction (proved).** If `⟨c_m⟩` is conjugate in `K` to `⟨t_m⟩`, then `⟨c⟩` is conjugate to `T`.
1. Conjugate so that `⟨c_m⟩ = ⟨t_m⟩`. Then `c_k` lies in `X = C_K(t_m)`.
2. `X` acts on the orbits of `⟨t_m⟩`, which are the cosets. There it lies in `K^δ = C_k`. So
   `c_k = x t_k^j` with `j ≠ 0` and `x ∈ A = C_{K_0}(t_m)`.
3. `A` centralises a group that is regular on each coset, so `A` is a group of translations, one
   on each coset: an abelian group of order prime to `k`. Conjugation by `t_k^j` permutes the
   cosets, and `σ` below is that action of `⟨t_k^j⟩` on `A`.
4. `c_k` has order `k`, so `x σ(x) ⋯ σ^{k-1}(x) = 1`. Since `gcd(|A|, k) = 1`, `H^1(⟨σ⟩, A) = 0`.
   So `x = y σ(y)^{-1}` for some `y ∈ A`, and then `y^{-1} c_k y = t_k^j`.
5. `y` commutes with `t_m`. So `y^{-1} ⟨c⟩ y = ⟨t_k^j⟩ × ⟨t_m⟩ = T`.

Step 4 is the coprime cocycle argument of the Sylow-fibre step, now in `K` itself. So lemma 1
comes down to the `m`-parts.

**Muzychuk's route (Theorems 3.4–3.5) does not carry over as it stands.** It applies the
induction hypothesis to a group on one coset, which on `Ω` would be a group on some cosets of
notes and of blocks. Every such choice fails on samples (`scripts/bci_twofibre.js`, `RESTRICT`;
`scripts/bci_multifibre.js`):
- *Note coset 0 with block coset 0.* The group of the restricted structure can fail conjugacy:
  7 structures on 6 to 42, all of them faithful at the top. This is the twist, one level down:
  faithfulness is lost.
- *Note coset 0 with block coset `d`* (coupling `cH(d + k x)`). On random structures some `d`
  always works. Structures on 30 built so that each slice of the coupling has its own period
  (`k = 2`, `m = 15`; slices periodic modulo 5 and modulo 3) have no good `d`: 6 of 71.
- *`K_0` on all `2 k` cosets at once* (subgroups regular on every coset, conjugate in `K_0` to
  `⟨t^k⟩`). This fails in 40 of 80 of those structures on 30. In all of them, though, the powers
  `c^k` of the `n`-cycles of `K` are conjugate in `K_0`. The one exception is a structure that is
  not faithful at the top, and it fails there too.

So the induction must keep the coset shift: `K_0` alone has twisted subgroups that come from no
`n`-cycle. The reduction above keeps it, and what is left is the `m`-part.

**The `m`-part.**
- *`k ∤ |K_0|`* (equivalently `k^2 ∤ |K|`): `⟨c_k⟩` and `⟨t_k⟩` are Sylow subgroups, so they are
  conjugate. This is then the Sylow-fibre step with `d = k`. It closes once the quotient of
  `C_K(t_k)` on the `⟨t_k⟩`-orbits (a two-fibre group on `m`) has the conjugacy property. By
  induction that holds if this quotient is 2-closed and faithful. `C_K(t_k)` itself is 2-closed,
  as the intersection of `K` with a centraliser in the symmetric group. Its quotient is not known
  to be. Open.
- *`k | |K_0|`*: common. On the structures on 30 it happens in 46 of 80. On the chords of 42 with
  `k = 2` it happens in 42 of 108. Open: neither Sylow nor the restricted induction applies. The
  case `k = 2`, where `Sym(2)` leaves no room for a twist on the quotient, may be the place to
  start.

**A coloured structure over `ZMod m`?** One could read `K` on `Ω` as a two-fibre structure over
`ZMod m`, with colours indexed by pairs of cosets, and apply the induction hypothesis to it. Its
automorphism group is the pointwise stabiliser of the coset system, which is `K_0` on all `2 k`
cosets. That is the third test above, and it fails in 40 of 80 cases. The group `C_K(c_k)` would
keep the shift, but using it needs `c_k` conjugate to `t_k` first. Sylow gives that only when
`k ∤ |K_0|`, and that is the first bullet of "The `m`-part".

### Lemma 2: `k` odd prime and `k^2` dividing `|K^δ|`

If `k^2 | |K^δ|`, the kernel of `K^δ` on the note cosets contains `(1, c)`, a `k`-cycle on the
block cosets. Composing with the diagonal `(c, c)` gives `(c, 1)` as well, so `K^δ` contains
`P = C_k × C_k`. Both projections of `K^δ` have prime degree. By Burnside's theorem each is either
2-transitive or lies in `AGL(1, k)`.

A regular-on-both subgroup maps to some `⟨(c^a, c^b)⟩`. Conjugation in `K` induces conjugation in
`K^δ`, so lemma 2 holds exactly when the normaliser of `P` in `K^δ` carries every slope `b / a`
that occurs to the slope 1. If `K^δ = P`, no slope moves at all: a regular `n`-cycle of slope
`λ ≠ 1` would then be a counterexample to two-fibre conjugacy.

The coupling is equidistributed modulo `k`, because the incidence counts between cosets are
invariant under `(1, c)`. So I tested chords balanced modulo `k`: 60 aperiodic chords on 15
balanced modulo 3. None has `k^2 | |K^δ|` (25 have quotient `C_3`, 35 have `C_3` Sylow). No
example of this case is known. Open: prove that it cannot happen, or that the slopes are
carried.

### Lemma 3: `k` composite, the tool fails

Muzychuk's Theorem 3.6 rests on Schur's multiplier theorem: `x ↦ u x` (for `u` prime to `n`)
permutes the basic sets of the Schur ring. The analogue for the coupling would say that the
multiplier permutes the coupling basic sets, the orbits on the blocks of the stabiliser of note
0. This analogue is **false** (`scripts/bci_coupling_multipliers.js`):

| `n` | sample | not permuted |
|---|---|---|
| 15 | 60 chords balanced mod 3 | 25 |
| 30 | 150 chords | 64 |
| 30 | 80 structures | 35 |
| 42 | 150 chords | 57 |

So the coupling has no multiplier theorem, and the proof of Theorem 3.6 cannot be copied onto the
coupling. On the notes and on the blocks separately, Theorem 3.6 still holds: each side's Schur
ring is a tensor product with the trivial ring on `C_k`. What is missing is that the coupling is
trivial on `C_k` too. The samples always give a diagonal `S_k` (30: 3, 42: 16, 66: 1), and they are
the chords with a rank-2 factor. For these chords the Sylow-fibre step is the other route; it
closed the 42 and 66 cases.

### The dihedral dictionary, and the three lemmas as statements (2026-12-23)

**Dictionary.** The web of a chord `A` is the Cayley graph of `D_{2n} = ⟨r, s⟩` on the
reflections `{s r^a : a ∈ A}`. The notes are the rotations and the blocks are the reflections.
`Ĝ = Aut(web)` contains the right regular `D_{2n}`, and for a connected web it is `G ⋊ ⟨d⟩`, with
`d` the duality above. `G` is the side-preserving half of `Ĝ`. The 2-orbits of `G` on `Ω` are
the basic relations of the Schur ring `𝒜 = V(D_{2n}, Ĝ_e)`, in which the rotations form an
`𝒜`-subgroup. In this language the coupling sets are the basic sets of `𝒜` outside `⟨r⟩`, and
BCI for `ZMod n` is the CI property of `𝒜` for every such `Ĝ`. Kovács and Somlai prove that
property for odd squarefree `n` (Kovács–Somlai, "Dihedral groups of square-free order are
DCI-groups", arXiv:2509.02778, 2025, Theorem 2.3, p. 4).

**How Kovács–Somlai do without a coupling multiplier theorem.** They never use multipliers on the
reflections. They replace the full group by a `≼`-minimal group: a minimal subgroup that still
contains a conjugate of every regular dihedral subgroup, as with Muzychuk–Ponomarenko for cyclic
groups. Then:
- Such a group is solvable (Theorem 3.1, p. 5, following Muzychuk).
- So for blocks of prime size `p`, the Sylow `p`-subgroup is `O_p(G)`, which is normal
  (Lemma 4.1, p. 9).
- In a `≼`-minimal group it is moreover the whole Sylow subgroup, and `p` does not divide the
  order of the quotient (Lemma 4.4 (i), p. 11).
- The Fitting subgroup then controls the basic sets outside the rotations (Lemma 4.3, pp. 9–10,
  "atoms").

Our three lemmas were written for the full 2-closed group `K`, and blocks with the fewest
classes. Kovács–Somlai use the minimal group and blocks of prime size. Their Lemma 4.4 (i) is
exactly the statement "`p ∤` the order of the quotient" that the first bullet of "The `m`-part"
and lemma 2 need. So the step to take is to replace `K` by a `≼`-minimal subgroup.

**Where `n` odd enters in Kovács–Somlai.** It enters through the degree `2n` being squarefree,
and through `D_{2n}` having trivial centre (`n` odd):
- Lemma 3.2 (p. 5): quotients of d-groups are again d-groups. The proof uses that `n` is odd
  (a reflection `b` acting trivially on the blocks forces `a = a^{-1}` on them).
- Theorem 3.1 (solvability of `≼`-minimal d-groups) is stated for squarefree degree. For even
  `n` the degree is `2n = 4 m'`, and this is the obstacle the authors name.
- Hall's theorem gives that the odd primes dividing `|G|` are those of `n` (proof of Lemma 4.4).
- Lemma 4.3, case `p = 2`: `O_2(G) ≠ 1` gives an atom `{x}`. For odd `n` the order-2 subgroups
  of `D_{2n}` are generated by reflections; for even `n` the centre `r^{n/2}` is a new one.

So for `n = 2 m` the missing piece is Theorem 3.1 in degree `4 m`: solvability of `≼`-minimal
d-groups. Our proof of the `2m` theorem gets around it for `gcd(m, φ(m)) = 1` by working on the
notes, with Muzychuk 1999 (cyclic, squarefree degree).

**The three lemmas as statements a paper could contain.** Setting:
- `n` squarefree;
- `Ω = ZMod n × {0, 1}`, with `T = ⟨t⟩`, `t (x, i) = (x + 1, i)`;
- `K ≤ Sym(Ω)` 2-closed, containing `T`, keeping both fibres, and faithful on each;
- `δ` the system of blocks of `K` with the fewest blocks `k`, the cosets of the subgroup of order
  `m = n / k` in both fibres;
- `K^δ` the group induced on the `2 k` blocks.

In dihedral form: `𝒜` a Schurian S-ring over `D_{2n}` with `⟨r⟩` an `𝒜`-subgroup, and `⟨r^k⟩` the
largest proper `𝒜`-subgroup of `⟨r⟩` (Kovács–Somlai's notation `H_n`, `H_m`).
1. *Lemma 1.* If `k` is prime and `K^δ = C_k`, then for every cyclic `C ≤ K` regular on both
   fibres, the subgroup of order `m` of `C` is conjugate in `K` to `⟨t^k⟩`. (By the reduction
   above, `C` is then conjugate to `T`.)
2. *Lemma 2.* If `k` is an odd prime, then `k^2 ∤ |K^δ|`. A weaker form is enough: the cyclic
   subgroups of `K^δ` regular on both sets of `k` blocks are conjugate in `K^δ` to the image of
   `T`.
3. *Lemma 3.* If `k` is composite, then `K^δ ≅ S_k`, acting in the same way on the note blocks and
   on the block blocks. Dihedral form: `𝒜_{D/⟨r^k⟩}` is the S-ring of `S_k` on `D_{2k}`, with three
   basic sets outside the identity: `{r^i : i ≠ 0}`, `{s}` and `{s r^i : i ≠ 0}`.

All three are about the part of `𝒜` outside the rotations. Kovács–Somlai's minimal-group route
(Lemmas 4.1–4.4) would give all three in the form "`p ∤ |quotient|`", provided Theorem 3.1 holds
in degree `4 m`.

### The dihedral form removes the twist (tested), and lemma 3 corrected (2026-12-23)

**Only dihedral `C` are needed.** BCI never needs conjugacy of an arbitrary cyclic `C ≤ K`. Let `φ`
be a web isomorphism from the web of `B` to the web of `A`. The group `C = φ T φ^{-1}` comes with
`φ d_B φ^{-1}`, an involution of `Ĝ = Aut(web)` that swaps the sides and inverts `C`. So the target
is the dihedral one, as in Dobson–Morris (arXiv:2612.07956, Theorem 8.4, p. 23). There, `R_1 = ⟨T, d⟩`
and `R_2 = ⟨C, σ⟩` are regular dihedral subgroups of `Ĝ`.

**Test** (`scripts/bci_dihedral_conj.js`). I took self-dual structures, with `cB(x) = cN(-x)` and
the coupling symmetric, and computed the full group `Â`, in which the sides may be swapped. For
every cyclic `C ≤ K` regular on both sides, I checked conjugacy to `T`, both for every such `C` and
for those `C` that some side-swapping involution of `Â` inverts:

| `n` | structures | some `C` not conjugate | dihedral `C` not conjugate |
|---|---|---|---|
| 6 | 200 | 13 | 0 |
| 10 | 150 | 17 | 0 |
| 14 | 100 | 0 | 0 |
| 15 | 150 | 8 | 0 |
| 21 | 100 | 18 | 0 |

The failures without the involution are the twists of the non-faithful structures. None of them
is inverted by a swap. So the dihedral form needs no faithfulness hypothesis. This is the form in
which the induction should run: the twist `(t_a, t_{λ a})` is inverted by a swap only if `λ` is
compatible with it.

**Lemma 3 is false as stated** (bibliography thread). Take `n = 255 = 17 · 15` and
`K = C_17 × PGL(4, 2)`, acting on `ZMod 17` × the points of `PG(3, 2)` and `ZMod 17` × its
planes. The coupling comes from the `(15, 7, 3)` difference set `{0,1,2,4,5,8,10}` of a Singer
cycle. Here `k = 15`, and `K^δ ≅ PGL(4, 2) ≅ A_8` acts inequivalently on the two sides (points and
planes). I checked this on paper:
- `K` is the automorphism group of the product structure, so it is 2-closed.
- `K` is faithful on each side.
- The blocks of size 17 are the ones with the fewest classes, 15 of them.
- Singer cycles are conjugate in `PGL(4, 2)`, so two-fibre conjugacy holds there. Only lemma 3
  fails.

**Lemma 3, corrected.** For composite `k`, `K^δ` is primitive on each side, by the choice of the
fewest blocks. It contains a regular cyclic group of composite degree, so by Burnside–Schur it is
2-transitive on each side. Then, by the classification of 2-transitive groups with a regular
cyclic subgroup (Jones 2002, which rests on the classification of finite simple groups; listed
in Kovács–Somlai Theorem 3.5, p. 6), each side is one of:
- `S_k`, or `A_k` for `k` odd;
- `PGL(d, q) ≤ · ≤ PΓL(d, q)` with `k = (q^d − 1)/(q − 1)`, on points, or on hyperplanes on the
  other side.

The corrected lemma 3: the cyclic subgroups of `K^δ` regular on both sides are conjugate in
`K^δ` to the image of `T`. To check case by case:
- `S_k` and `A_k`: `k`-cycles generate conjugate subgroups. For `A_k` this needs an odd
  permutation in the normaliser `ZMod k ⋊ (ZMod k)^×`.
- Projective: Singer subgroups are conjugate in `PGL(d, q)`.
- In each case `K^δ` may be a subdirect product rather than a diagonal. In the dihedral form the
  swap ties the two sides.

### Dobson–Morris Theorem 8.4 applied to webs (2026-12-23)

Statement: Dobson–Morris, "Using a new class of group closure on the Cayley isomorphism problem",
arXiv:2612.07956, Theorem 8.4, p. 23. Let `R_1 ≅ R_2` be transitive of degree `2n` (`n`
squarefree or twice squarefree), with semiregular cyclic subgroups `S_1`, `S_2` of index 2, and
suppose `H = ⟨R_1, R_2⟩` has a normal `(Ω(n) + 1)`-step imprimitivity sequence ending in a system
`B_n` of two blocks of size `n`. Then `S_2` is conjugate to `S_1` in the 5/2-closure of `H`.

**Application.** Take `R_1 = ⟨T, d⟩` and `R_2 = φ R_1 φ^{-1}` for a web isomorphism `φ`. Both lie in
`Ĝ = Aut(web)`, which is 2-closed, so it contains `H^{(5/2)}` (the authors note on p. 3 that the
5/2-closure lies in the 2-closure). Then `C = φ T φ^{-1}` is conjugate to `T` in `Ĝ`. Composing with
`d` if needed, it is conjugate in `G`. That is BCI.

**A step we needed to read closely, and why it holds here.** The proof (pp. 23–24) restricts `S_2` to a
block `C ∈ B_n` as a regular cyclic group on `C`. That needs `B_n` to be the orbits of `S_1` and of
the conjugate `h^{-1} S_2 h`, which the statement does not say. For `R_1 = D_{4m}` (`m` odd) there
are three systems of two blocks:
- the orbits of `⟨r⟩`;
- the orbits of `⟨r^2, s⟩`;
- the orbits of `⟨r^2, r s⟩`.

This is the point where we could not follow Theorem 8.6 (4), which lists `D_{4m}` (`3 ∤ m`) as
DCI: for a general Cayley digraph of `D_{4m}`, the two-block system need not be the orbits of both
index-2 cyclic subgroups. We have not checked their argument for `D_{4m}` further. For webs,
`S_1 = T` and `S_2 = C` both keep the sides, and `H ≤ Ĝ` keeps the system {notes, blocks}. So with
`B_n` = the sides, the needed reading holds.

The end of the proof is where the twist is removed. There `S_2 = S_1` on `C` and `S_2 = S_1^i` on
`C'`. They correct `i` with the elements of `R_1 \ S_1`, which all invert `S_1`: this is the
dihedral involution.

**The imprimitivity sequence.** Dobson–Morris–Muzychuk–Spiga (arXiv:2602.08802), Corollary 5.6,
p. 16, gives it for regular groups `R ∈ 𝓡` (Definition 2.6, p. 4), `n` odd:
- (a) `Z_n × R_2`, a direct product, with `R_2` from a short list of 2-groups;
- (b) `Z_n ⋊ ⟨y⟩`, with `o(y) ∈ {2, 4, 8}`, `y` not central and `y^2` central.

For odd `n`, `D_{2n}` is of type (b). For `n = 2m`, `D_{4m} ≅ D_{2m} × Z_2` is **not in `𝓡`**: its
Sylow 2-subgroup `Z_2^2` is not cyclic, and it is not a direct factor. Dobson–Morris's Theorem
8.1 (4) lists `D_{k_1} × C_{2k_2}` and cites DMMS Corollary 5.6 for it. We could not find that case
in DMMS as we read Definition 2.6, which is why we adapt their proof to `D_{4m}` below.

**Adapting Theorem 5.4 to `R = D_{4m}`** (on paper; checked line by line by a cold referee,
2026-12-23: the first step holds with the repairs listed after this paragraph). The subgroups and quotients of
`D_{4m}` are `Z_d`, `Z_{2d}`, `D_{2d}` and `D_{4d}`, for `d | m`. This family is closed under both,
and each member either contains a semiregular cyclic subgroup with two orbits or is abelian.
That is what Proposition 3.5 (p. 6) needs. Proposition 5.1 (p. 11) and Lemmas 4.3–4.5 are stated
for general groups, or use only `R_p ⊴ R`.

The statement proved by induction: `R ≅ T ≅ D_{4d}`, with `d > 1` odd and squarefree, regular on
`X`, and with index-2 cyclic subgroups `S_R`, `S_T` that have the same two orbits, the sides. This
hypothesis passes to the quotients and to conjugates by `g ∈ ⟨R, T⟩`. **Key lemma** (referee):
the sides are a block system of `G = ⟨R, T⟩`. So for any block system `B` of `G`, the meet
`B ∧ sides` is one too, and a minimal `B` either lies inside the sides, or has `k = 2`, with each
block meeting each side once.

The cases of the proof (pp. 12–15), with `p` the largest prime of `m` and `B` a minimal block
system of `⟨R, T⟩` with blocks of size `k`:
- *`k` has an odd prime factor.* Proposition 5.1 and the induction, as in the paper. Proposition
  5.1 is stated for `R ∈ 𝓡`, but its proof uses only that `R_p ⊴ R` (here `R_p ≤ ⟨r⟩`) and that
  block stabilisers satisfy Proposition 3.5. Here they are `Z_k`, `Z_2^2`, `D_k` or `D_{4d}`, each
  abelian or holding a cyclic subgroup with two orbits.
- *`k = 2`, the blocks crossing the sides* (for `R`, cosets of a reflection).
  - `T`'s block stabiliser swaps the sides, so it meets `S_T` trivially. So `S_R` and `S_T` are
    both regular on the `2m` blocks: one orbit, as Muzychuk's statements need.
  - Conjugating into a `≼`-minimal subgroup, Muzychuk 1999 Theorem 4.9 (p. 603, through Lemma
    4.8, p. 602, any degree) gives blocks of size `p`, the largest prime of `2m`, which is odd.
    This is the step that DMMS cite as [15, Theorem 4.9].
  - Then Sylow and Lemma 4.5 finish. DMMS's "`|P| < p²`" is used to say that the `P`-orbits on
    a block of size `2p` have size `p`.
- *`k = 4`.* By the key lemma, `B` lies inside the sides or has `k = 2`. A coset of `⟨s r^a, z⟩`
  (`z = r^m`) has two points on each side, so `B ∧ sides` strictly refines `B`, which contradicts
  minimality. (We could not verify the paper's step at this point, that `fix_G(B)` is trivial, since
  its orbits could equal `B`; the argument through the sides does not need it.) `D_{4m}` has no normal subgroup of order 4, so no other
  `k = 4` occurs.
- *`k = 2`, `B` inside the sides* (the orbits of `⟨z⟩`, the pairs `{y, y + m}`). `T`'s block
  stabiliser lies in `S_T`. It is the unique subgroup of order 2 there, characteristic, so
  normal. The paper uses that a subgroup of `R` of the same order as a normal one is normal. That holds in
  its family `𝓡`, but not in `D_{4m}`, where reflection subgroups are not normal; it is not needed
  here. The quotient is `D_{2m}`, which is in `𝓡` (type (b),
  Sylow 2-subgroup `Z_2`). So DMMS Theorem 5.4 applies to it directly, and its exceptions
  (`|ℬ| = 12, 24`) do not occur, since `2m ≠ 12, 24`. Then Case 2 goes on, with `k = 2 < p`.

DMMS use "`|Aut(R_2)|` prime to `n`" only in Case 2, for `k = 4` and `k = 8, 16` (p. 14). For
webs these cases do not occur, so **no condition `3 ∤ m` is needed for webs.** The only way 3
could enter is a non-normal `k = 4` with `A_4` or `S_4` on a block, and the sides close that
route. Without the sides hypothesis, the claim is not proved.

The iteration (Corollary 5.6) removes the odd primes, largest first, through normal block systems
whose blocks lie inside the sides. On the 4 blocks that remain, the side-preserving subgroup is
normal and its orbits are the sides. So the sequence can be taken to end at the sides.
- Each system is the orbits of `Z_d ≤ S_R` and of the matching `Z_d ≤ S_T`, so it is normal for
  the final `H`. That is the hypothesis of Dobson–Morris Lemma 3.7.
- Later conjugators lie in groups that already keep the earlier systems.
- The sequence has `Ω(m) + 2 = Ω(2m) + 1` steps, as Theorem 8.4 needs.

**Line-by-line check: repairs** (third cold referee; it found no fatal error).
1. *Statement of the induction.* For `R ≅ T ≅ D_{4d}`, with `d > 1` odd and squarefree, both
   acting regularly and with common sides, there is `g ∈ ⟨R, T⟩` such that `Orb(R_p)` (`p` the
   largest prime of `d`) is a normal block system of `⟨R, T^g⟩`.
   - The hypothesis passes to quotients by odd-order systems inside the sides, which give
     `D_{4d/q}` with the sides kept. The quotient by `⟨z⟩` is `D_{2m}`, which is handled by DMMS
     Theorem 5.4 directly.
   - On the quotient, the system of size `p` is `Orb((R_p)^C)`, since `D_{4d}` has a unique
     subgroup of order `p`. That is what Lemma 4.5 needs.
   - A minimal block system exists because the sides are a non-trivial one.
2. *The crossing case.* Muzychuk's theorem gives the system `C/B` for `⟨S_R, S_T^g⟩` only (DMMS
   skip the same step). It is `R^B`-invariant: a regular cyclic group has one system with blocks
   of size `p`, the orbits of its subgroup of order `p`, which is characteristic in
   `S_R^B ⊴ R^B`. The same holds for `T^g`. So `C`, with blocks of size `2p`, is a block system of
   `⟨R, T^g⟩`.
3. *Orbits of size `p`.* DMMS's "`|P| < p²`" is not true as written. The right reason: the
   `P`-orbits have size a power of `p`, at most `2p < p²`, and each contains an `R_p`-orbit of
   size `p`. Lemma 4.5 then does the conjugation itself.
4. *Odd `k`.* A minimal block with an odd prime factor lies inside the sides, so its stabiliser
   is `Z_k` with `k` squarefree; the other groups listed above cannot occur. The block group is
   primitive of squarefree degree and contains a regular cyclic subgroup. Proposition 3.5's
   cases (1)–(5) are excluded, and only `A_k`, `S_k` or case (6) remain. The `A_k` branch of
   Proposition 5.1 transfers (Lemmas 4.3 (4), 4.4, 4.3 (3)).
5. *`k = 4` is redundant.* `R_{B} ≤ S_R` has order dividing `2m`, so `k = 4, 8, 16` never occur.
   The sentence on how 3 could enter is speculative.
6. *`D_{2m}`.* DMMS's proof for it uses only the odd-`k` case and Case 1 with `k = 2`, both
   checked here. Its centre is trivial, so Case 2 and the doubtful steps are never reached.
7. *Small points.* In the subgroup list, `d = 1` is allowed (`Z_2`, `D_4`). Read "acting
   regularly" for the two-orbit cyclic subgroup.

**The end of the argument (Babai).** Suppose `γ` conjugates `S_2 = C` to `T`. If `γ` swaps the
sides, replace it by `γ τ` with `τ ∈ R_1 \ T`: `τ` normalises `T`. The result keeps the sides
and normalises `T`, so it is `x ↦ u x + b` on notes and `x ↦ u x + c` on blocks, with the same
`u`, since `T` acts by the same generator on both sides. So `A = u A' + (c - b)`.

**Referee's verdict** (a cold pass on 2026-12-23, given the papers but not this reasoning): *holds
with repairs*. The repairs are the key lemma, the `k = 4` case, the crossing `k = 2` case for
`T`, and the induction statement, all applied above. Two dependencies remain:
1. **Dobson–Morris Theorems 8.2 and 8.4: steps we could not verify** (a second cold pass, on
   2026-12-23, assuming that the two blocks of `B_n` are the orbits of `S_1` and of `S_2`). No
   counterexample was found, so whether the statement holds is still open. Line numbers below
   refer to a text extraction of arXiv:2612.07956, pp. 19–24.
   - **Theorem 8.2 (not verified).** Its proof applies Lemmas 7.1, 7.3 and 7.4 to `G_1 = ⟨ρ_1, R_2⟩`.
     Those lemmas are stated for fully switchable, or 5/2-closed, groups. We could not see why
     `G_1` has these properties: the hypothesis is on `⟨H_1, R_2⟩`, and we did not find a reason
     for it to pass to the smaller group. So we could not verify `g ∈ G_1^{(5/2)}`, and we have
     no argument of our own for it yet.
   - **Theorem 8.4, "calculations show" (not verified in one case).** The step that puts the constructed `γ` in
     `G_0^{(5/2)}` works when the fixer system of `G_0` refines `B_n`, after a corrected choice
     of the element (`β = τ_1 β'' τ_1^{-1}`). When it does not, the element `τ` used does not
     normalise `⟨σ⟩`, and we could not reconstruct the calculation for that case.
   - **Theorem 8.4, termination (not verified).** As we read it, the new blocks come from
     Theorem 8.2 (4) for `⟨S_1, S_2⟩` on one side, not for the re-minimised group, so we could
     not see that the process ends. A quantity that only increases would settle it.
   - **Smaller points, each with a fix we checked:**
     - The proof of Theorem 8.4 uses, in about ten places, that the two blocks of `B_n` are the
       orbits of `S_1` and `S_2`; for webs we add this to the hypotheses.
     - We could not derive "fully switchable by Lemma 8.3" (p. 23) from Lemma 8.3 alone.
     - For the refinement of wreath stabilisers on p. 24, we used `G_0` in place of
       `⟨H_1, R_2⟩`.
     - At the end of 8.2's calculation we get `ρ_1^{j_F n/r}` where the text has `ρ_1^{n/r}`;
       the orbits are the same.
   - **The last step** (`ρ_1`, `τ_3`, `δ_1`, p. 24) **holds** for `D_{4m}`: the reflections
     invert the unique cyclic subgroup of index 2. On that page we read the left side as `δ_1 ρ_2 δ_1^{-1}`.

**Repairing Theorem 8.4 for webs: first observations** (2026-12-23, on paper).
- *Block systems on both sides are dihedral.* Write `S_1 = T`, and let `S_2'` be the current
  conjugate of `C`. Suppose, for some `d | 2m`, the orbits of the subgroups of order `d` of `S_1`
  and of `S_2'` agree on **both** sides. Those subgroups are characteristic in the cyclic groups,
  so they are normal in `R_1` and in `R_2'`. So their common orbits form a block system of
  `⟨R_1, R_2'⟩`, not only of `⟨S_1, S_2'⟩`. On both sides, the blocks of the cyclic pair and
  of the dihedral pair are the same.
- *Why termination fails, made precise.* Theorem 8.2 (4) produces agreements on **one** side only
  (the side `C`). The next round conjugates by an `h' ∈ ⟨R_1, R_2'⟩` to re-minimise. If `h'`
  swaps the sides, a one-sided agreement on `C` is carried to `C'`, where `S_1` and `S_2'` need
  not agree, and it can be lost.
- *Candidate increasing quantity:* the set of pairs `(d, side)` on which `S_1` and `S_2'` agree.
  It increases strictly in each round of Theorem 8.2. It is kept by any re-minimising `h'` that
  keeps the sides and normalises `S_1`'s subgroups, which is the case for `h' ∈ T ⋊ ⟨multipliers⟩`
  inside the group. **The open question is whether minimality (DM Corollary 5.6, Lemma 5.5) can
  be reached by such an `h'`.** Lemma 5.5 produces its `γ` by Sylow-type switching between pairs
  of primes, which keeps the sides but need not normalise `S_1`.

**Second pass at the repair** (2026-12-23, on paper).
- *The re-minimising element can be taken to keep the sides.* Every candidate group
  `⟨R_1, h^{-1} R_2' h⟩` (`h ∈ H`) conjugated by `τ_1 ∈ R_1 \ S_1` is again a candidate:
  `τ_1^{-1} ⟨R_1, X⟩ τ_1 = ⟨R_1, τ_1^{-1} X τ_1⟩`, and `h τ_1 ∈ H`. Conjugation by `τ_1`
  normalises `R_1`, so it keeps every property that is defined from the pair `(R_1, X)`
  inside `H`: minimality, solvability (Lemma 3.7) and full switchability (Definition 5.4). So if
  `h'` swaps the sides, `h' τ_1` can be used instead, and it keeps them. This answers the first
  half of the termination question.
- *What is left of termination.* Theorem 8.2 (4) gives new blocks for the cyclic pair
  `⟨S_1, S_2'⟩` on the side `C` only. A side-keeping `h' ∈ G_1` keeps the block systems of
  `G_1`, but a partition of `C` that is a block system of the cyclic pair and not of `G_1` can
  still be moved, so the gain can be lost. By the first observation above, it is kept when
  it also holds on `C'`. The open step is therefore: **show that a one-sided gain on `C` can be
  carried to `C'`**, for instance through the reflection `τ_1^{-1} τ_2'`, which fixes both sides.
  Lemma 8.3 relates the blocks of `⟨S_1, S_2', τ_1^{-1} τ_2'⟩^C` to those of `G_1`, but Theorem 8.2
  (4) concerns `⟨S_1, S_2'⟩^C`, which is smaller.
- *Why the core step is hard.* After the DMMS step, `T` and `C'` have the same orbits for every
  subgroup order, on both sides. What the last part of Theorem 8.4's proof (which holds for webs)
  needs is that they are **equal on each side**. Passing from the same orbits to equal groups,
  within `Aut(web)`, is the twist problem once more: on one side it would follow from Muzychuk
  1995 if the side group were 2-closed, but the radical case is exactly where it is not.
  Theorem 8.2 is the paper's way through this point.

**Where the repair stands: the switching of primes** (2026-12-23, on paper).
- *What would finish the proof.* After the DMMS step, `T` and `C'` agree (same orbits) for every
  `d` in one chain of divisors of `2m`, ending at the sides. Suppose a re-minimised `G_0`
  (solvable by Lemma 3.7) admitted the orbits of `T_d` on the side `C` for **every** `d | 2m`.
  Then Dobson–Morris Lemma 3.3 (p. 6: a solvable group of almost squarefree degree that admits
  blocks of every size has only one regular cyclic subgroup) would give `C'^C = T^C`. Then, if
  the same holds on `C'`, the last part of the proof of Theorem 8.4 (which holds for webs)
  conjugates `C'` to `T`.
- *What is needed for that: switching adjacent primes.* Let `B_k ≺ B_{kp} ≺ B_{kpq}` be steps of
  the chain. Switching means also admitting `B_{kq}`. Dobson–Morris Corollary 6.2 (p. 14) gives
  it in a fully switchable group in three cases:
  - when the lower prime is the smaller one (`p < q`);
  - under a Sylow condition;
  - under a centrality condition on the block.
  From a chain with the primes ascending, the case `p < q` alone would reach every order. But
  the chain we get (DMMS, as in Muzychuk 1999 Theorem 4.9) has the **largest** prime in the
  smallest blocks, so every switch needed is of the kind `p > q`, where only the Sylow and
  centrality conditions help.
- **This is a real obstacle, not a missing calculation.** Switching `p > q` is the point where
  the cyclic theory needs 2-closure (Muzychuk 1995), and for webs the group on one side is not
  2-closed in the radical case. Dobson–Morris Theorem 8.2 is the paper's argument for this
  point, through the 5/2-closure, and it is the step we could not verify (the switchability of
  the smaller group `⟨ρ_1, R_2⟩`).
  - We expect the Sylow condition holds when `q ∤ p − 1`, which is how the hypothesis
    `gcd(m, φ(m)) = 1` of our `2m` theorem would enter. This is not checked.
  - So the open cases (42, 78, …, with a pair `q | p − 1`) are exactly where the switch is not
    automatic.
- *Termination, revisited.* The switches made by Theorem 8.2 are one-sided (on `C`). That is why
  they can be lost (see the second pass above). Carrying a switch from `C` to `C'` needs the
  reflection `τ_1^{-1} τ_2'` to keep the new partition.

**Conjugacy inside `⟨R_1, R_2⟩` and its 2-closure, tested** (`scripts/bci_conj_in_H.js`,
2026-12-23). For every regular dihedral `R_2 = ⟨C, σ⟩` of `Aut(web)`, we checked whether `⟨C⟩`
is conjugate to `T` in `H = ⟨R_1, R_2⟩` itself, with no closure taken, and otherwise in `H^{(2)}`.
- On 30, 39 webs (groups up to `5·10^4`; 21 skipped): conjugate in `H` in 35 webs. In the other 4
  it fails for some `R_2` (3 of 60, or 15 of 30). There `T` and `C` agree for `d = 3, 5, 15`
  (and sometimes 6) but not for 2 or 10. In every such case `|H^{(2)}| = 2 |H|`, and `C` is
  conjugate to `T` in `H^{(2)}`.
  - Example: the chord `[0,1,3,8,11,12,13,16,18,21,23,24,26,28]`, with `|H| = 360`.
- The radical-case chord `[0,1,10,17,19,20,23]` on 30: all 18 `R_2` are conjugate in `H`.
- **The switching element is a class-affine map.** In the example, an element of `H^{(2)} \ H`
  is, on both sides,
  - `x ↦ x + 7` on even `x`;
  - `x ↦ 11 x − 3` on odd `x`.

  Here `11 ≡ 1 (mod 10)` and `11 ≡ −1 (mod 3)`: it inverts the 3-part on one parity class only.
  This is the class-affine renaming of Lemma 2 (`keepsWeb_lemma2`, `classShift_conj_add` in
  `BCITwoM.lean`), a map we already know keeps the web. So on 30 the closure needed beyond `H` is
  supplied by Lemma 2's maps.
- **42, the hard switch `q = 3 | p − 1 = 6`** (`scripts/bci_conj_in_H_rand.js`, which takes
  `R_2 = x^{-1} R_1 x` for random `x ∈ Aut(web)`, since the groups are too large to list).
  - *Chords built to carry an order-3 multiplier on `Z_7`* (`u : Z_3 → ⟨2⟩ ≤ Z_7^×`; slices
    between classes full or empty, slices within a class unions of `{0}, {1,2,4}, {3,5,6}`).
  - *Result:* on the two webs with `|Aut| = 222264`, `C` is conjugate to `T` in `H` in 7 of 30
    samples, and in `H^{(2)}` but not in `H` in the other 23. There was no sample where neither
    holds. Here `|H|` is 4116 or 37044; four webs with larger groups were skipped.
  - *The switching element:* an element of `H^{(2)} \ H` that keeps the sides is, on both sides,
    multiplication by `4` (of order 3 in `Z_7^×`) on the `Z_7`-coordinate for `x ≡ 0 (mod 3)`,
    and the identity on the other coordinates and classes. That is the fibrewise multiplier
    predicted below, with `u(0) = 4` and `u(1) = u(2) = 1`.
- 78, and the unstructured 42 sample: running.
- First DMMS step, smaller samples (groups up to `2·10^4`): it holds for every `R_2` on 42 (5
  webs), on 70 (6 webs) and on 110 (6 webs). Larger groups were skipped (7 on 42, 6 on 70).
- **When such a map keeps the web (on paper).** Write `Z_n = Z_q × Z_p × Z_r` (Chinese
  remainders, `r = n/(pq)`) and take `f(a, b, c) = (a, u(a) b + β(a), c)`. This map is
  multiplication by `u(a) ∈ Z_p^×` on the `p`-coordinate, depending on the class `a` mod `q`, used
  on both sides. (In the 42 example `u` is not a homomorphism: any function `Z_q → Z_p^×` is
  allowed.) For `f` to keep the web we need, for all `a ≠ a'`, every `γ`, and every
  `b, b'`:

  `(a' − a, b' − b, γ) ∈ A ⇔ (a' − a, u(a') b' − u(a) b + β(a') − β(a), γ) ∈ A`.

  Since `b` and `b'` are free, whenever `u(a) ≠ u(a')` the slice `{b : (a' − a, b, γ) ∈ A}` must
  be empty or all of `Z_p`. So `f` keeps the web exactly when `A` is a union of cosets of the
  subgroup of order `p` between the classes where `u` differs. Between classes where `u` takes the
  same value `v`, the condition is `v S + β(a') − β(a) = S` for the slice `S` at `a' − a`, so the
  shifts matter. Inside a class (`a = a'`) it is `u(a) X = X` on each slice `X`. (This `f` uses
  the same shift on notes and blocks, which is a special case of the kernel `K` below.)

  This is the generalized-wreath (radical) structure, and these fibrewise multipliers are the
  extra automorphisms it creates. On 30, `q = 2` and `p = 3`, with `u = (1, −1)`, and
  `2 | 3 − 1`: the hard kind of switch, done by such a map. Found on 42 (above): `q = 3`, `p = 7`,
  with `u` of order 3 in `Z_7^×`.

**The fibre step as a cohomology class** (2026-12-23, on paper; not refereed).
- *Setting.* `p | n` prime. `B_p` is the partition of the `2n` points into `p`-fibres (the orbits of
  `T_p`, on both sides). `L` is the subgroup of `Aut(web)` that keeps the sides and permutes the
  fibres, and `K ⊴ L` is the kernel on the fibres. `L` and `K` are 2-closed: they are the
  automorphism groups of the web with the relation "same fibre" added, and with each fibre
  coloured apart, respectively. Suppose `C'` has `B_p` as the orbits of its subgroup of order
  `p`, and acts on the fibres as `T` does, so `c' = t k` with `k ∈ K`.
- *Suppose `K^F ≤ AGL(1, p)` on every fibre `F`* (the affine case; see the last item for the
  others). Then:
  - `P = K ∩ (translations on every fibre)` is the normal Sylow `p`-subgroup of `K`, elementary
    abelian, and contains `T_p` and `C'_p`.
  - `Q = K / P` embeds in `∏_F Z_p^×`: it is the group of **multiplier functions** `u` of `K`.
  - `t` acts on `Q` by the shift `φ` of the fibres.
- *Conjugating by `Q`.* For `r ∈ Q`, `r^{-1} t̄ r = t̄ · φ(r)^{-1} r`. So `t̄ q` is conjugate to
  `t̄` by an element of `Q` if and only if `q ∈ (1 − φ) Q`.
  - Also `(t̄ q)^{n/p} = t̄^{n/p} N(q)` with `N(q) = q · φ(q) ⋯ φ^{n/p−1}(q)`, and `c'^{n/p} ∈ P`.
    So `N(q) = 1`.
  - The **obstruction** is therefore the class of `q` in `H^1(⟨φ⟩, Q) = ker N / (1 − φ) Q`.
  - This group is killed by `n/p` and by the exponent of `Q`, which divides `p − 1`. For
    `n = 2m` and odd `p`, both are even, so this bound alone never gives 0. (An earlier version
    of this note linked it to `gcd(m, φ(m)) = 1`; that was wrong, and the referee caught it.)
    What does make it vanish is regularity, below.
- *Once the class is zero.* Lift the conjugating element from `Q` to `K`; any lift works. Then
  `c'` is conjugate in `⟨t⟩ K` to an element `t x` with `x ∈ P`.
  - `t_p` generates `T_p ≤ P`, so `X = ⟨t⟩ P = P ⋊ ⟨t_{p'}⟩`.
  - `⟨(t x)_{p'}⟩` and `⟨t_{p'}⟩` are complements of `P` in `X`. By Schur–Zassenhaus (coprime
    orders) they are conjugate by an element of `P`. That element conjugates `(t x)_{p'}`
    itself to `t_{p'}`, since both are `≡ t_{p'}` modulo `P`.
  - After this, `c'_p` commutes with `t_{p'}`. Now `P = ∏_Γ Z_p`, with one translation per
    component, the same on its note and block fibres: for multiplier 1, `X + d = X` with `X` a
    non-trivial slice forces `d = 0`. `t_{p'}`
    moves the components of an orbit and does not change the `p`-coordinate. So
    `C_P(t_{p'}) = T_p`, hence `c'_p ∈ T_p` and `⟨c'⟩ = T`.
  - This uses only Schur–Zassenhaus (cf. `exists_conj_eq_of_coprime` in `BCITwoM.lean`, from
    PaperLib's Hall conjugacy theorem, AI-written and agent-reviewed) and the structure of `P`.
- *Fibre groups that are not affine (open).* `K^F` contains `T_p`, so by Burnside it is
  either inside `AGL(1, p)` or 2-transitive. In the 2-transitive case each non-trivial slice is
  - a single point or its complement (then `K^F` can be `S_p`), or
  - a cyclic difference set with a 2-transitive design (Singer `PG(d, q)` with `p` prime: 7, 13,
    31, …; or the Paley `(11, 5, 2)`), or its complement.

  The common-centre condition must still hold. For an aperiodic chord every fibre has a
  non-trivial slice: slices depend only on `δ`, so a fibre without one would make `A` a union of
  cosets of order `p`. Joined fibres carry a Haar graph of `X_δ` on `Z_p`. Its group is affine
  except for difference-set slices, for instance `X = {1,2,4}` on 7 (the Fano plane), where
  `PSL(3,2)` acts 2-transitively on points and lines.
  - The test above meets this case on 42: `|K| = 28224 = 168^2` is two copies of `PSL(3,2)`
    (Fano slices), and `|K| = 5040^2` comes from single-point slices. There was no counterexample
    among those that could be listed.
  - Here the argument above does not apply, because `P` and `Q` are no longer defined. The
    natural route is Singer cycles: the regular cyclic subgroups of `PSL(d, q)` acting on points
    and on hyperplanes. This is the corrected Lemma 3 again (`K^δ` on Jones's list).
- *The structure of `Q` from the chord (slice criterion above).*
  - A multiplier function `u` (with suitable shifts) lies in `K` exactly when, for each pair of
    fibres (note fibre, block fibre) whose chord slice is neither empty nor full, `u` takes the
    same value `v` on both, and the shifts satisfy `v X_δ + (shift difference) = X_δ`.
  - *Common centre* (referee). For `v ≠ 1` the shift difference on an edge is forced to be
    `(1 − v) c_δ`, where `c_δ` is the unique point fixed by the stabiliser of `X_δ` in
    `AGL(1, p)`. Around a cycle these differences sum to 0. So `δ ↦ c_δ` extends to an additive
    map on `⟨D − D⟩`, whose order is prime to `p`, so it is constant. **So a multiplier `v ≠ 1`
    exists on a component only if all its slices share one centre `c`.** Then all note shifts on
    the component are equal, which is all the computation below uses. (Centring is not needed;
    relabelling the blocks alone, `z ↦ z − c̃`, would replace `A` by `A − c̃`, with the same BCI
    status.)
  - So `Q = ∏_Γ M_Γ`, one group `M_Γ ≤ Z_p^×` per connected component `Γ` of the graph on fibres
    joined by non-trivial slices. `M_Γ` is the set of `v` that keep every slice about the common
    centre, and it is trivial if the centres differ. The factors are independent, since the
    slices between components are trivial, and all `M_Γ` are equal, since components are
    translates of each other.
  - `φ` permutes the components. By Shapiro's lemma, `H^1(⟨φ⟩, Q)` is the sum over the orbits
    of components of `Hom(Z_s, M_Γ)`, where `s` is the order of the stabiliser of `Γ`.
  - This can be nonzero, so for `K` alone the class does not always vanish.
- **What the tests say.** On 42 (11 cases) and 30 (3 cases), every `C'` that `H` does not
  conjugate to `T` is conjugated in `⟨T, C', K⟩`, with no reflections needed. So in these
  examples the class vanishes inside `K`, as the next items explain.
- **Where a nonzero class can live.** We need non-trivial slices on a set `D` of residues mod
  `n/p` whose differences generate a subgroup of order `s` with `gcd(s, |M|) > 1`. On 42
  (`n/p = 6`, `p = 7`) take `D = {0, 2}` with slices in Z_7 that are unions of `{0}`,
  `{1,2,4}` and `{3,5,6}`. Then `s = 3` and `M = ⟨2⟩` of order 3, so `H^1 = Z_3`.
- **Regularity kills the class** (on paper; checked by the referee). Let `Γ` be a component, `r'`
  the number of components in its `φ`-orbit, and `s = (n/p)/r'`.
  - `c'^{r'}` maps `Γ` to itself, with the same multiplier `λ` on each of its fibres: the
    product of the values of `u` on the components visited. `λ` is the Shapiro image of the
    class.
  - If `λ ≠ 1`, the common-centre fact applies: the note shifts are equal along a component, so
    on note fibres each step of `c'^{r'}` has the same translation `κ`. (A direct proof of this
    step, through a "centre system" carried by `c'^{r'}`, is in the history of this file.)
  - So on a fibre, `c'^{n/p} = (c'^{r'})^s` is `y ↦ λ^s y + κ (1 + λ + ⋯ + λ^{s−1})`.
  - Regularity needs this to be a non-trivial translation, so `λ^s = 1` and the sum is nonzero.
    But if `λ ≠ 1` and `λ^s = 1`, the sum is `(λ^s − 1)/(λ − 1) = 0`, and the map is the
    identity, a contradiction.
  - **So when every fibre group is affine, every regular `c' = t k` has class 0.**
  - Example: on 42 with `u = (2, 1)` on the two components, `c'^6` fixes a point of the fibre,
    because `1 + 2 + 4 ≡ 0 (mod 7)`. The shifts are forced, not free.
- **Test** (`scripts/bci_kernel_twist.js`). For each `k ∈ K` such that `c' = t∘k` is regular,
  read off the chord `A'` along `c'` and check that `A' = uA + b`.
  - 42, `p = 7`, 324 chords with `D = {0, 2}`, including slices centred at different points: no
    counterexample in the 312 whose kernel could be listed.
  - Sizes: 216 chords with `|K| = 49` (translations only), 72 with `|K| = 441` (the order-3
    multipliers, 126 regular `t∘k` each), and 24 with `|K| = 28224`.

**Fibres that are not affine: reduction to the affine case** (2026-12-23, on paper; a cold
referee found it holds with repairs, applied here, and found no counterexample).
Each fibre is identified with `Z_p` through the coordinate `b` (Chinese remainders).
- *The kernel acts on one fibre faithfully.* Let `g ∈ K` be trivial on a note fibre `F`, and
  let `F'` be a block fibre joined to `F` by a non-trivial slice `X`. The neighbourhoods
  `z − X` (`z ∈ F'`) must be kept, so `g(z) − X = z − X`. A non-trivial `X ⊂ Z_p` has no
  translation symmetry, since its stabiliser is a proper subgroup of `Z_p`, so `g(z) = z`. The
  same works from block fibres back to note fibres, and along `Γ`. So `K` acts faithfully on
  the fibres of each component through any one of them.
  - `K = ∏_Γ N_Γ`: an empty or full slice is kept by any map that fixes the fibres, so a map
    acting independently on each component keeps the web.
  - Each `N_Γ` embeds in `Sym(p)`, so `p` divides `|N_Γ|` exactly once.
- *Sylow.* `c'^{n/p}` has order `p`, fixes every fibre, and generates the order-`p` subgroup of
  `C'`. As `C'` is semiregular, it is a `p`-cycle on each fibre, so it lies in `K`.
  - Its restriction to `Γ` generates a Sylow `p`-subgroup of `N_Γ`, as does `t_p|_Γ`.
  - Conjugate them component by component, by some `κ = ∏ κ_Γ ∈ K`.
  - `κ c' κ^{-1} = t (t^{-1} κ t) k κ^{-1}`, and `t` normalises `K`. So the new `c'` is again
    `t k'` with `k' ∈ K`, and the fibre lemma's hypotheses still hold.
  - Now `c'^{n/p}|_Γ ∈ ⟨t_p|_Γ⟩` for every `Γ`.
- *Into the normaliser.* Let `P' = ∏_Γ ⟨t_p|_Γ⟩ ≤ K`, with one translation per component.
  - `t` commutes with `t_p` and permutes the components, so `t^{-1} P' t = P'`.
  - Write `c' = t k` and `c_p = c'^{n/p}`. From `c' c_p c'^{-1} = c_p` we get
    `k c_p k^{-1} = t^{-1} c_p t`, which is in `P'` and non-trivial on each component. So each
    `k_Γ` normalises `⟨t_p|_Γ⟩`, and `k ∈ K' = N_K(P')`. `t` normalises `K'`, so `⟨t⟩ K'` is a
    group containing `c'`.
- *`K'` is the affine part of `K`:* `K' = K ∩ ∏_F AGL(1, p)`.
  - (⊆) The normaliser of a `p`-cycle in `Sym(p)` is `AGL(1, p)`.
  - (⊇) Across a non-trivial slice `X`, multipliers `v ≠ v'` on the two fibres would give
    `v' X + (v' − v) b + c = X` for every `b`, so `X` would be translation-invariant. So the
    multiplier is constant on a component, and the element normalises `P'`.
  - The translations of `K'` are exactly `P'`, by faithfulness.
- *Centres.* For any non-trivial `X`, its stabiliser in `AGL(1, p)` meets the translations
  trivially. So it is a cyclic complement, hence a point stabiliser (Schur–Zassenhaus), and it
  fixes a unique point: the centre of `X`. For a single-point slice the centre is the point.
  The block-fibre centre minus the note-fibre centre is the centre of `X`.
- *Conclusion.* The fibre lemma's proof (class, common centre, regularity, `p`-part) uses only
  the group `⟨t⟩ K'` described above: the largest affine fibre-fixing group, with translations
  `P'`. So it applies to `⟨t⟩ K'`, and `C'` is conjugate to `T` in `⟨t⟩ K`. **So the affine
  hypothesis can be dropped.** Neither 2-transitivity nor the list of 2-transitive groups is
  needed: Sylow conjugacy in `N_Γ ≤ Sym(p)` is enough.
- *Checks.*
  - The referee built `K` component by component and drew `k ∈ K`. Whenever `c' = k t` was
    regular, it looked for `κ ∈ K` with `κ c' κ^{-1}` a generator of `T`.
  - On 42 (`p = 7`), it tested single-point slices, Fano slices and mixtures, with 300 draws
    per chord and 44 to 265 regular `c'` each: no failure.
  - It also tested all chords up to affine equivalence on 10 (`p = 5`) and 15 (`p = 5` and
    `p = 3`): no failure.
  - `|K| = 5040^2` occurs only when the single-point matchings compose to the identity around
    every cycle. Otherwise the composite (the monodromy) is a non-trivial translation, and `|K|`
    is `7`, `7^2` or `7^3`.

**Periodic chords** (2026-12-23, on paper). Let `E = {s : A + s = A}` be the period group of `A`,
of order `e > 1`, and `π : Z_n → Z_{n/e}`, so that `A = π^{-1}(Ā)` with `Ā` aperiodic.
- Two notes have the same neighbourhood exactly when they differ by an element of `E`, and the
  same holds for blocks. So the twin classes of the web are the cosets of `E`, and the web of
  `A` collapses onto the web of `Ā`, with each vertex blown up `e` times.
- If the web of `B` is isomorphic to that of `A` (sides kept), the twin classes correspond. So
  `B` has a period group of order `e`, which is `E` again (`Z_n` has one subgroup of each order).
  So `B = π^{-1}(B̄)`, the isomorphism induces a side-keeping isomorphism of the quotient webs,
  and `B̄` is aperiodic.
- By BCI on `n/e` for aperiodic chords, `B̄ = u Ā + b̄`. Lift `u` to a unit `u'` of `Z_n`
  (the map `Z_n^× → Z_{n/e}^×` is onto for every `n`), and take `b` with `π(b) = b̄`. Since
  `u' E = E`, Then `u' A + b = π^{-1}(u Ā + b̄) = B`.
- **So BCI on squarefree `n` for all chords follows from BCI for aperiodic chords on every
  divisor of `n`.** No induction is needed, and squarefreeness is not used here.
  - For odd `n`, Kovács–Somlai (cited in full above) already covers every chord. The web is the
    Cayley graph of `D_{2n}` on the reflections `τ r^a`, `a ∈ A`. Automorphisms of `D_{2n}` send
    `τ r^a` to `τ r^{ua+b}`. A side-keeping web isomorphism is in particular an isomorphism of
    these Cayley graphs, so DCI gives BCI.
  - For even divisors `2m'` the aperiodic case is the route above. This closes the scope gap for periodic chords, given the aperiodic case.

**Assembly: the fibre lemma and what it leaves** (2026-12-23; read by a second cold referee,
"holds with repairs", repairs applied).

*Fibre lemma* (refereed twice). Let `A` be an aperiodic chord on squarefree `n` and `p | n` prime.
Let `L` be the full stabiliser of the fibre partition `B_p` in the side-keeping web group, and
`K` its full kernel. Suppose every fibre group `K^F` is affine. Let `C' ≤ L` be regular on both
sides, with the fibres as the orbits of its subgroup of order `p`, and acting on the fibres as
`T` does. Then `C'` is conjugate to `T` in `⟨t⟩ K`.

*Consequence* (conditional), for an aperiodic `A` on `n = 2m`, `m > 1` odd and squarefree, with
`p` the largest prime of `m` (only the DMMS step uses that `p` is the largest).
1. *The dihedral groups.* Write `C'` in its own coordinates as the web of a chord `A'` (Babai).
   The map `i ↦ −i` that swaps the sides is then a web automorphism inverting `C'`. So
   `R_2 = ⟨C', σ⟩` is regular dihedral of order `2n`, and likewise `R_1 = ⟨T, d⟩`.
2. *The first step* (from the DMMS adaptation, checked line by line with repairs): there is
   `g ∈ ⟨R_1, R_2⟩` such that `⟨R_1, R_2^g⟩` has a block system with blocks of size `p` inside
   the sides. A cyclic group has one block system of each size, so these blocks are the orbits of
   `T_p` and of `(C'^g)_p`. Conjugation keeps the sides partition, so `C'^g` keeps the sides,
   and `C'^g ≤ L`. Write `C'` for `C'^g`.
3. *The lift* (**assumed: condition (ii)**): `C̄'` is conjugate to `T̄` in `L/K`.
   - Conjugate `C'` by a lift `h ∈ L`. This keeps `B_p`, so `C'_p` still has the fibres as
     orbits.
   - `C' ∩ K = C'_p`, so `C̄'` has order `n/p`, and `h^{-1} c' h ≡ t^j` on the fibres with `j`
     prime to `n/p`.
   - Take `i` prime to `n` with `i j ≡ 1 (mod n/p)`. Then `(h^{-1} c' h)^i` acts on the fibres
     as `t`.
4. *The fibre lemma* (affine fibres, or any fibres by the reduction above) gives `γ` in the web group with
   `C'^γ = T`. If `γ` swaps the sides, use `γ d` instead: `d` normalises `T`.
5. Babai's lemma then gives `A' = u A + b`.

*What remains,* for BCI on every aperiodic `A` with `n = 2m`:
- ~~the DMMS adaptation~~: the first step was checked line by line (repairs applied). Only
  Muzychuk 1999 Theorems 1.8 and 4.9 (CFSG) and DMMS's general lemmas are cited;
- **condition (ii)**, the lift from `L/K`. This is the old break point 2: `L/K` can be much
  smaller than the group of the coloured quotient web (1029 against `3.8·10^11` on 42).
  - For (ii) to follow from "`L/K` is the whole coloured quotient group" plus induction, the
    colours must be the `AGL(1, p)`-orbits of the slices `X_δ`, since `L` moves `X_δ` to
    `v X_δ + s`.
  - BCI for webs coloured that way is a different statement from BCI for chords.
  - *Test* (`scripts/bci_lift_quotient.js`). Compare `|L/K|` with the group of the quotient web
    on `n/p`, coloured by the slices up to translation (T) or up to affine maps (A).
    - On 30 (`p = 5`, 60 chords), `L/K` equals the T-coloured group in 48 and the A-coloured
      one in 47.
    - On 42 (`p = 7`, 80 chords), it equals the T-coloured group in 66 and the A-coloured one in
      58.
    - `L/K` is never larger than the A-coloured group. It is larger than the T-coloured group in
      4 chords on each `n`, where `L` turns one slice into an affine image of another.
    - It is strictly smaller than both in 8 chords on 30 and 10 on 42. Neither colouring
      describes `L/K` in general: the slices are coupled across components by the common
      multiplier.
    - So (ii) is not a BCI statement for one coloured quotient web. The next candidate is a
      quotient web with its slices up to affine maps, together with the constraint that the
      multipliers agree along each component.
  - *Test of (ii) itself* (`scripts/bci_lift_conj.js`). For each chord, list every cyclic
    subgroup of `L/K` that is regular on both sides of the fibres, and check that it is
    conjugate to `T̄` in `L/K`. This is stronger than (ii), which needs it only for the images of
    regular `C' ≤ L`.
    - On 30 with `p = 5`: 60 of 60 chords pass. With `p = 3`: 53 of 53 pass (7 groups above
      the cap).
    - On 42 with `p = 7`: 79 of 79 pass (80 chords, 1 above the cap), and 324 of 324 pass with
      `D = {0, 2}`. **So (ii) held in every case tested.**
  - *A route to (ii): 2-closed quotients.* Suppose `L/K` is 2-closed on the fibres, that is,
    the full group of its orbital colouring. Then `L/K` is the group of a *coloured web* on
    `n/p`, with colours on note pairs, block pairs and note–block pairs, all invariant under
    `T̄`. The whole argument may then be run again inside it:
    - The regular dihedral groups are the images of `R_1` and `R_2^g`, which keep `B_p`.
    - The DMMS step is pure group theory.
    - The fibre lemma with the Sylow step uses only the full kernel of a 2-closed group on the
      fibres: products over components, faithfulness through a non-trivial slice, the edge
      identity, the common centre, and regularity. With several colours, including colours
      inside a side, a cold referee found that most of it carries over, **but not verbatim**:
      - *(H) is needed:* some note–block slice of some colour must be non-trivial, that is,
        the cross colours are not invariant under `+n/p`. Without (H), no component meets
        both sides. Then `C_P(t_{p'}) = Z_p × Z_p`, and the conclusion itself fails.
        - Counterexample on 30 with `p = 5`. Colour note pairs and block pairs by whether
          `y − x = 6`, and note–block pairs by whether `(z − y) mod 6 ∈ {0, 1}`.
        - Then `c'` = `+1` on notes and `+7` on blocks is regular and lies in `t K`. But it is
          conjugate to no generator of `T` in the full group, even with side swaps: `c'^6` is
          `+6` on notes and `+12` on blocks.
        - In the one-chord case, (H) is aperiodicity.
      - Under (H), faithfulness, `K = ∏_Γ N_Γ`, the Sylow step and the constant multiplier on
        a component hold.
        - The common centre holds too: note–note and block–block centres are 0, and the cross
          centres are constant.
        - Regularity and the `p`-part step hold.
      - Self-slices (a fibre to itself) are trivial for the component graph. They only force a
        centre of 0 when `v ≠ 1`.
      - Tests by the referee, drawing `k ∈ K` and testing `c' = t k`. On cross-aperiodic
        coloured webs (166 on 30, 66 on 42; about 9000 regular `c'`): no failure. On
        cross-periodic ones, 3 of 14 webs on 42 fail.
      - So the induction must also show that (H) holds for each quotient it meets.
    - So BCI on `n = 2m` would follow, by induction on the number of primes, from one lemma:
      **when `p` is the largest prime, `L/K` is 2-closed.** That lemma would also be needed for
      coloured webs, since the induction passes through them.
  - *Test of 2-closure.* `L/K` was 2-closed in every case with `p` the largest prime: 60 of 60
    on 30 with `p = 5`, and 80 + 324 on 42 with `p = 7`. With `p = 3` on 30 it fails in 3 of 53
    chords (for instance `[0,1,2,6,7,14,19,25]`, with `|L/K| = 40` against 240 for its
    2-closure), though (ii) still holds there. So the lemma, if true, uses that `p` is the
    largest prime. We have no proof of it yet.
  - *The lemma is false as stated, even for `p` the largest prime.* On 70 with `p = 7`, take the
    chord `[0,1,2,15,29,44,56,57]`. Its slices are single points on the eight `δ (mod 10)` with
    `δ ≢ 3 (mod 5)`, copied from the failing chord on 30 with `p = 3`.
    - `|L| = 280` and `L/K = AGL(1, 10)`, of order 40.
    - `AGL(1, 10) = Z_2 × AGL(1, 5)` acts on `Z_2 × Z_5`, and `AGL(1, 5)` is 2-transitive. So
      the 2-closure of `L/K` contains `Z_2 × S_5`, of order 240.
    - The orbitals see pairs of fibres. Whether a fibre permutation lifts depends on the
      *monodromy* of the single-point matchings around cycles of fibres, which pairs do not
      see.
    - (ii) still holds there: every regular cyclic subgroup of `L/K` is conjugate to `T̄`.
  - *The minimal group.* Replace `Aut(web)` by `M = ⟨R_1, R_2^g⟩^(2)`, where `g` is the DMMS
    conjugator. `M` is the group of a coloured web (its orbital colouring) and keeps `B_p`. What
    the induction then needs is weaker: **every element of `⟨R̄_1, R̄_2⟩^(2)` lifts to `M`**, so
    that the conjugacy found on the fibres takes place in `M_0/K` (`M_0` the side-keeping part).
    - On the two chords above (with `p = 3` on 30 and `p = 7` on 70), `M_0/K` is 2-closed.
    - Test (`scripts/bci_lift_minimal.js`). For every regular dihedral `R_2` in `Aut(web)`,
      find the DMMS conjugator `g` in `⟨R_1, R_2⟩`, form `M`, and check that `M_0/K` is
      2-closed and that `C̄` is conjugate to `T̄` in it.
      - On 30 (60 chords, 39 below the cap; 468 groups `R_2`), with `p = 5` and with `p = 3`:
        `M_0/K` was 2-closed every time, and `C̄ ~ T̄` every time.
      - On 42 with `p = 7` (40 chords, 28 below the cap; 1891 groups `R_2`): the same.
      - So the minimal form survives where the full form failed, for the largest prime and
        for `p = 3` alike.
  - **Where the lift stands: two precise open steps.** The induction runs on coloured webs
    whose group is `M = ⟨R_1, R_2⟩^(2)`, with two regular dihedral groups sharing the sides.
    1. *Lifting:* for `p` the largest prime, `M_0/K` is 2-closed on the fibres. Equivalently,
       every element of `⟨R̄_1, R̄_2⟩^(2)` lifts to `M`. This held in every test.
    2. *(H) in the quotient:* the quotient's cross colours are not invariant under
       `+(n/p)/q`, for `q` the next prime. Otherwise the fibre lemma fails there (referee's
       counterexample above), and a separate argument is needed, perhaps a coloured version
       of the reduction for periodic chords.
       - *Test* (same script). (H) for the orbital colouring of `M_0/K` at the next prime
         held every time: on 30 and 42 with `q = 3`, and on 70 (`p = 7`, the chords of the
         `AGL(1, 10)` family) with `q = 5`.
       - In the same runs, `M_0/K` was always 2-closed and `C̄ ~ T̄`, including the 70 chord
         where the full `L/K` is not 2-closed.
       - Without (H), the conclusion fails even for groups: in the referee's example,
         `⟨c'⟩ = {(+k, +7k)}` is conjugate to `T` by `z ↦ 13 z` on blocks only, and that map
         is not in the group.
    - **A route with no lifting step** (2026-12-23, on paper; a cold referee found it holds with
      repairs, applied here). The fibre lemma
      need not be applied to a 2-closed group. Run it inside the image group itself.
      - *Decomposable groups.* Call a group `G` on notes ⊔ blocks *decomposable* for a block
        system `𝓑` (inside the sides, made of `T`-orbits) if the kernel `K_𝓑` of `G` on `𝓑` is
        the direct product of its restrictions to the components. Here the components are
        those of the graph on blocks joined by a non-trivial orbital slice of `G`.
        - `Aut(web)`, and any 2-closed group, is decomposable for every such `𝓑`: between
          components the slices are empty or full, so a map acting on one component alone
          keeps every orbital.
      - *Decomposability passes to quotients.* Let `G` be decomposable for `B_p` and `B_{pq}`,
        `L` the stabiliser of `B_p`, and `K` its kernel. The kernel of `L/K` on the `q`-blocks
        of fibres is `(K_{pq} ∩ L) K / K`.
        - Restricting an element of `K_{pq} ∩ L` to one component (identity elsewhere) gives
          an element of `G`, by decomposability, and it still keeps `B_p`.
        - So `K_{pq} ∩ L`, and its image, are products over `G`'s components at level `pq`.
        - **This is not yet decomposability of `L/K`** (referee). Its own components, read
          from the orbitals of `L/K` on fibres, are never coarser than `G`'s. Restrict
          `t^{n/(pq)}` to one `G`-component: it lies in `G`, keeps `B_p`, and moves fibres on
          that component only, so the slices of `L/K` between different `G`-components are
          trivial.
          - They can be finer: a `G`-slice can be non-trivial on points while every pair of
            fibres meets it. The fibre lemma in `L/K` needs the product over the finer ones.
          - So decomposability of each quotient for its own components is a hypothesis to be
            proved. The referee's test held in all 145 random chords (60 on 30, 60 on 42, 25 on
            70), though with only a few `q`-blocks these hardly exercise splitting.
      - *What the fibre lemma uses of `K`.*
        - Its elements keep the orbital slices of `G`. This is true for any group, since `G`
          keeps its own orbitals, and every orbital is `T`-invariant.
        - Faithfulness on one fibre per component: through a non-trivial orbital slice, as
          before.
        - `K` is a product over components, so `P' ≤ G` (the restrictions of `t^{n/p}`), and
          `Q = K'/P'`, defined inside `G`, is an induced module. `K'` lies in the affine maps
          with one multiplier per component. The converse (that every such map is in `G`)
          fails for groups that are not 2-closed, and the proof does not use it. That gives Shapiro's lemma and the `λ` argument.
        - The class is then zero in `H^1(⟨φ⟩, Q_G)`, and its coboundary is realised in `G`.
        - Schur–Zassenhaus happens inside `⟨t⟩ P' ≤ G`.
        - So the conjugator lies in `⟨t⟩ K ≤ G`, and **no lift is needed.** On the 70 chord,
          the conjugators are taken in the image group of order 40 itself (`Z_10 ⋊ Z_10^×`), not in
          its 2-closure.
      - *The scheme* (induction on the number of primes). The statement: let `Ĝ`
        contain `R_1, R_2` regular dihedral with common sides, and let its side-keeping part
        `G` be decomposable, for its own components, at every level of the chain of residue
        classes. Suppose also that (H) holds at every odd level. Then `C'` is conjugate to `T`
        in `G`.
        - Proof step. The DMMS first step gives `g` with `B_p` a block system of
          `⟨R_1, R_2^g⟩`.
        - The images of `R_1, R_2^g` in `L̂/K̂` are regular dihedral on the fibres, and
          `L̂/K̂` is decomposable again. So by induction `C̄'^g ~ T̄` in `L/K`.
        - Any element of `L/K` lifts to `L` by definition, so `C'` is conjugate in `L` to a
          group acting on the fibres as `T`.
        - The fibre lemma in `L` finishes. The kernel of `L` on `B_p` is `K`. (H) passes from
          `G` to `L`, since finer orbitals keep a non-trivial slice. `L`'s components equal
          `G`'s, by the translation argument above at level `p`. If the conjugator swaps sides,
          multiply it by `d`, or by `d̄` in a quotient.
        - The conjugator lies in `G` at every step. The earlier lifting problem came only from
          looking for it in a 2-closure.
      - *What remains.* (H) for the orbitals of each image group, at each level: some
        note–block orbital slice must be non-trivial for the prime of that level. Without
        it the components lie inside one side and `C_P(t_{q'}) = Z_q × Z_q`. This is not
        proved.
      - *Test of (H) for the image group's own orbitals* (`scripts/bci_lift_conj.js`, env
        `HCHECK`), at the next prime `q`:
        - 30 (`p = 5`, `q = 3`): 289 hold, 10 fail;
        - 42 (`p = 7`, `q = 3`): 346 hold, 13 fail;
        - 70 (`p = 7`, `q = 5`): 105 of 105 hold.
        - **Every failure was a periodic chord** whose period group has order `q` (period 10
          on 30, period 14 on 42). Periodic chords reduce to aperiodic ones on a divisor
          (section "Periodic chords"), so they need no (H).
        - So in every test, (H) held for aperiodic chords.
      - *The last level*, the prime 2, from blocks of size `m` to the sides, needs no (H). A
        regular cyclic group of order 2 on each side is unique.
      - **For `n = 2qp` the route then rests on two lemmas,** both of which held in every test:
        1. *Decomposability:* the kernel of `L/K` on the `q`-blocks is a product over the
           components of `L/K` itself.
        2. *(H) in the quotient:* for an aperiodic chord, the note–block orbitals of `L/K`
           (with `p` the largest prime) are not invariant under `+(n/p)/q` on the block
           coordinate.
        - At the top level, (H) for the web itself is aperiodicity.
      - **Lemma 2 is false.** On 42 (`p = 7`, `q = 3`), take an aperiodic chord whose slices
        along each class mod 2 of `δ ∈ Z_6` are affine images of one another:
        `X_{δ+2} = λ X_δ + τ_{δ mod 2}`, with `λ ∈ {2, 4}` of order 3.
        - One example is `[6,11,20,21,28,29,31,33,34,36,37,38]`, with slices `{1,6}`, `{2,3}`,
          `{3,6}`, `{0,5}`, `{0,6}`, `{1,4}` on `δ = 0, …, 5`. Its differences have gcd 1, so
          its web is connected.
        - In 8 of 80 random chords of this family, (H) fails for `L/K`.
        - In those 8, `L/K` has regular cyclic subgroups that are **not** conjugate to `T̄`.
          None of them is the image of a regular `C' ≤ L`.
        - BCI still holds for all 8 (`scripts/bci_web_conjugacy.js`: 8 checked, 0 failures).
        - In the degenerate case where all odd slices are empty, the chord lies in `2 Z_42`.
          There (H) fails in 80 of 80.
        - Earlier tests missed this family because random chords rarely have such slices.
      - **What this means for the route.** Running the induction inside `L/K` alone is not
        enough. When (H) fails in the quotient, the quotient group has regular cyclic subgroups
        that are not conjugate to `T̄`. The proof must show that they do not come from a regular
        `C' ≤ L`. That information is at the level of `p`: aperiodicity of `A` and the slices
        themselves.
        - So condition (ii), *in its weak form* (only images of regular `C' ≤ L`), is the open
          step again. It held in every test, these 8 included.
        - Lemma 1 (decomposability) is still open as well.
      - **Why the bad subgroups do not lift: the twist lemma** (2026-12-23, on paper; a cold
        referee found it holds with repairs, applied here, and that the gap first named is not
        real).
        - *Example.* On 42, the chord `[6,11,20,21,28,29,31,33,34,36,37,38]` has `|L| = 126`
          and `K = T_7`. An element of `L` acting on the fibres as `(+1 on notes, +5 on
          blocks)` is `x ↦ 25x + 19` on notes and `x ↦ 25x + 29` on blocks. Its multiplier on
          `Z_7` is `4`, and a regular lift would need multiplier 1 (step 3 below).
        - **Twist lemma.** Let `A` be aperiodic and `c' ∈ L` regular. Suppose `c'` acts on the
          note fibres as `u ↦ u + α` and on the block fibres as `v ↦ v + β`, with
          `α, β ∈ Z_{n/p}`. Then `α = β`.
        - *Proof.*
          1. *`C'_p ≤ K`.* `c'` is an `n`-cycle keeping the fibre partition, so it permutes
             the `n/p` fibres of each side cyclically. So `g = c'^{n/p}` fixes every fibre,
             and its orbits are the fibres.
             - `K = ∏_Γ K_Γ`, with `K_Γ ≤ Sym(p)` (faithfulness), so `P'` is a Sylow
               `p`-subgroup of `K`.
             - Conjugate in `K` so that `g ∈ P'`. This keeps `c'` regular and does not
               change its action on the fibres.
             - `g` has no fixed point, so it is non-trivial on every component, and `P'` is
               the only Sylow `p`-subgroup containing it. `c'` centralises `g` and normalises
               `K`, so it normalises `P'`. Hence `c'(x + s) = c'(x) + λ_Γ s` on the fibres of
               each component, in the `Z_p` coordinate.
          2. *`λ = 1`.* Let `h = c'^{r'}` be the first power mapping `Γ` to itself, with
             multiplier `λ` (the product of the `λ_Γ` along the orbit). `h` centralises `g`,
             and conjugation by `h` multiplies `g|_Γ ≠ 0` by `λ`. So `λ = 1`.
          3. *A period.* Now `h` translates each fibre of `Γ` by some `a_F`, and shifts
             note–block differences by `e = r'(β − α)`. The edge identity gives
             `X_{δ+e} = X_δ + (a_{F'} − a_F)`. The shift depends only on `δ`, since a
             non-trivial slice has no translation symmetry. Trivial slices stay trivial of
             the same kind, so the identity holds for all `δ`.
          4. *The shift is constant.* `φ(d) = a_{u+d} − a_u` is a homomorphism from
             `H = ⟨D − D⟩` (the components are the cosets of `H`) to `Z_p`. `|H|` divides
             `n/p`, which is prime to `p`, so `φ = 0` and the shift is one constant `c`.
          5. So `A + (e, c) = A`, and aperiodicity gives `e = r'(β − α) = 0`.
          6. *Conclusion.* `c'` maps the component of note `u` to that of note `u + α`, so
             `β − α ∈ H`. `α` generates `Z_{n/p}`, so `r' = [Z_{n/p} : H]`. Since `n/p` is
             squarefree, `gcd(r', |H|) = 1`, and `r'(β − α) = 0` forces `β = α`. ∎
        - The referee tested this on 42 in three families of 60 aperiodic chords each,
          including 3 components with `q | r'`. No regular element of `L` acted on the fibres
          by translations with `α ≠ β`.
      - **Consequence: (H) is not needed in the quotient.** Run the fibre lemma inside `L/K` at
        the level `q`.
        - Without (H), every step except the `p`-part step still holds. The referee of the
          coloured fibre lemma checked this, block-only components included.
        - That step now gives only this: `C̄'` is conjugate in `L/K` to `⟨t̄_{q'} x⟩` with `x`
          a pair of translations, one on note components and one on block components. So
          `C̄'` is conjugate to a group acting on the fibres by translations, possibly
          different on the two sides.
        - Lift the conjugator to `L`. The twist lemma then makes the two translations equal,
          so the group is `T̄`.
        - **So for `n = 2qp` the route now rests on one lemma: decomposability of `L/K` for
          its own components at level `q`.**
          - The referee's test (`referee8/dec.js`), run also on 40 chords of the twisted family
            on 42, held every time. In 4 of them `L/K` has two components on the four
            `q`-blocks, with a kernel of order 9.
          - A proof would use that `L` is 2-closed, as the stabiliser of `B_p` in `Aut(web)`.
            Its kernel on the `pq`-blocks then splits over `L`'s components. What is missing is
            the case where a component of `L` splits into several components of `L/K`.
          - *What the fibre lemma in `L/K` really uses of decomposability* (on paper, not yet
            refereed). Write `K̄` for the kernel on the `q`-blocks and `Γ_i` for the
            components of `L/K`.
            - `K̄ ≤ ∏ N_{Γ_i}` with `N_{Γ_i} ≤ Sym(q)`, faithfully. This needs only the
              orbitals of `L/K`, not a product.
            - Let `g ∈ K̄` have no fixed point. A `q`-subgroup of `∏ N_{Γ_i}` containing `g`
              projects into `⟨g|_{Γ_i}⟩` in each factor. So `P* = K̄ ∩ ∏ ⟨g|_{Γ_i}⟩` is the
              only Sylow `q`-subgroup of `K̄` containing `g`.
            - So the Sylow step and "`c̄'` normalises `P*`" hold without decomposability:
              conjugate `c̄'_q` into the Sylow subgroup that contains `t̄_q`.
            - For `n = 2qp`, `t̄_{q'}` swaps the two `q`-blocks of each side. So any element of
              `P*` that commutes with it is a pair (one translation on notes, one on blocks),
              whatever `P*` is. The twist lemma then applies.
            - **What still uses the product** is the class step. It needs Shapiro's lemma for
              `Q = K̄'/P*`, so `Q` must be induced from one component. If `K̄` is only a
              subdirect product, `Q` may be a diagonal subgroup, and the `λ` argument must be
              redone for it.
            - *The class step for `n = 2qp`, worked out.* `c̄' = t̄ k̄`, with `k̄` normalising
              `P*`, and `φ` (conjugation by `t̄`) acts on `Q` as an involution, swapping the
              two `q`-blocks of each side.
              - `c̄'^2` centralises `c̄'_q`, which is non-trivial on every component. So the
                multiplier of `c̄'^2` is 1, and the class lies in `ker N`, with `N = 1 + φ`.
              - When `Q` is induced (decomposability), `ker N = (1 − φ) Q`, and the class is
                zero.
              - If `Q` were the diagonal `{(b, b)}` of `M × M`, then `(1 − φ) Q = 1` while
                `ker N` contains `(−1, −1)`. `H^1 = Z_2` could then be non-zero, carried by
                the multiplier `−1` on the `q`-coordinate.
              - **So the precise obstacle is:** rule out a regular `c' ∈ L` whose image is
                `t̄ · (−1 on the q-coordinate)` when `K̄` is diagonal across the two swapped
                components, or prove decomposability.
              - The twist lemma's argument (multiplier on the `p`-coordinate, then a period)
                is the natural tool. In every test, `K̄` was a product, so this case was never
                met.
            - **Decomposability itself is false** (search with the referee's `dec.js`).
              - The search covered 150 + 150 + 80 chords on 42 and 40 on 78. All were
                decomposable except one.
              - The exception is `[2,3,4,6,9,11,13,14,16,17,23,25,27,30,31,36,37,38,39,40,41]`
                on 42, which is in the twisted family.
                - `|L| = 378`, `|L/K| = 54`, and the kernel on the `q`-blocks has order 27.
                - There are four components, one per `q`-block, and a product would have
                  order 81.
              - The fibre lemma in `L/K` still works there:
                - the kernel is a 3-group, so `P*` is all of it and `Q = 1`;
                - the class step is empty;
                - the `p`-part step gives a pair of translations, and the twist lemma applies.
              - BCI holds for that chord.
            - **What `n = 2qp` needs** (corrected by a cold end-to-end referee): only that
              *the class of the regular `c̄'` vanishes*.
              - The identity `ker(1 + φ) = (1 − φ) Q` that an earlier version asked for is
                too strong. It fails for a component fixed by `φ`, where
                `ker(1 + φ) = M[2] ∋ −1` but `(1 − φ) Q = 1`.
              - There the class is still killed, by the regularity argument. With the common
                centre, `c̄'^2` is `y ↦ λ^2 y + (1 + λ) κ`, which is the identity when `λ = −1`.
                That argument needs only that `k̄` keeps the orbital slices.
              - The open case is a pair of components swapped by `φ` whose `Q` is
                `φ`-stable but not induced. Examples are the diagonal `{(a, a)}`, with
                obstruction `−1`, and the anti-diagonal `{(a, a^{-1})}`, with `H^1 = M/M^2`.
                Neither occurred in any test.
              - **A regular `c' ∈ L` whose image is `t̄·(−1 on the q-coordinate)` does exist**
                (referee). On 42 = `Z_2 × Z_3 × Z_7`, take
                `A = {0} × Z_3 × {0,1,3} ∪ {1} × {1,2} × Z_7`, and on both sides
                `c'(ε, y, x) = (ε + 1, −y + a_ε, x + 1)`. Here `(a_0, a_1) = (0, 1)` on notes and
                `(1, 0)` on blocks.
                - There `Q` is a product, so the class is zero and the chord is BCI.
                - So the twist lemma's argument cannot rule out the `−1` image from aperiodicity
                  alone. A proof must use how `Q` is tied across the two components through
                  the level `p`.
            - *Where a tie can come from* (refereed).
              - `L_q`, the subgroup fixing every `pq`-block, is 2-closed. Its orbits are the
                four `pq`-blocks, since `⟨t^2⟩ ≤ L_q`. A 2-closed group is the product of its
                restrictions to the components of its graph of non-trivial orbitals. So
                `K̄ = L_q/K` is a product over the components of `L_q`.
              - **This says little.** `L_q` has one component as soon as both halves
                `A ∩ 2Z` and `A ∩ (2Z + 1)` are non-trivial, and that holds for every chord
                met so far. A tie may also run along a path through other `pq`-blocks.
            - **The open case does occur** (referee's search, scripts in its scratch folder).
              - On 42 there are 6 chords where `Q` is diagonal across a swapped pair,
                `Q = {(1,1,1,1), (−1,−1,−1,−1)}`. One of them is `[0,11,13,14,19,23,28,29,31]`.
              - In each, `L/K` has 6 regular elements with class `−1`, so the quotient alone
                cannot kill the class.
              - But every regular `c' ∈ L` (36 each) has class 0, and BCI holds.
            - **Mechanism, and a proof for that family** (`q = 3`, any `p`). Found by the
              referee and not yet checked by a second one.
              - *The family:* one half (parity `η'`) has the same non-trivial slice `S` at all
                three `y`, which ties the `p`-coordinates of `Γ` and `t̄Γ`. The other half has
                a non-trivial slice.
              - *The proof:*
                1. Conjugate in `K` so that `c'` is affine on each fibre.
                2. The `S`-edges join every note fibre of one parity to every block fibre of
                   the other. `S` has no translation symmetry, so the shifts are constant on
                   each half and the multipliers agree.
                3. The other half gives one multiplier `λ` and one shift.
                4. Comparing the two block halves, with 2 invertible mod `p`, gives one
                   affine map `x ↦ λx + α` for all of `c'`.
                5. Regularity of `c'^6` forces `λ = 1`, and then all shifts vanish.
                6. So `c̄'`, a reflection on the `q`-coordinate, keeps the other half's
                   slices as sets.
                7. Then the partial reflection (on the two `pq`-blocks of `Γ`, `x` unchanged,
                   identity on `t̄Γ`) is a web automorphism in `L_q`.
                8. This puts `(−1, +1)` into `Q`, which contradicts diagonality.
              - Regular elements of class `−1`, built to make unions of orbits into chords
                (19 cases on 42), always gave a product `Q`. 40 chords on 78 gave no diagonal
                `Q`.
            - *Second referee of the 8 steps:* holds with repairs.
              - Step 5 does not exclude `λ = −1`, since `c'^6` can then still be a `p`-cycle.
                Use the twist lemma's step 2 instead: `c'` centralises the non-zero uniform
                translation `c'^6`, so `λ = 1`.
              - Step 4: with `λ = 1`, the `S`-edges give `κ = 0`. On the other half,
                `X_{(η, β−d)} = X_{(η, d)} + τ` at `d` and at `β − d` gives `2τ = 0`.
              - Step 7 was checked for every kind of edge.
              - Step 8 is stronger than stated. With `u = (−1 on Γ, +1 on t̄Γ) ∈ Q`,
                `u·φ(u)` is the class, so the class is a coboundary whatever the shape of `Q`.
            - **The class step for `q = 3`, every `p ≥ 5`** (the second referee's proof; not
              yet checked by a third).
              - *Setting:* `c̄'` acts as `(ε, y) ↦ (ε + 1, m_n y + a_ε)` on notes and with
                `(m_b, b_ε)` on blocks. Regularity gives `a_1 ≠ a_0` and `b_1 ≠ b_0`.
              - *`m_n ≠ m_b` is impossible.* Under `c'^2` the slices of each half shift by an
                amount that is affine in `d`. That is a homomorphism `Z_3 → Z_p`, hence zero,
                so every half is constant. Then `A` has the period `(0, 1, 0)`.
              - *`m_n = m_b = −1`.*
                1. Half `η` keeps its kinds of slice under `d ↦ β_{ε,η} − d`. The two values of
                   `β` differ by `δa − δb` on one half and `δa + δb` on the other, and exactly
                   one of these is zero. Call `κ` the half with two distinct reflections and
                   `ν` the other.
                2. `κ` is constant: two reflections give a translation, then the same
                   homomorphism argument applies.
                3. If `κ` is trivial, `L_q` splits over the two parities, `Q` is induced, and
                   the class is zero.
                4. If `κ = S` is non-trivial, `λ = 1` and `ν` is exactly symmetric, by the
                   repaired steps 4–6. The partial reflection then lies in `L_q`, and the class
                   is zero.
              - *Conclusion:* for `q = 3`, that is `n = 6p`, the class step holds for every
                regular `c'`. No decomposability and no condition on `Q` are needed. It uses
                that `Sym(3) = AGL(1, 3)` and that `p ≠ 3` is odd.
              - *Tests:* about 1150 aperiodic chords on 42 and 150 on 78, in families that
                include the affine-image ties.
                - No regular element of `L` had a non-zero class, and none had `m_n ≠ m_b`.
                - 289 chords had elements of class `−1` in the quotient. In all of them one
                  half was constant, and in 244 the partial reflection was checked to be an
                  automorphism.
              - *Third referee (adversarial): holds with repairs.*
                1. Regularity: on each parity the map is `y ↦ m y + a_ε` with one `m`
                   (`Sym(3) = AGL(1, 3)`, and the 6-cycle condition gives `m_0 m_1 = 1`). For
                   `m = −1` regularity means `a_1 ≠ a_0`. For `m = +1` it means
                   `a_0 + a_1 ≠ 0`, and the class is 0 at once.
                2. The `q`-blocks need not be `L`-invariant. It is enough that `c̄'` and `t̄`
                   keep them, which the DMMS step in the quotient gives. `P*`, `Q` and `φ` live
                   in the stabiliser of the `q`-blocks.
                3. Mixed `m`: `λ = 1` comes from the twist lemma's step 2 when there are 1 or 2
                   components at level `p`. With 3 or 6, each half has at most one non-trivial
                   slice, and the kinds alone give the contradiction.
                4. Step 4 of the `m = −1` case: `λ = 1` holds only when `ν` has a non-trivial
                   slice, and then there is one component at level `p`. If `ν` is trivial,
                   `κ` is constant by `λ_0 λ_1 = 1` alone, `ν` is symmetric automatically, and
                   the partial reflection still exists.
                5. The class formalism: cocycles satisfy `z·φ(z) = 1`, coboundaries are
                   `u·φ(u)^{-1}`. This is harmless for `q = 3`, since `Q` has exponent 2. A
                   component fixed by `φ` is handled apart, by the regularity argument.
                - *Its own test* (a checker written afresh): 503 aperiodic chords on 42 (3406
                  regular images) and 185 on 78 (1204), in seven families. There were 0
                  images not conjugate to a pair of equal translations, 0 with mixed `m`, and
                  0 regular lifts with `α ≠ β`. On the draft's diagonal chord, the 6 bad
                  elements of `L/K` were found again, and none lifts.
              - **So, with the chain above and the cited theorems (DMMS, Muzychuk 1999 Theorems
                1.8 and 4.9, CFSG), BCI holds for chords on `n = 6p`** (42, 78, 114, …), as
                three referees have read it. It is not yet formalised.
            - **The class step for every odd `q < p`** (a direct proof, not yet checked by a
              second referee).
              - *The idea:* for every regular `c' ∈ L`, build a web automorphism `Ψ ∈ L` that
                fixes the `q`-blocks, is affine in `y`, normalises `P*`, and whose conjugation
                makes both multipliers 1. So the class is a coboundary, whatever the shape of
                `Q`.
              - *Setting:* `c̄'` is `(ε, y) ↦ (ε + 1, m_ε y + a_ε)` on note fibres and
                `(m'_ε, b_ε)` on block fibres. After conjugation in `K`, `c'` is
                `x ↦ λ_Γ x + g_F` on each fibre.
              1. **Regularity:** `m_0 m_1 = 1` and `m'_0 m'_1 = 1`. Half 0 is *mixed* if
                 `m ≠ m'`, and half 1 if `m ≠ m'^{-1}`.
              2. **A mixed half is constant.** All its slices have one kind and are translates
                 `Y + τ(d)`. Expanding the edge relation in characters of `Z_q × Z_q`, over a
                 field of characteristic `p` with `q`-th roots of unity, puts off-axis
                 frequencies on one side only, so `τ` is constant.
              3. **A non-mixed half has an affine symmetry**
                 `X_{η, m w + k} = λ X_{η, w} + ψ(w)`. If all its slices are non-trivial, `ψ`
                 is a homomorphism `Z_q → Z_p`, hence constant.
              4. **Cases.** Each half is constant and trivial (CT), constant and non-trivial
                 (CN), or not constant (NC). Two constant halves give a period.
                 - (a) *One half CT:* `Ψ = c' ∘ t` on one note class and the block class it
                   joins, identity elsewhere.
                 - (b) *One half CN, the other NC:* with `λ = 1` (one component at level `p`),
                   the shift `δ` of the symmetry satisfies `o δ = 0` with `o = ord(m)`
                   dividing `q − 1 < p`, so `δ = 0`. `Ψ` is `y ↦ m y` on one note class and
                   `y ↦ m y + k` on the block class it joins, with `x` unchanged. This covers
                   the anti-diagonal type (`m' = m^{-1} ≠ m`).
                 - (c) *Both halves NC:* both are non-mixed, so `m^2 = 1`. If `m = −1`, at
                   least one of `δb ± δa` is non-zero (`q` odd). That half has two distinct
                   reflections, hence a translation symmetry, hence is constant: a
                   contradiction.
              - *Uses:* `q < p` (in (b): `o` is prime to `p`), `p ≠ q`, `q` odd, the twist
                lemma's step 2, the Sylow and normaliser steps, and the DMMS step in the
                quotient.
              - *Tests* (a checker written afresh: classify the halves, build `Ψ`, check that
                it is an automorphism and that it makes the multipliers 1, check Babai's
                criterion):
                - 110: 240 aperiodic chords, about 220,000 regular elements, about 29,700
                  `Ψ` verified;
                - 130: 60 chords, about 89,000 regular elements, about 11,000 `Ψ`;
                - 182: 30 chords, about 50,000 regular elements, about 3,500 `Ψ`;
                - 42: validation.
                - No failure of any kind. Multiplier pairs of the anti-diagonal type (2/3 on
                  110, 2/4 on 182) occurred, all in case (b).
                - Limits: large groups were sampled, and elements that are not affine on the
                  fibres were skipped, as the Sylow step is not re-tested here.
            - *Adversarial referee of the proof for every `q`:* holds with minor repairs.
              1. Case (b) must also treat a NC half whose slices are all empty or full. There
                 are two components at level `p`, and `λ = 1` may fail. `Ψ` needs only the
                 kinds to be symmetric, and they are. This case is frequent (3024 `Ψ` on 110),
                 and all passed.
              2. In (b), `Ψ` acts on note class 1 with `(m_0, k_0)`, `k_0 = b_{η'} − a_0`, and
                 on block class `1 + η'`, the one reached through the NC half. The other
                 pairing does not make the multipliers 1.
              3. Case (c) needs `λ_0 λ_1 = 1` (the twist lemma's step 2), kind invariance
                 (so that every slice is non-trivial and step 3 applies), and `q ≠ p`.
              4. `q < p` is used only in (b), through `p ∤ ord(m)`. It is given, since DMMS
                 takes `p` the largest prime.
              5. Elements not affine in `y` were conjugated by elements of `L` that fix the
                 `q`-blocks. All 3238 became affine and passed.
              - *Its own test* (a checker written afresh, which also checks the intermediate
                claims): 270 chords on 110 (about 95,000 regular elements, about 11,400 `Ψ`)
                and 30 on 130. There was no failure of any kind. About 640 elements of the
                anti-diagonal type on 110 all fell in case (b). No element reached case (c)
                with `m = −1`, as the proof predicts.
            - **So, with the chain above and the cited theorems, BCI holds for chords on every
              `n = 2qp`** (`q < p` odd primes; 30, 42, 66, 70, 78, 102, 110, …), as two
              referees have read the general step. It is not yet formalised.
            - **Three odd primes, `n = 2qrp` with `q < r < p`** (first open case 210). This is
              an attempt, not a proof.
              - *The general step.* Let `L_1` stabilise the `p`-fibres, `G_1 = L_1/K_1` on
                `Z_{2qr}`, `L_2 ≤ G_1` stabilise the `r`-blocks, and `G_2 = L_2/K_2` on
                `Z_{2q}`.
                - `G_1` is not the group of a web, only of a coloured structure. It has regular
                  cyclic subgroups that are not conjugate to `T̄`, so the induction cannot be
                  stated in the quotients alone.
                - What is needed: for every regular `C' ≤ L_1`, its image in each `G_j` is
                  conjugate, by a conjugator that lifts, to translations of `Z_{n/P_j}`, where
                  `P_j` is the fibre size (one value on notes, one on blocks). At the top the
                  twist lemma makes them equal.
              - *What carries over unchanged:*
                - the DMMS step, iterated (`p`, then `r`, then `q`);
                - faithfulness, the unique Sylow subgroup and the normaliser;
                - `λ = 1` around each orbit, and regularity on fixed components;
                - the twist lemma at `p`;
                - the final fibre lemma.
                - The `p`-part step still gives one pair: `t̄_{r'}` is a `2q`-cycle on the
                  `r`-blocks of each side.
              - *The class step at level `r`, partly generalised.*
                - The halves become the `2q` residue classes.
                - Classes that are constant and trivial split the `r`-blocks into components,
                  and Shapiro's lemma reduces to one orbit.
                - With one non-constant class, `Ψ(w, z, x) = (w, μ_w z + k_w, x)` works. The
                  `x`-shift is a homomorphism from a group of order prime to `p`, hence zero.
                - With several non-constant classes, `Ψ` needs `π = ∏ m_i = 1` over one period.
                - When `q ∤ r − 1`, inflation–restriction reduces the class to a `Z_2`-class.
              - **Precise obstacles:**
                1. At level `r` the bottom level hands up a pair of translations on the
                   `rp`-fibres, possibly different on notes and blocks.
                   - Either a twist lemma for `rp`-fibres is needed, where `c'` is only
                     two-step affine and the twist lemma's step 3 fails;
                   - or level `r` must be run twisted. Then the class step must be redone and
                     Schur–Zassenhaus loses its reference element.
                2. The class step at level `q` with `rp`-fibre data: the "mixed half is
                   constant" lemma must be redone for coloured slices over `Z_r`.
                3. At level `r`: `π = −1` with several non-constant classes and several
                   components at level `p`, and `π` of order `q` when `q | r − 1` (first at
                   `462 = 2·3·7·11`).
              - *Tests on 210.* The group of a chord takes about 1.3 s to compute;
                enumerating groups is too slow.
                - 320 structured chords in six families; 123 had a group larger than `T`.
                  About 52,000 regular elements were sampled.
                - Babai's criterion failed 0 times, the twist lemma at `p` had 0 violations,
                  and 0 regular elements acted on the classes mod 6 as a twisted pair.
                - Quotient elements regular on `Z_30` but twisted on `Z_6` were frequent
                  (3234 and 1854 in two tie families). As on 42, none is regular upstairs.
                - Limits: samples only, `Ψ` not built at level `r`, and no `n` with
                  `q | r − 1` tested.
            - *Referee of this three-prime text* (on paper; no tests were run in that pass).
              It holds as an outline, with these findings:
              1. "The `p`-part step still gives one pair" holds only if the bottom level hands
                 up `α = β`. It belongs to obstacle 1, not to what carries over.
                 - The older list above ("an `r`-cycle … several values") is superseded.
              2. At level `r`, `G_1` keeps only the *kind* of each slice (its class under
                 `AGL(1, p)`), not the slice. Components, Sylow elements and `λ = 1` must be
                 defined through the rows `d` whose kind is not constant in `s`. With that
                 definition they hold.
              3. The DMMS iteration is correct. It uses the `D_{4d}` adaptation for composite
                 `d`, and the conjugator lies in `⟨R_1, R_2^g⟩`, which keeps `B_p`.
              4. Checked: inflation–restriction when `q ∤ r − 1`, Shapiro's lemma after the
                 constant-trivial classes, and the `x`-shift homomorphism in `Ψ`.
            - **Obstacle 1, top-down (referee's attempt).**
              - *A top-down invariant is circular.* Conjugations must run coarse to fine, and
                the twist lemma at `p` needs as hypothesis the output of the whole induction.
              - *A relative twist lemma at `r`* (proved on paper). Let `c̄' ∈ G_1` be regular,
                acting on the `r`-blocks by `+α` on notes and `+β` on blocks. Suppose some row
                has a kind that is not constant, and the kinds on `Z_{2q} × Z_r` have no
                period whose `Z_{2q}` part is non-zero. Then `α = β`.
                - *Proof outline:* the twist lemma's steps, run on kinds. The period is
                  `(r'(β − α), c)`, and `gcd(r', |H_r|) = 1`.
                - So in the quotient, twisted regular elements need chords whose kinds are
                  periodic in the `Z_{2q}` direction. The 3234 and 1854 twisted elements seen
                  on 210 should all be of that kind; this is not yet checked.
              - *The residual case* (kinds periodic in `Z_{2q}`, or no row with non-constant
                kind) reduces to one construction.
                - Find `Ψ ∈ L` fixing the `r`-blocks that makes the `r`-multipliers of `c'`
                  equal to 1 on each component, while `c'` shifts the classes by `β − α`.
                - Then a power of `c'` acts on the `p`-fibres by a pair of translations, and
                  the twist lemma's steps give a period of `A` with `M(β − α) = 0`.
                - Then `β − α ∈ H_r ∩ π(H_p)` forces `α = β`. No Schur–Zassenhaus is needed.
                - **That construction of `Ψ` is the precise remaining obstacle 1.** A partial
                  multiplier on one component needs `X_{d, νs} = X_{d, s}`, which fails in
                  general.
              - *Tests still to run on 210:*
                - a census of the kinds that are periodic in `Z_6`;
                - whether the twisted quotient elements all have such chords;
                - whether `Ψ` exists for the regular elements of those chords.
            - **Obstacle 1 by powers of `c'`** (on paper, not yet refereed). Here `N` is the
              set of rows of non-constant kind, and `H_r = ⟨N − N⟩`.
              1. *Lemma 1:* for `D ∈ N`, `μ'_{d+D} = μ_d`, since otherwise the row `D` would
                 have constant kind. So the multipliers are constant on each `r`-component and
                 equal on notes and blocks.
              2. *Lemma 1':* the product of `μ` around an orbit of components is 1, since
                 `c̄'^{2q}` is one translation per component.
              3. *Lemma 2:* `h = c'^R`, with `R` the lcm of the two orbit lengths, has
                 multiplier 1 at levels `r` and `p`. Its `s`-shifts are `κ` on notes and
                 `κ + θ` on blocks, independent of `d`.
              4. *Key step:* `h^r` acts on `Z_{2qr}` by a pair of translations. The twist
                 lemma's steps 3–5 on the actual slices give the period `(rR(β − α), 0, c)` of
                 `A`. Since `β − α ∈ H_r ∩ π(H_p)` and `2q` is squarefree, `α = β`.
              - **So obstacle 1 holds whenever some row has a kind that is not constant**,
                with no hypothesis on periods of the kinds.
              - Open: `N = ∅`. A suggested route is `c'^{r'_p}`, which keeps the slices up to
                translation, rerun with that finer colouring. It is stuck when every row is a
                set of translates `Y_D + σ_D(s)`.
            - *Adversarial referee of obstacle 1 by powers (on paper): holds with minor
              repairs.*
              1. The normalisation uses the product argument (unique Sylow subgroup through a
                 fixed-point-free element) run in `G_1`, where components are joined by rows
                 in `N`. It holds because a non-constant kind function on `Z_r` has no period.
                 Say in which group each step runs.
              2. Lemma 1 is correct. It also follows from the normalisation,
                 `μ_Γ = e_{c̄'Γ} / e_Γ`. Lemma 1' is a telescoping product: there is one orbit
                 of components at each level, since `α` generates `Z_{2q}`.
              3. Lemma 2 overclaims. The `s`-shift is independent of `d` only within a
                 component; across components `κ_{c̄'Γ} = μ_Γ κ_Γ`. The proof needs only the
                 within-component form. The twist lemma's step 2 at level `p` uses nothing
                 specific to `2qp`.
              4. The key step is correct. `β − α ∈ π(H_p)` needs its own line: `c̄'` moves the
                 `d`-coordinate by `α` on notes and `β` on blocks, so it maps cosets to
                 cosets. Write out `ℓ_p = [Z_{2q} : π(H_p)]·[Z_r : H_p ∩ Z_r]` for the gcd
                 argument.
              5. `N ≠ ∅` is used exactly once, to get `β − α ∈ H_r`. With `N = ∅`, `2q`
                 divides `R`, and the period found is zero. List also aperiodicity,
                 regularity, and the translation pair handed up from level `q`.
              6. The "relative twist lemma" and "residual case" passages above are superseded
                 for `N ≠ ∅`. The remaining case is `N = ∅` only, and the tests listed there
                 should be aimed at `N = ∅` chords.
              - Obstacle 2 is a plan, not yet well posed. On the `rp`-fibres `c'` is two-step
                affine, so "constant up to one translation" needs a definition, and "which
                object is expanded" in each characteristic must be said. It inherits the
                `N = ∅` gap.
              - Obstacle 3's reformulation is correct but nearly a restatement. With `N ≠ ∅`
                it reads `j ∈ Q · Z_r^×`. It is sufficient, not necessary, for BCI, since a
                conjugator from outside the kernel could also kill the class.
            - **Obstacle 2, sketched.**
              - Run the character argument on the actual row sets in `Z_r × Z_p`, coordinate
                by coordinate, in characteristics `r` and `p`. Then a mixed half is constant
                up to one translation, and two constant halves give a true period.
              - Cases (a) and (c) carry over. In case (b), `o | q − 1` is prime to `rp`.
              - Not checked in detail.
            - **Obstacle 3, reformulated** (proved): the class vanishes iff `j ∈ Q · M^{c̄'}`.
              Here `j` is the vector of the component translations of `c̄'^{2q}`, `M` the
              full multiplier group, and `M^{c̄'}` the multipliers constant on each orbit. In
              words: some scaling by `j^{-1}`, up to a constant on each orbit, must be a web
              automorphism. Open.
            - **Obstacle 1 for every aperiodic chord** (on paper, not yet refereed).
              - Replace `N` by `N*`, the rows that are not constant in `s` *as sets*. `G_1`
                sees only kinds, but `c'` acts on the actual slices, so the stronger set can
                be used.
              - *Steps:*
                1. The normalisation at level `r` needs no `N`. `c̄'^{2qp}` is an `r`-cycle
                   on each `r`-block, so the Sylow `r`-subgroup of the kernel that contains
                   it is unique.
                2. Lemma 1 holds for `N*`. Either the row has slices that are not translates
                   of each other, and the covering argument applies. Or the row is
                   `Y_D + σ_D(t)`, and a character argument over `Z_r × Z_r` in
                   characteristic `p` gives `μ = μ'`.
                3. `N*` is invariant under `D ↦ D + β − α`, so `β − α ∈ ⟨N* − N*⟩`.
                4. `N* = ∅` gives the period `(0, 1, 0)` of `A`.
                5. The key step runs unchanged, so `α = β`.
              - The families feared before do not survive. `σ_D` affine in `s` is a
                homomorphism `Z_r → Z_p`, hence 0. Slices `ω^s Y_D` fall under the covering
                argument.
            - **Obstacle 2, posed and mostly proved** (on paper, not yet refereed).
              - *Row lemma:* for a row `D` with a non-trivial slice,
                `A_{c̄'D} = Φ(A_D)` with `Φ ∈ AGL(1, r) × AGL(1, p)`. So the level-`q`
                "kind" of a row is its orbit under that group.
              - *Halves and types:* a half is CT, CN or NC on the row sets `A_{η, w}`.
              - *Proved:*
                - the mixed-half lemma (characters of `Z_q × Z_q`, in characteristic `r` for
                  one coordinate and `p` for the other);
                - two constant halves give the period `(0, 1, 0, 0)`;
                - case (a).
              - *Proved except for one gap:* cases (b) and (c).
                - In (b), `o = ord(m)` divides `q − 1`, which is prime to `r` and `p`.
                - In (c), `μ_0 μ_1 = 1` (Lemma 1' with `N*`) excludes a symmetry of order `q`
                  when `q | r − 1`.
              - **Gap:** `λ = 1` when the `p`-components split along `s`, which happens
                when every relevant row has a single non-trivial `p`-slice. This is the
                analogue of the referee's repair 1 at `2qp`.
            - *Adversarial referee of these two items (on paper).*
              - **Obstacle 1: holds with minor repairs.**
                1. Step 1: `c̄'^{2q}` already fixes each `r`-block and is an `r`-cycle on it.
                   The Sylow subgroup is unique because `r^2 ∤ r!`, and the conjugator in
                   `K_2` keeps `α`, `β` and the level-`q` data.
                2. Step 2 must state that `λ` is constant in `s` across the pair of blocks. It
                   is, because a row in `N*` of constant kind has every slice non-trivial.
                   Without that, dilates `ω^t Y` would not be ruled out.
                3. Step 3 needs a line: the image of a row in `N*` is again non-constant (a
                   frequency argument).
                4. Step 5: re-prove Lemma 2's within-component `s`-shift for rows of
                   translates (`rc = 0` in `Z_p`).
              - **Obstacle 2: well posed, not mostly proved.** Two major gaps:
                1. *The single-slice gap is wider.* When every row has at most one non-trivial
                   slice, the `p`-gauge does not separate. The `p`-coordinate half of the
                   mixed-half lemma fails, and with it "two constant halves give a period".
                   The condition is better stated as `H_p ∩ ({0} × Z_r) = 0`.
                2. *The `r`-multipliers may vary along `w`* when few rows are in `N*`. Then
                   `μ_0 μ_1` need not be 1, and the symmetry in (b) may carry a dilation in
                   `s` that `o δ = 0` does not remove. A possible repair: rows outside `N*`
                   are constant in `s`, so the dilation matters only on rows in `N*`.
                - Case (b)'s order argument and the period from two constant halves are fine
                  where the lemma applies.
            - **Obstacle 2's gaps, attacked** (on paper, not yet refereed).
              - *Reduction:* in case (b) the only edges between the moved set and the rest are
                the edges of the constant non-trivial half, with row `Y`. So `Ψ` may drop the
                `s`-part, the `x`-part, or both, according to the translation symmetries
                `Per(Y)`, which are `0`, `Z_r × 0`, `0 × Z_p` or everything.
              - *Gap B (`r`-multipliers varying along `w`):* closed in every sub-case except
                one.
                - `Y = Z_r × X_Y`: keep the `s`-part of `c'` and drop its `x`-part.
                - `Y = S_0 × Z_p`: drop the `s`-part. A no-`s`-shift lemma gives `θ = 0`
                  when the `p`-multiplier of the iterate is 1, or has order prime to `r`.
                - **Left:** `r | p − 1` with "spiral" rows `X_σ = f^σ(X_0)`, `f` affine of
                  order divisible by `r`. One common spiral is sketched; several are open.
              - *Gap A (single-slice rows):* `H_p ∩ (0 × Z_r) = 0` holds exactly when all the
                non-trivial `p`-slices sit at one position of `s`.
                - The chord is then a generalised wreath product, `A = (B × Z_p) ∪ A'` with
                  `A'` on one layer: the web is `r` copies of `web(A')` plus complete
                  bipartite blocks.
                - Case (b) is closed there when `gcd(r, p − 1) = 1` and the stabilisers' multiplier group is
                  trivial. The general multiplier group is sketched.
                - **Left:** `r | p − 1` with layer multipliers of order `r`, the same spiral
                  phenomenon.
                - Another route, sketched: reduce the wreath product to BCI on `Z_{2qp}` and on `Z_{2qr}`
                  (both covered by the `2qp` result), glued by CRT. It needs the layers to be
                  invariant, which is open.
              - *So the configuration left in obstacle 2 is `r | p − 1`.* The first `n` where it
                can occur is `330 = 2·3·5·11`, not 210 (`5 ∤ 6`).
            - *Adversarial referee of the gap repairs (on paper).* The reduction, the four
              shapes of `Per(Y)`, the Gap A equivalence and the bound 330 hold. Findings:
              1. `Per(Y) = 0` is never treated. It is harmless: such a `Y` is in `N*`, so
                 Lemma 1 fixes `μ` and Gap B does not arise. Say so.
              2. `Y = Z_r × X_Y`: if every slice of the NC half is empty or full, cite the
                 kinds-symmetric repair instead of "`λ = 1`".
              3. **`Y = S_0 × Z_p`:** here `Y ∈ N`, so `μ` is constant on each class and only
                 a shift `θ` remains.
                 - "`oθ` is a period of the kind function" needs `μ^o = 1`. A non-constant
                   kind function on `Z_r` can be invariant under a dilation (`s ↦ −s`). This
                   needs a proof (major until stated).
                 - With constant kinds, the `gcd(r, ord h) = 1` argument is correct, and it
                   shows the spiral needs `r | ord h | p − 1`.
              4. Gap A: write down that `H_p` is generated by the differences of positions,
                 and say why single slices at different positions are fine.
              5. The wreath structure is correct, with `A ∩ V` in place of `A'`.
              6. **The residual is overstated.** Gap A with a general multiplier group `M` is
                 only sketched, and it is not tied to `r | p − 1`.
              7. 330 is the first `n` with `r | p − 1`. `q | r − 1` (obstacle 3) is a
                 separate residual, first at 462.
              8. **The other route:** CRT does not glue by itself. The conjugators from `V`
                 and from `G/U` must agree on `V/U`. The known tool is a lemma of Kovács and
                 Ryabov on decomposable Schur rings (exact statement and page not checked).
                 It is stated for the CI property of Cayley graphs, so it would need a Haar
                 analogue.
            - **Items 3 and 6 for 210** (`q = 3, r = 5, p = 7`; on paper, not yet refereed).
              For `q = 3` only `m = −1` matters, so `o = 2`. `M = N_1 ∪ 𝔅_{η''}` is the
              moved set (`η''` the CN half with row `Y`, `η'` the NC half), and every edge
              between `M` and the rest is a `Y`-edge.
              - *(a) `Y = S_0 × Z_7`.*
                - `μ S_0 + c = S_0`, so `μ` of order 4 forces `S_0` to be a point or its
                  complement.
                - If some NC row is in `N`, there is one `r`-component, so `μ = 1`. Then
                  `θ = 0`, and `Ψ = Δ` on `M` (with `Δ = c'τ^{-1}`), followed by one
                  `s`-translation, works.
                - If no NC row is in `N`, there are two components with multipliers
                  `(μ, μ^{-1})`, which no element of `⟨c', τ⟩` removes. Instead:
                  - `c'^6` shifts `s` by `j_0` and `μ j_0` on the two components, with
                    `x`-multiplier 1. So a NC row is shifted by `(μ − 1) j_0 ≠ 0` when
                    `μ ≠ 1`.
                  - The `x`-shift is then affine in the `s`-difference, hence constant
                    (`Hom(Z_5, Z_7) = 0`). `5e = 0` gives `e = 0`, so the NC rows are
                    constant in `s`.
                  - Then `Ψ` (the `y`- and `x`-parts of `Δ` on `M`, `s` unchanged) is an
                    automorphism.
                  - If `μ = 1`, `Δ^2` gives either `θ = 0` or rows constant in `s`. Its
                    `x`-multiplier has order dividing 6, prime to 5, so no spiral closes.
                - Uses: `r` prime to `2q`, and `r ∤ p − 1`. A kind function invariant under
                  `s ↦ −s` never needs to be excluded.
              - *(b) Gap A: the non-trivial slices only on the layer `s = 0`.*
                - If `Y ∩ V` is trivial, `Y = S_0 × Z_7` and (a) applies. In the two-component
                  case `A` would have an `x`-period.
                - If `Y ∩ V` is non-trivial and some NC row meets `V` non-trivially, then
                  there is one `r`-component, `μ = 1`, and `c'` permutes the five layers
                  cyclically.
                  - Lemma 1' at `p` gives multiplier 1 for `c'^5` on a layer. So
                    `Δ_5 = c'^5 τ^{-5}` fixes `s` and every class, with `y`-multiplier `−1`
                    and `x`-multiplier 1.
                  - The `Y ∩ V`-edges make the `x`-shifts constant on each side, and `Δ_5^2`
                    forces them equal.
                  - `Ψ` = the `d`-part of `Δ_5` on `M`, identity elsewhere: an automorphism
                    with `y`-multiplier `−1` on `M`, which kills the class.
                  - No multiplier group `M` is needed.
                - If every NC row meets `V` trivially, the `d`-part of `Δ_5` or of `Δ` is
                  enough.
              - *Case (b) of obstacle 2 for 210 closes on paper.* The same arguments work
                when `q = 3` and `r ∤ p − 1`; the reliance on `q = 3` is the referee's
                finding 10 below.
              - Still to check: a second referee, especially of "the `x`-shift depends only
                on the `s`-difference, hence constant". Also that `Ψ` normalises `P*`
                (sketched, in the form accepted at `2qp`).
            - *Adversarial referee of these items for 210 (on paper):* (a) and (b) hold with
              minor repairs. Findings:
              1. **Scope (major).** The item treats only case (b) of obstacle 2. Under Gap A,
                 the `p`-half of the mixed-half lemma and "two constant halves give a period"
                 must be revisited. For `q = 3` they probably close layer by layer (a
                 homomorphism `Z_3 → Z_7` is 0), but that line is not written. So "obstacle 2
                 closed for 210" does not stand yet.
              2. Checked: `j_0 ≠ 0`; the `x`-shift step (`5·const = 0` in `Z_7`); `Ψ` is an
                 automorphism. The order-4 remark is unused; `μ = −1` is covered by the
                 two-component argument.
              3. The `p`-components in (a) may split along `y`. The conclusion holds because,
                 outside Gap A, `H_p ⊇ 0 × Z_5`. (a) must also say why Gap A cannot occur in
                 its two-component case.
              4. The one-component case of (a) needs the shifts of `Δ` to be one constant on
                 `M`. Two reflections of the NC half give it.
              5. Rows in `N* \ N` force `μ = ±1`; no harm, but say so.
              6. `μ = 1` with two components: `|AGL(1, p)| = p(p − 1)` is prime to `r` exactly
                 when `r ∤ p − 1`. Write the iteration out.
              7. Main sub-case of (b): the `x`-shifts are constant only within each layer,
                 which is all `Ψ` needs. The `B × Z_7` edges are safe.
              8. Last sub-case of (b): `Δ_5` fails there, since `c'^5` need not fix `s`. Use
                 the `d`-part of `Δ`, in two cases.
              9. `Ψ` normalises `P*`, and the class computation is right for `q = 3`.
              10. **"Whenever `r ∤ p − 1`" overclaims.** It should read "`q = 3` and
                  `r ∤ p − 1`", since `m = −1` and exponent 2 are used throughout.
            - **Referee finding 1: the mixed-half lemma under Gap A** (on paper, not yet
              refereed).
              - *Setting:* the row sets are `A_{η, w} = ({0} × X_w) ∪ (S'_w × Z_7)`. Under
                Gap A a pair of `p`-fibres is non-trivial only at equal `s`, and its graph is
                `x' − x ∈ X_w`.
              - *(1) A mixed half is constant as sets.*
                - Images of non-trivial pairs are non-trivial, so every `X_u` is non-trivial,
                  with `X_{π_y(w)} = λ_F X_w + const`.
                - Within one layer the notes of one class and the blocks of the other form a
                  single complete piece, so `λ` does not depend on `y`. This is where the
                  `p`-gauge problem goes away: no component spanning several layers is
                  needed.
                - Then `X_u = Y + τ(u)`. A character argument over `Z_3 × Z_3` with values in
                  `F_7` (off-axis frequencies, `M ≠ M'`) gives `τ = 0`.
                - `S'_w` is constant, because the layer maps agree on notes and blocks within
                  each non-trivial pair.
                - If every `X_w` is trivial, the same argument runs on `Z_5`. That assumes
                  `c'` is affine in `s` on each `rp`-fibre, as obstacle 1 step 1 gives.
              - *(2) Two constant halves give the period `(0, 1, 0, 0)`.*
              - It uses Gap A, `M ≠ M'` and `q ≠ p, r`. It does not use `q = 3` or
                `r ∤ p − 1`, so it looks like the general Gap A version.
              - It assumes `c'` is affine on each `p`-fibre (the draft's conjugation in `K`).
            - *Referee of the Gap A mixed-half lemma (on paper):* it holds, with minor
              repairs. The six points were checked.
              - Write the functional equation with the constant from `λY = Y + c_λ`. The
                conclusion is "`τ` constant", not "`τ = 0`".
              - For general `q`, use a field with `q`-th roots of unity. The `Z_5` sub-case
                needs `F_25`, since `F_5` has no cube roots of unity.
              - Write out the lines for "`S'_w` constant" (one layer bijection `σ`) and for the
                period `(0, 1, 0, 0)`.
              - State the order of the normalisations: in `K_2` first (affine in `s`), then in
                `K_1` (affine in `x`).
              - **Scope (major):** for `q = 3` a mixed half closes by this lemma. But case
                (c), with both halves NC and `m = −1`, uses one `λ` across the half, which is
                the `p`-gauge problem under Gap A. It is not yet rewritten under Gap A. It
                probably closes inside one complete layer piece, the same way.
            - **Case (c) of obstacle 2 under Gap A, for 210** (on paper, not yet refereed).
              One power `g = c'^{10}` does the work of the two reflections and of
              `λ_0 λ_1 = 1`.
              0. `c'^2` shifts the rows of one half `κ` by `u' − u ≠ 0`, the "one of `δb ± δa`
                 is non-zero" step. So `g` shifts `w` by a generator of `Z_3`.
              1. `g` keeps kinds, so the set of rows with a non-trivial `p`-slice is `∅` or all
                 of `Z_3`. The mixed sub-cases cannot occur.
              2. *All `X_w` non-trivial.* Work in one layer piece (`K_{3,3}` of non-trivial
                 pairs).
                 - The `x`-multiplier is one `λ` per piece, and the layer maps agree.
                 - The layer map of `c'^2` is a non-zero translation, so `g` fixes every
                   layer.
                 - `c'^{30}` translates each `p`-fibre by a constant `e` on the piece, and `g`
                   commutes with it, so `g` has `x`-multiplier 1. This is the twist lemma's
                   step 2 in local form.
                 - Then `X_{w+v} = X_w + C`, where `C` is constant because
                   `Hom(Z_3, Z_7) = 0`, and `3C = 0`. The layer rows are kept since `g` fixes
                   the layers.
                 - So the half is constant: a contradiction.
              3. *All `X_w` trivial.* Either every row is empty or full and the kinds are
                 constant, or the same argument runs one level up, with `c'^{42}` on the
                 `rp`-fibres and `Hom(Z_3, Z_5) = 0`.
              - It uses only `q` odd prime, `m = −1`, `r` invertible mod `q`, and
                `Hom(Z_q, Z_p) = Hom(Z_q, Z_r) = 0`, so it looks general.
            - *Adversarial referee of case (c) under Gap A:* holds, with minor repairs.
              1. "`σ` is a translation" needs only that `σ` is fixed-point-free. An affine
                 map with multiplier `≠ 1` has a fixed point, which `σ^q` would share. So no
                 condition such as `μ^q ≠ 1` is needed, and it survives `q | r − 1`.
              2. Write the cocycle step: the shift does not depend on `y`, and
                 `C − C(0) ∈ Hom(Z_3, Z_7) = 0`.
              3. "`c'^{42}` does not fix layers": `c'^k` fixes a layer iff `30 | k`.
              4. Step 3 must be written out: kind invariance at level `r`, connectedness,
                 the commuting argument, and the empty/full branch.
              5. Regularity gives `u ≠ 0` directly.
              6. The claim is general *under Gap A*. It needs only `q, r, p` distinct, that
                 `c̄'^{2q}` fixes the classes, and the two normalisations.
            - **Obstacle 3 for 210** (on paper, not yet refereed).
              - *Setup:* `H = ⟨N* − N*⟩`, with `c = [Z_6 : H]` components. `j` is one value per
                component, and `μ_Γ = j_{Γ+1} / j_Γ`.
                - `Q ≤ (Z_4)^c` is a 2-group, so `H^1(⟨c̄'^2⟩, Q) = 0`. Only a `Z_2`-class
                  carried by `c'^3` has to be killed.
                - Rows outside `N*` are constant in `s`, so edges between components do not
                  depend on `s`.
              - *Tool:* for a row `X ∈ N*`, its symmetries in `AGL(1, 5) × AGL(1, 7)` have no
                `s`-translation part, since `5 ∤ 42`. A dilation symmetry carries no
                `x`-shift (`o | 4`, prime to 7). So a pure dilation on one component,
                identity elsewhere, is an automorphism.
              - *Cases by `c`:*
                - `c = 1`: `μ = 1`.
                - `c = 3`: `c'^3` fixes each component with multiplier 1, so the class is 0.
                - `c = 2`: `Ψ` is `Δ`, or the `(d, s)`-part of `Δ`, on one component, and
                  identity on the other. This splits by which rows have non-trivial slices.
                  One sub-case (`H_t = {0, 3}`) uses a new step: a product of the pairs
                  `(μ_d, λ_d)` along row `D` gives a pure dilation symmetry.
                - `c = 6`: untwist by `τ^d c'^{-d}` on each component. Otherwise, depending
                  on the subgroup generated by the rows that tie the `x`-coordinate:
                  - `λ = 1`;
                  - or `c'^3` is applied on half the components;
                  - or `Q` is induced.
              - *Uses:* `5 ∤ |AGL(1, 7)|`, `ord(μ) | 4` prime to 7, and `3 ∤ 4`.
              - *To check:*
                - that each `Ψ` lies in the group where `Q` is computed;
                - "`g` constant on classes" in one sub-case;
                - a referee of the new step in `c = 2`.
            - *Adversarial referee of obstacle 3 for 210 (on paper):* a sound outline, not
              yet a proof.
              1. The setup holds, read correctly.
                 - `j` is constant on components, and `μ_Γ = j_{Γ+1}/j_Γ`.
                 - The acting group is `⟨c̄'⟩/⟨c̄'^6⟩ ≅ Z_6`, because `c̄'^6 ∈ P*`.
                 - Restriction to `⟨c̄'^3⟩` is injective on `H^1`, since the index 3 is prime
                   to `|Q|`. Say it that way, rather than as `H^1(⟨c̄'^2⟩, Q)` "removing" the
                   rest.
              2. `c = 1` and `c = 3` hold.
              3. `c = 2`: the class dies iff some element of `Q` has ratio `μ`. `Δ` on both
                 components gives only the ratio `μ^{-2}`, so a map on one component is
                 essential. The multiplier-product step has the right indices, and it is a
                 symmetry of row `D`.
              4. **Major:** that step assumes `t` does not depend on `s`. Under Gap A, with
                 `H_p = {(0,0), (3,0)}`, the product `t_{(3, s_3)} / t_{(0, s)}` need not be 1.
                 Treat Gap A separately there.
              5. The "Tool" is too strong. A pure dilation on one component is an automorphism
                 only if:
                 - its `x`-multiplier is 1;
                 - it is a symmetry of every `N*`-row in the component;
                 - its centres are consistent around the component's cycles.
                 These come for free when `Ψ` is a part of `Δ` or `Δ_3`.
              6. **Major:** the `c = 2` sub-cases are not written out, nor `H_t` other than
                 `{0, 3}`.
              7. **Major:** `c = 6` is only a sketch.
                 - Rows between components that depend on `x` make the untwisting maps
                   clash.
                 - Suggested route: let `S ≤ Z_4` be the `μ` with `(μ, 1)` a symmetry of
                   `A_{D_0}`. Then `S^6 ≤ Q` is induced, and one asks whether the `μ_d` can be
                   brought into `S` modulo `M^{c̄'}`.
              8. Every `Ψ` built here normalises `P*` and lies in the right group.
            - **Obstacle 3 for 210, written out** (on paper, not yet refereed).
              - *Conventions:* `Δ_k = c'^k T^{-k}` fixes every class. The class vanishes iff
                some class-fixing `Ψ ∈ L` has `s`-multipliers `ν·j^{-1}`. For `c = 2` this means
                some element of `Q` has ratio `μ^{±1}`.
              - *(F1):* if a row `D ∉ N*` has a non-trivial slice, then a class-fixing
                automorphism with `x`-multiplier 1 has `x`-shifts that do not depend on `s`.
              - *(F2):* a symmetry `(a_s, ξ ↦ ξ + f)` of a row in `N*` with a non-trivial slice
                has `f = 0`, and `a_s` is not a non-zero translation.
              - *`c = 2`:* the rows of `N*` have one parity, and rows of the other parity join
                the two components. Let `B` be the joining rows with a non-trivial slice.
                - (i) `B = ∅`: `Ψ = Δ` on one component. Gap A forces this sub-case, so the
                  multiplier-product step (finding 4) is never needed.
                - (ii) `B ≠ ∅`, with only trivial slices inside the components: the
                  `(d, s)`-part of `Δ`.
                - (iii) Otherwise: `c'^3` fixes each `p`-component, so `Δ_3` has
                  `x`-multiplier 1. With (F1) and (F2), the `(d, s)`-part of `Δ_3` on one
                  component works. The three conditions of finding 5 hold.
              - *`c = 6`:* untwist by `Φ_0 = T^u c'^{-u}` on `Γ_u`.
                - `B = ∅`, or `D_0` with only trivial slices: `Φ_0`, or its `(d, s)`-part.
                - Otherwise the rows between components that depend on `x` are corrected.
                  The mismatch is the `x`-shift of `θ_{a,b} = c'^a T^{b−a} c'^{-b}`, which is
                  one constant per `p`-component. The cocycle `θ_{a,b} θ_{b,c} = θ_{a,c}`
                  makes it a coboundary `τ_b − τ_a`. Then a uniform `x`-translation on each
                  component fixes it.
                - The referee's `S`-route is not needed. On its own it stops when some
                  symmetry of `A_{D_0}` has a non-square `x`-multiplier.
              - *To check:*
                - a referee;
                - "WLOG `α = 1`" (sketched);
                - (F2) and the cocycle identity, on a 210 chord with `c = 6`, `B ≠ ∅` and a
                  non-square `λ`.
            - *Adversarial referee of obstacle 3 as written out:* holds, with repairs.
              1. **The `c = 6` correction formula is wrong as written (moderate).** With
                 `tr_{z_u} ∘ Φ_0` the condition is `λ_a^{-1}(z_b − z_a) + ε_{a,b} = 0`. Here
                 `λ_a` is the `x`-multiplier of `T^a c'^{-a}`, so `z_u = τ_u` fails in
                 general.
                 - Fix: pre-compose, `Φ_0 ∘ tr_{−τ_u}`, which works because `θ` has
                   multiplier 1 and commutes with translations. Or take `z_u = −λ_u τ_u`.
                 - The translation acts on notes and blocks of `Γ_u` alike.
              2. The coboundary is taken in each `p`-component, with `τ_u = ε_{u_0, u}`.
              3. "`θ` has `x`-multiplier 1" uses the twist lemma's step 2. That needs `c'` and
                 `T` to permute the `p`-components alike, which holds because
                 `H_p ⊇ 0 × Z_5` when `B ≠ ∅`.
              4. F1 gives more than stated: the shifts are constant and equal across a
                 `B`-row pair. Add that `B` reaches every `r`-block.
              5. F2 holds; say that it needs `f` independent of `s`, which F1 gives.
              6. `c = 2` holds in all three sub-cases. (i) does not need Gap A.
              7. "WLOG `α = 1`": `α ∈ {1, 5}`. Use `Δ_k = c'^k T^{-kα}`, or relabel by
                 `x ↦ −x`.
              8. Each `Ψ` lies in the right group, and the case split for `c = 6` is
                 exhaustive.
            - **So for 210 every piece has now been read by an adversarial referee**, all on
              paper, each holding with repairs:
              - obstacle 1;
              - obstacle 2 (mixed halves, cases (a) to (c), Gap A);
              - obstacle 3.
              If they hold, **BCI holds for chords on 210**, given the cited theorems and the
              iterated DMMS step. The new steps have not been tested by computer.
            - **Still open:** three odd primes, which needs:
              - for 210: the repairs written into the text, and tests of the new steps (the
                census on 210 is done, see `bci-210-proof.md`);
              - in obstacle 2 in general: the Gap A versions of the mixed-half lemma and of "two constant
                halves give a period" (finding 1), `q > 3`, and the spiral case `r | p − 1`
                (first possible at 330);
              - obstacle 3, the middle-level multipliers.
              Also open: `n = 4m`, and Lean.
            - **Three odd primes: what the `2qp` chain used** (referee's list).
              - *The p-part step:* `t̄_{q'}` becomes an `r`-cycle on `r` blocks per side, and
                one gets one translation per `t̄`-orbit of components. The twist lemma must be
                stated for several values.
              - *The class step:* `H^1` of `Z_ℓ` for each orbit of components of length `ℓ`.
                The non-induced `Q` on an orbit is the open case.
              - *Regularity on fixed components:* goes through with `c̄'^ℓ`.
              - *The `q = 3` shortcuts* (`P*` normal) do not hold for larger `q`. Uniqueness of
                the Sylow subgroup through `c̄'_q` is still needed.
              - *DMMS step 4:* it must be iterated level by level, since the quotients are
                `D_{4m'}` with `m'` composite.
              - *The twist lemma:* `gcd(r', |H|) = 1` still holds, since `n` is squarefree.
            - **The chain for `n = 2qp`** (read end to end by the same referee). Each link
              holds except the open step.
              1. Periodic chords reduce to aperiodic ones on divisors (section "Periodic
                 chords"). This uses Kovács–Somlai for odd divisors and this chain for `2q`
                 and `2p`.
              2. `R_1 = ⟨T, d⟩` and `R_2 = ⟨C', σ⟩` are regular `D_{4m}` with common sides
                 (Babai).
              3. The DMMS first step gives `g` with `B_p` a block system of `⟨R_1, R_2^g⟩`,
                 so `C'^g ≤ L`.
              4. In `L̂/K̂`, the images are regular `D_{4q}` (`R ∩ K̂ = R_p`). DMMS again
                 makes the `q`-blocks common, and then `c̄' = t̄ k̄` with `k̄` in the kernel.
              5. Inside `L/K` at level `q`: faithfulness, the unique Sylow `P*`, the
                 normaliser, the class step (**open in the swapped non-induced case**), and
                 Schur–Zassenhaus. This leaves translations `(1, a)` on note fibres and
                 `(1, b)` on block fibres.
              6. Lift the conjugator to `L`. The twist lemma gives `a = b`.
              7. Take a power, then apply the fibre lemma in `L` with the non-affine
                 reduction. Fix a side swap with `d`.
              - Cited: DMMS (Theorem 5.4 and its lemmas), Muzychuk 1999 Theorems 1.8 and 4.9
                with Lemma 4.8 (CFSG), Schur–Zassenhaus (PaperLib's Hall conjugacy,
                AI-written and agent-reviewed), Shapiro's lemma, Babai's lemma, and
                Kovács–Somlai. Also used: the normaliser of a `p`-cycle in `Sym(p)` is
                `AGL(1, p)`.
            - Not yet attempted: the case of three odd primes, and coloured webs as a proxy
              for a second level.
        - For more primes, both are needed at every odd level. Nothing has been tested with
          three or more odd primes.
    - *A possible alternative class.* Muzychuk 1999 works with `≼`-minimal groups rather than
      2-closures. His Proposition 4.1 (p. 597) says that the action of a `≼`-minimal group on
      an invariant block system is again `≼`-minimal. That would give the passage to quotients
      for free, but it concerns one regular cyclic orbit, and how to adapt it to two sides is
      open.
- ~~condition (i)~~: removed by the Sylow reduction above (refereed, with repairs).
- ~~periodic chords~~: they reduce to aperiodic chords on a divisor (section "Periodic chords").

The Dobson–Morris route (Theorem 8.4, above) would give the conjugacy directly, but it is not
used here, since we could not verify the steps listed there. Its switching steps play the role
that (ii) plays here.

   So the D_{4m} route reduces BCI for `n = 2m` to Dobson–Morris Theorem 8.4 for webs, which is
   **not proved**. The adaptation of DMMS Theorem 5.4 (the imprimitivity sequence ending at the
   sides) is not affected.
2. **"The 5/2-closure lies in the 2-closure"** (Dobson–Morris p. 3) — **now proved here.** The
   source is T. Dobson, "Towards inductive proofs in algebraic combinatorics", arXiv:2305.11689
   v1: Theorem 3.6, p. 9, and the remarks on p. 6 and after Example 3.7, p. 10. The definitions
   there (Definitions 1.5, 1.8, 1.10, 1.12 and 1.14, pp. 3–5) match Dobson–Morris Definitions
   2.1–2.3. A direct proof, using only those definitions:

   *Claim: every transitive 2-closed group `G` is 5/2-closed.* Take `H ≤ G` transitive, a normal
   block system `B` of `H`, a block `E` of its fixer system, and `g ∈ G` that fixes each block of
   `B` inside `E`. As `G` is 2-closed, it is enough that for every pair `(x, y)` some element of
   `G` agrees with `g|_E` on `x` and `y`.
   - Both points in `E`: `g` itself. Both outside: the identity.
   - `x ∈ E` in a block `B_x`, and `y ∉ E` in a block `B_y`. The two blocks are not equivalent,
     so `W' = WStab_H(B_y)` and `W = WStab_H(B_x)` differ.
     - Suppose `W'` were trivial on `B_x`. It fixes `B_x` pointwise and is trivial or
       transitive on every block. `W` is generated by all such subgroups (Lemma 1.7, p. 4, where
       "largest" is the subgroup they generate, so it is unique), so `W' ≤ W`.
     - `H` is transitive, so it moves `B_x` to `B_y`. Then `W` and `W'` are conjugate (Lemma 1.9,
       p. 4), so they have the same order and are equal, a contradiction.
     - So `W'` is transitive on `B_x`. Some `h ∈ W' ≤ G` has `h(x) = g(x)` (which lies in
       `B_x`) and `h(y) = y`.

   Hence `G` contains `H^{(5/2)}` for every `H ≤ G`. It applies to the full web group `Â`, sides
   swaps included, which is transitive and 2-closed. The closure must be taken in `Â`, before
   passing to the side-preserving subgroup.

   *Dobson–Morris Theorem 2.5 (same blocks)* cites "[3], Theorem 2.4", which is not in the arXiv
   version. It follows from the claim. Take a block system of `G`: the permutations that keep it
   form a transitive 2-closed group (the automorphisms of an equivalence relation) containing
   `G`, so it contains `G^{(5/2)}`. The converse holds because `G ≤ G^{(5/2)}`.

**If Dobson–Morris Theorem 8.4 holds for webs** (with the sides as `B_n`; dependency 1 above lists
the steps we could not verify), then BCI
holds for every `n = 2m` with `m` odd and squarefree. Together with Kovács–Somlai, that is every
squarefree `n`. This is a strong claim resting on two papers' proofs, at steps we could not all
verify, so nothing else should be built on it until they are settled. It agrees with
every computation so far.

**Test of the first step** (`scripts/bci_dmms_step.js`). Take every regular dihedral
`R_2 = ⟨C, σ⟩` in `Aut(web)`. Is there a `g ∈ ⟨R_1, R_2⟩` such that the orbits of the subgroup of
order `p` of `T` form a block system of `⟨R_1, R_2^g⟩`?
- 30 (`p = 5`): yes, for every `R_2` (8 to 800 of them per web) in 39 webs. 21 webs had groups
  above `10^5` elements and were skipped.

So the two-fibre induction removes break points 1 and 3, and replaces break point 2 by three
precise lemmas (the last three items). For chords, the composite case is the rank-2 factor case
met before (the Sylow-fibre step).

## Next

What is proved on paper: Z6 is DCI and BCI; case B with `H = 0`; the one-map coloured `q p`
statement (sketch); kinds W and T make the group larger than affine; kind W gives the big fibre
kernel and puts the split classes in one coset. What is open, in one place: **the conjugation
step** (the two-sided form of Muzychuk's Theorem 3.2), which appears as the four-map → one-map
gap of case B, as the lifting lemma of case A, and as the transfer of kind W or T from `A` to a
`B` with the same web.

1. Prove or refute the hard half of the reduction lemma (`G` larger than affine ⇒ kind W or T)
   by following Muzychuk's Section 3 with two fibres (notes and blocks).
2. The conjugation step for kind W with `L` of prime order `r`: an `r`-group argument inside
   `G(B)`, as Babai's step does for `L = P`.
3. Kind T: the coloured statement on `ZMod e` and the uniqueness of `R` (finite checks).
4. In Lean (`Chords/BCITwoQP.lean`): the easy half (`exists_nonaffine_of_isWreath`,
   `keepsWeb_prodMap_of_isTensor`, `not_affine_of_crt`), the coset structure from kind W
   (`mem_of_isSplit`), Z6 DCI (`z6_dci`, `dci_six`), and the open statement as a definition
   (`WebConjugacy`, `squarefreeWebConjugacyConjecture`), not proved.

