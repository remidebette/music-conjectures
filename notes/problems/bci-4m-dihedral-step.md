# The dihedral step for `N = 4d`, and for every `N`, from a step on one cycle

The hypothesis (H1) of [`bci-4m.md`](bci-4m.md), section 2.1: `DihedralStep (4d)`, `d > 1` odd and
squarefree (`MusicConjectures/Chords/BCIBlockChain.lean`). It is used for the chain of the note clock
with `4m` notes at `N = 4 p_1 ⋯ p_l`, with `ℓ = p_l`; `N = 4p` and `N = 12` are among them.

**Status.**
- **Reduction for every `N`** [proved here, section 2]. `DihedralStep N` follows from the *cyclic step*
  `(M_N)`, a statement about two regular cyclic groups of degree `N` in one permutation group. The proof
  takes one side at a time: first side 0 in the side-keeping group, then side 1 in the stabiliser of the
  partition found on side 0. It does not use the reflections, the dihedral structure, or that `N` is
  squarefree.
- **`N < ℓ²`** [proved here, section 1]: then `(M_N)` and `DihedralStep N` hold by Sylow's theorem alone.
  This covers **`N = 4p` for every prime `p ≥ 5`**, and every `N = 4 p_1 ⋯ p_l` with `4 p_1 ⋯ p_{l−1} < p_l`
  (156 = 4·3·13, 460 = 4·5·23, …).
- **`N = 12`** [proved here, given Jones's list of primitive groups with a regular cyclic subgroup;
  section 3]: `(M_12)` holds, hence the full `DihedralStep 12`, not only a form for webs. Two finite
  checks are part of the proof: all 1728 regular cyclic subgroups of `S_4 ≀ S_3`, and the conjugacy
  class of the cyclic subgroups of order 12 in `PGL(2, 11)`.
- **`(M_n)` reduced to two atomic cases** [proved here, section 4]: primitive groups, and groups whose
  only block system has `ℓ` blocks of size `n/ℓ > ℓ`. The second is **open** for 60, 84, 132, 140, …
  (section 5). Muzychuk 1999 is quoted in the notes as giving `(M_n)` for every `n` (section 2.3); if that
  reading holds, `DihedralStep N` holds for every `N`, with no use of DMMS.
- **The adaptation of the proof of DMMS** (section 6), done case by case as for Lemma 4.1. The
  reduction of section 2 makes it unnecessary; the table records which cases would go through as they
  stand.

Nothing here is in Lean. Section 7 proposes the Lean statements.

## 0. Notation

`X` is a finite set, `R = ⟨r, s⟩` and `R' = ⟨r', s'⟩` are regular dihedral groups of order `2N` on `X`
(`IsRegularDihedral N`), and `⟨r⟩`, `⟨r'⟩` have the same two orbits `X_0`, `X_1`, the *sides*, of `N`
points each. `G = ⟨R, R'⟩`, and `G_0` is its subgroup keeping each side; it holds `r` and `r'`. `ℓ` is the
largest prime of `N`. For a cyclic group `C` of order `n` and `k | n`, `C_k` is its subgroup of order `k`,
and `Orb(U)` is the partition into the orbits of `U`.

A group is *regular cyclic of degree `n`* when it is cyclic of order `n` and regular on `n` points.
Standard facts used throughout:
- (F1) A block system of a regular cyclic group `C` of degree `n` with blocks of size `k` is `Orb(C_k)`,
  the only one with that block size. (The block of a point `x` is `C_B x`, `C_B` its setwise stabiliser,
  of order `k`; `C` has one subgroup of order `k`.) A block system of a group `H ≥ C` is one of `C`.
- (F2) If `𝒬` is a block system of `H` with blocks `Orb(C_k)`, then `H` acts on `𝒬`, and `C` acts there as
  a regular cyclic group of degree `n/k`, whose subgroup of order `j` has orbits `Orb(C_{jk})/𝒬`.

**The cyclic step `(M_n)`.** *Let `H` be a permutation group on `n` points containing regular cyclic
subgroups `C` and `C'`, and `ℓ` the largest prime of `n`. Then some `h ∈ H` makes
`Orb(h C'_ℓ h⁻¹) = Orb(C_ℓ)`.*

If it holds for `⟨C, C'⟩` it holds for every `H` containing both, so it is enough to take `H = ⟨C, C'⟩`.
That is what the scripts do.

## 1. The Sylow lemma

**Lemma A** [proved here]. *Let `H` act on a finite set, `𝒬` a partition into parts of size less than `ℓ²`
(`ℓ` prime), and `U`, `U'` subgroups of `H` of order `ℓ`, each semiregular (all orbits of size `ℓ`) and each
keeping every part of `𝒬`. Then some `k ∈ H` keeping every part of `𝒬` makes `Orb(k U' k⁻¹) = Orb(U)`.*

*Proof.* Let `K ≤ H` be the subgroup keeping every part; `U, U' ≤ K`. Let `P` be a Sylow `ℓ`-subgroup of `K`
containing `U`. An orbit of `P` lies in a part, so has size `ℓ^j < ℓ²`; it is a union of `U`-orbits, of
size `ℓ`, so it is one `U`-orbit: `Orb(P) = Orb(U)`. By Sylow, `k U' k⁻¹ ≤ P` for some `k ∈ K`. Its orbits
have size `ℓ` and lie in orbits of `P` of size `ℓ`, so they are those orbits. ∎

**Corollary A1** [proved here]. *If `n < ℓ²`, `(M_n)` holds* (one part, `U = C_ℓ`, `U' = C'_ℓ`). *If
`N < ℓ²`, `DihedralStep N` holds* (`H = G_0`, the parts are the sides, `U = ⟨r^{N/ℓ}⟩`, `U' = ⟨r'^{N/ℓ}⟩`;
`k ∈ G_0 ≤ G`).

`N < ℓ²` means `N/ℓ < ℓ`. It holds for `N = 2p`, `pq` (`q < p`), **`4p` with `p ≥ 5`**, `12p` with `p ≥ 13`,
and, in the chain of a note clock with `n = 4 p_1 ⋯ p_k` notes, at every level `N = 4 p_1 ⋯ p_l` with
`4 p_1 ⋯ p_{l−1} < p_l`. It fails for 12, 60, 84, 132, 140, 220.

*Consequence for the `4m` note.* When `4 p_1 ⋯ p_{l−1} < p_l` for every `l ≥ 2`, every dihedral step that
[`bci-4m.md`](bci-4m.md) uses holds: (H1) at `l ≥ 2` by A1, at `l = 1` by A1 (`p_1 ≥ 5`) or by section 3
(`p_1 = 3`), and the squarefree steps for the divisors `d` of `2m` (each `d` is below the square of its
largest prime under that condition). Examples: 156, 204 = 4·3·17, 460, 4·3·13·157. The rest of that note
is still needed; this removes (H1) for those `n`.

## 2. From one cycle to two sides

**Theorem B** [proved here]. *For every `N ≥ 1`, `(M_N)` implies `DihedralStep N`. The conjugating
element can be taken in `⟨r, r'⟩`.*

*Proof.* Let `H_0 = ⟨r, r'⟩`; it keeps each side. Write `u = r^{N/ℓ}`, `u' = r'^{N/ℓ}`.
1. *Side 0.* `H_0` acts on `X_0`, and its image holds `r|_{X_0}` and `r'|_{X_0}`, regular cyclic of degree
   `N` (`r` is free and transitive on its orbit). `(M_N)` gives `h_0 ∈ H_0` with
   `Orb_{X_0}(h_0 u' h_0⁻¹) = Orb_{X_0}(u) =: 𝒫_0`. Put `r'' = h_0 r' h_0⁻¹ ∈ H_0`.
2. *Side 1.* Let `H_1 ≤ H_0` be the stabiliser of the partition `𝒫_0` of `X_0`. It holds `r` (which
   commutes with `u`) and `r''` (which commutes with `h_0 u' h_0⁻¹`, whose orbits on `X_0` are `𝒫_0`).
   `(M_N)` for the image of `H_1` on `X_1` gives `h_1 ∈ H_1` with
   `Orb_{X_1}(h_1 r''^{N/ℓ} h_1⁻¹) = Orb_{X_1}(u)`.
3. *Both sides.* Let `g = h_1 h_0`. On `X_1` the orbits of `g u' g⁻¹ = h_1 r''^{N/ℓ} h_1⁻¹` are those of `u`,
   by step 2. On `X_0` they are `h_1(𝒫_0) = 𝒫_0`, the orbits of `u`, as `h_1` keeps `X_0` and `𝒫_0`.
   The subgroup of order `ℓ` of `⟨g r' g⁻¹⟩` is generated by `(g r' g⁻¹)^{N/ℓ} = g u' g⁻¹`, so the
   conclusion of `DihedralStep N` holds, with `g ∈ ⟨r, r'⟩ ≤ ⟨r, s, r', s'⟩`. ∎

The second search is done inside the stabiliser of what the first one found. This is how the
observation in the notes that the two sides may need different conjugations is met: Muzychuk's
statement is used on each side separately.

**2.1 What it changes.** Theorem B uses neither `s`, `s'`, nor squarefree `N`. So, given `(M_N)`:
- `DihedralStep N` for `N` odd and squarefree follows without DMMS Theorem 5.4;
- Lemma 4.1 of [`bci-210-proof.md`](bci-210-proof.md) (`N = 2m`) follows without its case analysis.
  Its crossing case already uses `(M_{2m})`, with the same citation;
- (H1), `DihedralStep (4d)`, follows from `(M_{4d})`.

The BCI theorems of the notes would then rest on Muzychuk 1999 alone for this step, and no longer on
DMMS Theorem 5.4 with Proposition 3.5 and the adaptation to `D_{4m}`.

**2.2 The crossing case of the DMMS route, as a check.** If `G` has a block system with blocks of size 2
meeting both sides, the bijection `φ : X_0 → X_1` it defines is `G_0`-equivariant, and one use of
`(M_N)` on `X_0` gives the conclusion on both sides (`Orb_{X_1}(·) = φ(Orb_{X_0}(·))`). Theorem B is the
general form: the stabiliser of `𝒫_0` replaces the equivariance.

**2.3 The source of `(M_n)`.** M. Muzychuk, "On the isomorphism problem for cyclic combinatorial
objects", Discrete Math. 197/198 (1999), 589–606: Lemma 4.8 (p. 602) and Theorem 4.9 (p. 603). As the
notes quote them, they hold for regular cyclic groups of every order. After passing to a minimal
subgroup, there is a chain of block systems with prime steps, non-increasing from the bottom up. So the
bottom step has the largest prime `ℓ`. The form used, here and in the crossing case of Lemma 4.1:

> *(Mu) For `H` containing a regular cyclic group of degree `n`, there is `M ≤ H` such that every regular
> cyclic subgroup of `H` is conjugate in `H` to a subgroup of `M`, and `M` has a block system with blocks
> of size `ℓ`.*

(Mu) gives `(M_n)`: `a C a⁻¹, b C' b⁻¹ ≤ M` with `a, b ∈ H`; by (F1) the block system of size `ℓ` of `M` is
`Orb(a C_ℓ a⁻¹) = Orb(b C'_ℓ b⁻¹)`; conjugate by `a⁻¹`, with `h = a⁻¹ b`. The proofs of Muzychuk's results
use the classification of finite simple groups. Whether (Mu) is what they state for an arbitrary `H`,
not only for 2-closed ones, is the first point to look up (section 8).

## 3. `N = 12`

**Theorem C** [proved here, given Jones's theorem and two computations]. *`(M_12)` holds; hence
`DihedralStep 12`.*

*Proof.* Take `H = ⟨C, C'⟩` on 12 points, `C = ⟨c⟩`, `ℓ = 3`. Its block systems are `Orb(C_k)` with
`k ∈ {2, 3, 4, 6}` (F1), and each is also `Orb(C'_k)`.
- *`H` primitive.* By G. A. Jones, "Cyclic regular subgroups of primitive permutation groups",
  J. Group Theory 5 (2002), 403–407, Theorem 1 (p. 403), a primitive group of composite degree `n` with a
  regular cyclic subgroup contains `A_n`, or satisfies `PGL(d, q) ≤ H ≤ PΓL(d, q)` in its action on the
  points of the projective space, with `n = (q^d − 1)/(q − 1)`. For `n = 12`: `A_12` holds no 12-cycle (odd
  permutation), so `H = S_12`; or `d = 2`, `q = 11`, and `H = PGL(2, 11) = PΓL(2, 11)`. In `S_12` all
  12-cycles are conjugate. In `PGL(2, 11)` the 55 cyclic subgroups of order 12 are regular and form one
  conjugacy class [computed, `pgl`]; for `PGL(2, q)` with `q` prime this is the conjugacy of the
  non-split tori. Either way `h C' h⁻¹ = C` for some `h ∈ H`.
- *A system with `k = 3`.* `Orb(C_3) = Orb(C'_3)`: `h = 1`.
- *A system with `k = 6`.* Lemma A with `𝒬 = Orb(C_6)` (`6 < 9`): `C_3 ≤ C_6` and `C'_3 ≤ C'_6` keep each part.
- *A system with `k = 2`.* `H` acts on the 6 blocks with `C`, `C'` regular cyclic of degree 6 (F2).
  Corollary A1 for `n = 6` gives `x ∈ H` with `Orb(C̄_3) = Orb(x C̄'_3 x⁻¹)` on the blocks, that is
  `Orb(C_6) = Orb(x C'_6 x⁻¹)` (F2). Lemma A with `𝒬 = Orb(C_6)` finishes.
- *A system with `k = 4`* (three blocks of four). Then `H ≤ W`, the stabiliser in `S_12` of the partition
  `Orb(C_4)`, `W ≅ S_4 ≀ S_3`, and `C' ≤ W`. [computed, `w12`] `W` has exactly 1728 regular cyclic subgroups
  (6912 12-cycles: a 3-cycle on blocks, and bijections between blocks whose product around is a
  4-cycle, `2 · 24² · 6`), and for each the search finds `h ∈ ⟨C, C'⟩` with `Orb(h C'_3 h⁻¹) = Orb(C_3)`.
  The witness is checked.

Every imprimitive `H` has one of the four systems. ∎

So **`DihedralStep 12` holds as stated in Lean**, given Jones's theorem. The proof does not go through
webs, so no weaker form for webs is needed. (A form for webs would not serve anyway: the chain applies
the step to the images of `⟨R, R'⟩` in quotients, which are not groups of webs. They do keep a web whose
edges are coloured by the pattern between two fibres. That coloured form would be the right weakening if
one were needed.)

**3.1 Tests** (`scripts/bci_cyclic_step.js`) [computed].

| mode | what | result |
|---|---|---|
| `small` | `(M_n)` for every `n`-cycle, `n = 4, …, 10` (6, 24, 120, 720, 5040, 40320, 362880 cycles) | no failure (including 8 and 9, not squarefree) |
| `w12` | `(M_12)` for every regular cyclic `C' ≤ S_4 ≀ S_3` | 1728 of 1728 |
| `pgl` | `PGL(2,11)`: 220 elements of order 12, all 12-cycles, 55 subgroups, one class | as stated |
| `sample 12 3000 1`, `sample 12 5000 2` | `(M_12)`, random 12-cycles | 8000 of 8000 |
| `wreath 12 2000 1 sym` | `(M_12)`, random `C' ≤ S_4 ≀ S_3` | 2000 of 2000 |
| `dihedral 12 800 3`, `dihedral 12 800 4 blocky`, `dihedral 12 2000 3` | `DihedralStep 12` by the two searches of Theorem B; witness `g` checked on all 24 points | 3600 of 3600 |
| `dihedral 20/28/60/84 200 2 blocky` | the same for `N = 20, 28, 60, 84` | 125, 55, 33, 20 found; the others capped at 40000 partitions on side 0; no failure |

The last line is a sample, and the capped cases decide nothing. `dihedral 12 2000 3` took about 13
minutes and is the only run over 5 minutes; the others take less than 5.

## 4. Reducing `(M_n)`

**Lemma D (part by part)** [proved here]. *Let `H` contain regular cyclic `C`, `C'` of degree `n`, and let
`𝒬` be a partition into parts that `C_j` and `C'_j` both have as orbits (`𝒬 = Orb(C_j) = Orb(C'_j)`), with
`ℓ | j`. Suppose `(M_j)` holds. Then some `h ∈ H` keeping every part of `𝒬` makes `Orb(h C'_ℓ h⁻¹) = Orb(C_ℓ)`.*

*Proof.* Let `K ≤ H` keep every part, `Q_1, …, Q_t`. On each part, `C_j` and `C'_j` are regular cyclic of
degree `j`, and their subgroups of order `ℓ` are `C_ℓ`, `C'_ℓ` (`ℓ | j`). As in Theorem B, take the parts
one at a time. At step `i`, apply `(M_j)` to the image on `Q_i` of the stabiliser in `K` of the partitions
already matched on `Q_1, …, Q_{i−1}`. That stabiliser holds `C_j` and the current conjugate of `C'_j`. ∎

Theorem B is Lemma D for `n`-element orbits on the two sides. That case is not literally Lemma D,
since `r` is not regular on `X`; the proof is the same.

**Theorem D** [proved here]. *Let `ℓ` be the largest prime of `n`. Suppose that for every `k | n` with
`ℓ | k`, the conclusion of `(M_k)` holds for every `H` of degree `k` (with `C, C' ≤ H` regular cyclic) that
is*
- *(P_k) primitive, or*
- *(W_k) imprimitive with exactly one non-trivial block system, `Orb(C_{k/ℓ})` (`ℓ` blocks of size `k/ℓ`),
  and `k/ℓ > ℓ`.*

*Then `(M_n)` holds.*

*Proof.* By induction on `k | n`, `ℓ | k` (the largest prime of each such `k` is `ℓ`). Let `H` have degree `k`
and be imprimitive, with a non-trivial system `Orb(C_j)`, `1 < j < k`.
- `ℓ | j`: Lemma D with `(M_j)`, `j < k`.
- `ℓ ∤ j`, `j < k/ℓ`: `H` acts on the `k/j` blocks with `C`, `C'` regular cyclic of degree `k/j` (F2), whose
  largest prime is `ℓ`. `(M_{k/j})` gives `x ∈ H` with `Orb(C_{jℓ}) = Orb(x C'_{jℓ} x⁻¹)` (F2), and Lemma D
  with `(M_{jℓ})` finishes, `jℓ < k`.
- `ℓ ∤ j` forces `j | k/ℓ`. So if neither case applies to any system of `H`, its only non-trivial system is
  `Orb(C_{k/ℓ})`. If `k/ℓ < ℓ`, Corollary A1 applies. Otherwise this is case (W_k). ∎

*On (P_k).* By Jones's theorem (section 3), `H = S_k` (even `k`), or `H ≥ A_k` (odd `k`), or `H` lies between
`PGL(d, q)` and `PΓL(d, q)`. For `S_k` and `A_k` all regular cyclic subgroups are conjugate in `H` (for odd
squarefree `k` there is a unit `u` with Jacobi symbol `(u/k) = −1`, so `x ↦ ux` is odd and normalises
`C`). In the projective case `(P_k)` holds if the regular cyclic subgroups of `H` are conjugate in `H`. For
the `k` met in section 5 (30, 60, 70, 84, 132, 140) only `d = 2` with `q = k − 1` prime occurs, or
nothing (70) [computed: no `(q^d − 1)/(q − 1)` with `d ≥ 3` and `q` a prime power equals one of them], and
there it is the conjugacy of the non-split tori of `PGL(2, q)`. Only `k > ℓ²` matter: below that,
Corollary A1 applies to every `H`. In general it must be looked up (section 8).

## 5. What is left open

For `N = 4d`, `d` with at least two primes, `DihedralStep N` holds given the **cases (W_k)** for the `k | N`
with `ℓ | k` and `k/ℓ > ℓ`. (P_k) is covered by Jones's theorem with the tori (section 4) for the `k`
in the table below.

| `N` | `ℓ` | `k` with `k/ℓ > ℓ` (case W) | block group (primitive, degree `k/ℓ`, regular cyclic) |
|---|---|---|---|
| 60 | 5 | 30, 60 | degree 6: `S_6` or `PGL(2,5)`; degree 12: `S_12` or `PGL(2,11)` |
| 84 | 7 | 84 | degree 12 |
| 132 | 11 | 132 | degree 12 |
| 140 | 7 | 70, 140 | degree 10: `S_10` or between `PGL(2,9)` and `PΓL(2,9)`; degree 20: `S_20` or `PGL(2,19)` |

**Statement W** [open]. *Let `k = ℓ m'` with `ℓ` the largest prime of `k` and `m' > ℓ`, and let `H` of degree
`k` contain regular cyclic `C`, `C'`, with `Orb(C_{m'})` its only non-trivial block system. Then some
`h ∈ H` makes `Orb(h C'_ℓ h⁻¹) = Orb(C_ℓ)`.*

What is known about such `H` [proved here]. The block group `H_B^B` (`B` a block) is primitive of degree `m'`
with a regular cyclic subgroup: a block of `H_B` inside `B` would give a finer system. Let `K` be the kernel
on the `ℓ` blocks. If `K = 1`, then `H ≤ S_ℓ` as an abstract group, so its Sylow `ℓ`-subgroups have order
`ℓ`, and `C'_ℓ` is conjugate to `C_ℓ`. So `K ≠ 1`, and `K^B` is a transitive normal subgroup of the block
group. For `m' = 4` the block group is `S_4`, with the soluble normal subgroup `V_4`: that is the case `w12`
settles by computation. For `m' ≥ 5` the block group is almost simple (`S_{m'}`, `A_{m'}` or projective). A
proof would have to use this. What is missing is to control the `ℓ`-elements of `K`: they can merge
`C_ℓ`-orbits into orbits of size `ℓ²` (`ℓ` can divide `|K|`, as `m' ≥ ℓ`). We do not have that argument.

*Evidence* [sampled, `wreath`]. `(M_30)` in `S_6 ≀ S_5` with affine bijections between blocks: 300 of 300.
`(M_60)` in `S_12 ≀ S_5`: 41 decided, all found; 159 capped. `(M_84)`: 100 capped, none decided. With
arbitrary bijections the orbits are too large for the search (`wreath 30 100 2 sym`: all capped). A
sample, and a narrow one.

So, besides the reading (Mu) of Muzychuk, the one statement that would finish `DihedralStep (4d)` for
every `d` is **(W_k) for every `k | 4d` with `ℓ | k` and `k/ℓ > ℓ`**, with (P_k) for the projective groups
of section 4. (Mu) implies both.

## 6. The DMMS route, case by case, for `R = D_{8d}`

As asked, the adaptation of the proof of DMMS Theorem 5.4 (arXiv:2602.08802, pp. 12–15), run as
Lemma 4.1 runs it for `D_{4m}`. `B` is a minimal block system of `G` with blocks of size `k`, and "return"
is the step from a quotient back to `X`. Sections 1–4 make this unnecessary. The table says which cases
go through.

| case | status | why / what changes |
|---|---|---|
| sides a block system of `G` (key lemma) | verbatim | all four generators keep `{X_0, X_1}` |
| `B` crossing the sides, `k = 2` | goes through, shorter | one use of `(M_{4d})` and the equivariant bijection (2.2); Muzychuk's statement for degree `4d` is the same citation as in Lemma 4.1 |
| inside, `k = ℓ` | verbatim | `B = Orb(R_ℓ) = Orb(R'_ℓ)` by (F1): nothing to do |
| inside, `k = q < ℓ` prime, `q` odd | goes through | quotient `D_{8d/q}` (induction), return through blocks of size `qℓ < ℓ²` by Lemma A |
| inside, `k = 2` (orbits of `z = r^{2d}`) | goes through | the stabiliser of a block in `R'` is `⟨z'⟩ ≤ ⟨r'⟩`, so `z' = z`; quotient `D_{4d}`, Lemma 4.1 (`N = 2d`); return through `2ℓ < ℓ²` |
| inside, `k = 4` (orbits of `⟨r^d⟩`, block group `S_4`) | goes through for `ℓ ≥ 5`; **fails for `ℓ = 3`** | quotient `D_{2d}`: DMMS for odd `d` (2d points, not 12 or 24) or prime `d`. Return through blocks of size `4ℓ`, `< ℓ²` iff `ℓ ≥ 5`. For `d = 3` (`N = 12`) this is where DMMS use that `|Aut(R_2)|` is prime to `n`: `Aut(Z_2²) ≅ S_3` and the `S_4` on a block has order divisible by 3. Replaced by section 3 |
| inside, `k` composite, `ℓ ∤ k`, `k < ℓ` | goes through | quotient by the `k`-blocks directly: `DihedralStep (4d/k)` (induction, Lemma 4.1 or DMMS by the 2-part of `k`); return through `kℓ < ℓ²`; no Proposition 5.1 needed |
| inside, `ℓ | k < ℓ²` | goes through | Lemma A on the blocks |
| inside, other composite `k` with an odd prime | goes through with a change, given a look-up | Proposition 5.1 as in Lemma 4.1. The block group has degree `k` with `4 | k` possible, and a regular `Z_k` (in `𝓡`: `Z_4` is allowed in Definition 2.6). By fact 2 of the brief Proposition 3.5 allows degree `2^e m`, `e ≤ 4`. Which of its cases (1)–(5) can occur for `e = 2` is not in the notes and must be looked up |
| `k = 4d` (sides primitive) | open on this route | Proposition 3.5 at degree `4d` (its remark covers the two-orbit `Z_{4d}`); what it leaves must be looked up. For 12, Jones's list (section 3) |
| `k = 8, 16` | never occur | a block stabiliser in `R` lies in `⟨r⟩`, of order dividing `4d` |
| `ℓ = 7` with `Z_2³` | does not arise | no `Z_2³` in `D_{8d}`; the 2-subgroups of the cyclic part are `1, Z_2, Z_4` |
| normality of the Sylow `ℓ`-subgroup | verbatim | `R_ℓ ≤ ⟨r⟩`, characteristic, so normal in `R` (used in Proposition 5.1 and in the return) |

On this route the obstruction is concrete: `N = 12` with a minimal system of blocks of size 4, or with
primitive sides. Section 3 settles both. `w12` covers all `C' ≤ S_4 ≀ S_3`, so it covers the first case
whether or not it is minimal.

## 7. Proposed Lean statements (not written in the Lean files)

```lean
/-- The cyclic step for degree `N`: two regular cyclic groups of degree `N` in `H`; some conjugate in
`H` of the second has the orbits of the first's subgroup of order `ℓ`, the largest prime of `N`. -/
def CyclicStep (N : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y] (H : Subgroup (Equiv.Perm Y)) (c c' : Equiv.Perm Y), c ∈ H → c' ∈ H →
    (∀ x y, c.SameCycle x y) → (∀ x y, c'.SameCycle x y) →
    (∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) → (∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) →
      ∃ h ∈ H, ∀ x y, (c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y

theorem cyclicStep_of_lt_sq : (∀ ℓ, ℓ.Prime → ℓ ∣ N → (∀ q, q.Prime → q ∣ N → q ≤ ℓ) → N < ℓ ^ 2) →
    CyclicStep N                                       -- Lemma A, Corollary A1
theorem dihedralStep_of_lt_sq : (same hypothesis) → DihedralStep N   -- Corollary A1
theorem dihedralStep_of_cyclicStep : CyclicStep N → DihedralStep N    -- Theorem B
```

`dihedralStep_of_cyclicStep` restricts `H_0 = closure {r, r'}` and the stabiliser of `𝒫_0` to the two
sides (`Equiv.Perm.subtypePerm`); Sylow's theorem and the restriction are in Mathlib. With these,
`isBCI_of_dihedralStep` could take `CyclicStep` as its hypothesis. `CyclicStep 12` could be proved
from the case analysis of section 3 with Jones's theorem as a hypothesis, but the 1728 cases need a
certificate (a witness `h` for each), not `native_decide`.

## 8. To look up in the papers

1. **Muzychuk 1999, Lemma 4.8 (p. 602) and Theorem 4.9 (p. 603).** Do they give (Mu) of section 2.3 for an
   *arbitrary* group `H` containing a regular cyclic group (any degree), with the conjugating elements in
   `H`? Or only for 2-closed `H` (Schur rings), or with `M` minimal in a sense that does not contain a
   conjugate of every regular cyclic subgroup? How is "≼" defined, and is the bottom block of the chain
   of size the largest prime? Theorem B, the crossing case of Lemma 4.1, and section 5 depend on this
   reading.
2. **Jones 2002, Theorem 1.** Its page and exact list for composite degree. Whether every regular cyclic
   subgroup of `PGL(d, q) ≤ H ≤ PΓL(d, q)` is a Singer subgroup, conjugate in `H` (case (P_k) in general).
3. **DMMS Proposition 3.5 (p. 6)**, only if the route of section 6 is wanted: which of its cases occur for
   a primitive group of degree `4k'` containing a regular `Z_{4k'}`.
4. Whether any paper treats Statement W (section 5) for regular cyclic groups.
