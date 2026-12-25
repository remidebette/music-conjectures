# The dihedral step for every `N`, from a step on one cycle

`DihedralStep N` (`MusicConjectures/Chords/BCIBlockChain.lean`) is the hypothesis of the squarefree theorem
`isBCI_of_dihedralStep`, and, for `N = 4d`, `d > 1` odd and squarefree, the hypothesis (H1) of
[`bci-4m.md`](bci-4m.md), section 2.1.

**Main result** [proved here, given one cited theorem]. *`DihedralStep N` holds for every `N ≥ 1`, given
Theorem 4.9 (p. 603) of M. Muzychuk, "On the isomorphism problem for cyclic combinatorial objects",
Discrete Math. 197/198 (1999), 589–606.* It is Theorem B (section 2) with Theorem E (section 2.3).

**Consequence** (section 2.5). With `bci-4m.md`, the squarefree theorem in Lean and the "only if" half in
Lean, the conjecture of [`bci-note-clocks.md`](bci-note-clocks.md) (`Z_n` is BCI exactly when `n = 9`, or `n`
is `k`, `2k` or `4k` with `k` odd and squarefree) is **proved on paper, given Muzychuk's Theorem 4.9**. In
Lean the "if" half is conditional on `DihedralStep` for squarefree `n`, and the case `4k` with two primes or
more is not formalised.

**Status, piece by piece.**
- **Reduction for every `N`** [proved here, section 2]. `DihedralStep N` follows from the *cyclic step*
  `(M_N)`, a statement about two regular cyclic groups of degree `N` in one permutation group. The proof
  takes one side at a time: first side 0 in the side-keeping group, then side 1 in the stabiliser of the
  partition found on side 0. It does not use the reflections, the dihedral structure, or that `N` is
  squarefree.
- **`(M_n)` for every `n`** [proved here given Muzychuk's Theorem 4.9, section 2.3].
- **Without that theorem:**
  - `N < ℓ²` [proved here, section 1], by Sylow's theorem alone. This covers **`N = 4p` for every prime
    `p ≥ 5`**, and every `N = 4 p_1 ⋯ p_l` with `4 p_1 ⋯ p_{l−1} < p_l` (156 = 4·3·13, 460 = 4·5·23, …);
  - every prime power [proved here, section 2.4];
  - `N = 12` [proved here, given Jones's list of primitive groups with a regular cyclic subgroup;
    section 3], with two finite checks as part of the proof;
  - `(M_n)` reduced to two atomic cases [proved here, section 4]: primitive groups, and groups whose only
    block system has `ℓ` blocks of size `n/ℓ > ℓ` (Statement W). **Statement W is proved in section 5, given
    Jones's list; that proof is not refereed.** It gives `DihedralStep N` for `N` = 60, 84, 132, 140 without
    Muzychuk's theorem. For general `N` the primitive projective groups are left on this second route.
- **The adaptation of the proof of DMMS** (section 6), case by case as for Lemma 4.1. The reduction of
  section 2 makes it unnecessary; the table records which cases would go through as they stand.

Section 9 says what was refereed. Nothing here is in Lean; section 7 proposes the Lean statements.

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
The modes `small`, `w12`, `sample` and `wreath` of `scripts/bci_cyclic_step.js` do that: they look for `h`
among the words in `c` and `c'`, over the whole orbit of the partition `Orb(C'_ℓ)`, so the search is complete
unless it reports "capped". The mode `dihedral` is different (section 3.1).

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

`N < ℓ²` means `N/ℓ < ℓ`. It holds for `N = 2p` with `p` odd, `pq` (`q < p`), **`4p` with `p ≥ 5`**, `12p` with `p ≥ 13`,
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

With section 2.3 the BCI theorems of the notes rest on Muzychuk 1999 alone for this step. DMMS Theorem
5.4 with Proposition 3.5, and its adaptation to `D_{4m}` (Lemma 4.1), are a second route for squarefree `N`.
It is kept. It is not independent of the first: it uses Muzychuk's Theorem 4.9 too.

**2.2 The crossing case of the DMMS route, as a check.** If `G` has a block system with blocks of size 2
meeting both sides, the bijection `φ : X_0 → X_1` it defines is `G_0`-equivariant, and one use of
`(M_N)` on `X_0` gives the conclusion on both sides (`Orb_{X_1}(·) = φ(Orb_{X_0}(·))`). Theorem B is the
general form: the stabiliser of `𝒫_0` replaces the equivariance.

**2.3 `(M_n)` for every `n`, from Muzychuk's theorem.** The source is M. Muzychuk, "On the isomorphism
problem for cyclic combinatorial objects", Discrete Math. 197/198 (1999), 589–606,
doi:10.1016/S0012-365X(98)00264-7: the order `≼` (p. 593), Theorem 1.8 (p. 593), Lemma 4.8 (p. 602),
Theorem 4.9 (p. 603). All groups are permutation groups of one degree `n ≥ 2` that contain a regular
cyclic subgroup. In our words:
- *The order.* For `F ≤ G`, write `F ≼ G` when every regular cyclic subgroup `E` of `G` has some `g ∈ G` with
  `g E g⁻¹ ≤ F`. `G` is *minimal* when no proper subgroup `F` of it has `F ≼ G`.

The deduction uses only the following properties of the cited theorem:
1. it applies to every minimal group in this sense, of any degree `n`, squarefree or not, with no
   assumption that the group is 2-closed;
2. it gives a chain of block systems of the minimal group, from the points to the whole set, in which each
   block is a union of a prime number of blocks of the system before, and these primes do not increase from
   the bottom (points) up.

The primes in 2 have product `n`, so all the primes of `n` occur, and the first is the largest, `ℓ`: *a
minimal group has a block system with blocks of size `ℓ`.* Theorem 4.9 rests on Theorem 1.8 (minimal
groups are solvable), whose proof uses the classification of finite simple groups. These two properties
are what to compare with the printed statement (section 8).

**Theorem E** [proved here, given Muzychuk's Theorem 4.9]. *`(M_n)` holds for every `n ≥ 2`. Hence
`DihedralStep N` holds for every `N ≥ 1`* (Theorem B; for `N = 1` there is no prime `ℓ` and nothing to prove).

*Proof.* Let `H` contain the regular cyclic groups `C`, `C'` of degree `n`.
1. *`≼` is transitive.* Let `F ≼ M ≼ H`, and `E ≤ H` regular cyclic. Some `h ∈ H` has `h E h⁻¹ ≤ M`. This is a
   regular cyclic subgroup of `M`, so some `x ∈ M` has `x h E h⁻¹ x⁻¹ ≤ F`, and `x h ∈ H`. So `F ≼ H`.
2. *A minimal `M ≼ H`.* `H ≼ H`, so among the finitely many subgroups `F ≤ H` with `F ≼ H` there is one of
   least order, `M`. It contains a regular cyclic group (a conjugate of `C`). It is minimal: a proper subgroup
   `F` of `M` with `F ≼ M` would have `F ≼ H` by 1, and smaller order.
3. *Blocks of size `ℓ`.* By the cited theorem `M` has a block system `𝓑` with blocks of size `ℓ`. If `E ≤ M` is
   regular cyclic, `𝓑` is a block system of `E`, so `𝓑 = Orb(E_ℓ)` by (F1).
4. *Conclusion.* As `M ≼ H`, there are `a, b ∈ H` with `a C a⁻¹ ≤ M` and `b C' b⁻¹ ≤ M`. By 3,
   `a Orb(C_ℓ) = Orb(a C_ℓ a⁻¹) = 𝓑 = Orb(b C'_ℓ b⁻¹) = b Orb(C'_ℓ)`. Put `h = a⁻¹ b ∈ H`. Then
   `Orb(h C'_ℓ h⁻¹) = h Orb(C'_ℓ) = a⁻¹ 𝓑 = Orb(C_ℓ)`. ∎

The proof gives more than `(M_n)`: the whole chain of `M` is common to `a C a⁻¹` and `b C' b⁻¹`. Only its
bottom step is used here; the BCI proofs build their own chain, by repeating the dihedral step on quotients.

*A related statement.* M. Muzychuk and I. Ponomarenko, "Testing isomorphism of circulant objects in
polynomial time", J. Combin. Theory Ser. A 169 (2020), 105128 (arXiv:1812.06246), Theorem 2.1 (p. 4),
collects Theorems 1.8 and 4.9 in the form used in [`bci-2qp-draft.md`](bci-2qp-draft.md): for a cyclic
group of any order `n`, a minimal group over its translations has the cosets of the subgroups of orders
`q_1`, `q_1 q_2`, … as block systems, `q_1 ≥ q_2 ≥ …` the primes of `n`. It has the same bottom step.

**2.4 Prime powers, by Sylow alone** [proved here]. *`(M_n)` holds for `n = ℓ^a`, `ℓ` prime, `a ≥ 1`.*

*Proof.* `C` and `C'` are `ℓ`-groups. Let `P` be a Sylow `ℓ`-subgroup of `H` containing `C`; by Sylow some `h ∈ H`
has `h C' h⁻¹ ≤ P`. `P` is a non-trivial `ℓ`-group, so its centre has a subgroup `Z` of order `ℓ`.
- *`Z` is semiregular.* If `z ∈ Z` fixes `x`, it fixes `y x` for every `y ∈ P`, since `z y x = y z x = y x`. `P` is
  transitive (it contains `C`), so `z = 1`. So the orbits of `Z` have size `ℓ`.
- *`Orb(Z)` is a block system of `P`*, since `Z` is normal in `P`.
- `C ≤ P` and `h C' h⁻¹ ≤ P` are regular cyclic, and each has only one block system with blocks of size `ℓ`
  (F1). So `Orb(C_ℓ) = Orb(Z) = Orb(h C'_ℓ h⁻¹)`. ∎

So `DihedralStep N` holds for every prime power `N`, with no citation. The failure of BCI at 8, 16, 25 and 27
is therefore not at this step.

**2.5 Consequences**, all given Muzychuk's Theorem 4.9.
- *(H1) of `bci-4m.md` holds*, and so does the squarefree dihedral step that the note also assumes. So
  `Z_{4m}` is BCI for `m` odd and squarefree, on paper (`bci-4m.md`, sections 2–4 with Proposition 9.3).
- *Squarefree `n`.* The hypothesis of the Lean theorem `isBCI_of_dihedralStep` is `DihedralStep d` for the
  divisors `d` of `n` that are neither 1 nor prime. Theorem E gives all of them, odd or even.
- *The conjecture.* **`Z_n` is BCI exactly when `n = 9`, or `n` is `k`, `2k` or `4k` with `k` odd and squarefree:
  proved on paper, given Muzychuk's Theorem 4.9.** The pieces:

| part | proof | in Lean |
|---|---|---|
| "only if" | `IsBCI.eq_nine_or_exists` | yes |
| `n = 9`, `n = 4` | `isBCI_nine`, `isBCI_four` | yes |
| `n = k`, `2k` | `isBCI_of_dihedralStep` with Theorems B and E | yes, given `DihedralStep`; B and E are on paper |
| `n = 4p`, `p` an odd prime | `isBCI_fourP` (`p ≥ 5`), `isBCI_twelve` | yes |
| `n = 4k`, `k` with two primes or more | `bci-4m.md` with Theorems B and E | no |

*Limits.* `bci-4m.md` was read by one referee, and three repairs were written in after that read. Theorem B was
read by one referee; Theorem E in its present form was not (section 9). Nothing of the case `4k` with two
primes or more is in Lean.

**2.6 Why this does not prove too much.** `(M_n)` and `DihedralStep N` hold for *every* `n`, including 8, 16, 18,
24, 25 and 27, where BCI fails. There is no contradiction:
- The step gives one common partition into blocks of size `ℓ`, and its repetition a common chain of block
  systems. That is much weaker than the conjugacy of `C` and `C'` in the group, which is what BCI asks (by
  Babai's lemma). On 9 points `PΓL(2, 8)` shows the difference: `(M_9)` holds there, yet its regular cyclic
  subgroups form two classes (section 4).
- It is therefore consistent with the known failures of the cyclic CI property (`Z_n` is CI only for `n` = 8,
  9, 18 and `k`, `2k`, `4k` with `k` odd and squarefree: Muzychuk, quoted in `bci-note-clocks.md`).
- The BCI proofs use more than the chain, and break elsewhere for those `n`. For 8, 16 and 24 a regular
  2-element on 8 points need not be a translation; for 18 = 2·9, 25 and 27 (and 36) the levels are not
  prime, and the steps "a `q`-group on `q` points" and "non-zero, so invertible" fail (`bci-4m.md`, section 10).

## 3. `N = 12`, without Muzychuk's theorem

**Theorem C** [proved here, given Jones's theorem and two computations]. *`(M_12)` holds; hence
`DihedralStep 12`.*

*Proof.* Take `H = ⟨C, C'⟩` on 12 points, `C = ⟨c⟩`, `ℓ = 3`. Its block systems are `Orb(C_k)` with
`k ∈ {2, 3, 4, 6}` (F1), and each is also `Orb(C'_k)`.
- *`H` primitive.* By G. A. Jones, "Cyclic regular subgroups of primitive permutation groups",
  J. Group Theory 5 (2002), 403–407, Theorem 1 (p. 403), a primitive group of composite degree `n` with a
  regular cyclic subgroup contains `A_n`, or satisfies `PGL(d, q) ≤ H ≤ PΓL(d, q)` in its action on the
  points of the projective space, with `n = (q^d − 1)/(q − 1)`. For `n = 12`: `A_12` holds no 12-cycle (odd
  permutation), so `H = S_12`; or `d = 2`, `q = 11`, and `H = PGL(2, 11) = PΓL(2, 11)`. (The other primitive
  groups of degree 12, `M_12`, `M_11` and `PSL(2, 11)`, lie in `A_12`, so hold no 12-cycle either.) In `S_12` all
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
  The witness is checked. Fixing `C` loses nothing: a pair `C`, `C'` with a common system of blocks of size 4
  can be conjugated in `S_12` so that `C` is generated by `x ↦ x + 1`; the system is then `Orb(C_4)`, and `C'`
  lies in this `W`.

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
| `pgammal28` | `PΓL(2,8)` on 9 points (order 1512): its regular cyclic subgroups | 84, in two classes, of 28 and 56 |
| `sample 12 3000 1`, `sample 12 5000 2` | `(M_12)`, random 12-cycles | 8000 of 8000 |
| `wreath 12 2000 1 sym` | `(M_12)`, random `C' ≤ S_4 ≀ S_3` | 2000 of 2000 |
| `dihedral 12 800 3`, `dihedral 12 800 4 blocky`, `dihedral 12 2000 3` | `DihedralStep 12` by the two searches of Theorem B; witness `g` checked on all 24 points | 3600 of 3600 |
| `dihedral 20/28/60/84 200 2 blocky` | the same for `N = 20, 28, 60, 84` | 125, 55, 33, 20 found; the others capped at 40000 partitions on side 0; no failure |

*What `dihedral` tests.* It searches `h_0` in the full side-keeping group `G_0`: its generators include the
conjugates by `s`. So it tests `DihedralStep`, not the stronger claim of Theorem B that `g` can be taken in
`⟨r, r'⟩`. On side 0 the search is complete unless capped; on side 1 it uses a random selection of generators
of the stabiliser, so a failure there would decide nothing (none occurred).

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
  `ℓ ∤ k/ℓ` and `k/ℓ > ℓ`.*

*Then `(M_n)` holds.*

*Proof.* By induction on `k | n`, `ℓ | k` (the largest prime of each such `k` is `ℓ`). Let `H` have degree `k`
and be imprimitive, with a non-trivial system `Orb(C_j)`, `1 < j < k`.
- `ℓ | j`: Lemma D with `(M_j)`, `j < k`.
- `ℓ ∤ j`, `j < k/ℓ`: `H` acts on the `k/j` blocks with `C`, `C'` regular cyclic of degree `k/j` (F2), whose
  largest prime is `ℓ`. `(M_{k/j})` gives `x ∈ H` with `Orb(C_{jℓ}) = Orb(x C'_{jℓ} x⁻¹)` (F2), and Lemma D
  with `(M_{jℓ})` finishes, `jℓ < k`.
- `ℓ ∤ j` forces `j | k/ℓ`. So if neither case applies to any system of `H`, its only non-trivial system is
  `Orb(C_{k/ℓ})`, and `ℓ ∤ k/ℓ`. If `k/ℓ < ℓ`, Corollary A1 applies. Otherwise this is case (W_k). ∎

*On (P_k).* By Jones's theorem (section 3), `H = S_k` (even `k`), or `H ≥ A_k` (odd `k`), or `H` lies between
`PGL(d, q)` and `PΓL(d, q)` (composite `k`; for `k = ℓ` prime there is nothing to prove).
- *`H ≥ A_k`: (P_k) holds* [proved here]. `S_k` is transitive on the partitions of the `k` points into blocks of
  size `ℓ`. The stabiliser of such a partition contains an odd permutation, the exchange of two points of
  one block. So `A_k` is transitive on these partitions too, and some `h ∈ A_k ≤ H` carries `Orb(C'_ℓ)` to
  `Orb(C_ℓ)`. (Conjugacy of `C` and `C'` in `A_k` is more, and can fail. For odd `k` not a square there is a unit
  `u` with Jacobi symbol `(u/k) = −1`; `x ↦ ux` is then odd and normalises `C`, and all regular cyclic subgroups
  of `A_k` are conjugate in it. For `k` an odd square the normaliser of `C` in `S_k` lies in `A_k`, and they form
  two classes.)
- *Projective groups.* (P_k) holds if the regular cyclic subgroups of `H` are conjugate in `H`. **They are not
  always conjugate:** `PΓL(2, 8)` on 9 points has 84 regular cyclic subgroups, in two classes of 28 and 56
  [computed, `pgammal28`]. `(M_9)` still holds there (section 2.4), so (P_k) must not be argued by conjugacy
  in general. For the `k` met in section 5 (30, 60, 70, 84, 132, 140) only `d = 2` with `q = k − 1` prime
  occurs, or nothing (70) [computed: no `(q^d − 1)/(q − 1)` with `d ≥ 3` and `q` a prime power equals one of
  them]; there `PΓL = PGL` and it is the conjugacy of the non-split tori of `PGL(2, q)`. Only `k > ℓ²` matter:
  below that, Corollary A1 applies to every `H`. In general, without Muzychuk's theorem, this case is open.

## 5. Statement W from the list of primitive groups (not refereed)

This section avoids Muzychuk's theorem. Its outline was proposed by the referee of section 9; the proof as
written here has not been refereed.

For `N = 4d`, `d` with at least two primes, Theorem D asks for the cases (W_k) with `k | N`, `ℓ | k`, `k/ℓ > ℓ`:

| `N` | `ℓ` | `k` with `k/ℓ > ℓ` (case W) | block group (primitive, degree `k/ℓ`, regular cyclic) |
|---|---|---|---|
| 60 | 5 | 30, 60 | degree 6: `S_6` or `PGL(2,5)`; degree 12: `S_12` or `PGL(2,11)` |
| 84 | 7 | 84 | degree 12 |
| 132 | 11 | 132 | degree 12 |
| 140 | 7 | 70, 140 | degree 10: `S_10` or between `PGL(2,9)` and `PΓL(2,9)`; degree 20: `S_20` or `PGL(2,19)` |

**Statement W** [proved here, given Jones's theorem; not refereed]. *Let `k = ℓ m'` with `ℓ` the largest prime of
`k`, `ℓ ∤ m'` and `m' > ℓ`, and let `H` of degree `k` contain regular cyclic `C`, `C'`, with `Orb(C_{m'})` its only
non-trivial block system. Then some `h ∈ H` makes `Orb(h C'_ℓ h⁻¹) = Orb(C_ℓ)`. For `m' ≠ 4`, `C'_ℓ` is even
conjugate in `H` to `C_ℓ`.*

(If `ℓ | m'`, the conclusion `Orb(h C'_ℓ h⁻¹) = Orb(C_ℓ)` comes from Lemma D and `(M_{m'})`; Theorem D does not
send that case here.)

*Preliminaries.*
- *`ℓ` is odd and `m'` is composite.* The primes of `m'` are smaller than `ℓ`, and `m' > ℓ`. So `m'` is not prime,
  and it has a prime, so `ℓ ≥ 3`.
- *`m' = 4`* forces `ℓ = 3`, `k = 12`. This is Theorem C (`(M_12)`). From now on `m' ≥ 6`.
- *The block group is primitive.* Let `B` be a block and `X = H_B^B` the group its setwise stabiliser induces on
  it. A block system of `X` on `B` is carried by `H` to a block system of `H` with blocks of the same size. Were it
  non-trivial, its blocks would have a size strictly between 1 and `m'`, against the hypothesis. `X` contains the
  regular cyclic group `C_{m'}^B`.
- *Its socle.* By Jones's theorem (section 3; `m'` is composite), `X ≥ A_{m'}`, or
  `PGL(d, q) ≤ X ≤ PΓL(d, q)` with `m' = (q^d − 1)/(q − 1)`. Let `T` be `A_{m'}` or `PSL(d, q)`. As `m' ≥ 6`,
  `(d, q)` is not `(2, 2)` or `(2, 3)`, so `T` is a non-abelian simple group, the only minimal normal subgroup of
  `X`. `T` is 2-transitive on `B`, and `X/T` is solvable.
- *The kernel.* Let `K` be the kernel of `H` on the `ℓ` blocks. `C_{m'}` and `C'_{m'}` keep every block (the blocks are
  the orbits of both, (F1)), so both lie in `K`; the case `K = 1` does not occur. `K^B` is a non-trivial normal
  subgroup of `X`, so `T ≤ K^B`. Since `ℓ ∤ m'`, `C = C_ℓ × C_{m'}`, and `C_ℓ` permutes the `ℓ` blocks in one cycle;
  so does `C'_ℓ`. Let `u` generate `C_ℓ`.
- *The group `D`.* Let `D` be the last term of the derived series of `K`. It is characteristic in `K`, so normal in
  `H`. Its image on a block is the last term of the derived series of `K^B`, which is `T` (`K^B/T` is solvable and
  `T` is perfect). So `D` is a subgroup of `T_1 × ⋯ × T_ℓ`, one copy of `T` for each block, that projects onto each
  factor. Such a subgroup is a product of diagonal copies of `T`, one for each part of a partition of the set
  of blocks. `u` normalises `D`, so it keeps this partition; it is an `ℓ`-cycle on the blocks and `ℓ` is prime, so
  the partition is trivial. Either **`D = T_1 × ⋯ × T_ℓ`**, or **`D ≅ T` acts faithfully on every block**.

*Case 1: `D = T_1 × ⋯ × T_ℓ`.*
1. *`ℓ` does not divide `|K/D|`.* An element of `K` that acts on each block as an element of `T` lies in `D`. So `K/D`
   embeds in the product of the `ℓ` groups `K^B/T`, and it is enough that `ℓ ∤ |X/T|`.
   - `T = A_{m'}`: `|X/T| ≤ 2` (`X ≤ S_{m'}`), and `ℓ` is odd.
   - `T = PSL(d, q)`, `q = p^f`: `|X/T|` divides `gcd(d, q − 1) · f`.
     - If `ℓ | gcd(d, q − 1)`, then `m' = 1 + q + ⋯ + q^{d−1} ≡ d ≡ 0 (mod ℓ)`, against `ℓ ∤ m'`.
     - If `ℓ | f`, then `df ≥ 2ℓ ≥ 6`. By Zsigmondy's theorem, unless `p^{df} = 2^6`, some prime `r` divides
       `p^{df} − 1` and no `p^i − 1` with `0 < i < df`. The order of `p` modulo `r` is `df`, so `df | r − 1` and
       `r > df > ℓ`. And `r ∤ q − 1`, so `r | m'`. But every prime of `k` is at most `ℓ`: contradiction.
     - If `p^{df} = 2^6` and `ℓ | f`, then `f | 6`, `d ≥ 2` and `ℓ` odd leave `f = 3`, `d = 2`, `ℓ = 3`, `m' = 9`, against
       `ℓ ∤ m'`.
2. *Two uses of Sylow.* `H/K` acts faithfully on the `ℓ` blocks, so its Sylow `ℓ`-subgroups have order `ℓ`. The images
   of `C_ℓ` and `C'_ℓ` are two of them. So some conjugate of `C'_ℓ` in `H` lies in `K C_ℓ`. In `K C_ℓ/D`, of order
   `ℓ · |K/D|`, the Sylow `ℓ`-subgroups also have order `ℓ` by 1. So some conjugate `C''` of `C'_ℓ` in `H` lies in
   `D C_ℓ`, and `C''` has a generator `u'' = δ u` with `δ ∈ D`.
3. *Removing `δ`.* Number the blocks so that `φ(x) = u x u⁻¹` carries `T_i` to `T_{i+1}` (indices modulo `ℓ`). We look for
   `a ∈ D` with `a u'' a⁻¹ = u`, that is `a δ φ(a)⁻¹ = 1`. With `δ = (δ_i)`, `a = (a_i)`, this says
   `a_i = φ(a_{i−1}) δ_i⁻¹` for every `i`. Put `a_0 = 1` and define `a_1, …, a_{ℓ−1}` by it. The one condition left,
   at `i = 0`, reads `δ_0 φ(δ_{ℓ−1}) φ²(δ_{ℓ−2}) ⋯ φ^{ℓ−1}(δ_1) = 1`. This is the component in `T_0` of
   `δ φ(δ) ⋯ φ^{ℓ−1}(δ) = (δu)^ℓ u^{−ℓ} = 1`. So `a` exists, and `C_ℓ` is a conjugate of `C'_ℓ` in `H`.

*Case 2: `D ≅ T`, faithful on every block.* Let `Z = C_H(D)`.
1. *The Sylow `ℓ`-subgroups of `Z` have order at most `ℓ`.* An element of `K ∩ Z` acts on each block `B` as an element
   of `X` that centralises `T`, so trivially (the centraliser of `T` in `X` is normal in `X` and does not contain `T`,
   the only minimal normal subgroup, so it is trivial). So `K ∩ Z = 1`, and `Z` embeds in `H/K ≤ S_ℓ`.
2. *`u ∈ Z`.* Fix a block `B` and identify `D` with `T` acting on `B`. Let `τ` be the automorphism `x ↦ u x u⁻¹` of `T`;
   its order divides `ℓ`, so it is odd.
   - *`τ` comes from a permutation of `B`.* The automorphisms of `T` that come from its normaliser in `Sym(B)` form
     a subgroup of index 1 or 2 in `Aut(T)`: `S_{m'}` in `Aut(A_{m'})` (index 1, or 2 when `m' = 6`), `PΓL(d, q)` in
     `Aut(PSL(d, q))` (index 1 for `d = 2`, and 2 for `d ≥ 3`, where inverse-transpose is added). A subgroup of
     index 2 contains every element of odd order. So `τ` is conjugation by some `σ ∈ Sym(B)`.
   - *`σ` is unique, of the same order as `τ`:* the centraliser of `T` in `Sym(B)` is trivial. (`T` is 2-transitive on
     `B`. If `z` centralises it and `z(x) = y ≠ x`, the stabiliser of `x` in `T` fixes `y`; but it is transitive on the
     `m' − 1 > 1` other points.)
   - *`σ` commutes with a regular cyclic group of order `m'`.* Let `v` generate `C_{m'} ≤ K`. It normalises `D`, and its
     action `v^B` on `B` induces on `T` the automorphism `x ↦ v x v⁻¹`. As `u v = v u`, the two automorphisms commute,
     so `σ` and `v^B` commute by uniqueness.
   - *So `σ = 1`.* A regular abelian group is its own centraliser in `Sym(B)`, so `σ ∈ ⟨v^B⟩`, of order `m'` prime to
     `ℓ`; and `σ^ℓ = 1`. So `τ = 1`.
3. *Conclusion.* The same argument with `C'` gives `C'_ℓ ≤ Z`. By 1, `C_ℓ` and `C'_ℓ` are Sylow `ℓ`-subgroups of `Z`, so
   they are conjugate in `Z ≤ H`. ∎

*What it uses.* Jones's theorem (which rests on the classification of finite simple groups); Zsigmondy's
theorem; the automorphism groups of `A_n` and `PSL(d, q)`; the form of the subgroups of a power of a simple
group that project onto each factor; Sylow. We found no step to flag as unjustified. The points a referee
should test first are the list of block groups for composite `m'`, step 1 of case 1 for the projective
groups, and the permutation `σ` in case 2.

**Corollary** [proved here, given Jones's theorem; not refereed]. *`(M_N)` and `DihedralStep N` hold for `N` = 60,
84, 132 and 140, without Muzychuk's theorem.* (Theorem D: the cases (W_k) by Statement W; the cases (P_k)
with `k > ℓ²` by section 4, with the tori of `PGL(2, q)` for the values of `k` in the table.) For a general `N`
this second route lacks only (P_k) for projective groups.

*Tests* [computed, `scripts/bci_statement_w.js`]. The script builds the conjugator as in case 1 and checks that
it lies in `⟨C, C'⟩` with a stabiliser chain. A witness found is certain. Seed 1.

| `m'` | `ℓ` | `C'` in `S_{m'} ≀ S_ℓ`, random (60 s) | same action in every block (`diag`, 15 s) |
|---|---|---|---|
| 6 | 5 | 19,363 of 19,363 | 24,178 of 24,178 |
| 12 | 5 | 1,838 of 1,838 | 5,038 of 5,038 |
| 12 | 7 | 497 of 497 | 475 of 475 |
| 10 | 7 | 868 of 868 | 659 of 659 |

The first column gives large groups, mostly case 1; the second gives subgroups of `S_{m'} × S_ℓ`, as in case
2. Some of the groups met, mostly small ones, may have other block systems, so are not instances of
Statement W. The runs stop on a time limit, so the counts depend on the machine. The earlier searches agree
(`wreath`): `(M_30)` in `S_6 ≀ S_5` with affine bijections between blocks, 300 of 300; `(M_60)`, 41 decided, all
found, 159 capped; `(M_84)`, 100 capped, none decided.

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

Three statements would make the cyclic step the only hypothesis: `CyclicStep N` (a definition),
`dihedralStep_of_cyclicStep` (Theorem B) and `cyclicStep_of_lt_sq` (Corollary A1). Muzychuk's theorem would
then enter as the hypothesis `CyclicStep`, a statement on one cycle, never as an axiom.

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

## 8. Points to compare with the printed statements

1. **Muzychuk 1999, Theorem 4.9 (p. 603), with the order `≼` (p. 593).** Properties 1 and 2 of section 2.3 are
   all that Theorem E uses:
   - `F ≼ G` is defined for a subgroup `F` of an arbitrary permutation group `G` of any degree, not only for a
     2-closed one, and the conjugating elements are in `G`;
   - minimal means minimal for this order among subgroups, as in step 2 of the proof;
   - the chain has prime steps, with the largest prime at the smallest blocks.

   Every result of section 2.5 depends on this point.
2. **Jones 2002, Theorem 1 (p. 403):** the exact list for composite degree. Sections 3 and 5 use it; the main
   result does not.
3. **DMMS Proposition 3.5 (p. 6)**, only if the route of section 6 is wanted: which of its cases occur for
   a primitive group of degree `4k'` containing a regular `Z_{4k'}`.

*Settled.* The regular cyclic subgroups of a group between `PGL(d, q)` and `PΓL(d, q)` need not be conjugate in
it (`PΓL(2, 8)`, section 4).

## 9. What was refereed

One adversarial referee read an earlier form of this note and found no gap. Its verdict:
- `DihedralStep (4p)`, `p ≥ 5` prime: proved, with Sylow's theorem alone;
- `DihedralStep 12`: proved, given the list of primitive groups of degree 12 that contain a 12-cycle and the two
  computations;
- Lemma A, Corollary A1, Theorem B, Theorem C, Lemma D and Theorem D hold.

*Recomputed by the referee:* `small` (`n = 4, …, 10`), `w12` (also with separate code, on all 6912 12-cycles: 6912
of 6912) and `pgl`. It also searched, with its own code, for a counterexample to `(M_n)` with `h ∈ ⟨C, C'⟩` on
`n` = 12, 15, 16, 18, 20, 24, 27, 30, 36, 40, 60 and 84: no decided case failed, and many were capped from 15 up.

*Written in after that read, so not refereed in this form:*
- Theorem E (section 2.3): the deduction from Muzychuk's Theorem 4.9, spelled out here; and sections 2.4 to 2.6;
- the argument for `H ≥ A_k` in section 4;
- the proof of Statement W (section 5): the referee proposed its outline, and nobody has refereed it.
