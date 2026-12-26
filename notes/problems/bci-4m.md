# BCI for `n = 4m`: a proof on paper by the uniform route, given Muzychuk's Theorem 4.9

The last family of the conjecture of [`bci-note-clocks.md`](bci-note-clocks.md): `n = 4m` with `m` odd,
squarefree, with at least two primes (60, 84, 132, 140, …). `4p` is proved in Lean (`isBCI_fourP`), and
every squarefree `n` given the dihedral step (`isBCI_of_dihedralStep`, route in
[`bci-2m-uniform-route.md`](bci-2m-uniform-route.md)). This note runs that route with `Z_4` in place of
a prime level.

**Status.** `Z_{4m}` is BCI for `m` odd squarefree, **on paper, given one cited theorem**: Theorem 4.9 (p. 603)
of M. Muzychuk, "On the isomorphism problem for cyclic combinatorial objects", Discrete Math. 197/198
(1999), 589–606, which rests on the classification of finite simple groups through its Theorem 1.8. The
theorem enters only through two forms of the dihedral step, which this note takes as hypotheses:
- **(H1)** `DihedralStep (4d)` for `d | m`, `d > 1`;
- **the squarefree dihedral step** for the divisors of `2m` that are neither 1 nor prime, the hypothesis
  of `isBCI_of_dihedralStep`. It is needed for the periodic chords, which reduce to the divisors `d` and
  `2d`.

[`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md) deduces both, and `DihedralStep N` for every `N`, from
Muzychuk's theorem (Theorems B and E there). It also proves (H1) with no citation for `4p` (12 by an
exhaustive computation), and whenever `N` is below the square of its largest prime. For the even divisors our Lemma 4.1 of
[`bci-210-proof.md`](bci-210-proof.md), and for the odd ones DMMS Theorem 5.4, remain as a second route.

With the squarefree theorem and the "only if" half, both in Lean, this proves the whole conjecture **on
paper, given Muzychuk's Theorem 4.9** (`bci-4m-dihedral-step.md`, section 2.5).

One adversarial referee read the whole note and found no mathematical gap. Three repairs were written in
after that read; a second referee checked them and found them correct (section 11). The dihedral step was read
by two referees, its deduction from Muzychuk's theorem (Theorem E of the other note) by the second. The
statement of the cited theorem is to be compared with the print (section 2.3 of the other note). Nothing of
the case `4m` with two primes or more is in Lean.

**How to read the note.** Sections 2–4 run the route with `Z_4` as the first (coarsest) level. They were
first written around **Lemma M** (section 3): at the level `Z_4` the translations of `c'` on note classes
and on block classes agree. Lemma M is **false** (section 9.1: on 20, and on 60 with the chord and its
complement both connected). What the route needs is the weaker **M\***, proved in section 9.3: if the two
translations differ, `G` holds a uniform flip, and conjugating by it makes them equal. So there is no
hypothesis (H2) any more. The parts on Lemma M are kept as a record, with pointers to section 9.

Each statement is marked **[proved here]** (full proof below), **[computed]** (what and how much),
**[carried over]** (the Lean statement or paper proof of the `2m` route applies with the change said),
or **[open]**.

## 1. Setting and notation

As in `bci-2m-uniform-route.md`. `A ⊂ Z_n` a chord, its web: notes `x`, blocks `y`, `x ~ y` iff
`y − x ∈ A`. `G` the side-keeping automorphisms of the web, `t` adding 1 on both sides. Babai's form:
`n` is BCI when for every chord every cyclic subgroup of `G` regular on notes and on blocks is
conjugate in `G` to `⟨t⟩`.

Coordinates (Chinese remainders): `Z_n = Z_4 × Z_{p_1} × ⋯ × Z_{p_k}`, `p_1 < ⋯ < p_k` the primes of `m`,
`y_0 ∈ Z_4` the **level 0**. `E_0 ∈ Z_n` is `1` modulo 4 and `0` modulo `m`; `2E_0 = 2m`. The *class*
of a point is its `y_0` (its residue mod 4). For a chord the *rows* at level 0 are
`A_d = {v ∈ Z_m : (d, v) ∈ A}`, `d ∈ Z_4`; a row has the *parity* of `d`. `M_i = 4 p_1 ⋯ p_{i−1}` is the
number of `i`-fibres of a side; `N*_l`, `H_l = ⟨N*_l − N*_l⟩ ≤ Z_{M_l}`, `ρ_l`, `Φ_x = t^x c'^{−x}`, Lemma
S, Lemma T, Lemma Tr, Lemma Q, (F1)–(F7) as in the uniform route and in
`bci-2m-class-step-uniform.md`. A subgroup of `Z_{M_l}` is still a product of subgroups of the
coordinates (the orders are coprime), but its `Z_4`-part is `0`, `2Z_4` or `Z_4`: write `h_l` for the index
`|Z_4 / (H_l ∩ Z_4)| ∈ {1, 2, 4}`.

A uniform map now means: at level 0 a map `y_0 ↦ ±y_0 + b` (an element of `D_4 = Hol(Z_4)`), at each odd
level affine with a non-zero multiplier, coefficients depending on the coarser coordinates (`y_0`
included).

**Two reductions** [proved here].
- *Aperiodic.* `isBCI_of_aperiodic` (`BCIOfNormalForm`) is stated for any `n`: periodic chords reduce
  to the divisors. The divisors of `4m` are `d`, `2d`, `4d` (`d | m`), covered by the squarefree theorem
  or by induction on `m`.
- *Connected.* If `A − A` generates a proper subgroup `H` of index `e`, the web is `e` disjoint copies
  of the web of `A − a ⊂ H ≅ Z_{n/e}`. A web isomorphism carries components to components, so `B − B`
  generates a subgroup of the same index, which is `H`; the component of note 0 gives an isomorphism
  of the webs of `A − a` and `B − b` on `Z_{n/e}`, and BCI there gives a unit `u` of `Z_{n/e}`, which
  lifts to a unit of `Z_n`. (Jin–Liu, Eur. J. Combin. 31 (2010), Lemma 2.8, p. 1259, as quoted in
  `bci-note-clocks.md`, is the general form.) It was made for
  Lemma M, which fails for disconnected chords (on 12, `{0, 2}`, `{0, 2, 4, 6}`, all inside the even
  notes).

*Remark: the second reduction is correct but not needed.* The complement has the same web group and the
same rows up to complement, and BCI holds for `A` exactly when it holds for `Z_n \ A`, so one may also
assume `Z_n \ A` connected. But Lemma M is false even then, from 60 on (section 9.1), and its replacement
9.3 uses neither connectedness; nor does the rest of the route, which in Lean assumes only that `A` is
aperiodic. So the proof assumes `A` aperiodic, and nothing else; "connected" matters only in the
statements about Lemma M (sections 3, 6 and 9.1).

## 2. From chords to the normal form

**2.1 The chain** [carried over, given (H1)]. The two dihedral groups `R = ⟨t, d⟩`, `R' = ⟨c', σ⟩` of
order `8m` on the `8m` points, with the same sides, as in step 3 of the uniform route. Apply the
dihedral step to `N = 4m` (largest prime `p_k`, odd), then to the quotient `D_{8m/p_k}` with `p_{k−1}`,
and so on. The last step used is `DihedralStep (4p_1)`: with `ℓ = p_1` it makes the orbits of `t^4` and of
the conjugate of `c'^4` equal, which are directly the classes mod 4, four blocks on each side.

*The Lean statement needs a small generalisation.* `exists_chain` (`BCIBlockChain`) assumes that every
level is prime (`hpr`) and that the levels increase (`StrictMono p`). With 4 as first level both fail: 4 is
not prime, and `4 > 3` when `3 | m`. Its proof uses them in two places only, at a level `l ≥ 1` (it never
applies the step at level 0):
- `hdiv`: `cnt (l+1) / p_l = cnt l`, which needs `p_l > 0`; the step itself needs `p_l` prime, for `l ≥ 1`;
- `hmax`: every prime of `cnt (l+1) = 4 p_1 ⋯ p_l` is at most `p_l`. The primes are 2 and `p_1 < ⋯ < p_l`, all
  at most `p_l` since `p_l` is odd. (Lean's proof reads each prime off a prime level; for the level 4 one
  says instead that a prime dividing 4 is 2.)

Both facts stay true, so the chain holds with first level 4; this version is not written in Lean.

**(H1) DihedralStep (4d).** Two regular dihedral groups of order `8d` on one set, the cyclic halves
with the same two orbits; `ℓ` the largest prime of `d`. Some `g` in the group they generate makes the
orbits of the subgroups of order `ℓ` of the two cyclic halves equal.

*Where it is used.* For an aperiodic chord on `4m` the chain uses it at `N = 4 p_1 ⋯ p_l`, `l = 1, …, k`, with
`ℓ = p_l`, and nowhere else; the periodic chords, through the divisors `4d`, use it at the same kind of `N`
for the primes of `d`. So:
- `l = 1` is included: `DihedralStep (4p)`, `p` prime, is needed (proved in `bci-4m-dihedral-step.md`: Corollary
  A1 for `p ≥ 5`, Theorem C for `p = 3`). That `Z_{4p}` is BCI
  (`isBCI_fourP`) does not supply it: that theorem is about chords, this one about any two dihedral groups;
- `DihedralStep 4` is never used;
- `DihedralStep 12` is used whenever `3 | m`, since then `p_1 = 3`.

*Status:* **proved given Muzychuk's Theorem 4.9**, for every `N`, in
[`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md) (Theorems B and E). The rest of this paragraph is the
earlier assessment, by the route of DMMS, kept as a record. There (H1) is not a cited
result. As the notes quote DMMS Definition 2.6 (arXiv:2602.08802, p. 4), the family `𝓡` holds
`Z_n × R_2` (direct) and `Z_n ⋊ ⟨y⟩` with `⟨y⟩` cyclic of order 2, 4 or 8, `n` odd. `D_{8d}` is neither:
its Sylow 2-subgroup is `D_8`, not cyclic, and it is not a direct factor (the reflections invert
`Z_d`). So, as for `D_{4m}`, the step would be an adaptation of their Theorem 5.4 (pp. 12–15), as Lemma
4.1 of `bci-210-proof.md` adapts it to `D_{4m}`. Running that adaptation for `D_{8d}`, the cases change:
- the sides are still a block system of `⟨R, R'⟩` (the key lemma), so a minimal block system lies inside
  the sides or has blocks of size 2 crossing them;
- inside the sides a block stabiliser in `R` lies in the cyclic half `Z_{4d}`: block sizes `2`, `4` and
  `4k` now occur, where for `D_{4m}` the sizes `4, 8, 16` never did;
- blocks of size 2 inside the sides (pairs `{y, y + 2d}`): the quotient is `D_{4d}`, covered by Lemma
  4.1 itself; blocks of size 4 (the orbits of the subgroup of order 4): the quotient is `D_{2d}`, in DMMS's
  family, size `2d ≠ 12, 24`;
- the return from a quotient uses that a Sylow `ℓ`-subgroup has orbits of size `ℓ` on blocks of size
  `jℓ`, which needs `jℓ < ℓ²`: blocks of size `4ℓ` need `ℓ ≥ 5`. **It fails for `ℓ = 3`, that is
  `d = 3`, `N = 12`, 24 points**, which is DMMS's excluded size 24. So `DihedralStep 12` needs its own
  proof (a finite statement about subgroups of `Sym(24)`; a candidate for an exhaustive computation),
  and is used exactly when `3 | m`.

*Tested* [computed]: `scripts/dihedral_step_check.js`'s sampler, run for `N` = 12, 20, 28, 44, 60, 84
(3000, 3000, 3000, 1500, 1500, 800 block-like samples): no failure; decided 1943, 754, 547, 299, 289,
163, the rest given up at the orbit cap. A sample, not a proof.

**2.2 Sylow at the level `Z_4`** [proved here]. Let `L` be the stabiliser in `G` of the fibre systems
given by the chain. `t_2 = t^{E_0}` (adding `E_0`) and `c'_2 = c'^{E_0}` have order 4 and lie in `L`. Conjugate
in `L` so that `c'_2` lies in a Sylow 2-subgroup `P` of `L` containing `t_2`. The image of `P` on the four
note classes is a 2-subgroup of `Sym(4)` containing the 4-cycle `t̄ : y ↦ y + 1`. It lies in a Sylow
2-subgroup of `Sym(4)` containing `t̄`, and there is one: the three Sylow 2-subgroups are dihedral of
order 8 and each holds exactly one of the three pairs `{a, a^{−1}}` of 4-cycles. That subgroup is
`D_4 = {y ↦ ±y + b}`, whose elements of order 4 are `y ↦ y ± 1`. `c'_2` acts on the classes as `c'` does
(`E_0 ≡ 1 mod 4`, and `c'^4` fixes every class), with order 4 since `c'` is regular. So **`c'` acts on the
note classes by `y_0 ↦ y_0 + r` and on the block classes by `y_0 ↦ y_0 + r'`, `r, r' ∈ {1, 3}**. The
same holds at any level with prime 4-part: the Sylow 2-subgroup of `K_X` containing `g` is unique (a
Sylow 2-subgroup of `∏ Sym(4)` containing `g` projects into the unique `D_4` containing each `g_F`), and
its normaliser in `Sym(4)` is `D_4` itself; here only level 0 is needed.

Where 4 ∥ `n` is used: for `Z_8` the Sylow 2-subgroup of `Sym(8)` containing an 8-cycle has order 128 and
holds non-affine 8-cycles, and even `Hol(Z_8)` holds regular non-translations `y ↦ 5y + b` (`b` odd). The
Babai failures on 8, 16 and 24 are of that kind (section 6.4).

**2.3 Sylow at the odd levels** [carried over]: `exists_affine_level`, `exists_uniform_of_layered`
unchanged; the conjugations fix every class, so the level-0 form of 2.2 survives.

After 2.1–2.3, **`c'` is uniform, regular, with level-0 translations `r` (notes) and `r'` (blocks)**.

## 3. The level `Z_4`: Lemma M

The level step at level `i` needs `Good A i c'`: `c'` acts as `+1` on the coordinates before `i`. At
level 0 that is: `r = r'` (then a power `c'^u`, `u ≡ r^{−1} mod 4`, `u ≡ 1 mod m`, gives `+1`). For a prime
level 0 this is automatic or is 6.2\*\_0; here it is not.

**Lemma M** [false, section 9.1]. *Let `A` be aperiodic and connected on `Z_{4m}`, `m` odd squarefree, and `c' ∈ G`
regular and uniform. Then `r = r'`.*

Weaker and sufficient (**M\***): *or `G` holds a uniform flip, an element acting on note classes by
`y_0 ↦ y_0 + b` and on block classes by `y_0 ↦ −y_0 + b'`* (conjugating by it turns `r'` into `−r' = r`).
When BCI holds for `A`, M\* holds, and M is then equivalent to "`G` has no flip": a conjugator from a
mixed `c'` to `t` keeps the classes (it carries the orbits of `c'^4` to those of `t^4`) and must have
opposite signs on the two sides.

**3.1 Why the prime-level proof stops.** If `r ≠ r'` then `r' = r + 2`. `c'` carries the pair (note
fibre, block fibre) at position `d` to one at position `d + (r' − r)` in the `Z_4`-coordinate, so by Lemma T
(`nstar_map_iff`) **`2Z_4 ⊆ H_l` at every odd level `l`** [proved here; `N*_l ≠ ∅` as `A` is aperiodic].
For a prime `p_0` the same argument gives `Z_{p_0} ⊆ H_l`, then Lemma Theta makes the power `c'^{E_0}`
unitriangular, and Lemma S ends the proof. Here only `2Z_4` is known, and the power `c'^{2E_0}` adds 2 on
both sides: Lemma S says nothing. This is "non-zero, so invertible" failing for `2 ∈ Z_4`.

**Proposition 3.2 (Lemma M when every level sees both parities)** [proved here]. *If for every odd
level `l` some row of each parity is not constant in `y_l` (equivalently `Z_4 ⊆ H_l`, given 3.1), then
`r = r'`.*

*Proof.* Suppose `r' = r + 2`. Let `w = c'^{E_0}`: it adds `r` to `y_0` on notes and `r'` on blocks.
- 6.2\*\_l holds at every odd level `l` (`rho_eq_of_nstar`: its proof uses Lemma S at level `l` and Lemma
  Theta at later odd levels only, with `δ` such that `δ·1` lies in the coordinate `Z_{p_l}`; uniform and
  regular is all it assumes; the `Z_4`-coordinate only enlarges the positions).
- `E_0 · 1 = (1, 0, …, 0) ∈ Z_4 ⊆ H_l`, so `w` has multiplier 1 at level `l` (`mu_pow_eq_one_of`), at every
  odd level.
- Write a point as `(s, v)`, `s = y_0`, `v ∈ Z_m`: `w(s, v) = (s + r, α_s v)` on notes, `(s + r', β_s v)` on
  blocks, with `α_s`, `β_s` uniform maps of `Z_m` of multiplier 1 at every level. These form a group of
  odd order (its order is a product of the `p_l`). Lemma S (`slice_add_eq`, stated for any finite
  commutative `q`-group of layers, here `Q = Z_4`, `q = 2`) gives `A_d = A_{d + r' − r} = A_{d+2}` for every
  `d`, that is `A + 2m = A`, against aperiodicity. ∎

**3.3 The remaining case.** Call an odd level *even-only* if every non-constant row there has even
`d`, *odd-only* likewise; a level is neither exactly when `Z_4 ⊆ H_l` (given `2Z_4 ⊆ H_l`). Proposition 3.2
is the case with no one-parity level.

**Proposition 3.4 (one parity at a time)** [proved here]. *If `r ≠ r'` and no level is odd-only, then
`A_1 = A_3` (the odd rows are `2m`-periodic); if no level is even-only, `A_0 = A_2`.*

*Proof.* `w` keeps the parity of rows (it moves `d` by 2), so it is an automorphism of the web of
`A_odd = A ∩ (1 + 2Z_n)`. The levels this web sees are those where an odd row is not constant: with no
odd-only level these are levels with `Z_4 ⊆ H_l`, where `w` has multiplier 1 (proof of 3.2; the multiplier
is computed from the components of `A`, which is what `mu_pow_eq_one_of` uses). Lemma S in the form
`eq_of_row_shift` uses only the seen levels (the layer maps are replaced by the identity at the others,
`layerFun`), so the proof of 3.2 gives `A_odd + 2m = A_odd`. The even case is the same. ∎

So a counterexample to Lemma M needs a level of each kind, or a one-parity level whose own parity
rows are moved by `w` with a multiplier of even order. What is missing is exactly the class step at
those levels: the 2-part of `ρ_l` may differ between the components of the two parities, and the
elements that would correct it (`Φ_x` with `x` odd) do not fix the block fibres while `r ≠ r'` (they move
block classes by `2x`). That is the circle to break.

**3.5 For `n = 4p`.** There is one odd level; a one-parity level means: all split classes of `A` (classes
mod 4 that `A` meets without filling) have one parity. That is the case `isBCI_fourP` treats apart:
one split class (the endgame of `qp`, `ZMod 4` DCI) or two at distance 2 (`affineEquiv_of_twoSplit`, the
even notes reduce to `2p`). The `4p` proof works on notes only, through the block-keeping group, and
removes the 2-part with `conj_four` after the `p`-part is a translation; in that one-sided form a mixed
`r ≠ r'` cannot survive once the note side is a translation. It does not run level by level, which is
why it has no Lemma M.

**3.6 The same obstruction seen with `Z_4` split** into two `Z_2` levels (`y_0 = e + 2h`). Then `c'` is
uniform at both, agrees with `t` at `e` (`+1` on both sides) and acts at `h` by `h ↦ h + τ(e)`, with
`τ = (0, 1)` for `+1` and `(1, 0)` for `+3`. The class step at `h` is trivial (`Z_2^×` is trivial) and 6.2\*
holds (`ρ_h = 1` on both sides); the step that fails is **equal translations**, which conjugates by
`(∏_{x<M} Φ_x)^b` with `bM ≡ 1 mod p`: here `M = 2 = p`. The two cocycles `τ_N ≠ τ_B` differ by a
coboundary, whose solution is the map `y_0 ↦ −y_0` on blocks: a flip. So the split placement fails at the
same place, and asks the same thing (M\*).

## 4. The odd levels, with `Good A i c'` at level 0

From here on `c'` acts as `+1` on `y_0`, notes and blocks.

**4.1 6.2\*, Lemma Theta, Lemma S, Lemma T, twins** [carried over]: all at odd levels; the
`Z_4`-coordinate enters only through positions.

**4.2 Lemma Tr** [carried over]. For `ℓ` odd nothing changes. For `ℓ = 2` use `exists_average`
(`BCIClassStep`) as it stands: it takes a factorisation `s·K = M_i` with `K` prime to `ℓ`, and makes the
wanted power of `ρ` periodic with period `s`. Its `ℓ` need not be prime. Take
- `ℓ = 2^a`, the 2-part of `p_i − 1`, and the exponent `(p_i − 1)/2^a`, which is odd: that power of `ρ` carries
  exactly the 2-part `ρ_2` (the hypothesis, `ρ^{p_i − 1}` constant, is Fermat's);
- `s = 4`, `K = M_i/4 = p_1 ⋯ p_{i−1}`, odd.

After the conjugation `ρ_2` is a function of the position modulo `4Z_{M_i}`, that is of its
`Z_4`-coordinate (for a block fibre, of the position minus `e_0`). The new `c'` is still regular, uniform and
in `G`, so by 6.2\*\_i `ρ` is constant on the components, the cosets of `H_i`. `H_i` is a product of
coordinate subgroups, so `ρ_2` is a function `f` of the `Z_4`-coordinate **modulo `H_i ∩ Z_4`**.
- `h_i = 1` (`Z_4 ⊆ H_i`): `f` is constant, and the 2-part is done.
- `h_i ∈ {2, 4}`: `f` has `h_i` values, and 4.3 makes it constant.

Take the prime 2 first; the odd primes of `p_i − 1` then follow, one at a time, as in the `2m` route.

*(An earlier form quoted Lemma Tr (a) for `h_i = 1` and a variant (b′), an average over the multiples of
`h_i`, otherwise. In the paper text, (a) asks that `ℓ` does not divide the index `c = [Z_{M_i} : H_i]`,
which is odd when `h_i = 1`; but the case of the Lean proof without a second step asks that `ℓ` does not
divide `M_i`, and `2 | M_i`. The form above needs neither. The script of 6.6 runs the earlier form.)*

**4.3 Lemma Q in two stages** (`ℓ = 2`) [proved here, as a variant of Lemma Q whose steps are reused].
Pieces `P_r` are the `i`-fibres whose position (minus `e_0` for blocks) has `Z_4`-coordinate `r`. Lemma Q
of the `2m` text uses, on `P_r`, the 2-part `ξ_r` of `Φ_{x_r}` with `x_r` of `Z_4`-coordinate `r`, and step 2
needs `x_r ∈ H_l` at every level `l` seen by a within row and a between row; such a level holds the
`Z_4`-difference of the two rows in `H_l`, which may be 2 only, and then `x_1, x_3 ∉ H_l`. Two stages:
- *Stage 1* (only if `h_i = 4`). Map on `P_2`, `P_3`: `ξ` the 2-part of `Φ_{2E_0}`; on `P_0`, `P_1`: the identity.
  *Within* rows: `Z_4`-difference 0; *between*: the others (each joins different components, as
  `H_i ∩ Z_4 = 0`, so is constant in `y_i` by (F6)). `Ψ` copies `ξ` at `y_i` and at the levels seen by
  within rows only, and is the identity elsewhere. A level seen by a within row and a between row has a
  non-zero `Z_4`-difference in `H_l`, so `2Z_4 ⊆ H_l` and `2E_0 ∈ H_l`: steps 2–4 of Lemma Q go through for
  `ξ`. A row of non-zero difference may join two pieces carrying the same map (`P_2 → P_3`): `Ψ` is the
  identity at every level it sees on both ends, and it is constant in `y_i`, so the edge is kept. The
  multiplier on `P_r`, `r ∈ {2, 3}`, is `f(r − 2)/f(r)`: afterwards `f(r) = f(r + 2)`.
- *Stage 2.* Pieces by the parity of the `Z_4`-coordinate; map on the odd piece: the 2-part of `Φ_{E_0}`.
  Within rows: even difference; between: odd difference (they join different components, since
  `H_i ∩ Z_4 ⊆ 2Z_4` when `h_i ≥ 2`). A level seen both ways has an odd `Z_4`-difference in `H_l`, so
  `Z_4 ⊆ H_l` and `E_0 ∈ H_l`. Afterwards the 2-part of `ρ` is constant.

Steps 3 (`(T_P)`, `(I_P)`), 5–8 of Lemma Q concern odd levels and the rows' periods, and are used as they
stand.

**4.4 Equal translations, next level** [carried over]: `b M_i ≡ 1 (mod p_i)` exists, `M_i = 4 ∏_{j<i} p_j`
being prime to `p_i`; the power that makes `c'` act as `+1` below `i + 1` is chosen prime to `n`.

**4.5 Conclusion** [carried over]. After the last level a power of `c'` prime to `n` is conjugate to `t` in
`G` (`exists_conj_pow_eq_shift`), and Babai's criterion gives BCI for `A`.

**Theorem (conditional)** [on paper]. *Let `m` be odd squarefree. `Z_{4m}` is BCI if*
- *(H1) the dihedral step holds for every `N = 4d`, `d | m`, `d > 1`, and*
- *the dihedral step holds for the divisors of `2m` that are neither 1 nor prime (the hypothesis of the
  squarefree theorem: the cited theorem for the odd ones, Lemma 4.1 of `bci-210-proof.md` for the even
  ones).*

If `c'` is mixed (`r ≠ r'`) after 2.3, conjugate first by the flip of section 9.3; then sections 4.1–4.5 apply.

## 5. The three placements of `Z_4` (item asked: which makes the level step work)

| Placement | Chain | Sylow | 6.2\* at `Z_4` | Class step / equal translations | Verdict |
|---|---|---|---|---|---|
| (a) first (coarsest) | the chain from the largest prime ends there by itself | `D_4`: translations (2.2) | replaced by M\* (9.3) | fine (4.2–4.4) | **works, given (H1)** |
| (b) last (finest), fibres `x + mZ_n` | needs blocks of size 2 and 4 first: not what the dihedral step gives (largest prime) | fine (`D_4` per fibre, normaliser `D_4`) | **fails**: rows can be 2-periodic without being constant, and then `ρ` differs by 2 across them (computed, 6.2) | multipliers `±1` | breaks at 6.2\* |
| (c) split `2Z_4 < Z_4` at the top | as (a) | fine | fine | equal translations fail at the second `Z_2` (`M = 2 = p`, 3.6) | asks for M\*, as (a) |

## 6. Computations

Scripts (each run under 5 minutes): `scripts/bci_4m_classes.js`, `scripts/bci_4m_last_level.js`,
`scripts/bci_4m_negative.js`, `scripts/bci_4m_piecewise_flip.js`, `scripts/bci_4m_end_to_end.js`. Web
groups come from `scripts/bci_web_aut.js`.

**6.1 Regular elements on the classes mod 4** (`bci_4m_classes.js`) [computed]. For each chord, every
regular element of `G` (listed, or 20000 random elements of `G` when `|G| > 10^5`), classified by its
action on note classes / block classes: translation `T_r`, or a non-affine 4-cycle (before the Sylow
step of 2.2, which turns these into translations). Counted too: flips (of either orientation: notes translated and
blocks negated, or the reverse), and `M2` elements (fixing every
note class, moving block classes by 2).

| `n` | chords (connected, aperiodic) | regular elements with `T_r` on notes, `T_{r'}` on blocks, `r ≠ r'` | flips |
|---|---|---|---|
| 12 | all 973 (holding 0, at most 6 notes) | 0 | 0 |
| 20 | 400 structured samples | 0 | 0 |
| 28 | 200 | 0 | 0 |
| 44 | 300 | 0 | 0 |
| 60 | 159 (groups sampled when large) | 0 (but see 9.1: they exist) | 0 (they exist) |
| 84 | 13 | 0 (they exist) | 0 (they exist) |

`M2` elements do occur on connected chords (12: `{0, 2, 3, 5}`, `|G| = 48`; 20: `{0, 5, 6, 11}`; 60: 15 seen),
so the stronger "`G` has no element of class action (identity, `+2`)" is false; Lemma M needs regularity.
Disconnected chords on 12 do have mixed regular elements and flips, hence the second reduction of section 1.

**6.2 `Z_4` as the last level** (`bci_4m_last_level.js`) [computed]. On 12, all 973 connected aperiodic
chords: of the regular elements that keep the 4-point fibres and act on them by maps in `D_4`, 2736 have
`ρ` (what `c^m` adds on a fibre) different on a note fibre and a block fibre joined by a non-constant
row, and every such row is 2-periodic, as Lemma S predicts (example `{0, 1, 6}`). On 20, `{0, 1, 10}`: 1920
such elements. This is placement (b) failing at 6.2\*.

**6.3 Lemma M fails on 24 and 36** [computed, `bci_4m_classes.js 24 mix150`, `36 mix150`, seed 4]. On 24,
`{0,1,3,6,7,9,12,15,17,18,21,23}`, `|G| = 768`: 16 regular elements with `r ≠ r'`, and flips; one flip
translates each class mod 4, by amounts differing by 4 in the `Z_8`-coordinate (`scripts/bci_4m_piecewise_flip.js 24`
finds 1680 connected aperiodic chords with such flips). On 36,
`{0,1,2,6,8,12,14,18,20,24,26,30,31,32}`: mixed regular elements and flips, the flip's shifts differing by
elements of `3Z_9`. Both note clocks are not BCI anyway; what this said is that a proof of Lemma M had to
use `8 ∤ n` and `m` squarefree (the "half twin" by 4 in `Z_8` and the slide by `3Z_9` are what these flips
are made of).

**6.4 Negative controls** (`bci_4m_negative.js`) [computed, all of `G` listed]. The regular elements
not conjugate to `t` in `G` (Babai failures), with their actions mod 2 | mod 4 | mod 8:

| chord | failures | action |
|---|---|---|
| 8: `{0,1,2,5}` | 1 | `+1/+1` \| `+3/+3` \| `5x+3 / 5x+3` |
| 8: `{0,1,3,4}` | 1 | `+1/+1` \| `+3/+3` \| `5x+3 / 5x+7` |
| 16: `{0,1,2,9}`, `{0,3,5,8}` | 1 each | `+1/+1` \| `+3/+3` \| `+7/+7` (the failure is mod 16) |
| 16: `{0,1,2,5,8,10}` | 8 | mod 4 equal translations; mod 8 `5x + b` on both sides |
| 24: `{0,1,2,13}`, `{0,5,7,12}` | 1 each | as on 8 |

In every failure the two sides agree mod 4 (Lemma M's conclusion holds there); the failure is a regular
affine non-translation `5x + b` mod 8, or lies mod 16. On 8 and 16, no connected aperiodic chord at all has
a mixed regular element (`bci_4m_classes.js 8 all`, `16 all` with `CONN=1`). So the step that fails for
`8 | n` is the Sylow step of 2.2 ("a regular element of the 2-level is a translation"), not Lemma M.

**6.5 Flips that translate each class mod 4** (`bci_4m_piecewise_flip.js`) [computed]. Every such map
with `a_0 = 0` on 12, 20, 28, 36 (`m^7` maps): no connected aperiodic chord kept by one (36: none of this
form, though 36 has flips of another form). 60: 2·10⁶ random maps of 15⁷ ≈ 1.7·10⁸; 84: 10⁶ of 21⁷: none.
Calibrated on 24 (1680 chords found). A narrow family: flips need not translate each class.

**6.6 The odd levels end to end** (`bci_4m_end_to_end.js`, seed 1, 240 s each) [computed]. `c'` is built
uniform with equal level-0 translations (assumed; section 9.3 gives them), chords as unions of difference classes of
`⟨t, c'⟩`; the script runs the level step of section 4 and checks each conjugator edge by edge and
`c' = t` at the end.

| `n` | instances | Lemma Q active, `ℓ = 2`, `h_i = 4` (both stages) | same, `h_i = 2` | odd `ℓ` active | failures |
|---|---|---|---|---|---|
| 60 | 254,270 | 27,985 | 6,279 | — | 0 |
| 84 | 150,929 | 14,381 | 3,704 | 10,089 | 0 |
| 140 | 68,532 | 9,193 | 1,955 | — | 0 |
| 420 | 7,110 | 1,102 | 302 | 581 | 0 |

Controls (60, 40 s): skipping stage 1 fails 3761 times (the 2-part of `ρ` not constant); the one-stage
Lemma Q with pieces in `Z_4` and `x_r = rE_0` fails 125 times (`ξ_1` moves a level seen both ways, where
`H_l ∩ Z_4 = 2Z_4`). Limits: `c'` is a conjugate of `t` by construction; the chain, the Sylow steps and
Lemma M are not run.

A generator of mixed `c'` as conjugates of `t` by uniform maps with a flip at level 0 (not kept) found no
connected aperiodic chord on 12–84, but it also found none on 24 and 36, where they exist: it says nothing.

## 7. The route before section 9, and what to check in the papers

*The part on Lemma M is superseded by section 9. Of the list on the papers, only point 5 still bears on the
result, in the form given in `bci-4m-dihedral-step.md`, section 8; points 1 to 4 concern the DMMS route, no
longer needed for (H1).*

**Most promising route:** placement (a), sections 2–4, with **Lemma M** as the one new lemma at the 2-part,
and (H1) as the cited one. By Propositions 3.2 and 3.4, the open case of Lemma M is:

> *`A` connected, aperiodic on `Z_{4m}`, `m` odd squarefree; `c' ∈ G` regular, uniform, with level-0
> translations `r` on notes and `r + 2` on blocks; some odd level is seen only by rows of one parity.
> Show this is impossible (or that `G` holds a uniform flip).*

A natural attack: the class step at the one-parity levels for the subgroup `⟨t^2, c'^2⟩` (which agree on
`y_0`, both adding 2), with only even `x` in `Φ_x`, then 3.4 on both parities. The end point is then
elementary [proved here]: *if `c'^2 = t^2` and `c'` has level-0 translations `1` and `3`, then on even
notes `c'` is `x ↦ x + o_N`, on odd notes `x ↦ x + 2 − o_N`, likewise on blocks with `o_B`, and keeping the
web forces `A_ev` to have the period `o_B − o_N` and `A_odd` the period `o_B + o_N − 2`, both `≡ 2 mod 4`;
`m` times either is `2m`, so `A + 2m = A`.* What is not done is reaching `c'^2 = t^2` with conjugators in
`G` that keep the level-0 form.

**Statements to check in the papers.**
1. DMMS, arXiv:2602.08802, Definition 2.6 (p. 4): confirm that `D_{8d}` (Sylow 2-subgroup `D_8`) is
   outside `𝓡`, and whether any other result there treats regular groups with Sylow 2-subgroup `D_8` or
   with a cyclic subgroup of index 2 whose 2-part has order 4.
2. DMMS Proposition 3.5 (p. 6): whether it assumes squarefree degree; the adaptation to `D_{8d}` meets
   primitive block groups of degree `4k`.
3. DMMS Theorem 5.4 (pp. 12–15), Case 2 (p. 14), where `|Aut(R_2)|` prime to `n` is used for blocks of
   size 4, 8, 16: with `R ≅ D_{8d}` blocks of size 4 inside the sides occur; what exactly is needed there.
4. DMMS Lemma 4.5 and the exclusion of 12 and 24 blocks in Theorem 5.4: what fails at 24 points, to
   decide whether `DihedralStep 12` can hold as stated (it is used when `3 | m`).
5. Muzychuk 1999 (Discrete Math. 197/198), Lemma 4.8 (p. 602) and Theorem 4.9 (p. 603): that they apply to
   two regular cyclic groups of order `4m` (the crossing case, blocks of size 2), giving a common block
   system with blocks of size the largest prime.

## 8. Lean

Nothing written. The parts marked [carried over] need the Lean files generalised from
`Pt p = ∀ i, ZMod (p i)` with prime `p i` to one coordinate `ZMod 4`: uniform maps with level-0 part in
`D_4`, `Hsub` with a `Z_4`-part, `exists_chain` with first level 4 (2.1), and the two-stage Lemma Q (4.3).
`exists_average` keeps its form (4.2), but it is stated with every level prime, so it is to be proved again with
the level `Z_4`; and `slice_add_eq` is already stated for a commutative `q`-group of
layers. New: the flip of 9.3. (H1) would be a hypothesis, as the dihedral step is now, or both would follow
from the one hypothesis `CyclicStep` (`bci-4m-dihedral-step.md`, section 7).

## 9. Referee pass: Lemma M is false, M\* holds

### 9.1 Counterexamples to Lemma M [computed, and checked by hand]

*On 20, with `A` connected.* `A = {0,1,2,3,5,6,7,9,11,13,15,16,17,19}`: the odd rows are full, row 0 is
`{0, 1} ⊂ Z_5`, row 2 is `{1, 2} = −{0, 1} + 2`. It is aperiodic and connected, but its complement lies in
the even notes. `bci_4m_classes.js` lists all of `G` (`|G| = 800`): 40 regular elements with `r ≠ r'`, and
200 flips in the sense of section 3 (note classes translated, block classes negated); with the other
orientation as well (notes negated, blocks translated) 400, the number the script prints. So a repair of
Lemma M would also have to make the complement connected (it can: `G` and the rows are the same up to
complement).

*On `4p`, Lemma M holds for `A` and its complement connected* [proved here]. With one odd level,
Proposition 3.2 leaves the case where it is seen by rows of one parity only, say the even ones: then
`A_1`, `A_3` are each empty or all of `Z_p`. `c'` maps the edges between note class `s` and block class
`s + d` onto those between `s + r` and `s + d + r + 2`, so `|A_d| = |A_{d+2}|` and `A_1 = A_3`. If both are
empty, `A` lies in the even notes; if both are full, its complement does. The odd case is the same.

*From two primes on, it fails with both connected.* Take a prime `p | m`, `φ` the map of `Z_m` that
negates the `Z_p`-coordinate, `B ⊂ Z_{m/p}`, `S ⊂ Z_m`, `e ∈ Z_p`. Rows: `A_0 = S`, `A_2 = φ(S) + e`,
`A_1 = A_3 = Z_p × B`. Then `c'`: note `(s, v) ↦ (s + 1, φ(v) + a_s)`, block `(s, v) ↦ (s + 3, φ(v) + a_s + e)`,
with `a_{s+2} = a_s`, the `Z_p`-coordinates of `a_0`, `a_1` different and every other coordinate of `a_s`
equal to 1, is a regular uniform element of `G` with `r = 1`, `r' = 3` (a direct check of the four rows;
`c'^4` translates every coordinate of a class by a non-zero amount). Example on 60, `p = 3`:
`A = {0,1,6,9,10,11,14,16,19,21,29,30,31,39,40,41,44,48,49,51,58,59}`, aperiodic, `A` and its complement
connected; all of `G` listed (`|G| = 1440`): 48 regular elements with `r ≠ r'`, 360 flips in the
sense of section 3, 720 with the other orientation as well. Level 3 is seen
by the even rows only. The chords of this family were not reached by the samplers of 6.1. BCI is not
in doubt here: in every instance tried, the chord that `c'` defines (label the `c'`-orbit of note 0 and
block 0 by `0, 1, 2, …`) is an affine image of `A`.

So a proof of the `4m` case cannot go through Lemma M; it needs M\*.

### 9.2 Lemma C (a mixed element cannot centralise the odd part of `t`) [proved here]

*Let `u = t^{E_1}`, `E_1 ≡ 0 mod 4`, `E_1 ≡ 1 mod m`. If `g ∈ G` commutes with `u` and acts on the classes
by `+r` on notes and `+(r + 2)` on blocks, then `A + 2m = A`.*

*Proof.* The orbits of `u` are the classes, so `g(s, v) = (s + r, v + a_s)` on notes and
`(s + r + 2, v + b_s)` on blocks (it commutes with `v ↦ v + 1` on each class). The edges of row `d` give
`A_{d+2} = A_d + (b_{s+d} − a_s)` for every `s`, so these four shifts agree modulo `P_d`, the period group
of `A_d` in `Z_m`, and `4(b_d − a_0) ≡ Σb − Σa (mod P_d)`. `g^4` is the shift by `Σa` on notes and `Σb` on
blocks and lies in `G`, so `Σb − Σa ∈ P_d`. `P_d` has odd order (`m` odd), so `b_d − a_0 ∈ P_d` and
`A_{d+2} = A_d` for every `d`. ∎

The end point of section 7 (`c'^2 = t^2` and `c'` mixed) is the case `g = c'`, since `u` is a power of
`t^2`. Conversely, if the odd part `c'^{E_1}` of a regular `c'` is conjugate in `G` to a generator of `⟨u⟩`,
then (Sylow in the centraliser of `u`, as in 2.2, and Lemma C) `c'` is conjugate to an element with
`r = r'`: an equivalent target that does not mention `Z_4`. It is not needed below.

### 9.3 Proposition (M\*): a mixed `c'` gives a uniform flip [proved here]

Setting: `A` aperiodic on `Z_{4m}`, `m` odd squarefree, `c' ∈ G` regular and uniform with `r' = r + 2`.
Neither `A` nor its complement needs to be connected, so the second reduction of section 1 is not used.

*Parts and twins.* Split notes and blocks by parity: `EN`, `ON`, `EB`, `OB`. Even rows join `EN–EB` and
`ON–OB`, odd rows `EN–OB` and `ON–EB`. Let `P_ev`, `P_odd ≤ 2Z_n` be the even translations keeping
`A_ev = A ∩ 2Z_n` and `A_odd = A ∩ (1 + 2Z_n)`; `P_ev ∩ P_odd = 0` since `A` is aperiodic. Two notes of `EN`
have the same neighbours in `OB` exactly when they differ by an element of `P_odd` (the neighbours of
`x` there are `x + A_odd`), and the same neighbours in `EB` exactly when they differ by an element of
`P_ev`; likewise on the other three parts. So every element of `G` that keeps each of the four parts
keeps these four partitions, and the partitions into cosets of `Q = P_ev + P_odd` (their joins).

*Kinds of levels.* An odd level `l` is *B* (seen by rows of both parities) when neither `A_ev` nor
`A_odd` is invariant under the subgroup `C_l` of order `p_l`, *E* when only `A_odd` is (seen by even rows
only), *O* when only `A_ev` is. No level is invariant for both (aperiodic). The `Z_m`-parts are
`P_ev ∩ Z_m = ∏_{O} C_l`, `P_odd ∩ Z_m = ∏_{E} C_l`, so `Q` meets `Z_m` in `∏_{E, O} C_l`: the cosets of
`Q` on a side are read off from the class (modulo the `Z_4`-part of `Q`) and the coordinates at the B
levels. A B level has `Z_4 ⊆ H_l` (`N*_l` holds positions of both parities).

*Step 1: `w = c'^{E_0}` has multiplier 1 at every B level.* By (F2) the multiplier of `c'^x` on an
`l`-fibre `F` is `ρ_l(c'^x F)/ρ_l(F)` (only regularity is used). At a B level the number `c_l` of
`l`-components of a side is odd and divides `m`, hence `E_0`, so `c'^{E_0}` keeps every component, and
`ρ_l` is constant on components by 6.2\*_l. This is the first bullet of Proposition 3.2.

*Step 2: the element `h`.* `g = t^{−r E_0} w` lies in `G`, keeps the note classes and moves the block
classes by 2; so it keeps the four parts. It is uniform, with multiplier 1 at the B levels (Step 1;
`t` is a translation). The map `ḡ` it induces on the cosets of `Q` in the notes keeps the classes, and at
each B level its coordinate is `x_l + β(x_{<l})`, where `β` can depend only on the coset, that is on the
class and the coarser B coordinates. So `ḡ` lies in a group of unitriangular maps of
`(classes) × ∏_B Z_{p_l}`, whose order is a product of odd primes: its order `o` is odd. Put `h = g^o`: it
moves the block classes by `2o ≡ 2 (mod 4)`, keeps the note classes, and `h(x) − x ∈ Q` for every note `x`.

*Step 3: the flip.* Define `f` by
- on `EB`: the identity; on `OB`: `h`;
- on `EN`: `f(x)` the point with `f(x) ≡ x (mod P_ev)` and `f(x) ≡ h(x) (mod P_odd)`;
- on `ON`: `f(x) ≡ h(x) (mod P_ev)` and `f(x) ≡ x (mod P_odd)`.

Such a point exists since `h(x) − x ∈ P_ev + P_odd`, and is unique since `P_ev ∩ P_odd = 0`. In
coordinates: on `EN`, `f` is `x` at the E and B levels and `h(x)` at the O levels; on `ON`, `h(x)` at the E
levels and `x` at the O and B levels (at the B levels `h(x)` and `x` agree).

*The classes.* That description leaves out the `Z_4`-coordinate. The `Z_4`-parts of `P_ev` and `P_odd` are
subgroups of `2Z_4 = {0, 2}`, and they are not both `{0, 2}`: `2m` would then lie in `P_ev ∩ P_odd = 0`. So
one of the two groups has `Z_4`-part 0, and `f(x)` has, modulo 4, the class of `x` or of `h(x)`, which are
the same since `h` keeps the note classes. Hence `f` keeps every note class.

So `f` is uniform and keeps every fibre system of the chain. It is a bijection of `EN`: `x ↦ (x mod P_ev,
x mod P_odd)` identifies `EN` with the fibre product of `EN/P_ev` and `EN/P_odd` over `EN/Q`, and `f` is
`(a, b) ↦ (a, h̄(b))`, where `h̄` (the map `h` induces on `EN/P_odd`) is a bijection that keeps each coset of
`Q`. The same on `ON`. Edges:
- `EN–EB` (even rows): `f` moves both ends within their `P_ev`-coset, and `A_ev + P_ev = A_ev`;
- `ON–OB` (even rows): both ends agree with `h` modulo `P_ev`, and `h ∈ G`;
- `EN–OB` (odd rows): both ends agree with `h` modulo `P_odd`;
- `ON–EB` (odd rows): both ends agree with the identity modulo `P_odd`.

So `f ∈ G`. It keeps every note class, fixes the even block classes and exchanges 1 and 3: on block
classes it is `y_0 ↦ −y_0`. That is a uniform flip, and `f c' f^{−1}` acts by `+r` on both sides: Good at
level 0 after a power, and section 4 takes over. The conjugation disturbs no later level: each later step
asks of the current element only that it is uniform, regular and in `G`, and `f c' f^{−1}` is. ∎

*Where the hypotheses enter.* `m` odd: `E_0` exists, `c_l` is odd in Step 1, and `o` is odd in Step 2
(the line where `p_l = 2` would break it). `m` squarefree: the levels are prime, so uniform maps are
affine at each level and unitriangular ones have odd order; and 6.2\*. The chords on 24 and 36 of 6.3 are
not counterexamples to M\*: they have flips. What fails on those note clocks is elsewhere (section 10).

### 9.4 Tests (`scripts/bci_4m_flip.js`) [computed]

For each instance the script builds `g`, `o`, `h`, `f` exactly as in 9.3 and checks: `o` odd;
`h(x) − x ∈ Q` on notes; `f` a web automorphism and a bijection; the class action of a flip; `f` uniform
and keeping the fibre systems; `f c' f^{−1}` regular with `r = r'`; and, for uniform `c'`, Step 1 at every
B level on every fibre. `fam`: `c'` of the form of 9.1 with `φ` negating a random set of levels, the
chord a random union of the difference classes of `⟨t, c'⟩` (aperiodic, chord and complement connected).
`group`: every regular element with `r ≠ r'` of `G`, all of `G` listed, for such chords.

| `n` | mode | chords | mixed elements tested | kinds of levels met (E, O, B) | failures |
|---|---|---|---|---|---|
| 60 | fam | 300 | 300 | EO, OE, EB, BE, BO, OB | 0 |
| 84 | fam | 300 | 300 | EO, OE, EB, BE, BO, OB | 0 |
| 140 | fam | 200 | 200 | EO, OE, EB, BE, BO | 0 |
| 420 | fam | 60 | 60 | ten patterns, among them EEO, EOE, OEB, BOO, EBE | 0 |
| 60 | group | 40 | 11,840 (all uniform) | EO, OE, EB, BO, BE | 0 |
| 84 | group | 12 | 7,632 (all uniform) | EO, OE, EB | 0 |

Every mixed instance had a level of kind E or O, as Proposition 3.2 says it must. Limits: the `c'` met
are of a narrow form (multipliers ±1, the data depending on the parity of the class), or elements of the
groups of such chords; none of the tests reaches a `c'` with non-constant multipliers at a B level.

**What these tests cannot cover** [proved here]. *On 60 and 84, and for any `m` with two primes, a mixed
element has multiplier 1 at every B level.* So there Step 1 is never tested on a `c'` whose multipliers vary.
- By Proposition 3.2 the two levels are not both B; let `l` be a B level, if there is one, and `j` the other.
- `Z_4 ⊆ H_l`, as at every B level.
- If `j < l`: one of `A_ev`, `A_odd` is invariant under `C_j`, and it has rows seen at `l`, so `N*_l` holds two
  positions that differ by a generator of `C_j`, and `C_j ⊆ H_l`. So `H_l = Z_{M_l}`. If `l < j`, then `M_l = 4` and
  `H_l = Z_{M_l}` already.
- So there is one `l`-component on a side, `ρ_l` is constant (6.2\*\_l), and by (F2) the multiplier of `c'` at
  level `l` is 1. ∎

For any `m` the same argument puts `C_j ⊆ H_l` for every E or O level `j < l`; multipliers that vary at a B
level therefore need a second B level before it, and an E or O level somewhere. That takes three odd primes,
so 420 is the first `n` where such a case can exist. No such instance was built: the 60 chords on 420 above
are of the narrow form. For this case 9.3 rests on its proof alone.

### 9.5 What a first section-by-section read found

- *Reductions (1).* Correct, with the complement added (9.1). Periodic chords: the divisors `d`, `2d`
  are squarefree, `4d` by induction; a unit of `Z_{n/e}` lifts.
- *Sylow at `Z_4` (2.2).* Correct: the classes are blocks of `L`, the unique Sylow 2-subgroup of `Sym(4)`
  holding a given 4-cycle is `D_4`, and `c'^{E_0}` acts on the classes as `c'` does.
- *3.1.* Correct (Lemma T moves a row of `N*_l` to one whose `Z_4`-difference is 2 more; `H_l` is a
  product of coordinate subgroups).
- *Proposition 3.2.* Its first bullet is Step 1 above. Its second half (Lemma S giving `A_d = A_{d+2}`)
  was not re-derived; it is consistent with every instance of 9.4.
- *Proposition 3.4.* Not re-checked; 9.3 does not use it.
- *The end point of section 7.* Correct; it is the case `g = c'` of Lemma C.
- *Lemma M.* False (9.1).

The points that read left to check in 9.3 (6.2\* for a mixed `c'`, Step 2, the bijectivity of `f`, the fibre
systems) were traced by the later referee: section 11.

**State of the `4m` case.** *`Z_{4m}` (`m` odd squarefree) is BCI given (H1), the dihedral step for `N = 4d`,
`d | m`, `d > 1`, and the squarefree dihedral step for the divisors of `2m` that are neither 1 nor prime.* Both
hold given Muzychuk's Theorem 4.9 (`bci-4m-dihedral-step.md`). On paper only; read by one referee, with the
three later repairs checked by a second (section 11); nothing in Lean.

## 10. Why this does not prove the false cases

24 and 36 are not BCI (`BCINoteClocks.lean`: no multiple of 8 or 18 is), so the route has to fail there.

- **24 = 8·3: step 2.2 fails.** In `Sym(4)` a 2-group that holds the 4-cycle `y ↦ y + 1` lies in `D_4`, whose
  elements of order 4 are translations. In `Sym(8)` a regular element of a 2-group that holds `y ↦ y + 1` need
  not be a translation: `y ↦ 5y + b`, `b` odd, is an 8-cycle, and the failures found on 24 in 6.4 are of
  that kind. So `c'`
  does not reach the form "translation on the classes" from which section 3 starts.
- **36 = 4·9: the odd levels need prime levels, and `Z_9` is not one.**
  - `eq_add_of_isPGroup` (a `q`-group on `q` points holding `y ↦ y + 1` has only translations) fails on 9
    points: a Sylow 3-subgroup of `Sym(9)` has order 81.
  - `single_mem_of_mem` (a subgroup with a non-zero coordinate holds that whole coordinate) fails: it
    divides by the coordinate, and 3 is not invertible in `Z_9` (the subgroup may be `3Z_9`).
  - 6.2\*, the class step and the normal form use these, and go with them.

M\* is not what tells 24 from 60: the mixed chords found on 24 have flips (6.3). But 9.3 is written for
`n = 4m` with `m` odd, that is `8 ∤ n`, and uses it (`E_0`, and the odd numbers `c_l` and `o`); it claims nothing
when `8 | n`.

## 11. What was refereed

One adversarial referee read the whole note and found no mathematical gap.

*Traced into the Lean proofs of the `2m` route, or line by line where there is none:*
- 6.2\* for a mixed `c'` (`rho_eq_of_nstar`): primality is used at the odd levels only, and `r = r'` never;
- Lemma T, Lemma S (b), Lemma Theta;
- the two-stage Lemma Q (4.3) and equal translations (4.4);
- 9.3, Steps 1 to 3, and the assembly.

*Recomputed independently:* the examples of 9.1, on 20 (`|G| = 800`, 40 mixed regular elements) and on 60
(`|G| = 1440`, 48); and that BCI holds for both chords (every regular cyclic subgroup is conjugate to the
translations).

*Not checked by that referee:* Proposition 3.4 and Lemma C (9.2), neither of which the proof uses; whether
(H1) is true; the cited theorems, which are taken as stated.

*Repairs written in after that read, checked by a second referee and found correct:*
- the generalisation of `exists_chain` to a first level 4 (2.1);
- the new form of 4.2, through `exists_average` with `s = 4`. In Lean that theorem is stated with every level
  prime (`Fact (p i).Prime`). So 4.2 is a restatement to be proved there, not an instance of it;
- the paragraph on the classes in 9.3, Step 3.

*Not re-derived by the second referee:* 6.2\*, Lemmas S, T, Theta and Q, and the rest of 9.3. They rest on the
first read. The second referee also read the dihedral step and the assembly of the whole conjecture: section 9 of
[`bci-4m-dihedral-step.md`](bci-4m-dihedral-step.md).
