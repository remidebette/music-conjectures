# BCI for `n = 4m`: what the uniform route gives, and the one lemma it lacks

The open family of the conjecture of [`bci-note-clocks.md`](bci-note-clocks.md): `n = 4m` with `m` odd,
squarefree, with at least two primes (60, 84, 132, 140, …). `4p` is proved in Lean (`isBCI_fourP`), and
every squarefree `n` given the dihedral step (`isBCI_of_dihedralStep`, route in
[`bci-2m-uniform-route.md`](bci-2m-uniform-route.md)). This note runs that route with `Z_4` in place of
a prime level.

**Correction after a referee pass (section 9).** Lemma M below is **false**: on 60 and 84 there are
connected aperiodic chords, with connected complement, whose web group holds a regular uniform
element with `r ≠ r'` (section 9.1). What the route needs is the weaker M\*, and section 9.3 proves it
on paper for every `m` (given what 6.2\* carries over): `G` then holds a uniform flip, and conjugating by
it gives `r = r'`. So (H2) is no longer a hypothesis; what remains is (H1) and the referee checks listed
in 9.5. The rest of this note is left as written, with pointers to section 9 where it is wrong.

**Status in one paragraph (as first written).** On paper, not refereed, not in Lean. With `Z_4` as the first (coarsest)
level, every step of the uniform route carries over (sections 2–4), the class step with a two-stage
Lemma Q (section 4.3), except one: at the level `Z_4` the translations of `c'` on note classes and on
block classes must agree. That is **Lemma M** (section 3). It is proved here when every odd level is
seen by rows of both parities (Proposition 3.2), open otherwise, and holds in every computation on
`4m` (section 6). So: **`Z_{4m}` is BCI given (H1) the dihedral step for `N = 4d`, `d | m`, `d > 1` (the
hypothesis now used for `2m`, extended), and (H2) Lemma M on the note clocks `4d`, `d | m`.** Lemma M is
false on 24 and on 36 (section 6.3), so a proof has to use that `8 ∤ n` and that `m` is squarefree.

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
  `bci-note-clocks.md`, is the general form.) This reduction is needed: Lemma M fails for
  disconnected chords (on 12, `{0, 2}`, `{0, 2, 4, 6}`, all inside the even notes).

So below `A` is aperiodic and connected. *(Section 9.1: as stated, with `A` connected only, Lemma M
already fails on 20. The complement has the same web group and the same rows up to complement, and
BCI holds for `A` exactly when it holds for `Z_n \ A`, so one may also assume `Z_n \ A` connected;
Lemma M is false even then, from 60 on.)*

## 2. From chords to the normal form

**2.1 The chain** [carried over, given (H1)]. The two dihedral groups `R = ⟨t, d⟩`, `R' = ⟨c', σ⟩` of
order `8m` on the `8m` points, with the same sides, as in step 3 of the uniform route. Apply the
dihedral step to `N = 4m` (largest prime `p_k`, odd), then to the quotient `D_{8m/p_k}` with `p_{k−1}`,
and so on (`exists_chain`, whose proof does not use that the cofactor is 2). It stops at the blocks of
size `m`, the classes mod 4, with the quotient `D_8` on `4 + 4` points: the subgroup of order `m` of `⟨t⟩`
has as orbits the classes. The step is used for `N = 4d`, `d | m`, `d > 1`, and never for `N = 4`.

**(H1) DihedralStep (4d).** Two regular dihedral groups of order `8d` on one set, the cyclic halves
with the same two orbits; `ℓ` the largest prime of `d`. Some `g` in the group they generate makes the
orbits of the subgroups of order `ℓ` of the two cyclic halves equal. *Status:* [open] as a cited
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

**4.2 Lemma Tr** [carried over, with (b′)]. `c = [Z_{M_i} : H_i] = h_i · ∏ (odd primes before `i` not in
`H_i`)` and `H_i = cZ_{M_i}`, so `{0, …, c − 1}` is a transversal (as in the `2m` text). For `ℓ` odd nothing
changes. For `ℓ = 2`: if `h_i = 1`, Lemma Tr (a). If `h_i ∈ {2, 4}`, **(b′)**: average over the
multiples of `h_i` below `c` (a transversal of `H_i` in the subgroup with `Z_4`-coordinate in
`H_i ∩ Z_4`; there are `c/h_i` of them, an odd number), with `a·c/h_i ≡ 1` modulo the 2-part of
`p_i − 1`: the 2-part of `ρ` becomes a function `f` of the `Z_4`-coordinate of the position modulo
`H_i ∩ Z_4`. The proof of (b) applies word for word.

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
stand. *Not refereed.*

**4.4 Equal translations, next level** [carried over]: `b M_i ≡ 1 (mod p_i)` exists, `M_i = 4 ∏_{j<i} p_j`
being prime to `p_i`; the power that makes `c'` act as `+1` below `i + 1` is chosen prime to `n`.

**4.5 Conclusion** [carried over]. After the last level a power of `c'` prime to `n` is conjugate to `t` in
`G` (`exists_conj_pow_eq_shift`), and Babai's criterion gives BCI for `A`.

**Theorem (conditional)** [on paper; (H2) is removed by section 9.3]. *`Z_{4m}` is BCI if (H1) holds for every `N = 4d`, `d | m`, `d > 1`,
the dihedral step of the squarefree theorem holds for the divisors of `2m` that are neither 1 nor prime,
and (H2) Lemma M (or M\*) holds for the connected aperiodic chords on `4d`, for every `d | m`.* (`4d` with
`d` prime is known, and there Lemma M\* holds.)

## 5. The three placements of `Z_4` (item asked: which makes the level step work)

| Placement | Chain | Sylow | 6.2\* at `Z_4` | Class step / equal translations | Verdict |
|---|---|---|---|---|---|
| (a) first (coarsest) | the chain from the largest prime ends there by itself | `D_4`: translations (2.2) | is Lemma M (3) | fine (4.2–4.4) | **works, given Lemma M** |
| (b) last (finest), fibres `x + mZ_n` | needs blocks of size 2 and 4 first: not what the dihedral step gives (largest prime) | fine (`D_4` per fibre, normaliser `D_4`) | **fails**: rows can be 2-periodic without being constant, and then `ρ` differs by 2 across them (computed, 6.2) | multipliers `±1` | breaks at 6.2\* |
| (c) split `2Z_4 < Z_4` at the top | as (a) | fine | fine | equal translations fail at the second `Z_2` (`M = 2 = p`, 3.6) | the same lemma as (a) |

## 6. Computations

Scripts (each run under 5 minutes): `scripts/bci_4m_classes.js`, `scripts/bci_4m_last_level.js`,
`scripts/bci_4m_negative.js`, `scripts/bci_4m_piecewise_flip.js`, `scripts/bci_4m_end_to_end.js`. Web
groups come from `scripts/bci_web_aut.js`.

**6.1 Regular elements on the classes mod 4** (`bci_4m_classes.js`) [computed]. For each chord, every
regular element of `G` (listed, or 20000 random elements of `G` when `|G| > 10^5`), classified by its
action on note classes / block classes: translation `T_r`, or a non-affine 4-cycle (before the Sylow
step of 2.2, which turns these into translations). Counted too: flips, and `M2` elements (fixing every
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
Disconnected chords on 12 do have mixed regular elements and flips, hence the reduction of section 1.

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
elements of `3Z_9`. Both note clocks are not BCI anyway; what this says is that a proof of Lemma M has to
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
uniform with equal level-0 translations (Lemma M assumed), chords as unions of difference classes of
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

## 7. The first unproved lemma, and what to check in the papers (superseded for Lemma M by section 9)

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

**Statements to check in the papers (other machine).**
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
`Pt p = ∀ i, ZMod (p i)` with prime `p i` to one coordinate `ZMod 4` (uniform maps with level-0 part in
`D_4`, `Hsub` with a `Z_4`-part, Lemma Tr (b′), the two-stage Lemma Q); `slice_add_eq` is already stated for
a commutative `q`-group of layers. Worth doing only once Lemma M is settled.

## 9. Referee pass: Lemma M is false, M\* holds

### 9.1 Counterexamples to Lemma M [computed, and checked by hand]

*On 20, with `A` connected.* `A = {0,1,2,3,5,6,7,9,11,13,15,16,17,19}`: the odd rows are full, row 0 is
`{0, 1} ⊂ Z_5`, row 2 is `{1, 2} = −{0, 1} + 2`. It is aperiodic and connected, but its complement lies in
the even notes. `bci_4m_classes.js` lists all of `G` (`|G| = 800`): 40 regular elements with `r ≠ r'`, and
400 flips. So the reduction of section 1 must also make the complement connected (it can: `G` and the
rows are the same up to complement).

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
connected; all of `G` listed (`|G| = 1440`): 48 regular elements with `r ≠ r'`, 720 flips. Level 3 is seen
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

### 9.3 Proposition (M\*): a mixed `c'` gives a uniform flip [proved here, given 6.2\* at the levels below]

Setting: `A` aperiodic on `Z_{4m}`, `m` odd squarefree, `c' ∈ G` regular and uniform with `r' = r + 2`.
Neither `A` nor its complement needs to be connected.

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
levels and `x` at the O and B levels (at the B levels `h(x)` and `x` agree); both keep the class. So `f`
is uniform and keeps every fibre system of the chain. It is a bijection of `EN`: `x ↦ (x mod P_ev,
x mod P_odd)` identifies `EN` with the fibre product of `EN/P_ev` and `EN/P_odd` over `EN/Q`, and `f` is
`(a, b) ↦ (a, h̄(b))`, where `h̄` (the map `h` induces on `EN/P_odd`) is a bijection that keeps each coset of
`Q`. The same on `ON`. Edges:
- `EN–EB` (even rows): `f` moves both ends within their `P_ev`-coset, and `A_ev + P_ev = A_ev`;
- `ON–OB` (even rows): both ends agree with `h` modulo `P_ev`, and `h ∈ G`;
- `EN–OB` (odd rows): both ends agree with `h` modulo `P_odd`;
- `ON–EB` (odd rows): both ends agree with the identity modulo `P_odd`.

So `f ∈ G`. It keeps every note class, fixes the even block classes and exchanges 1 and 3: on block
classes it is `y_0 ↦ −y_0`. That is a uniform flip, and `f c' f^{−1}` acts by `+r` on both sides: Good at
level 0 after a power, and section 4 takes over. ∎

*Where the hypotheses enter.* `m` odd: `E_0` exists, `c_l` is odd in Step 1, and `o` is odd in Step 2
(the line where `p_l = 2` would break it). `m` squarefree: the levels are prime, so uniform maps are
affine at each level and unitriangular ones have odd order; and 6.2\*. `8 ∤ n` enters only before, in the
Sylow step 2.2 (with `Z_8` the class action need not be a translation). The negative controls 24 and 36
of 6.3 are not counterexamples to M\*: they have flips; what fails there is elsewhere (6.4; for 36 the
normal form itself).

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

### 9.5 What the first section-by-section read found, and what to check hardest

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

To check hardest in 9.3: (i) **6.2\* for a mixed `c'` at the B levels**, which this note takes as carried
over from the `2m` route (`rho_eq_of_nstar`) without a line-by-line check that its proof uses only
uniformity and regularity, not `r = r'`; (ii) in Step 2, that `ḡ` is well defined and unitriangular (the
coefficient `β` depends only on the coset); (iii) the fibre-product argument for the bijectivity of `f`;
(iv) that `f` keeps every fibre system of the chain, so that the normal form of 2.1–2.3 survives the
conjugation.

**State of the `4m` case after this section.** *`Z_{4m}` (`m` odd squarefree) is BCI given (H1) the
dihedral step for `N = 4d`, `d | m`, `d > 1`, the dihedral step of the squarefree theorem for the divisors
of `2m`, 6.2\* for mixed `c'` (9.5 (i)), and sections 2 and 4 as carried over (Lemma Tr (b′) and the
two-stage Lemma Q, both unrefereed).* On paper only; not refereed as a whole; nothing in Lean.
