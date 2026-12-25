# (O\*) at a middle level: one base unless a level seen inside and by joining rows is bad (on paper, read by a second reader)

**Superseded as a part of the proof; kept as a record.** The class step at every middle level is
proved by `bci-2m-class-step-uniform.md` (on paper; read by a referee, no gap), which does not use
this note. Status of the theorem: every chord on `n = 2m` notes, `m` odd squarefree, is BCI,
proved on paper given the cited results; each part read by a referee, no single referee having
read the general-`k` chain end to end; not formalised in Lean; tested by computer on samples only
(`k = 4`: 2310, 2730, 6006, 6090, 10374; `k = 5`: 30030), which check the proof's constructions
and not the theorem itself for `k ≥ 5` (top of `bci-2m-squarefree-proof.md`).

**Status: on paper. Read line by line by a second reader (`bci-2m-ostar2.md` section 1): Lemmas
C, E, N and F hold as stated. Repairs written in: the wording of Lemma N's proof, and the statement
of (O\*\*) ("bad", not "non-global"). The recipe conjectured for (O\*\*) in section 5 fails on test
chords (`bci-2m-ostar2.md` section 5). (O\*\*) is narrowed further there by Lemma G\*. Proved here,
for every `k` and every level `2 ≤ i ≤ k − 3`:
Lemma C (the class step on a cluster closes with one base when no level of `L_c = L_in ∩ L_B` is
bad), Lemma E (bases per level compose exactly on the joining rows), Lemma N (a pure part at a
nested level keeps a slice) and Lemma F (one bad level, the largest of `L_c`, with nests around it,
closes by the base of its class). `k = 5` was not closed here (it is closed since, top of this
note): the part (O\*\*) of (O\*), section 5, is
open.** Tests on 30030 (section 7, `scripts/bci_2m_ostar.js`) found no BCI failure in 390 regular
elements of seven families, 62 of them in open configurations. Unlike the earlier tests, the map on
`y_2` alone fails in most chords there, so the constructions are exercised.

Notation of `bci-2m-k5.md` (sections 3–4), `bci-2m-k4-rest.md` (sections 0, 2, 2a),
`bci-2m-o123.md` and `bci-2m-o4.md`, read at a level `i`. `K` is a cluster at level `i` in branch
4 of the case tree (`B ≠ ∅`, an `N*_i`-row with a non-trivial slice), after Step 0 (the levels of
`Q_K` dropped, so `L_K = L_in ∪ L_B`). `G` is the group of restrictions to the fibres of `K` of
the elements of `⟨c', t⟩` that fix every `i`-fibre. `θ_{a,b}`, `Φ_a`, `Φ_0 = Φ_a θ_{a,u}` on `Γ_u`
and the rule for representatives are as in `bci-2m-k4-rest.md` 2a. Points of a fibre are
`(s, v)`, `s = y_i`, `v` the coordinates above `i`.

## 0. Definitions and three facts

- `ϖ_i` is the set of primes of `p_i(p_i − 1)`. Every prime `p_l`, `l > i`, lies outside it. The
  `y_i`-part of an element of `G` on a fibre lies in `AGL(1, p_i)`, so it has `ϖ_i`-order.
- `L_c = L_in ∩ L_B`: the levels seen both by a slice of a row inside a component and by a
  joining row (`B`-row).
- A level `l ∈ L_c` is *global* in `K` if every component meeting `K` lies in one coset of
  `H_i + π(H_l)`. It is so when every `B`-row of `K` sees `l` (`bci-2m-k4-rest.md` 2a item 3: the
  components of `K` are joined by chains of `B`-rows). For a global level, Lemma Theta (2a item 2)
  gives every `θ_{x,y}` (`x, y` meeting `K`) multiplier 1 at `l` on every `l`-fibre.
- Fix a base `a` meeting `K`. A level `l ∈ L_c` is *bad* (for `a`) if for some `u`, `θ_{a,u}` has
  on some `l`-fibre of `Γ_u` in `K` a level-`l` multiplier whose order has a prime of `ϖ_i`. A
  global level is not bad.

Facts used (all proved earlier):
- (T) *Twin step* (`bci-2m-k4-rest.md` 2): every `B`-row joins every fibre of `K`. So for each
  `B`-row `X` the action of any `g ∈ G` on `V/Per(X)` does not depend on `s`. Hence for `l ∈ L_B`
  the `l`-part of `g` (the map `y_l ↦ λ y_l + β`, coefficients functions of the coarser
  coordinates) does not depend on `s`, nor on the coordinates outside `L_X` for any `B`-row `X`
  that sees `l`. So the `L_B`-part `ε(g, h)` of `g` on a fibre `h` is well defined, and
  `g ↦ ε(g, h)` is a homomorphism.
- (I) *Partial result (i) of `bci-2m-k5.md` section 4*: the `(y_i, L_in)`-part of every `g ∈ G` is
  well defined (it does not depend on the coordinates of `L_out = L_K \ L_in`).
- With (T) and (I), the `L_c`-part of `g` is well defined (an `l`-part with `l ∈ L_c` depends only
  on coordinates in `L_in ∩ L_B`), and does not depend on `s`.

*Mixing.* A uniform map of a fibre is given by its `l`-parts, one per level, each a function of the
coarser coordinates of the input point; any choice of `l`-parts gives a uniform map. For uniform
maps `α`, `β` and a set `S` of levels, `mix_S(α, β)` takes its `l`-parts from `α` for `l ∈ S` and
from `β` for the other levels. Composing, one checks from the definitions:
- (Mix1) `mix_{{l}}(α, β) = π_l(αβ^{-1}) ∘ β`, where `π_l(γ)` is the *pure `l`-part* of `γ`: the
  map that acts by the `l`-part of `γ` on `y_l` and fixes every other coordinate.
- (Mix2) The `l`-part of a composition is `(αγ)_l(z) = α_l((γz)_{<l}) ∘ γ_l(z)`.

## 1. Lemma C (one base)

**Lemma C.** If no level of `L_c` is bad for `a`, the class step closes on `K`. In particular it
closes when every level of `L_c` is global, for instance when every `B`-row of `K` sees every level
of `L_c`. No condition on (H\*), on `L_B ⊆ L_in`, on nests or on the primes.

*Construction.* For `u` meeting `K` let `θ = θ_{a,u}`, `o` its order, `o = o_ϖ o'` with `o_ϖ` the
`ϖ_i`-part, and `M ≡ 0 (mod o_ϖ)`, `M ≡ 1 (mod o')`. On each fibre `h` of `Γ_u` in `K` (and, for the
check of joining rows, on every fibre of `K`) let `M_u(h)` fix `s` and take
- at `l ∈ L_B`: the `l`-part of `θ` (it does not depend on `s`, by (T));
- at `l ∈ L_in \ L_B`: the `l`-part of `θ^M`.

Put `Ψ = Φ_0 ∘ M_u^{-1}` on the fibres of `Γ_u` in `K`.

*Proof.*
1. `θ^M` is the `ϖ_i'`-part of `θ`. Its `y_i`-part is trivial on every fibre (the `y_i`-part of
   `θ` has `ϖ_i`-order). On a fibre of `Γ_u` the `L_c`-part of `θ` has multipliers of
   `ϖ_i'`-order. So it lies in the iterated wreath product of the groups `Z_{p_l} ⋊ R_l`, `R_l` the
   Hall `ϖ_i'`-subgroup of `Z_{p_l}^×`, a `ϖ_i'`-group; so its order divides `o'`, and the
   `L_c`-part of `θ^M` equals that of `θ`.
2. *Inside edges.* Rows inside a component see `y_i` and levels of `L_in` only (or are empty or
   full in every slice). By (I) and step 1, the `(y_i, L_in)`-part of `M_u` is that of `θ^M`: the
   identity on `y_i`, `θ^M` at `L_in \ L_B`, and `θ = θ^M` at `L_c`. `θ^M` is a web automorphism.
   So `M_u` keeps the edges inside `Γ_u`, and so does `Ψ` (`Φ_0` is an automorphism on `Γ_u`).
3. *`B`-edges.* Let `f ∈ Γ_u` (notes), `g = f + D ∈ Γ_b` (blocks), `X` the slice. On `f`,
   `Ψ = Φ_a θ_{a,u} M_u(f)^{-1}`; on `g`, `Ψ = Φ_a θ_{a,b} M_b(g)^{-1}`. The `L_B`-part of
   `θ_{a,u} M_u(f)^{-1}` on `f` is `ε(θ_{a,u}, f) ε(θ_{a,u}, f)^{-1} = 1`, and likewise on `g`. So
   on `f ∪ g`, `Ψ` is `Φ_a` after a map that moves no coordinate of `L_X ⊆ L_B`. `X` sees only the
   coordinates of `L_X`, and `Φ_a` is a web automorphism fixing every `i`-fibre: the edges of `X`
   are kept.
4. Edges between clusters (empty or full slices) and uniformity of `Ψ`: as in `bci-2m-o4.md`
   sections 1 (Y) and 3. `Ψ` has the `y_i`-part of `Φ_0`. ∎

*What it says about (O\*).* Levels of `L_B \ L_in` (outside levels) need nothing: their parts are
taken from one element, and the joining rows only see the `L_B`-part. Levels of `L_in \ L_B` need
nothing either. The only obstruction is a bad level of `L_c`. (H\*) and the nests do not enter.
At `k = 4` this is (C1) of `bci-2m-k4-rest.md` 2a item 5, with "multiplier 1" weakened to
"multiplier of `ϖ_i'`-order".

## 2. Lemma E (exact composition of bases per level)

**Lemma E.** For each level `l ∈ L_B` let `a_l(u)` be a base that is constant on the `l`-classes
(components joined by chains of `B`-rows that see `l`). On every fibre `h` of `K` let `M_u(h)` take
its `l`-part (`l ∈ L_B`) from `θ_{a_l(u),u}`. For a `B`-edge `f ∈ Γ_u`, `g ∈ Γ_b`, slice `X`, the map
`R = M_u(g) θ_{u,b} M_b(g)^{-1}` acts on the coordinates of `L_X` of `g` as the identity.

*Proof.* Let `l ∈ L_X`. `X` sees `l` and joins `u` to `b`, so `a_l(u) = a_l(b) =: a_l`; put
`α = θ_{a_l,u}`, `β = θ_{a_l,b} = α θ_{u,b}`. With `w = M_b(g)^{-1} y` and `z = w_{<l}`,
`w_l = β_l(z)^{-1}(y_l)`, and by (Mix2) `R(y)_l = α_l((θ_{u,b} z)_{<l})(θ_{u,b,l}(z)(w_l)) =
(α θ_{u,b})_l(z)(w_l) = β_l(z)(w_l) = y_l`. The lower parts of `M_b` and `M_u` (from other
bases) do not enter. ∎

*Consequence.* With `Ψ = Φ_0 M_u^{-1}` on `Γ_u`, a `B`-edge is kept iff `(M_u(f), M_u(g))` keeps
`X` (write `θ_{u,b} M_b(g)^{-1} = M_u(g)^{-1} R`). So the joining rows only ask that the mixed map of
one component keep the slices of the rows leaving it. At `k = 4` this is the computation of
`bci-2m-o4.md` (B), which needed one base at level 3; here the bases may differ at every level.

## 3. Lemma N (a pure part at a nested level)

Let `X` be a slice (of a `B`-row, an inside row of `Ct`, or an inside `N*_i`-row at one `y_i`-difference)
between two fibres, `l ∈ L_X`, and suppose
- (N<) for every `m ∈ L_X` with `m < l`, `l` is nested over `m` (`Z_{p_m} ⊄ H_l`), and
- (N>) for every `m ∈ L_X` with `m > l`, `m` is nested over `l`.

**Lemma N.** If a pair `γ` of uniform maps of the two fibres keeps `X`, so does `π_l(γ)`.

*Proof.* Write a difference as `(d_<, d_l, d_>)` (coordinates of `L_X` below, at, above `l`). By
(N<) the level-`l` rows of `X` that are not constant in `y_l` sit at one lower difference `d^0`
(every position of `N*_l` has one `y_m`-coordinate for each such `m`). If `d_< ≠ d^0`, membership
does not depend on `d_l`, and `π_l(γ)` changes only `d_l`. If `d_< = d^0`, `γ` maps the pair to one
at lower difference `d^0` again (uniform pair maps keep the period group of a row, Lemma T), and
maps `Y(d_l) = {d_> : (d^0, d_l, d_>) ∈ X}` onto `Y(d_l')`, `d_l'` the new `l`-difference, by a
uniform pair map of the upper coordinates. Here `d_l'` is also the new `l`-difference under `π_l(γ)`: both maps
have the same `l`-part, evaluated at the same input. By (N>), `Y(t)` can see a level `m > l` only
if `t` is the nest point `t_m` of `m`. (It need not see `m` even then: `m` may also be nested over a
lower level, at a point other than `d^0`.) A uniform pair map keeps the seen levels. So either
neither `Y(d_l)` nor `Y(d_l')` sees a level, and both are empty or full of the same size, hence
equal; or both see some `m`, and `d_l' = t_m = d_l`. Either way `(d^0, d_l', d_>) ∈ X ⟺ (d^0, d_l, d_>) ∈ X`. ∎

A row that sees a level `j` nested over `m` also sees `m` (`{x0} × S` is not `y_m`-invariant), so
(N<) at a level that is nested over all lower seen levels is a statement about the chord alone.

## 4. Lemma F (one bad level, by the base of its class)

**Lemma F.** Suppose there is a level `l* ∈ L_c` such that
- (F1) every level of `L_c` other than `l*` is global, and `l* = max L_c`;
- (F2) every slice of `K` (of a `B`-row, an inside `Ct`-row, an inside `N*_i`-row) that sees `l*`
  satisfies (N<) and (N>) at `l*`.

Then the class step closes on `K`.

*Construction.* Let `b(u)` be a base of the `l*`-class of `u` (`B`-rows seeing `l*`). `M_u` fixes
`s` and takes its `l`-parts
- at `l*`: from `θ_{b(u),u}`;
- at the other levels of `L_B`: from `θ_{a,u}`;
- at `L_in \ L_B`: from `θ_{a,u}^M` (`M` as in Lemma C, for `θ_{a,u}`).

*Proof.*
1. *`B`-edges.* The bases are constant on classes (`a` at every level but `l*`), so Lemma E
   applies: it remains that `(M_u(f), M_u(g))` keeps `X`. On `L_B`, by (Mix1),
   `M_u = π_{l*}(ε(θ_{b(u),a})) ∘ ε(θ_{a,u})` on both fibres (`θ_{b,u} θ_{a,u}^{-1} = θ_{b,a}`).
   `θ_{a,u}` keeps `X` (a web automorphism fixing both fibres). `θ_{b(u),a}` keeps it as well, and
   by Lemma N and (F2) so does its pure `l*`-part. If `X` does not see `l*` a pure `l*`-map keeps
   it trivially.
2. *Inside edges.* Let `ι = mix_{{l*}}(θ_{b,u}^{M_b}, θ_{a,u}^M)` (`M_b` for `θ_{b,u}` as in Lemma
   C). By (Mix1), `ι = π_{l*}(γ) ∘ θ_{a,u}^M` with `γ = θ_{b,u}^{M_b} θ_{a,u}^{-M}`, an element of
   `G` with trivial `y_i`-part on every fibre. `θ_{a,u}^M` keeps every inside edge. `γ` maps each
   layer to itself, and on the two fibres of an inside pair it keeps each slice `A_e` (between layer
   `s` and layer `s + e`); by Lemma N and (F2), so does `π_{l*}(γ)`. So `ι` keeps the inside edges.
3. *`M_u` agrees with `ι` on `(y_i, L_in)`.* On `y_i` and `L_in \ L_B` by definition. At a level
   `m ∈ L_c`, `m < l*`: the `L_c ∩ {≤ m}`-part of `θ_{a,u}` has multipliers 1 (the levels are
   global), so it is a `π`-element, of `ϖ_i'`-order, and `θ_{a,u}^M` has the same `m`-part as
   `θ_{a,u}` (step 1 of Lemma C, for this part). At `l*`: `b(u)` and `u` lie in one `l*`-class, and
   `l* ∈ L_in`, so `θ_{b,u}` has multiplier 1 at `l*` (2a item 3 and Lemma Theta), and multiplier
   1 at the global levels; its `L_c`-part (all of whose levels are `≤ l*` by (F1)) is unitriangular,
   and `θ_{b,u}^{M_b}` has the same `l*`-part as `θ_{b,u}`. So the `(y_i, L_in)`-part of `M_u` is
   that of `ι`, and `M_u` keeps the inside edges.
4. Edges between clusters and uniformity: as in Lemma C. ∎

*Where (F1) is used.* If a level `m ∈ L_c` lies above `l*`, step 3 fails at `m`: the `m`-part of
`θ_{a,u}^M` is a product of `m`-parts of `θ_{a,u}` along the orbit of the input under its lower
part, and that orbit moves `y_{l*}` (the multiplier there has `ϖ_i`-order). Global levels below
`l*` cost nothing. *Where (F2) is used:* only through Lemma N, in steps 1 and 2.

*At `k = 4`* Lemma F contains (O4) of `bci-2m-o4.md` (`l* = 4`, nested over 3; level 3 global by
(F1) there), by a different route for the inside edges (the power `θ^M` instead of the order argument
(F4)(iii)).

## 5. `k = 5`, level 2, `L_K = {3, 4, 5}`: the sub-configurations

Data of a cluster: `L_in`, `L_B` (with `L_in ∪ L_B = {3, 4, 5}`), `L_c`, the nests among the pairs
`4/3`, `5/3`, `5/4` (`j/m`: `Z_{p_m} ⊄ H_j`), and which levels of `L_c` are global. A row that sees a
level nested over `m` sees `m`, so the nests also constrain which levels a row sees together.

| # | configuration | status |
|---|---|---|
| 1 | `L_c = ∅` (e.g. `L_in = {3}`, `L_B = {4, 5}`, the `B`-rows not nested over 3) | closed, Lemma C |
| 2 | every level of `L_c` global (e.g. every `B`-row sees every level of `L_c`; families O2a, C5, O2s) | closed, Lemma C |
| 3 | no level of `L_c` bad (multipliers of `θ_{a,u}` of order prime to 10 at `L_c`) | closed, Lemma C |
| 4 | (H\*) and `L_B ⊆ L_in` | not (O\*); Lemma H\* |
| 5 | one non-global level `l* = 5 ∈ L_c`; every slice seeing 5 has 5 nested over each other level it sees (5/3 and 5/4 where it sees 3 and 4) | closed, Lemma F |
| 6 | one non-global level `l* = 4 = max L_c` (`5 ∉ L_c`); slices seeing 4 have 4/3 if they see 3 and 5/4 if they see 5 | closed, Lemma F |
| 7 | `L_c = {3}`, 3 non-global; slices seeing 3 have 4/3 and 5/3 for the levels they see with it | closed, Lemma F |
| 8a | one non-global level `l* = max L_c`, and a slice sees `l*` and `m` with `{m, l*}` not nested (a joint structure, e.g. `5/3` but `Z_{p4} ⊆ H_5` with `y_5`-rows varying with `d_4` at `d_3 = x0`) | **open** here; closed by Lemma G\* of `bci-2m-ostar2.md` when (Out) holds (tested: family O5) |
| 8b | one non-global level `l*` with a level of `L_c` above it (e.g. `l* = 4`, `5 ∈ L_c` global) | **open** here; closed by Lemma G\* when (Out) holds (tested: family O43) |
| 8c | two or three non-global levels in `L_c` (e.g. 4 and 5) | **open** here; closed by Lemma G\* when the classes form a chain and (Out) holds; crossing classes open (tested: O45, X45 in `bci-2m-ostar2.md`) |
| 8d | each of 8a–8c with (H\*) holding and `L_B ⊄ L_in` (the part of (O2\*) that Lemma C does not reach) | **open** here; closed by Lemma G\* under (Ch) and (Out) (not tested separately) |

Rows 1–3 and 5–7 cover every (O\*) cluster without a non-global level of `L_c`, and those with one,
at the top of `L_c`, surrounded by nests. The old split (O2\*)/(O4\*) does not match the
obstruction: an outside level (`L_B \ L_in`) is harmless by itself (Lemma C), and a failure of
(H\*) is harmless unless it meets a non-global level of `L_c` in a way Lemma F does not cover.

**(O\*\*), the open part, precisely.** Let `K` be a cluster at level `i` (`2 ≤ i ≤ k − 3`) in branch
4 with `|L_K| ≥ 3`, outside the case "(H\*) and `L_B ⊆ L_in`", such that `L_c` has a bad level
(for the base `a`) and (F1) or (F2) fails for every choice of `l*`. (Repair: an earlier version said
"a non-global level"; a cluster whose non-global levels carry no bad multiplier is closed by Lemma
C.) Then there are maps `M_u` as in (O\*) of
`bci-2m-k5.md` section 4. For `k = 5` these are rows 8a–8d.

*The recipe conjectured for (O\*\*)* (family-tested, section 7): `M_u` takes its `l`-part from
`θ_{b_l(u),u}` at each non-global level `l` of `L_c` (`b_l(u)` a base of the `l`-class of `u`), from
`θ_{a,u}` at the other levels of `L_B`, and from `θ_{a,u}^M` at `L_in \ L_B`. The unproved steps,
each of which the proof of Lemma F settles only under (F1) or (F2):
- (P1) *consistency on `L_in`*: the `(y_i, L_in)`-part of `M_u` is that of a map with trivial
  `y_i`-part that keeps the inside edges, when a non-global level lies below another level of
  `L_c` (the powers `θ^M` do not keep the `l`-parts above a level with a `ϖ_i`-multiplier), or
  when two non-global levels have different classes;
- (P2) *the pure parts on joint structures*: `π_l(γ)` keeps a slice that sees `l` together with a
  level `m` with `{l, m}` not nested, for the `γ` that occur (`ε(θ_{b,a})` on `B`-slices, the
  elements of `G` with trivial `y_i`-part on inside slices). Lemma N does not apply there, and for a
  general `γ` the statement is false (a pure `y_l`-map with multiplier `−1` does not keep a slice
  whose `y_m`-rows are translates `S + h(d_l)` of one row with `h` not odd).

*This recipe is not universal* (`bci-2m-ostar2.md` section 5). On 3 chords of family `R2` there,
with one non-global level, which is bad, and an outside level 5, it is not a web automorphism. The
variant below is.

The variant "every level of `L_B` from its class base, identity at the levels no `B`-row sees"
(`perLevel` in the script, the (O4\*) candidate of `bci-2m-k5.md` section 4) worked in the same
instances; its unproved steps are (P1) and (P2) for every level.

## 6. (O2\*) and several sources at one block fibre

Partial result (ii) of `bci-2m-k5.md` section 4 builds the block map on `g` from the `L_out`-part of
`ξ_u` for a source component `u` of a `B`-row into `g` that sees an outside level, and needs (U) (one
source). With two sources `u`, `u'`, rows `D`, `D'` into `g` that both see an outside level `l`: both
rows have positions in `N*_l`, so `D − D' ∈ π(H_l)`, hence `u' − u ∈ π(H_l)`, and Lemma Theta gives
`θ_{u,u'}` multiplier 1 at `l` (the coset argument of `bci-2m-o123.md` 3 works at each level
separately). With two outside levels it breaks: if `D` sees `l_1, l_2` and `D'` sees `l_1` only,
`u' − u` lies in `π(H_{l_1})` and nothing controls the multiplier of `θ_{u,u'}` at `l_2`. Then
`ξ_u^{-1} ξ_{u'}` need not act trivially on the `L_out`-part of `g`, and the block map is not well
defined. **This route does not close (O2\*) with two outside levels.** Lemma C avoids it: it chooses
no source, takes the `L_B`-part of every fibre from the one element `θ_{a,u}` of its own component,
and Lemma E-type exact composition makes the joining rows match. So (O2\*) closes whenever `L_c`
has no bad level, with any number of sources and outside levels; what is left of it is row 8d.

## 7. Tests (`scripts/bci_2m_ostar.js`)

*Shape.* 30030, positions `Z_6` at level 2, `H_2 = 0`, one cluster, row 0 inside, rows 1–5 joining
rows. Joining rows at even and at odd positions take roles from two lists, so that a level can be
seen by the joining rows of even positions only: it then has the two classes `{0, 2, 4}`,
`{1, 3, 5}`. `c' = π t κ π^{-1}` with `y_2`-multiplier 2 at odd positions and 1 at even ones (a
non-trivial class at level 2) and, at the levels of the family's list, multiplier `−1` at odd
positions. So `c'` has multiplier `−1` there on every fibre, and the inside slices satisfy
`A_{2e} = (−1)·A_e` there without being symmetric. This breaks the map on `y_2` alone, which killed
the class in every chord of `scripts/bci_2m_k5.js`. Multipliers constant in the nest coordinates:
varying ones symmetrise the slices (`bci-2m-o4.md` section 4), which is why `N53P` there did not
break the symmetry.

Families: C5 (5 nested over 3 inside, not seen by joining rows), O2s (row 0 sees 3, 4; joining rows
3, 5; signs at 4 and 5), F5 (5 nested over 3 and 4, seen by joining rows at even positions), F4 (4
nested over 3), O5 (5 nested over 3 only, `y_5`-rows varying with `d_4`), O43 (4 nested over 3 and
non-global, 5 free), O45 (4 and 5 both non-global). Elements: `c'`, one unit power, and up to two
`c' λ` (`λ` a `y_4`- or `y_5`-translation constant on components). Maps checked to be web
automorphisms and uniform: `y2only` (every level from `θ_{0,u}`: `Φ_0` on `y_2`, identity above),
`lemmaC`, `lemmaF` (the recipe of section 5: Lemma F's map where (F1), (F2) hold), `perLevel`.
`hyp` is the tag of the hypotheses: `C` (no bad level), `F` (one bad level at the top of `L_c`, (F2)),
`open`. Bad levels are found by sampling the multipliers of `θ_{0,u}` (10–12 points per component).

| family | hyp | instances | `y2only` ok | `lemmaC` ok | `lemmaF` ok | `perLevel` ok |
|---|---|---|---|---|---|---|
| C5 | C | 87 | 43 | 87 | 87 | 87 |
| O2s | C | 103 | 12 | 103 | 103 | 103 |
| F5 | C | 24 | 16 | 24 | 24 | 24 |
| F5 | F | 7 | 0 | 0 | 7 | 7 |
| F4 | C | 31 | 31 | 31 | 31 | 31 |
| F4 | F | 16 | 0 | 0 | 16 | 16 |
| O5 | C | 44 | 32 | 44 | 44 | 44 |
| O5 | open (8a) | 19 | 0 | 0 | 19 | 19 |
| O43 | C | 6 | 6 | 6 | 6 | 6 |
| O43 | open (8b) | 6 | 0 | 0 | 6 | 6 |
| O45 | C | 7 | 0 | 7 | 7 | 7 |
| O45 | F | 3 | 0 | 0 | 3 | 3 |
| O45 | open (8c) | 37 | 3 | 3 | 37 | 37 |

Babai: 390 regular elements. For every one, the chord read along it is a translate (120) or the
image by a unit and a translation (270) of the chord: **no failure**. Every instance had a non-trivial class at level 2. Every chord is in
(O\*): three seen levels, and (H\*) failing (C5, F5, F4, O5, O43, O45) or `L_B ⊄ L_in` (O2s).
Lemma C never failed where its hypothesis held. It failed in 85 of the 88 instances with a bad
level, as the analysis predicts, and the recipe worked in all 88. The `y_2`-only control failed in
247 of 390 instances. In 85 of the 88 bad-level instances it failed too, so there the maps
are really needed.

Runs (each under 5 minutes; `node scripts/bci_2m_ostar.js 3,5,7,11,13 FAMILIES COUNT 2 SEED TL`):
seeds 21–24 with all families (only C5, O2s, F5 reached in the time); 31 (C5, O2s), 32 (F5, F4),
34 (O45); 41, 43 (O5), 44 (O45, F4); 51 (O43), 52, 53 (O45), 54 (C5, O2s, F5), the last four with
`OS_LAMBDA=1`. A run of O43 (seed 42) timed out and is not counted.

What the tests do not cover:
- `H_2 = 0`, one cluster, positions `Z_6`; the bad multipliers are `−1` (order 2) coupled to the
  position's parity. No bad multiplier of order 5 (`5 | 11 − 1` would allow one at level 4).
- Row 8d (H\* with `L_B ⊄ L_in` and a bad level) has no family of its own.
- Elements are conjugates of `t` by uniform maps (and their products with `λ`), not general
  regular elements; no full automorphism group was computed.
- The tag `F` uses "one bad level" for (F1), not "the other levels global"; in the instances
  tagged `F` the other levels had multiplier 1, which is what the proof uses.
- A shear `κ: y_5 += g(y_4)` by a non-constant `g` fills every `y_5`-row at `d_4 ≠ 0` of the orbit
  closure (`g(y + d) − g(y)` is not constant), so it makes 5 nested over 4. Families that need a joint
  `y_4`–`y_5` structure (O5, O43) take `κ = none`, and get the structure from the free choice of the
  `y_5`-rows at each `d_4`.

## 8. What holds for every `k`, and remarks on the existing notes

*Every `k`, every level `2 ≤ i ≤ k − 3`.* Lemmas C, E, N and F are written for any `k` and `i`
(`ϖ_i`, positions `Z_{2m_{<i}}`); they use only (T), (I), Lemma Theta, 2a item 3 and Lemma T,
which hold at every level (`bci-2m-k5.md` section 3). So for every `k` the class step closes on
every cluster without a non-global level of `L_c`, and on those with one at the top of `L_c` with
(F2). The open part is (O\*\*), section 5.

*Remarks on the existing notes.*
- `bci-2m-k5.md`, section 6: in family `N53` the shear `κ: y_5 += g(y_4)` with `g` random most
  likely produced no joint `y_4`–`y_5` structure in the chords, for the reason given at the end of
  section 7 (its table says these chords failed (H\*) "in the combinations the family asks for, or
  more"; the extra nests are probably 5/4). So "a `y_4`–`y_5` shear allowed" was probably not
  tested there. Not rechecked on its chords.
- Same section: `N53P` multiplied the parity sign by random signs depending on `y_3`. By the remark
  of `bci-2m-o4.md` section 4 that symmetrises the seen `y_5`-rows, and so the map on `y_2` alone
  still worked. That is why that family did not break the symmetry.
- `bci-2m-k5.md`, section 3, case tree 4c/4d, and section 4: the split by (H\*) and `L_B ⊆ L_in`
  does not follow the obstruction. Lemma C closes 4c and 4d whenever `L_c` has no bad level, and
  partial result (ii) with its condition (U) is then not needed.
- No error was found in the notes this one rests on.

## 9. Later

`bci-2m-ostar2.md` has the second reading of this note (its section 1). It also has Lemma G, which
reduces the class step to elements of `G` alone, and Lemma G\*, which closes rows 8a–8c under a
chain condition on the classes and a condition on the outside levels; a second reader found both
sound (its section 6). What it leaves open is (O\*\*\*) there: crossing classes, and outside levels
on joining rows that miss the finest bad level. `bci-2m-ostar3.md` narrows that to (O⁴).
