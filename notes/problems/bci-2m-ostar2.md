# (O\*\*) narrowed again: whole elements of `G` with bases chained along the classes (on paper; sections 2–4 read by a second reader)

**Superseded as a part of the proof; kept as a record.** The class step at every middle level is
proved by `bci-2m-class-step-uniform.md` (on paper; read by a referee, no gap), which does not use
this note. Status of the theorem: every chord on `n = 2m` notes, `m` odd squarefree, is BCI,
proved on paper given the cited results; each part read by a referee, no single referee having
read the general-`k` chain end to end; not formalised in Lean; tested by computer on samples only
(`k = 4`: 2310, 2730, 6006, 6090, 10374; `k = 5`: 30030), which check the proof's constructions
and not the theorem itself for `k ≥ 5` (top of `bci-2m-squarefree-proof.md`).

**Status: on paper. Sections 2–4 (Lemma G, Lemma G\*, (O\*\*\*)) read by a second reader
(section 6): Lemmas G and G\* hold. Repairs written in: the hypothesis (G1) is needed on the fibres
of `Γ_u` only; why the `y_i`-part of `R` does not matter on joining rows; one false remark in the
reformulation (unused); the refinement remark stated as what the proof uses, so that Lemma G\*
contains Lemma C in full. (X) and (O′) are taken further in `bci-2m-ostar3.md`.** This note does two things.
- A second reader read `bci-2m-ostar.md` line by line (section 1). Lemmas C, E, N and F hold as
  stated. Lemma N needs one wording repair, and the statement of (O\*\*) one mathematical
  repair. Both are written into that note. The table of sub-cases is exhaustive. One finding
  goes against that note: the recipe it conjectures for (O\*\*) fails on test chords (section 5).
- New here, for every `k` and every level `2 ≤ i ≤ k − 3`:
  - Lemma G (section 2) reduces the class step on a cluster to a condition on elements of `G`
    alone. When every `M_u` is the part of one element of `G`, the inside edges and the slices of
    the joining rows are kept for free. Neither (P1) nor (P2) of `bci-2m-ostar.md` arises.
  - Lemma G\* (section 3) meets that condition when the classes of the non-global levels of `L_c`
    form a chain under refinement, and every joining row that sees an outside level also sees a
    level with the finest classes. It contains Lemma C where every level of `L_c` is global. Under
    that condition on outside levels, it closes rows 8a and 8b of the table of `bci-2m-ostar.md`
    (no nest and no `l* = max L_c` needed), and row 8c when the classes are nested.

**`k = 5` was not closed here** (closed since, top of this note). What is left, (O\*\*\*) in section
4, has two parts: crossing classes,
and outside levels on joining rows that miss the finest level. Tests on 30030 (section 5) found no
Babai failure in 276 regular elements, 157 of them with multipliers of order 5. Lemma G\* never failed
where its hypotheses hold. On the crossing-class instances it fails, as section 4 predicts, and the
per-level recipe still works there.

Notation of `bci-2m-ostar.md` (section 0), `bci-2m-k5.md` (sections 3–4) and `bci-2m-k4-rest.md`
(2a). `K` is a cluster at level `i` in branch 4 after Step 0. `G` is the group of restrictions to
the fibres of `K` of the elements of `⟨c', t⟩` that fix every `i`-fibre. `G_0 ⊴ G` is the subgroup
of elements with trivial `y_i`-part on every fibre of `K`. `ϖ = ϖ_i` is the set of primes of
`p_i(p_i − 1)`. For `x ∈ G`, `x_{ϖ'}` is its `ϖ'`-part, a power of `x`. `ε(x)` is the `L_B`-part
of `x` and `ε_c(x)` its `L_c`-part (fact (T), and (T) with (I)). For a slice `X` of a joining row
between fibres `f`, `g`, `e_X(x)` is the map `x` induces on `g` modulo `Per(X)`, on the
coordinates of `L_X`. `ε`, `ε_c` and `e_X` are homomorphisms on `G`. `L_out = L_B \ L_in` are the
*outside* levels.

## 1. Second reading of `bci-2m-ostar.md`

Read line by line against `bci-2m-k5.md`, `bci-2m-o123.md`, `bci-2m-o4.md` and the main text.
Verdicts:

- *Section 0.*
  - (T), (I) and the consequence that the `L_c`-part of `x ∈ G` depends only on the coordinates
    of `L_c` and not on `s` hold.
  - The definition of *bad* (a multiplier of `θ_{a,u}`, on an `l`-fibre of `Γ_u` in `K`, whose
    order has a prime of `ϖ`) is what Lemma C uses: only the fibres of `Γ_u` enter its step 1.
  - Why `θ^M` has trivial `y_i`-part and lies in `G`:
    - It is a power of `θ ∈ G`.
    - The `y_i`-part of `θ` on the fibres of `K` lies in a product of copies of `AGL(1, p_i)`,
      whose order has only primes of `ϖ`. So the order of the `y_i`-part divides the
      `ϖ`-part `o_ϖ` of `ord θ`, and `M ≡ 0 (mod o_ϖ)` kills it.
  - "Global" is used only through Lemma Theta (multiplier 1 for every pair, on every `l`-fibre
    of the web). That needs the level in `L_in`, which `L_c ⊆ L_in` gives.
- *Lemma C: holds.*
  - On the fibres of `Γ_u` the `L_c`-part of `θ` lies in the iterated wreath product of the
    groups `Z_{p_l} ⋊ R_l`, a `ϖ'`-group (`p_l ∉ ϖ` for `l > i`).
  - So it is fixed by the power `M`.
  - Steps 2–4 are right as written.
- *Lemma E: holds.* Its computation is level by level: `R(y)_l` involves only the `l`-parts of
  `M_u(g) θ_{u,b}` and of `M_b(g)`. So it gives more than it states:
  - (E′) Let the `l`-part of `M_u` come from an element `σ_l(u) ∈ G`, for each `l ∈ L_B`.
    Then `R` is the identity on `L_X` iff, for each `l ∈ L_X`, `σ_l(u) θ_{u,b}` and `σ_l(b)`
    have the same `l`-part on `g`.
  - Lemma E is the case `σ_l(u) = θ_{a_l(u), u}`.
- *Lemma N: holds, with a wording repair* (written into the note). The proof said that `Y(t)`
  "sees exactly the levels `m` with `t_m = t`". That is false in general: `Y(t_m)`, taken at the
  lower difference `d^0`, need not see `m` when `m` is also nested over a lower level with
  another nest point. The proof uses only "`Y(t)` can see `m` only if `t = t_m`". It also uses,
  without saying so, that `π_l(γ)` and `γ` give the same new `l`-difference: they have the same
  `l`-part, evaluated at the same input.
  - "The pure `l`-part of a slice-keeping pair keeps the slice" is proved under (N<) and (N>),
    and only there. Section 4 of this note shows that it fails without them, for the maps that
    occur.
- *Lemma F: holds under (F1), (F2).*
  - `l* = max L_c` is used in step 3 only. At a level `m ∈ L_c` above `l*`, `M_u` takes the
    `m`-part of `θ_{a,u}` and `ι` that of `θ_{a,u}^M`. These differ when the lower part of
    `θ_{a,u}` carries a `ϖ`-multiplier at `l*`: the `m`-part of a power is a product along the
    orbit of the lower part.
  - Its step 1 needs (F2) only for the joining slices that see `l*`.
- *Glued `Ψ`.*
  - `M_u` is a uniform map built level by level with non-zero multipliers, so it is a bijection
    of each fibre.
  - `Ψ = Φ_0 M_u^{-1}` has the `y_i`-part of `Φ_0`. So the rows with empty or full slices
    (inside `K` and between clusters) are kept, by `bci-2m-o4.md` section 1 (Y).
  - It lies in `L^{(k)}` by `bci-2m-o4.md` section 3.
  - The edges leaving the cluster see only `y_i`.
- *The table of section 5: exhaustive.*
  - No bad level: Lemma C.
  - Otherwise there is a non-global level. With exactly one, it is the bad one. If it is the
    largest level of `L_c`, (F2) holds (rows 5–7) or fails (8a); if not, row 8b. With two or
    more, row 8c.
  - 8d is a sub-case of these, not a separate one.
- *Repair to the statement of (O\*\*)* (written into the note). It said "`L_c` has a non-global
  level". It must say "a bad level". A cluster whose non-global levels carry no bad multiplier is
  closed by Lemma C.
- *The tests of section 7.* Every element tested is `c' = π t κ π^{-1}` with `π` uniform and
  fixing the `2`-fibres. When its Babai type is `T` or `Tu`, the map `x ↦ c'^x(0)`, which is `π`
  up to a translation (and a unit), is itself a uniform automorphism conjugating `t` to `c'`. So
  in every test chord a solution of the class step exists, and the tests check the recipes, not
  that the class step is solvable. This is a limit of the method, not a gap in the note.

## 2. Lemma G: whole elements of `G`

**Lemma G.** Suppose there are `ζ_u ∈ G`, for the components `Γ_u` meeting `K`, with
- (G1) `ε_c(ζ_u) ∈ ε_c(G_0)` on the fibres of `Γ_u` in `K`: some `ι_u ∈ G_0` has the same
  `L_c`-part as `ζ_u` there (repair: only these fibres are used, in step 2);
- (G2) `e_X(ζ_u θ_{u,w} ζ_w^{-1}) = 1` for every slice `X` of a joining row between a fibre `f` of
  `Γ_u` and a fibre `g` of `Γ_w` (computed on that pair).

Let `M_u`, on every fibre of `K`, fix `s`. At `l ∈ L_B` let it take the `l`-part of `ζ_u`; at
`l ∈ L_in \ L_B`, the `l`-part of `ι_u`; at every other level, the identity. Put
`Ψ = Φ_0 ∘ M_u^{-1}` on the fibres of `Γ_u` in `K`. Then `Ψ` keeps every edge of `K`, has the
`y_i`-part of `Φ_0`, and is uniform. So the class step closes on `K`.

*Proof.*
1. *`M_u` is a uniform bijection fixing `y_i`.* Any choice of `l`-parts, each a function of the
   coarser coordinates, gives one (mixing, `bci-2m-ostar.md` section 0). The `l`-parts of `ζ_u`
   at `l ∈ L_B` do not depend on `s`, by (T). So taking them on a map that fixes `s` is
   consistent, although `ζ_u` itself moves `s`.
2. *Inside edges.* Let `P` be a point of a fibre of `Γ_u`. The `(y_i, L_in)`-coordinates of
   `M_u(P)` are those of `ι_u(P)`:
   - at `y_i`, both are the identity (`ι_u ∈ G_0`);
   - at `L_in \ L_B`, both use the same `l`-parts;
   - at `l ∈ L_c`, both `l`-parts depend only on the `L_c`-coordinates of `P` ((T) and (I)), and
     they are equal, since `ε_c(ζ_u) = ε_c(ι_u)` and a uniform map determines its `l`-parts.

   (Repair, on a question of the second reader. The `l`-parts of a uniform map are functions of
   the coarser coordinates of the *input* point. So at `l ∈ L_in \ L_B` the coordinate
   `(M_u P)_l = (ι_u)_l(P_{<l})(P_l) = (ι_u P)_l` whatever the lower parts of `M_u` are: a shear
   of the `l`-part of `ι_u` over the `L_c`-coordinates, or over `y_i`, is evaluated at the same
   input. Nor do the `L_in`-parts of `M_u` depend on the `L_out`-coordinates: by (I) for `ι_u`,
   and by (T) with (I) for the `L_c`-parts of `ζ_u`.)

   The rows inside a component see only `y_i` and `L_in`, and `ι_u` is a web automorphism. So
   `M_u` keeps the edges inside `Γ_u`, and so does `Ψ` (`Φ_0` is an automorphism on `Γ_u`).
3. *Joining edges.* Let `f ∈ Γ_u`, `g ∈ Γ_w` and `X` be as in (G2).
   - On `f ∪ g`, `Ψ = Φ_0^{(u)} ∘ (M_u(f)^{-1}, θ_{u,w} M_w(g)^{-1})`, with `Φ_0^{(u)}` a global
     automorphism.
   - So the edge is kept iff `(M_u(f), M_u(g))` keeps `X` and `R = M_u(g) θ_{u,w} M_w(g)^{-1}` is
     the identity on `g` modulo `Per(X)` (`bci-2m-ostar.md`, Lemma E, consequence).
   - For `l ∈ L_X` the `l`-part of `ζ_u` depends only on the coordinates of `L_X` (T). So on the
     `L_X`-coordinates `M_u` acts on `f` and `g` as `ζ_u` does.
   - `ζ_u` fixes `f` and `g` and keeps the edges of `X`. Those edges do not depend on `s`: a
     joining row lies in `Ct`, the rows constant in `y_i` (`bci-2m-k4-rest.md` section 2), so all
     its slices are one set `X`. So the pair keeps `X`.
   - (Repair: the same fact is what makes the `y_i`-part of `R` harmless. `R` has on `g` the
     `y_i`-part of `θ_{u,w}`, which need not be trivial; an edge of a row constant in `y_i` is
     kept by a map of `g` iff its `V`-part keeps it, whatever it does to `s`.)
   - And `R` acts on `g` modulo `Per(X)` as `e_X(ζ_u) e_X(θ_{u,w}) e_X(ζ_w)^{-1} = 1`, by (G2).
4. *The rest* (rows with empty or full slices, edges between clusters, uniformity, `Ψ ∈ L^{(k)}`)
   is as in Lemma C. ∎

*What Lemma G removes.* In Lemmas C and F the map `M_u` mixes the parts of several elements, and
three facts must then be checked:
- the mix keeps the joining slices (Lemma N, (P2));
- its `(y_i, L_in)`-part is that of an inside-keeping map (step 3 of Lemma F, (P1));
- the parts compose exactly (Lemma E).

When `M_u` is the part of one element of `G`, the first two are automatic: `ζ_u` keeps everything,
and `ι_u` is an element too. The third becomes (G2). (G1) is the only trace of `y_i`. Lemma C is
Lemma G with `ζ_u = θ_{a,u}` and `ι_u = θ_{a,u}^M`: there (G2) is exact composition.

*Reformulation.* Put `Q_c = ε_c(G)/ε_c(G_0)`. It is a quotient of `G/G_0`, so a `ϖ`-group.
- (G1) says `[ζ_u] = 1` in `Q_c`.
- Writing `ζ_u = η_u θ_{a,u}`, (G2) says `e_X(η_u) = e_X(η_w)` on the pair of `X`. That is a
  flatness condition on the family `(η_u)` along the joining rows.
- If `x ∈ G` and `ε_c(x)` is a `ϖ'`-element, then `ε_c(x) ∈ ε_c(G_0)`: `x^M ∈ G_0`, with `M` as in
  Lemma C, has the same `L_c`-part. So `[x] = 1` in `Q_c`.
- For any `x ∈ G`, `[x_{ϖ'}] = 1` and `[x_ϖ] = [x]` in `Q_c`: `x_{ϖ'}` is a `ϖ'`-element and `Q_c`
  a `ϖ`-group, and `x = x_ϖ x_{ϖ'}`. (Repair: an earlier version said `[x_{ϖ'}] = [x]`, which is
  false whenever `[x] ≠ 1`. Nothing used it.)

## 3. Lemma G\*: bases chained along the classes

Let `Λ ⊆ L_c` be the set of non-global levels of `L_c`. For `l ∈ Λ` the `l`-classes are as in
`bci-2m-ostar.md` (components joined by chains of joining rows that see `l`). Two facts:
- (Θ) If `u`, `w` lie in one `l`-class, `l ∈ Λ`, then `θ_{u,w}` has multiplier 1 at `l` on every
  `l`-fibre of the web (2a item 3 and Lemma Theta; `l ∈ L_in`).
- At a global level every `θ_{u,w}` has multiplier 1 there.

**Lemma G\*.** Suppose
- (Ch) the partitions into `l`-classes, `l ∈ Λ`, form a chain under refinement. Write
  `Λ = {l_1, …, l_r}` with the `l_1`-classes finest and the `l_r`-classes coarsest, and `C_j(u)`
  for the `l_j`-class of `u`.
- (Out) (only when `Λ ≠ ∅`) every joining row that sees a level of `L_out` sees a level of `Λ`
  whose classes are the `l_1`-classes.

Then the class step closes on `K`. When `Λ = ∅` there is no condition, and this is Lemma C for
clusters with every level of `L_c` global.

*Construction.*
- Fix a base `b_j(C)` in each `l_j`-class `C`; write `b_j(u) = b_j(C_j(u))` and
  `b_{r+1}(u) = a`.
- By (Ch), `C_j(u)` determines `C_{j+1}(u)`. So `y_j(u) = (θ_{b_j(u), b_{j+1}(u)})_{ϖ'}` depends
  only on `C_j(u)`.
- Put `Y(u) = y_r(u)^{-1} ⋯ y_1(u)^{-1} ∈ G_0`, then `ζ_u = Y(u) θ_{b_1(u), u}` and
  `ι_u = Y(u) (θ_{b_1(u), u})_{ϖ'}`, and apply Lemma G.

*Proof.*
1. *`Y(u)`, `ι_u ∈ G_0`.* A `ϖ'`-part has trivial `y_i`-part (the `y_i`-part has `ϖ`-order).
2. *(G1).* `u` and `b_1(u)` lie in one `l_1`-class, hence, by (Ch), in one `l_j`-class for every
   `j`. By (Θ) and the global levels, `θ_{b_1(u),u}` has multiplier 1 at every level of `L_c`.
   So `ε_c(θ_{b_1(u),u})` is unitriangular, of order a product of primes `p_l`, `l > i`, hence a
   `ϖ'`-element. It equals `ε_c` of its `ϖ'`-part. So `ε_c(ζ_u) = ε_c(Y(u)) ε_c(θ_{b_1(u),u}) =
   ε_c(ι_u)`.
3. *(G2).* Let `X` be a joining slice between `f ∈ Γ_u` and `g ∈ Γ_w`, and `j_0` the least `j`
   with `l_j ∈ L_X` (`j_0 = r + 1` if `X` sees no level of `Λ`). Then
   `ζ_u θ_{u,w} ζ_w^{-1} = Y(u) θ_{b_1(u), b_1(w)} Y(w)^{-1}`.
   - *`j ≥ j_0`.* `X` sees `l_{j_0}`, so `u`, `w` lie in one `l_{j_0}`-class, hence in one
     `l_j`-class for every `j ≥ j_0` (Ch). So `b_j(u) = b_j(w)` and `y_j(u) = y_j(w)` for
     `j ≥ j_0`. Call `T = y_r^{-1} ⋯ y_{j_0}^{-1}` the common factor (`T = 1` if `j_0 = r + 1`).
   - *`j < j_0`.* `b_j(u) ∈ C_j(u) ⊆ C_{j'}(u)` and `b_{j+1}(u) ∈ C_{j+1}(u) ⊆ C_{j'}(u)` for
     every `j' > j`. So `θ_{b_j(u), b_{j+1}(u)}` has multiplier 1 at every level of `Λ` that `X`
     sees (their indices are `≥ j_0 > j`), and at the global levels.
   - *The levels of `L_X`.* If `j_0 > 1`, then `X` sees no level of `L_out`: by (Out), a slice that
     sees an outside level sees a level of `Λ` with the `l_1`-classes, and then `j_0 = 1`. So
     every level of `L_X` is global or in `Λ`.
   - *So, for `j < j_0`,* `e_X(θ_{b_j(u),b_{j+1}(u)})` is unitriangular on `L_X`, a
     `ϖ'`-element. Hence `e_X(y_j(u)) = e_X(θ_{b_j(u), b_{j+1}(u)})`, and the same holds for
     `w`.
   - *Telescoping.* Then `e_X(y_{j_0 − 1}(u)^{-1} ⋯ y_1(u)^{-1}) = e_X(θ_{b_{j_0}(u), b_1(u)})`,
     since the `θ` compose exactly. So
     `e_X(ζ_u θ_{u,w} ζ_w^{-1}) = e_X(T θ_{b_{j_0}, b_1(u)} θ_{b_1(u), b_1(w)} θ_{b_1(w), b_{j_0}} T^{-1}) = 1`,
     with `b_{j_0} = b_{j_0}(u) = b_{j_0}(w)`.
   - When `j_0 = 1` nothing about `L_X` is used, so outside levels are allowed there. ∎

*Refinement* (repaired: stated as what the proof uses). About the levels of `L_c \ Λ` the proof
uses only:
- in step 2, that `θ_{b_1(u),u}` has multipliers of `ϖ'`-order there on the fibres of `Γ_u`;
- in step 3, that `θ_{b_j(u),b_{j+1}(u)}`, `j < j_0`, has multipliers of `ϖ'`-order there on the
  fibre `g` of each joining slice `X` with `j_0(X) > j`.

So `Λ` may be any set of levels of `L_c` outside which this holds; "global" is one way to get it.
With `Λ = ∅` (so `r = 0`, `b_1 = a`, `Y = 1`, `ζ_u = θ_{a,u}`, `ι_u = θ_{a,u}^M`) step 3 is exact
composition and uses nothing, and step 2 asks exactly that no level of `L_c` be bad for `a`. So
Lemma G\* with `Λ = ∅` *is* Lemma C, in full, not only where every level of `L_c` is global.

*What it closes, in the table of `bci-2m-ostar.md` section 5 (any `k`).*
- One non-global level `l*` (rows 5–7, 8a, 8b), when every joining row that sees an outside level
  sees `l*`. No nest is needed and `l*` need not be the largest level of `L_c`. With one level
  (Ch) is empty, and `ζ_u = (θ_{a, b(u)})_{ϖ'} θ_{b(u), u}`: go from the class base to `u`, then
  from `a` to the class base by the part of `θ_{a,b(u)}` that has no `y_i`-part.
- Row 8c when the classes of the non-global levels are nested, under the same condition. In the
  families of `scripts/bci_2m_ostar.js`, two non-global levels seen by the joining rows at even
  positions have equal classes.
- Row 8d when (Ch) and (Out) hold: (H\*) plays no role.

*Why the pure-part step of Lemma F is not needed.* Lemma F corrects `θ_{a,u}` at `l*` by the pure
`l*`-part of `θ_{b,a}`. The pure part of a slice-keeping map keeps a slice only under nests (Lemma
N). Lemma G\* corrects instead by the whole element `(θ_{a,b})_{ϖ'}`, a power, which keeps every
slice. The cost is in (G2), on the joining rows that miss `l*`. There the `ϖ'`-parts must act as
the elements themselves, which fails when such a row sees a `ϖ`-multiplier at an outside level.
That is (Out).

## 4. What is left: (O\*\*\*)

**(O\*\*\*).** Let `K` be a cluster at level `i`, `2 ≤ i ≤ k − 3`, in branch 4, with a bad level,
outside "(H\*) and `L_B ⊆ L_in`" (Lemma H\*), and with Lemma F not applicable. Suppose one of the
following holds:
- (X) *crossing classes:* two levels of `Λ` whose partitions into classes are not comparable;
- (O′) *(Ch) holds, (Out) fails:* some joining row sees a level of `L_out` and no level of `Λ` with
  the finest classes.

Then there are maps `M_u` as in (O\*) (`bci-2m-k5.md` section 4).

For `k = 5` (level 2, `L_K = {3, 4, 5}`):
- (X) needs two levels of `L_c` (so `|L_c| ≥ 2`) that are seen by different joining rows. Example
  on `Z_6`: 4 seen by the row at position 3 (classes `u mod 3`), 5 seen by the rows at 2 and 4
  (classes `u mod 2`).
- (O′) needs `|L_c| ≤ 2`, with an outside level seen by a joining row that misses the finest bad
  level. Example: `L_in = {3, 4}`, 4 bad and seen by the joining rows at even positions, 5 outside
  and seen by those at odd positions.

The tests (section 5) realised (X), not (O′): in every R2 chord the joining rows that see 5 also
saw a level of `Λ` with the finest classes, or were empty. **Both are open.** (Later: the reason
is that `c'` there has different multipliers at 5 on the two ends of every odd joining row, which
makes those rows full in `y_5`. `bci-2m-ostar3.md` section 4 realises (O′) with a multiplier at 5
that follows the position mod 3, and takes (X) further.)

*Why Lemma G\* stops at (X).*
- With crossing classes take joint bases `b_J`, `J = C(u) ∩ D(u)`. Then (G1) holds for
  `ζ_u = Y(J) θ_{b_J, u}` with any `Y(J) ∈ G_0`.
- (G2) asks `e_X(Y(J)) e_X(θ_{b_J, b_{J'}}) = e_X(Y(J'))` along every joining slice. The natural
  choice `Y(J) = (θ_{a,b_J})_{ϖ'}` needs `(αβ)_{ϖ'} = α_{ϖ'} β` for `α = e_X(θ_{a,b_J})` and the
  unitriangular `β = e_X(θ_{b_J,b_{J'}})`.
- That fails as soon as they do not commute. Smallest case: `α` a multiplier `μ` of order 5 at
  one level, `β` a translation by 1 there. Then `α_{ϖ'} β = β`, but `αβ` has order 5, so
  `(αβ)_{ϖ'} = 1`.
- The tests agree: Lemma G\* fails on all 23 crossing instances of family X45 (section 5).

*Why Lemma G may not reach (O′) at all.* Take a joining slice `X` between `u` and `w` that sees
an outside level and no level of `Λ`. (G1) and (G2) then ask for elements `ζ_u`, `ζ_w` with
`e_X(ζ_u θ_{u,w} ζ_w^{-1}) = 1` whose classes in `Q_c` are trivial. Suppose every element of `G`
carries one sign at the bad level and at the outside level, as in family R2 (`c'` has sign `−1` at
4 and at 5 on every fibre). Then the outside sign of `θ_{u,w}` must be undone by an element that
does not touch the bad level, and I see none. This is a heuristic, not a proof that Lemma G fails.
For (O′) a mixed map seems needed, which brings back (P2) of `bci-2m-ostar.md`.

*A partial step for (X), not enough to close it.* Take the `l`-part of `M_u` from
`θ_{b_l(u), u}` at each `l ∈ Λ` (`b_l(u)` a base of the `l`-class), and from `θ_{a,u}` at the
other levels of `L_B`.
- Suppose no joining row sees two levels of `Λ`, and every joining slice that sees `l ∈ Λ`
  satisfies (N<) and (N>) of Lemma N at `l`. Then this map keeps every joining edge:
  - the bases are constant on classes, so Lemma E gives `R = 1`;
  - on such a slice, `M_u = π_l(ε(θ_{b_l(u), a})) ∘ ε(θ_{a,u})` by (Mix1), and Lemma N gives the
    pair, as in step 1 of Lemma F.
- What fails to be proved is the inside edges, (P1) of `bci-2m-ostar.md`. Steps 2–3 of Lemma F
  need the lower part of `θ_{b_{l_2}(u), u}` free of `ϖ`-multipliers, for the higher level `l_2`
  of two crossing levels. But it has one at `l_1` when `b_{l_2}(u)` and `u` lie in different
  `l_1`-classes. With crossing classes some `l_2`-class meets two `l_1`-classes, so this happens
for some `u` whatever the bases. The inside slices
  that see both `l_1` and `l_2` would also need Lemma N at each, which asks for nests between them.
- So the open step for (X) is (P1) for this map, or a different construction.

## 5. Tests (`scripts/bci_2m_ostar.js`, extended)

*New in the script.*
- Multipliers by a position function: `mult: {l: [r, g]}` gives `π` the multiplier `g^(pos mod r)`
  at level `l`.
- Roles per joining row (`byD`).
- The recipe `lemmaG` (Lemma G\*: `ζ_u`, `ι_u` as in section 3, with `Λ` the non-global levels of
  `L_c` from `π(H_l)`, ordered finest first), and its control `lemmaG0` (`Y = 1`).
- Tags `Lam` (the set `Λ`), `CROSS` ((Ch) fails), `OUT` ((Out) fails), and `+G` (both hold).
  `LEMMA-G-FAIL` is printed when `lemmaG` fails under its hypotheses.

*New families* (30030; `ϖ = {2, 5}`; 5 divides `11 − 1`, so a multiplier of order 5 at level 4 is
bad):
- `O43q`, `O45q`: as `O43`, `O45`, with multiplier 3 (order 5 mod 11) at level 4 on odd
  positions.
- `X45`, `X45b`: crossing classes. 4 is seen by the joining row at position 3, 5 by those at 2
  and 4. `π` has multiplier `3^(pos mod 3)` at level 4 and `(−1)^pos` at level 5.
- `R2`, `R2q`: an outside level on the joining rows that miss the bad level. `L_in = {3, 4}`;
  joining rows at even positions see 3, 4, 5 (4 nested over 3); those at odd positions see 3, 5.

*Results.* 19 runs, each `node scripts/bci_2m_ostar.js 3,5,7,11,13 FAM 6 2 SEED TL` under 5
minutes, several at a time on four cores:
- seeds 71, 75, 83 (`TL` 270);
- seeds 91–94, 101, 103–105, 111–118 (`TL` 200).

A run cut off by the 5-minute limit counts up to its last `CHORD` line.

The table counts the instances and, for each map, the number where it was a uniform web
automorphism.
- `bad` is sampled from `θ_{0,u}`, as in `bci-2m-ostar.md` section 7.
- `Λ` is the set of non-global levels of `L_c`, read from `π(H_l)`.
- `hyp`: `C` (no bad level), `F` (Lemma F's hypotheses) or `open`; `+G` when (Ch) and (Out) hold.
- The families O43, O45 and O5 are those of `bci-2m-ostar.md`, rerun with the new maps.

| family | `bad` / `Λ` | hyp | instances | `y2only` | `lemmaC` | `lemmaF` | `perLevel` | `lemmaG` | `lemmaG0` |
|---|---|---|---|---|---|---|---|---|---|
| O43 | - / - | C+G | 14 | 14 | 14 | 14 | 14 | 14 | 14 |
| O43 | - / 5 | C+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| O43 | 4 / 4 | open+G | 4 | 0 | 0 | 4 | 4 | 4 | 4 |
| O43 | 4 / 45 | open+G | 4 | 0 | 0 | 4 | 4 | 4 | 4 |
| O43q | - / - | C+G | 12 | 12 | 12 | 12 | 12 | 12 | 12 |
| O43q | - / 5 | C+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| O43q | 4 / 4 | open+G | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| O45 | 4 / 4 | F+G | 8 | 4 | 4 | 8 | 8 | 8 | 8 |
| O45 | 45 / 45 | open+G | 8 | 0 | 0 | 8 | 8 | 8 | 8 |
| O45q | 4 / 4 | F+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| O45q | 45 / 45 | open+G | 3 | 0 | 0 | 3 | 3 | 3 | 3 |
| O5 | - / - | C+G | 14 | 4 | 14 | 14 | 14 | 14 | 14 |
| O5 | - / 4 | C+G | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| O5 | 5 / 5 | open+G | 11 | 0 | 0 | 11 | 11 | 11 | 11 |
| R2 | - / - | C+G | 26 | 26 | 26 | 26 | 26 | 26 | 26 |
| R2 | 4 / 34 | open+G | 4 | 0 | 0 | 0 | 4 | 4 | 4 |
| R2 | 4 / 4 | open+G | 14 | 6 | 6 | 0 | 14 | 14 | 14 |
| R2q | - / - | C+G | 11 | 11 | 11 | 11 | 11 | 11 | 11 |
| R2q | - / 3 | C+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| R2q | 4 / 34 | open+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| R2q | 4 / 4 | open+G | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| X45 | 4 / 4 | open+G | 4 | 0 | 4 | 4 | 4 | 4 | 4 |
| X45 | 45 / 45 (crossing) | open | 23 | 0 | 0 | 23 | 23 | 0 | 0 |
| X45 | 5 / 5 | open+G | 31 | 0 | 0 | 31 | 31 | 31 | 31 |
| X45b | - / - | C+G | 23 | 0 | 23 | 23 | 23 | 23 | 23 |
| X45b | 4 / 4 | F+G | 15 | 0 | 15 | 15 | 15 | 15 | 15 |

Babai: 276 regular elements, 99 of Babai type `T` (a translate) and 177 of type `Tu` (a unit image and a translate); 157 of them in the families with a multiplier of order 5 at level 4 (O43q, O45q, X45, X45b, R2q). **No Babai failure.**

What this shows and does not show:
- `lemmaG` never failed where (Ch) and (Out) hold, including the 8a, 8b and 8c instances of the
  old families and the instances with multipliers of order 5.
- *The recipe conjectured in `bci-2m-ostar.md` section 5 is not universal.* The column `lemmaF`
  (bad levels from their class bases, the rest from `a`) failed on 18 R2 instances where
  `perLevel` and `lemmaG` both worked. On 14 of them `Λ = {4}` is the set of bad levels, and
  that column is exactly the recipe stated there. On the others level 3 is non-global but not
  bad, and the stated recipe would take it from its class bases. Which level makes the
  difference with `perLevel` was not isolated. What survives is the per-level recipe, unproved.
- On the crossing instances of `X45`, `lemmaG` and `lemmaG0` failed as predicted (section 4), and
  `perLevel` worked.
- (Correction, `bci-2m-ostar3.md` section 1: for `|Λ| ≥ 2` the script composed `Y` in the order
  opposite to Lemma G\*, so the `lemmaG` column tested the reversed map on O43, O45, O45q and R2
  with `Λ` of two levels. A rerun in the right order worked on 7 O45 instances.)
- `lemmaG0` (no `Y`) worked wherever `lemmaG` did. In these families the parts
  `(θ_{a,b})_{ϖ'}` act trivially on the joining slices that miss the bad level, so the factor `Y`
  is not exercised.
- An option making the shifts of `π` depend on the position was tried and dropped: the orbit
  closures then fill every joining slice ("no `B`" in every chord).
- The other limits of `bci-2m-ostar.md` section 7 remain:
  - `H_2 = 0`, one cluster, positions `Z_6`;
  - elements conjugate to `t` by a uniform `π` (section 1, last item);
  - no full automorphism group.

## 6. Second reading of sections 2–4

Read line by line against `bci-2m-ostar.md` (sections 0–4) and `bci-2m-k5.md` (sections 3–4).
Verdicts: **Lemma G holds; Lemma G\* holds; the analysis of section 4 is right.** The repairs
are written in above. What was checked:

- *`M_u` is a bijection on each fibre.* It is triangular: each `l`-part is `y_l ↦ λ y_l + β`
  with `λ ≠ 0`, coefficients functions of the coarser input coordinates. It fixes `s`.
- *Inside edges (step 2 of Lemma G).*
  - The `(y_i, L_in)`-coordinates of `M_u(P)` and `ι_u(P)` agree for every point `P` of a fibre
    of `Γ_u`. At `y_i` both are the identity. At `L_in \ L_B` the parts are equal as functions
    of the input. At `L_c` the parts of `ζ_u` and `ι_u` depend only on the `L_c`-coordinates
    ((T), (I)), and (G1) makes them equal.
  - The question whether agreement of `L_c`-parts is enough when the `(L_in \ L_B)`-part of `ι_u`
    is sheared over `L_c`-coordinates has the answer yes. The shear is a function of the input
    point, which is the same for `M_u` and `ι_u` (repair in step 2).
  - Only the fibres of `Γ_u` enter, hence the repair of (G1).
- *Joining edges (step 3).*
  - The pair `(M_u(f), M_u(g))` acts on `V/Per(X)` as `ζ_u`. The `l`-part of `ζ_u`, `l ∈ L_X`,
    depends only on the `L_X`-coordinates, by (T), on every fibre of `K` (every joining row
    joins every fibre).
  - `R` acts on `V/Per(X)` as `e_X(ζ_u θ_{u,w} ζ_w^{-1})`, since `e_X` is a homomorphism and the
    `L_X`-parts of `M_u(g)`, `M_w(g)` are those of `ζ_u`, `ζ_w`.
  - The `y_i`-part of `R` is that of `θ_{u,w}` on `g`. It does no harm because joining rows are
    constant in `y_i`. The note did not say so (repair).
- *Lemma G\*: the construction.*
  - `y_j(u)` depends only on `C_j(u)`, because `C_j(u)` determines `b_{j+1}(u)` by (Ch).
  - `Y(u)` runs from `a` to `b_1(u)` through `b_r(u), …, b_2(u)`, with the convention
    `θ_{x,y} θ_{y,z} = θ_{x,z}` of `bci-2m-ostar.md` (Lemma E).
- *The `ϖ'`-parts.* Every `ϖ'`-part in the proof is the `ϖ'`-part of one element: `θ_{b_j,b_{j+1}}`
  or `θ_{b_1,u}`. The proof uses only two identities:
  - `e_X(x_{ϖ'}) = e_X(x)_{ϖ'}`, because `x_{ϖ'} = x^N` with `N ≡ 1` modulo the `ϖ'`-part of
    `ord x` and `N ≡ 0` modulo its `ϖ`-part, and `ord e_X(x)` divides `ord x`;
  - `z_{ϖ'} = z` for a `ϖ'`-element `z`, applied to the unitriangular `e_X(θ_{b_j, b_{j+1}})`.

  `ι_u = Y(u) (θ_{b_1(u),u})_{ϖ'}` is a product of `ϖ'`-parts, not the `ϖ'`-part of a product. It
  is used only through `ι_u ∈ G_0` and through the homomorphism `ε_c`. No `ϖ'`-part of a composite
  is taken anywhere. The one false statement about `ϖ'`-parts was in the reformulation of
  section 2, which nothing uses (repaired).
- *Where (Ch) and (Out) are used.*
  - (Ch): in the construction (`y_j` well defined), in (G1) (`u ~ b_1(u)` at every `l_j`), and in
    step 3 for `j ≥ j_0` (`b_j(u) = b_j(w)`).
  - (Out): once, in step 3 for `j < j_0` when `j_0 > 1`. There it makes every level of `L_X`
    global or in `Λ`, so that `e_X(θ_{b_j,b_{j+1}})` is unitriangular.
- *Telescoping.* It is exact: `e_X(Y(u)) = e_X(T) e_X(θ_{b_{j_0}(u), b_1(u)})`, and the same for
  `w`, with the same `T` and `b_{j_0}`. When `j_0 = 1` the identity holds in `G` itself.
- *Lemma C inside Lemma G\*.* As written ("where every level of `L_c` is global") it is right
  but weaker than possible. With the refinement stated as what the proof uses, `Λ = ∅` gives
  Lemma C exactly (repair).
- *Section 4.*
  - The counterexample to `(αβ)_{ϖ'} = α_{ϖ'} β` is right: `y ↦ μ(y + 1)` with `μ` of order 5
    has order 5.
  - The partial step for (X) is right as far as it goes. `bci-2m-ostar3.md` section 3 proves
    the (P1) step it leaves open, at the higher crossing level, from a consequence of (T) that
    crossing classes force.
  - The heuristic for (O′) is superseded by `bci-2m-ostar3.md` section 4.

