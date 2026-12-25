# Every chord on `2m` notes, `m` odd squarefree: an induction on the number of primes

**A shorter proof, checked in Lean:** `bci-2m-uniform-route.md` uses one step, the same at every
level, and covers every squarefree `n`. All of it is proved in Lean except the cited step on dihedral
groups (DMMS Theorem 5.4 and its adaptation). The text below is the longer proof on paper; its
"not formalised in Lean" is about this text as written.

**Status, every `k`.** Every chord on `n = 2m` notes, `m` odd squarefree, is determined by its
web up to `x ↦ rx + t` (`Z_{2m}` is BCI): **proved on paper for every `k` given the cited
results; read end to end by one referee; not formalised in Lean; tested by computer on samples
only** (`k = 4`: 2310, 2730, 6006, 6090, 10374; `k = 5`: 30030; the end-to-end runs of
`scripts/bci_2m_end_to_end.js` for `k = 1, …, 5`; for `k ≤ 3` also the samples of
`bci-2qrp-proof.md` and the notes on 210, 330, 462), **which check the proof's constructions and
not the theorem itself for `k ≥ 5`.** With odd squarefree `n` (Kovács–Somlai, arXiv:2509.02778,
2025, Theorem 1.3, p. 2) this gives every squarefree `n`.

*The cited results it rests on* (section 2, with pages): DMMS Theorem 5.4 (arXiv:2602.08802,
pp. 12–15) with the `D_{4d}` adaptation of `bci-2qp-draft.md`; Muzychuk 1999 (Discrete Math.
197/198, 589–606), Theorem 1.8 (p. 593) and Theorem 4.9 (p. 603), which rest on the
classification of finite simple groups; Schur–Zassenhaus, through PaperLib's Hall conjugacy
theorem (AI-written and agent-reviewed; `exists_conj_eq_of_coprime` in
`MusicConjectures/Chords/BCITwoM.lean`) and Mathlib's complement theorem
(`Subgroup.exists_right_complement'_of_coprime`, cited by Lemma H and Lemma H\*, which the
uniform class step now supersedes); Shapiro's lemma; Babai's lemma; Kovács–Somlai; Pálfy 1987
and Muzychuk–Ponomarenko 2020 (Theorem 2.1, p. 4), through the `2m` theorem.

*Proof order for general `k`*, with where each step is proved now:
1. Reduction to aperiodic chords and the divisors, by induction on `k` (section 3); the chain
   (Lemma 4.1, with minimal blocks of even size), the fibre step and the normal form (section 4).
2. The bottom level (section 8.4, where (K) and Gap 1 are stated for every `k` with
   `N = p_2 ⋯ p_{k−1}` and `e = ∏_{l∈L1} p_l`): case (a) and Lemma 5.2 as in the `2qrp` text;
   Lemma 5.1 and case (c) by (K) (proof: `bci-2m-k4-rest.md` section 1); case (b) by Gap 1
   (proof: `bci-2m-gap1-k4.md` sections 1–3), with the killing computation for multipliers `a`
   on `M` and `b` off `M`.
3. The fibre steps at each level (section 4, item 5 of the `2qrp` fibre step).
4. The row calculus: Lemma S and its corollary, 6.2\*\_j, 4.2\*\_j, 4.4\*\_j at every level
   (section 7; proof in `bci-2m-k5.md` section 2); Lemma T, the twin criterion
   (`bci-2m-k4-rest.md` section 0).
5. Equal translations at each level `i ≤ k − 2`: repair A (section 8.3).
6. The class step at every middle level `2 ≤ i ≤ k − 1` (section 8.2):
   `bci-2m-class-step-uniform.md` (Lemma Tr, the transfer, and Lemma Q, with the facts (F1)–(F7)
   of that note), with Lemma Theta and the twin step (`bci-2m-k4-rest.md` section 2a item 2,
   section 2).
7. Level `k − 1` hands its translations to the twist lemma, and the top level `k` is the twist
   and fibre lemmas (section 8.1); the assembly (section 8.5).

*Superseded as parts of the proof* (kept as records, statements not withdrawn): R1 and Lemma
NGA (`bci-2m-r1-gap1.md`, `bci-2m-nga.md`; replaced by Lemma S); the class step by cases: Lemma
R and Lemma H\* (`bci-2m-k5.md`), `bci-2m-ostar.md`, `bci-2m-ostar2.md`, `bci-2m-ostar3.md`, and
at `k = 4` Lemma H, (O2), (O4) and the case tree (`bci-2m-o123.md`, `bci-2m-o4.md`, with
`bci-2m-mixed.md`, `bci-2m-rstar.md`, `bci-2m-rss.md` and Cases I–III of `bci-2m-k4-rest.md`
section 2); the earlier forms of sections 7, 8.2 and 8.3, and sections 9–12 (the first audit).

*What was refereed*, pass by pass:
- *Referee of the gaps* ("Adversarial referee of the gaps" below): sections 1–11 for every `k`;
  the reduction, the chain, the period groups, Lemma 4.3w, `Φ_0`, the rule for representatives
  and Lemma 6.2\* hold, with repairs; it named the gaps.
- *Referee of the `k = 4` proof* ("Adversarial referee of the `k = 4` proof"): the `k = 4` proof
  as one text, among it the skeleton of sections 1–8, the bottom level, Lemma T, (K), Gap 1's
  `Ψ`, level 3 and the top level; two repairable gaps, repairs written in.
- *Second referee at `k = 4`:* Lemma H, (O2), (O4) with the notes they rest on, no mathematical
  gap; of the repairs between the two, Lemma T, the twin step, section 2a items 1–3 of
  `bci-2m-k4-rest.md` (Lemma Theta among them) and R1 Steps 2–4. It only skimmed the earlier
  8.3 and `bci-2m-nga.md` section 2.
- *Referee of `bci-2m-k5.md`* (its section 9): Lemma S, Lemma H\*, (K) and Gap 1 for every `k`
  hold; Lemma R only where it could break; it found the gap in the earlier 8.3.
- *Second readers* of `bci-2m-ostar.md` (`bci-2m-ostar2.md` section 1) and of Lemmas G, G\*
  (`bci-2m-ostar2.md` section 6): parts now superseded.
- *Referee of the class step and of repair A* (`bci-2m-class-step-uniform.md`, section
  "Referee"): both hold, no gap; two wording repairs, written in. It took as given the cited
  results, Lemma S, (K), Gap 1, the bottom level, the chain and the top level.
- *End-to-end read.* One referee read the general-`k` chain as a single text, in the proof order
  above, with the notes it cites (`bci-2qrp-proof.md`, `bci-2m-k5.md`,
  `bci-2m-class-step-uniform.md`, `bci-2m-k4-rest.md`, `bci-2m-gap1-k4.md`, `bci-210-proof.md`).
  Verdict: **no gap; proved on paper for every `k` given the cited results, after short
  repairs.** It read Lemma Theta's proof for a general level: it holds, and needs only
  `c_l | δ`, `⟨c'⟩` regular on the `l`-components, and 6.2\*\_l. Its repairs:
  - M1 (mathematical): fact (F7) of the class-step note was false as stated (a row of `N*_i`
    can join two clusters and see `y_i`; example there, on 210); (F7) restated and step 8 of
    Lemma Q repaired (`bci-2m-class-step-uniform.md`, sections 0 and 2).
  - M2 (a missing computation): in case (b) of the bottom level, `Ψ` has multiplier `a` on `M`
    and `b` off `M` with `a/b = m`, while the killing criterion of `bci-2qrp-proof.md` section 5
    covers `b = 1` only; the computation for any `a`, `b` is now in section 8.4 and in
    `bci-2m-gap1-k4.md` section 3.
  - Wording: the body of sections 7, 8.2, 8.4, 8.5 states the final argument (W1); the labels
    (F1), (F4) are told apart where the chain cites them (W2); (K) and Gap 1 are stated once for
    general `k` in 8.4 (W3); the fibre step's items 1–3 need only `g, t̄_ℓ ∈ K_X` (W4, section
    4); Lemma 4.1 with a minimal block of even size inside a side (W5, section 4 and
    `bci-210-proof.md` Lemma 4.1).

  M1 and M2 (and the wording repairs) were written in after the read.
- **The repairs M1 and M2**, read by a further referee, with every place of the proof chain
  that used the earlier form of (F7): both hold. That reader asked for one rewording, the proof
  sketch of Lemma 6.2\*\_j in section 7 (the power `ζ^N` has multiplier 1 only under the
  hypothesis to be refuted, as in `bci-2m-k5.md` section 2), and two additions to the case of
  even-size blocks in Lemma 4.1; they are written in. Tests: the example on 210 with negative
  controls, and new runs of `scripts/bci_2m_end_to_end.js` on three odd primes. Not checked by
  that reader: the cited papers, and four or more odd primes by computer.
  *Not read by it:* the cited papers; `bci-2qp-draft.md` outside its lines on the
  `D_{4d}` adaptation, so not the `2m` theorem nor the `2qp` result; parts of
  `bci-210-proof.md`; in `bci-2qrp-proof.md`, the sub-cases of case (b) at `k = 3` and section 7
  were not re-checked; the superseded notes; the notes on 330 and 462. Its test was the
  end-to-end script, now `scripts/bci_2m_end_to_end.js` (section "End-to-end runs").

*Open:* `n = 4m` (60, 84, …); the Lean proof.

*A simplification* (the end-to-end referee's remark; not yet written out, and the text keeps the
inputs of section 2). The general text also works for `k = 1, 2, 3`, so the induction can start
at `n = 2`. Then the `2m` theorem (with Pálfy and Muzychuk–Ponomarenko), the `2qp` result and
the `2qrp` theorem are not needed as inputs; DMMS, Muzychuk 1999 and Kovács–Somlai (for the odd
divisors) remain. Shapiro's lemma can be dropped, and Schur–Zassenhaus replaced, from the normal
form on, by an explicit averaging word in `t` and `c'` (the word `scripts/bci_2m_end_to_end.js`
uses).

This note writes the proof of `bci-2qrp-proof.md` (three odd primes, refereed) for
`n = 2m`, `m = p_1 p_2 ⋯ p_k` odd squarefree, `p_1 < ⋯ < p_k`, as one induction with one class
step per level. Sections 1–8 state the final argument for every `k`, with the notes they cite
(proof order at the top); where a section first read otherwise, its earlier form is kept in a
marked remark. Sections 9–12 are the record of the first audit, which named three gaps; all are
closed (section 9 says where). The sections after 12 record the work on `k = 4` and `k ≥ 5`, in
the order it was done. For `k ≤ 3` nothing here is needed: the cited `2qrp` theorem covers it
(but see the simplification above).

## 1. Statement, coordinates, levels

Chords, webs, `Ĝ`, `G`, `T = ⟨t⟩`, the side swap `d`, `R_1`, aperiodic, BCI, Babai's form,
`C' = ⟨c'⟩`, `R_2`: as in `bci-2qrp-proof.md`, section 1. The note clock with `n` notes is
`Z_n` (pitch classes, adding 1 is a step of the scale).

**Coordinates.** By Chinese remainders, on both sides,

`Z_n = Z_2 × Z_{p_1} × ⋯ × Z_{p_k}`, points `(ε, y_1, …, y_k)`.

Write `m_{<i} = p_1 ⋯ p_{i−1}`, `M_{≥i} = p_i ⋯ p_k`, `M_{>i} = p_{i+1} ⋯ p_k`, so that
`Z_n = Z_{2m_{<i}} × Z_{M_{≥i}}` and a point is `(D, z)` with `D` its *position at level `i`*.

- The *`i`-fibres* (`1 ≤ i ≤ k + 1`) are the sets with `(ε, y_1, …, y_{i−1})` fixed: an
  `i`-fibre has `M_{≥i}` points and is cut by `y_i` into `p_i` fibres of level `i + 1`.
  `1`-fibres are the *classes* (`ε` fixed), `(k + 1)`-fibres are points. In the 2qrp text
  (`k = 3`, `q, r, p = p_1, p_2, p_3`): classes, `rp`-fibres, `p`-fibres.
- *Level `i`* is the prime `p_i`; its coordinate `y_i` is written `s` when `i` is fixed.
- The *row* of `D ∈ Z_{2m_{<i}}` at level `i` is `A_D = {z : (D, z) ∈ A} ⊂ Z_{M_{≥i}}`, and its
  *slices* are `A_{D,s} = A_{(D,s)} ⊂ Z_{M_{>i}}`, `s ∈ Z_{p_i}`: **a slice at level `i` is a
  row at level `i + 1`.** At level `k` the slices are subsets of a point (empty or full); at
  level `k − 1` they are subsets of `Z_{p_k}`; at level `i ≤ k − 2` they are subsets of a
  product of at least two cyclic groups of distinct prime orders.
- `N*_i` is the set of positions `D ∈ Z_{2m_{<i}}` whose row is not constant in `s`;
  `H_i = ⟨N*_i − N*_i⟩ ≤ Z_{2m_{<i}}`. *`i`-components*: note `i`-fibres in a coset of `H_i`
  with the block `i`-fibres joined to them by rows of `N*_i`. In the 2qrp text `N*_2 = N*`,
  `H_2 = H`, and the `3`-components are the `p`-components, `H_3 = H_p`.
- The *half* `η ∈ Z_2` is the position at level 1: `A_η ⊂ Z_m`, with slices `A_{η,w}`,
  `w ∈ Z_{p_1}` (the rows of section 5 of the 2qrp text).

**Periods of slices.** For `X ⊂ Z_M`, `M` squarefree, `Per(X) = {c : X + c = X}` is a subgroup,
hence `Per(X) = ∏_{j∈J} Z_{p_j}` for a set `J` of primes of `M`: `X` is the preimage of an
aperiodic set in the other coordinates. Say `X` *sees* coordinate `j` when `j ∉ J`. A
non-empty, non-full subset of `Z_ℓ`, `ℓ` prime, sees its coordinate; a subset of `Z_a × Z_b`
can see one coordinate only (`S × Z_b`, `Z_a × X`), as in the 2qrp text's `Per(Y)`. Two facts
replace "a non-trivial subset of `Z_p` has no translation symmetry":
- (P1) the translation carrying `X` onto a translate `X'` is unique modulo `Per(X)`;
- (P2) if `kc ∈ Per(X)` with `k` prime to `M`, then `c ∈ Per(X)`.

A slice row `X ⊂ Z_{M_{>i}}` sees coordinate `j > i` iff some position inside it (some
`(D, s, y_{i+1}, …, y_{j−1})`) lies in `N*_j`: `X + e_j = X` says exactly that every level-`j`
row inside `X` is constant in its first coordinate.

**Theorem (target).** For every odd squarefree `m`, every chord on `n = 2m` notes is BCI,
given the results cited in section 2. *Status:* `k ≤ 3` by citation; every `k ≥ 4` proved on
paper given the cited results, read end to end by one referee; not formalised in Lean; tested on
samples only (status and proof order at the top of this note). The gaps of section 9 are closed:
Gap R in the form used by Lemma S (section 7), Gap 1 in 8.4 (with the general `N`), Gap 2 and the
rest of the class step by `bci-2m-class-step-uniform.md` (8.2).

## 2. Cited results

Results 1–11 of `bci-2qrp-proof.md`, section 2, with the same pages: DMMS (arXiv:2602.08802,
Theorem 5.4, pp. 12–15, with Proposition 3.5, p. 6, Proposition 5.1, p. 11, Lemmas 4.3–4.5 and
Corollary 5.6, p. 16); Muzychuk 1999 (Discrete Math. 197/198, 589–606, Theorem 1.8, p. 593,
Theorem 4.9, p. 603, Lemma 4.8, p. 602; these rest on the classification of finite simple
groups); Schur–Zassenhaus (as PaperLib's Hall conjugacy theorem, AI-written and agent-reviewed,
used as `exists_conj_eq_of_coprime` in `MusicConjectures/Chords/BCITwoM.lean`); Shapiro's
lemma; Babai's lemma; Kovács–Somlai (arXiv:2509.02778, 2025, Theorem 1.3, p. 2: odd squarefree
`n` is BCI); the normaliser of a prime cycle; the `2m` theorem of `bci-2qp-draft.md`
(`gcd(m, φ(m)) = 1`; with Pálfy 1987 and Muzychuk–Ponomarenko 2020, Theorem 2.1, p. 4); the
`2qp` result of `bci-2qp-draft.md`; and

12. **The `2qrp` theorem**, `bci-2qrp-proof.md` (refereed end to end, tested): every chord on
    `2qrp` notes is BCI, given 1–11. Used for `k = 3` and, through section 3, for divisors.

## 3. Reduction to aperiodic chords, and the divisors

**Claim** (`bci-2qrp-proof.md`, section 3, which uses nothing of `k`): if every aperiodic
chord on every divisor of `n` is BCI, every chord on `n` is. Its proof (twin classes are the
cosets of the period group `E`, one subgroup of each order, units lift along
`Z_n^× → Z_{n/e_0}^×`) holds for every squarefree `n`. **Proved.**

**Divisors, by induction on `k`.** The statement carried is

`(BCI_k)`: for every odd squarefree `m` with at most `k` prime factors, every chord on `2m` notes
is BCI.

Odd divisors are covered by Kovács–Somlai; `2` by the `2m` theorem (`m = 1`); a divisor `2m'`,
`m' | m`, `m' ≠ m`, has fewer than `k` primes and is covered by `(BCI_{k−1})`. `(BCI_1)` is the
`2m` theorem (`gcd(p, p − 1) = 1`), `(BCI_2)` the `2qp` result, `(BCI_3)` the `2qrp` theorem.
So for `(BCI_k)` it remains to treat an **aperiodic** chord `A` on `n = 2m`, `m` with exactly
`k ≥ 4` primes. **Proved** (given `(BCI_{k−1})`).

## 4. The chain, the fibre step, normal form

**The chain.** Lemma 4.1 of `bci-2qrp-proof.md` (one DMMS step for webs, for every odd
squarefree `m > 1`) applied to `R_1`, `R_2` with `m`, then in the quotient with `m/p_k`, …,
then with `p_1`: `k` steps, each conjugator lifting and keeping the earlier systems. From now
on `c'` keeps the sides and the `i`-fibres for every `i`. **Proved** (as in the 2qrp text; the
iteration count plays no role). *Groups:* for `i = k, k − 1, …, 1`, `L^{(i)}` is the
stabiliser of the `i`-fibres in the previous quotient (in `G` for `i = k`), `K^{(i)}` its
kernel, and `G^{(i)} = L^{(i)}/K^{(i)}` acts on `Z_{2m_{<i}}` per side. Every element of a
quotient lifts to `L^{(k)} ≤ G` (the 2qrp `L_1`), so a conjugation found in a quotient is
realised in `G`.

*Minimal blocks of even size in Lemma 4.1* (a repair of the end-to-end read, written in after
it). In the proof of Lemma 4.1 (`bci-210-proof.md`) a minimal block inside a side can have even
size `2m'`, `m' > 1` odd, `m' | m` (the case "block size with an odd prime factor"). Its
stabiliser in `R` is then `Z_{2m'} ≤ S`, and the quotient is `D_{2(m/m')}`, acting regularly on
`2(m/m')` blocks: not of the form `D_{4d}` of the induction. The text treated a dihedral
quotient of this type only for the quotient by `⟨z⟩` (`k = 2`, blocks inside the sides). The
same cited theorem covers it: `D_{2(m/m')}`, with `m/m'` odd, is in DMMS's family `𝓡` (type
(b), Sylow 2-subgroup `Z_2`), as `D_{2m}` is (`bci-2qp-draft.md`, "Adapting Theorem 5.4 to
`R = D_{4m}`"), so DMMS Theorem 5.4 (pp. 12–15) applies to it directly, and its exceptions
(`|ℬ| = 12, 24`) do not occur: `2(m/m')` is twice an odd number, never 12 or 24. If `m' = m`
the block is a whole side, the quotient has two points and there is nothing to do there. The
block itself, of squarefree size `2m'`, is treated as the odd-size blocks are (DMMS
Propositions 3.5 and 5.1, as in the preceding case of Lemma 4.1).

**The fibre step** (2qrp section 4, items 1–5) is stated for one level with prime `ℓ` and
fibres of `ℓ` "points" (the `(i+1)`-fibres of an `i`-fibre); nothing in it depends on how many
levels lie above or below. Faithfulness (item 1) is used at the top level only. **Proved.**
The 2qrp text opens it with `c̄' = t̄k̄`, `k̄ ∈ K_X`, that is with `c'` acting as `t` on the coarser
fibres. That is needed in item 5 only, where it holds (`(IH_i)` item 2, section 6). The
normalisations below, at the levels above `i`, are made before `c'` acts as `t` there; they use
items 1–3, which need only that `g = c̄'^{n_X/ℓ}` and `t̄_ℓ` both lie in `K_X` (both fix every
fibre: `t̄_ℓ` is a power of `t̄^{n_X/ℓ}`, as `n_X/ℓ` is prime to `ℓ`, and `⟨c̄'⟩`, `⟨t̄⟩` act on
the `n_X/ℓ` fibres of a side as transitive cyclic groups, hence regularly). (A repair of the
end-to-end read, written in after it.)

**Normalisations, bottom up.** At level 1 in the set-stabiliser of the class system (Sylow
with `g = c̄'^2`, then affinity from `c̄'` commuting with `g`), then at levels `2, 3, …, k` in
the kernels: `c'` becomes affine in `y_i` on each `i`-fibre, for every `i`. Each keeps the
action on coarser fibres. **Proved.** So `c'` maps the `(i+1)`-fibre `(D, s)` to
`(D^+, μ_D s + σ_D)` on each side (`μ_D` the *level-`i` multiplier* on the `i`-fibre `D`).

**Uniform elements** are web automorphisms keeping every fibre system and affine in this sense.
On an `i`-fibre a uniform element acts by an element of the *iterated wreath group*
`W_{≥i}`: maps `(y_i, …, y_k) ↦ (a_i y_i + b_i, a_{i+1}(y_i) y_{i+1} + b_{i+1}(y_i), …)`, each
multiplier and shift depending on the coarser coordinates. `W_{≥k} = AGL(1, p_k)` and
`W_{≥i} = W_{≥i+1} ≀ AGL(1, p_i)`. Its order is
`∏_{j≥i} (p_j(p_j − 1))^{M_{[i,j)}}`, `M_{[i,j)} = p_i ⋯ p_{j−1}`; so a prime `ℓ` divides
`|W_{≥i}|` only if `ℓ = p_j` or `ℓ | p_j − 1` for some `j ≥ i`.

**Lemma 4.3w (row lemma, wreath form).** Let `ζ` be uniform, `D` a position at level `i`, and
`D'` the image row of a pair of `i`-fibres joined by `D`. Then `A_{D'} = Φ(A_D)` with
`Φ ∈ W_{≥i}`. So `ζ` carries the `W`-*kind* of a row (its `W_{≥i}`-orbit) along.

*Proof,* by downward induction on `i`. At `i = k + 1` there is nothing to prove. At level `i`
let the `y_i`-maps be `s ↦ μs + σ` (notes) and `s ↦ μ's + σ'` (blocks). The slice at
`e = s' − s` lies between the `(i+1)`-fibres `(d, s)` and `(d + D, s')` and goes to the slice
of `D'` at `μ's' − μs + c`, `c = σ' − σ`; by induction it goes there by an element of
`W_{≥i+1}`. If `μ = μ'` the target position `μe + c` depends on `e` only; choosing `s = 0`,
`A_{D'} = ⋃_e {μe + c} × Φ_e(A_{D,e})`, `Φ_e ∈ W_{≥i+1}`, which is `Φ(A_D)` with
`Φ(e, w) = (μe + c, Φ_e(w)) ∈ W_{≥i}`. If `μ ≠ μ'`, for fixed `e` the target runs over `Z_{p_i}`
as `s` varies, so every slice of `D'` is `W_{≥i+1}`-equivalent to every slice of `D`; pick
`Ψ_u` with `A_{D',u} = Ψ_u(A_{D,u})` and `Φ(u, w) = (u, Ψ_u(w))`. ∎ **Proved.**

What Lemma 4.3w does **not** give, and the 2qrp Lemma 4.3 does: that `Φ` is a *product*
`∏_j AGL(1, p_j)` and that `D' ∉ N*_i` when `D ∉ N*_i` (the latter needs shifts of the pair to
be differences, killed by `Hom(Z_{p_i}, Z_{p_j}) = 0`). The second is Lemma T
(`bci-2m-k4-rest.md` section 0); the first is not used (section 7).

## 5. Where `k = 3` was used: inventory

The 2qrp text has a bottom (`q = p_1`), one middle (`r = p_2`) and a top (`p = p_3`). Its
steps, and their generic form for a level `i` with levels `1..i−1` below and `i+1..k` above:

Each item: the 2qrp step; how it uses three levels; its generic form; status at the first
audit. *Every open item is closed since:* gap R by Lemma S (section 7), gap 1 and Lemma 5.1 and
case (c) by Gap 1 and (K) (section 8.4), gap 2 and the class step by the uniform class step
(section 8.2), the equal translations by repair A (section 8.3).
- *§3 divisors.* Seven divisor types; `(BCI_{k−1})`. Proved (§3).
- *Lemma 4.1, chain.* Three steps; `k` steps. Proved.
- *Fibre step 1–5.* One level at a time; unchanged. Proved.
- *Normalisations in `X`, `K_2`, `K_1`.* Bottom up; `X`, then levels `2..k`. Proved.
- *Rows `A_D ⊂ Z_r × Z_p`.* Two coordinates above `Z_{2q}`; `A_D ⊂ Z_{M_{≥i}}`, with
  `k − i + 1` coordinates.
- *Slices `⊂ Z_p`, trivial or not.* One prime; slices `⊂ Z_{M_{>i}}`, periods are products of
  coordinate groups, (P1), (P2). Section 1.
- *Lemma 4.2* (multipliers across `N*`). Slices are translates in `Z_p`, one `λ`; Lemma
  4.2*_j. Proved for `j ≥ k − 1`; for `j ≤ k − 2` given `(C_j)` (§7, §9).
- *Lemma 4.3* (product `Φ`). `Hom(Z_r, Z_p) = 0`, Gap A by one pair; Lemma 4.3w (wreath form)
  proved; the product form and "constant rows stay constant" need `(C_j)`.
- *Lemma 4.4'.* `φ ∈ AGL(1, p)`, `r ∤ ord φ`; Lemma 4.4*_j with `φ ∈ W_{≥j+1}`. Proved for
  `j ≥ k − 1`; else given `(C_j)`.
- *Lemma 4.5* (one shift per class). A group of order dividing `qr` into `Z_p`; per level `l`,
  `Hom(H_l ∩ …, Z_{p_l}) = 0`. Proved for `l = k`; else given `(C)`.
- *(F1) of the 2qrp text* (section 7 there). `X ⊂ Z_p` has no period; modulo `Per(X)` by (P1).
  Given `(C)`; gap 2.
- *Level `q` (§5): `m_0 m_1 = 1`, mixed halves, Lemma 5.2, case (a).* `Z_2 × Z_q` only;
  unchanged. Proved. Lemma 5.1 needs `(C_2)` when `k ≥ 4`.
- *§5 case (b), with (S), (X), (M).* `Per(Y) ∈ {0, Z_r, Z_p}`, and (M) from one
  `r`-component, as `H ⊇ 0 × Z_q` plus an odd element fills `Z_{2q}`; `Per(Y)` is any of
  `2^{k−1}` products, and (M) fails at levels `≥ 3`. **Gap 1** (§9).
- *§5 case (c).* At most two components; component counts unbounded. Sketched (§8.4).
- *§6 equal translations.* Telescoping at `r` and `p`, `h^r`; telescoping at every level
  above, `h^{M'}`. Proved given 6.2* and 4.4* above (§8.3). *Superseded:* that form has a gap at
  levels `≥ i + 2`; §8.3 now uses 6.2*_i only (`i ≥ 2`) and (K) (`i = 1`), repair A.
- *§7 middle class step, `Φ_0`.* Components of one level; unchanged at level `i`. Proved given
  6.2*_i.
- *§7, `B ≠ ∅`: `θ_{a,b}`, the rule, `τ` per cluster.* One level above (`p`); all levels above
  `i`, rule per level. Multiplier part proved given 6.2*; shift part **gap 2** for
  `i ≤ k − 2`.
- *§8 twist lemma, fibre lemma.* Slices `⊂ Z_p`, `|H_p|` divides `2qr`; top level `k`, slices
  `⊂ Z_{p_k}`, `|H_k|` divides `2m/p_k`. Proved.

The 2qrp text never meets a slice of two or more coordinates at a level with a level *above
and below* it: its middle level `r` has slices in `Z_p`. For `k ≥ 4` the levels `2..k−2` do,
and the bottom level meets rows of `k ≥ 4` coordinates (three or more above it).

## 6. The induction hypothesis carried from level to level

The class steps run bottom up, `i = 1, 2, …, k`. Before the step at level `i` (`i ≥ 2`):

`(IH_i)`
1. *Block systems:* `c'` keeps the sides and the `j`-fibres for every `j` (section 4).
2. *Equal translations below:* `c'` acts on the `i`-fibres (positions `Z_{2m_{<i}}`) as `t`:
   `D ↦ D + 1` on notes and on blocks. (For `i = 1` this item is empty.)
3. *Normal form above:* `c'` is uniform: on each `j`-fibre, `j ≥ i`, affine in `y_j` with a
   multiplier `μ^{(j)}_F` per `j`-fibre `F`. Multipliers are not yet 1 at levels `≥ i`.
4. *Telescoping at every level `j ≥ i`* (Lemma 6.2*, section 7): `c'^{2m_{<j}}` fixes every
   `j`-fibre and is a `y_j`-translation `ρ^{(j)}_F ≠ 0` on it, one value on each
   `j`-component; hence `μ^{(j)}` is one value on each `j`-component and the product of the
   `μ^{(j)}` around each `⟨c'⟩`-orbit of `j`-components is 1.

The step at level `i` (sections 8.2–8.3) kills the class of the `μ^{(i)}`, gets a pair of
translations `α_i, β_i` of `Z_{2m_{≤i}}` from the fibre step (5), proves `α_i = β_i`, and
replaces `c'` by a power `c'^u` (`u ≡ α_i^{-1} mod 2m_{≤i}`, `u` prime to `n`): that is
`(IH_{i+1})`, after redoing the normalisations at levels `> i` (they keep coarser actions).
Item 4 does not depend on the step: it is a property of every regular `c'` in normal form.

What is handed **up**: item 2 (`c'` acts as `t` below). What is handed **down**: nothing is
conjugated at a coarser level after a finer one; the finer levels hand down only item 4 and
the row facts of section 7, which are statements about the chord and about every uniform `ζ`,
used at the coarser level (the 2qrp section 5 uses Lemma 6.2 and the twist lemma's step 2 in
this way).

## 7. The row calculus

These are the 2qrp Lemmas 4.2, 4.4', 4.5, its (F1) and Lemma 6.2, stated at a level `j`. In the form
the later steps use (multipliers; no statement on shifts across a row), they hold at every level
`2 ≤ j ≤ k`, by **Lemma S and its corollary** (`bci-2m-k5.md` section 2, refereed). "Constant
rows stay constant" is **Lemma T** (`bci-2m-k4-rest.md` section 0): every automorphism keeping
the fibre systems maps `N*_j`-pairs to `N*_j`-pairs.

**Lemma 6.2\*\_j (telescoping at level `j`).** As in `(IH_i)` item 4: `c'^{2m_{<j}}` fixes
every `j`-fibre and translates `y_j` by `ρ^{(j)}_F ≠ 0` on it, one value on each `j`-component;
so `μ^{(j)}` is one value on each `j`-component, and its product around each `⟨c'⟩`-orbit of
`j`-components is 1. *Proof:* the corollary of Lemma S, by downward induction on `j`.
(`c̄'^{2m_{<j}}` lies in the Sylow `p_j`-subgroup through `t̄`, so it is a translation `ρ_F ≠ 0`
on each `j`-fibre; constancy across a row `D` of `N*_j`: if the two translations differed,
Lemma S (a) would make every slice of `D` see every level `l ∈ L_D`, so `Z_{p_j} ⊆ H_l` and
`c_l | 2m_{<j} N`, `N = p_{j+1} ⋯ p_{k−1}`; then `ζ^N`, `ζ = c'^{2m_{<j}}`, fixes every
`l`-component and has multiplier 1 there by 6.2\*\_l, against Lemma S (b)
(`bci-2m-k5.md` section 2); commuting with `c'` gives `μ_F ρ_F = ρ_{c'F}`.)

**Lemma 4.4\*\_j (one `y_j`-shift across a row, unitriangular form).** Let `ζ` be uniform, fix a
note `j`-fibre `f` and the block `j`-fibre `f + D`, `D ∈ N*_j`, act on both by
`y_j`-translations `a`, `a'`, and have multiplier 1 at every level of `L_D` (the levels `> j`
seen by a slice of `D`) on the fibres inside `f` and `f + D`. Then `a = a'`. *Proof:* Lemma S
(b); its two-map form (the `2qrp` Lemma 4.4′) is the extension after Lemma S. Without the
multiplier hypothesis the statement is false (the spiral rows of 330, `bci-330-spiral.md`).

**Lemma 4.2\*\_j (multipliers across a row).** For `D ∈ N*_j` the level-`j` multiplier of `c'`
on a note `j`-fibre `F` equals that on `F + D`. *Proof:* `μ_F = ρ_{c'F}/ρ_F`, `ρ` is constant
across `N*_j`-pairs (6.2\*\_j), and `c'` maps `N*_j`-pairs to `N*_j`-pairs (Lemma T).

**The product fact (H).** Each `H_l` is a product of coordinate subgroups (a subgroup of a cyclic
group of squarefree order). So if a row sees coordinate `l` at two inner positions `P, P'`, the
note `l`-fibres `(d, Q)` and `(d, Q + P' − P)` lie in one `l`-component, and by 4.2\*\_l have one
level-`l` multiplier.

**At levels `j = k − 1` and `j = k`** the 2qrp proofs also go through directly. At `j = k − 1`
the slices are subsets of `Z_{p_k}`, and the 2qrp proofs of Lemmas 4.2, 4.3, 4.4', 4.5, (F1) and
6.2 read with `Z_{2q}` as `Z_{2m_{<k−1}}`, `r` as `p_{k−1}`, `p` as `p_k`: `Z_{2m_{<k−1}}` is
squarefree and of order prime to `p_{k−1} p_k`, `H_k = π(H_k) × (H_k ∩ Z_{p_{k−1}})` (orders
coprime), characters of `Z_{p_{k−1}}^2` with values in `F_{p_k^a}`, and `Hom(H, Z_{p_k}) = 0` for
every subgroup `H` of `Z_{2m/p_k}`. The hypothesis of 4.4' reads "`D` has a trivial slice or
`p_{k−1} ∤ ord(λ_1/λ_2)`", and Lemma 6.2's added line gives it. At `j = k` rows are subsets of
`Z_{p_k}`, slices points; Lemma 4.5 and the fibre step's faithfulness hold verbatim
(`Hom(H_k ∩ (0 × Z_{m/p_k}), Z_{p_k}) = 0`). These direct readings are used by the top level
(8.1).

*Earlier form of this section (superseded by Lemma S).* The first audit stated 4.2\*\_j,
4.4\*\_j, 6.2\*\_j as open for `j ≤ k − 2` (gap R, section 9), because the 2qrp proofs need a
compatibility (C): one map `φ` of the slice group carrying the slice at `e` to the slice at
`e + δ` for every pair of `(j+1)`-fibres. At `j = k − 1` this is one `x`-multiplier on joined
`p_k`-fibres and `Hom(Z_{p_{k−1}}, Z_{p_k}) = 0`; at `j ≤ k − 2` the maps on the
`(j+1)`-fibres lie in `W_{≥j+1}`, with level-`l` multipliers and shifts that may depend on the
intermediate coordinates `y_{j+1}, …, y_{l−1}`, and (C) is false as a statement about all pairs
(the referee's example, "Adversarial referee of the gaps"). Lemma S proves the multiplier forms
above with no use of (C), and no later step uses (C) or the product form of `Φ`
(`bci-2m-k5.md` section 2, "What this replaces"). The order condition (O) of that audit (`φ^{p_j}`
keeps every slice, and `φ = (φ^{p_j})^u` when `p_j ∤ ord(φ)`) is likewise not needed: in Lemma S
only the multipliers at the seen levels enter, and under the hypothesis to be refuted (the two
translations across a row differ) the power `ζ^N` has them equal to 1, as in Lemma 6.2\*\_j above.

## 8. The level steps and the assembly

### 8.1 Top level `k`

**Twist lemma** (2qrp section 8, with `2qr` read `2m/p_k`): if `A` is aperiodic and `c' ∈ L^{(k)}`
is regular and acts on note `k`-fibres by `u ↦ u + α'`, on block `k`-fibres by `v ↦ v + β'`,
`α', β' ∈ Z_{2m/p_k}`, then `α' = β'`. Steps 1–6 use the fibre step at level `k`, the
homomorphism `H_k → Z_{p_k}` (zero, `|H_k|` divides `2m/p_k`), and
`r' = [Z_{2m/p_k} : H_k]` prime to `|H_k|` (squarefree). **Proved** for every `k`.

**Fibre lemma** (2qrp section 8, `2qr` read `2m/p_k`): a regular `c' ∈ L^{(k)}` acting on the
`k`-fibres as `t` is conjugate to `T` in `⟨t⟩K^{(k)}`. Its proof (Sylow, centres of a component
agreeing through `Hom(H_k, Z_{p_k}) = 0`, Shapiro, `λ = 1`, Schur–Zassenhaus) has no other
level in it. Multipliers of order dividing `p_k − 1` enter only around orbits. **Proved.**

### 8.2 A generic level `i`, `2 ≤ i ≤ k − 1`: the class step

Assume `(IH_i)`. Write `ρ = ρ^{(i)}` (Lemma 6.2\*\_i): `c'^{2m_{<i}}` translates `y_i` by
`ρ(F) ≠ 0` on the `i`-fibre `F`. The components at level `i` are the cosets of `H_i`, `c` of
them, `c = [Z_{2m_{<i}} : H_i]`, a squarefree divisor of `2m_{<i}`. What the class step needs is
(`bci-2m-class-step-uniform.md` section 0):

**(CS)** a web automorphism `Ψ`, uniform and fixing every `i`-fibre, whose `y_i`-multiplier
`ν(F)` on each `i`-fibre `F` (of either side) makes `ν(F) ρ(F)` one value for all `F`.

Then `Ψ c' Ψ^{−1}` has one `y_i`-translation `νρ` on every `i`-fibre, so its level-`i`
multipliers `ρ(c'F)/ρ(F)` are all 1: the class at level `i` vanishes. Only the multiplier is
prescribed; the shifts of `Ψ` are free.

**Theorem (class step, every level `2 ≤ i ≤ k − 1`, every `k`;
`bci-2m-class-step-uniform.md` section 3).** Under `(IH_i)`, (CS) holds. *Proof there:* for
each prime `ℓ` of `p_i − 1` in turn, Lemma Tr (a) when `ℓ ∤ c` (a power of a product of the
`Φ_x = t^x c'^{−x}`, an element of `⟨c', t⟩`), and Lemma Tr (b) followed by Lemma Q when
`ℓ | c` (on the components with `Z_ℓ`-coordinate `r`, the ℓ-part of `Φ_{x_r}` seen through the
levels that only the rows within these components see, the identity at the levels the rows
leaving them see). It uses the facts (F1)–(F7) of the class-step note: 6.2\*\_l at every level
(section 7), the multipliers of words in `c'` and `t`, Lemma Theta, (H), Lemma T, and the rows
between components and between clusters (fact (F7), restated after the end-to-end read; step 8
of Lemma Q treats a row of `N*_i` that joins two clusters).

Then the fibre step (5): `t̄_{p_i'}` permutes the `(i+1)`-fibres of each side in one cycle, so
`c'` is conjugate, by an element lifting to `L^{(k)}`, to one acting on `Z_{2m_{≤i}}` by
`+α_i` (notes), `+β_i` (blocks), `α_i ≡ β_i ≡ 1 (mod 2m_{<i})`. For `i = k − 1` these go to the
twist lemma (8.1). For `i ≤ k − 2` they are equal by 8.3.

*Earlier form of this section (superseded; kept because the `k = 4` notes cite its rule and its
`θ`).* The first audit asked for a `Ψ` with `y_i`-multiplier `ρ_0/ρ_Γ` on each component `Γ` (a
special case of (CS)), built from `Φ_0` with corrections `θ_{a,b}` above level `i`; its shift
part was gap 2 for `i ≤ k − 2`. The statuses below are those of the first audit.

> Assume `(IH_i)`. Components `Γ_u` at level `i`: `c = [Z_{2m_{<i}} : H_i]` of them, `c` any
> divisor of `2m_{<i}`. The class vanishes when some `Ψ ∈ L^{(k)}` fixing every `i`-fibre,
> affine in `y_i`, has `y_i`-multiplier `ρ_0/ρ_Γ` on each `Γ` (`ρ = ρ^{(i)}` of Lemma 6.2*_i).
>
> - **`Φ_0`.** For each component fix an integer `u' ≥ 0`, `u' mod 2m_{<i} ∈ u + H_i`, and put
>   `Φ_0 = t^{u'} c'^{−u'}` on `Γ_u`. By `(IH_i)` item 2 it fixes every `i`-fibre, maps `Γ_u`
>   onto itself, and has multiplier `ρ_0/ρ_u` (telescoping). Edges inside `Γ_u` are kept.
>   **Proved** given 6.2*_i (so for `i = k − 1` unconditionally).
> - **`B = ∅`** (every row joining two components, `Z_{p_i} × X`, has `X` empty or full): edges
>   between components are all or nothing on pairs of `i`-fibres; `Ψ = Φ_0`. **Proved** (same
>   condition).
> - **`B ≠ ∅`, every `N*_i`-row sees no coordinate above `i`** (rows `S × Z_{M_{>i}}`): `Ψ` = the
>   action of `Φ_0` on `(D, y_i)`, identity above (well defined: `Φ_0` maps `(i+1)`-fibres to
>   `(i+1)`-fibres). `N*_i`-rows do not see the coordinates above `i`, `B`-rows do not see `y_i`.
>   **Proved** (same condition).
> - **Otherwise.** `Ψ = Φ_0 ∘ (correction above level i)`, the 2qrp construction:
>   - *Rule for representatives, all levels at once.* For `l > i` a `B`-row `Z_{p_i} × X` with `X`
>     seeing `l` gives `H_l ⊇ 0 × Z_{p_i}` (the inner positions of `X` at level `l` repeat for
>     every `y_i`). `θ_{a,b} = c'^{a'} t^{b'−a'} c'^{−b'}` has level-`l` multiplier
>     `ρ^{(l)}(F_1) ρ^{(l)}(θF)/(ρ^{(l)}(F) ρ^{(l)}(F_2))` and `F_2 − F_1` is the diagonal element
>     `b' − a'` of `Z_{2m_{<l}}`; by (H) it lies in `H_l` iff each coordinate of it does. The
>     coordinates below `i` are arranged as in the 2qrp rule (in each coset of
>     `H_i + ⋂_l π_{<i}(H_l)` fix one coset of `⋂_l π_{<i}(H_l)`, `l` over the levels where
>     `B`-rows see); for each coordinate `p_j`, `i ≤ j < l`, with `Z_{p_j} ⊄ H_l`, take
>     `u' ≡ 0 (mod p_j)`, possible by Chinese remainders as `p_j ∤ 2m_{<i}`. So `θ_{a,b}` has
>     multiplier 1 at every level `> i`, given 6.2*_l. **Proved given 6.2*_l for `l > i`.**
>   - *Shifts constant on clusters.* For `i = k − 1` this is the 2qrp argument ((F1), and
>     `ord(φ) κ = 0` with `ord(φ) | p_{k−1}(p_{k−1} − 1)`, prime to `p_k`). For `i ≤ k − 2`,
>     `θ_{a,b}` is *unitriangular* above `i` (all multipliers 1) but its level-`l` shifts may
>     depend on `y_{i+1}, …, y_{l−1}`; the 2qrp (F1) needs them constant modulo `Per(X)` across each
>     `B`-pair, which is (C) for unitriangular maps. **Gap 2** (section 9); sketched: for a
>     unitriangular map the multiplier half of (C) is automatic, and what remains is a cocycle
>     on the intermediate coordinates with values in `Z_{p_l}`, which vanishes on every
>     subgroup of order prime to `p_l` it is a homomorphism on; it need not be a homomorphism.
>   - *`τ` per cluster and `Ψ`*: as in the 2qrp section 7, given the shifts. Composition rules
>     `θ_{a,b} θ_{b,e} = θ_{a,e}` hold exactly (fixed integers), so `ε_{a,b} = τ_b − τ_a`.

### 8.3 Equal translations at a level `i ≤ k − 2`

*Repair A (on paper; refereed with the uniform class step, `bci-2m-class-step-uniform.md`,
section "Referee", and read again in the end-to-end read).* This argument replaces the one of
the earlier text, kept below as a superseded remark. It needs no `h`, `R`, `M'` and no 2qrp Lemma 6.3.

**Claim.** `α_i = β_i`. Let `δ = β_i − α_i ∈ Z_{2m_{≤i}}`. Here `c'` is the element given by the
fibre step at level `i` (end of 8.2), with the normalisations above level `i` redone (section 6;
they keep the action on `Z_{2m_{≤i}}`): it is regular, uniform at every level `> i`, and acts on
the positions `Z_{2m_{≤i}}` of the `(i+1)`-fibres by `+α_i` on notes and `+β_i` on blocks. Item 4
of `(IH_i)` (6.2\*\_j) is a property of every regular `c'` in normal form, so it holds for this
`c'`.

*`i ≥ 2`.* `α_i ≡ β_i ≡ 1 (mod 2m_{<i})`, so `δ` lies in the `Z_{p_i}`-factor. Write `α_{p_i}`,
`β_{p_i}` for the `Z_{p_i}`-coordinates of `α_i`, `β_i`. In `Z_{2m_{≤i}} = Z_{2m_{<i}} × Z_{p_i}`,
`2m_{<i} α_i = (0, 2m_{<i} α_{p_i})`. So `ζ = c'^{2m_{<i}}` fixes every `i`-fibre and translates
`y_i` by the constant `2m_{<i} α_{p_i}` on every note `i`-fibre and by `2m_{<i} β_{p_i}` on every
block `i`-fibre: these are the values `ρ^{(i)}` of 6.2\*\_i. By 6.2\*\_i, `ρ^{(i)}` is one value
across every `N*_i`-pair `(f, f + D)`. `N*_i ≠ ∅`: otherwise every row at level `i` is constant
in `y_i` and `A` has the period `e_i` (the unit of the `Z_{p_i}`-factor), against aperiodicity.
So `2m_{<i} α_{p_i} = 2m_{<i} β_{p_i}`, and as `2m_{<i}` is a unit mod `p_i`, `δ = 0`.
Where 6.2\*\_i comes from: for every `k`, Lemma S and its corollary (`bci-2m-k5.md`, section 2).
At `k = 4` 8.3 is used at `i = 1` and `i = 2` only (level `3 = k − 1` hands its translations to
the twist lemma, 8.1); 6.2\*\_2 is R1 Step 4 (`bci-2m-r1-gap1.md`, with `bci-2m-nga.md` 2(c) in
the locally nested case), and Lemma S re-proves it.

*`i = 1`.* `α_1` and `β_1` generate `Z_{2p_1}` (`⟨c'⟩` is transitive on the note and on the block
2-fibres), so both are odd: the `Z_2`-coordinate of `δ` is 0. Write `α`, `β` for their
`Z_{p_1}`-coordinates. `c'^2` acts on `Z_{2p_1}` by `+2α_1 = (0, 2α)` on notes and `(0, 2β)` on
blocks: it fixes the classes and translates `y_1` by `2α` on both note classes and by `2β` on both
block classes. Suppose `2α ≠ 2β`. Then (K) (`bci-2m-k4-rest.md`, section 1; for `k ≥ 5`
`bci-2m-k5.md`, section 2), applied with `ζ = c'^2`, note class 0 and block class `κ`, for
`κ = 0` and for `κ = 1` (translations `2α` and `2β`, `u = 2β − 2α ≠ 0`), makes both halves
constant, which Lemma 5.2 excludes (the period `((0, 1), 0, …, 0)`). So `2α = 2β`, `α = β` (`p_1`
odd), and `δ = 0`. ∎

**Proved given 6.2\*\_i (for `i ≥ 2`) and (K) with Lemma 5.2 (for `i = 1`).** For `k = 3` this is
not needed: the 2qrp section 6 is sound as written (remark below).

*Superseded remark: the earlier argument, and why it was replaced.* The earlier text ran these
steps coordinatewise over the *active* primes of `2m_{≤i}`: (1) `N*_l ≠ ∅` for every `l`;
(2) `δ ∈ π(H_l)` for every `l > i`, so every `H_l` contains `Z_ℓ` for each active `ℓ`; (3)
`h = c'^R`, `R` the lcm of the orbit lengths of `⟨c'⟩` on the components at levels `i+1..k`, fixes
every component with all multipliers 1, and its level-`l` shifts are constant on the note fibres
of each `l`-component, "by 2qrp Lemma 6.3: 4.4\*\_l for multiplier 1, then `Hom(H_l, Z_{p_l}) = 0`";
(4) `g = h^{M'}`, `M' = p_{i+1} ⋯ p_{k−1}`, has zero shifts at levels `i+1..k−1`, and the twist
lemma's steps 3–5 give the period `(RM'δ, 0, …, 0, c)`, so `δ = 0`. Step 3 is unproved at a level
`l ≥ i + 2`. Lemma 6.3 needs `h` to carry the pairs `(F, F + D)`, `D ∈ N*_l`, to pairs with **one**
image row. At `l = i + 1` it does (`h` acts on `Z_{2m_{≤i}}` by the constants `Rα_i`, `Rβ_i`). At
`l ≥ i + 2` the image row of a pair depends also on the shifts of `h` at levels `i+1..l−1` on the
note `(l−1)`-fibre and on the block `(l−1)`-fibre, and these two fibres need not lie in one
`(l−1)`-component, so the image row can vary with `F`. This can already happen at `k = 4`, `i = 1`,
`l = 3`. Step 4 inherits the gap (the shifts of `g` are orbit sums of those of `h`, zero only if
these are constant). The first referee's repair ("zero shifts of `g`: use orbit sums instead of
Lemma 6.3", section "Adversarial referee of the gaps") was never written in; repair A makes it
unnecessary. *At `k = 3`* (2qrp section 6, `i = 1`) Lemma 6.3 is used only at level `r = i + 1`,
where the image row is the one row `D + R(β − α)`, and the top level `p` is reached through the
twist lemma applied to `h^r`, whose `s`-shift is the orbit sum `rκ = 0` of a shift constant on
each `r`-component. So the 2qrp text has no such gap.

### 8.4 The bottom level

The 2qrp section 5 with `Z_2 × Z_q` unchanged (`q = p_1`) and rows `A_{η,w} ⊂ Z_{M_{≥2}}`.
Notation there: the classes `ε`, the halves `η`, `m_ε`, `m'_ε` (`m = m_0`, `m' = m'_0`),
`Δ = c' t^{−1}`, `Δ_x = c'^x t^{−x}`, and the cases (a), (b), (c). Put

`N = p_2 ⋯ p_{k−1}` (odd and prime to `q`; `N = 1` when `k = 2`).

*Unchanged, for every `k`:* the fibre step at level 1, `m_0 m_1 = 1`, mixed halves and their
independence of `ε`, `Δ`, the killing criterion, Lemma 5.2's period (so at most one half is
mixed, and an NC half is not mixed), the exponents `o | p_1 − 1` (prime to every `p_l`,
`l ≥ 2`), and **case (a)** (one half CT: `Ψ = Δ` on `M`, the identity elsewhere).

**(K), for every `k`.** Let `ζ ∈ {c'^2, Δ c'^2 Δ^{−1}}` fix the classes and act on `y_1` by
translations `δ` (note class 0) and `δ'` (block class `κ`), with `u = δ' − δ ≠ 0`. Then half `κ`
is constant. *Proof:* `bci-2m-k4-rest.md` section 1, read with this `N`. Step 1 (all rows of the
half see one set `L` of levels, and the fibre maps descend to `V_L`) and step 3 (a Sylow
`q`-subgroup of the unitriangular automorphisms of the half) do not use `k`. Step 2: for
`l ∈ L`, two rows of the half at different `w` both see `l`, so `H_l ⊇ Z_q` by (H), and the
number `c_l` of `l`-components divides `2 p_2 ⋯ p_{l−1}`, which divides `2N`. `⟨c'⟩` is regular
on the `l`-components, so `c'^{2N}` fixes each, and it has multiplier 1 at level `l` because it
commutes with the translation `c'^{2m_{<l}}`, constant on `l`-components (6.2\*\_l); for
`Δ c'^{2N} Δ^{−1}` use 4.2\*\_l as well. So `g = ζ^N` moves the rows by `Nu ≠ 0` and its fibre
maps on `V_L` are unitriangular, of order prime to `q`. (Read for every `k` in `bci-2m-k5.md`
section 2, refereed there.)

**Lemma 5.1 (a mixed half is constant).** (K) with the `ζ` of `bci-2m-gap1-k4.md` section 4:
`c'^2` acts on the classes by translations `δ`, `δ' ≠ 0`; if `δ ≠ δ'` take `ζ = c'^2`,
otherwise `ζ = Δ c'^2 Δ^{−1}`, with translations `αδ`, `α'δ`, where `α ≠ α'` are the
`y_1`-multipliers of `Δ` on the two classes of the mixed half.

**Case (b): one half `η` CN with row `Y`, the other `η'` NC (Gap 1, for every `k`).** `M` is
note class 1 with block class `1 + η' = η`; the edges between `M` and the rest are `Y`-edges.
Let `L_Y` be the levels `≥ 2` seen by `Y`, `L_NC` those seen by some row of the NC half,
`L1 = L_Y ∩ L_NC`, `L0 = L_Y \ L_NC`, and

`e = ∏_{l ∈ L1} p_l` (odd), `Δ' = Δ_N`, `x = (1 − e)/2`.

`Δ'` fixes the classes; as `N` is odd and the NC half is not mixed, its `y_1`-multiplier is `m`
on both classes of `M` and `m^{−1}` on both classes of `M^c`.
1. *Descent* (`bci-2m-gap1-k4.md` section 1, any `k`): the `L1`-part of `Δ'` on the note fibres
   of `M` is one map `f1` of `V_{L1} = ∏_{l∈L1} Z_{p_l}`, the same for every note fibre of `M`;
   likewise `g1` on block class `η`.
2. *Multiplier 1 at `L1`:* for `l ∈ L1`, `Y` sees `l` at every `w` and an NC row sees it from the
   other half, so `H_l ⊇ Z_2 × Z_q` (H), `c_l` divides `p_2 ⋯ p_{l−1}`, which divides `N`, and
   `Δ_N` has level-`l` multiplier 1 (4.2\*\_l, 6.2\*\_l; section 7). So `f1`, `g1` are
   unitriangular, of order dividing `e`.
3. *The map:* `Ψ_M(P) = Δ'^e(P)` with its `L0`-coordinates replaced by those of `P`, for `P` in
   `M`; `Ψ_M = id` off `M`; `Ψ = Δ'^x ∘ Ψ_M`. `Ψ` is a web automorphism fixing the classes,
   keeping every fibre system and affine in `y_1` (`bci-2m-gap1-k4.md` section 3): inside `M`,
   `Ψ_M` is `Δ'^e` followed by a change of `L0`-coordinates, which no NC row sees; the
   `Y`-edges are kept because on `M` the `L_Y`-coordinates of `Ψ_M(P)` are those of `P` (the
   `L0` ones by construction, the `L1` ones as `f1^e = g1^e = id`).
4. *The class dies* (the computation, written in after the end-to-end read). The
   `y_1`-multiplier of `Ψ` is `a = m^{x+e}` on both classes of `M` and `b = m^{−x}` on both
   classes of `M^c`, so `a/b = m^{2x+e} = m`. The NC half `η'` is not mixed
   (`m'_{ε+η'} = m_ε`), so `c'` has `y_1`-multiplier `m` going from `M^c` into `M` and `m^{−1}`
   from `M` to `M^c`, on notes (note class 0 to 1: `m_0 = m`; 1 to 0: `m_1 = m^{−1}`) and on
   blocks (block class `η'` to `η`: `m'_{η'} = m_0 = m`; `η` to `η'`:
   `m'_η = m'_{1+η'} = m_1 = m^{−1}`). The criterion of the 2qrp section 5 conjugates as
   `Ψ^{−1} c' Ψ`. Its `y_1`-multiplier from `M^c` into `M` is `a^{−1} · m · b = 1`, and from `M`
   to `M^c` it is `b^{−1} · m^{−1} · a = 1`. So all its `y_1`-multipliers are 1, and the class
   vanishes. (The 2qrp criterion is the case `a = m`, `b = 1`; the general ratio was asserted in
   `bci-2m-r1-gap1.md` (a), superseded, without this computation.)

**Case (c): both halves NC.** Neither is mixed, so `m' = m` and `m' = m^{−1}`: `m = m' = ±1`,
and `m = 1` is done; so `m = m' = −1`. Then `c'^2` fixes the classes, acts on them by
translations, and moves the rows of some half `κ` by `u ≠ 0` (2qrp section 5, case (c), first
lines, for every odd `q`). (K) with `ζ = c'^2` makes half `κ` constant, against NC. So case (c)
does not occur with `m ≠ 1`.

**Conclusion of the bottom level.** The class vanishes, and the fibre step (5) gives the pair of
translations `α_1`, `β_1`; 8.3 with `i = 1` makes them equal.

*Earlier form (superseded).* The first audit listed Lemma 5.1 as needing (C) at level 2 for
`k ≥ 4`, case (b) as gap 1 and case (c) as sketched (with `c'^{2N}` and the component orbit
lengths); (K), Gap 1 and Lemma S close them as above.

### 8.5 Assembly

Level 1 (8.4) kills the class at the bottom and 8.3 with `i = 1` gives `α_1 = β_1`; a power
`c'^u` (`u ≡ α_1^{−1} mod 2p_1`, `u` prime to `n`) acts as `t` on the 2-fibres, and after the
normalisations above are redone this is `(IH_2)`. For `i = 2, …, k − 1` in turn, the class step
(8.2) and the fibre step (5) give `α_i`, `β_i`; for `i ≤ k − 2`, 8.3 gives `α_i = β_i` and a
power of `c'` gives `(IH_{i+1})`. Level `k − 1` hands `α'`, `β'` to the twist lemma (8.1), so
`α' = β'`, and a power `c'^u` acts as `t` on the `k`-fibres; the fibre lemma conjugates it to `T`
in `⟨t⟩K^{(k)} ≤ G`. All conjugators lie in `Ĝ` (the DMMS ones in `⟨R_1, R_2⟩`, the others in
`L^{(k)}`); a side swap is corrected by `d`. Babai's lemma and section 3 give `(BCI_k)`. ∎

## 9. The gaps, exactly

*Record of the first audit.* All three gaps are closed: gap R in the form the proof uses by
Lemma S (section 7), gap 1 by the construction of 8.4, gap 2 by the uniform class step (8.2).

None of the three arises for `k ≤ 3`: there the only levels are `k − 1`, `k` and the bottom,
the bottom's rows have two coordinates, and the 2qrp section 5 treats them by hand.

**Gap R (row calculus at a level `j`, `2 ≤ j ≤ k − 2`).** Missing statement, minimal form:

> *(C_j)* Let `ζ` be uniform (in the cases used: `ζ = c'^{2m_{<j}}`, or a power of `c'` with
> all multipliers 1 at levels `≥ j`), `D ∈ N*_j`, and suppose all slices of `D` have one
> `W`-kind and none is empty or full. Then the maps of `ζ` on the `(j+1)`-fibres of a pair
> joined by `D` carry the slice at `e` to its image slice by one map `φ ∈ W_{≥j+1}` (modulo
> the period of the slice) independent of the pair of `(j+1)`-fibres, and the image of a row
> constant in `y_j` is constant.

With `(C_j)` and (O) the 2qrp proofs give Lemmas 4.2*_j, 4.4*_j, 6.2*_j, and at `j = 2` Lemma
5.1, under the hypothesis "a trivial slice, or `p_j ∤ ord(φ)`" (automatic when
`p_j ∤ p_l − 1` for every `l > j`). Why it is not routine: the 2qrp Lemma 4.3 at its middle
level needs `Hom(Z_r, Z_p) = 0` and, under Gap A, picks `Φ` from one pair; here the shifts at a
level `l ≥ j + 2` are functions of the intermediate coordinates `y_{j+1}, …, y_{l−1}` of the
two points separately, and under a nested Gap A (the slices see `y_l` only at inner positions
that do not generate the intermediate coordinates) the multipliers at level `l` differ between
sub-pairs, so `(C_j)` must be proved, or replaced, configuration by configuration. No
counterexample is known; none was looked for.

**Gap 1 (bottom level, case (b)).** `Y` is the row of the constant non-trivial half,
`Per(Y) = ∏_{l∈J} Z_{p_l}`. *Proved here:* a map `Ψ` equal to the identity off `M` keeps the
`Y`-edges between `M` and the rest **iff** on `M` it moves each point within its
`Per(Y)`-coset in the coordinates `≥ 2` (the neighbourhood `z + Y` must be kept). The 2qrp text
reaches this by showing that `Δ` acts on each seen coordinate `l ∉ J` by one translation per
class (then undone, or killed by `Δ^j`, `j ≡ 1 (o)`, `j ≡ 0` mod the seen primes). That needs
the level-`l` multiplier of `Δ` to be 1 on `M`, which (M) gives from **one `l`-component**.
For `k = 3`: `H_2 ≤ Z_{2q}` contains `0 × Z_q` and an odd element, so it is everything, and at
level 3 the 2qrp sub-cases (one `p`-component outside Gap A, layers `Δ_r` under Gap A) cover
it. For `k ≥ 4` and `l ≥ 3`, `Y` seeing `l` gives only `H_l ⊇ Z_2 × Z_{p_1}` (with the NC
row); the factors `Z_{p_2}, …, Z_{p_{l−1}}` may be missing, there can be several
`l`-components, and the multipliers of `Δ` at level `l` are then only of product 1 around
orbits. A power `Δ^j` cannot remove them when their order shares a prime with `o` (for
instance multipliers `−1` at level `l` with `o` even), since `j ≡ 1 (mod o)` is forced by the
`y_1`-multipliers. Three routes, none worked out: (i) show the level-`l` multipliers of `Δ` are
1 on `M` whenever `Y` sees `l`; (ii) compose `Δ` on `M` with a `Φ_0`-type correction
`t^{u'} c'^{−u'}` on the `l`-components, checking the `Y`-edges; (iii) a nested form of the
2qrp case (b) item 4 (layer powers `Δ_N`, `N = p_2 ⋯ p_{l−1}`), which needs `c'` to act on the
intermediate coordinates by translations, i.e. the (S)-facts at those levels, before the
bottom step. The 2qp draft found a top-down order circular; route (iii) is a partial
reordering and may meet the same circle.

**Gap 2 (generic level `i ≤ k − 2`, branch `B ≠ ∅` with seen `N*_i`-slices).** `θ_{a,b}` has
multiplier 1 at all levels above `i` (proved given 6.2*), but the 2qrp (F1) at level `i` needs its
shifts at a level `l ≥ i + 2` to be constant modulo `Per(X)` across each `B`-pair, while they
may depend on `y_{i+1}, …, y_{l−1}`. This is `(C_i)` for unitriangular maps: the multiplier
half is automatic, the shift half is a cocycle on the intermediate coordinates with values in
`Z_{p_l}` that is not known to be a homomorphism.

## 10. Divisibility interactions, all pairs

For `i < j`, `p_i | p_j − 1` can hold; `p_j | p_i − 1` cannot (`p_j > p_i`).

- *`p_{k−1} | p_k − 1`* (adjacent, at the top): spiral rows at level `k − 1`; handled by the
  4.4' hypothesis, Lemma 6.2's line and `Δ^j`, as in the 2qrp text (330). Proved.
- *`p_i | p_j − 1`, `j = i + 1 < k`:* spiral rows at level `i ≤ k − 2`; (O) fails and 4.4*_i
  needs "a trivial slice or `p_i ∤ ord φ`". Inside gap R.
- *`p_i | p_j − 1`, `j > i + 1`:* spiral rows at level `i` driven by a non-adjacent level: `φ`
  of order divisible by `p_i` acts at level `j`, possibly mixed with the levels between.
  Inside gap R (and, for `j = k`, `i = k − 2`, the first new case).
- *`p_i | p_j − 1`, any:* level-`j` multipliers of order `p_i`. `Φ_0` and `θ` never use the
  orders; telescoping uses only products around orbits. No new issue.
- *`p_1 | p_j − 1`:* `F_{p_j}` holds `p_1`-th roots (helps Lemma 5.1); level-`j` multipliers
  whose orders may share primes with `o`. Inside gap 1 (route (i)).
- *Any relation, for a divisor:* covered by `(BCI_{k−1})`. Proved.

The interaction "spiral at level `i` via level `j`" with an intermediate level `l`
(`i < l < j`) carrying its own multipliers is the first configuration with no counterpart in
the 2qrp text; the smallest `n` with it is `2310`.

## 11. What a test on `2310 = 2·3·5·7·11` should probe

`p_1, p_2, p_3, p_4 = 3, 5, 7, 11`. Divisibilities: `3 | 7 − 1` (`p_1 | p_3 − 1`) and
`5 | 11 − 1` (`p_2 | p_4 − 1`, not adjacent: level 3 between); none other (`3 ∤ 4, 10`;
`5 ∤ 6`; `7 ∤ 10`). Divisors `210, 330, 462, 770` are covered by the 2qrp theorem. Level 3
(`7`) is `k − 1`, where everything is proved; level 2 (`5`) is the first level of gap R.
1. **Lemma 4.4*_2 and 6.2*_2** (slices in `Z_7 × Z_11`): families of spiral rows at level 2,
   `A_{D,s} = f^{s}(X)` with `f` of order 5 acting by a dilation on `y_4` (`Z_11^×`), with and
   without a `y_3`-dependence; count shift differences `a ≠ a'` and classify by
   `ord(φ)` (a failure with `5 ∤ ord φ` would refute the conjectured 4.4*).
2. **(C_2)**: rows at level 2 that see `y_4` at few `y_3`-values with several 4-components
   (`H_4` without the `Z_7` factor); test whether `N*_2` is `c'`-stable, Lemma 4.2*_2, and
   whether the pair maps are compatible.
3. **Gap 1**: bottom case (b) with `Y` seeing level 3 or 4 and several components there; record
   the multipliers of `Δ` at the seen levels on `M` (route (i)), and search for `Ψ` among
   `Δ`, `Δ^j`, `Δ_N` and `Δ` composed with `Φ_0`-type corrections.
4. **Gap 2**: level-2 class step, `B ≠ ∅`, `B`-rows seeing `y_3` and `y_4`; the representative
   rule with `u' ≡ 0 (mod 7)` where `Z_7 ⊄ H_4`; whether the shifts of `θ_{a,b}` are constant on
   clusters.
5. Babai's criterion on every family above (the BCI question itself), and order-3 multipliers at
   level 3 (`3 | 6`) together with the level-2 spiral.
The web has `4620` points; group computations will be far heavier than at 1806, so families
should be built to carry a known regular non-standard element.

## 12. Status

*Superseded:* this is the status when sections 1–11 were written. For `k = 4` see the top of the
note and the later sections; for `k ≥ 5` the last sections.

- **Proved here** (on paper, not refereed then): the reduction and the divisors by induction
  (section 3); the chain, fibre step and normal form for every `k`; Lemma 4.3w (wreath form);
  the row calculus at levels `k − 1` and `k` (by reading the 2qrp text with
  `Z_{2m_{<k−1}}` for `Z_{2q}`); the product fact (H); the top level (twist and fibre lemmas);
  `Φ_0` and the branches `B = ∅` and "no seen `N*`-slices" at a generic level, given 6.2* at
  that level; the multiplier-1 property of `θ_{a,b}` with the all-levels rule, given 6.2*
  above; equal translations at a level `i ≤ k − 2`, given 6.2* and 4.4* above; at the bottom,
  everything but Lemma 5.1, case (b), case (c); the "iff" of gap 1.
- **Sketched:** case (c) at the bottom with `c'^{2N}`; the representative rule in full.
- **Gaps:** R (`(C_j)` for `2 ≤ j ≤ k − 2`), 1 (bottom case (b) with several components at a
  seen level `l ≥ 3`), 2 (shifts of `θ` at levels `≥ i + 2`). So `(BCI_4)` was not proved at
  that point (superseded: closed in the later sections): at `k = 4` gap R sits at level 2, gap 1
  at levels 3–4 of the bottom, gap 2 at level 2.
- **Not done then:** a referee; tests (section 11), both done since (below); the citations
  themselves.

## First census on 2310

`scripts/bci_2m_census.js P1,…,Pk FAMILIES COUNT SAMPLES SEED SECONDS` is a read-only census for
any number of odd primes. On 42, 210 and 330 it agrees with the earlier scripts.

On 2310 = 2·3·5·7·11, where 3 | 7 − 1 and 5 | 11 − 1:
- 751 chords in 12 families, including spiral rows, rows tied along `y`, wreath forms, multiplier
  orbits, mixed halves, and coloured lifts of chords on 210.
- 22,399 regular elements.

**Checks:**
- Babai's criterion;
- equal translations handed up at each level, with the twist lemma at the top;
- `m_0 m_1 = 1`;
- the row lemma, Lemma 4.2 and Lemma 4.4' at each level.

**Results:**
- No failure of any check.
- Lemma 4.4' met 14,647 exceptions, all at level 5, where `5 | 11 − 1` allows them.
- 79 chords were skipped because their groups were too slow to compute.

**Not yet probed:** the gaps of section 9. That needs compatibility `(C_2)`, the search for `Ψ`
in Gap 1, and the shifts of `θ` in Gap 2.

## Adversarial referee of the gaps

A cold referee read this note on paper. Its verdict: **the induction stalls as written for
`k ≥ 4`.** It sharpened the gaps.

**The proved parts hold, with repairs:**
- the period groups (products of coordinate subgroups), the reduction, the chain, Lemma 4.3w,
  `Φ_0` and the rule for representatives;
- Lemma 6.2* needs one reason: a transitive cyclic group acts regularly;
- 8.3, step 3, needs two changes (superseded: 8.3 is now repair A, which needs neither):
  - *`R` prime to `p_i`:* `⟨c'⟩` is regular on the `l`-components, whose number is prime to
    `p_i`;
  - *zero shifts of `g`:* use orbit sums instead of Lemma 6.3.

**Gap 2 closes at `i = k − 2`, except in one sub-case.** `θ_{a,b}` is an automorphism fixing both
`i`-fibres, and its maps on the two coordinates above are unitriangular. Let `W` be the set of
inner positions where the slice is non-trivial.
- If `δ_1 ≠ 0`, then `W` is everything, and a homomorphism `Z_{p_{k−1}} → Z_{p_k}` must be 0.
- If `δ_1 = 0` and `|W| ≥ 2`, then `λ` is periodic modulo a prime, hence constant.

So the shifts are constant modulo `Per(X)`, except when `|W| = 1`.

**`(C_j)` as stated is false as a statement about maps.** Take a slice
`X = ({0} × S) ∪ (T × Z_b)` with `0 ∉ T` and `S = −S`, and a multiplier `±1` that varies. It
meets every edge condition, but no single map carries `X` for all pairs. Whether a chord with a
regular `c'` realises it is not known. Outside nested Gap A, `(C_j)` plausibly holds coordinate by
coordinate (sketched).

**Gap 1 is the same configuration at the bottom level.**

**The missing statement, Lemma NGA (nested Gap A).** Let `ζ` be `c'^{2m_{<j}}`, or a power of
`c'` with multiplier 1 at the levels `≥ j`. Let `D ∈ N*_j` have a slice that sees a coordinate
`l ≥ j + 2` at exactly one value of the intermediate coordinates, where `H_l` misses some
`Z_{p_{l'}}` with `j < l' < l`. Then the level-`l` multiplier and shift of `ζ` on the
`(j+1)`-fibres of a joined pair do not depend on the intermediate coordinates.
- With NGA, `(C_j)` holds in the form the proofs need, Gap 2 closes, and Gap 1 reduces to NGA at
  the bottom level.
- On 2310 a counterexample to NGA would be a chord with such a row at level 2, together with a
  regular `c'` for which `c'^{30}` has a level-4 multiplier or shift that varies with `y_3`.

## Lemma NGA, attacked

The attack is written out in `bci-2m-nga.md`, on paper and not refereed.

**NGA as stated is false, harmlessly.** Let `φ_g` add `g(y_{k−1})` to `y_k`, and take
`c' = t φ_g` with `Σ g = 0`.
- `c'` is regular, and `c'^6` has a level-4 shift on 2310 that varies with `y_3`.
- `c'` is conjugate to `t`, so this is no BCI counterexample. NGA has to be stated relative to
  such coboundaries.

**What the proofs need is proved for `k = 4`, at level 2, in the global configuration.** That
configuration is: `H_k` misses `Z_{p_{k−1}}`, so the chord is a generalised wreath product over
`ker(y_{k−1})`.
- There is one product map per row. Its level-`k` multiplier may vary with `y`, as the example
  above shows, but that does no harm.
- Lemmas 4.4*, 6.2* and 4.2* hold at that level, with no spiral exception for powers of `c'`.
  So `(C_{k−2})` holds.
- Gap 2 with `|W| = 1` closes. The part of `θ` above level `i` lies in `Z_{p_k} ≀ Z_{p_{k−1}}`,
  and the edge check of section 7 runs with that group in place of `Z_p`.

**Residuals for `k = 4`:**
- **R1 (mixed case).** A slice sees `y_k` at one `y_{k−1}` value, but `H_k` contains
  `Z_{p_{k−1}}`. Then the target difference varies, and the argument for the case outside nested
  Gap A is needed.
- **Gap 1 (bottom level, case (b)).** The level-`l` multipliers of `Δ` on `M` need not be 1. The
  example has `m = 1`, so it is not a case-(b) counterexample, and the case `m ≠ 1` is open.

**For `k ≥ 5` (R2):** deeper nests, where a stabiliser is no longer a group of translations.

## Tests of the gaps on 2310 and 2730

`scripts/bci_2m_gaps.js` builds chords that carry a known regular `c'`: either `π t π^{-1}` with
`π` uniform, or `t κ`. It found no BCI failure in 3,422 chords and 10,584 regular elements on
2310, or in 408 chords and 1,530 elements on 2730.

- **NGA as stated is false**, as `bci-2m-nga.md` predicts.
  - In the NGA family, the shift of `c'^{30}` depends on `y_3` for most elements, including
    elements conjugate to `T`.
  - Every such element passes Babai's criterion, so NGA can hold at best after conjugation.
- **Level 2.**
  - Lemmas 6.2*, 4.2* held everywhere, and `c'` maps `N*_2`-pairs to `N*_2`-pairs.
  - `(C_2)` in its strict form fails whenever slices see `y_4`; the lemmas it was meant to give
    still held.
- **Gap 1.** Route (i) failed in every several-component case (222 on 2310). But `Ψ = Δ` on `M`,
  with its parts at some levels `≥ 2` dropped, killed the class in every instance. This points to
  the construction to prove.
- **Gap 2.** With the rule for representatives, `θ` had multiplier 1 at the levels the `B`-rows
  see, and its shifts were constant modulo `Per(X)` on every `B`-pair: 78,750 pairs on 2310.

## R1 and Gap 1 for `k = 4`

The attack is written out in `bci-2m-r1-gap1.md`, on paper and not refereed.

**R1 is proved for `k = 4`, and it closes Gap R there.**
- The `y_4`-multiplier is constant on cosets of a group `L`. `L` is the whole group unless the
  slice sees `y_4` at one fixed `y_3`-difference, and that "locally nested" case is covered by
  `bci-2m-nga.md`.
- The shifts are constant, by `Hom = 0` and a power that is a pure translation.
- So Lemmas 4.2*, 4.4* and 6.2* hold at level 2 in every configuration for `k = 4`.

**Gap 1 is narrowed to one statement, `(S_Δ)`.**
- **Ratio form.** The class dies with any `Ψ` that fixes the classes and has `y`-multipliers
  `u` off `M` and `m·u` on `M`.
- **Odd `ord(m)` is closed:** take `Ψ = Δ^j` on the whole web, with `2j ≡ 1`.
- **No harmless failures are possible here.** A failure of the ratio form would be a BCI
  counterexample candidate.
- **The multipliers are removed by `Δ_N`** (`N = p_2 ⋯ p_{k−1}`) at every level seen by `Y`.
- **`(S_Δ)`:** for each level `l` seen by `Y`, the level-`l` part of `Δ` on `M` lies in the
  group of maps that change only `y_l` and keep every row of the non-constant half.
  - Given `(S_Δ)`, `Δ` on `M` with every level seen by `Y` dropped kills the class. That matches
    the tests.
  - Proved for `l = 2`, and for `l = 4` in the global configuration.
  - Open when `H_l` misses `Z_{p_2}` and the non-constant rows see `l` at several intermediate
    tuples.

## Gap 1 for `k = 4`, closed by another `Ψ`

The argument is written out in `bci-2m-gap1-k4.md`, on paper and not refereed. It does not prove
`(S_Δ)`; it builds a different `Ψ`. Notation:
- `Δ' = Δ_N`;
- `L_Y` is the set of levels seen by `Y`, and `L_NC` the set seen by a non-constant row;
- `L1 = L_Y ∩ L_NC` and `L0 = L_Y \ L_NC`.

The argument:
1. The `L1`-part of `Δ'` on each class of `M` is one map: this descends through `Y` and through
   the non-constant rows.
2. It has multiplier 1 at the levels in `L1`. So it has odd order dividing `e = ∏_{l ∈ L1} p_l`.
3. Let `Ψ_M` be `Δ'^e` on `M` with its `L0`-coordinates put back, and the identity off `M`. Let
   `Ψ = Δ'^x ∘ Ψ_M` with `x = (1 − e)/2`.
4. Then `Ψ` has `y`-multiplier ratio `m`, so the class dies, also when `ord(m)` is even.

**Left for `k = 4`** (both done since, in `bci-2m-k4-rest.md`; the R1 line became the reordered
R1 Step 3):
- statement (K) in nested configurations: an element that moves a half's rows makes the half
  constant. This is the core of Lemma 5.1 and of case (c);
- one check in Gap 2 at `|W| = 1` when `H_4 ⊇ Z_{p_3}`.

**One line to add to R1, step 3:** `ψ^{p_4}` is a `y_3`-translation only once the `y_4`-shifts
are known to be constant.

**For `k ≥ 5`:**
- Gap R in shift form at levels `2 ≤ j ≤ k − 2`, with deeper nests;
- Gap 2 at `i ≤ k − 3`, a cocycle on two or more intermediate coordinates;
- (K) with deeper nests;
- `6.2*` and `4.4*` above each level.

## `k = 4`: the last pieces, and the proof order

The last pieces are written out in `bci-2m-k4-rest.md`, on paper and not refereed.

- **Lemma T (any `k`).** A row is constant in `y_l` exactly when every twin class of its note
  fibre meets every finer fibre. This gives "constant rows stay constant" at every level, with no
  extra hypothesis.
- **(K) holds in every configuration.** The argument takes a Sylow `q`-subgroup of the group of
  automorphisms of the half whose fibre maps are unitriangular. It covers Lemma 5.1 and case (c).
- **Gap 2 at `|W| = 1` holds for every `H_4`.** `θ` acts above level 2 by one element of
  `Z_{p_4} ≀ Z_{p_3}` on each fibre. A coprime-order argument makes it stabilise every slice, and
  the edge check of section 7 runs.
- **The added line in R1, step 3,** is needed and is harmless.

**So BCI holds for every `n = 2·p_1p_2p_3p_4` on paper, given the cited results.** It has since
been refereed end to end (next section). The proof order:
1. Reduction and divisors, by the `2qrp` theorem (section 3).
2. Chain and normal form (section 4).
3. Row calculus at levels 3 and 4 (section 7), and at level 2 (`bci-2m-r1-gap1.md`, R1;
   `bci-2m-nga.md`).
4. Bottom level:
   - case (a) (section 8.4);
   - Lemma 5.1 and case (c) by (K);
   - case (b) by `bci-2m-gap1-k4.md`.
5. Equal translations (8.3; now repair A, refereed since with the uniform class step).
6. Level 2, with Gap 2.
7. Level 3: `2qrp`, section 7.
8. Top level and assembly.

**For `k ≥ 5`:**
- Gap R in shift form at levels `2 ≤ j ≤ k − 2`;
- Gap 2 at `i ≤ k − 3`;
- the multiplier lemmas, which are all that (K) and Gap 1 need.

## Adversarial referee of the `k = 4` proof

A cold referee read the `k = 4` proof as one text, in the order above, on paper. Its verdict:
**proved modulo two repairable gaps, given the citations.** The newest arguments hold as
written:
- Lemma T: twin classes are the cosets of `Per(A_D)`;
- (K), by the Sylow subgroup;
- Gap 1's `Ψ`;
- the global configuration;
- level 3 and the top level.

**Gaps:**
1. **The steps of R1, step 3, are in a circular order.** The referee worked a repair through:
   1. At fixed `(s, e)` the shift does not depend on `y`.
   2. A loop in `s` gives `g = h(s)`.
   3. The pair maps `ψ` have a constant `y_4`-part, so `ψ^{p_4}` gives `t = 0`.
   4. `Hom = 0` then makes everything constant.
2. **The case split over `B`-shapes in Gap 2 is incomplete.**
   - It must run over every row constant in `y_2` with a non-trivial slice inside a cluster, as
     section 7 of `2qrp` does. A sheared row then gives `y_2`-independence.
   - The mixed case is trivially covered.
   - The branch "all `Z_{p_3} × S`" needs its justification written out.

**Minor errors:**
3. In 8.3, "`δ` lies in the `Z_{p_i}`-factor" is false at `i = 1`. Run the step one coordinate at
   a time.
4. In R1, the reason "`L` is everything or `Z_{p_2} × 0`" should be that subgroups are products
   of coordinate subgroups.

**Wording:**
5. Define a cluster at level 2.
6. Remove the stale "does not close" statements and the superseded sections of
   `bci-2m-gap1-k4.md`.
7. Give Lemma T's one-line proof.

**Repairs written in** (checked only in part, by the second referee; top of this note):
1. R1 Step 3 in the order (i)–(iv): `bci-2m-r1-gap1.md`, R1 Step 3; `bci-2m-k4-rest.md`,
   section 3.
2. Gap 2 split over every row constant in `y_2` with a non-trivial slice (shapes S, T, R; cases
   I–III), with the period claim of the "all `Z_{p_3} × S`" branch proved by counting rows:
   `bci-2m-k4-rest.md`, section 2. Its multiplier-1 premise (the rule of section 8.2) is
   treated in section 2a there:
   - Lemma Theta: with representatives `u' ≡ 0` at `p_2, p_3, p_4` and at the primes of `2q`
     whose factor lies in `H_2`, `θ_{a,b}` keeps every `l`-component and has level-`l`
     multiplier 1 whenever `b − a ∈ H_2 + π(H_l)`. So "`θ` moves `y_3` while `H_4` misses
     `Z_{p_3}`" does not arise.
   - The power `θ^M` (`M ≡ 0 mod p_2(p_2 − 1)`, `M ≡ 1 mod p_3 p_4`) keeps the edges inside
     the components, replacing the `N*_2`-pair arguments. The premise is then needed only at the
     levels seen both inside the components and by a `B`-row. This closes Case II at level 4
     for all primes, and the coset condition at a level no inside row sees.
   - Case I with an inside shape-S row is closed when every `B`-row sees every level used, or
     in product form when `p_3 ∤ p_4 − 1`.
   - **Open:** clusters with mixed `B`-rows (2a, item 6). These are: `p_3 | p_4 − 1` in product
     form (first at 6090); or a shape-S `B`-row whose two levels come from different bases.
3. Section 8.3 run coordinatewise, so that `i = 1` is covered.
4. R1 Step 2: subgroups of `Z_{p_2} × Z_{p_3}` are products of coordinate subgroups.
5. Clusters at level 2: `bci-2m-k4-rest.md`, section 2.
6. Stale statements marked superseded: top of this note, the theorem's status, section 12, the
   "`k = 4`" sections above; `bci-2m-gap1-k4.md`, sections 4–6, now point to
   `bci-2m-k4-rest.md`.
7. Lemma T: twin classes are the cosets of `Per(A_D)`, `bci-2m-k4-rest.md`, section 0.

## Tests of the Gap 1 constructions on 2310 and 2730

`scripts/bci_2m_sdelta.js` builds chords in case (b), with `m = −1`, from a uniform map `κ` that
fixes the classes. The families vary the multipliers at levels 3 and 4: `±1`, product 1 or not,
of order 5 (2310) or 3 (2730), and depending on `y_2`, on `y_3`, or on both.
- There were 1,556 instances on 2310 and 1,100 on 2730. 266 of them are the open configuration:
  `H_l` misses `Z_{p_2}`, and the non-constant rows see `l` at 2 to 5 intermediate tuples.
- `(S_Δ)` held in every instance, although some multiplier at a level seen by `Y` was not 1 in
  about 80% of them.
- `Δ` on `M` with the levels seen by `Y` dropped killed the class every time.
- The `Ψ` of `bci-2m-gap1-k4.md` was checked on 1,008 instances. It is an automorphism, fixes
  the classes, has ratio `m`, and kills the class in every one.
- The probe proposed in `bci-2m-r1-gap1.md` behaved as predicted: `Δ` fails, the constructions
  work.
- Babai found no failure in more than 2,700 elements.

## Mixed clusters

The attack is written out in `bci-2m-mixed.md`, on paper and not refereed.
- **One base per cluster.** Take `Ψ = Φ_a ∘ Ξ_u`, with `Ξ_u` a power of `θ_{a,u}` that has the
  same `y_2`-part, keeps the edges inside the component, and is the identity modulo the period of
  every `B`-row. Then the `B`-edges are kept with no condition on multipliers.
- **Such a power exists** exactly when `gcd(ord φ, ord e) = 1`, where `φ` is the `y_2`-part of
  `θ` and `e` its map modulo the periods of the `B`-rows.
- **Case (i)**, where `p_3 | p_4 − 1`, closes.
- **Residual (R*).** There is a prime `ℓ` (2 is always possible) that divides both `ord φ` and
  the order of a multiplier of `θ` at a level seen by a `B`-row, for every base.
- **Chord shape on 2310** for a test: a single `N*_2` row with a shape-S slice, and two
  `B`-rows. `c'` has multipliers of order 4 at level 2 and `±1` at levels 3 and 4.

## Tests of the mixed clusters and of (R*)

`scripts/bci_2m_mixed.js` ran on 2310 and 2730, plus the (R*) shape on 2310 and 6090. It found no
failure.
- **Instances.** 1,029 mixed chords gave 2,092 mixed (cluster, element) instances; there were
  about 5,400 instances of other shapes.
- **Lemma Theta** was never violated, over about 250k level checks.
- **Multipliers.** With representatives chosen by the rule, `θ`'s multiplier at a level used
  inside the cluster was never `≠ 1`: 0 of 62,548 pairs. With other choices it was `≠ 1` in
  3,300 of 7,296 pairs.
- **A correction per cluster was found in every instance.** In every mixed instance it needs only
  translations and `y_4`-shears.
- **Observation to prove.** A non-trivial `B`-row joining components on which `c'` has
  different multipliers forced that row to be empty or full.
- **The (R*) shape.** Full automorphism groups were computed: 20 chords on 2310 and 3 on 6090.
  - The class-step `Ψ` exists in every group. The correction "`y_4`-part of `θ`, `y_3` fixed" is
    a web automorphism.
  - `⟨c'⟩` is conjugate to `⟨t⟩` in all 42 chords. So (R*) is a gap in the method, not a
    counterexample.
- **Babai** found no failure in any element.

## (R*) refined to (R**)

The working is in `bci-2m-rstar.md`, on paper and not refereed.
- **Lemma E, part (a), holds:** the ends of a joining row lie in one component. **Part (b)**,
  equal multipliers of `θ` at both ends, holds for a level seen inside the components (by Lemma
  Theta) and is **false** in general: a later referee found a counterexample on 2310 at a level
  no inside row sees (`bci-2m-rstar.md`, checked by `scripts/bci_2m_lemma_e.js`). Nothing in the
  final chain uses (b).
- **"Multiplier 1 at every level a joining row sees" is false** for a single base per cluster. In
  the (R*) shape, `θ_{a,a+1}` has level-3 multiplier `−1`, and no one base works at both levels.
- **The working correction** of the tests keeps `θ`'s `y_3`-part and adjusts only `y_4` and the
  translations. It is forced by the mirror-image slices along `φ`-orbits.
- **The residual (R**).** The `y_j`-shift defects across joining rows are a coboundary
  `κ_b − κ_u`, and each `κ_u` must lie in the period of every slice inside the components. That
  is the Case II argument with `N_2 ≡ 0 mod ord(λ_j)`. It holds when `ord(λ_j)` divides
  `p_2(p_2 − 1)`, which includes `λ = −1`, though that is not yet written out as a proof. It is
  not proved for a general order.

## (R**) closed without a shear

The working is in `bci-2m-rss.md`, on paper and not refereed.
- **The route via powers of `θ` gives nothing.** When `λ^N = 1` and `λ ≠ 1`, `θ^N` is the identity
  on `y_j`.
- **The base drops out.** `Φ_a θ_{a,u} = t^{u'} c'^{−u'}`, so `λ_j` stays inside `Φ_0` and needs no
  correction.
- **An explicit coboundary** comes from a base in the `j`-class, by Lemma Theta. A power of
  `θ_{a_C,u}` that fixes `y_2` and acts by translations puts the differences in the period of
  every inside slice.
- **Result.** (R**) holds for every order of `λ_j`, under three conditions:
  - no shear: `θ`'s `y_4`-part does not depend on `y_3`;
  - `p_j ∤ ord(λ_l)`;
  - every level the joining rows see is also seen inside.

  The (R*) shape on 2310 is covered.
- **Left:**
  - (O1), a shear with joining rows of shapes S and T;
  - (O2), a level the joining rows see but no inside row does;
  - (O3), a spiral at level 3 (`p_3 | ord(λ_4)`, first at 6090).

## Lemma H: a Hall complement closes (O1)–(O3)

The working is in `bci-2m-o123.md`, on paper and not refereed.
- **The setting.** `G` is the restriction to a cluster of the elements of `⟨c', t⟩` that fix every
  2-fibre. Its subgroup `N` consists of the elements with `y_2` fixed, level-3 multiplier 1, and
  level-4 multipliers in the Sylow `p_3`-subgroup.
- **Condition (H4):** the `y_4`-multipliers are constant on the 3-fibres of the cluster. Under it,
  `N` is a normal Hall `{p_3, p_4}`-subgroup, and Schur–Zassenhaus gives a complement `C`.
- **Lemma H.** Let `ξ_u` be the element of `C` in `θ_{a,u} N`, and `Ψ = Φ_a ∘ ξ_u`. Then
  `Ψ` keeps every joining edge.
  - It closes (O1), the shear, and (O3), the spiral at 6090.
  - It re-proves Cases I–III, (C1), (C2), (R**) and (C*) in one stroke.
- **(O2)** closes under (H4). The parts at a level no inside row sees are taken from the note
  side.
- **(O4), closed in `bci-2m-o4.md`** (on paper, not refereed). Level 4 is seen only through
  slices nested at one common `y_3`-difference, so `N` need not be normal and Lemma H does not
  apply. No group is needed there: `Ψ = Φ_0 ∘ M_u^{-1}`, where `M_u` fixes `y_2`, takes the
  whole `y_3`-part of `θ` from one base of the cluster and the whole `y_4`-part from one base of
  each class of components joined by rows that see `y_4`. The `y_4`-shear this mixing creates is
  harmless, because `y_4` is seen only between paired layers, which `M_u` moves by one shift.
- **The check holds:** both glued `Ψ` (Lemma H's and the one for (O4)) are uniform on every
  fibre and keep every edge, so they lie in `L^{(k)}` (`bci-2m-o4.md`, section 3).
- **Refereed since:** Lemma H, (O2) and (O4) by a second referee, no mathematical gap; the
  intermediate repairs only in part ("What was refereed", top of this note). Tests of Lemma H and
  (O2): `scripts/bci_2m_lemma_h.js` (`bci-2m-o123.md` section 5).

## Case tree at level 2 (`k = 4`)

How the class step at level 2 (section 8.2) splits, cluster by cluster, and where each branch is
closed.
1. *One level-2 component:* the multiplier `ρ_0/ρ_Γ` is 1 and the class is 0.
2. *`B` empty* (every row joining two components has empty or full slices): `Ψ = Φ_0`.
3. *`B` non-empty, and no `N*_2`-row has a non-trivial slice:* `Ψ` is `Φ_0` on `(D, y_2)` and the
   identity above.
4. *Otherwise:* some `N*_2`-row has a non-trivial slice, so `L_in` is not empty, and `L_B` is not
   empty (`B`-rows have non-trivial slices; `bci-2m-k4-rest.md` section 2a).
   - `Z_{p_3} ⊂ H_4`, so (H4) holds (`bci-2m-o123.md` section 1):
     - `L_B ⊂ L_in`: Lemma H (`bci-2m-o123.md` section 2);
     - `L_B ⊄ L_in`: then `L_in ≠ {3, 4}`, so `|L_in| = 1`: (O2) (`bci-2m-o123.md` section 3).
   - `Z_{p_3} ⊄ H_4`: (O4) (`bci-2m-o4.md`; some slice of the cluster sees `y_4`, as an aperiodic
     chord has `N*_4` non-empty), in three subcases by where 4 lies: in `L_in` only, in `L_B`
     only, in both (`bci-2m-o4.md` section 2).

## `k ≥ 5`

The working is in `bci-2m-k5.md`, on paper. A referee read Lemma S, Lemma H\*, (K) and Gap 1
for every `k` and found that they hold; it checked Lemma R only at the points where it could break,
and found the gap in the earlier 8.3 that repair A closes (`bci-2m-k5.md`, section 9).
- **Lemma S** proves 6.2\*, 4.2\* and 4.4\* (unitriangular form) at every level, by a Sylow argument
  as in (K) and a downward induction on the level. This is the part of Gap R that the later steps
  use; at `k = 4` it also re-proves the conclusion of R1 without its case split.
- With it, (K), Gap 1, Lemma 5.1, case (c) and the equal translations hold for every `k`, and so do
  the class steps at levels `k − 1` and `k − 2`.
- At a level `2 ≤ i ≤ k − 3` the class step closes when the cluster sees at most two levels above
  `i` (Lemma R), and under the condition (H\*) with `L_B ⊆ L_in` (Lemma H\*, the general Lemma H).
- **Open when written, closed since:** (O\*), a cluster seeing three or more levels above `i` with
  a nest or with a level that only joining rows see. For `k = 5` this is the only open step, at level 2. `bci-2m-ostar.md` and
  `bci-2m-ostar2.md` narrow it to (O\*\*\*): crossing classes of the non-global levels, and outside
  levels on joining rows that miss the finest bad level; `bci-2m-ostar3.md` narrows that to (O⁴).
  Tests on 30030
  (`scripts/bci_2m_k5.js`) found no failure.
- **The class step, uniformly** (`bci-2m-class-step-uniform.md`, on paper; read by a referee with
  repair A, no gap, two wording repairs written in). Lemma Tr: a
  transfer (products of the `Φ_x` and their powers) removes every prime of `p_i − 1` that does not
  divide the number `c` of components, and reduces each other prime `ℓ` to a target that depends on
  the `Z_ℓ`-coordinate of the position only. Lemma Q: on the components with `Z_ℓ`-coordinate `r`, the
  ℓ-part of `t^{x_r} c'^{−x_r}` (`x_r` zero at every other prime) seen through the levels that only the
  rows within these components see, the identity at the levels the rows leaving them see. It has
  multiplier 1 at every level seen both ways, because two rows seeing a level differ in `Z_ℓ` there,
  so `Z_ℓ ⊆ H_l`. This proves the class step at every level `2 ≤ i ≤ k − 1` for every `k`, and
  supersedes Lemmas R, H\*, C, F, G, G\*, X, G\*′ as parts of the proof. Tested on 30030 (`ℓ = 2`,
  636 instances, all crossing and all earlier open instances included): no failure.
  Tested also on 10374 = 2·3·7·13·19 (`k = 4`, level 2, odd `ℓ = 3` and `ℓ = 2`, `H_2 ≠ 0` in
  some instances; `scripts/bci_2m_lemma_q.js`, 153 instances): no failure.
- **Status** (top of this note): every `k` proved on paper given the cited results; read end to
  end by one referee (its repairs M1, M2 written in after the read and read by a further referee: they hold);
  not formalised in Lean; tested on samples only, which for `k ≥ 5` check the constructions, not
  the theorem.

## End-to-end runs (`scripts/bci_2m_end_to_end.js`)

Written for the end-to-end read, then merged from its two forms (for `k ≤ 4` and for `k = 5`;
the logic is unchanged). From a regular `c'` in normal form and an aperiodic chord it keeps, the
script applies only the maps of the text: the bottom cases (a) and (b) (Gap 1's `Ψ`, 8.4), an
explicit averaging word in `t` and `c'` in place of Schur–Zassenhaus, the power, and Lemma Tr and
Lemma Q at levels `2..k`. It checks that every conjugator is a web automorphism, 6.2\* (sampled),
`α_i = β_i` at each level, and that the final `c'` equals `t` at every point. The script's
header gives the elements and the chords.

Runs made here, each under 5 minutes (`node scripts/bci_2m_end_to_end.js PRIMES SECONDS SEED`).
An instance is one element on one chord; "Lemma Q" counts the steps where Lemma Q had a
non-trivial ℓ-part to remove; "between clusters" counts the steps where a row of `N*_i` joins two
clusters (the shape of the repaired fact (F7) of the class-step note).

| primes | `k` | seconds, seed | instances | case (a) | case (b) (with `L1 ≠ ∅`) | Lemma Q (levels, ℓ) | between clusters | failures |
|---|---|---|---|---|---|---|---|---|
| 3 | 1 | 60, 1 | 8,471,710 | 364,236 | 0 | — | — | 0 |
| 3,5 | 2 | 280, 1 | 1,275,532 | 44,740 | 30,917 (28,211) | 141,259 (2; 2) | — | 0 |
| 3,7 | 2 | 280, 1 | 682,728 | 24,279 | 17,673 (16,259) | 43,555 (2; 2) | — | 0 |
| 3,5,7 | 3 | 280, 1 | 43,578 | 1,040 | 1,500 (1,399) | 11,070 (2, 3; 2, 3) | 5,503 | 0 |
| 5,7,11 | 3 | 280, 2 | 3,405 | 162 | 197 (179) | 812 (2, 3; 2, 5) | 475 | 0 |
| 5,11,31 | 3 | 280, 2 | 173 | 5 | 15 (11) | 43 (2, 3; 2, 5) | 28 | 0 |
| 3,5,7,11 | 4 | 280, 1 | 560 | 22 | 14 (14) | 238 (2, 3, 4; 2, 3, 5) | 191 | 0 |
| 3,7,13,19 | 4 | 280, 2 and 250, 3 | 14 + 15 | 4 | 0 | 4 (3; 2) | 11 | 0 |
| 5,7,11,13 | 4 | 250, 2 | 16 | 0 | 0 | 4 (2; 2) | 8 | 0 |
| 3,5,7,11,13 | 5 | 250, 3 | 15 | 0 | 0 | 8 (3, 4; 2, 5) | 0 | 0 |

Case (b) met the multiplier `m = −1` only when `p_1 = 3`, and `m = 2, 3, 4` with `p_1 = 5`
(5,7,11: 42, 41, 114; 5,11,31: `m = 2` and `m = 4`); a mixed half (always constant) occurred
with `p_1 = 5` only. Case (c) with `m ≠ 1`, which 8.4 excludes, never occurred. Odd `ℓ` occurred
in Lemma Q: ℓ = 3 at level 3 of 3,5,7 (the top level) and of 3,5,7,11 (a middle level); ℓ = 5 at
the top level of 5,7,11, 5,11,31 and 3,5,7,11, and at level 4 of 3,5,7,11,13 (a middle level).
Wall times were 257 to 287 seconds (60 for `k = 1`); a run of 5,7,11,13 with 280 seconds took
313 seconds and is not counted.

The referee's own runs on 30030 (`k = 5`, four runs of the `k = 5` form, outputs read here):
13 + 16 + 10 + 15 = 54 instances, case (b) in 8 (all with `m = −1` and `L1 ≠ ∅`), Lemma Q steps
at levels 2, 3, 4 and 5 (ℓ = 2, 3, 5), 24 steps with a row of `N*_i` between clusters, no
failure.

What this shows and does not show:
- The maps of the text, applied in the proof order, carry `c'` to `t` in every instance, with no
  other conjugation; every conjugator is a web automorphism.
- `c'` is a conjugate of `t` by construction, so a solution exists; the runs check the maps, not
  that one exists. The DMMS chain and the normalisations before normal form are not run.
- `k = 4` and `k = 5` are thin: about 600 and 70 instances; case (b) at `k = 5` only in the
  referee's 8 instances. At `k = 5` the automorphism checks sample edges (600 notes); the final
  comparison with `t` is complete.
