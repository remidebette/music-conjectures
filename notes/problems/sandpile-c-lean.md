# Conjecture C for abelian groups in Lean

Conjecture C (`sandpile-tonnetz.md`, §6) for the generalized dihedral group of a finite abelian
group `P` is a statement about the Haar graph of `P` with offsets `c : Fin 3 → P`: when
`c 1 − c 0` and `c 2 − c 0` generate `P`, the notes' sandpile group `K(H)` embeds in the triads'
sandpile group `K(G)` with a quotient of order 3. In Lean it is `Sandpile.OneFactorTripled` with
`ZMod n` replaced by any finite abelian group; `oneFactorTripled` proves the cyclic case and
`sandpile_h2` the case of a 3-group of rank two. What is left is the reduction (R1)–(R3) of §3
for every finite abelian group, and the assembly.

**Done**: `Sandpile.tripled_of_closure_eq_top` (written out as
`Sandpile.oneFactorTripled_of_addCommGroup`) in
[`SandpileAbelian.lean`](../../MusicConjectures/Chords/SandpileAbelian.lean), with only `propext`,
`Classical.choice` and `Quot.sound`. The rows below say where each step went. In Lean, (R1) is stated as
`1 ∈ (3 − b*, 3 − b, e)`, the form the row-sum lemma `index_triad_split` asks for.

**Final theorem.** For every finite abelian group `P` and offsets `c` whose steps generate `P`,
there is an injective `f : K(H) →+ K(G)` with `Nat.card (K(G) ⧸ f.range) = 3`.

**The reduction** (ours, on paper in §3 for cyclic `P`; the same steps for any `P`). Let `P'` be
the elements of order prime to 3 and `P₃ = P ⧸ P'`, a 3-group. Work in the group ring
`R = (ZMod 3^j)[P]`, where the Laplacians are multiplication by `3`, `b = c₀ + c₁ + c₂` and its
conjugate `b*`.

* `e = |P'|⁻¹ Σ_{a ∈ P'} a` is an idempotent (`|P'|` is a unit modulo `3^j`), and `R e` is the
  group ring of `P₃`, with `b` sent to the offsets modulo `P'`.
* (R1) `(g − 1)²` and `(h − 1)²` lie in `(3, b, b*)`, with `g = c₁ − c₀` and `h = c₂ − c₀`
  (three moves in characteristic three). They generate the augmentation ideal `I`, so
  `I³ ⊆ (3, b, b*)`. Modulo 3, `1 − e` lies in `I` and is idempotent, so `1 − e ∈ (3, b, b*)`;
  3 is nilpotent, so `(b, b*)` contains `1 − e`.
* (R3) On `R (1 − e)` the row sum of `L_G` is unimodular, so the cokernel of `L_G` has the size
  of the cokernel of its determinant `9 − b b*`, which is `L_H`
  (`index_span_quad_eq_index_det`, already in `SandpileReduction.lean`).

So for every `j`, the counts of elements killed by `3^j` satisfy
`|K_P(G)[3^j]| · |K_{P₃}(H)[3^j]| = |K_P(H)[3^j]| · |K_{P₃}(G)[3^j]|`. On `P₃`, `sandpile_h2`
(rank two) or `oneFactorTripled` (cyclic, through `P₃ ≃ ZMod 3^a`) gives one box moved onto a
row of length `b`, which is the hypothesis of `exists_injective_index_three`. Away from 3 the two
groups agree (`natCard_criticalGroup_nsmul_eq`).

| Row | Content | Needs | Status |
|---|---|---|---|
| C1 | Counts as indices in `(ZMod 3^j)[P]`: the Laplacians as multiplication in the group ring | `card_torsionBy_lap*_mul_eq_index` | done: `index_note_eq`, `index_triad_eq` |
| C2 | The idempotent `e`, the split `R ≅ R e × R (1 − e)`, and `R e ≅ (ZMod 3^j)[P₃]` | | done: `avgKer`, `index_span_one_sub_avgKer`, `index_span_quad_one_sub_avgKer` |
| C3 | (R1) on any `P`: `1 − e ∈ (b, b*)` | C2 | done: `one_mem_span_rowSum_avgKer` |
| C4 | (R3) on `R (1 − e)`, and the identity of counts | C1–C3 | done: `exists_card_torsionBy_eq_mul` |
| C5 | The final theorem, from `sandpile_h2` and `oneFactorTripled` on `P₃` | C4 | done: `tripled_map`, `tripled_of_closure_eq_top` |

Not in this plan: groups that are not generalized dihedral. There Conjecture C fails in general
([`sandpile-c-nonabelian.md`](sandpile-c-nonabelian.md)).
