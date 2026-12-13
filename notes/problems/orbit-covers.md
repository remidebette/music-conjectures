# Orbit covers of a chord: what holds, what needed repair

Sources: D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373 (S), and
*Mathematical principles of a generalized tonal practice*, arXiv:2609.22975 (P). The nerve of a
covering of a scale by chords is from G. Mazzola, *The Topos of Music* (Birkhäuser, 2002), §13.2,
doi:10.1007/978-3-0348-8141-8_13. Summaries are our own words.

Number the degrees of a scale by `ZMod n` (a note clock of scale degrees). The **orbit cover** of
a chord is the family of its translates: on 7 degrees, root-third-fifth gives the seven diatonic
triads. Its **nerve** records which chords share a degree.

## In Lean

| Statement | Source | Lean | State |
|---|---|---|---|
| A cover is PaperLib's development of a set | S Def. 3.1 | `OrbitCover.orbitCover_eq` | proved |
| An automorphism is a cover morphism iff an affine map sends `A` into `B` | P Thm 5.1, p. 45 | `OrbitCover.isMorphism_addEquiv_iff` | proved, for automorphisms |
| With every homomorphism allowed (P Def. 4.2) the "only if" fails | P Thm 5.1 | `OrbitCover.isMorphism_zero`, `not_affineInto_of_isMorphism` | counterexample |
| Five kinds of triad on 7 degrees up to translation | S Thm 3.1, p. 10 | `card_translationClasses_seven` | proved |
| Two kinds up to affine maps | S Thm 4.1, p. 14 | `card_affineClasses_seven` | proved |
| Faces of the two nerves: 7, 14, 7 and 7, 21, 7 | S p. 11 | `faceCount_tertian`, `faceCount_cluster` | proved |
| The second kind is the Fano plane | S p. 11 | `cluster_eq_translate_paley` (with PaperLib's `paleySevenDiffSet`) | proved |
| Affinely equivalent chords have isomorphic nerves | S Cor. 4.1; P Thm 4.1, p. 32 | `AffineEquiv.nerveIso` | proved, every `n` |
| Isomorphic nerves force affinely equivalent chords | same | `nerveIso_eight`, `not_affineEquiv_eight` | false on 8 degrees |
| Mode morphisms `j ↦ (m / gcd n m) j` form a category | P Def. 2.2, p. 10 | `ModeMorphism.modeHom_comp_ne` | false: 2 → 4 → 2 |
| The pairs a region may expand to | P formula (42), p. 85 | `FunctionalExpansion.rule4_notMem_printed`, `rohrmeier_mem_repaired` | formula repaired |

## The converse of the nerve theorem

The faces of the nerve are the sets of chords inside a translate of `-A`
(`OrbitCover.isFace_iff_subset`), so an isomorphism of nerves is an isomorphism of two set systems
that both have the rotation of `ZMod n` as an automorphism. P. P. Pálfy, *Isomorphism problem for
relational structures with a cyclic automorphism*, European J. Combin. 8 (1987), 35–43,
doi:10.1016/S0195-6698(87)80018-5, Theorem A: every such isomorphism can be replaced by
multiplication by a unit exactly when `gcd n (φ n) = 1` or `n = 4`. So the converse holds on 7, 19
and 31 degrees for every chord. On 12 and 24 degrees the theorem does not decide it for chord
covers.

Computed, not proved (brute force in Python, not committed): no counterexample among chords with
`gcd n k = 1` for `n ≤ 11`; the only counterexample for `n ≤ 11` is the one on 8 degrees.

## Open here

- The converse for `n = 7` by enumeration (35 triads), and whether it holds for chords with
  `gcd n k = 1` on 12 and 24 notes.
- Betti numbers of the two nerves on 7 degrees (one loop, eight loops) with PaperLib's
  `AbstractSimplicialComplex.bettiNumber`.
- The nerve of the 24 major and minor triads against the Tonnetz, through PaperLib's Dowker
  theorem (C. H. Dowker, *Homology groups of relations*, Annals of Math. 56 (1952), 84–95,
  doi:10.2307/1969768).
