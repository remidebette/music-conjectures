# 60 onsets on 720 pulses

Part of [fuglede-dim-1.md](fuglede-dim-1.md). A study on paper, with computations marked as such; nothing here is
proved in Lean. The question: does every spectral rhythm of 60 onsets on 720 = 2⁴·3²·5 pulses tile? It is the
only size that our theorems leave on 720 pulses.

`A` is such a rhythm and `B` a spectrum of it, both of size 60 = 2²·3·5.

## Why the known steps fail

| Step | What it would need | Here |
|---|---|---|
| Unused prime | an odd prime of 720 that does not divide 60 | 3 and 5 both do |
| Cofactor | 45, 80 or 144 divides 60 | none does |
| Erasing the digits in base 3 | cofactor 80 less than 3·20 | 80 > 60 |
| Erasing the digits in base 5 | cofactor 144 less than 5·12 | 144 > 60 |
| Keeping one digit in base 3 (`c p`, `p = 3`, `c = 20`) | `20 < 3 s` for each prime `s` of 20 | fails for 2 and for 5 |
| Keeping one digit in base 5 (`c = 12`) | nothing to drop: 5 divides 720 once | no use |
| The size `p q r` | 30 onsets | 60 = 2·(2·3·5) |
| Odd size, missing order | a size prime to 2 | 60 is even |
| Lemma 4 (interleaving) | that the rhythms tile, which is the question | circular |

**What would be enough.** If only one place in base 3 is linked ([fuglede-large-prime.md](fuglede-large-prime.md),
"Keeping one digit"), all is reduced to 60 onsets on 240 = 2⁴·3·5 pulses, and there 15 divides 60: the cofactor step
ends the proof. There are two places in base 3, so the question is whether both can be linked at once.

## Is it stated elsewhere?

Not in what we have at hand.

- Lean projects: `Er1c0v0/fuglede-cyclic-lean` has `(pqr)²` for every size (900, not 720) and any powers for the size
  `pqr` only (30, not 60); its transfer theorem has the condition that fails above. `kbtit25` has `p²q²r` and
  `p²q²r²`: 720 has 2⁴. Uyar's Theorem C asks for `3 > 2⁴`.
- Papers: T. Fallon, G. Kiss, A. Mayeli, G. Somlai, arXiv:2308.16277v4, have `p²q²r` with `r > p²q²`. Andersen's Theorem 6
  asks for at most one repeated odd prime power with `p > 2^(a-1)`, here `3 > 8`. One web search for `p^n q² r` and for the
  order 720 found nothing more.

## Counting pairs is not enough (computed)

`scripts/fuglede_pair_counts.py 720 60` asks for numbers of pairs by order, for `A` and `B`, that satisfy the
inequalities behind the former case tree for 360, and that rule out each standard complement. An integer program
solver finds some in 3 minutes, for example

- `A`: 2: 15, 3: 30, 5: 60, 8: 15, 12: 30, 15: 120, 18: 45, 72: 15, 80: 120, 90: 180, 144: 180, 240: 180, 360: 360,
  720: 420;
- `B`: 2: 10, 3: 60, 5: 80, 6: 20, 15: 160, 36: 60, 40: 60, 80: 20, 120: 120, 144: 180, 180: 300, 240: 40, 720: 660.

These are counts only: nothing says that a rhythm has them. But a case tree on these inequalities cannot close the
size, and another constraint is needed. The counts ignore the sizes of the classes modulo 3 and 9.
