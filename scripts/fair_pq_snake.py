"""Fair traversals for the groups of order p q when a step in N and its conjugate are both moves.

G = Z/p x| Z/q, the pairs (a, k) with (a, k)(b, l) = (a + r^k b, k + l), r of order q modulo p.
N is the subgroup of the (a, 0). The moves: c = (0, 1), and a set X of residues x for the steps
(x, 0) in N. Right multiplication by (x, 0) sends (a, k) to (a + r^k x, k): the same step has
another size at each level k. Conjugation by c sends (x, 0) to (r x, 0).

Suppose X holds some x together with r x. At level q - 1 the step r x has the size that x has at
level 0. So the cosets of <c> can be taken one after the other, a, a + x, a + 2x, ..., each walked
whole, upwards then downwards in turn, crossing at level q - 1 by the step r x and at level 0 by
the step x: the *snake*. It has p - 1 edges in N, the least a Hamiltonian path can have, half of
them of each of the two classes. The *level paths* walk each level whole by one step y of X and
change level q - 1 times. A mixture of the snake and the level paths uses every class of moves
equally often, and with all left translates of each path every edge equally often: a fair
traversal, for every p and q, with no search.

    uv run scripts/fair_pq_snake.py classes QMAX PMAX   # snake and mixture, every p <= PMAX, r
    uv run scripts/fair_pq_snake.py edges P Q R [X...]  # count the use of every edge, small p q

`classes` builds the snake on the group, checks that it is a Hamiltonian path by moves of the
set, and that the weights of the mixture are not negative and give every class (p q - 1) / m, m
the number of classes; it does so for X = {1, r} and for X = {1, r, y} with every third class y.
`edges` lists the paths with whole weights, takes all their left translates and counts how often
each edge of the Cayley graph is used.

Results (every r of order q):
  classes 13 2000: 1,406 cases, 3 <= q <= 13, the snake is a Hamiltonian path and the weights are
    not negative in each; with a third class, 9,624 more cases (p <= 200), the same.
  edges 7 3 2: 756 paths, each of the 63 edges used 240 times.
  edges 11 5 3: 2,200 paths, each of the 165 edges used 720 times.
  edges 31 5 2 3: with the third class of step 3, 372,000 paths, each of the 620 edges used
    92,400 times.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import lcm


def primes(lo: int, hi: int) -> list[int]:
    return [n for n in range(max(lo, 2), hi + 1) if all(n % d for d in range(2, int(n**0.5) + 1))]


def roots(p: int, q: int) -> list[int]:
    """The residues of order q modulo p."""
    return [r for r in range(2, p) if pow(r, q, p) == 1]


def mul(g: tuple[int, int], s: tuple[int, int], p: int, q: int, r: int) -> tuple[int, int]:
    return ((g[0] + pow(r, g[1], p) * s[0]) % p, (g[1] + s[1]) % q)


def snake(p: int, q: int, r: int, x: int) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """The moves of the snake, each with the sound it starts from: cosets a x, a = 0, 1, ..."""
    up, down, far, near = (0, 1), (0, q - 1), (r * x % p, 0), (x, 0)
    g, out = (0, 0), []
    for a in range(p):
        for _ in range(q - 1):
            out.append((g, up if a % 2 == 0 else down))
            g = mul(g, out[-1][1], p, q, r)
        if a < p - 1:
            out.append((g, far if a % 2 == 0 else near))
            g = mul(g, out[-1][1], p, q, r)
    return out


def level_path(p: int, q: int, r: int, y: int) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """Each level whole by the step y, then one level up."""
    g, out = (0, 0), []
    for k in range(q):
        for _ in range(p - 1):
            out.append((g, (y, 0)))
            g = mul(g, (y, 0), p, q, r)
        if k < q - 1:
            out.append((g, (0, 1)))
            g = mul(g, (0, 1), p, q, r)
    return out


def klass(s: tuple[int, int], p: int) -> tuple[str, int]:
    return ("c", 0) if s[1] else ("n", min(s[0], p - s[0]))


def is_path(moves: list, p: int, q: int, r: int) -> bool:
    seen = {moves[0][0]}
    for g, s in moves:
        seen.add(mul(g, s, p, q, r))
    return len(seen) == p * q == len(moves) + 1


def mixture(p: int, q: int, r: int, xs: list[int]) -> dict:
    """Weights of the snake on xs[0], r xs[0] and of the level paths, one for each class of xs."""
    x, pair = xs[0], {min(xs[0], p - xs[0]), min(r * xs[0] % p, p - r * xs[0] % p)}
    ys = sorted({min(y, p - y) for y in xs} | pair)
    share = Fraction(p * q - 1, len(ys) + 1)
    lam = (share - (q - 1)) / ((p - 1) * (q - 1))
    w = {"snake": lam}
    for y in ys:
        w[y] = (share - (lam * (p - 1) / 2 if y in pair else 0)) / ((p - 1) * q)
    assert sum(w.values()) == 1 and all(v >= 0 for v in w.values()), (p, q, r, xs, w)
    # the class counts of the mixture
    tot: dict = {}
    for name, v in w.items():
        moves = snake(p, q, r, x) if name == "snake" else level_path(p, q, r, name)
        for _, s in moves:
            tot[klass(s, p)] = tot.get(klass(s, p), 0) + v
    assert len(tot) == len(ys) + 1 and all(v == share for v in tot.values()), (p, q, r, xs, tot)
    return w


def classes(qmax: int, pmax: int) -> None:
    n = n3 = 0
    for q in primes(3, qmax):
        for p in primes(q + 1, pmax):
            if (p - 1) % q:
                continue
            for r in roots(p, q):
                assert is_path(snake(p, q, r, 1), p, q, r)
                mixture(p, q, r, [1])
                n += 1
                if p <= 200:
                    for y in range(2, (p - 1) // 2 + 1):
                        if y not in (r, p - r):
                            mixture(p, q, r, [1, y])
                            n3 += 1
    print(f"{n} cases: the snake is a Hamiltonian path, the weights are not negative")
    print(f"{n3} cases with a third class: the weights are not negative")


def edges(p: int, q: int, r: int, more: list[int]) -> None:
    w = mixture(p, q, r, [1, *more])
    den = lcm(*(v.denominator for v in w.values()))
    use: dict = {}
    paths = 0
    for name, v in w.items():
        moves = snake(p, q, r, 1) if name == "snake" else level_path(p, q, r, name)
        assert is_path(moves, p, q, r)
        k = int(v * den)
        for h in ((a, l) for a in range(p) for l in range(q)):
            paths += k
            for g, s in moves:
                u = mul(h, g, p, q, r)
                e = frozenset((u, mul(u, s, p, q, r)))
                use[e] = use.get(e, 0) + k
    print(f"{paths} paths, {len(use)} edges, each used {min(use.values())} to {max(use.values())} times")
    assert min(use.values()) == max(use.values())
    assert len(use) == p * q * len(w)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "classes":
        classes(int(a[1]), int(a[2]))
    elif a and a[0] == "edges":
        edges(int(a[1]), int(a[2]), int(a[3]), [int(v) for v in a[4:]])
    else:
        print(__doc__)
