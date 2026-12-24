"""Fair traversals on the non-abelian groups of order pq (p, q odd primes, q dividing p - 1).

The group is G = Z/p ⋊ Z/q: pairs (a, i) acting on Z/p by x ↦ r^i x + a, with r of order q
modulo p. N = {(a, 0)} is the normal subgroup of order p; every element outside N has order q
and generates one of the p subgroups of order q (its "line": the generators outside N that
share a subgroup).

For a generating set S, closed under inverses, whose generators outside N do not all lie on
one line, the script builds an explicit list of Hamiltonian cycles and paths of the Cayley
graph with rational weights and checks, in exact arithmetic, that their weighted colour counts
are equal on all classes {s, s⁻¹}. Averaging over the left translations (automorphisms that keep
colours) then covers every edge equally: a fair traversal in the sense of Gillibert's conjecture.
For small groups (`--edges`) the equal cover is also counted edge by edge.

Method (notes/problems/gillibert-fair-traversal.md, "Groups of order pq"):

* Lifted cycles. A word of q generators that visits every coset of N once and whose product is
  not the identity gives, repeated p times, a Hamiltonian cycle (the Factor Group Lemma:
  D. Witte, J. A. Gallian, A survey: Hamiltonian cycles in Cayley graphs, Discrete Math. 51
  (1984) 293–304, §2.2). For d, s outside N on different lines, with s ≡ d^k modulo N, the
  word is d^(q-1) s when k = 1, and d^(q-1-k) s d^-(k-1) s otherwise (2 ≤ k ≤ q - 2; s is
  replaced by its inverse when k = q - 1).
* Paths through N first. For n in N and s outside: walk a coset of N with n, step by s, q times.
* The weights are explicit (functions `line_and_one`, `outside`, `mixture`).

Limit: when all the generators outside N lie on one line (so S also has generators in N), the
lifted cycles do not exist and the script refuses; that case is open here.

Usage:
    python scripts/fair_pq.py                # a few sets on orders 21, 39, 55, 203
    python scripts/fair_pq.py --survey 300   # random generating sets, orders up to 300
    python scripts/fair_pq.py --edges        # also count the cover edge by edge (order 21, 55)
"""
from __future__ import annotations

import argparse
import random
import sys
from fractions import Fraction
from itertools import combinations

sys.stdout.reconfigure(encoding="utf-8")


class Group:
    def __init__(self, p: int, q: int):
        assert (p - 1) % q == 0 and q % 2 == 1 and q > 1
        self.p, self.q, self.order = p, q, p * q
        self.r = next(x for x in range(2, p) if pow(x, q, p) == 1)
        self.pw = [pow(self.r, i, p) for i in range(q)]

    def mul(self, x, y):
        return ((x[0] + self.pw[x[1]] * y[0]) % self.p, (x[1] + y[1]) % self.q)

    def inv(self, x):
        i = (-x[1]) % self.q
        return ((-self.pw[i] * x[0]) % self.p, i)

    def cls(self, x):
        """The colour of a generator: the pair {x, x⁻¹}, named by its smaller element."""
        return min(x, self.inv(x))

    def line(self, x):
        """The subgroup of order q of an element outside N, named by its fixed point on Z/p."""
        assert x[1] != 0
        return x[0] * pow(1 - self.pw[x[1]], -1, self.p) % self.p

    def walk(self, word, start=(0, 0)):
        out = [start]
        for t in word:
            out.append(self.mul(out[-1], t))
        return out

    def counts(self, word):
        c: dict = {}
        for t in word:
            c[self.cls(t)] = c.get(self.cls(t), 0) + 1
        return c


def lifted_cycle(G: Group, d, s):
    """The Hamiltonian cycle (word of pq generators) heavy in d, for d, s outside N on different lines."""
    assert G.line(d) != G.line(s)
    k = s[1] * pow(d[1], -1, G.q) % G.q
    if k == G.q - 1:
        s, k = G.inv(s), 1
    if k == 1:
        word = [d] * (G.q - 1) + [s]
    else:
        word = [d] * (G.q - 1 - k) + [s] + [G.inv(d)] * (k - 1) + [s]
    cyc = word * G.p
    v = G.walk(cyc)
    assert v[-1] == v[0] and len(set(v)) == G.order, "not a Hamiltonian cycle"
    return cyc


def n_first_path(G: Group, n, s):
    """The Hamiltonian path that walks each coset of N with n and changes coset with s."""
    word = (([n] * (G.p - 1) + [s]) * G.q)[:-1]
    assert len(set(G.walk(word))) == G.order, "not a Hamiltonian path"
    return word


def line_and_one(G: Group, A, s):
    """Cycles with weights whose counts are 1 on every class of A ∪ {s}; A on one line, s off it.

    For d in A the cycle heavy in d has x_d edges of d (q - 1 or q - 2) and the cycle heavy in s
    has y_d (1 or 2). Class d gets w_d x_d + w'_d y_d = q / (a + 1); the totals W_d = w_d + w'_d
    must sum to 1, which fits between the bounds because a ≤ (q - 1) / 2.
    """
    a, q = len(A), G.q
    target = Fraction(q, a + 1)
    data = []
    for d in A:
        heavy_d, heavy_s = lifted_cycle(G, d, s), lifted_cycle(G, s, d)
        x = Fraction(G.counts(heavy_d)[G.cls(d)], G.p)
        y = Fraction(G.counts(heavy_s)[G.cls(d)], G.p)
        data.append((heavy_d, heavy_s, x, y))
    lo = sum(target / x for *_, x, y in data)
    hi = sum(target / y for *_, x, y in data)
    assert lo <= 1 <= hi
    theta = (1 - lo) / (hi - lo) if hi != lo else Fraction(0)
    out = []
    for heavy_d, heavy_s, x, y in data:
        W = target / x + theta * (target / y - target / x)
        wd = (target - W * y) / (x - y)
        assert 0 <= wd <= W
        # one unit of weight on a cycle = its counts divided by p; scale so each class gets 1
        out.append((wd / target / G.p, heavy_d))
        out.append(((W - wd) / target / G.p, heavy_s))
    return out


def outside(G: Group, out_classes):
    """Cycles with weights whose counts are equal (to 1) on every class outside N."""
    lines: dict = {}
    for s in out_classes:
        lines.setdefault(G.line(s), []).append(s)
    assert len(lines) >= 2, "all generators outside N lie on one line: open case"
    groups = list(lines.values())
    l = len(out_classes)
    if any(l - len(g) == 1 for g in groups):
        big = max(groups, key=len)
        (s,) = [x for x in out_classes if x not in big]
        return line_and_one(G, big, s)
    # every class lies in the sets (line ∪ {b}); weights u_line / (l - t) make the cover equal
    fam = []
    u = {i: Fraction(l - len(g), l - len(g) - 1) for i, g in enumerate(groups)}
    sigma = sum(u[i] / (l - len(g)) for i, g in enumerate(groups))
    for i, g in enumerate(groups):
        cover = u[i] * Fraction(l - len(g) - 1, l - len(g)) + sigma  # the same for every line
        for b in out_classes:
            if b not in g:
                for w, cyc in line_and_one(G, g, b):
                    fam.append((w * u[i] / (l - len(g)) / cover, cyc))
    return fam


def mixture(G: Group, S):
    """Weighted Hamiltonian paths and cycles with equal counts on the classes of S (see the module docstring)."""
    classes = sorted({G.cls(x) for x in S})
    in_n = [c for c in classes if c[1] == 0]
    out = [c for c in classes if c[1] != 0]
    Nm1 = G.order - 1
    k, m, l = len(classes), len(in_n), len(out)
    fam = []  # (weight, word, kind); a cycle stands for its pq paths: counts times (pq - 1) / pq
    lam = Fraction(m * Nm1, k * G.q * (G.p - 1))
    assert 0 <= lam < 1
    for n in in_n:
        for s in out:
            fam.append((lam / (m * l), n_first_path(G, n, s), "path"))
    for w, cyc in outside(G, out):
        # `outside` gives 1 per class with cycles; as paths each class gets (pq - 1) / pq per unit
        fam.append(((1 - lam) * w * Fraction(Nm1, l) * Fraction(G.order, Nm1), cyc, "cycle"))
    total = {c: Fraction(0) for c in classes}
    for w, word, kind in fam:
        scale = Fraction(Nm1, G.order) if kind == "cycle" else 1
        for c, v in G.counts(word).items():
            total[c] += w * scale * v
    assert all(v == Fraction(Nm1, k) for v in total.values()), total
    return fam, classes


def edge_cover(G: Group, fam):
    """Cover of every edge by all left translates, counted directly (small groups only)."""
    elems = [(a, i) for a in range(G.p) for i in range(G.q)]
    cover: dict = {}
    for w, word, kind in fam:
        if kind == "cycle":  # its pq paths: each edge of the cycle is on pq - 1 of them
            w = w * Fraction(G.order - 1, G.order)
        for g in elems:
            v = G.walk(word, g)
            for x, y in zip(v, v[1:]):
                e = (min(x, y), max(x, y))
                cover[e] = cover.get(e, Fraction(0)) + w
    return set(cover.values()), len(cover)


def random_set(G: Group, rng):
    while True:
        size = rng.randint(2, 6)
        S = [(rng.randrange(G.p), rng.randrange(G.q)) for _ in range(size)]
        S = [x for x in S if x != (0, 0)]
        out = {G.cls(x) for x in S if x[1] != 0}
        if len({G.line(x) for x in out}) >= 2:
            return S


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--survey", type=int, metavar="ORDER")
    ap.add_argument("--edges", action="store_true")
    args = ap.parse_args()
    rng = random.Random(1)
    if args.survey:
        done = 0
        for q in (3, 5, 7, 11, 13):
            for p in range(q + 1, args.survey // q + 1):
                if (p - 1) % q or any(p % f == 0 for f in range(2, int(p**0.5) + 1)):
                    continue
                G = Group(p, q)
                for _ in range(20):
                    mixture(G, random_set(G, rng))
                    done += 1
        print(f"{done} random generating sets, orders up to {args.survey}: equal counts on all classes")
        return
    for p, q, S in [(7, 3, [(0, 1), (1, 1)]), (7, 3, [(1, 0), (0, 1), (1, 2), (3, 1)]),
                    (13, 3, [(0, 1), (1, 1), (2, 0)]), (11, 5, [(0, 1), (0, 2), (1, 3)]),
                    (11, 5, [(0, 1), (1, 1), (2, 2), (3, 0), (5, 0)]), (29, 7, [(0, 1), (0, 2), (0, 3), (1, 5), (4, 0)])]:
        G = Group(p, q)
        fam, classes = mixture(G, S)
        line = f"order {p * q}: {len(classes)} classes, {len(fam)} weighted paths and cycles, equal counts"
        if args.edges and p * q <= 60:
            values, edges = edge_cover(G, fam)
            assert len(values) == 1 and edges == len(classes) * p * q
            line += f"; all {edges} edges covered equally"
        print(line)


if __name__ == "__main__":
    main()
