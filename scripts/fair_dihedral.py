# /// script
# requires-python = ">=3.11"
# ///
"""Fair lists of Hamiltonian paths for EVERY connected Cayley graph of a dihedral group.

`scripts/fair_moves.py` covers the graphs whose generators are all reflections (the triad
graphs). Here the generators may also be rotations (on 12 notes: transposing a chord by a
step, next to the P, L, R kind of moves). The result is known on paper: G8 of lnv-louis/math,
`programs/gillibert/RESULTS.md`), with its path construction from G5. This
script is the reference for a Lean proof; it builds the paths and the weights explicitly and
checks them, and it organises the argument differently:

**Elements.** The dihedral group of order 2n as the maps x ↦ ±x + k of the note clock Z/n:
(0, k) is the rotation by k, (1, k) the reflection x ↦ k − x. A generator set is a set of
**colours**: a rotation class {k, −k} or a reflection k. Edges join g and g·c (right
multiplication), so left multiplication is a symmetry that keeps every colour.

**Nested coset paths** (G5's construction). Order the colours. Start from the one-vertex path
at the identity. For each colour in turn, if it enlarges the subgroup H generated so far to H',
walk the cosets of H inside H' one after the other, each by a left-translated copy of the path
so far, going from one coset to the next by an edge of the new colour. Such a path uses the
colours of the order exactly f(prefix) − f(shorter prefix) times, where f(A) = N − N/|⟨A⟩|
(N = 2n): its count vector is the **greedy vertex** of f for that order. The path exists for
every order in which all rotation colours come before all reflection colours, or all reflection
colours before all rotation colours (G5's parity argument; asserted below). Other orders can
fail (example: reflection 0, rotation n/2, reflection 1, for n = 6 or 8).

**Polymatroid.** f is normalised, monotone and submodular (1/a + 1/b ≤ 1/|⟨A∪B⟩| + 1/|⟨A∩B⟩|
for subgroups, ours on paper). By Edmonds (1970; see `KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean`), every point of its base polytope
B(f) = {y ≥ 0 : y(A) ≤ f(A), y(E) = f(E)} is a convex combination of greedy vertices. The
script uses a constructive form (ours, standard idea): from a greedy vertex v, go through the
point y to the boundary z = v + t(y − v) of B(f); z lies on a face y(A0) = f(A0), which is
B(f restricted to A0) × B(f contracted by A0), both smaller; recurse and concatenate the
orders. The weights are rational.

**The mixture** (replaces G8's mixing; ours). Equal use of every edge means the count vector
x = (2n − 1)·size/Σ size (size 1 for an involution, 2 for a rotation class {k, −k}). Split the
colours into rotations R and reflections S, both nonempty (otherwise it is
`fair_moves.py` or not connected). Two points of B(f):
- P (rotations first): on S the vector u, uniform over the images of S in the quotient by the
  rotation subgroup K = ⟨R⟩, then uniform among the lifts of each image; on R the rest,
  (x − (1 − λ)w)/λ.
- Q (reflections first): on R the vector w, the greedy vertex of f contracted by S (how a path
  through the d cosets of the reflection subgroup H = ⟨S⟩ uses the rotations), with the
  rotation involution last, so that it is used at most once (G8's rule); on S the rest,
  (x − λu)/(1 − λ).
λ is fixed by the totals: λ f(R) + (1 − λ)(d − 1) = x(R). Then x = λP + (1 − λ)Q, and P and Q
lie in the faces where R (resp. S) is tight, so each decomposes into rotations-first (resp.
reflections-first) greedy vertices. Left translations spread every colour over its edges.

Usage:
    uv run scripts/fair_dihedral.py                  # 12 notes: P, L, R and the transposition by a fifth
    uv run scripts/fair_dihedral.py 12 r1 s0 s4      # note clock, then colours: rK rotation, sK reflection
    uv run scripts/fair_dihedral.py --survey 10 4    # every connected colour set (up to 4 colours) to 10
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm

El = tuple[int, int]  # (0, k) rotation by k, (1, k) reflection x ↦ k − x
Colour = tuple[str, int]  # ("r", k) the rotations ±k, ("s", k) the reflection k


class Dihedral:
    def __init__(self, n: int):
        self.n, self.N = n, 2 * n
        self.elements = [(e, k) for e in (0, 1) for k in range(n)]
        self._orders: dict[frozenset[Colour], int] = {}

    def mul(self, g: El, h: El) -> El:  # g ∘ h
        return ((g[0] + h[0]) % 2, ((-1) ** g[0] * h[1] + g[1]) % self.n)

    def inv(self, g: El) -> El:
        return (0, -g[1] % self.n) if g[0] == 0 else g

    def gens(self, c: Colour) -> set[El]:
        return {(0, c[1] % self.n), (0, -c[1] % self.n)} if c[0] == "r" else {(1, c[1] % self.n)}

    def size(self, c: Colour) -> int:
        return len(self.gens(c))

    def closure(self, colours) -> frozenset[El]:
        gens = set().union(*(self.gens(c) for c in colours)) if colours else set()
        seen, todo = {(0, 0)}, [(0, 0)]
        while todo:
            x = todo.pop()
            for g in gens:
                y = self.mul(x, g)
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    def order(self, colours) -> int:
        key = frozenset(colours)
        if key not in self._orders:
            self._orders[key] = len(self.closure(key))
        return self._orders[key]

    def f(self, colours) -> Fraction:
        """The rank: how many edges a path that keeps every coset of ⟨colours⟩ in one block uses inside them."""
        return self.N - Fraction(self.N, self.order(colours))

    def colour_of(self, x: El, y: El) -> Colour:
        d = self.mul(self.inv(x), y)
        return ("s", d[1]) if d[0] else ("r", min(d[1], -d[1] % self.n))

    def path(self, order: list[Colour]) -> list[El]:
        """The nested coset path for this order (G5), from the identity."""
        path, H = [(0, 0)], frozenset({(0, 0)})
        for c in order:
            H2 = self.closure([cc for cc in order[: order.index(c) + 1]])
            if H2 == H:
                continue
            coset = lambda y: min(self.mul(y, h) for h in H)  # noqa: E731
            best = None
            for first in sorted(self.gens(c)):  # keep one direction (G5); the other if it fails
                out, seen, ok = list(path), {coset(path[0])}, True
                while len(out) < len(H2):
                    nxt = [self.mul(out[-1], g) for g in [first] + sorted(self.gens(c))]
                    nxt = [y for y in nxt if coset(y) not in seen]
                    if not nxt:
                        ok = False
                        break
                    y = nxt[0]
                    seen.add(coset(y))
                    out += [self.mul(y, p) for p in path]
                if ok:
                    best = out
                    break
            assert best is not None, f"no nested path for {order}"
            path, H = best, H2
        return path

    def profile(self, path: list[El], colours) -> dict[Colour, int]:
        assert len(path) == self.N == len(set(path)), "not a Hamiltonian path"
        used = {c: 0 for c in colours}
        for x, y in zip(path, path[1:]):
            used[self.colour_of(x, y)] += 1  # KeyError: not an edge
        return used


def greedy(g, order) -> dict:
    out, done = {}, []
    for c in order:
        out[c] = g(done + [c]) - g(done)
        done.append(c)
    return out


def decompose(g, ground: list, y: dict) -> dict[tuple, Fraction]:
    """y in the base polytope of g on `ground`, as a convex combination of greedy vertices (orders)."""
    if len(ground) <= 1:
        return {tuple(ground): Fraction(1)}
    order = tuple(ground)
    v = greedy(g, list(order))
    if all(v[c] == y[c] for c in ground):
        return {order: Fraction(1)}
    best = None
    for r in range(1, len(ground)):
        for A in combinations(ground, r):
            ya, va = sum(y[c] for c in A), sum(v[c] for c in A)
            if ya > va:
                t = (g(list(A)) - va) / (ya - va)
                if best is None or t < best[0]:
                    best = (t, list(A))
    t, A0 = best
    assert t >= 1
    z = {c: v[c] + t * (y[c] - v[c]) for c in ground}
    rest = [c for c in ground if c not in A0]
    inner = decompose(g, A0, z)
    outer = decompose(lambda B: g(A0 + list(B)) - g(A0), rest, z)
    out: dict[tuple, Fraction] = {order: 1 - 1 / t} if t > 1 else {}
    for o1, w1 in inner.items():
        for o2, w2 in outer.items():
            out[o1 + o2] = out.get(o1 + o2, 0) + w1 * w2 / t
    return out


def mixture(D: Dihedral, colours: list[Colour]) -> dict[tuple, Fraction]:
    """Orders with positive weights whose nested paths use every colour in proportion to its size."""
    assert D.order(colours) == D.N, "not connected"
    total = sum(D.size(c) for c in colours)
    x = {c: Fraction((D.N - 1) * D.size(c), total) for c in colours}
    R = [c for c in colours if c[0] == "r"]
    S = [c for c in colours if c[0] == "s"]
    if not R:
        return decompose(D.f, S, x)
    n = D.n
    gK = n // (D.order(R) // 1)  # K = ⟨r^gK⟩
    a = D.N // D.order(R)
    d = D.N // D.order(S)  # H's rotations are the multiples of d
    images: dict[int, list[Colour]] = {}
    for c in S:
        images.setdefault(c[1] % gK, []).append(c)
    u = {c: Fraction(a - 1, len(images) * len(images[c[1] % gK])) for c in S}
    # w: the greedy vertex of the contraction by S, the rotation involution (if any) last, so it is
    # used at most once, and only when the other rotations do not reach every coset of H (G8)
    gR = lambda B: D.f(S + list(B)) - D.f(S)  # noqa: E731
    w = greedy(gR, sorted(R, key=lambda c: 2 * c[1] == n))
    fR = D.f(R)
    lam = (sum(x[c] for c in R) - (d - 1)) / (fR - (d - 1))
    assert 0 < lam < 1
    P = {c: (x[c] - (1 - lam) * w[c]) / lam for c in R} | u
    Q = {c: (x[c] - lam * u[c]) / (1 - lam) for c in S} | w
    out: dict[tuple, Fraction] = {}
    for first, second, pt, wt in ((R, S, P, lam), (S, R, Q, 1 - lam)):
        g1 = D.f
        base = D.f(first)
        g2 = lambda B, first=first, base=base: D.f(first + list(B)) - base  # noqa: E731
        for o1, w1 in decompose(g1, first, pt).items():
            for o2, w2 in decompose(g2, second, pt).items():
                out[o1 + o2] = out.get(o1 + o2, 0) + wt * w1 * w2
    return out


def check(D: Dihedral, colours: list[Colour], edges: bool) -> int:
    mix = mixture(D, colours)
    total = sum(D.size(c) for c in colours)
    mean = {c: Fraction(0) for c in colours}
    for order, wt in mix.items():
        assert wt > 0
        path = D.path(list(order))
        used = D.profile(path, colours)
        assert used == greedy(D.f, list(order)), "not the greedy vertex"
        for c in colours:
            mean[c] += wt * used[c]
    assert all(mean[c] == Fraction((D.N - 1) * D.size(c), total) for c in colours)
    if edges:
        den = lcm(*(wt.denominator for wt in mix.values()))
        use: Counter = Counter()
        for order, wt in mix.items():
            path = D.path(list(order))
            for t in D.elements:
                q = [D.mul(t, v) for v in path]
                for p1, p2 in zip(q, q[1:]):
                    use[frozenset((p1, p2))] += int(wt * den)
        expected = sum(D.N * D.size(c) // 2 for c in colours)  # edges per colour: N/2 or N
        assert len(use) == expected and len(set(use.values())) == 1, "not fair"
    return len(mix)


def parse(n: int, words: list[str]) -> list[Colour]:
    out = []
    for w in words:
        k = int(w[1:]) % n
        out.append(("r", min(k, -k % n)) if w[0] == "r" else ("s", k))
    return out


def survey(top: int, most: int) -> None:
    count = 0
    for n in range(2, top + 1):
        D = Dihedral(n)
        colours = [("r", k) for k in range(1, n // 2 + 1)] + [("s", k) for k in range(n)]
        for r in range(1, most + 1):
            for cs in combinations(colours, r):
                if any(c[0] == "s" for c in cs) and [c for c in cs if c[0] == "s"][0][1] == 0 \
                        and D.order(cs) == D.N:
                    check(D, list(cs), edges=n <= 8)
                    count += 1
    print(f"{count} connected colour sets (up to {most} colours, note clocks 2 to {top}, one reflection at 0): "
          "every nested path Hamiltonian with the greedy counts, every mixture fair (edge by edge up to 8)")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("clock", nargs="*")
    p.add_argument("--survey", nargs=2, type=int, metavar=("N", "K"))
    p.add_argument("--orders", action="store_true", help="also try every order (shows which fail)")
    a = p.parse_args()
    if a.survey:
        survey(*a.survey)
        return
    n = int(a.clock[0]) if a.clock else 12
    D = Dihedral(n)
    colours = parse(n, a.clock[1:]) if a.clock else parse(12, ["s0", "s4", "s9", "r7"])
    mix = mixture(D, colours)
    names = " ".join(f"{c[0]}{c[1]}" for c in colours)
    print(f"D_{n} (order {D.N}), colours {names}: mixture of {check(D, colours, edges=True)} orders, "
          "every edge used equally (checked)")
    for order, wt in sorted(mix.items(), key=lambda kv: -kv[1])[:6]:
        print(f"  {wt}  " + " ".join(f"{c[0]}{c[1]}" for c in order))
    if a.orders:
        bad = []
        for order in permutations(colours):
            try:
                D.path(list(order))
            except AssertionError:
                bad.append(order)
        print(f"orders without a nested path: {len(bad)}", bad[:3])


if __name__ == "__main__":
    main()
