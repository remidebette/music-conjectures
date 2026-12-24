# /// script
# requires-python = ">=3.10"
# ///
"""A step of index two in a product of two note clocks: the count, and the construction in numbers.

The case: steps s, a, b with six different neighbours in a finite commutative group; the multiples of
s have index 2, a and b generate the group, both make an even number of tours, one of them 4 or more.
`MusicConjectures/Paths/IndexTwoEven.lean` proves that three Hamilton cycles share out the edges.

1. Counts the choices of three steps (up to sign) that generate a product Z_m x Z_n, m dividing n,
   and those among them with a step s as above.
2. Builds the switches of the proof for each choice on groups with up to the given number of elements
   and checks from scratch that the two colours are one tour each, and that one of them passes an edge
   out of the multiples of s and its image under s the same way round.

Computation, not proof. Usage:
    python scripts/alspach_index_two.py 72
"""
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd, prod

Place = tuple[int, ...]


class Product:
    """A product of note clocks, such as Z_m x Z_n."""

    def __init__(self, *clocks: int) -> None:
        self.clocks, self.size, self.zero = clocks, prod(clocks), (0,) * len(clocks)

    def places(self) -> list[Place]:
        return list(product(*map(range, self.clocks)))

    def parities(self, *places: Place) -> set[tuple[int, ...]]:
        """The values at these places of each homomorphism to Z_2."""
        homs = product(*(range(2 if n % 2 == 0 else 1) for n in self.clocks))
        return {tuple(sum(a * x for a, x in zip(h, p)) % 2 for p in places) for h in homs}

    def add(self, p: Place, q: Place) -> Place:
        return tuple((x + y) % n for x, y, n in zip(p, q, self.clocks))

    def times(self, k: int, p: Place) -> Place:
        return tuple(k * x % n for x, n in zip(p, self.clocks))

    def multiples(self, p: Place) -> list[Place]:
        out, x = [self.zero], p
        while x != self.zero:
            out.append(x)
            x = self.add(x, p)
        return out


def word(r: int, k: int) -> list[int]:
    """Zigzags in 2r gaps, then a staircase of k gaps."""
    return [i % 2 for i in range(2 * r)] + list(range(k))


def tours(L: int, cols: int, c: int, w: list[int | None]) -> list[dict[Place, list[Place]]]:
    """The two colours on places (column, height), with a switch at height w[i] in the gap i."""
    def norm(i: int, j: int) -> Place:
        return (0, (j + c) % L) if i == cols else (cols - 1, (j - c) % L) if i < 0 else (i, j % L)

    corners = {(i, h % L) for i, h in enumerate(w) if h is not None}
    out: list[dict[Place, list[Place]]] = [
        {(i, j): [] for i in range(cols) for j in range(L)} for _ in range(2)]
    for i in range(cols):
        for j in range(L):
            up = ((i, j) in corners) != (norm(i - 1, j) in corners)
            across = ((i, j) in corners) != (norm(i, j - 1) in corners)
            for colour, q in ((int(up), norm(i, j + 1)), (int(not across), norm(i + 1, j))):
                out[colour][i, j].append(q)
                out[colour][q].append((i, j))
    return out


def walk(edges: dict[Place, list[Place]], start: Place) -> list[Place]:
    """The closed tour through `start`."""
    out, prev, cur = [], None, start
    while True:
        out.append(cur)
        x, y = edges[cur]
        prev, cur = cur, (y if x == prev else x)
        if cur == start:
            return out


def heights(L: int, cols: int, c: int, p: int, t: int) -> list[int | None]:
    """Heights with w[i + p] = w[i] + t for some i, as in `good_two_first` and `good_two_last`."""
    k = gcd(c, L) - 1
    v = word((cols - 3 - k) // 2, k)
    assert len(v) == cols - 3
    w: list[int | None]
    if p == 1:
        w, free = [*v, v[-1] + t, None], cols - 2
    else:
        w, free = [*v, None, v[cols - 2 - p] + t], cols - 3
    part = set(walk(tours(L, cols, c, w)[1], (free, 0)))
    assert len(part) < L * cols
    w[free] = next(y for y in range(L) if ((free, y) in part) != ((free, (y + 1) % L) in part))
    return w


def construct(g: Product, s: Place, a: Place, b: Place) -> bool:
    inside = set(g.multiples(s))
    if len(g.multiples(a)) > len(g.multiples(b)):
        a, b = b, a  # the columns are the tours of `a`, the step with more of them
    col = g.multiples(a)
    L, cols = len(col), g.size // len(col)
    at = {(i, j): g.add(g.times(i, b), g.times(j, a)) for i in range(cols) for j in range(L)}
    place = {x: p for p, x in at.items()}
    c = place[g.times(cols, b)][1]
    both = a not in inside and b not in inside
    for d in ([g.add(s, b), g.add(s, g.times(-1, b))] if both else [s]):
        for e in (d, g.times(-1, d)):
            p, t = place[e]
            if not 1 <= p <= cols - 2:
                continue
            colours = [walk(x, (0, 0)) for x in tours(L, cols, c, heights(L, cols, c, p, t))]
            if any(len(x) != g.size for x in colours):
                return False
            for tour in colours:
                x = [at[q] for q in tour]
                edges = set(zip(x, x[1:] + x[:1]))
                if any((u in inside) != (v in inside) and (g.add(u, s), g.add(v, s)) in edges
                       for u, v in edges):
                    return True
            return False
    return False


def main() -> None:
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    count: Counter[str] = Counter()
    for m in range(2, top + 1):
        for n in range(m, top // m + 1, m):
            g = Product(m, n)
            steps = [p for p in ((x, y) for x in range(m) for y in range(n))
                     if g.times(-1, p) != p and p <= g.times(-1, p)]
            mult = {p: set(g.multiples(p)) for p in steps}
            index = {p: g.size // len(mult[p]) for p in steps}
            span = {(p, q): len(mult[p]) * len(mult[q]) // len(mult[p] & mult[q])
                    for p, q in combinations(steps, 2)}
            for p, q, r in combinations(steps, 3):
                if span[p, q] < g.size:
                    both = {g.add(x, y) for x in mult[p] for y in mult[q]}
                    x, order = r, 1
                    while x not in both:
                        x, order = g.add(x, r), order + 1
                    if order * len(both) < g.size:
                        continue
                count["choices"] += 1
                case = [(s, a, b) for s, a, b in ((p, q, r), (q, p, r), (r, p, q))
                        if index[s] == 2 and span[a, b] == g.size and index[a] % 2 == 0
                        and index[b] % 2 == 0 and max(index[a], index[b]) >= 4]
                if case:
                    count["in the case"] += 1
                    count["built and checked"] += all(construct(g, *x) for x in case)
    print(f"products of two note clocks, up to {top} elements:", dict(count))


if __name__ == "__main__":
    main()
