"""The numbers of `MusicConjectures/Paths/SquareBundle.lean` and `SquareBundleAll.lean`.

A strip has `n` fibres of four places in a circle, the last one closing with a shift `h`, and four
edges between the fibres 0 and `k`, shifted by `g`. The search shares its edges out between two
Hamilton cycles, for arcs `k` and `n - k` of 2, 3 or 4 fibres (not both 2) and all shifts.

Output: the numbers of the Lean table, one line for each pair of arcs: bit `4 j + x` of `m` is set
when the edge that arrives at the place `x` of the fibre `j` is red, and the same for the edges
along `a` (`p`) and `b` (`q`). The four edges between the fibres 0 and `k` are bits of `q` at the
fibre 0 and of `p` at the fibre `k`.

    python scripts/alspach_square_bundle.py

`--small`: the 27 groups of 8 and 16 elements of `SquareBundleAll.lean`. The places are `l s + i r + v`,
with `l < n`, `i < 2` and `v` one of `0`, `a`, `b`, `a + b`; `2 r` is the place `w` and `n s` is `j r + v`.
Each line has the colours of the edges that leave each layer along `s`, `r` and round `a`, `b`, then a
walk for each colour, in the format of `TurnCheck.lean`.
"""
import collections
import random
import sys


def edges(n, k, g, h):
    """Each edge as (name, place, place), a place being 4 * fibre + label."""
    out = []
    for j in range(1, n + 1):
        for x in range(4):
            out.append((("m", j, x), 4 * (j - 1) + x, 4 * j + x if j < n else x ^ h))
    for j in range(n):
        if j != k:
            out += [(("p", j, x), 4 * j + x, 4 * j + (x ^ 1)) for x in (0, 2)]
        if j != 0:
            out += [(("q", j, x), 4 * j + x, 4 * j + (x ^ 2)) for x in (0, 1)]
    return out + [(("c", 0, x), x, 4 * k + (x ^ g)) for x in range(4)]


def split(es, size, rng):
    """Two Hamilton cycles that share out the edges: colour one edge, then what it forces."""
    at = collections.defaultdict(list)
    for i, (_, u, v) in enumerate(es):
        at[u].append(i)
        at[v].append(i)
    col = [None] * len(es)
    deg = [[0] * size, [0] * size]
    end = [list(range(size)), list(range(size))]
    count = [0, 0]
    trail = []

    def put(i, c):
        todo = [(i, c)]
        while todo:
            i, c = todo.pop()
            if col[i] is not None:
                if col[i] != c:
                    return False
                continue
            _, u, v = es[i]
            if deg[c][u] == 2 or deg[c][v] == 2:
                return False
            eu, ev = end[c][u], end[c][v]
            if eu == v and count[c] != size - 1:
                return False
            trail.append((i, c, eu, ev))
            col[i] = c
            count[c] += 1
            for w in (u, v):
                deg[c][w] += 1
            if eu != v:
                end[c][eu], end[c][ev] = ev, eu
            for w in (u, v):
                if deg[c][w] == 2:
                    todo += [(j, 1 - c) for j in at[w] if col[j] is None]
        return True

    def undo(size_):
        while len(trail) > size_:
            i, c, eu, ev = trail.pop()
            _, u, v = es[i]
            if eu != v:
                end[c][eu], end[c][ev] = u, v
            col[i] = None
            count[c] -= 1
            for w in (u, v):
                deg[c][w] -= 1

    def go():
        free = [i for i in range(len(es)) if col[i] is None]
        if not free:
            return True
        i = max(free, key=lambda i: (sum(deg[c][w] for c in (0, 1) for w in es[i][1:]), rng.random()))
        for c in rng.sample((0, 1), 2):
            mark = len(trail)
            if put(i, c) and go():
                return True
            undo(mark)
        return False

    return col if go() else None


def number(n, k, g, h, col, es):
    red = {e[0] for e, c in zip(es, col) if c == 0}
    m = sum(1 << 4 * j + x for j in range(1, n + 1) for x in range(4) if ("m", j, x) in red)
    m += sum(1 << x for x in range(4) if ("m", n, x ^ h) in red)
    p = sum(1 << 4 * j + x for j in range(n) if j != k for x in range(4) if ("p", j, x & 2) in red)
    q = sum(1 << 4 * j + x for j in range(1, n) for x in range(4) if ("q", j, x & 1) in red)
    p += sum(1 << 4 * k + (x ^ g) for x in range(4) if ("c", 0, x) in red)
    q += sum(1 << x for x in range(4) if ("c", 0, x) in red)
    return m, p, q


def routes():
    """For each set of red labels that enter a square: the red labels that leave it, and its red
    edges along `a` and along `b`, as numbers; 0 when the set is empty or full."""
    out = []
    for r in range(16):
        red = [x for x in range(4) if r >> x & 1]
        blue = [x for x in range(4) if x not in red]
        edge = lambda u, v: ("p", min(u, v)) if u ^ v == 1 else ("q", min(u, v))
        if not red or not blue:
            out.append((0, 0, 0))
            continue
        if len(red) == 2:
            x, z = red
            if x ^ z == 3:
                es, leave = [edge(x, x ^ 1), edge(z, z ^ 1)], blue
            else:
                es, leave = [edge(x, z ^ 3), edge(z ^ 3, x ^ 3)], [x ^ 3, z]
        else:
            x = (red if len(red) == 1 else blue)[0]
            path = [x, x ^ 2, x ^ 3, x ^ 1]
            es, leave = [edge(u, v) for u, v in zip(path, path[1:])], [x ^ 1]
            if len(red) == 3:
                es = [e for e in (("p", 0), ("p", 2), ("q", 0), ("q", 1)) if e not in es]
                leave = [y for y in range(4) if y != x ^ 1]
        out.append((sum(1 << y for y in leave),
                    sum(1 << y for y in range(4) if ("p", y & 2) in es),
                    sum(1 << y for y in range(4) if ("q", y & 1) in es)))
    return out


def cycle(size, at, rng):
    """A Hamilton cycle, as a list of (edge, place it leads to), by random walks."""
    while True:
        path, seen = [(None, 0)], {0}
        while len(path) < size:
            ways = [(i, w) for i, w in at[path[-1][1]] if w not in seen]
            if not ways:
                break
            path.append(rng.choice(ways))
            seen.add(path[-1][1])
        else:
            ways = [i for i, w in at[path[-1][1]] if w == 0]
            if ways:
                return {i for i, _ in path[1:]} | {ways[0]}


def small(n, w, j, v, rng):
    """Three Hamilton cycles for the places l s + i r + v, as numbers for Lean."""
    size = 8 * n
    ring = (1, 3, 0, 2)
    shift = lambda p: (p ^ 4) ^ (w if p >= 4 else 0)
    close = lambda p: shift(p ^ v) if j else p ^ v
    es = []
    for l in range(n):
        for p in range(8):
            es.append(((l, 0, p), 8 * l + p, 8 * (l + 1) + p if l + 1 < n else close(p)))
            es.append(((l, 1, p), 8 * l + p, 8 * l + shift(p)))
            es.append(((l, 2, p), 8 * l + p, 8 * l + (p & 4) + ring[p & 3]))
    at = collections.defaultdict(list)
    for i, (_, x, y) in enumerate(es):
        at[x].append((i, y))
        at[y].append((i, x))
    while True:
        first = cycle(size, at, rng)
        rest = [i for i in range(len(es)) if i not in first]
        met, todo = {0}, [0]
        while todo:
            for i, y in at[todo.pop()]:
                if i not in first and y not in met:
                    met.add(y)
                    todo.append(y)
        two = split([es[i] for i in rest], size, rng) if len(met) == size else None
        if two:
            break
    col = [0] * len(es)
    for i, c in zip(rest, two):
        col[i] = c + 1
    start = [[[col[24 * l + 3 * p + i] for p in range(8)] for i in range(3)] for l in range(n)]
    tours = []
    for c in range(3):
        walk, place, last, met = [], 0, None, {0}
        while len(met) < size:
            i, y = next((i, y) for i, y in at[place] if col[i] == c and i != last)
            (l, step, _), x, _ = es[i]
            out = x == place
            around = step == 0 and l == n - 1
            walk += ([0, 6] if out else [7, 1]) if around else [2 * step + (not out)]
            place, last = y, i
            met.add(y)
        tours.append(walk)
    return start, tours


if __name__ == "__main__" and "--small" in sys.argv:
    rng = random.Random(1)
    for n in (1, 2):
        for w in (1, 2, 3):
            for j in (0, 1):
                for v in range(4):
                    # `r` and `s` are not their own opposites, and `s` is neither `r` nor `-r`
                    if (j, v) != (0, 0) and (n == 2 or (j == 1 and v not in (0, w))):
                        print(f"(({n}, {w}, {j}, {v}), {', '.join(map(str, small(n, w, j, v, rng)))})")
elif __name__ == "__main__":
    print("routes:", routes())
    rng = random.Random(1)
    for k in (2, 3, 4):
        for l in (2, 3, 4):
            if k + l > 4:
                row = []
                for g in range(4):
                    for h in range(4):
                        es = edges(k + l, k, g, h)
                        row.append(number(k + l, k, g, h, split(es, 4 * (k + l), rng), es))
                print(f"-- arcs {k}, {l}\n  [{', '.join(map(str, row))}]")
