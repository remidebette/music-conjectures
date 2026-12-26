"""Layers that are a product Z_k x Z_M, not cyclic: exchanges that repeat, written as Lean certificates.

The same search as alspach_small_layers.py, for the layers it leaves out. The place (i, j) is the
number i M + j. Two steps p and q generate the layer, and the third step goes up from layer to layer
and comes back moved by s, with 2 s not 0. One certificate for each choice of p, q, s up to an
automorphism of the layer, and each parity of the number of layers, serves all numbers from 3 on.

    python scripts/alspach_pair_layers.py           search, print a count for each layer
    python scripts/alspach_pair_layers.py --lean     write MusicConjectures/Paths/SmallLayersPair.lean

The choice of exchanges is random; LayerBases.lean says what the kernel checks of each answer, and
LayerTablePair.lean how the automorphisms are used.
"""

import random
import sys
from itertools import combinations
from pathlib import Path

from alspach_small_layers import block, cap, edge, run_of, wrapped

SHAPES = ((2, 4), (2, 6), (2, 8), (4, 4), (2, 10))


class Layer:
    def __init__(self, k, m):
        self.k, self.m, self.n = k, m, k * m

    def add(self, a, b):
        return (a // self.m + b // self.m) % self.k * self.m + (a % self.m + b % self.m) % self.m

    def neg(self, a):
        return -(a // self.m) % self.k * self.m + -(a % self.m) % self.m

    def multiples(self, a):
        out, x = [0], a
        while x:
            out.append(x)
            x = self.add(x, a)
        return out

    def reach(self, p, q):
        out, stack = {0}, [0]
        while stack:
            x = stack.pop()
            for u in (p, q):
                y = self.add(x, u)
                if y not in out:
                    out.add(y)
                    stack.append(y)
        return out

    def automorphisms(self):
        """The images of the places in turn, the identity first."""
        out = []
        for a in range(self.n):
            for b in range(self.n):
                up, right = self.multiples(a), self.multiples(b)
                if len(up) == self.k and len(right) == self.m:
                    f = [self.add(x, y) for x in up for y in right]
                    if len(set(f)) == self.n:
                        out.append(f)
        return sorted(out)

    def parts(self):
        """The largest subgroups that are not everything."""
        some = {frozenset(self.reach(a, b)) for a in range(self.n) for b in range(self.n)}
        some = {s for s in some if len(s) < self.n}
        return sorted(sorted(s) for s in some if not any(s < t for t in some))

    def choices(self):
        """Steps p < q and a shift, one for each class under the automorphisms."""
        maps, seen = self.automorphisms(), set()
        for p, q in combinations(range(self.n), 2):
            if 0 in (self.add(p, p), self.add(q, q), self.add(p, q)) or len(self.reach(p, q)) < self.n:
                continue
            for s in range(self.n):
                if self.add(s, s) == 0 or (p, q, s) in seen:
                    continue
                yield p, q, s
                for f in maps:
                    for a in (f[p], self.neg(f[p])):
                        for b in (f[q], self.neg(f[q])):
                            seen.add((min(a, b), max(a, b), f[s]))

    def parity(self, p, q, s):
        """Whether p and q change side everywhere and s does not."""
        side, stack = {0: 0}, [0]
        while stack:
            x = stack.pop()
            for u in (p, q):
                y = self.add(x, u)
                if y not in side:
                    side[y] = 1 - side[x]
                    stack.append(y)
                elif side[y] == side[x]:
                    return False
        return side[s] == 0


def tours(n, edges):
    near = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)
    left, count = set(range(n)), 0
    while left:
        count += 1
        stack = [left.pop()]
        while stack:
            for w in near[stack.pop()]:
                if w in left:
                    left.remove(w)
                    stack.append(w)
    return count


def splits(layer, p, q, rng):
    """Ways to split the layer into two tours: squares change colour at random."""
    n = layer.n
    colour = {edge(t, layer.add(t, u)): c for c, u in enumerate((p, q)) for t in range(n)}

    def count():
        return sum(tours(n, [e for e in colour if colour[e] == c]) for c in (0, 1))

    out, now = [], count()
    for _ in range(6000):
        y, a, b = rng.randrange(n), rng.choice((p, layer.neg(p))), rng.choice((q, layer.neg(q)))
        z = layer.add(layer.add(y, a), b)
        flat = [edge(y, layer.add(y, a)), edge(layer.add(y, b), z)]
        up = [edge(y, layer.add(y, b)), edge(layer.add(y, a), z)]
        if colour[flat[0]] == colour[flat[1]] != colour[up[0]] == colour[up[1]]:
            for e in flat + up:
                colour[e] ^= 1
            then = count()
            if then <= now or then <= 8 and rng.random() < .35:
                now = then
                if now == 2:
                    out.append([run_of(n, [e for e in colour if colour[e] == c]) for c in (0, 1)])
            else:
                for e in flat + up:
                    colour[e] ^= 1
    return out + [r[::-1] for r in out]


def ways(layer, run, s, x):
    """Edges of the run that s moves to an edge run the same way (x odd) or the opposite way."""
    n, at = layer.n, {t: i for i, t in enumerate(run)}
    turn = 1 if x % 2 else n - 1
    return [(u, v) for u, v in zip(run, run[1:] + run[:1])
            if (at[layer.add(v, s)] - at[layer.add(u, s)]) % n == turn]


def attempt(layer, s, x, runs, blocked, rng):
    """As in alspach_small_layers.py: exchanges that leave one steep tour, or None."""
    n, above = layer.n, [layer.add(t, s) for t in range(layer.n)]
    near = [[] for _ in range(n * x)]

    def swap(a, b, c, d):
        """The steps a c and b d make way for a b and c d."""
        for u, v in ((a, c), (b, d)):
            near[u].remove(v)
            near[v].remove(u)
        for u, v in ((a, b), (c, d)):
            near[u].append(v)
            near[v].append(u)

    def label():
        cycle, place, count = [-1] * (n * x), [0] * (n * x), 0
        for i in range(n * x):
            if cycle[i] < 0:
                before, v, k = None, i, 0
                while cycle[v] < 0:
                    cycle[v], place[v] = count, k
                    k += 1
                    w = near[v][0] if near[v][0] != before else near[v][1]
                    before, v = v, w
                count += 1
        return cycle, place, count

    for g in range(x):
        for t in range(n):
            a, b = g * n + t, (g + 1) * n + t if g < x - 1 else above[t]
            near[a].append(b)
            near[b].append(a)
    w = None
    if blocked:
        cycle, some = label()[0], ways(layer, runs[0], s, x)
        u, v = w = rng.choice([y for y in some if cycle[y[0]] != cycle[y[1]]] or some)
        swap((x - 1) * n + u, (x - 1) * n + v, above[u], above[v])
    gaps = [[None, None] for _ in range(x - 1)]
    for g in range(x - 1):
        for c in (0, 1):
            cycle, place, _ = label()
            used = gaps[g][0] if c else ()
            ban = [edge(*gaps[g - 1][c])] if g else []
            if w:
                ban += [edge(above[w[0]], above[w[1]])] if g == 0 else []
                ban += [edge(*w)] if c == 0 and g == x - 2 else []

            def up(t):
                d = place[(g + 1) * n + t] - place[g * n + t]
                return d == 1 or d < -1

            kinds = ([], [], [])
            for a, b in zip(runs[c], runs[c][1:] + runs[c][:1]):
                if edge(a, b) not in ban and a not in used and b not in used:
                    other = cycle[g * n + a] != cycle[g * n + b]
                    kinds[0 if other else 1 if up(a) == up(b) else 2].append((a, b))
            choice = next((k for k in kinds if k), None)
            if not choice:
                return None
            a, b = gaps[g][c] = rng.choice(choice)
            swap(g * n + a, g * n + b, (g + 1) * n + a, (g + 1) * n + b)
    return (gaps, w) if label()[2] == 1 else None


def search(layer, p, q, s, x, pool, rng):
    """A certificate for x layers: runs, base, block, last edge, ends."""
    n, blocked = layer.n, layer.parity(p, q, s)
    if blocked:
        pool = [r for r in pool if ways(layer, r[0], s, x)]
    for _ in range(20000):
        runs = rng.choice(pool)
        found = attempt(layer, s, x, runs, blocked, rng)
        if found:
            gaps, w = found
            ends = [(i + n) % (2 * n) for i in range(2 * n)]
            for y in gaps:
                ends = cap(ends, n, y)
            more = block(ends, n, runs, gaps[-1], w)
            if more:
                return runs, gaps, more, w, ends
    raise SystemExit(f"nothing found for {layer.k, layer.m, p, q, s, x}")


HEAD = """module

public import MusicConjectures.Paths.LayerTablePair

/-!
# Small layers `ZMod k × ZMod M` with four neighbours each

Generated by `scripts/alspach_pair_layers.py --lean`; do not edit.

`settlesPair_k_M`: any number of layers `ZMod k × ZMod M`, three or more, gives three Hamilton
cycles (`SettlesPair`, `LayerTablePair.lean`), for the products of 8, 12, 16 and 20 places that
are not cyclic. The lists are the automorphisms of the layer, its largest subgroups, and
certificates as in `SmallLayers1.lean` (`LayerBases.lean`).
-/

@[expose] public section

namespace LayerStages
"""


def lean(layer, certificates):
    k, m = layer.k, layer.m
    name, out = f"{k}_{m}", []

    def lists(what, rows, text):
        out.append(f"\n/-- {text} -/\nprivate def {what}_{name} : List (List ℕ) :=\n"
                   + wrapped("[" + ", ".join(map(str, rows)) + "]") + "\n")

    lists("auts", layer.automorphisms(), "The automorphisms.")
    lists("parts", layer.parts(), "The largest subgroups.")
    for i, (p, q, s, (runs, gaps, more, w, ends)) in enumerate(certificates):
        def show(y):
            return "[" + ", ".join(f"(({a}, {b}), ({c}, {d}))" for (a, b), (c, d) in y) + "]"

        last = f"some ({w[0]}, {w[1]})" if w else "none"
        body = wrapped(f"⟨{layer.n}, {p}, {q}, {s}, {runs[0]}, {runs[1]}, {show(gaps)}, "
                       f"{show(more)}, {last}, {ends}⟩")
        out.append(f"\nprivate def d{name}_{i} : Cert :=\n{body}\n"
                   f"\nprivate theorem ok{name}_{i} : d{name}_{i}.OkIn (addPair {k} {m}) := by\n"
                   f"  decide +kernel\n")
    names = wrapped("[" + ", ".join(f"d{name}_{i}" for i in range(len(certificates))) + "]")
    oks = wrapped(", ".join(f"ok{name}_{i}" for i in range(len(certificates))) + ", by simp⟩")
    out.append(f"\n/-- **Layers `ZMod {k} × ZMod {m}`.** -/\n"
               f"theorem settlesPair_{name} : SettlesPair {k} {m} := by\n"
               f"  refine settlesPair_of (A := auts_{name}) (B := parts_{name}) (L :=\n{names})\n"
               f"    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)\n"
               f"  simp only [List.forall_mem_cons]\n  exact ⟨\n{oks}\n")
    return "".join(out)


def main():
    rng, text = random.Random(3), HEAD
    for k, m in SHAPES:
        layer, certificates, last = Layer(k, m), [], None
        for p, q, s in layer.choices():
            if last != (p, q):
                last, pool = (p, q), splits(layer, p, q, rng)
            for x in (3, 4):
                certificates.append((p, q, s, search(layer, p, q, s, x, pool, rng)))
        print(f"Z_{k} x Z_{m}: {len(certificates)} certificates")
        text += lean(layer, certificates)
    if "--lean" in sys.argv:
        path = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
        (path / "SmallLayersPair.lean").write_text(
            text + "\nend LayerStages\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
