# /// script
# requires-python = ">=3.11"
# ///
"""Test the converse of `allLinked_of_treeLike` for domains: is a tree-like folded graph needed?

For spanning trees the tree-like condition is exact (`treeLike_iff_linked`, TreeLikeNecessity.lean):
when the folded graph is not tree-like, two spanning trees are out of reach of each other by leaf
exchanges. The question here is whether the same holds for the connected fundamental domains and
their steps (`Step` of PeriodicGraphs.lean: one vertex replaced by another of its orbit, or the
whole domain moved by the group).

The graph is built from the folded multigraph Q and a voltage in ℤ on each edge (the usual way to
unfold a graph with a free action of ℤ): vertices (o, n) for o a vertex of Q and n in ℤ, and for
each edge f from o to p with voltage t, the edges (o, n) - (p, n + t). ℤ acts by n ↦ n + 1, freely,
with the vertices of Q as its orbits. Everything is done in the graph itself, in a window of
levels wide enough for every domain (a connected domain spans fewer than |Q| levels per voltage):

- the domains are the sets holding one vertex of each orbit, connected in the induced graph,
  listed up to the action (the vertex of orbit 0 put at level 0);
- two domains are joined when one vertex replaced by another of its orbit gives the other, up
  to the action (a move by the group is free here, as domains are listed up to it);
- the groups are the connected components of that relation.

Examples (`--example`):

- `path-generic`: Q is the path a, u, v, b with every edge doubled (u and v are cut vertices and
  the block u-v holds both: not tree-like), voltages 0 and 1 on a-u, 0 and 2 on u-v, 0 and 4 on
  v-b. Expected: 8 domains in 2 groups of 4 (as in the free-group example of
  `leaf_exchange.py --free`).
- `path-equal`: the same path, voltages 0 and 1 on each of the three pairs (the ladder of
  `MusicConjectures/Regions/DomainConverse.lean`). Expected: 8 domains in one group, although the
  folded graph is not tree-like: the converse of `allLinked_of_treeLike` fails for domains.

`--random N` tries N random voltage assignments on random small multigraphs and tabulates, for the
graphs that are not tree-like, how many have all their domains in one group.

Usage:
    uv run scripts/domain_converse.py --example path-equal
    uv run scripts/domain_converse.py --random 300
"""

from __future__ import annotations

import argparse
import itertools
import random
import sys

sys.path.insert(0, __file__.rsplit("scripts", 1)[0] + "scripts")
from leaf_exchange import tree_like  # noqa: E402


def graph(m, edges, width):
    """The unfolded graph in the window of levels [-width, width]: adjacency of (o, n)."""
    adj = {}
    for o in range(m):
        for n in range(-width, width + 1):
            adj[(o, n)] = set()
    for o, p, t in edges:
        for n in range(-width, width + 1):
            if -width <= n + t <= width:
                adj[(o, n)].add((p, n + t))
                adj[(p, n + t)].add((o, n))
    return adj


def connected(cells, adj):
    cells = set(cells)
    start = next(iter(cells))
    seen = {start}
    todo = [start]
    while todo:
        x = todo.pop()
        for y in adj[x]:
            if y in cells and y not in seen:
                seen.add(y)
                todo.append(y)
    return seen == cells


def normal(levels):
    """A domain as its levels per orbit, moved so that orbit 0 sits at level 0."""
    return tuple(n - levels[0] for n in levels)


def domains(m, edges, adj, reach):
    out = []
    for rest in itertools.product(range(-reach, reach + 1), repeat=m - 1):
        levels = (0,) + rest
        if connected([(o, levels[o]) for o in range(m)], adj):
            out.append(levels)
    return out


def groups(m, edges):
    span = (m - 1) * max(abs(t) for _, _, t in edges)
    reach = span
    adj = graph(m, edges, 4 * span + 2)
    doms = domains(m, edges, adj, reach)
    index = {d: i for i, d in enumerate(doms)}
    parent = list(range(len(doms)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for d in doms:
        for o in range(m):
            for n in range(-2 * span - 1, 2 * span + 2):
                if n == d[o]:
                    continue
                e = list(d)
                e[o] = n
                if connected([(q, e[q]) for q in range(m)], adj):
                    e = normal(e)
                    assert e in index, (d, e)
                    a, b = find(index[d]), find(index[e])
                    parent[a] = b
    comps = {}
    for d in doms:
        comps.setdefault(find(index[d]), []).append(d)
    return doms, sorted(comps.values(), key=len, reverse=True)


EXAMPLES = {
    # vertices a, u, v, b = 0, 1, 2, 3
    "path-generic": (4, [(0, 1, 0), (0, 1, 1), (1, 2, 0), (1, 2, 2), (2, 3, 0), (2, 3, 4)]),
    "path-equal": (4, [(0, 1, 0), (0, 1, 1), (1, 2, 0), (1, 2, 1), (2, 3, 0), (2, 3, 1)]),
}


def ends(m, edges):
    return [(i, o, p) for i, (o, p, _) in enumerate(edges)]


def report(name, m, edges):
    doms, comps = groups(m, edges)
    tl = tree_like(m, ends(m, edges))
    print(f"{name}: tree-like: {tl}; {len(doms)} domains in {len(comps)} group(s) of sizes "
          f"{[len(c) for c in comps]}")
    for c in comps:
        print("   ", sorted(c))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--example", choices=sorted(EXAMPLES))
    ap.add_argument("--random", type=int)
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    if a.example:
        m, edges = EXAMPLES[a.example]
        report(a.example, m, edges)
    if a.random:
        rng = random.Random(a.seed)
        stats = {}
        shown = 0
        for _ in range(a.random):
            m = rng.randint(3, 5)
            edges = []
            # a random connected multigraph: a random tree, then a few more edges
            for o in range(1, m):
                edges.append((rng.randrange(o), o))
            for _ in range(rng.randint(0, m)):
                o, p = rng.sample(range(m), 2)
                edges.append((o, p))
            vedges = [(o, p, rng.randint(-2, 2)) for o, p in edges]
            # ℤ must act with the graph connected: some cycle with voltage sum not 0 generating ℤ
            # (checked below: the window graph restricted to levels must link (0, 0) to (0, 1))
            adj = graph(m, vedges, 12)
            seen = {(0, 0)}
            todo = [(0, 0)]
            while todo:
                x = todo.pop()
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            if (0, 1) not in seen or max(abs(t) for *_, t in vedges) == 0:
                continue
            tl = tree_like(m, [(i, o, p) for i, (o, p) in enumerate(edges)])
            doms, comps = groups(m, vedges)
            key = (tl, len(comps) == 1)
            stats[key] = stats.get(key, 0) + 1
            if not tl and len(comps) == 1 and shown < 3:
                shown += 1
                print(f"not tree-like, one group: {m} vertices, edges {vedges}, "
                      f"{len(doms)} domains")
        for (tl, one), k in sorted(stats.items()):
            print(f"tree-like {tl}, one group {one}: {k}")


if __name__ == "__main__":
    main()
