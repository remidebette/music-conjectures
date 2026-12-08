# /// script
# requires-python = ">=3.11"
# ///
"""Check the proof of the swap claim by the folded graph and its spanning trees.

The argument (`notes/problems/mo-92966.md`, "A proof by the folded graph"): a group acts freely
on a graph with m orbits of vertices; folding the graph by the group gives a multigraph Q on m
vertices. A connected fundamental domain is the lift of a spanning tree of Q, and a **leaf
exchange** (a leaf of the tree taken off and hung again by another edge) lifts to a swap of one
cell. So the domains are all linked as soon as the spanning trees of Q are all linked by leaf
exchanges, and that holds when Q has no cut vertex (no vertex whose removal disconnects it).

Two checks, both by enumeration:

- `--random N`: N random connected multigraphs on 2 to 7 vertices (also compared with the exact
  condition of Broersma and Li, 1996: see `tree_like`). For each, the spanning trees
  and the groups that leaf exchanges make of them. Expected: one group whenever there is no cut
  vertex. Also counted: the graphs with a cut vertex that still have one group (the condition is
  enough, not needed).
- `--free`: the example that refutes the claim for every Cayley graph. The free group on x, y
  (its Cayley graph is the tree with four neighbours everywhere) acts on four points a, u, v, b
  by x = (a u)(v b), y = (u v); the subgroup is the stabiliser of a (index 4, not normal). The
  folded graph is the path a, u, v, b with double edges: u and v are cut vertices. The domains
  that hold the empty word are listed straight in the tree, and joined by swaps, moved back by
  the subgroup. Expected: 8 domains in 2 groups of 4. Then a second action, on three points by
  x = (a u), y = (u v): the folded graph is a, u, v with the edges a-u and u-v doubled, u is a
  cut vertex but each of its two blocks holds only that one, so the graph is tree-like and the
  theorem `allLinked_of_treeLike` applies. Expected: 4 domains in one group.

`--random` also compares the condition used in Lean (`TreeLike`, said with cut vertices and the
pieces they leave, no blocks: see `tree_like_by_pieces`) with the block condition.

Usage:
    uv run scripts/leaf_exchange.py --random 2000
    uv run scripts/leaf_exchange.py --free
"""

from __future__ import annotations

import argparse
import itertools
import random
import sys

Edge = tuple[int, int, int]          # (edge id, end, end)


def connected_without(m: int, edges: list[Edge], gone: int | None) -> bool:
    nodes = [v for v in range(m) if v != gone]
    seen = {nodes[0]}
    stack = [nodes[0]]
    while stack:
        v = stack.pop()
        for _, p, q in edges:
            for s, t in ((p, q), (q, p)):
                if s == v and t != gone and t not in seen:
                    seen.add(t)
                    stack.append(t)
    return len(seen) == len(nodes)


def spanning_trees(m: int, edges: list[Edge]) -> list[frozenset[int]]:
    """The spanning trees, each as the set of its edge ids."""
    trees = []
    for chosen in itertools.combinations(edges, m - 1):
        if connected_without(m, list(chosen), None):
            trees.append(frozenset(e[0] for e in chosen))
    return trees


def leaf_groups(m: int, edges: list[Edge]) -> tuple[int, int]:
    """(spanning trees, groups under leaf exchanges)."""
    trees = spanning_trees(m, edges)
    index = {t: i for i, t in enumerate(trees)}
    parent = list(range(len(trees)))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    ends = {e[0]: (e[1], e[2]) for e in edges}
    for tree in trees:
        degree = [0] * m
        for e in tree:
            degree[ends[e][0]] += 1
            degree[ends[e][1]] += 1
        for e in tree:
            for leaf in ends[e]:
                if degree[leaf] != 1:
                    continue
                for f, p, q in edges:            # the leaf hung again by another edge
                    if f not in tree and leaf in (p, q):
                        parent[find(index[tree])] = find(index[tree - {e} | {f}])
    return len(trees), len({find(i) for i in range(len(trees))})


def tree_like(m: int, edges: list[Edge]) -> bool:
    """The condition of H. Broersma and Li Xueliang, "The connectivity of the leaf-exchange
    spanning tree graph of a graph", Ars Combin. 43 (1996), pp. 225-231, Theorem 1 (p. 226),
    read with parallel edges: every block other than a single edge holds at most one cut vertex
    of the graph. (Their paper proves it for simple graphs and says the analogue holds for
    multigraphs; two vertices joined by several edges count here as a block that is not a
    single edge.) A block is a class of edges, two edges that share a vertex being together
    when they are parallel or when their other ends are still joined once that vertex is
    removed (they lie on a common cycle)."""
    cuts = {v for v in range(m) if not connected_without(m, edges, v)}
    parent = {e[0]: e[0] for e in edges}

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for e in edges:
        for f in edges:
            if e[0] >= f[0]:
                continue
            shared = {e[1], e[2]} & {f[1], f[2]}
            if len(shared) == 2 or any(v not in cuts for v in shared):
                parent[find(e[0])] = find(f[0])
    for e in edges:
        for f in edges:
            if e[0] >= f[0] or find(e[0]) == find(f[0]):
                continue
            shared = {e[1], e[2]} & {f[1], f[2]}
            for v in shared:
                a = e[1] if e[2] == v else e[2]
                b = f[1] if f[2] == v else f[2]
                if reach_without(m, edges, a, b, v):
                    parent[find(e[0])] = find(f[0])
    blocks: dict[int, list[Edge]] = {}
    for e in edges:
        blocks.setdefault(find(e[0]), []).append(e)
    for members in blocks.values():
        if len(members) == 1:
            continue
        vertices = {v for _, p, q in members for v in (p, q)}
        if len(vertices & cuts) > 1:
            return False
    return True


def tree_like_by_pieces(m: int, edges: list[Edge]) -> bool:
    """The form of the condition in `KnownResults/Combinatorics/Graph/LeafExchange/Ends/TreeLike.lean` (`TreeLike`): for every
    cut vertex c and every connected piece K of the graph without c, either exactly one edge
    joins c to K, or K with c has no cut vertex."""
    for c in range(m):
        if connected_without(m, edges, c):
            continue
        rest = [v for v in range(m) if v != c]
        seen: set[int] = set()
        for start in rest:
            if start in seen:
                continue
            piece = {start}
            stack = [start]
            while stack:
                v = stack.pop()
                for _, p, q in edges:
                    for a, b in ((p, q), (q, p)):
                        if a == v and b != c and b not in piece:
                            piece.add(b)
                            stack.append(b)
            seen |= piece
            joining = [e for e in edges if c in (e[1], e[2]) and ({e[1], e[2]} - {c}) <= piece]
            if len(joining) == 1:
                continue
            part = sorted(piece | {c})
            where = {v: i for i, v in enumerate(part)}
            inner = [(i, where[p], where[q]) for i, p, q in edges if p in where and q in where]
            if not all(connected_without(len(part), inner, where[v]) for v in part):
                return False
    return True


def reach_without(m: int, edges: list[Edge], start: int, goal: int, gone: int) -> bool:
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for _, p, q in edges:
            for s, t in ((p, q), (q, p)):
                if s == v and t != gone and t not in seen:
                    seen.add(t)
                    stack.append(t)
    return goal in seen


def random_graph(rng: random.Random) -> tuple[int, list[Edge]]:
    while True:
        m = rng.randint(2, 7)
        count = rng.randint(m - 1, min(2 * m, 11))
        edges = []
        for i in range(count):
            p, q = rng.sample(range(m), 2)       # no loops; parallel edges allowed
            edges.append((i, p, q))
        if connected_without(m, edges, None):
            return m, edges


def check_random(count: int, seed: int) -> None:
    rng = random.Random(seed)
    solid = solid_one = cut = cut_one = exact = same = 0
    for _ in range(count):
        m, edges = random_graph(rng)
        no_cut = all(connected_without(m, edges, v) for v in range(m))
        _, groups = leaf_groups(m, edges)
        exact += (groups == 1) == tree_like(m, edges)
        same += tree_like(m, edges) == tree_like_by_pieces(m, edges)
        if no_cut:
            solid += 1
            solid_one += groups == 1
            if groups != 1:
                print(f"COUNTEREXAMPLE: {m} vertices, edges {[(p, q) for _, p, q in edges]}")
        else:
            cut += 1
            cut_one += groups == 1
    print(f"{solid} graphs with no cut vertex: one group in {solid_one}")
    print(f"{cut} graphs with a cut vertex: one group in {cut_one}")
    print(f"one group exactly when tree-like (Broersma and Li, with parallel edges): "
          f"{exact} of {count}")
    print(f"the condition said by pieces (Lean's TreeLike) agrees with the block condition: "
          f"{same} of {count}")


# --- the free group on x, y: letters 1 = x, -1 = x⁻¹, 2 = y, -2 = y⁻¹; a word is reduced ---

Word = tuple[int, ...]
A, U, V, B = range(4)
PERM = {1: {A: U, U: A, V: B, B: V}, 2: {A: A, U: V, V: U, B: B}}    # both are involutions
PERM3 = {1: {A: U, U: A, V: V}, 2: {A: A, U: V, V: U}}               # on three points only


def times(left: Word, right: Word) -> Word:
    out = list(left)
    for letter in right:
        if out and out[-1] == -letter:
            out.pop()
        else:
            out.append(letter)
    return tuple(out)


def inverse(word: Word) -> Word:
    return tuple(-letter for letter in reversed(word))


def point(word: Word, perm: dict = PERM) -> int:
    """The orbit of a word under the subgroup acting on the left: where the word sends a."""
    p = A
    for letter in word:
        p = perm[abs(letter)][p]
    return p


def near(word: Word) -> list[Word]:
    return [times(word, (letter,)) for letter in (1, -1, 2, -2)]


def in_one_piece(cells: frozenset[Word]) -> bool:
    start = next(iter(cells))
    seen = {start}
    stack = [start]
    while stack:
        for w in near(stack.pop()):
            if w in cells and w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(cells)


def check_free(perm: dict = PERM, label: str = "x = (a u)(v b), y = (u v)") -> None:
    points = len(perm[1])
    folded = [(i, p, q) for i, (p, q) in enumerate(
        (p, perm[s][p]) for s in (1, 2) for p in range(points)) if p != q]
    cuts = [v for v in range(points) if not connected_without(points, folded, v)]
    print(f"folded graph of {label}: edges {[(p, q) for _, p, q in folded]}, cut vertices "
          f"{cuts}, tree-like: {tree_like(points, folded)}, spanning trees: "
          f"{len(spanning_trees(points, folded))}")
    level = {frozenset([()])}
    for _ in range(points - 1):
        grown = set()
        for cells in level:
            used = {point(w, perm) for w in cells}
            for w in cells:
                for n in near(w):
                    if n not in cells and point(n, perm) not in used:
                        grown.add(cells | {n})
        level = grown
    domains = {cells: i for i, cells in enumerate(sorted(level, key=sorted))}
    parent = list(range(len(domains)))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for cells, i in domains.items():
        for x in cells:
            rest = cells - {x}
            for w in rest:
                for y in near(w):
                    if y in cells or point(y, perm) != point(x, perm):
                        continue
                    swapped = rest | {y}
                    if not in_one_piece(swapped):
                        continue
                    # moved back by the subgroup: the word over a becomes the empty word
                    base = next(c for c in swapped if point(c, perm) == A)
                    back = inverse(base)
                    parent[find(i)] = find(domains[frozenset(times(back, c) for c in swapped)])
    sizes: dict[int, int] = {}
    for i in range(len(domains)):
        sizes[find(i)] = sizes.get(find(i), 0) + 1
    print(f"free group, stabiliser of a point of {label}: {len(domains)} "
          f"domains hold the empty word, in {len(sizes)} group(s) of sizes {sorted(sizes.values())}")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--random", type=int, metavar="N", help="N random multigraphs")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--free", action="store_true", help="the free group example")
    args = parser.parse_args()
    if args.random:
        check_random(args.random, args.seed)
    if args.free or not args.random:
        check_free()
        check_free(PERM3, "x = (a u), y = (u v)")


if __name__ == "__main__":
    main()
