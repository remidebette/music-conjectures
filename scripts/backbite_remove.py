"""Cross-check of backbite_remove.cpp, sharing no code with it (blocks kept whole, up to 8 joints).

For each order of the blocks that is won without a crossing: is there a block to delete so that the smaller
order, with one joint fewer and by its own rules, is won by paths and loops that all use exactly one of the new
joint and the new loop edge? (notes/problems/arxiv-2610.05068.md, "Removing one stretch")

    python scripts/backbite_remove.py J
"""

import sys
from itertools import permutations, product
from multiprocessing import Pool

# A side is (block, 0) for its first vertex and (block, 1) for its last one; an edge is a set of two sides.


def edges(names, loop):
    """The joints of the path through `names`, and the edges of the loop, a list of (block, side entered)."""
    joints = [frozenset(((a, 1), (b, 0))) for a, b in zip(names, names[1:])]
    around = [frozenset(((b, 1 - s), (c, r))) for (b, s), (c, r) in zip(loop, loop[1:] + loop[:1])]
    return joints, set(around)


def solve(names, loop, joints_now, new=None):
    """Is the path linked to one with fewer joints? With `new`, use only paths and loops that hold exactly one
    of these two edges."""
    path, around = edges(names, loop)
    near = {}
    for e in set(path) | around:
        a, b = tuple(e)
        near.setdefault(a, []).append((b, e))
        near.setdefault(b, []).append((a, e))
    paths, loops = set(), set()

    def walk(first, side, used, es):
        used = used | {side[0]}
        out = (side[0], 1 - side[1])
        if len(used) == len(names):
            paths.add(frozenset(es))
            loops.update(frozenset(es) | {e} for w, e in near.get(out, []) if w == first and e not in es)
            return
        for w, e in near.get(out, []):
            if w[0] not in used:
                walk(first, w, used, es + [e])

    for b in names:
        for s in (0, 1):
            walk((b, s), (b, s), frozenset(), [])
    if new:
        paths = {p for p in paths if (new[0] in p) != (new[1] in p)}
        loops = {c for c in loops if (new[0] in c) != (new[1] in c)}

    def won(p):
        return sum(e not in around for e in p) < joints_now

    start = frozenset(path)
    if won(start):
        return True
    queue, seen, used_loops = [start], {start}, set()
    for x in queue:
        reached = [p for p in paths if len(x - p) <= joints_now - 2]
        for c in loops - used_loops:
            if len(x - c) <= joints_now - 1:
                used_loops.add(c)
                reached += [p for p in paths if len(p - c) <= joints_now - 1]
        for p in reached:
            if p not in seen:
                if won(p):
                    return True
                seen.add(p)
                queue.append(p)
    return False


def can_go(loop, j, i):
    names = [b for b in range(j + 1) if b != i]
    t = [b for b, _ in loop].index(i)
    (b, s), after = loop[t - 1], loop[(t + 1) % (j + 1)]
    new_joint = frozenset(((i - 1, 1), (i + 1, 0)))
    new_edge = frozenset(((b, 1 - s), after))
    rest = [x for x in loop if x[0] != i]
    return new_joint != new_edge and solve(names, rest, j - 1, (new_joint, new_edge))


def count(job):
    j, arrangement = job
    orders = lost = go = 0
    for sides in product((0, 1), repeat=j):
        loop = [(0, 0), *zip(arrangement, sides)]
        path, around = edges(range(j + 1), loop)
        if around & set(path):
            continue
        orders += 1
        if not solve(list(range(j + 1)), loop, j):
            lost += 1
        elif any(can_go(loop, j, i) for i in range(1, j)):
            go += 1
    return orders, lost, go


if __name__ == "__main__":
    j = int(sys.argv[1])
    with Pool() as pool:
        jobs = [(j, p) for p in permutations(range(1, j + 1))]
        orders, lost, go = map(sum, zip(*pool.imap_unordered(count, jobs, chunksize=8)))
    print(f"{j} joints, whole blocks: {orders} orders, {lost} not won, a block can go in {go}, in none of the others: {orders - lost - go}")
