"""Patterns for MusicConjectures/Paths/BackbiteFamilies.lean (checked there by the kernel).

Reads the full graphs in graph6, one per line (`backbite_chain`, the lines after the first), merges their twins,
finds which vertices of the result can be replaced by any number of twins with the crossing property kept,
and writes a `Pattern` for each: the table of neighbours, the vertices that stay single, and Hamiltonian
cycles such that each has at most seven edges out of the one before and every cycle at most seven out of one.
Nothing here is trusted.

    ./backbite_chain < graphs.g6 | tail -n +2 | python scripts/backbite_patterns.py NAME
"""
import itertools
import sys


def g6(s):
    n = ord(s[0]) - 63
    bits = "".join(format(ord(c) - 63, "06b") for c in s[1:])
    a, k = [set() for _ in range(n)], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k] == "1":
                a[i].add(j)
                a[j].add(i)
            k += 1
    return a


def merge(a):
    """The graph with its twins merged, and the size of each group."""
    groups = []
    for v in range(len(a)):
        for g in groups:
            if v in a[g[0]] and a[v] - {g[0]} == a[g[0]] - {v}:
                g.append(v)
                break
        else:
            groups.append([v])
    r = range(len(groups))
    return [{j for j in r if j != i and groups[j][0] in a[groups[i][0]]} for i in r], [len(g) for g in groups]


def words_cross(h, many):
    """Every word with the letters outside `many` at most once, consecutive letters joined, has a crossing."""
    n = len(h)

    def near(x, y):
        return x == y or y in h[x]

    for s, t in itertools.product(range(n), repeat=2):
        if s == t and s not in many:
            continue
        seen, todo = {(s, 1 << s)}, [(s, 1 << s)]
        while todo:
            x, cov = todo.pop()
            for y in h[x]:
                if (cov >> y & 1 and y not in many) or (near(s, y) and near(t, x)):
                    continue
                new = (y, cov | 1 << y)
                if y == t and new[1] == (1 << n) - 1:
                    return False
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    return True


def cycles(a):
    n, out = len(a), {}

    def go(path):
        if len(path) == n:
            if path[0] in a[path[-1]]:
                out.setdefault(frozenset(frozenset((path[i - 1], path[i])) for i in range(n)), tuple(path))
            return
        for w in sorted(a[path[-1]]):
            if w not in path:
                go(path + [w])

    go([0])
    return out


def centres(a):
    """A walk of cycles, seven edges apart at most, near all the others."""
    cyc = cycles(a)
    keys = list(cyc)
    if not keys:
        return None
    best = None
    for start in keys[:: max(1, len(keys) // 60)]:
        far = [d for d in keys if len(d - start) > 7]
        if best is None or len(far) < len(best[1]):
            best = [start], far
        if not far:
            break
    walk, far = best
    while far:
        # the next cycle, near the last one, that is near most of those left
        step = [d for d in keys if len(d - walk[-1]) <= 7 and d not in walk]
        nxt = min(step, key=lambda c: sum(len(d - c) > 7 for d in far))
        walk.append(nxt)
        far = [d for d in far if len(d - nxt) > 7]
        if len(walk) > 12:
            return None
    return [cyc[c] for c in walk]


def pattern(s):
    a = g6(s)
    h, size = merge(a)
    need = {i for i, z in enumerate(size) if z > 1}
    if not words_cross(h, need) or any(j in h[i] for i in need for j in need):
        h, need = a, set()
    n = len(h)
    for k in range(n, len(need) - 1, -1):
        found = [set(c) for c in itertools.combinations(range(n), k)
                 if need <= set(c) and not any(j in h[i] for i in c for j in c) and words_cross(h, set(c))]
        if found:
            many = found[0]
            break
    return h, many, centres(h)


if __name__ == "__main__":
    rows = {}
    for line in sys.stdin:
        s = line.split()[0]
        h, many, cen = pattern(s)
        assert cen, s
        n = len(h)
        near = [sum(1 << j for j in h[i] | {i}) for i in range(n)]
        rows.setdefault(n, []).append((s, near, sum(1 << i for i in range(n) if i not in many), cen, len(many)))
    for n, ps in sorted(rows.items()):
        print(f"def {sys.argv[1]}{n} : List (Pattern {n}) := [")
        print(",\n".join(f"  -- `{s}`{', ' + str(m) + ' can grow' if m else ''}\n  ⟨{near}, {single}, {[list(c) for c in cen]}⟩"
                         for s, near, single, cen, m in ps) + "]\n")
