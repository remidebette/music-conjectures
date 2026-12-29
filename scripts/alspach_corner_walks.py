# /// script
# requires-python = ">=3.10"
# ///
"""Two steps equal to their own opposite, 4 n elements: starts made by exchanging the colours along one closed walk.

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

K is 0, a, b, a + b. On the quotient by K the edges of s have one colour and those of r the other one. A closed walk
that takes a step +-s, then a step +-r, and so on, has its edges in the two colours in turn. The two colours are
exchanged along it, and each place keeps two edges of each colour. The walks tried are made of runs: a run repeats
one pair (+-s, +-r).

`python scripts/alspach_corner_walks.py --count 60`: r = q s, both of order n = 2 m up to 60 modulo K, and s - r of
order m, m even. The walk is a run of l pairs (s, -r) and one pair (s, r). It checks that the first colour then has
gcd(l - 1, m - 1) cycles, and the second one gcd(l + 1, m + 1) - 1, or 1 when that gcd is 1. FibreCorner.lean proves
that both are one cycle when the two gcds are 1.

`python scripts/alspach_corner_walks.py --longer 200`: every quotient of 2 m classes, m even up to 200, where d = s - r
has order m and l d + s + r = 0, l even. When FibreCorner.lean does not serve, neither as it is nor with s and r
exchanged, the walk is t pairs (s, -r), one pair (s, r), then pairs (-s, r) until it closes. It gives the least t that
leaves one cycle in each colour, and counts them.

`python scripts/alspach_corner_walks.py 128 160`: for the choices that `alspach_involutions.py` leaves
(patterns set aside), the walks of the fewest runs that give two Hamilton cycles, with

- `shift`: one of them closes at a or b, which is enough (isHamiltonDecomposableInto_of_odd_shift), or
- `square`: a square of alternating colours as FibreSquare.lean or FibreOpposite.lean ask.

`python scripts/alspach_corner_walks.py --patterns 128 160`: for those that no pattern serves yet, when a walk gives
`shift`, switches along the fibres (alspach_fibre_left.py) give three tours of the whole group. They are added to
scripts/alspach_own_patterns.json as a pattern whose quotient is the group itself, and
`alspach_own_patterns.py --lean` writes them for Lean.

Computation, not proof. Lean checks the patterns.
"""
import json
import random
import sys
from collections import Counter
from math import gcd
from multiprocessing import Pool

from alspach_fibre_left import Quotient, attempt
from alspach_fibre_stairs import tour
from alspach_involutions import left
from alspach_own_patterns import DATA, MOVES, add, forms, hermite, least, places, serves

PAIRS = [(1, 1), (1, -1), (-1, 1), (-1, -1)]


def odd(part: int) -> int:
    """1 for the parts a and b of K, 0 for 0 and a + b."""
    return (part & 1) ^ (part >> 1)


def cycles(n: int, go: list, colour: dict) -> list[int]:
    """The number of cycles of each colour. go[g][v]: the place after the step g from v, and the part of K."""
    count = []
    for c in (0, 1):
        near = [[] for _ in range(n)]
        for (v, g), x in colour.items():
            if x == c:
                w = go[g][v][0]
                near[v].append(w)
                near[w].append(v)
        seen, some = set(), 0
        for z in range(n):
            if z not in seen:
                some, stack = some + 1, [z]
                while stack:
                    y = stack.pop()
                    if y not in seen:
                        seen.add(y)
                        stack += near[y]
        count.append(some)
    return count


def use(n: int, go: list, colour: dict) -> str:
    """What two Hamilton cycles of the quotient give."""
    tours = [tour(n, {(v, g): (v, *go[g][v]) for (v, g), c in colour.items() if c == x}) for x in (0, 1)]
    if tours[0][2] or tours[1][2]:
        return "shift"
    for z in range(n):
        for g in (0, 1):
            (far, up), (side, along) = go[1 - g][z], go[g][z]
            x = colour[z, g]
            if x == colour[far, g] != colour[z, 1 - g] == colour[side, 1 - g]:
                (gained, way, _), (other, _, _) = tours[x], tours[1 - x]
                if (way[z, g] == way[far, g]) == (gained[z] == gained[far] ^ up) and other[z] != other[side] ^ along:
                    return "square"
    return "none"


def walks(n: int, go: list, runs: int):
    """The closed walks from the place 0 with this number of runs: the edges, and the runs."""
    back = [{w: v for v, (w, _) in enumerate(step)} for step in go]

    def longer(v: int, edges: frozenset, some: tuple):
        for pair in PAIRS:
            if some and some[-1][0] == pair:
                continue
            w, taken, length = v, set(edges), 0
            while True:
                for g in (0, 1):
                    start, w = (w, go[g][w][0]) if pair[g] > 0 else (back[g][w],) * 2
                    if (start, g) in taken:
                        break
                    taken.add((start, g))
                else:
                    length += 1
                    now = (*some, (pair, length))
                    if len(now) == runs and w == 0:
                        yield taken, now
                    if len(now) < runs:
                        yield from longer(w, frozenset(taken), now)
                    continue
                break

    return longer(0, frozenset(), ())


def exchanged(n: int, taken: set) -> dict:
    return {(v, g): g ^ ((v, g) in taken) for v in range(n) for g in (0, 1)}


def steps(q: Quotient) -> tuple[list, list]:
    """For each step, the place after it and the part of K gained; and the same with `odd` of the part."""
    name = {v: i for i, v in enumerate(q.base)}
    to = [[(name[w], p) for w, p in (q.step(v, *g) for v in q.base)] for g in ((1, 0), (0, 1))]
    return to, [[(w, odd(p)) for w, p in step] for step in to]


def starts(choice: tuple) -> tuple:
    size, relation = choice
    q = Quotient(relation)
    n, (_, go) = len(q.base), steps(q)
    for runs in (1, 2, 3):
        found: dict = {}
        for taken, some in walks(n, go, runs):
            colour = exchanged(n, taken)
            if cycles(n, go, colour) == [1, 1]:
                found.setdefault(use(n, go, colour), []).append(some)
        found.pop("none", None)
        if found:
            return size, relation, found
    return size, relation, {}


def pattern(relation: tuple, rng: random.Random) -> dict | None:
    """Three tours of the group, from a walk that gives `shift`, in the form of alspach_own_patterns.py."""
    q = Quotient(relation)
    n, (to, go) = len(q.base), steps(q)
    tries = (attempt(to, colour, False, rng) for runs in (1, 2, 3) for taken, _ in walks(n, go, runs)
             if cycles(n, go, colour := exchanged(n, taken)) == [1, 1] and use(n, go, colour) == "shift"
             for _ in range(200))
    if not (found := next(filter(None, tries), None)):
        return None
    (m, k), some = relation
    group = hermite([(m, 0, 0, 0), (0, k, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), *some])
    spots = places(group)
    near: list = [{p: [] for p in spots} for _ in range(3)]
    for edge, c in found.items():
        v, w = (least(group, (*q.base[x // 4], x % 4 & 1, x % 4 >> 1)) for x in edge)
        near[c][v].append(w)
        near[c][w].append(v)
    following, sums = [], []
    for c in range(3):
        v, last, line, total = spots[0], None, {}, (0, 0, 0, 0)
        while v not in line:
            w = next(w for w in near[c][v] if w != last)
            line[v] = next(j for j, move in enumerate(MOVES) if add(group, v, move) == w)
            total = tuple(x + y for x, y in zip(total, MOVES[line[v]]))
            v, last = w, v
        assert len(line) == len(spots) and v == spots[0]
        following.append([line[p] for p in spots])
        sums.append(total)
    return {"m": group, "next": following, "v": sums}


def write_patterns(rest: list) -> None:
    found, rng = json.loads(DATA.read_text()), random.Random(5)
    for size, relation in rest:
        options = forms(relation)
        if any(serves(p, options) for p in found):
            continue
        if new := pattern(relation, rng):
            assert serves(new, options)
            found.append(new)
            DATA.write_text(json.dumps(found))
        print(size, relation[0], "added" if new else "none found")


def count(most: int) -> None:
    seen: Counter = Counter()
    for m in range(6, most // 2 + 1, 2):
        n = 2 * m
        for q in range(3, n - 1, 2):
            if gcd(q, n) > 1 or gcd(q - 1, n) > 2:
                continue
            l = next(l for l in range(m) if (l * (1 - q) + 1 + q) % n == 0)
            go = [[((v + t) % n, 0) for v in range(n)] for t in (1, q)]
            taken = {(k * (1 - q) % n, 0) for k in range(l + 1)} | {(k * (1 - q) % n, 1) for k in range(1, l + 1)} \
                | {(-q % n, 1)}
            ends = [gcd(l - 1, m - 1), max(1, gcd(l + 1, m + 1) - 1)]
            assert cycles(n, go, exchanged(n, taken)) == ends, (n, q)
            seen["one cycle in each colour" if ends == [1, 1] else "more cycles"] += 1
    print(dict(seen))


def longer(most: int) -> None:
    lengths: Counter = Counter()
    for m in range(8, most + 1, 2):
        for l in range(2, m - 1, 2):
            if any(gcd(m - k, m - 1) == 1 == gcd(m - k, m + 1) for k in (l, m - l)):
                continue

            def ends(k: int, t: int) -> list[int]:
                """The place j is j d, and m + j is j d + s. k: l, or m - l when s and r are exchanged."""
                go = [[(m + j, 0) for j in range(m)] + [((j + 1 - k) % m, 0) for j in range(m)],
                      [(m + (j - 1) % m, 0) for j in range(m)] + [((j - k) % m, 0) for j in range(m)]]
                down = {m + (j + k - 1) % m for j in range(1, (t - k) % m + 1)}
                taken = {(j, 0) for j in range(t + 1)} | {(j, 1) for j in range(1, t + 1)} | {(m + t, 1)}
                return cycles(2 * m, go, exchanged(2 * m, taken ^ {(v, g) for v in down for g in (0, 1)}))

            lengths[next((t for t in range(1, m) if any(ends(k, t) == [1, 1] for k in (l, m - l))), None)] += 1
    print("least t: how many quotients", dict(sorted(lengths.items(), key=str)))


def main() -> None:
    if sys.argv[1] == "--longer":
        longer(int(sys.argv[2]))
        return
    if sys.argv[1] == "--count":
        count(int(sys.argv[2]))
        return
    lo, hi = map(int, sys.argv[-2:])
    with Pool(8) as pool:
        rest = [x for some in pool.imap(left, range(lo, hi + 1, 4)) for x in some]
        if sys.argv[1] == "--patterns":
            write_patterns(rest)
            return
        for size, relation, found in pool.imap(starts, rest):
            print(size, relation[0], {way: (len(some), some[0]) for way, some in found.items()} or "none found")


if __name__ == "__main__":
    main()
