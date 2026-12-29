# /// script
# requires-python = ">=3.10"
# ///
"""Six neighbours s, -s, r, -r, a, b, where a and b are their own opposites.

Kept as a record: MusicConjectures/Paths/SquareBundleAll.lean now settles every group with two such steps. The Lean files
FibreCorner, FibreDirect, FibreEven, FibreSquare, FibreOpposite, FibreStairs, OwnOppositeLayers, OwnPattern and OwnSheets
that this family of scripts names are in the git history only.

The edges of a and b form cycles of length 4: 0, a, a + b, b. A step t with 4 t = 0 forms the same cycles.
So, when neither a nor b is reached by s and r, the graph is that of three steps s, r, t of another group,
where 2 t takes the place of a + b (MusicConjectures/Paths/OwnOpposites.lean). When s and r, or s and -r,
differ by a, b or a + b, TwoOwnOpposites.lean settles the choice from 12 elements on. OwnOppositeLayers.lean
settles choices with three layers or more, of 17 places or more, and SmallTurnGroups.lean those with 8, 12 or 16
places. OwnPattern.lean settles those that a pattern of alspach_own_patterns.py serves. FibreOdd.lean settles every
choice in a group of 28 elements or more, four times an odd number. FibreEven.lean settles those of 24 elements or
more where s and a + b, or r and a + b, generate a subgroup of odd index, and 2 s, 2 r are not 0, a, b or a + b.
FibreStairs.lean settles those of 32 elements or more where one of s, r generates with a and b a subgroup of even index C,
and the other one a subgroup of index D <= C, with the same condition on 2 s and 2 r. FibreDirect.lean settles those of 24 elements
or more where one tour can take r on some classes modulo s - r, a and b, and s on the others. FibreCorner.lean settles
those where d = s - r generates with a and b a subgroup of index 2, l d + s + r is a or b, and two numbers are prime to
size / 8 - l; -r can take the place of r, and s and r can be exchanged.

`python scripts/alspach_involutions.py 8 72` counts the choices up to symmetry (automorphisms, the signs
and the order of s and r, the order of a and b) in all commutative groups of 8 to 72 elements, and tells
which theorems of the group with t settle those (alspach_lattices.py).

Computation of hypotheses, not proof.
"""
import json
import sys
from collections import Counter
from itertools import product
from math import gcd
from multiprocessing import Pool

from alspach_index_two import Place, Product
from alspach_lattices import BLOCKS, DATA, clocks, least, reduced, settled
from alspach_own_patterns import DATA as PATTERNS, forms, serves
from alspach_small_turns import known
from alspach_walk_patterns import DATA as WALKS


def groups(n: int, last: int = 1) -> list[tuple[int, ...]]:
    """The commutative groups of n elements, as note clocks whose sizes divide each other."""
    if n == 1:
        return [()]
    return [(d, *rest) for d in range(2, n + 1) if n % d == 0 and d % last == 0 for rest in groups(n // d, d)]


def relations(g: Product, s: Place, r: Place, a: Place, b: Place) -> tuple:
    """The (x, y, i, j) with x s + y r + i a + j b = 0, in the least form."""
    m, n = len(g.multiples(s)), len(g.multiples(r))
    at = {g.times(x, s): x for x in range(m)}
    found = []
    for y, i, j in product(range(n), (0, 1), (0, 1)):
        p = g.add(g.times(y, r), g.add(g.times(i, a), g.times(j, b)))
        if p in at:
            found.append((at[p], y, i, j))
    forms = []
    for sign, turn in product((1, -1), (0, 1)):
        some = [(x, sign * y % n, *((j, i) if turn else (i, j))) for x, y, i, j in found]
        forms += [((m, n), tuple(sorted(some))), ((n, m), tuple(sorted((sign * y % n, sign * x % m, i, j)
                                                                    for x, y, i, j in some)))]
    return min(forms)


def layered(size: int, relation: tuple) -> bool:
    """OwnOppositeLayers.lean, with s or r from layer to layer. The other step, a and b reach a subgroup."""
    (m, n), some = relation
    for turn in (0, 1):
        order, other = (n, m) if turn else (m, n)
        rows = [(y, x, i, j) if turn else (x, y, i, j) for x, y, i, j in some]
        layers = min((x for x, *_ in rows if x), default=order)
        tours, along = size // order, order // layers
        parity = other % 2 == 0 and all((y + i + j) % 2 == 0 for _, y, i, j in rows)
        if layers < 3 or size // layers < 17:
            continue
        if tours % 2 and (tours <= layers or tours < 2 * layers and along >= 3):
            return True
        if not parity and (tours < layers or tours % 2 == 0 and tours <= 2 * layers - 2 and along >= 5):
            return True
    return False


def beside_sum(size: int, relation: tuple) -> bool:
    """FibreEven.lean."""
    (m, n), some = relation
    if size < 24 or any((x, y) in ((2 % m, 0), (0, 2 % n)) for x, y, _, _ in some):
        return False
    whole = [m if any(x[1 - turn] == 0 and x[2:] == (1, 1) for x in some) else 2 * m
             for turn, m in enumerate((m, n))]
    return any(size // k % 2 for k in whole)


def index_even(size: int, relation: tuple) -> bool:
    """FibreStairs.lean, for a choice where s and r reach a or b."""
    (m, n), some = relation
    if size < 32 or any((x, y) in ((2 % m, 0), (0, 2 % n)) for x, y, _, _ in some):
        return False
    orders = [min((x[turn] for x in some if x[turn] and x[1 - turn] == 0), default=(m, n)[turn]) for turn in (0, 1)]
    few, many = sorted(size // 4 // k for k in orders)
    return many % 2 == 0


def direct(size: int, relation: tuple) -> bool:
    """FibreDirect.lean: one tour takes r on j classes modulo s - r, a and b, and s on the i others."""
    (m, n), some = relation
    reached = {(x, y): (i, j) for x, y, i, j in some}
    if size % 8 or size < 24:
        return False

    def closing(x: int, y: int) -> tuple:
        k = next(k for k in range(1, size + 1) if (k * x % m, k * y % n) in reached)
        return k, reached[k * x % m, k * y % n]

    for sign in (1, -1):
        long = closing(1, -sign)[0]
        t = size // 4 // long
        for j in range(t + 1):
            (one, end), (two, _) = closing(t - j, sign * j), closing(j, sign * (t - j))
            if one == two == long and end[0] != end[1]:
                return True
    return False


def corner(size: int, relation: tuple) -> bool:
    """FibreCorner.lean: the colours are exchanged along l steps d = s - r and the corner s, r."""
    (m, n), some = relation
    reached = {(x, y): (i, j) for x, y, i, j in some}
    long = size // 8  # the order of d modulo a and b
    if size % 16:
        return False
    for sign in (1, -1):
        if next(k for k in range(1, size + 1) if (k % m, -sign * k % n) in reached) != long:
            continue
        i, j = reached[long % m, -sign * long % n]
        for l in range(1, long - 1):
            ends = [reached.get((x % m, sign * y % n), (0, 0)) for x, y in ((1 + l, 1 - l), (1 - l, 1 + l))]
            if i == j and any(p != q for p, q in ends) and gcd(long - l, long - 1) == 1 == gcd(long - l, long + 1):
                return True
    return False


def kind(size: int, relation: tuple, sheets: list, stocks: list, walks: list, patterns: list) -> str:
    (m, n), some = relation
    if size % 8 == 4 and size >= 28:
        return "four times an odd number, settled"
    if any(i != j for _, _, i, j in some):
        differ = any(x in (1, m - 1) and y in (1, n - 1) and (i or j) for x, y, i, j in some)
        options = forms(relation) if patterns else []
        return "a or b reached by s and r, " + (
            "r = s + a, b or a + b, settled" if differ and size >= 12 else
            "layers of 17 places or more, settled" if layered(size, relation) else
            "small layers, settled" if known(size, relation) else
            "s or r of odd index with a + b, settled" if beside_sum(size, relation) else
            "an even index with a and b, the other one no larger, settled" if index_even(size, relation) else
            "one step on some classes and the other elsewhere, settled" if direct(size, relation) else
            "a diagonal and one corner, settled" if corner(size, relation) else
            "a pattern on a quotient, settled" if any(serves(p, options) for p in patterns) else "left")
    h = least(reduced([[m, 0, 0], [0, n, 0], [0, 0, 4], *([x, y, 2 * i] for x, y, i, _ in some)]))[0]
    if clocks(h)[1] == 1:
        return "same as three steps, cyclic group"
    how = settled(h, sheets, stocks, walks)
    return "same as three steps, " + {"left": "left", None: "fewer neighbours"}.get(how, "settled")


def choices(size: int) -> list[tuple]:
    """The choices in the groups of `size` elements, up to symmetry, as their relations."""
    out = []
    for sizes in groups(size):
        g, found = Product(*sizes), set()
        own = [p for p in g.places() if p != g.zero and g.times(2, p) == g.zero]
        half = [p for p in g.places() if p < g.times(-1, p)]
        for i, a in enumerate(own):
            for b in own[i + 1:]:
                square = [g.zero, a, b, g.add(a, b)]
                for j, s in enumerate(half):
                    part = {g.add(p, q) for p in square for q in g.multiples(s)}
                    for r in half[j + 1:]:
                        if len({g.add(p, q) for p in part for q in g.multiples(r)}) == size:
                            found.add(relations(g, s, r, a, b))
        out += found
    return out


def count(job: tuple) -> Counter:
    size, *data = job
    return Counter(kind(size, x, *data) for x in choices(size))


def left(size: int) -> list[tuple]:
    """The choices left where s and r reach a or b, without the patterns of
    alspach_own_patterns.py."""
    return [(size, x) for x in choices(size) if any(i != j for _, _, i, j in x[1])
            and kind(size, x, [], [], [], []).endswith("left")]


def main() -> None:
    lo, hi = map(int, sys.argv[1:3])
    data = [json.loads(p.read_text()) for p in (DATA, BLOCKS, WALKS, PATTERNS)]
    total = Counter()
    with Pool(4) as pool:
        for some in pool.imap_unordered(count, [(n, *data) for n in range(hi - hi % 4, lo - 1, -4)]):
            total += some
    print(f"groups of {lo} to {hi} elements, s, -s, r, -r, a, b: {sum(total.values())} choices up to symmetry")
    for how, n in sorted(total.items()):
        print(f"  {how}: {n}")


if __name__ == "__main__":
    main()
