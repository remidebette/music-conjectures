# /// script
# requires-python = ">=3.10"
# ///
"""Six neighbours in a product of two or three note clocks: what all the theorems in Lean settle together.

The choices: three steps, up to sign, none its own opposite, that generate Z_m x Z_n, m dividing n,
m >= 2 (for m = 1 the group is a note clock, and SixWalks.lean settles every choice), or a product of
three note clocks in the same way. Three steps do not generate a group that needs four. Each function
below states the hypotheses of the theorems of one file of MusicConjectures/Paths, tried with every
order of the three steps. A choice is settled when one of them holds.

Computation of hypotheses, not proof. Usage:
    python scripts/alspach_groups.py 72
    python scripts/alspach_groups.py 72 3
"""
import sys
from collections import Counter
from functools import cached_property
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

from alspach_even_order import bipartite, even_lines, odd_order, one_side, sides, straight
from alspach_index_two import Place, Product


class Choice:
    """The steps s, r, t in this order, with the numbers that the theorems use."""

    def __init__(self, g: Product, mult: dict[Place, frozenset], steps: tuple[Place, ...]) -> None:
        self.g, self.mult, (self.s, self.r, self.t) = g, mult, steps
        self.order = len(mult[self.s])
        self.index = g.size // self.order

    def pair(self, p: Place, q: Place) -> int:
        """The size of the subgroup of p and q."""
        return len(self.mult[p]) * len(self.mult[q]) // len(self.mult[p] & self.mult[q])

    @cached_property
    def four(self) -> bool:
        """r, -r, t, -t are different modulo s."""
        g, r, t = self.g, self.r, self.t
        return not {g.add(r, r), g.add(t, t), g.add(r, t), g.add(r, g.times(-1, t))} & self.mult[self.s]

    @cached_property
    def outside(self) -> bool:
        return self.r not in self.mult[self.s] and self.t not in self.mult[self.s]

    @cached_property
    def sides(self) -> set:
        return sides(self.g, self.s, self.r, self.t)

    @cached_property
    def layers(self) -> tuple[int, int, int, int, bool, int, int]:
        """The layers of r and t: x of them, N places in each; x s has n classes and the order o in a layer;
        whether r and t change side and x s does not; the numbers of classes of r and of t in a layer."""
        g, size = self.g, self.pair(self.r, self.t)
        x = g.size // size
        top = g.times(x, self.s)
        o = len(g.multiples(top))
        side, stack = {g.zero: 0}, [g.zero]
        two = True
        while stack:
            p = stack.pop()
            for u in (self.r, self.t):
                q = g.add(p, u)
                if q not in side:
                    side[q] = 1 - side[p]
                    stack.append(q)
                elif side[q] == side[p]:
                    two = False
        return x, size, size // o, o, two and side[top] == 0, size // len(self.mult[self.r]), \
            size // len(self.mult[self.t])


def generator(c: Choice) -> bool:
    return c.index == 1


def index_two(c: Choice) -> bool:
    return c.index == 2 and c.pair(c.r, c.t) == c.g.size and not (
        len(c.mult[c.r]) * 2 == c.g.size == len(c.mult[c.t]) * 2)


def order_six(c: Choice) -> bool:
    """{a, b, 2 b} with b of order 6; here b = r, 2 b = t, a = s."""
    g = c.g
    double = g.times(2, c.r)
    return len(c.mult[c.r]) == 6 and c.t in (double, g.times(-1, double)) and \
        c.s not in c.mult[c.r] and c.order > 3


def layers(c: Choice) -> bool:
    x, size, n, o, flat, i, j = c.layers
    if x < 3:
        return False
    if size >= 17 and (n % 2 and n <= x or n < x and not flat):
        return True
    if (size >= 17 or 2 * x - 2 <= n) and x <= n and (
            n % 2 and n <= 2 * x - 1 and o >= 3 or n % 2 == 0 and n <= 2 * x - 2 and o >= 5 and not flat):
        return True
    return x % 2 == 1 and size >= 17 and i % 2 == j % 2 == 1 and flat and n % 2 == 0 and n <= x + 1


def cyclic_layer(c: Choice) -> bool:
    size = c.layers[1]
    g, layer = c.g, {c.g.zero}
    stack = [g.zero]
    while stack:
        p = stack.pop()
        for u in (c.r, c.t):
            if (q := g.add(p, u)) not in layer:
                layer.add(q)
                stack.append(q)
    return any(len(g.multiples(p)) == size for p in layer)


def small_layers(c: Choice) -> bool:
    """The layer of r and t is cyclic, with 5 to 16 places."""
    x, size, n, _, flat, _, _ = c.layers
    return x >= 3 and 5 <= size <= 16 and 2 <= n <= 2 * x - 1 and not (
        flat and x % 2 == 0 and n % 2 == 0) and cyclic_layer(c)


def even_layers(c: Choice) -> bool:
    """An even number of layers, where parity asks for one exchange more: 8 to 16 places, the layer cyclic, or 17
    and more (8 for two layers), two tours of s, and r and t each making one tour of it, or each two."""
    x, size, n, _, flat, i, j = c.layers
    if x % 2 or not flat or n % 2 or n == size:
        return False
    if n == 2 and i == j <= 2 and size >= (8 if x == 2 else 17):
        return True
    return x >= 4 and 8 <= size <= 16 and n <= 2 * x - 1 and cyclic_layer(c)


def wrap_even(c: Choice) -> bool:
    """An odd number of layers of 17 places or more, where parity asks for one exchange more, r and t of even index in
    the layer, and x s an even multiple of r plus an even multiple of t."""
    x, size, n, _, flat, i, j = c.layers
    if x < 3 or x % 2 == 0 or size < 17 or not flat or n % 2 or n > x + 1 or i % 2 or j % 2:
        return False
    g, top = c.g, c.g.times(x, c.s)
    twice = frozenset(g.multiples(g.times(2, c.t)))
    return any(g.add(top, p) in twice for p in g.multiples(g.times(2, c.r)))


def wrap_double(c: Choice) -> bool:
    """x layers, where parity asks for one exchange more, and an even number of tours, 2 x at most. For x odd, r and t
    of odd index in the layer, or of even index and x s an even multiple of r plus an even multiple of t. For x even,
    r and t of index 2 and x s a multiple of both."""
    x, size, n, o, flat, i, j = c.layers
    if x < 2 or not flat or n % 2 or not 4 <= n <= 2 * x or o < 3 or size < 17 and n < 2 * x:
        return False
    g, top = c.g, c.g.times(x, c.s)
    if x % 2 == 0:
        return i == j == 2 and top in c.mult[c.r] and top in c.mult[c.t]
    if i % 2 == j % 2 == 1:
        return True
    twice = frozenset(g.multiples(g.times(2, c.t)))
    return i % 2 == j % 2 == 0 and any(g.add(top, p) in twice for p in g.multiples(g.times(2, c.r)))


def index_ne(c: Choice) -> bool:
    """x layers, r and t of two different even indices in the layer, 2 x tours at most; x s an even multiple of r plus
    an even multiple of t if x is even, an odd multiple of each if x is odd."""
    x, size, n, o, _, i, j = c.layers
    if x < 2 or i % 2 or j % 2 or i == j or n > 2 * x or o < 3 or size < 17 and n < 2 * x:
        return False
    g, top = c.g, c.g.times(x, c.s)
    if x % 2:
        top = g.add(top, g.add(c.r, c.t))
    twice = frozenset(g.multiples(g.times(2, c.t)))
    return any(g.add(top, p) in twice for p in g.multiples(g.times(2, c.r)))


def two_layers(c: Choice) -> bool:
    """Two layers of 19 places or more, two tours of s, and r or t in the half of 2 s."""
    x, size, n, _, flat, _, _ = c.layers
    return x == n == 2 and size >= 19 and not flat


def pair_layers(c: Choice) -> bool:
    """The layer of r and t is not cyclic, with 8, 12, 16 or 20 places, and x s is not its own opposite."""
    x, size, _, o, _, _, _ = c.layers
    return x >= 3 and size in (8, 12, 16, 20) and o > 2 and not cyclic_layer(c)


def odd_index(c: Choice) -> bool:
    if c.index % 2 == 0 or not c.outside:
        return False
    return c.order % 2 == 1 and c.index >= 7 or any(
        side in c.sides and c.index >= least
        for side, least in (((1, 0, 0), 3), ((1, 1, 0), 5), ((1, 0, 1), 5), ((1, 1, 1), 7)))


def even(c: Choice, least: int) -> bool:
    return c.order % 2 == 0 and c.index % 2 == 0 and c.index >= least and c.four


def same_class(c: Choice) -> bool:
    g = c.g
    near = {g.add(c.r, c.t), g.add(c.r, g.times(-1, c.t))} & c.mult[c.s]
    return c.index % 2 == 0 and c.index >= 4 and bool(near)


def prime_shift(c: Choice, a: int, b: int) -> bool:
    """a r + b t is k s, with k prime to the order of s."""
    x = c.g.add(c.g.times(a, c.r), c.g.times(b, c.t))
    return x in c.mult[c.s] and gcd(c.g.multiples(c.s).index(x), c.order) == 1


def whole_same_class(c: Choice) -> bool:
    if c.index < 3 or c.order < 3:
        return False
    g, d = c.g, c.index
    return any(g.add(c.r, g.times(-e, c.t)) in c.mult[c.s] and any(prime_shift(c, d - j, e * j) for j in range(d + 1))
               for e in (1, -1))


def whole_zigzag(c: Choice) -> bool:
    """One of the two others, v, has order 2 modulo s; e is the index of the subgroup of s and v."""
    g, m = c.g, c.mult[c.s]
    if c.order < 3:
        return False
    for v, along in ((c.t, True), (c.r, False)):
        if v in m or g.times(2, v) not in m:
            continue
        e = c.index // 2
        ways = ((e, e - 2 * j) for j in range(e + 1))
        if e >= 2 and any(prime_shift(c, *(way if along else way[::-1])) for way in ways):
            return True
    return False


def shares() -> list[tuple[Place, Place, Place]]:
    """How often each of three tours takes each of three steps in three gaps, a gap giving each step to one tour."""
    perms = list(permutations(range(3)))
    out = set()
    for gaps in combinations_with_replacement(perms, 3):
        out.add(tuple(tuple(sum(gap[i] == u for gap in gaps) for u in range(3)) for i in range(3)))
    return sorted(out)


SHARES = shares()


def three_whole(c: Choice) -> bool:
    """The three steps, up to sign, are in one class modulo a cyclic subgroup of index 3, and three tours have shifts
    prime to its order."""
    g = c.g
    if g.size % 3:
        return False
    done = set()
    for h, group in c.mult.items():
        if len(group) * 3 != g.size or c.s in group or group in done:
            continue
        done.add(group)
        line = g.multiples(h)
        steps = [c.s]
        for u in (c.r, c.t):
            steps += [v for v in (u, g.times(-1, u)) if g.add(v, g.times(-1, c.s)) in line]
        if len(steps) != 3:
            continue
        height = {p: i for i, p in enumerate(line)}
        for share in SHARES:
            shifts = []
            for row in share:
                p = g.zero
                for k, u in zip(row, steps, strict=True):
                    p = g.add(p, g.times(k, u))
                shifts.append(height[p])
            if all(gcd(x, len(line)) == 1 for x in shifts):
                return True
    return False


def eight_classes(c: Choice) -> bool:
    """A cyclic subgroup of index 8, modulo which the steps are those of one of three patterns on Z_2 x Z_4."""
    g = c.g
    if g.size % 8:
        return False

    def total(*terms: tuple[int, Place]) -> Place:
        p = g.zero
        for k, u in terms:
            p = g.add(p, g.times(k, u))
        return p

    steps = [[u, g.times(-1, u)] for u in (c.s, c.r, c.t)]
    for G in {group for group in c.mult.values() if len(group) * 8 == g.size}:
        for x, y, z in permutations(steps):
            for s, r, t in product(x, y, z):
                if total((4, s)) not in G or any(u in G for u in (total((2, s)), r, t)):
                    continue
                if total((2, r)) in G and total((1, t), (-1, r), (-2, s)) in G:
                    ends = [total((2, s), (1, r), (-1, t)), total((2, t)), total((2, s), (1, r), (1, t))]
                elif total((2, t), (-2, s)) not in G:
                    continue
                elif total((1, r), (-2, s)) in G:
                    ends = [total((4, s), (2, r)), total((2, r))]
                elif total((1, r), (-1, s)) in G:
                    ends = [total((5, s), (1, r), (2, t)), total((1, r), (-1, s)), total((2, r), (-2, t))]
                else:
                    continue
                if all(c.mult.get(e) == G for e in ends):
                    return True
    return False


def many_classes(c: Choice) -> bool:
    """A cyclic subgroup of index 24, modulo which the steps are those of the pattern on Z_2 x Z_12."""
    g = c.g
    if g.size % 24:
        return False
    back = {u: g.times(-1, u) for u in (c.s, c.r, c.t)}
    for G in {group for group in c.mult.values() if len(group) * 24 == g.size}:
        for x, y, z in permutations((c.s, c.r, c.t)):
            for s, r, t in product((x, back[x]), (y, back[y]), (z, back[z])):
                line = {g.times(k, s) for k in range(12)}
                if len({g.add(p, q) for p in line for q in G}) * 2 != g.size:
                    continue
                if g.add(r, g.times(-2, s)) not in G or g.times(2, g.add(t, g.times(-1, s))) not in G:
                    continue
                if any(g.add(t, g.times(-1, p)) in G for p in line):
                    continue
                if c.mult.get(g.add(g.times(2, r), g.times(-4, t))) == G:
                    return True
    return False


def beside_odd_index(c: Choice) -> bool:
    return even(c, 8) and c.g.size // len(c.mult[c.r]) % 2 == 1


def one_zigzag(c: Choice) -> bool:
    back = c.g.times(-1, c.t)
    return even(c, 8) and any(straight(c.g, c.s, u, v) for w in (c.t, back) for u, v in ((c.r, w), (w, c.r)))


def not_bipartite(c: Choice) -> bool:
    return even(c, 8) and c.order >= 6 and not bipartite(c.g, c.s, c.r, c.t)


def even_index(c: Choice) -> bool:
    return even(c, 8) and c.order >= 4


def index_six(c: Choice) -> bool:
    return c.index == 6 and c.four


def index_four_or_more(c: Choice) -> bool:
    g = c.g
    return c.index >= 4 and not {g.add(c.r, c.r), g.add(c.t, c.t)} & c.mult[c.s]


def one_square(c: Choice) -> bool:
    return even(c, 6) and any(f(c.g, c.s, c.r, c.t, c.pair) for f in (even_lines, odd_order, one_side))


def step_odd_order(c: Choice) -> bool:
    g = c.g
    near = {g.add(c.r, c.t), g.add(c.r, g.times(-1, c.t))} & c.mult[c.s]
    if c.order % 2 == 0 or not c.outside:
        return False
    return c.index >= 7 and c.four or c.index >= 6 and bool(near)


def group_of_eight(c: Choice) -> bool:
    """s and t of order 4 with 2 s = 2 t span a group of 8, in which n r is 0 or 2 s, n even its index."""
    g, n, double = c.g, c.g.size // 8, c.g.times(2, c.s)
    return c.order == 4 and g.times(2, c.t) == double and c.pair(c.s, c.t) == 8 and n % 2 == 0 and (
        n >= 4 and g.times(n, c.r) == g.zero or g.times(n, c.r) == double)


def beside_index_two(c: Choice) -> bool:
    return c.index == 2 and c.t in c.mult[c.s]


def half(c: Choice) -> bool:
    return c.index == 2


def three_index_two(c: Choice) -> bool:
    return c.index == 2 and all(2 * len(c.mult[p]) == c.g.size for p in (c.r, c.t)) and \
        c.r not in c.mult[c.s]


def three_index_three(c: Choice) -> bool:
    return c.index == 3 and c.outside and c.t not in c.mult[c.r] and \
        all(3 * len(c.mult[p]) == c.g.size for p in (c.r, c.t))


def index_three(c: Choice) -> bool:
    return c.index == 3 and c.r not in c.mult[c.s] and c.t not in c.mult[c.s]


def index_four(c: Choice) -> bool:
    """s of index 4, 2 t a multiple of s, and 2 r or 2 r - t one too."""
    g, own = c.g, c.mult[c.s]
    double = g.add(c.r, c.r)
    return c.index == 4 and g.add(c.t, c.t) in own and (
        double in own or g.add(double, g.times(-1, c.t)) in own)


def beside_odd_step(c: Choice) -> bool:
    """r a multiple of t, and s of odd index, 3 or more and at most the index of t."""
    return c.r in c.mult[c.t] and c.index % 2 == 1 and 3 <= c.index <= c.g.size // len(c.mult[c.t])


HERE = {
    "DeanSix.lean: a step that generates": generator,
    "IndexTwoGroups.lean: a step of index 2": index_two,
    "SixLayers.lean: a, b, 2b with b of order 6": order_six,
    "AnyLayers, DoubleLayers, WrapLayers.lean: layers": layers,
    "SmallLayersGroup.lean: cyclic layers of 5 to 16 places": small_layers,
    "SmallLayersGroup.lean: layers of 8, 12, 16 or 20 places, not cyclic": pair_layers,
    "EvenColumns.lean: an odd number of layers, one exchange more, r and t of even index": wrap_even,
    "ThreeSquares.lean: layers, one exchange more, tours up to twice the layers": wrap_double,
    "SquarePairs.lean: layers, r and t of two different even indices, tours up to twice the layers": index_ne,
    "TwoLayers.lean: two layers, two tours of s, r or t in the half of 2 s": two_layers,
    "EvenLayers, SmallLayersGroup.lean: an even number of layers, one exchange more": even_layers,
    "LiftedOdd, LiftedEven, LiftedParity.lean: a step of odd index": odd_index,
    "LiftedSameClass, ...Even, ...All, LiftedIndexFour.lean: even index 4 or more, r = t or -t modulo s": same_class,
    "LiftedWhole.lean: one whole tour, r = t or -t modulo s": whole_same_class,
    "LiftedWhole.lean: one whole tour, 2t a multiple of s": whole_zigzag,
    "LiftedThree.lean: three whole tours, one class of index 3": three_whole,
    "LiftedPattern.lean: a pattern on 8 or 24 classes": lambda c: eight_classes(c) or many_classes(c),
    "LiftedOddStep.lean: even order and index, beside odd index": beside_odd_index,
    "LiftedStraight.lean: one straight zigzag": one_zigzag,
    "LiftedOddRing.lean: the classes not bipartite": not_bipartite,
    "LiftedParallel, LiftedOrderFour.lean: even order 4 or more, even index 8 or more": even_index,
    "LiftedIndexSix.lean: index 6, any order": index_six,
    "LiftedIndexFive.lean: index 4 or more, any order, neither 2r nor 2t a multiple of s": index_four_or_more,
    "LiftedSwitchGroup, LiftedOddLines, LiftedOneSide.lean: one square": one_square,
    "LiftedOddOrder.lean: a step of odd order, index 7 or more (6 if r = t or -t modulo s)": step_odd_order,
    "BesideNoteClock.lean: two steps of order 4 in a group of 8, even index": group_of_eight,
    "IndexTwoAll.lean: three steps of index 2": three_index_two,
    "IndexTwoBeside.lean: a step of index 2, another among its multiples": beside_index_two,
    "IndexTwoOutside.lean: a step of index 2, whatever the others": half,
    "IndexThree.lean: a step of index 3, neither of the others among its multiples": index_three,
    "IndexThree.lean: a step of odd index, at most that of t, and r a multiple of t": beside_odd_step,
    "IndexFour.lean: a step of index 4, twice another among its multiples": index_four,
    "ThreeOfIndexThree.lean: three steps of index 3": three_index_three,
}


def reason(cs: list[Choice]) -> str:
    """What kind of choice is left."""
    big = [c for c in cs if even(c, 8)]
    if big:
        if all({(1, 1, 0), (1, 0, 1)} <= c.sides for c in big):
            return "even order and index >= 8, four classes: three parity types"
        return "even order and index >= 8, four classes: other"
    if any(c.four and c.index >= 8 for c in cs):
        return "index >= 8, four classes, odd order or odd index"
    if any(c.four for c in cs):
        return f"four classes, index {max(c.index for c in cs if c.four)} at most"
    return "no step with four different classes modulo it"


def groups(top: int, clocks: int, first: int = 1):
    """The products of so many note clocks, each size dividing the next, up to `top` elements."""
    for m in range(max(first, 2), top + 1, first):
        if clocks == 1:
            yield (m,)
        elif m ** clocks <= top:
            yield from ((m, *rest) for rest in groups(top // m, clocks - 1, m))


def choices(top: int, clocks: int):
    for sizes in groups(top, clocks):
        g = Product(*sizes)
        steps = [p for p in g.places() if g.times(-1, p) != p and p <= g.times(-1, p)]
        mult = {p: frozenset(g.multiples(p)) for p in steps}
        spans: dict[tuple[Place, Place], frozenset] = {}
        for p, q in combinations(steps, 2):
            spans[p, q] = frozenset(g.add(x, y) for x in mult[p] for y in mult[q])
        for p, q, r in combinations(steps, 3):
            both = spans[p, q]
            if len(both) < g.size:
                x, o = r, 1
                while x not in both:
                    x, o = g.add(x, r), o + 1
                if o * len(both) < g.size:
                    continue
            yield [Choice(g, mult, steps) for steps in permutations((p, q, r))]


def main() -> None:
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 72
    clocks = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    count: Counter = Counter()
    left: Counter = Counter()
    for cs in choices(top, clocks):
        count["choices"] += 1
        here = [name for name, f in HERE.items() if any(f(c) for c in cs)]
        count.update(here)
        if len(here) == 1:
            count["only " + here[0]] += 1
        if here:
            continue
        count["left"] += 1
        left[reason(cs)] += 1
    print(f"products of {clocks} note clocks, up to {top} elements:")
    print(f"{count['choices']:7d}  choices")
    for name in HERE:
        print(f"{count[name]:7d}  {name} ({count['only ' + name]} by this alone)")
    print(f"{count['left']:7d}  left")
    for name, k in left.most_common():
        print(f"{k:7d}    {name}")


if __name__ == "__main__":
    main()
