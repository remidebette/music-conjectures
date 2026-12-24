# /// script
# requires-python = ">=3.10"
# ///
"""A step of even order and even index, beside a step of odd index: the count and the parity.

The case: steps s, r, t that generate a finite commutative group; s has even order and its multiples
have even index 8 or more, those of r have odd index, and r, -r, t, -t are different modulo s.
`MusicConjectures/Paths/LiftedOddStep.lean` proves that three Hamilton cycles share out the edges.

1. Counts the choices of three steps (up to sign) that generate a product Z_m x Z_n, m dividing n,
   those in the case, and those that none of the theorems listed in `settled` covers.
2. For each choice in the case on groups with up to the given number of elements, switches random
   squares modulo s until both colours are one tour, and checks that the tour of the colour of r
   makes an odd number of steps s in all.

3. The same steps s, when no step has odd index: how many choices satisfy the conditions of
   `MusicConjectures/Paths/LiftedStraight.lean` (one straight zigzag) for some order and signs of r, t.
   Walks its two tours and checks that they meet each class once and share out the edges.

4. Those that satisfy the conditions of `MusicConjectures/Paths/LiftedOddRing.lean` (s of order 6 or
   more, the graph of the classes modulo s not bipartite), and those that neither covers. Draws the
   exchanges of that file on small grids and checks that the first bundle and the step s are each
   left as one tour.

5. Those that satisfy the conditions of `MusicConjectures/Paths/LiftedSwitchGroup.lean` or
   `MusicConjectures/Paths/LiftedOddLines.lean` (a homomorphism to Z_2 sends the three steps to 1) or of `MusicConjectures/Paths/LiftedOneSide.lean` (one sends s to 1
   and r, t to 0), and what is left. Three parity types: s, r and t are three different elements, none 0,
   of the group modulo its doubles.

Computation, not proof. Usage:
    python scripts/alspach_even_order.py 72
"""
import random
import sys
from collections import Counter
from itertools import combinations

from alspach_index_two import Place, Product


def settled(g: Product, index: dict[Place, int], span, tr: tuple[Place, ...]) -> bool:
    """One step alone generates; a step of index 2 and two others that generate, not both of index 2;
    or a step of odd order and odd index 7 or more, the others four elements modulo it."""
    for i, s in enumerate(tr):
        r, t = (x for j, x in enumerate(tr) if j != i)
        if index[s] == 1:
            return True
        if index[s] == 2 and span(r, t) == g.size and max(index[r], index[t]) != 2:
            return True
        if (g.size // index[s]) % 2 and index[s] % 2 and index[s] >= 7 and four(g, s, r, t):
            return True
    return False


def four(g: Product, s: Place, r: Place, t: Place) -> bool:
    inside = set(g.multiples(s))
    neg = g.times(-1, t)
    return not {g.add(r, r), g.add(t, t), g.add(r, t), g.add(r, neg)} & inside


def odd_shift(g: Product, s: Place, r: Place, t: Place, rng: random.Random) -> bool | None:
    """The parity of the shift of the colour of r, for some switches; None if none were found."""
    mult = g.multiples(s)
    level = {x: k for k, x in enumerate(mult)}
    rep = {}
    for x in ((i, j) for i in range(g.m) for j in range(g.n)):
        if x not in rep:
            rep.update({g.add(x, y): x for y in mult})
    classes = sorted(set(rep.values()))
    move = lambda x, u: rep[g.add(x, u)]
    back_r, back_t = g.times(-1, r), g.times(-1, t)
    for _ in range(4000):
        corners: set[Place] = set()
        order = classes[:]
        rng.shuffle(order)
        for x in order[:rng.randrange(1, len(order) + 1)]:
            # no two switched squares share an edge
            if not {move(x, r), move(x, back_r), move(x, t), move(x, back_t)} & corners:
                corners.add(x)
        # the colour of r has the edge x, x + r unless one of the two squares on it is switched
        along = lambda x: (x in corners) == (move(x, back_t) in corners)
        across = lambda x: (x in corners) != (move(x, back_r) in corners)
        good, shift = True, 0
        for colour in (0, 1):
            x, came, n, total = classes[0], None, 0, (0, 0)
            while True:
                for u, back, has in ((r, back_r, along(x)), (back_r, r, along(move(x, back_r))),
                                     (t, back_t, across(x)), (back_t, t, across(move(x, back_t)))):
                    if has != bool(colour) and u != came:
                        break
                x, came, n, total = move(x, u), back, n + 1, g.add(total, u)
                if x == classes[0]:
                    break
                if n > len(classes):
                    raise AssertionError("not a cycle")
            good = good and n == len(classes)
            if colour == 0:
                shift = level.get(total, 0)
        if good:
            return shift % 2 == 1
    return None


def possible(g: Product, s: Place, r: Place, t: Place) -> bool:
    """No homomorphism to Z_2 sends s to 1 and r, t to the same value (it makes every shift even)."""
    homs = [(a, b) for a in range(2) for b in range(2) if a * g.m % 2 == 0 and b * g.n % 2 == 0]
    value = lambda h, p: (h[0] * p[0] + h[1] * p[1]) % 2
    return not any(value(h, s) and value(h, r) == value(h, t) for h in homs)


def bipartite(g: Product, s: Place, r: Place, t: Place) -> bool:
    """Some homomorphism to Z_2 sends s to 0 and r, t to 1."""
    homs = [(a, b) for a in range(2) for b in range(2) if a * g.m % 2 == 0 and b * g.n % 2 == 0]
    value = lambda h, p: (h[0] * p[0] + h[1] * p[1]) % 2
    return any(not value(h, s) and value(h, r) and value(h, t) for h in homs)


def sides(g: Product, *steps: Place) -> set:
    """The values on the steps of the homomorphisms to Z_2."""
    homs = [(a, b) for a in range(2) for b in range(2) if a * g.m % 2 == 0 and b * g.n % 2 == 0]
    return {tuple((a * x + b * y) % 2 for x, y in steps) for a, b in homs}


def even_lines(g: Product, s: Place, r: Place, t: Place, pair) -> bool:
    """`isHamiltonDecomposableInto_of_even_lines` or `..._of_odd_lines`, but the four different classes."""
    if (1, 1, 1) not in sides(g, s, r, t):
        return False
    a, b, order = g.size // pair(s, r), g.size // pair(s, t), len(g.multiples(s))
    return a % 2 == b % 2 == 1 or any(
        j % 2 == 1 and j <= i and g.size // i // order % 2 == 0 for i, j in ((a, b), (b, a)))


def odd_order(g: Product, s: Place, r: Place, t: Place, pair) -> bool:
    """The conditions of `isHamiltonDecomposableInto_of_odd_order`, but the four different classes."""
    a, b, order = g.size // pair(s, r), g.size // pair(s, t), len(g.multiples(s))
    return (1, 1, 1) in sides(g, s, r, t) and any(
        j % 2 == 1 and j <= i and o % 2 == 1 and (j < o or o == 3 and i >= 6)
        for i, j, o in ((a, b, g.size // a // order), (b, a, g.size // b // order)))


def one_side(g: Product, s: Place, r: Place, t: Place, pair) -> bool:
    """The conditions of `isHamiltonDecomposableInto_of_one_side`, but the four different classes."""
    a, b = g.size // pair(s, r), g.size // pair(s, t)
    return (1, 0, 0) in sides(g, s, r, t) and any(
        j % 2 == 1 and j <= i and i >= 2 for i, j in ((a, b), (b, a)))


def heights(a: int, g: int) -> int:
    """`heights` of `MusicConjectures/Paths/OddRingRows.lean`."""
    return (0, 2, 1, 3)[g - a] if a <= g < a + 4 else 1 - g % 2


def parts(nodes: list[Place], edges: list[tuple[Place, Place]]) -> int:
    root = {x: x for x in nodes}

    def find(x: Place) -> Place:
        while root[x] != x:
            root[x] = root[root[x]]
            x = root[x]
        return x

    for x, y in edges:
        root[find(x)] = find(y)
    return sum(find(x) == x for x in nodes)


def ring_grids() -> int:
    """The exchanges of `LiftedOddRing.lean` on grids of d columns and m heights: the first bundle
    comes back c higher; the last edge of the second goes from the column 0 to the column x, b
    higher."""
    done = 0
    for m, d in ((6, 6), (6, 8), (8, 10)):
        nodes = [(g, y) for g in range(d) for y in range(m)]
        for x in range(2, d - 1, 2):
            for b in range(m):
                a = x - 1 if b % 2 == 0 else x - 3
                if a < 1 or a + 5 > d:  # then the first tour is read in the other direction
                    a = d - x - 1 if b % 2 == 0 else d - x - 3
                    assert a >= 1 and a + 5 <= d
                    continue
                singles = [(g, heights(a, g)) for g in range(1, d - 1)]
                first = [(0, y) for y in range(1, m, 2)] + [(d - 1, y) for y in range(0, m, 2)]
                first += singles + [(g + 1, y) for g, y in singles]
                second = [(0, y) for y in range(0, m, 2)]
                second += [(x, y) for y in range(m) if (y - b) % 2]
                assert len(set(first + second)) == len(first) + len(second)
                given = {(g, z) for g, y in singles for z in (y, y + 1)}
                up = lambda v: (v, (v[0], (v[1] + 1) % m))
                across = lambda v: (v, (v[0] + 1, v[1]))
                bundle = [across(v) for v in nodes if v[0] < d - 1 and v not in given]
                assert parts(nodes, bundle + [up(v) for v in first]) == 1
                for c in range(0, m, 2):
                    rest = [up(v) for v in nodes if v not in first and v not in second]
                    rest += [across(v) for v in given]
                    rest += [((d - 1, y), (0, (y + c) % m)) for y in range(m)]
                    rest += [((0, y), (x, (y + b) % m)) for y in range(m)]
                    assert parts(nodes, rest) == 1
                    done += 1
    return done


def straight(g: Product, s: Place, r: Place, t: Place) -> bool:
    """The conditions of `isHamiltonDecomposableInto_of_straight`; checks the two tours if they hold."""
    mult = g.multiples(s)
    level = {x: i for i, x in enumerate(mult)}
    d = g.size // len(mult)

    def spanned(u: Place) -> set[Place]:
        return {g.add(x, y) for x in mult for y in g.multiples(u)}

    diag = g.add(r, t)
    part = spanned(diag)
    k = g.size // len(part)
    back = g.times(-1, diag)
    if any(spanned(g.add(g.times(k, u), back)) != part for u in (r, t)):
        return False
    shift = g.add(g.times(d, r), g.times(-(d // k), diag))
    if level[shift] % 2 == 0:
        return False
    rep = {}
    for x in ((i, j) for i in range(g.m) for j in range(g.n)):
        if x not in rep:
            rep.update({g.add(x, y): x for y in mult})
    edges: list[tuple[Place, str]] = []
    for u, v, start, name, other in ((r, t, r, "r", "t"), (t, r, (0, 0), "t", "r")):
        x, seen = start, []
        for i in range(d):
            seen.append(rep[x])
            if (i + 1) % k:
                edges.append((rep[x], name))
                x = g.add(x, u)
            else:
                x = g.add(x, g.times(-1, v))
                edges.append((rep[x], other))
        assert len(set(seen)) == d and rep[x] == rep[start]
    assert len(set(edges)) == 2 * d
    return True


def main() -> None:
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    print(f"{ring_grids()} grids with the exchanges of LiftedOddRing.lean checked")
    count: Counter[str] = Counter()
    rng = random.Random(1)
    for m in range(2, top + 1):
        for n in range(m, top // m + 1, m):
            g = Product(m, n)
            steps = [p for p in ((x, y) for x in range(m) for y in range(n))
                     if g.times(-1, p) != p and p <= g.times(-1, p)]
            mult = {p: set(g.multiples(p)) for p in steps}
            index = {p: g.size // len(mult[p]) for p in steps}
            pair = {(p, q): len(mult[p]) * len(mult[q]) // len(mult[p] & mult[q])
                    for p, q in combinations(steps, 2)}
            span = lambda p, q: pair[min(p, q), max(p, q)]
            for tr in combinations(steps, 3):
                p, q, r = tr
                if pair[p, q] < g.size:
                    both = {g.add(x, y) for x in mult[p] for y in mult[q]}
                    x, order = r, 1
                    while x not in both:
                        x, order = g.add(x, r), order + 1
                    if order * len(both) < g.size:
                        continue
                count["choices"] += 1
                case = [(s, r, t) for i, s in enumerate(tr) for r, t in
                        (tuple(tr[:i] + tr[i + 1:]), tuple(tr[:i] + tr[i + 1:])[::-1])
                        if len(mult[s]) % 2 == 0 and index[s] % 2 == 0 and index[s] >= 8
                        and index[r] % 2 and four(g, s, r, t)]
                even = [(s, r, t) for i, s in enumerate(tr) for r, t in (tuple(tr[:i] + tr[i + 1:]),)
                        if len(mult[s]) % 2 == 0 and index[s] % 2 == 0 and index[s] >= 8
                        and index[r] % 2 == 0 and index[t] % 2 == 0 and four(g, s, r, t)]
                if even and not case and not settled(g, index, span, tr):
                    count["no step of odd index, not settled by the theorems listed"] += 1
                    free = any(possible(g, *x) for x in even)
                    count["no step of odd index, an odd shift not excluded"] += free
                    zigzag = any(straight(g, s, u, v) for s, r, t in even
                                 for w in (t, g.times(-1, t)) for u, v in ((r, w), (w, r)))
                    assert free or not zigzag
                    ring = any(len(mult[s]) >= 6 and not bipartite(g, s, r, t) for s, r, t in even)
                    count["no step of odd index, by one straight zigzag"] += zigzag
                    count["no step of odd index, the classes not bipartite"] += ring
                    lines = any(even_lines(g, *x, span) or odd_order(g, *x, span) for x in even)
                    count["no step of odd index, three steps that change side"] += lines
                    one = any(one_side(g, *x, span) for x in even)
                    count["no step of odd index, only s changes side"] += one
                    if not (zigzag or ring or lines or one):
                        three = all({(1, 1, 0), (1, 0, 1)} <= sides(g, *x) for x in even)
                        count["no step of odd index, left: three parity types"] += three
                        count["no step of odd index, left"] += 1
                        four_high = any(not bipartite(g, *x) for x in even)
                        why = "s of order 4 only" if four_high else "the classes always bipartite"
                        count[f"no step of odd index, left: {why}"] += 1
                if not case:
                    continue
                count["in the case"] += 1
                if settled(g, index, span, tr):
                    continue
                count["in the case, not settled by the theorems listed"] += 1
                found = odd_shift(g, *case[0], rng)
                parity = "not found" if found is None else "odd" if found else "even"
                count[f"shift of the colour of r: {parity}"] += 1
    print(f"products of two note clocks, up to {top} elements:")
    for k, v in sorted(count.items()):
        print(f"{v:7d}  {k}")
    assert not any(k.endswith("even") for k in count)


if __name__ == "__main__":
    main()
