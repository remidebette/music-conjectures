"""Six neighbours on a product of two note clocks that is not cyclic: what the theorems in Lean give.

Every choice of three steps a, b, c on Z_m x Z_k, m > 1 dividing k, with six different neighbours
and none its own opposite, that together reach every element (up to sign, not up to other
symmetries). For each, the first theorem of MusicConjectures/Paths/ for finite commutative groups
whose hypotheses hold, as printed there; then the shapes that none settles. Nothing here is a proof.

    python scripts/alspach_products.py 100        products of 100 elements at most
"""

import sys
from collections import Counter
from functools import cache
from itertools import combinations

from alspach_six import Group


class Product(Group):
    def __init__(self, m, k):
        super().__init__(m, k)
        self.multiples = cache(self._multiples)
        self.span2 = cache(lambda b, c: self.span(b, c))
        even = [f for f, side in ((lambda x: x // k % 2, m), (lambda x: x % k % 2, k))
                if side % 2 == 0]
        self.maps = even + ([lambda x: (x // k + x % k) % 2] if len(even) == 2 else [])

    def _multiples(self, s):
        out, x = [0], s
        while x:
            out.append(x)
            x = self.add(x, s)
        return out

    def times(self, j, x):
        u = self.multiples(x)
        return u[j % len(u)]


def lifted(g, s, r, t):
    """The theorems on tours lifted modulo s."""
    of = set(g.multiples(s))
    m = len(of)
    d = g.n // m
    if r in of or t in of:
        return None
    if d % 2:
        if m % 2 and d >= 7:
            return "s of odd order and odd index (LiftedOdd)"
        if any(f(s) and d >= 3 + 2 * f(r) + 2 * f(t) for f in g.maps):
            return "s of even order and odd index (LiftedEven, LiftedParity)"
        return None
    if d < 6:
        return None
    same = g.add(r, t) in of or g.add(r, g.neg(t)) in of
    if not same and (g.add(r, r) in of or g.add(t, t) in of):
        return None
    if m % 2 and (d >= 8 or same):
        return "s of odd order and even index (LiftedOddOrder)"
    if m % 2:
        return None
    place = {x: i for i, x in enumerate(g.multiples(s))}
    for e in range(g.n):
        u = g.multiples(e)
        first = next((j for j in range(1, d + 1) if u[j % len(u)] in of), None)
        if first != d or place[u[d % len(u)]] % 2 == 0:
            continue
        a, b = ((u.index(x) if x in u else None) for x in (r, t))
        if a is None or b is None:
            continue
        if same and a % 2 and b % 2:
            return "s of even order and even index (LiftedSameClass)"
        if not same and ((a + b) % 2 or a % 2 and d >= 8):
            return "s of even order and even index (LiftedEvenIndex)"
    return None


def layers(g, a, b, c):
    """The theorems on layers: H is what b and c reach."""
    H = g.span2(b, c)
    x = g.n // len(H)
    if x < 3 or len(H) < 17:
        return None
    s = g.times(x, a)
    order = len(g.multiples(s))
    tours = len(H) // order
    parity = stopped(g, H, b, c, s)
    if tours % 2 and tours <= x or tours < x and not parity:
        return "layers (AnyLayers)"
    odd = all(len(H) // len(g.multiples(y)) % 2 for y in (b, c))
    if x % 2 and odd and parity and tours % 2 == 0 and tours <= x + 1:
        return "layers (WrapLayers)"
    if tours >= x and (tours % 2 and tours <= 2 * x - 1 and order >= 3
                       or tours % 2 == 0 and tours <= 2 * x - 2 and order >= 5 and not parity):
        return "layers (DoubleLayers)"
    return None


def stopped(g, H, b, c, s):
    """Is there a homomorphism from H to Z_2 with b, c to 1 and s to 0? Label H from 0."""
    label, todo = {0: 0}, [0]
    while todo:
        x = todo.pop()
        for y in (b, c):
            z = g.add(x, y)
            if z not in label:
                label[z] = 1 - label[x]
                todo.append(z)
            elif label[z] == label[x]:
                return False
    return label[s] == 0


def order_six(g, a, b, c):
    for u, v in ((b, c), (c, b)):
        w = g.add(u, u)
        if len(g.multiples(u)) == 6 and v in (w, g.neg(w)):
            return "a step of order 6 and its double (SixLayers)"
    return None


def index_two(g, s, a, b):
    if g.n == 12 or 2 * len(g.multiples(s)) != g.n or len(g.span2(a, b)) != g.n:
        return None
    of = set(g.multiples(s))
    for x in (a, b):
        if x not in of and g.n // len(g.multiples(x)) % 2 == 0:
            return None
    return "index two (IndexTwo)"


def three_index_two(g, s, a, b):
    if any(2 * len(g.multiples(x)) != g.n for x in (s, a, b)) or b in g.multiples(a):
        return None
    return "three steps of index two (IndexTwoAll)"


def settled(g, t):
    ways = [(t[0], t[1], t[2]), (t[1], t[0], t[2]), (t[2], t[0], t[1])]
    for rule in (lifted, index_two, three_index_two, layers, order_six):
        for w in ways:
            if name := rule(g, *w):
                return name
    return None


def shape(g, t):
    """The step of largest index, and what stops it."""
    def key(w):
        s, r, u = w
        of = set(g.multiples(s))
        return g.n // len(of)
    s, r, u = max(((t[0], t[1], t[2]), (t[1], t[0], t[2]), (t[2], t[0], t[1])), key=key)
    of = set(g.multiples(s))
    d = g.n // len(of)
    if r in of or u in of:
        why = "another step in <s>"
    elif g.add(r, u) in of or g.add(r, g.neg(u)) in of:
        why = "r = t or -t modulo s"
    elif g.add(r, r) in of or g.add(u, u) in of:
        why = "2r or 2t in <s>"
    else:
        why = "four neighbours modulo s"
    size = str(d) if d < 7 else "7 or more, odd" if d % 2 else "8 or more, even"
    return f"index {size}; order {'odd' if len(of) % 2 else 'even'}; {why}"


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    count, left, example = Counter(), Counter(), {}
    odd = Counter()
    for m in range(2, top + 1):
        for k in range(m, top // m + 1, m):
            g = Product(m, k)
            half = [s for s in range(1, g.n) if s < g.neg(s)]
            for t in combinations(half, 3):
                if len(g.span(*t)) != g.n:
                    continue
                name = settled(g, t)
                count[name] += 1
                if name is None:
                    odd["odd" if g.n % 2 else "even"] += 1
                    key = shape(g, t)
                    left[key] += 1
                    example.setdefault(key, (f"{m} x {k}", [(x // k, x % k) for x in t]))
    total = sum(count.values())
    print(f"{total} choices, {total - count[None]} settled, {count[None]} left", dict(odd))
    for name, c in count.most_common():
        if name:
            print(f"{c:8} {name}")
    print("left, by the step of largest index:")
    for name, c in left.most_common():
        print(f"{c:8} {name}; such as {example[name]}")


if __name__ == "__main__":
    main()
