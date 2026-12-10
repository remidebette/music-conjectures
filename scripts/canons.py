# /// script
# requires-python = ">=3.11"
# ///
"""Rhythmic tiling canons on a pulse cycle of n pulses: Vuza canons, good cycles, Hajós orders.

A canon is a rhythm A and entries B with A + B = Z/n, every pulse played once. A set is periodic
when a nonzero transposition keeps it; a Vuza canon has neither A nor B periodic; a pulse cycle is good
when it has no Vuza canon (`IsGoodClock` in Lean). Lean: `KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`; notes:
`notes/known/tiling-canons.md`.

* `--check` verifies the two Vuza canons of Z/72 printed by E. Amiot, *Music Through Fourier
  Space* (Springer 2016, doi:10.1007/978-3-319-45581-5), p. 70, and the rhythm of p. 67.
* `--orders N` lists the orders up to N that are not Hajós orders (n = p^a, p^a q, p^2 q^2,
  p^2 q r or p q r s for distinct primes: Amiot 2016, Thm 3.30 pp. 68-69; A. D. Sands, Acta
  Math. Acad. Sci. Hungar. 8 (1957), Thm 2 p. 69 and Thms 3-5 pp. 74-78; D. T. Vuza, Perspectives
  of New Music 29(2) (1991), Thm 2.2 p. 33). The list starts 72, 108, 120.
* `--search N` searches every pulse cycle from 2 to N for Vuza canons by brute force (all tilings
  with 0 in both sets), as a check on small pulse cycles only (N up to about 24).
* `--jedrzejewski` builds Jedrzejewski's Vuza canons (Amiot 2016 p. 69; the operator in R is garbled in the book's PDF, R = ({1..n3-1} + B) | A is our
  reading) for n = 72 ... 200 and checks them.
* `--twelve` prints canons on 12 pulses with an aperiodic rhythm (the Lean example is one).

Usage:
    python scripts/canons.py --check
    python scripts/canons.py --orders 200
    python scripts/canons.py --search 20
    python scripts/canons.py --jedrzejewski
"""
import argparse
import itertools


def tiles(n, a, b):
    return sorted((x + y) % n for x in a for y in b) == list(range(n))


def periods(n, s):
    s = sorted(s)
    return [t for t in range(1, n) if sorted((x + t) % n for x in s) == s]


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_hajos_order(n):
    e = sorted(factor(n).values(), reverse=True)
    if len(e) <= 1:
        return True
    if len(e) == 2:
        return e[1] == 1 or e == [2, 2]
    if len(e) == 3:
        return e[0] <= 2 and e[1] == 1
    return len(e) == 4 and e[0] == 1


def complements(n, a):
    """All B with 0 in B and a + B = Z/n (a contains 0), by exact cover in order."""
    out = []

    def go(covered, b):
        if len(covered) == n:
            out.append(tuple(b))
            return
        x = next(i for i in range(n) if i not in covered)
        for y in a:  # x must be y + t for some t in B
            t = (x - y) % n
            new = {(z + t) % n for z in a}
            if not (new & covered):
                go(covered | new, b + [t])

    go({z % n for z in a}, [0])
    return out


def search(n):
    found = []
    for k in range(2, n):
        if n % k:
            continue
        for rest in itertools.combinations(range(1, n), k - 1):
            a = (0,) + rest
            if periods(n, a):
                continue
            for b in complements(n, a):
                if not periods(n, b):
                    found.append((a, tuple(sorted(b))))
    return found


def ssum(n, xs, ys):
    return sorted({(x + y) % n for x in xs for y in ys})


def jedrzejewski(p1, p2, n1, n2, n3):
    """Outer rhythm S and entries R on n = p1 p2 n1 n2 n3 (needs gcd(n1 p1, n2 p2) = 1, n3 >= 2)."""
    n = p1 * p2 * n1 * n2 * n3
    a = ssum(n, [n2 * n3 * i for i in range(p2)], [p2 * n1 * n2 * n3 * i for i in range(p1)])
    b = ssum(n, [n1 * n3 * i for i in range(p1)], [p1 * n1 * n2 * n3 * i for i in range(p2)])
    s = ssum(n, [p2 * n2 * n3 * i for i in range(n1)], [p1 * n1 * n3 * i for i in range(n2)])
    r = sorted(set(ssum(n, range(1, n3), b)) | set(a))
    return n, s, r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--orders", type=int)
    ap.add_argument("--search", type=int)
    ap.add_argument("--twelve", action="store_true")
    ap.add_argument("--jedrzejewski", action="store_true")
    args = ap.parse_args()
    if args.check:
        rhythms = [(0, 8, 10, 18, 26, 64), (0, 8, 16, 18, 26, 34)]
        entries = [(0, 3, 6, 12, 23, 27, 36, 42, 47, 48, 51, 71),
                   (0, 4, 5, 11, 24, 28, 35, 41, 47, 48, 52, 71)]
        for a in rhythms:
            for b in entries:
                print(a, b, "tiles", tiles(72, a, b), "periods", periods(72, a), periods(72, b))
    if args.orders:
        print([n for n in range(2, args.orders + 1) if not is_hajos_order(n)])
    if args.search:
        for n in range(2, args.search + 1):
            print(n, "Vuza canons:", len(search(n)), "Hajós order:", is_hajos_order(n))
    if args.jedrzejewski:
        for params in [(2, 3, 2, 3, 2), (2, 3, 2, 3, 3), (2, 5, 2, 3, 2), (2, 3, 2, 3, 4),
                       (2, 7, 2, 3, 2), (2, 3, 2, 3, 5), (2, 5, 2, 5, 2)]:
            n, s, r = jedrzejewski(*params)
            ok = tiles(n, s, r) and not periods(n, s) and not periods(n, r)
            print(n, params, "Vuza canon:", ok, "rhythm", s, "entries", r)
    if args.twelve:
        for k in (3, 4):
            for rest in itertools.combinations(range(1, 12), k - 1):
                a = (0,) + rest
                if not periods(12, a):
                    for b in complements(12, a):
                        print(a, sorted(b), "entries' periods", periods(12, b))


if __name__ == "__main__":
    main()
