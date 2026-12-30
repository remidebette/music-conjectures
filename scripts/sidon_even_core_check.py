"""Checks for the section "More attempts on `(Z/8)^k`" of notes/problems/green31-above-cube-root.md.

Usage: python scripts/sidon_even_core_check.py

1. Cubes. In Z/8 and Z/16, for x + y = u + v: x^3 + y^3 = u^3 + v^3 exactly when
   (x + y)(u - x)(v - x) = 0.
2. Graphs. No function f: Z/n -> Z/n, n = 4 or 8, has a graph {(x, f(x))} that is a Sidon set
   (Babai-Sos) of Z/n x Z/n.
3. Cosets. In U = 1 + t F_4[t] / t^5 (64 * 4 elements, (Z/8)^2 x (Z/2)^2), the irreducible monic
   quadratics t^2 + a t + b, scaled to constant term 1, form a Sidon set, and every coset of every
   subgroup of index 4 isomorphic to (Z/8)^2 holds at most 3 of them.
"""
import itertools
import sys

sys.stdout.reconfigure(encoding="utf-8")


def is_sidon(points, add):
    """Babai-Sos: a + b determines {a, b}, except that two doubles may agree."""
    seen = {}
    for i, a in enumerate(points):
        for b in points[i:]:
            s, double = add(a, b), a == b
            if s in seen and not (double and seen[s]):
                return False
            seen.setdefault(s, double)
    return True


def check_cubes():
    for n in (8, 16):
        for x, y, u in itertools.product(range(n), repeat=3):
            v = (x + y - u) % n
            same = (x**3 + y**3 - u**3 - v**3) % n == 0
            assert same == ((x + y) * (u - x) * (v - x) % n == 0)
    print("cubes: criterion holds in Z/8 and Z/16")


def check_graphs():
    for n in (4, 8):
        add = lambda a, b: ((a[0] + b[0]) % n, (a[1] + b[1]) % n)
        found = []

        def extend(points):
            if len(points) == n:
                found.append(points)
                return
            for y in range(n):
                new = points + [(len(points), y)]
                if is_sidon(new, add):
                    extend(new)

        extend([(0, 0)])
        assert not found
        print(f"graphs: none on Z/{n}")


# F_4 = {0, 1, 2, 3} with 2 * 2 = 3.
MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]


def mul(a, b):
    return MUL4[a][b]


def umul(f, g):
    """Product in 1 + t F_4[t] / t^5; f = (a1, a2, a3, a4)."""
    cf, cg, out = (1,) + f, (1,) + g, [0] * 5
    for i in range(5):
        for j in range(5 - i):
            out[i + j] ^= mul(cf[i], cg[j])
    return tuple(out[1:])


def check_cosets():
    inv = {1: 1, 2: 3, 3: 2}
    quadratics = []
    for a in range(4):
        for b in range(1, 4):
            if all(mul(z, z) ^ mul(a, z) ^ b for z in range(4)):  # no root: irreducible
                quadratics.append((mul(a, inv[b]), inv[b], 0, 0))
    assert len(quadratics) == 6 and is_sidon(quadratics, umul)
    # l3(u) = a3 + a1 a2 + a1^3 is a homomorphism to (F_4, +).
    l3 = lambda u: u[2] ^ mul(u[0], u[1]) ^ mul(u[0], mul(u[0], u[0]))
    units = list(itertools.product(range(4), repeat=4))
    assert all(l3(umul(f, g)) == l3(f) ^ l3(g) for f in units for g in units)
    # F_2-linear maps of F_4 are given by the images of 1 and 2.
    linear = [lambda x, p=p, r=r: (p if x & 1 else 0) ^ (r if x & 2 else 0)
              for p in range(4) for r in range(4)]
    worst = 0
    for m in linear:
        if len({m(x) for x in range(4)}) < 4:
            continue  # the kernel is (Z/8)^2 only when m is invertible
        for lin in linear:
            counts = {}
            for u in quadratics:
                c = m(l3(u)) ^ lin(u[0])
                counts[c] = counts.get(c, 0) + 1
            worst = max(worst, max(counts.values()))
    assert worst <= 3
    print(f"cosets: 6 quadratics, Sidon; at most {worst} in a coset of a subgroup (Z/8)^2")


if __name__ == "__main__":
    check_cubes()
    check_graphs()
    check_cosets()
