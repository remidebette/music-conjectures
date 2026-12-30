"""The lists of `OrderFourSheets.lean`, `OrderFiveSheets.lean`, `OrderSixSheets.lean` and
`OrderSixSheetsTwelve.lean` in `MusicConjectures/Paths`, for `SmallLifts.lean`.

`s` is a step of order `k` in a finite commutative group, and three other steps and their opposites
are in six different classes modulo `s`, none of them the class of 0. With few classes there are few
such groups. The relations of the three steps modulo `s` are a lattice of `Z^3` whose index is the
number `n` of classes; a group is such a lattice and, for each of its three generators, a multiple of
`s`. Both are listed up to the order of the three steps and up to signs, also that of `s`.

For each group the search starts from three Hamilton cycles of the classes, lifted to the group, and
the tours of `s`. Exchanges on random squares, two edges along `s` against two others, join the tours
until there are four Hamilton cycles.

Output: the Lean file. A walk is a number whose digits in base 8 are the moves, the first one last:
0 to 2 for the three steps, 3 for `s`, and 4 more for the opposites.

    python scripts/alspach_small_lifts.py 4 7 12 > MusicConjectures/Paths/OrderFourSheets.lean

and the same with `5 7 12`, `6 7 11` and `6 12 12` for the others.
"""
import random
import sys
from itertools import permutations, product

NAMES = {4: "four", 5: "five", 6: "six"}
UNITS = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
SWAPS = [lambda i, j, l: (i, j, l), lambda i, j, l: (i, l, j), lambda i, j, l: (j, i, l),
         lambda i, j, l: (j, l, i), lambda i, j, l: (l, i, j), lambda i, j, l: (l, j, i)]


def coef(R, v):
    """`v` times the steps as a multiple of `s`, or None. `R`: the numbers of `Rel` in Lean, that is
    `a u0 = x u1 + y u2 + h0 s`, `b u1 = z u2 + h1 s` and `c u2 = h2 s`."""
    a, x, y, b, z, c, h0, h1, h2 = R
    if v[0] % a:
        return None
    q0 = v[0] // a
    j = v[1] + q0 * x
    if j % b:
        return None
    q1 = j // b
    l = v[2] + q0 * y + q1 * z
    return None if l % c else q0 * h0 + q1 * h1 + l // c * h2


def rows(T):
    a, x, y, b, z, c = T
    return (a, -x, -y), (0, b, -z), (0, 0, c)


def sign(g, i):
    return -1 if g >> i & 1 else 1


def turn(g, v):
    return SWAPS[g >> 4](*(sign(g, i) * v[i] for i in range(3)))


def image(T, R, k, g):
    """The heights of the steps with the names `g`, if they keep the relations `T`."""
    t = [coef(R, turn(g, v)) for v in rows(T)]
    return None if None in t else tuple(sign(g, 3) * w % k for w in t)


def lattices(n):
    """The relations modulo `s` with six different classes, up to the names of the steps."""
    far = UNITS + [tuple(2 * i for i in e) for e in UNITS]
    far += [tuple(p + t * q for p, q in zip(UNITS[i], UNITS[j]))
            for i, j in ((0, 1), (0, 2), (1, 2)) for t in (1, -1)]
    found = []
    for a, b in product(range(1, n + 1), repeat=2):
        if n % (a * b):
            continue
        c = n // (a * b)
        for x, y, z in product(range(b), range(c), range(c)):
            T = (a, x, y, b, z, c)
            R = T + (0, 0, 0)
            if any(coef(R, v) is not None for v in far):
                continue
            if not any(image(U, R, 1, 16 * p + e) for U in found for p in range(6) for e in range(8)):
                found.append(T)
    return found


class Group:
    """The group of `T` and the heights `h`: its elements as numbers, `add` and the steps `u`."""

    def __init__(self, T, h, k):
        a, x, y, b, z, c = T
        self.k, self.size = k, a * b * c * k

        def norm(i, j, l, t):
            q = i // a
            i, j, l, t = i % a, j + q * x, l + q * y, t + q * h[0]
            q = j // b
            j, l, t = j % b, l + q * z, t + q * h[1]
            l, t = l % c, t + l // c * h[2]
            return ((i * b + j) * c + l) * k + t % k

        V = [(v // k // c // b, v // k // c % b, v // k % c, v % k) for v in range(self.size)]
        self.add = [[norm(*map(sum, zip(p, q))) for q in V] for p in V]
        self.u = [norm(1, 0, 0, 0), norm(0, 1, 0, 0), norm(0, 0, 1, 0), norm(0, 0, 0, 1)]
        self.neg = [r.index(0) for r in self.add]
        self.turns = [0]
        while len(self.turns) < k:
            self.turns.append(self.add[self.turns[-1]][self.u[3]])


def edge(a, b):
    return (a, b) if a < b else (b, a)


def hamilton(near, n, rng, limit=20000):
    """A Hamilton cycle found at random, or None."""
    path, on, count = [0], [True] + [False] * (n - 1), [0]

    def go():
        count[0] += 1
        if count[0] > limit:
            return None
        v = path[-1]
        if len(path) == n:
            return list(path) if 0 in near[v] else False
        W = sorted((w for w in near[v] if not on[w]),
                   key=lambda w: sum(not on[t] for t in near[w]) + rng.random())
        for w in W:
            on[w] = True
            path.append(w)
            r = go()
            if r or r is None:
                return r
            path.pop()
            on[w] = False
        return False
    return go() or None


def split(E, n, m, rng, tries):
    """The edges `E` of a graph as `m` Hamilton cycles, or None."""
    near = [[] for _ in range(n)]
    for a, b in E:
        near[a].append(b)
        near[b].append(a)
    for _ in range(tries):
        c = hamilton(near, n, rng)
        if not c:
            return None
        rest = E - {edge(a, b) for a, b in zip(c, c[1:] + c[:1])}
        r = [] if m == 1 else split(rest, n, m - 1, rng, 30)
        if r is not None:
            return [c] + r
    return None


def tours(near):
    """The number of connected parts."""
    seen, count = [False] * len(near), 0
    for v in range(len(near)):
        if not seen[v]:
            count += 1
            seen[v], todo = True, [v]
            while todo:
                for w in near[todo.pop()]:
                    if not seen[w]:
                        seen[w] = True
                        todo.append(w)
    return count


def four_cycles(g, rng):
    """Four Hamilton cycles, as the two neighbours of each element."""
    add, s = g.add, g.u[3]
    low = [min(add[v][t] for t in g.turns) for v in range(g.size)]
    Q = sorted(set(low))
    at = {q: i for i, q in enumerate(Q)}
    step = {(at[q], at[low[add[q][w]]]): w for q in Q for a in g.u[:3] for w in (a, g.neg[a])}
    while True:
        cycles = split({edge(*e) for e in step}, len(Q), 3, rng, 60)
        if not cycles:
            continue
        rungs = [(r, Q[p], step[p, q]) for r, c in enumerate(cycles) for p, q in zip(c, c[1:] + c[:1])]
        near = [[[] for _ in range(g.size)] for _ in range(4)]
        for r, v, w in rungs + [(3, q, s) for q in Q]:
            for t in g.turns:
                a = add[v][t]
                near[r][a].append(add[a][w])
                near[r][add[a][w]].append(a)
        count = [tours(N) for N in near]
        for _ in range(9000):
            if sum(count) == 4:
                return near
            r, v, w = rng.choice(rungs)
            a = add[v][rng.choice(g.turns)]
            b, a1 = add[a][w], add[a][s]
            b1 = add[b][s]

            def exchange(A, B):
                for p, q, t in (a, b, a1), (b, a, b1), (a1, b1, a), (b1, a1, b):
                    near[A][p][near[A][p].index(q)] = t
                    near[B][p][near[B][p].index(t)] = q
            if b in near[r][a] and b1 in near[r][a1] and a1 in near[3][a] and b1 in near[3][b]:
                A, B = r, 3
            elif a1 in near[r][a] and b1 in near[r][b] and b in near[3][a] and b1 in near[3][a1]:
                A, B = 3, r
            else:
                continue
            exchange(A, B)
            new = tours(near[r]), tours(near[3])
            worse = sum(new) - count[r] - count[3]
            if worse <= 0 or rng.random() < 0.06 ** worse:
                count[r], count[3] = new
            else:
                exchange(B, A)


def walk(g, near):
    """A Hamilton cycle as a number."""
    moves, last, v = [], None, 0
    while not moves or v:
        a, b = near[v]
        w = b if a == last else a
        d = next(d for d in range(8) if g.add[v][g.u[d] if d < 4 else g.neg[g.u[d - 4]]] == w)
        moves.append(d)
        last, v = v, w
    assert len(moves) == g.size
    return sum(d << 3 * i for i, d in enumerate(moves))


def sheet(T, k, rng):
    """Names of the steps and, for some heights, four walks; all heights lead to one of these."""
    every = set(product(range(k), repeat=3))
    to = {h: {g: image(T, T + h, k, g) for g in range(96)} for h in every}
    done, reps = set(), []
    for h in sorted(every):
        if h not in done:
            reps.append(h)
            done |= {i for i in to[h].values() if i is not None}
    names, left = [], set(every)
    while left:
        cover = {g: {h for h in left if to[h][g] in reps} for g in range(96)}
        g = max(cover, key=lambda g: (len(cover[g]), -g))
        names.append(g)
        left -= cover[g]
    walks = []
    for h in reps:
        g = Group(T, h, k)
        walks.append((h, [walk(g, N) for N in four_cycles(g, rng)]))
    return names, walks


def lean(k, n, rng):
    """The definition for `n` classes, and what the kernel checks."""
    out, most = [], 0
    for T in lattices(n):
        names, walks = sheet(T, k, rng)
        lines, most = [], max(most, len(walks))
        for h, W in walks:
            line, part = "    (({}, {}, {}),".format(*h), []
            for i, w in enumerate(W):
                w = hex(w) + (")" if i == 3 else ",")
                if len(line) + len(w) > 97:
                    part.append(line)
                    line = "     "
                line += " " + w
            lines.append("\n".join(part + [line]))
        out.append("  ⟨{}, {}, {}, {}, {}, {}, {}, [\n".format(*T, names) + ",\n".join(lines) + "]⟩")
    name = NAMES[k] + str(n)
    checks = [("size", f"{name}.all (fun T => T.a * T.b * T.c == {n})"), ("reach", f"reach {n} {name}"),
              ("covers", f"{name}.all (covers {k})"), ("good", f"{name}.all (good {k})")]
    deep = "set_option maxRecDepth 20000 in\n" if most > 100 else ""
    return (f"{deep}/-- A step of order {k} and {n} classes. -/\ndef {name} : List Sheet := [\n"
            + ",\n".join(out) + "]\n\n"
            + "\n".join(f"theorem {name}_{a} : {b} = true := by decide +kernel" for a, b in checks))


HEAD = '''module

public import MusicConjectures.Paths.SmallLifts

/-!
# Lists for a step of order {k} with {c} classes

Written by `scripts/alspach_small_lifts.py {k} {m} {n}`; do not edit by hand. The kernel checks each
list (`SmallLifts.lean`).
-/

@[expose] public section

namespace FourWalks.Sheet
'''


def main():
    k, m, n = map(int, sys.argv[1:4])
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    rng = random.Random(1)
    print(HEAD.format(k=k, m=m, n=n, c=f"{m} to {n}" if m < n else n))
    for i in range(m, n + 1):
        print(lean(k, i, rng) + "\n")
    print("end FourWalks.Sheet")


if __name__ == "__main__":
    main()
