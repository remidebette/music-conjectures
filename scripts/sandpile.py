# /// script
# requires-python = ">=3.11"
# ///
"""The sandpile (critical) group of the note and triad graphs of a note clock.

The sandpile group, also called the critical group or the graph Jacobian, is the finite abelian
group `Z^V_0 / L Z^V` of a connected graph: chip configurations of total charge zero, two of them
the same when one fires into the other. Its order is the number of spanning trees (N. Biggs,
"Chip-firing and the critical group of a graph", J. Algebraic Combin. 9 (1999) 25-45, Thm 7.3
p. 38; the group as Ker/Im of the Laplacian, Thm 4.2 p. 31); its structure is the diagonal of the
Smith normal form of the Laplacian with one row and column deleted (S. Corry and D. Perkinson,
"Divisors and Sandpiles", AMS 2018, Thm 2.33 p. 35 of the authors' draft).

The two graphs here, for a note clock of `n` notes and a chord shape with third `t` and fifth `f`:

* the **note graph**: the `n` notes, each joined to the notes a third `t`, a third `f - t` and a
  fifth `f` away (six neighbours; the hexagonal pad layout of the Tonnetz);
* the **triad graph**: the `n` major and `n` minor triads of that shape, each major triad joined to
  the three minor triads sharing two of its notes (the moves P, L, R of neo-Riemannian theory).
  It is the Cayley graph of the dihedral group of order `2n` by three reflections, and the note
  graph is its **two-move graph**: two of P, L, R take a major triad to another major triad a
  third or a fifth away (`notes/problems/sandpile-tonnetz.md`).

What this script reports:

* `--table`: the group of both graphs on 12 notes (the thirds-and-fifths layout, the square pad
  layout of `TwelveNotes`, and the P, L, R triads) and on 24 notes (the nine
  connected shapes up to multiplying the note clock by a unit).
* `--survey N`: over every shape of every note clock up to `N` notes, checks the three patterns we
  found (none of them proved; `notes/problems/sandpile-tonnetz.md`):
  1. the triad graph has exactly **three times** as many spanning trees as its note graph;
  2. away from the prime 3 the two groups have the same `p`-part;
  3. the invariant factors of the triad group are those of the note group with exactly one of
     them multiplied by 3.
* `--factor N`: pattern 3 against its proof (`notes/problems/sandpile-tonnetz.md`, "The factor
  three"): for every shape up to `N` notes, the corank of the biadjacency matrix over the field of
  three elements, whether the shape is one the proof covers, and whether pattern 3 holds.
* `--hard A`: the shapes the proof leaves to a finite check, on the note clock of `3^A` notes (offsets
  `0, t, t'` with `t = 1`, `t' = 2` modulo 3): the 3-parts of both groups, by a 3-adic Smith
  normal form.
* `--symbol N`: the three congruences that the proof of Conjecture H rests on
  (`notes/problems/sandpile-conjecture-h.md`, Step 1), for every such `t, t'` below `N`.
* `--rank-two I J`: the triads' 3-part for `Z/3^I x Z/3^J` with its two standard generators as
  offsets, by the two-by-two presentation over one cyclic group ring of the problem note
  ("Towards H₂"): much faster than the graph's own Laplacian, so it reaches `Z/81 x Z/9`.
* `--normalised I J`: the same groups, and the notes', as cokernels on three lattices of the
  normalisation of the notes' curve (the note, "The curve is rational"): the ring itself, the
  notes' ring and the triads' module differ only by a condition at one point.
* `--torus A`: the groups `Z[w]/(1 - w)^a` for `a` up to `A` (`w` a cube root of unity; the
  square groups are the even `a`), where one step multiplies the group by 3: the types, the
  step that `notes/problems/sandpile-h2-torus.md` proves for the triads, and the inclusion it
  rests on.
* `--counter`: where pattern 3 fails (cubic bipartite graphs that are not Cayley graphs, the
  bipartite double covers of random cubic graphs, five-regular Haar graphs) and where it still
  holds (cubic Haar graphs of non-cyclic groups, cubic Cayley graphs by three involutions).
* `--cayley [N]`: Conjecture C beyond the abelian groups: the cubic bipartite Cayley graphs by
  three involutions of the subgroups of `S_N` of order at most 144 (`N = 6` by default), and
  three groups chosen by hand; pattern 3 against the corank of the biadjacency matrix modulo 3
  on the graph and on its quotient by `O^3(E)` (`notes/problems/sandpile-c-nonabelian.md`).
* `--abelian`: cubic Haar graphs of non-cyclic abelian 3-groups `Z/3^i x Z/3^j` (offsets `0, g,
  h` generating the group) and their two-move graphs: the 3-parts of both groups, against the
  shape that Conjecture H2 of the note predicts (computed, not proved).
* `--connecting`: towards H2, the rank of the connecting map of the note's item 5 at every
  `r`, from the counts of both groups, and the part of it carried by the classes `(p, 0, 0)`.
* `--double N`: the same order relation for random `k`-regular bipartite graphs, where the
  projection is the multigraph with Laplacian `k^2 I - B^T B` (`B` the biadjacency matrix): the
  order relation holds, pattern 3 does not, and pattern 2 holds only away from the primes
  dividing `k`.

Nothing here is a proof: these are exact integer computations (fraction-free elimination and an
integer Smith normal form written below, no dependency). The paper proof of the order relation is
in the problem note.

Usage:
    python scripts/sandpile.py --table
    python scripts/sandpile.py --survey 30
    python scripts/sandpile.py --double 40
    python scripts/sandpile.py --factor 42
    python scripts/sandpile.py --hard 4
    python scripts/sandpile.py --symbol 200
    python scripts/sandpile.py --rank-two 2 2
    python scripts/sandpile.py --normalised 2 2
    python scripts/sandpile.py --torus 6
    python scripts/sandpile.py --counter
    python scripts/sandpile.py --cayley
    python scripts/sandpile.py --abelian
    python scripts/sandpile.py --connecting
"""

from __future__ import annotations

import argparse
import random
import sys
from collections import Counter
from collections.abc import Callable
from math import comb, gcd, prod

Matrix = list[list[int]]


# --- integer linear algebra ------------------------------------------------------------------


def laplacian(size: int, edges: list[tuple[int, int]]) -> Matrix:
    """Laplacian of the multigraph with these edges (loops ignored)."""
    lap = [[0] * size for _ in range(size)]
    for a, b in edges:
        if a == b:
            continue
        lap[a][b] -= 1
        lap[b][a] -= 1
        lap[a][a] += 1
        lap[b][b] += 1
    return lap


def smith_diagonal(matrix: Matrix) -> list[int]:
    """Diagonal of the Smith normal form, by gcd elimination (exact, no library)."""
    work = [row[:] for row in matrix]
    rows, cols = len(work), len(work[0])
    diagonal: list[int] = []
    step = 0
    while step < min(rows, cols):
        pivot = None
        for i in range(step, rows):
            for j in range(step, cols):
                if work[i][j] and (pivot is None or abs(work[i][j]) < abs(work[pivot[0]][pivot[1]])):
                    pivot = (i, j)
        if pivot is None:
            break
        i, j = pivot
        work[step], work[i] = work[i], work[step]
        for row in work:
            row[step], row[j] = row[j], row[step]
        cleared = False
        while not cleared:
            cleared = True
            head = work[step][step]
            for i in range(step + 1, rows):
                quotient = work[i][step] // head
                if quotient:
                    work[i] = [a - quotient * b for a, b in zip(work[i], work[step])]
                if work[i][step]:
                    cleared = False
            for j in range(step + 1, cols):
                quotient = work[step][j] // head
                if quotient:
                    for row in work:
                        row[j] -= quotient * row[step]
                if work[step][j]:
                    cleared = False
            if not cleared:
                # bring the smallest entry of the pivot row and column to the pivot
                best = (abs(work[step][step]), step, step)
                for i in range(step, rows):
                    if work[i][step] and abs(work[i][step]) < best[0]:
                        best = (abs(work[i][step]), i, step)
                for j in range(step, cols):
                    if work[step][j] and abs(work[step][j]) < best[0]:
                        best = (abs(work[step][j]), step, j)
                _, i, j = best
                work[step], work[i] = work[i], work[step]
                for row in work:
                    row[step], row[j] = row[j], row[step]
                continue
            # the pivot must divide the rest: add a bad row to the pivot row and go again
            head = work[step][step]
            bad = None
            for i in range(step + 1, rows):
                for j in range(step + 1, cols):
                    if work[i][j] % head:
                        bad = i
            if bad is not None:
                work[step] = [a + b for a, b in zip(work[step], work[bad])]
                cleared = False
        diagonal.append(abs(work[step][step]))
        step += 1
    return diagonal


def sandpile(size: int, edges: list[tuple[int, int]]) -> list[int]:
    """Invariant factors (> 1) of the torsion of the Laplacian cokernel.

    For a connected graph this is the sandpile group (Biggs, Thm 4.2 p. 31, as above); for a
    disconnected one the free part is dropped and the answer is not a sandpile group.
    """
    return [d for d in smith_diagonal(laplacian(size, edges)) if d not in (0, 1)]


def tree_count(size: int, edges: list[tuple[int, int]]) -> int:
    """Spanning trees, by Kirchhoff's matrix-tree theorem (G. Kirchhoff, Ann. Phys. Chem. 72 (1847)):
    the determinant of the Laplacian with one row and column deleted, by Bareiss elimination."""
    lap = laplacian(size, edges)
    work = [[lap[i][j] for j in range(1, size)] for i in range(1, size)]
    order = len(work)
    sign, previous = 1, 1
    for k in range(order - 1):
        if work[k][k] == 0:
            for i in range(k + 1, order):
                if work[i][k]:
                    work[k], work[i] = work[i], work[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, order):
            for j in range(k + 1, order):
                work[i][j] = (work[i][j] * work[k][k] - work[i][k] * work[k][j]) // previous
        previous = work[k][k]
    return sign * work[order - 1][order - 1]


# --- the two graphs of a note clock ------------------------------------------------------------


def note_graph(n: int, steps: list[int]) -> tuple[int, list[tuple[int, int]]]:
    """The `n` notes, each joined to the notes `s` away for every `s` in `steps`."""
    return n, [(a, (a + s) % n) for a in range(n) for s in steps]


def triad_graph(n: int, third: int, fifth: int) -> tuple[int, list[tuple[int, int]]]:
    """Major triad `r` (vertex `r`) joined to minor triads `r`, `r + third`, `r + third - fifth`
    (vertices `n + ...`): the moves P, L, R."""
    offsets = (0, third % n, (third - fifth) % n)
    return 2 * n, [(r, n + (r + c) % n) for r in range(n) for c in offsets]


def shape_steps(n: int, third: int, fifth: int) -> list[int]:
    """The three steps of the note graph of a shape: the two thirds and the fifth."""
    return [third % n, (fifth - third) % n, fifth % n]


def is_proper(n: int, third: int, fifth: int) -> bool:
    """A shape with six different neighbours and a connected graph."""
    steps = shape_steps(n, third, fifth)
    if gcd(gcd(n, steps[0]), steps[2]) != 1:
        return False
    return len({s for s in steps} | {(-s) % n for s in steps}) == 6


def p_part(invariants: list[int], p: int) -> list[int]:
    out = []
    for d in invariants:
        power = 1
        while d % p == 0:
            d //= p
            power *= p
        if power > 1:
            out.append(power)
    return sorted(out)


def one_factor_tripled(small: list[int], large: list[int]) -> bool:
    """`large` is `small` with exactly one invariant factor multiplied by 3."""
    target = Counter(large)
    for i, d in enumerate(small):
        trial = Counter(small)
        trial[d] -= 1
        trial[3 * d] += 1
        if +trial == target:
            return True
    trial = Counter(small)
    trial[3] += 1
    return +trial == target


# --- the reports -----------------------------------------------------------------------------


def show(name: str, graph: tuple[int, list[tuple[int, int]]]) -> list[int]:
    invariants = sandpile(*graph)
    trees = tree_count(*graph)
    group = " x ".join(f"Z{d}" for d in invariants) if invariants else "trivial"
    state = "" if trees else "   (disconnected: not a sandpile group)"
    print(f"{name:44s} trees {trees:>24d}   {group}{state}")
    return invariants


def table() -> None:
    for n in (12, 24):
        third, fifth = n // 3, 7 * n // 12
        print(f"-- {n} notes")
        show(f"notes, thirds {n // 4} {third} and fifth {fifth}", note_graph(n, shape_steps(n, third, fifth)))
        show(f"notes, square pads (steps {third}, {n // 4})", note_graph(n, [third, n // 4]))
        show(f"triads P L R (third {third}, fifth {fifth})", triad_graph(n, third, fifth))
        if n == 24:
            print("   the shape above doubles a 12-note shape, so both graphs fall apart in two;")
            print("   the connected shapes of 24 notes, one per kind:")
            kinds: dict[tuple[int, ...], tuple[int, int]] = {}
            for t in range(1, n):
                for f in range(1, n):
                    if not is_proper(n, t, f):
                        continue
                    steps = set(shape_steps(n, t, f)) | {(-s) % n for s in shape_steps(n, t, f)}
                    key = min(
                        tuple(sorted({(u * s) % n for s in steps}))
                        for u in range(1, n)
                        if gcd(u, n) == 1
                    )
                    kinds.setdefault(key, (t, f))
            for _, (t, f) in sorted(kinds.items()):
                notes = show(f"notes {tuple(shape_steps(n, t, f))}", note_graph(n, shape_steps(n, t, f)))
                triads = show(f"triads third {t}, fifth {f}", triad_graph(n, t, f))
                print(f"      same away from 3: {p_part(notes, 2) == p_part(triads, 2)}, "
                      f"one factor tripled: {one_factor_tripled(sorted(notes), sorted(triads))}")


def survey(limit: int) -> None:
    seen: set[tuple[int, frozenset[int]]] = set()
    shapes = 0
    failures: list[str] = []
    for n in range(5, limit + 1):
        for third in range(1, n):
            for fifth in range(1, n):
                if not is_proper(n, third, fifth):
                    continue
                steps = shape_steps(n, third, fifth)
                key = (n, frozenset({s for s in steps} | {(-s) % n for s in steps}))
                if key in seen:
                    continue
                seen.add(key)
                shapes += 1
                small = sorted(sandpile(*note_graph(n, steps)))
                large = sorted(sandpile(*triad_graph(n, third, fifth)))
                if prod(large) != 3 * prod(small):
                    failures.append(f"order {n} {third} {fifth}")
                for p in (2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
                    if p_part(small, p) != p_part(large, p):
                        failures.append(f"{p}-part {n} {third} {fifth}")
                if not one_factor_tripled(small, large):
                    failures.append(f"tripled {n} {third} {fifth}")
    print(f"{shapes} shapes on the note clocks of 5 to {limit} notes")
    print("failures:", failures if failures else "none")


def double(trials: int) -> None:
    random.seed(1)
    print("random k-regular bipartite graphs: order ratio, p-parts, one factor multiplied by k")
    for _ in range(trials):
        n = random.randint(3, 8)
        k = random.randint(2, 4)
        biadjacency = [[0] * n for _ in range(n)]
        for _ in range(k):
            for _attempt in range(500):
                permutation = list(range(n))
                random.shuffle(permutation)
                if all(biadjacency[i][permutation[i]] == 0 for i in range(n)):
                    break
            else:
                break
            for i in range(n):
                biadjacency[i][permutation[i]] += 1
        cover_edges = [(i, n + j) for i in range(n) for j in range(n) if biadjacency[i][j]]
        projection = [
            [
                (k * k if i == j else 0) - sum(biadjacency[r][i] * biadjacency[r][j] for r in range(n))
                for j in range(n)
            ]
            for i in range(n)
        ]
        cover = sorted(d for d in smith_diagonal(laplacian(2 * n, cover_edges)) if d not in (0, 1))
        base = sorted(d for d in smith_diagonal(projection) if d not in (0, 1))
        if tree_count(2 * n, cover_edges) == 0:
            continue
        away = all(p_part(cover, p) == p_part(base, p) for p in (2, 3, 5, 7, 11, 13) if k % p)
        print(f"n={n} k={k} order ratio {prod(cover) / max(prod(base), 1):>5.2f}  "
              f"p-parts away from k agree: {away}  one factor times k: "
              f"{one_factor_tripled(base, cover) if k == 3 else '-'}")


# --- pattern 3: the factor three ---------------------------------------------------------------


def rank_mod(matrix: Matrix, p: int) -> int:
    """Rank over the field of `p` elements (`p` prime), by Gauss elimination."""
    work = [[x % p for x in row] for row in matrix]
    rank = 0
    for col in range(len(work[0])):
        pivot = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        inverse = pow(work[rank][col], p - 2, p)
        work[rank] = [x * inverse % p for x in work[rank]]
        for i in range(len(work)):
            if i != rank and work[i][col]:
                factor = work[i][col]
                work[i] = [(a - factor * b) % p for a, b in zip(work[i], work[rank])]
        rank += 1
    return rank


def valuation(x: int, p: int) -> int:
    v = 0
    while x and x % p == 0:
        x //= p
        v += 1
    return v


def p_type(size: int, edges: list[tuple[int, int]], p: int) -> list[int]:
    """Exponents of the `p`-part of the sandpile group of a connected multigraph, largest first.

    A `p`-adic Smith normal form: elimination modulo `p^E` with a pivot of least valuation, `E`
    one more than the valuation of the number of spanning trees (no factor can reach it)."""
    exponent = valuation(tree_count(size, edges), p) + 2
    modulus = p**exponent
    work = [[x % modulus for x in row] for row in laplacian(size, edges)]
    found: list[int] = []
    for step in range(size):
        best = None
        for i in range(step, size):
            for j in range(step, size):
                if work[i][j] and (best is None or valuation(work[i][j], p) < best[0]):
                    best = (valuation(work[i][j], p), i, j)
        if best is None:
            break
        v, i, j = best
        work[step], work[i] = work[i], work[step]
        for row in work:
            row[step], row[j] = row[j], row[step]
        unit_inverse = pow(work[step][step] // p**v, -1, modulus)
        work[step] = [x * unit_inverse % modulus for x in work[step]]
        for i in range(step + 1, size):
            if work[i][step]:
                factor = work[i][step] // p**v
                work[i] = [(a - factor * b) % modulus for a, b in zip(work[i], work[step])]
        found.append(v)
    return sorted((v for v in found if v > 0), reverse=True)


def one_box_more(small: list[int], large: list[int]) -> bool:
    """`large` is the partition `small` with one box added (as exponent lists, largest first)."""
    width = max(len(small), len(large))
    a = sorted(small, reverse=True) + [0] * (width - len(small))
    b = sorted(large, reverse=True) + [0] * (width - len(large))
    return sorted(y - x for x, y in zip(a, b)) == [0] * (width - 1) + [1]


def biadjacency(n: int, offsets: list[int]) -> Matrix:
    """Major triad `r` (row) to minor triad `r + c` (column) for each offset `c`."""
    rows = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in offsets:
            rows[r][(r + c) % n] += 1
    return rows


def two_move_graph(n: int, offsets: list[int]) -> tuple[int, list[tuple[int, int]]]:
    """The multigraph with Laplacian `9 - B^T B`: the steps `c_j - c_i`, `i < j`."""
    return n, [(a, (a + offsets[j] - offsets[i]) % n) for a in range(n)
               for i in range(3) for j in range(i + 1, 3)]


def covered(n: int, third: int, fifth: int) -> str:
    """Which part of the proof covers a shape (the note, "The factor three")."""
    if n % 3:
        return "3 does not divide n"
    if (2 * third - fifth) % 3:
        return "corank one at 1"
    power = 3 ** valuation(n, 3)
    t, u = third % power, (third - fifth) % power
    if power == 3 or 0 in ((t + u) % power, (2 * t - u) % power, (2 * u - t) % power):
        return f"progression modulo {power}"
    return f"finite check on {power} notes"


def factor(limit: int) -> None:
    tally: Counter[tuple[str, int, bool]] = Counter()
    seen: set[tuple[int, frozenset[int]]] = set()
    for n in range(5, limit + 1):
        for third in range(1, n):
            for fifth in range(1, n):
                if not is_proper(n, third, fifth):
                    continue
                steps = shape_steps(n, third, fifth)
                key = (n, frozenset(set(steps) | {(-s) % n for s in steps}))
                if key in seen:
                    continue
                seen.add(key)
                corank = n - rank_mod(biadjacency(n, [0, third, third - fifth]), 3)
                small = sorted(sandpile(*note_graph(n, steps)))
                large = sorted(sandpile(*triad_graph(n, third, fifth)))
                tally[(covered(n, third, fifth), corank, one_factor_tripled(small, large))] += 1
    print("shapes by (case of the proof, corank of B mod 3, pattern 3 holds):")
    for key, count in sorted(tally.items()):
        print(f"  {key}: {count}")


def hard(power: int) -> None:
    n = 3**power
    classes: dict[tuple[int, int], tuple[int, int]] = {}
    for third in range(1, n, 3):
        for other in range(2, n, 3):
            key = min(((u * third) % n, (u * other) % n) for u in range(1, n, 3))
            classes.setdefault(key, (third, other))
    print(f"{n} notes: {len(classes)} kinds of offsets 0, t, t' with t = 1, t' = 2 mod 3 "
          "(* : the three offsets are an arithmetic progression)")
    failures = []
    for third, other in sorted(classes.values()):
        triads = (2 * n, [(r, n + (r + c) % n) for r in range(n) for c in (0, third, other)])
        large = p_type(*triads, 3)
        small = p_type(*two_move_graph(n, [0, third, other]), 3)
        good = one_box_more(small, large)
        if not good:
            failures.append((third, other))
        progression = 0 in ((third + other) % n, (2 * third - other) % n, (2 * other - third) % n)
        print(f"  offsets 0 {third:3d} {other:3d}{'*' if progression else ' '}: 3-part of the triads {large}, "
              f"of the notes {small}, one box more: {good}")
    print("failures:", failures if failures else "none")


def bipartite_groups(biadj: Matrix, k: int) -> tuple[list[int], list[int], int]:
    """Groups of the `k`-regular bipartite graph and of the multigraph `k^2 - B^T B`."""
    n = len(biadj)
    edges = [(i, n + j) for i in range(n) for j in range(n) for _ in range(biadj[i][j])]
    projection = [[(k * k if i == j else 0) - sum(biadj[r][i] * biadj[r][j] for r in range(n))
                   for j in range(n)] for i in range(n)]
    large = sorted(d for d in smith_diagonal(laplacian(2 * n, edges)) if d not in (0, 1))
    small = sorted(d for d in smith_diagonal(projection) if d not in (0, 1))
    return large, small, tree_count(2 * n, edges)


def one_factor_times(small: list[int], large: list[int], k: int) -> bool:
    target = Counter(large)
    for d in set(small) | {1}:
        trial = Counter(small)
        if d == 1:
            trial[k] += 1
        else:
            trial[d] -= 1
            trial[k * d] += 1
        if +trial == target:
            return True
    return False


def counter() -> None:
    import itertools

    def haar(elements: list, add, connection: tuple) -> Matrix:
        index = {e: i for i, e in enumerate(elements)}
        rows = [[0] * len(elements) for _ in elements]
        for e in elements:
            for s in connection:
                rows[index[e]][index[add(e, s)]] += 1
        return rows

    smallest = [[0, 0, 1, 1, 1], [1, 0, 1, 1, 0], [1, 1, 0, 0, 1], [0, 1, 1, 1, 0], [1, 1, 0, 0, 1]]
    large, small, _ = bipartite_groups(smallest, 3)
    print("K(5,5) minus a 4-cycle and a 6-cycle (cubic, bipartite, not vertex-transitive):")
    print(f"  graph {large}, two-move graph {small}, corank mod 3 "
          f"{5 - rank_mod(smallest, 3)}, pattern 3: {one_factor_times(small, large, 3)}")

    random.seed(5)
    tally: Counter[tuple[int, bool]] = Counter()
    for _ in range(150):
        n = random.choice([6, 8, 10, 12, 14])
        while True:
            points = [v for v in range(n) for _ in range(3)]
            random.shuffle(points)
            pairs = [(points[2 * i], points[2 * i + 1]) for i in range(len(points) // 2)]
            if all(a != b for a, b in pairs) and len({frozenset(e) for e in pairs}) == len(pairs):
                break
        adjacency = [[0] * n for _ in range(n)]
        for a, b in pairs:
            adjacency[a][b] = adjacency[b][a] = 1
        large, small, trees = bipartite_groups(adjacency, 3)
        if trees:
            tally[(n - rank_mod(adjacency, 3), one_factor_times(small, large, 3))] += 1
    print("bipartite double covers of random cubic graphs, (corank mod 3, pattern 3):",
          dict(sorted(tally.items())))

    for a, b in [(3, 3), (3, 6), (9, 3), (6, 6)]:
        elements = list(itertools.product(range(a), range(b)))
        add = lambda x, y, a=a, b=b: ((x[0] + y[0]) % a, (x[1] + y[1]) % b)
        results: Counter[bool] = Counter()
        for connection in itertools.combinations(elements, 3):
            if (0, 0) not in connection:
                continue
            large, small, trees = bipartite_groups(haar(elements, add, connection), 3)
            if trees:
                results[one_factor_times(small, large, 3)] += 1
        print(f"cubic Haar graphs of Z/{a} x Z/{b}, pattern 3 holds:", dict(results))

    def closure(generators: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
        group = {tuple(range(len(generators[0])))}
        frontier = list(group)
        while frontier:
            x = frontier.pop()
            for g in generators:
                y = tuple(g[i] for i in x)
                if y not in group:
                    group.add(y)
                    frontier.append(y)
        return sorted(group)

    def sign(perm: tuple[int, ...]) -> int:
        return (-1) ** sum(perm[i] > perm[j] for i in range(len(perm)) for j in range(i + 1, len(perm)))

    for name, generators in [
        ("S4 by (12), (23), (34)", [(1, 0, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2)]),
        ("S4 by (12), (13), (14)", [(1, 0, 2, 3), (2, 1, 0, 3), (3, 1, 2, 0)]),
        ("order 48 by (12), (23), (34)(56)(78)",
         [(1, 0, 2, 3, 4, 5, 6, 7), (0, 2, 1, 3, 4, 5, 6, 7), (0, 1, 3, 2, 5, 4, 7, 6)]),
    ]:
        group = closure(generators)
        even = [g for g in group if sign(g) == 1]
        odd = {g: i for i, g in enumerate(g for g in group if sign(g) == -1)}
        rows = [[0] * len(even) for _ in even]
        for i, g in enumerate(even):
            for s in generators:
                rows[i][odd[tuple(g[j] for j in s)]] += 1
        large, small, _ = bipartite_groups(rows, 3)
        print(f"cubic Cayley graph of {name}: pattern 3 holds: {one_factor_times(small, large, 3)}")

    results = Counter()
    example = None
    for n in range(6, 13):
        for rest in itertools.combinations(range(1, n), 4):
            large, small, trees = bipartite_groups(haar(list(range(n)), lambda x, y, n=n: (x + y) % n,
                                                        (0,) + rest), 5)
            if trees:
                good = one_factor_times(small, large, 5)
                results[good] += 1
                if not good and example is None:
                    example = (n, (0,) + rest, large, small)
    print("five-regular Haar graphs of Z/n, n <= 12, one factor times 5:", dict(results))
    print("  first failure (n, offsets, graph, two-move graph):", example)


def cayley(points: int) -> None:
    """Conjecture C beyond the abelian groups (`notes/problems/sandpile-c-nonabelian.md`): the
    cubic Cayley graphs of the subgroups of `S_points` (order at most 144) by three involutions,
    bipartite (the even subgroup `E`, generated by the products of two of them, has index two),
    one per triple up to conjugacy; then three groups chosen by hand. For each: the corank of
    the biadjacency matrix modulo 3, the same on the quotient by `O^3(E)` (the subgroup
    generated by the elements of `E` of order prime to 3), whether `E` has a normal
    3-complement, and pattern 3."""
    import itertools

    def compose(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(b[i] for i in a)

    def generated(gens: list[tuple[int, ...]], limit: int) -> set[tuple[int, ...]] | None:
        one = tuple(range(len(gens[0])))
        group, frontier = {one}, [one]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = compose(x, g)
                if y not in group:
                    group.add(y)
                    frontier.append(y)
                    if len(group) > limit:
                        return None
        return group

    def cycles(p: tuple[int, ...]) -> str:
        seen, out = set(), []
        for i in range(len(p)):
            if i in seen or p[i] == i:
                continue
            cycle, j = [i], p[i]
            seen.add(i)
            while j != i:
                cycle.append(j)
                seen.add(j)
                j = p[j]
            out.append("(" + "".join(str(k + 1) for k in cycle) + ")")
        return "".join(out)

    def examine(triple: tuple[tuple[int, ...], ...], limit: int) -> dict | None:
        group = generated(list(triple), limit)
        if group is None:
            return None
        even = generated([compose(a, b) for a in triple for b in triple if a != b], limit)
        if len(even) == len(group):
            return None
        one = tuple(range(len(triple[0])))

        def order(g: tuple[int, ...]) -> int:
            k, y = 1, g
            while y != one:
                y, k = compose(y, g), k + 1
            return k

        elements = sorted(even)
        three = 1
        while len(elements) % (3 * three) == 0:
            three *= 3
        prime_to_3 = [g for g in elements if order(g) % 3]
        complement = len(prime_to_3) == len(elements) // three and all(
            compose(a, b) in set(prime_to_3) for a in prime_to_3 for b in prime_to_3)
        kernel = generated(prime_to_3, len(elements))
        coset = {g: min(compose(g, k) for k in kernel) for g in group}

        def biadjacency(vertices: list, image: Callable) -> Matrix:
            # the major triad v is joined to the minor triads v s, written v s s_1 in E
            index = {v: i for i, v in enumerate(vertices)}
            rows = [[0] * len(vertices) for _ in vertices]
            for v in vertices:
                for s in triple:
                    rows[index[v]][index[image(compose(compose(v, s), triple[0]))]] += 1
            return rows

        full = biadjacency(elements, lambda g: g)
        quotient = biadjacency(sorted({coset[g] for g in elements}), lambda g: coset[g])
        large, small, _ = bipartite_groups(full, 3)
        return {
            "order": len(group), "even": len(elements),
            "abelian": all(compose(a, b) == compose(b, a) for a in elements for b in elements),
            "complement": complement,
            "corank": len(full) - rank_mod(full, 3),
            "quotient corank": len(quotient) - rank_mod(quotient, 3),
            "pattern 3": one_factor_times(small, large, 3),
            "triads": p_part(large, 3), "notes": p_part(small, 3),
            "generators": " ".join(cycles(s) for s in triple),
        }

    perms = list(itertools.permutations(range(points)))
    one = tuple(range(points))
    inverse = {p: tuple(sorted(range(points), key=lambda i: p[i])) for p in perms}
    involutions = [p for p in perms if p != one and compose(p, p) == one]
    firsts = {tuple(sorted(len(c) for c in cycles(p).split(")") if c)): p for p in involutions}
    seen: set = set()
    tally: Counter = Counter()
    failures = []
    for first in firsts.values():
        for second, third in itertools.combinations(involutions, 2):
            triple = (first, second, third)
            if len(set(triple)) < 3:
                continue
            key = min(tuple(sorted(compose(compose(inverse[p], s), p) for s in triple))
                      for p in perms)
            if key in seen:
                continue
            seen.add(key)
            row = examine(triple, 144)
            if row is None:
                continue
            condition = row["corank"] == row["quotient corank"]
            tally[(row["abelian"], condition, row["complement"], row["pattern 3"])] += 1
            if not row["pattern 3"]:
                failures.append(row)
    print(f"cubic bipartite Cayley graphs by three involutions in S_{points}, order <= 144, "
          f"{len(seen)} triples up to conjugacy")
    print("  (E abelian, corank = corank on the quotient by O^3(E), E has a normal 3-complement, "
          "pattern 3): number")
    for key in sorted(tally):
        print("   ", key, tally[key])
    print("  failures (order, |E|, corank, corank on the quotient, generators):")
    for row in failures:
        print(f"    {row['order']:4d} {row['even']:3d}   {row['corank']} {row['quotient corank']}   "
              f"{row['generators']}   triads {row['triads']}, notes {row['notes']}")

    def on_points(pts: list, f: Callable) -> tuple[int, ...]:
        index = {p: i for i, p in enumerate(pts)}
        return tuple(index[f(*p)] for p in pts)

    plane = [(a, b) for a in range(3) for b in range(3)]
    mirror = on_points(plane, lambda a, b: ((-a) % 3, b))
    x = on_points(plane, lambda a, b: ((a + 1) % 3, b))
    y = on_points(plane, lambda a, b: (a, (b + a) % 3))
    blocks = [(i, j) for i in range(3) for j in range(3)]
    flip = on_points(blocks, lambda i, j: ((-i) % 3, (-j) % 3))
    turn = on_points(blocks, lambda i, j: ((i + 1) % 3, j))
    spin = on_points(blocks, lambda i, j: (i, (j + 1) % 3) if i == 0 else (i, j))
    a5 = [p + (6, 5) for p in [(1, 0, 3, 2, 4), (2, 4, 0, 3, 1), (4, 1, 3, 2, 0)]]
    for name, triple in [
        ("Heisenberg group of order 27, steps x, y", (mirror, compose(mirror, x), compose(mirror, y))),
        ("Heisenberg group of order 27, steps x, y^2",
         (mirror, compose(mirror, x), compose(mirror, compose(y, y)))),
        ("Z/3 wr Z/3 (order 81), steps x, y", (flip, compose(flip, turn), compose(flip, spin))),
        ("A_5 x Z/2, E = A_5", tuple(a5)),
    ]:
        row = examine(triple, 200)
        if row is not None:
            print(f"  {name}: order {row['order']}, corank {row['corank']} "
                  f"(on the quotient {row['quotient corank']}), pattern 3 {row['pattern 3']}; "
                  f"triads {row['triads']}, notes {row['notes']}")


def symbol(bound: int) -> None:
    """Step 1 of `notes/problems/sandpile-conjecture-h.md`: with `z = y - 1`, the symbol
    `b b* - 9` of the note graph (times a power of `y`) is `z^2 (r0 + r1 z + r2 z^2 + ...)` with
    `r0 = 6 r2` modulo 9, `3 | r1` and `r2 = 1` modulo 3, for offsets `0, t, t'` with `t = 1`,
    `t' = 2` modulo 3."""
    pairs = failures = 0
    for third in range(1, bound, 3):
        for other in range(2, bound, 3):
            shift = max(third, other)
            in_y: Counter[int] = Counter()
            for i in (0, third, other):
                for j in (0, third, other):
                    in_y[shift + i - j] += 1
            in_y[shift] -= 9
            in_z = [sum(c * comb(e, k) for e, c in in_y.items()) for k in range(5)]
            r0, r1, r2 = in_z[2:]
            good = (in_z[0] == in_z[1] == 0 and r2 % 3 == 1 and r1 % 3 == 0
                    and (r0 - 6 * r2) % 9 == 0)
            pairs += 1
            failures += not good
    print(f"offsets 0, t, t' with t = 1, t' = 2 mod 3, below {bound}: {pairs} pairs, "
          f"{failures} without the three congruences")


# --- non-cyclic abelian 3-groups (Conjecture H2 of the note) ------------------------------------


def abelian_index(orders: tuple[int, int], x: tuple[int, int]) -> int:
    return (x[0] % orders[0]) * orders[1] + x[1] % orders[1]


def abelian_add(orders: tuple[int, int], x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return ((x[0] + y[0]) % orders[0], (x[1] + y[1]) % orders[1])


def generates(g: tuple[int, int], h: tuple[int, int]) -> bool:
    """`g` and `h` generate `Z/3^i x Z/3^j` (`i, j >= 1`) exactly when they do modulo its
    Frattini subgroup `3P`, that is, when they are independent in `(Z/3)^2`."""
    return (g[0] * h[1] - g[1] * h[0]) % 3 != 0


def abelian_graphs(orders: tuple[int, int], g: tuple[int, int], h: tuple[int, int]):
    """The Haar graph of `P` by offsets `0, g, h` and its two-move multigraph."""
    elements = [(x, y) for x in range(orders[0]) for y in range(orders[1])]
    n = len(elements)
    offsets = [(0, 0), g, h]
    triads = (2 * n, [(abelian_index(orders, r), n + abelian_index(orders, abelian_add(orders, r, c)))
                      for r in elements for c in offsets])
    steps = [abelian_add(orders, offsets[j], (-offsets[i][0], -offsets[i][1]))
             for i in range(3) for j in range(i + 1, 3)]
    notes = (n, [(abelian_index(orders, r), abelian_index(orders, abelian_add(orders, r, s)))
                 for r in elements for s in steps])
    return triads, notes


def h2_shape(m: int, large: list[int], small: list[int]) -> bool:
    """Conjecture H2: triads `(m+1, m, m, m-1, m-1)` then parts in sixes; notes the same tail
    after `(m+1, m, m-1, m-1, m-1)`."""
    head_large, head_small = [m + 1, m, m, m - 1, m - 1], [m + 1, m, m - 1, m - 1, m - 1]
    if large[:5] != head_large or small[:5] != head_small or large[5:] != small[5:]:
        return False
    tail = Counter(large[5:])
    return all(count % 6 == 0 for count in tail.values())


def abelian() -> None:
    cases: list[tuple[tuple[int, int], list[tuple[tuple[int, int], tuple[int, int]]] | None]] = [
        ((3, 3), None),
        ((9, 3), None),
        ((27, 3), [((1, 0), (0, 1)), ((1, 1), (4, 2)), ((1, 0), (2, 1)), ((1, 0), (5, 1))]),
        ((9, 9), [((1, 0), (0, 1)), ((1, 0), (1, 1)), ((1, 2), (4, 1))]),
    ]
    failures = []
    for orders, pairs in cases:
        m = valuation(orders[0] * orders[1], 3)
        if pairs is None:
            elements = [(x, y) for x in range(orders[0]) for y in range(orders[1])]
            pairs = [(g, h) for i, g in enumerate(elements) for h in elements[i + 1:]
                     if generates(g, h)]
        tally: Counter[tuple[tuple[int, ...], tuple[int, ...], bool, bool]] = Counter()
        examples: dict[tuple[tuple[int, ...], tuple[int, ...], bool, bool], tuple] = {}
        for g, h in pairs:
            triads, notes = abelian_graphs(orders, g, h)
            large, small = p_type(*triads, 3), p_type(*notes, 3)
            key = (tuple(large), tuple(small), one_box_more(small, large), h2_shape(m, large, small))
            tally[key] += 1
            examples.setdefault(key, (g, h))
            if not (key[2] and key[3]):
                failures.append((orders, g, h))
        print(f"Z/{orders[0]} x Z/{orders[1]} (m = {m}), {len(pairs)} pairs g, h:")
        for key, count in sorted(tally.items(), key=lambda kv: -kv[1]):
            large, small, box, shape = key
            print(f"  {count:4d} pairs (e.g. g = {examples[key][0]}, h = {examples[key][1]}): "
                  f"triads {list(large)}, notes {list(small)}, one box more: {box}, H2 shape: {shape}")
    print("failures:", failures if failures else "none")


def rank_two(i: int, j: int) -> None:
    """The triads' 3-part for `Z/3^i x Z/3^j` with offsets `0, g, h` (`g`, `h` the standard
    generators), from the presentation of `notes/problems/sandpile-tonnetz.md`, "Towards H₂":
    with `z = h - 1` and `s = g + h - 2`, the triads' module before the relations of the group
    is free of rank two over the power series in `z`, with basis `e1, e2` and

        s e1 = 3 (e2 - e1),    (2 - w) s e2 = -(6 + 3z) e1 + (6 + 3z - 2wz) e2,    w = z / (1 + z).

    The group is the cokernel of `g^(3^i) - 1` on two copies of the group ring of `Z/3^j`,
    where `g = 1 + s - z`. Arithmetic modulo a power of 3 above every part."""
    n1, n2 = 3**i, 3**j
    exponent = i + j + 6
    modulus = 3**exponent

    def mul(a: Matrix, b: Matrix) -> Matrix:
        return [[sum(a[r][t] * b[t][c] for t in range(len(b))) % modulus
                 for c in range(len(b[0]))] for r in range(len(a))]

    def combine(a: Matrix, b: Matrix, scale: int) -> Matrix:
        return [[(x + scale * y) % modulus for x, y in zip(r, t)] for r, t in zip(a, b)]

    def identity(size: int) -> Matrix:
        return [[int(r == c) for c in range(size)] for r in range(size)]

    def inverse(a: Matrix) -> Matrix:
        size = len(a)
        work = [row[:] + unit for row, unit in zip(a, identity(size))]
        for col in range(size):
            pivot = next(r for r in range(col, size) if work[r][col] % 3)
            work[col], work[pivot] = work[pivot], work[col]
            unit_inverse = pow(work[col][col], -1, modulus)
            work[col] = [x * unit_inverse % modulus for x in work[col]]
            for r in range(size):
                if r != col and work[r][col]:
                    factor = work[r][col]
                    work[r] = [(x - factor * y) % modulus for x, y in zip(work[r], work[col])]
        return [row[size:] for row in work]

    one = identity(n2)
    z = [[0] * n2 for _ in range(n2)]  # multiplication by z modulo (1 + z)^n2 - 1
    for col in range(n2 - 1):
        z[col + 1][col] = 1
    for row in range(1, n2):
        z[row][n2 - 1] = -comb(n2, row) % modulus
    w = mul(z, inverse(combine(one, z, 1)))
    unit = inverse(combine([[2 * x for x in row] for row in one], w, -1))
    upper = mul(unit, [[(-6 * a - 3 * b) % modulus for a, b in zip(r, t)] for r, t in zip(one, z)])
    lower = mul(unit, combine([[(6 * a + 3 * b) % modulus for a, b in zip(r, t)]
                               for r, t in zip(one, z)], mul(w, z), -2))
    one_minus_z = combine(one, z, -1)
    g = [[0] * (2 * n2) for _ in range(2 * n2)]
    for r in range(n2):
        for c in range(n2):
            g[r][c] = (one_minus_z[r][c] - 3 * one[r][c]) % modulus
            g[r][n2 + c] = upper[r][c]
            g[n2 + r][c] = 3 * one[r][c]
            g[n2 + r][n2 + c] = (one_minus_z[r][c] + lower[r][c]) % modulus
    power = identity(2 * n2)
    for _ in range(n1):
        power = mul(power, g)
    work = combine(power, identity(2 * n2), -1)
    size = 2 * n2
    found: list[int] = []
    for step in range(size):
        best = min((valuation(work[r][c], 3) if work[r][c] else exponent, r, c)
                   for r in range(step, size) for c in range(step, size))
        v, r, c = best
        if v >= exponent:
            break
        work[step], work[r] = work[r], work[step]
        for row in work:
            row[step], row[c] = row[c], row[step]
        unit_inverse = pow(work[step][step] // 3**v, -1, modulus)
        work[step] = [x * unit_inverse % modulus for x in work[step]]
        for r in range(step + 1, size):
            if work[r][step]:
                factor = work[r][step] // 3**v
                work[r] = [(x - factor * y) % modulus for x, y in zip(work[r], work[step])]
        found.append(v)
    parts = sorted((v for v in found if v > 0), reverse=True)
    m = i + j
    lead = [m + 1, m, m, m - 1, m - 1]
    tail = Counter(parts[5:])
    print(f"Z/{n1} x Z/{n2}, standard generators: 3-part of the triads {parts[:5]}"
          f" then {dict(sorted(tail.items(), reverse=True))}")
    print(f"  leading parts as in Conjecture H₂: {parts[:5] == lead};"
          f" free rank one: {len(found) == size - 1}")


def curve_modules(n: int, modulus: int) -> dict[str, Callable[[int, int], Matrix]]:
    """The three lattices of the normalisation of the notes' curve
    (`notes/problems/sandpile-tonnetz.md`, "The curve is rational"), each modulo `h^n = 1`
    (`n` a power of 3): for each, the function `(a, c) -> ` matrix of `g^a h^c - 1`, of size
    `2n`, modulo `modulus`.

    With `z = h - 1` and `sigma = (g + h - 2) / z`, the ring `B` has basis `1, sigma` over the
    power series in `z`, where `(2 + z) sigma^2 = (6 + z) sigma - 6`, and `g = 1 + z (sigma - 1)`.

    * `B` itself (basis `1, sigma`);
    * the notes' ring: the elements of `B` that are a 3-adic integer modulo `z` (basis `1, z sigma`);
    * the triads' module: those that are a 3-adic multiple of `v = 6 / sigma` modulo `z`
      (basis `z, v`)."""
    Element = list[int]

    def mul(a: Element, b: Element) -> Element:
        out = [0] * n
        for x, ax in enumerate(a):
            if ax:
                for y, by in enumerate(b):
                    out[(x + y) % n] = (out[(x + y) % n] + ax * by) % modulus
        return out

    def add(a: Element, b: Element, scale: int = 1) -> Element:
        return [(x + scale * y) % modulus for x, y in zip(a, b)]

    def times(scale: int, a: Element) -> Element:
        return [scale * x % modulus for x in a]

    one = [1] + [0] * (n - 1)
    zero = [0] * n
    z = add([0, 1] + [0] * (n - 2), one, -1)
    # 1 / (2 + z) = 1 / (1 + h): (1 + h)(1 - h + h^2 - ...) = 2 since h^n = 1 with n odd
    half = pow(2, -1, modulus)
    inverse = [half * (-1) ** k % modulus for k in range(n)]
    slope = mul(add(times(6, one), z), inverse)  # (6 + z) / (2 + z)
    z_slope, z_square = mul(z, slope), mul(mul(z, z), inverse)
    # the matrix of t = z sigma on each basis: entry [row][column], columns the images
    actions = {
        "B": [[zero, times(-6, mul(z, inverse))], [z, z_slope]],
        "notes": [[zero, times(-6, z_square)], [one, z_slope]],
        "triads": [[z_slope, times(6, one)], [times(-1, z_square), zero]],
    }

    def product(a: list[list[Element]], b: list[list[Element]]) -> list[list[Element]]:
        return [[add(mul(a[r][0], b[0][c]), mul(a[r][1], b[1][c])) for c in range(2)] for r in range(2)]

    def operator(t: list[list[Element]]) -> Callable[[int, int], Matrix]:
        g = [[add(add(one, z, -1), t[0][0]), t[0][1]], [t[1][0], add(add(one, z, -1), t[1][1])]]

        def minus_one(a: int, c: int) -> Matrix:
            power, base, left = [[one, zero], [zero, one]], g, a
            while left:
                if left & 1:
                    power = product(power, base)
                base, left = product(base, base), left >> 1
            shift = [int(k == c % n) for k in range(n)]
            power = [[mul(power[r][col], shift) for col in range(2)] for r in range(2)]
            power[0][0], power[1][1] = add(power[0][0], one, -1), add(power[1][1], one, -1)
            out = [[0] * (2 * n) for _ in range(2 * n)]
            for r in range(2):
                for col in range(2):
                    for x in range(n):
                        for y in range(n):
                            out[r * n + (x + y) % n][col * n + x] = power[r][col][y]
            return out

        return minus_one

    return {name: operator(t) for name, t in actions.items()}


def three_adic_parts(matrix: Matrix, exponent: int, right: Matrix | None = None) -> tuple[int, list[int], bool]:
    """Smith form of a square matrix over the 3-adic integers, known modulo `3^exponent`: the
    number of zero invariants, the positive valuations of the others (largest first), and, when
    `right` is given, whether every column of `right` lies in the column span of `matrix`."""
    modulus = 3**exponent
    size = len(matrix)
    work = [row[:] + (right[r][:] if right else []) for r, row in enumerate(matrix)]
    found: list[int] = []
    inside = True
    for step in range(size):
        v, r, c = min((valuation(work[r][c], 3) if work[r][c] else exponent, r, c)
                      for r in range(step, size) for c in range(step, size))
        if v >= exponent - 6:
            break
        work[step], work[r] = work[r], work[step]
        for row in work:
            row[step], row[c] = row[c], row[step]
        unit_inverse = pow(work[step][step] // 3**v, -1, modulus)
        work[step] = [x * unit_inverse % modulus for x in work[step]]
        for r in range(size):
            if r != step and work[r][step]:
                factor = work[r][step] // 3**v
                work[r] = [(x - factor * y) % modulus for x, y in zip(work[r], work[step])]
        if any(x and valuation(x, 3) < v for x in work[step][size:]):
            inside = False
        found.append(v)
    for r in range(len(found), size):
        if any(x and valuation(x, 3) < exponent - 8 for x in work[r][size:]):
            inside = False
    return size - len(found), sorted((v for v in found if v > 0), reverse=True), inside


def normalised(i: int, j: int) -> None:
    """`Z/3^i x Z/3^j`, standard generators: the notes' and the triads' 3-parts as the cokernels
    of `g^(3^i) - 1` on the lattices of `curve_modules`, modulo `h^(3^j) = 1`."""
    n = 3**j
    exponent = i + j + 14
    types = {name: three_adic_parts(minus_one(3**i, 0), exponent)[:2]
             for name, minus_one in curve_modules(n, 3**exponent).items()}
    m = i + j
    print(f"Z/{3**i} x Z/{n}, standard generators (free rank, 3-part):")
    for name, (free, parts) in types.items():
        print(f"  {name:6s} {free}  {parts}")
    tail = types["B"][1][4:]
    print(f"  B leads with (m, m, m-1, m-1): {types['B'][1][:4] == [m, m, m - 1, m - 1]};"
          f" triads = (m+1, m, m, m-1, m-1) + B's tail: {types['triads'][1] == [m + 1, m, m, m - 1, m - 1] + tail};"
          f" notes = (m+1, m, m-1, m-1, m-1) + B's tail: {types['notes'][1] == [m + 1, m, m - 1, m - 1, m - 1] + tail}")


def log3_index(cols: list[list[int]], nrows: int, mod: int) -> int:
    """`log_3` of the index in `Z^nrows` of the lattice spanned by `cols` and `mod Z^nrows`
    (`mod` a power of 3), by a 3-adic Smith normal form modulo `mod`."""
    work = [[c[i] % mod for c in cols] for i in range(nrows)]
    ncols, total, top = len(cols), 0, valuation(mod, 3)
    for step in range(nrows):
        best = None
        for i in range(step, nrows):
            row = work[i]
            for j in range(step, ncols):
                if row[j]:
                    v = valuation(row[j], 3)
                    if best is None or v < best[0]:
                        best = (v, i, j)
                        if v == 0: break
            if best and best[0] == 0: break
        if best is None:
            total += top * (nrows - step); break
        v, i, j = best
        work[step], work[i] = work[i], work[step]
        for row in work: row[step], row[j] = row[j], row[step]
        inv = pow(work[step][step] // 3**v, -1, mod)
        work[step] = [x * inv % mod for x in work[step]]
        for i2 in range(step + 1, nrows):
            f = work[i2][step]
            if f:
                f //= 3**v
                work[i2] = [(a - f * b) % mod for a, b in zip(work[i2], work[step])]
        for j2 in range(step + 1, ncols):
            f = work[step][j2]
            if f:
                f //= 3**v
                for row in work[step:]:
                    row[j2] = (row[j2] - f * row[step]) % mod
        total += min(v, top)
    return total


def connecting_one(orders: tuple[int, int], g: tuple[int, int], h: tuple[int, int], rmax: int) -> None:
    triads, notes = abelian_graphs(orders, g, h)
    N2, _ = triads; n = N2 // 2
    LG = laplacian(*triads); LH = laplacian(*notes)
    B = [[LG[a][n + b] for b in range(n)] for a in range(n)]
    c = n - rank_mod(B, 3)
    print(f"Z/{orders[0]} x Z/{orders[1]}, g={g}, h={h}: n={n}, c={c}")
    for r in range(1, rmax + 1):
        mod = 3 ** (r + 1)
        colsG = [[LG[i][j] for i in range(N2)] for j in range(N2)] + \
                [[3**r if i == j else 0 for i in range(N2)] for j in range(N2)]
        colsH = [[LH[i][j] for i in range(n)] for j in range(n)] + \
                [[3**r if i == j else 0 for i in range(n)] for j in range(n)]
        tG = log3_index(colsG, N2, mod); tH = log3_index(colsH, n, mod)
        up = [[(3**(r-1) if i == n + j else 0) for i in range(N2)] for j in range(n)]
        tG2 = log3_index(colsG + up, N2, mod)
        print(f"  r = {r}: d_r - c = {tG - tH}, rank of the classes (p, 0, 0): {tG - tG2}")


def connecting() -> None:
    """Towards H2 (note, 5): the rank `d_r` of the connecting map, through
    `d_r - c = log_3 |K(G)[3^r]| - log_3 |K(H)[3^r]|`, and the rank of its classes `(p, 0, 0)`,
    whose images are the elements `3^(r-1) up(p)` of the triads' cokernel modulo `3^r`."""
    for orders, g, h, rmax in [((3, 3), (1, 0), (0, 1), 4), ((9, 3), (1, 0), (0, 1), 5),
                               ((9, 3), (1, 0), (2, 1), 5), ((9, 9), (1, 0), (0, 1), 6)]:
        connecting_one(orders, g, h, rmax)


def torus_relations(a: int) -> tuple[tuple[int, int], int]:
    """The group `Z[w]/(1 - w)^a` (`w` a cube root of unity) with offsets `0, 1, 1 + w`: the
    relation `g^A h^C = 1` that goes with `h^n = 1`, as `((A, C), n)`. For even `a` it is the
    square group with its standard generators."""
    half = a // 2
    return ((3**half, 0), 3**half) if a % 2 == 0 else ((3**half, 3**half), 3 ** (half + 1))


def torus(top: int) -> None:
    """The Tonnetz torus `Z[w]/(1 - w)^a`, `a = 1 .. top` (`notes/problems/sandpile-h2-torus.md`):
    the 3-parts of the three lattices, against the step the note proves (every part one more,
    and `2 (d' - d)` new parts equal to 1), and whether three times the relations of size `a`
    lie in those of size `a + 1` (which is what gives that step)."""
    def reach(a: int) -> int:
        return 3 ** (a // 2) * (1 if a % 2 == 0 else 2)

    exponent = top + 16
    modulus = 3**exponent
    previous: dict[str, list[int]] = {}
    for a in range(1, top + 1):
        (first, second), n = torus_relations(a)
        modules = curve_modules(n, modulus)
        print(f"a = {a}: Z[w]/(1 - w)^{a}, {3**a} notes")
        for name, minus_one in modules.items():
            free, parts, _ = three_adic_parts(minus_one(first, second), exponent)
            line = f"  {name:6s} free {free}, parts {dict(sorted(Counter(parts).items(), reverse=True))}"
            if name in previous:
                step = sorted([p + 1 for p in previous[name]] + [1] * (2 * (reach(a) - reach(a - 1))),
                              reverse=True)
                line += f"; the step from a = {a - 1}: {parts == step}"
            previous[name] = parts
            if a < top:
                (next_first, next_second), next_n = torus_relations(a + 1)
                above = curve_modules(next_n, modulus)[name]
                target = above(next_first, next_second)
                # generators of the relations of size a, read modulo h^next_n = 1
                inside = all(
                    three_adic_parts(target, exponent, [[3 * x % modulus for x in row] for row in above(p, q)])[2]
                    for p, q in ((first, second), (0, n)))
                line += f"; 3 x relations inside those of a = {a + 1}: {inside}"
            print(line)


def torus_two_steps(top: int) -> None:
    """The Tonnetz torus, two steps at once (`notes/problems/sandpile-h2-torus.md`, §5): whether
    nine times the relations of size `a` lie in those of size `a + 2`, for the three lattices.
    For the notes it fails at even `a`, so the step from even `a` cannot be had through the
    natural map `Q_(a+2) -> Q_a` either."""
    exponent = top + 18
    modulus = 3**exponent
    for a in range(1, top - 1):
        (first, second), n = torus_relations(a)
        (next_first, next_second), next_n = torus_relations(a + 2)
        line = f"a = {a}:"
        for name in ("B", "notes", "triads"):
            above = curve_modules(next_n, modulus)[name]
            target = above(next_first, next_second)
            inside = all(
                three_adic_parts(target, exponent, [[9 * x % modulus for x in row] for row in above(p, q)])[2]
                for p, q in ((first, second), (0, n)))
            line += f"  {name} {inside}"
        print(line + "  (9 x relations of size a inside those of size a + 2)")


def solve_mod(cols: Matrix, target: list[int], modulus: int) -> list[int] | None:
    """A solution `y` of `sum y_j cols_j = target` modulo `modulus` (a power of 3), or `None`."""
    rows, k = len(target), len(cols)
    work = [[cols[j][i] % modulus for j in range(k)] + [target[i] % modulus] for i in range(rows)]
    transform = [[int(i == j) for j in range(k)] for i in range(k)]
    pivots: list[int] = []
    for step in range(min(rows, k)):
        entries = [(valuation(work[i][j], 3), i, j) for i in range(step, rows)
                   for j in range(step, k) if work[i][j]]
        if not entries:
            break
        v, i, j = min(entries)
        work[step], work[i] = work[i], work[step]
        for row in work:
            row[step], row[j] = row[j], row[step]
        for row in transform:
            row[step], row[j] = row[j], row[step]
        unit = pow(work[step][step] // 3**v, -1, modulus)
        work[step] = [x * unit % modulus for x in work[step]]
        for i2 in range(rows):
            if i2 != step and work[i2][step]:
                f = work[i2][step] // 3**v
                work[i2] = [(a - f * b) % modulus for a, b in zip(work[i2], work[step])]
        for j2 in range(step + 1, k):
            f = work[step][j2] // 3**v
            if f:
                for row in work:
                    row[j2] = (row[j2] - f * row[step]) % modulus
                for row in transform:
                    row[j2] = (row[j2] - f * row[step]) % modulus
        pivots.append(v)
    reduced = [0] * k
    for i, v in enumerate(pivots):
        if work[i][k] % 3**v:
            return None
        reduced[i] = work[i][k] // 3**v
    if any(work[i][k] % modulus for i in range(len(pivots), rows)):
        return None
    return [sum(transform[i][j] * reduced[j] for j in range(k)) % modulus for i in range(k)]


class TorusRing:
    """`𝔹` modulo `h^n − 1` and `3^exponent`: pairs `(P₀, P₁)` meaning `P₀ + P₁σ`, each a
    polynomial in `h` modulo `h^n − 1`, with `(2 + z)σ² = (6 + z)σ − 6` (`curve_modules`)."""

    def __init__(self, n: int, exponent: int) -> None:
        self.n, self.modulus = n, 3**exponent
        half = pow(2, -1, self.modulus)
        z = [self.modulus - 1, 1] + [0] * (n - 2)
        self.inverse = [half * (-1) ** k % self.modulus for k in range(n)]  # 1 / (2 + z)
        self.slope = self.pmul([(6 + x) % self.modulus if k == 0 else x for k, x in enumerate(z)], self.inverse)
        self.z = (z, [0] * n)
        self.g = self.add(self.const(1), self.mul(self.z, self.add(self.sigma(), self.const(1), -1)))
        power, steps = self.g, 0
        while power != self.const(1):
            power, steps = self.power(power, 3), steps + 1
        self.g_inverse = self.power(self.g, 3**steps - 1)

    def pmul(self, a: list[int], b: list[int]) -> list[int]:
        out = [0] * self.n
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[(i + j) % self.n] = (out[(i + j) % self.n] + x * y) % self.modulus
        return out

    def mul(self, a, b):
        square = self.pmul(a[1], b[1])
        first = [(x - 6 * y) % self.modulus for x, y in zip(self.pmul(a[0], b[0]), self.pmul(square, self.inverse))]
        second = [(x + y + w) % self.modulus for x, y, w in
                  zip(self.pmul(a[0], b[1]), self.pmul(a[1], b[0]), self.pmul(square, self.slope))]
        return (first, second)

    def add(self, a, b, scale: int = 1):
        return tuple([(x + scale * y) % self.modulus for x, y in zip(p, q)] for p, q in zip(a, b))

    def const(self, c: int):
        return ([c % self.modulus] + [0] * (self.n - 1), [0] * self.n)

    def h(self, k: int):
        p = [0] * self.n
        p[k % self.n] = 1
        return (p, [0] * self.n)

    def sigma(self):
        return ([0] * self.n, [1] + [0] * (self.n - 1))

    def power(self, a, e: int):
        out = self.const(1)
        while e:
            if e & 1:
                out = self.mul(out, a)
            a, e = self.mul(a, a), e >> 1
        return out

    def geometric(self, base, count: int):
        total, term = self.const(0), self.const(1)
        for _ in range(count):
            total, term = self.add(total, term), self.mul(term, base)
        return total

    def over_z(self, x: int, y: int):
        """`(g^f − 1)/z` for `f = x + yω`, read as `g^(x − y) h^y` (any signs)."""
        a, c = x - y, y
        hz = self.geometric(self.h(1), c) if c >= 0 else self.add(
            self.const(0), self.mul(self.h(c), self.geometric(self.h(1), -c)), -1)
        step = self.add(self.sigma(), self.const(1), -1)  # (g − 1)/z
        if a >= 0:
            return self.add(self.mul(self.h(c), self.mul(step, self.geometric(self.g, a))), hz)
        inner = self.add(hz, self.mul(step, self.geometric(self.g, -a)), -1)
        return self.mul(self.power(self.g_inverse, -a), inner)

    def matrix(self, a) -> Matrix:
        """columns: `a` times the basis `h^k`, `h^k σ`"""
        return [sum(self.mul(a, self.mul(self.h(k), s)), []) for s in (self.const(1), self.sigma())
                for k in range(self.n)]


def o_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]


def o_pi_valuation(a: tuple[int, int], cap: int) -> int:
    """valuation at `π = 1 − ω` of `a ∈ O`, at most `cap`"""
    v = 0
    while v < cap and (a[0] + a[1]) % 3 == 0:
        third = (a[0] + a[1]) // 3
        a, v = (a[0] - third, third), v + 1
    return v


def o_mod_pi_power(a: tuple[int, int], k: int) -> tuple[int, ...]:
    """the `π`-adic digits (0, 1, 2) of `a` modulo `π^k`"""
    digits = []
    for _ in range(k):
        d = (a[0] + a[1]) % 3
        digits.append(d)
        a = (a[0] - d, a[1])
        third = (a[0] + a[1]) // 3
        a = (a[0] - third, third)
    return tuple(digits)


def torus_coordinates(top: int) -> None:
    """The Tonnetz torus at odd levels `b ≤ top` (`notes/problems/sandpile-h2-torus.md`, §4″): in the
    coordinates `(c̄·e₁, c̄·e₂)` of `S = I_b'/zI_b'`, the classes of `3^r x_k'` of level `b − r`
    span `O(λ^r, o) + (0, π^r)` with `o ≡ −π^(r−1)` (odd `r`) or `0` (even `r`) after scaling the
    first coordinate to `π^r`; the class `(P, q)` of `3^b` has `v(P) = b` and `v(πq + P) = b`;
    and `3 ∈ I_1'`."""
    exponent = 3 * top + 8
    modulus = 3**exponent
    centred = lambda u: u - modulus if u > modulus // 2 else u
    pi, omega = (1, -1), (0, 1)

    def pi_power(k: int) -> tuple[int, int]:
        out = (1, 0)
        for _ in range(k):
            out = o_mul(out, pi)
        return out

    level_one = TorusRing(3, exponent)
    gens = [level_one.over_z(*pi_power(1)), level_one.over_z(*o_mul(omega, pi_power(1)))]
    print(f"3 in I_1': {solve_mod(level_one.matrix(gens[0]) + level_one.matrix(gens[1]), sum(level_one.const(3), []), modulus) is not None}")
    for b in range(3, top + 1, 2):
        (first, second), n = torus_relations(b)
        ring = TorusRing(n, exponent)
        relations = ring.matrix(ring.add(ring.mul(ring.power(ring.g, first), ring.h(second)), ring.const(1), -1))
        e = pi_power(b)
        x1, x2 = ring.over_z(*e), ring.over_z(*o_mul(omega, e))
        omega_acts = ring.add(ring.const(1), ring.sigma(), -1)  # its value is ω
        basis = [sum(t, []) for t in (x1, ring.mul(omega_acts, x1), x2, ring.mul(omega_acts, x2))]

        def coordinates(element) -> tuple[tuple[int, int], tuple[int, int]]:
            y = solve_mod(basis + relations, sum(element, []), modulus)
            assert y is not None
            p, q = (centred(y[0]), centred(y[1])), (centred(y[2]), centred(y[3]))
            big = o_mul(omega, q)
            return (p[0] + big[0], p[1] + big[1]), q

        good = True
        for r in range(1, b):
            level = pi_power(b - r)
            rows = [coordinates(ring.add(ring.const(0), ring.over_z(*f), 3**r)) for f in (level, o_mul(omega, level))]
            (p1, q1), (p2, q2) = rows
            # p2 = ω p1 exactly; the second generator is (0, q2 − ω q1)
            tau = o_pi_valuation((q2[0] - o_mul(omega, q1)[0], q2[1] - o_mul(omega, q1)[1]), b)
            # q₁ π^r / p₁ = q₁ conj(p₁) / (unit · conj(π)^r), with norm(p₁) = 3^r · unit
            conj = (p1[0] - p1[1], -p1[1])
            unit = (p1[0] ** 2 - p1[0] * p1[1] + p1[1] ** 2) // 3**r
            normal = o_mul(q1, conj)
            normal = (normal[0] * pow(unit, -1, modulus) % modulus, normal[1] * pow(unit, -1, modulus) % modulus)
            for _ in range(r):  # divide by conj(π) = 3 / π
                normal = o_mul(normal, pi)
                assert normal[0] % 3 == 0 and normal[1] % 3 == 0
                normal = (normal[0] // 3, normal[1] // 3)
            want = (0,) * r if r % 2 == 0 else (0,) * (r - 1) + (2,)
            ok = tau == r and o_mod_pi_power(normal, r) == want
            good &= ok
        P, q = coordinates(ring.const(3**b))
        top_ok = (o_pi_valuation(P, b + 2) == b
                  and o_pi_valuation((P[0] + o_mul(pi, q)[0], P[1] + o_mul(pi, q)[1]), b + 2) == b)
        print(f"b = {b}: S_r of the predicted shape for r = 1, …, {b - 1}: {good}; "
              f"the class of 3^b: v(P) = b and v(πq + P) = b: {top_ok}")


def lattice_graphs(lattice: tuple[int, int, int]):
    """The triads' and notes' graphs of `Z^2/L`, `L` with Hermite basis `(A, 0), (B, C)`,
    with `g, h` the images of `(1, 0), (0, 1)`: `abelian_graphs` for any generating pair."""
    big_a, big_b, big_c = lattice

    def reduce(x: int, y: int) -> tuple[int, int]:
        k = y // big_c
        return ((x - k * big_b) % big_a, y - k * big_c)

    elements = [(x, y) for x in range(big_a) for y in range(big_c)]
    index = {e: i for i, e in enumerate(elements)}
    n = len(elements)
    offsets = [(0, 0), (1, 0), (0, 1)]
    triads = (2 * n, [(index[r], n + index[reduce(r[0] + c[0], r[1] + c[1])])
                      for r in elements for c in offsets])
    steps = [(offsets[j][0] - offsets[i][0], offsets[j][1] - offsets[i][1])
             for i in range(3) for j in range(i + 1, 3)]
    notes = (n, [(index[r], index[reduce(r[0] + t[0], r[1] + t[1])]) for r in elements for t in steps])
    return triads, notes


def eisenstein_valuation(x: int, y: int) -> int:
    """The `pi`-adic valuation of `x + y(1 + w)` in `Z[w]`, `pi = 1 - w` (nonzero argument)."""
    a, b = x + y, y   # a + b w
    v = 0
    while (a + b) % 3 == 0:   # divisible by pi: (a + b w) / (1 - w) = ((2a - b) + (a + b) w) / 3
        a, b = (2 * a - b) // 3, (a + b) // 3
        v += 1
    return v


def hermite_lattices(size: int) -> list[tuple[int, int, int]]:
    """The lattices of index `size` (a power of 3) in `Z^2`, in Hermite form `(A, B, C)`."""
    found, big_a = [], 1
    while big_a <= size:
        found += [(big_a, big_b, size // big_a) for big_b in range(big_a)]
        big_a *= 3
    return found


def pairs(top: int) -> None:
    """Item f, `notes/problems/sandpile-h2-pairs.md`: for every non-cyclic lattice of relations
    of index 3^n, n <= top, the triads' and notes' 3-parts are those of the torus level
    m = v(L) (the valuation of `L` in `Z[w]`) with every part increased by n - m."""
    torus_types: dict[int, tuple[list[int], list[int]]] = {}
    failures = []
    for n in range(2, top + 1):
        for lattice in hermite_lattices(3**n):
            big_a, big_b, big_c = lattice
            if big_a % 3 or big_b % 3 or big_c % 3:
                continue   # cyclic group
            m = min(eisenstein_valuation(big_a, 0), eisenstein_valuation(big_b, big_c))
            triads, notes = lattice_graphs(lattice)
            found = (p_type(*triads, 3), p_type(*notes, 3))
            if m == n:
                torus_types[m] = found
            base = torus_types[m]
            predicted = ([x + n - m for x in base[0]], [x + n - m for x in base[1]])
            ok = predicted == found and one_box_more(found[1], found[0])
            if not ok:
                failures.append(lattice)
            print(f"n = {n}, L = {lattice}, m = {m}: triads {found[0]}, notes {found[1]}, "
                  f"as level {m} raised by {n - m}: {ok}", flush=True)
    print("failures:", failures if failures else "none")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="12 and 24 notes")
    parser.add_argument("--survey", type=int, metavar="N", help="every shape of every note clock up to N")
    parser.add_argument("--double", type=int, metavar="N", help="N random k-regular bipartite graphs")
    parser.add_argument("--factor", type=int, metavar="N", help="pattern 3 against its proof")
    parser.add_argument("--hard", type=int, metavar="A", help="the finite check on 3^A notes")
    parser.add_argument("--symbol", type=int, metavar="N", help="the congruences behind Conjecture H")
    parser.add_argument("--rank-two", type=int, nargs=2, metavar=("I", "J"),
                        help="the triads' 3-part for Z/3^I x Z/3^J by the two-by-two presentation")
    parser.add_argument("--normalised", type=int, nargs=2, metavar=("I", "J"),
                        help="notes and triads of Z/3^I x Z/3^J inside the normalised ring")
    parser.add_argument("--torus", type=int, metavar="A",
                        help="the Tonnetz torus Z[w]/(1 - w)^a, a up to A: types and the step")
    parser.add_argument("--torus-two-steps", type=int, metavar="A",
                        help="the Tonnetz torus: nine times the relations of size a in those of size a + 2")
    parser.add_argument("--torus-coordinates", type=int, metavar="B",
                        help="the Tonnetz torus at odd levels up to B: the notes against the triads")
    parser.add_argument("--pairs", type=int, metavar="N",
                        help="every generating pair of a non-cyclic 3-group of order up to 3^N")
    parser.add_argument("--counter", action="store_true", help="where pattern 3 fails or holds")
    parser.add_argument("--cayley", type=int, nargs="?", const=6, metavar="N",
                        help="Conjecture C on cubic Cayley graphs of subgroups of S_N (default 6)")
    parser.add_argument("--abelian", action="store_true", help="non-cyclic abelian 3-groups (H2)")
    parser.add_argument("--connecting", action="store_true", help="H2: the rank of the connecting map")
    args = parser.parse_args()
    if args.table:
        table()
    if args.survey:
        survey(args.survey)
    if args.double:
        double(args.double)
    if args.factor:
        factor(args.factor)
    if args.hard:
        hard(args.hard)
    if args.symbol:
        symbol(args.symbol)
    if args.rank_two:
        rank_two(*args.rank_two)
    if args.normalised:
        normalised(*args.normalised)
    if args.torus:
        torus(args.torus)
    if args.torus_two_steps:
        torus_two_steps(args.torus_two_steps)
    if args.torus_coordinates:
        torus_coordinates(args.torus_coordinates)
    if args.pairs:
        pairs(args.pairs)
    if args.counter:
        counter()
    if args.cayley:
        cayley(args.cayley)
    if args.abelian:
        abelian()
    if args.connecting:
        connecting()
    if not (args.table or args.survey or args.double or args.factor or args.hard or args.symbol
            or args.counter or args.cayley or args.abelian or args.rank_two or args.normalised or args.torus
            or args.connecting or args.torus_two_steps or args.torus_coordinates or args.pairs):
        parser.print_help()


if __name__ == "__main__":
    main()
