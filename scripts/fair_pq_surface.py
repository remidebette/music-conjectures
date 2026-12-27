"""The loops of a set of squares as the boundary of a surface, for Cay(Z_p x| Z_q; n, c).

The setting and the squares are those of scripts/fair_pq_crystal.py and of
notes/problems/gillibert-fair-traversal.md ("Groups of order pq"). Glue a disc on every coset of
<c> (its boundary is the cycle of c through the coset) and a disc on every square exchanged
(its boundary is the closed walk of the square), along the edges of c given up. The result is a
surface, and its boundary is the set of loops. So a piece of it with one loop can be told from
the piece alone ("A surface whose boundary is the loops" in the note):

  * a tree of squares is a disc: one loop;
  * a square that meets a tree in two cosets, the other two being outside, closes a band. Colour
    the cosets of the tree so that the colour changes along every side of a square. The band is
    twisted when the new square does not agree with the colours (two corners on one side with
    the same colour, or two opposite corners with different colours), and then all is one loop;
    otherwise the count of loops does not go down by two;
  * the *twisted ring*: (q - 1)/2 squares of the levels j, j + 2, ..., each joined to the next
    by opposite corners, and one square of the level j + q - 2 that joins the last one to the
    first by two corners on one side. It follows the relation "the q directions add up to 0",
    of odd length, so it is twisted: 3(q + 1)/2 cosets in one loop;
  * pieces with one loop each, joined in the way of a tree at single cosets, give one loop.

Usage:
    python3 scripts/fair_pq_surface.py twist Q LO HI
        for every prime p = 1 mod Q with LO <= p < HI and every r of order Q (one of r, 1/r):
        the tree grown outwards (fair_pq_crystal.py), then every square with exactly two corners
        in the tree that can be exchanged; the count of loops against the rule of the colours.
    python3 scripts/fair_pq_surface.py rings Q LO HI [SEED]
        the same cases, three times each: squares and twisted rings added at random, each
        meeting what is there in exactly one coset; the loops are counted at the end.
    python3 scripts/fair_pq_surface.py repair Q LO HI
        the same cases: the rule `grow` of fair_pq_crystal.py, and where it ends with several
        loops, changes of one square, or of two squares that share a coset (each put in or
        taken out), as long as one lowers the number of loops.

    python3 scripts/fair_pq_surface.py walk Q LO HI [SEED]
        the same cases: the tree grown outwards, then only steps whose effect is known. A coset
        in no square is a *hole*. (a) A square with one corner covered and three holes is put
        in, when the number of holes is odd. (b) A square with two corners covered and two
        holes is put in when it lowers the number of loops by two (a twisted band). (c) A hole
        moves: an end square (three of its cosets in no other square) is taken off and a
        square through the hole, two of the cosets set free and a covered coset is put in;
        the third coset set free is the new hole. (d) An end square is taken off, when no hole
        can move and now and then. (c) and (d) are drawn at random, 2000 at most.

What it shows:
    twist 5 11 400     429 squares, 206 of them twisted, the rule right for all
    twist 7 29 300     466 squares, 218 twisted, right for all
    rings 5 11 300     90 trees of squares and rings, one loop on what is covered in 90
    rings 7 29 300     81 trees, one loop in 81
    repair 5 11 2000   146 cases, 64 with several loops after `grow`, one loop after the
                       changes in 64, all within 2(pq - 1)/(q + 1) edges of n
    repair 7 29 700    60 cases, 19 with several loops, one loop after the changes in 19, all
                       within that bound
    repair 11 23 700   60 cases, 8 with several loops, one loop after the changes in 8: 7 within
                       that bound (p = 23 ends one edge over it), all within (pq - 1)/2
    walk 5 11 1000     80 cases, one loop at the end in 76
    walk 7 29 700      60 cases, one loop at the end in 58
`repair` and `walk` are searches, not rules: they say that nothing was found to stand in the
way, and that holes move freely enough to meet in pairs.
"""

import random
import sys

from fair_pq_crystal import Factor, cases, grow, tree


def labels(f):
    """(the loop of every element, the number of loops), or (None, 0) off a 2-factor."""
    p, q = f.p, f.q
    near = [[] for _ in range(p * q)]
    for a in range(p):
        for k in range(q):
            if not f.cut[a][k]:
                u, v = a * q + k, a * q + (k + 1) % q
                near[u].append(v)
                near[v].append(u)
    for a, k in f.taken:
        u, v = a * q + k, ((a + f.powers[k]) % p) * q + k
        near[u].append(v)
        near[v].append(u)
    if any(len(x) != 2 for x in near):
        return None, 0
    label = [-1] * (p * q)
    count = 0
    for start in range(p * q):
        if label[start] >= 0:
            continue
        before, here = -1, start
        while label[here] < 0:
            label[here] = count
            a, b = near[here]
            before, here = here, (a if a != before else b)
        count += 1
    return label, count


def twist(q, lo, hi):
    total = twisted = right = 0
    for p, r in cases(q, lo, hi):
        f, squares = tree(p, q, r)
        colour = [None] * p
        colour[0] = 0
        for b, k in squares:
            corners = f.corners(b, k)
            i = next(i for i in range(4) if colour[corners[i]] is not None)
            for j in range(4):
                colour[corners[j]] = colour[corners[i]] ^ ((i + j) & 1)
        base = f.loops()
        for b in range(p):
            for k in range(q):
                corners = f.corners(b, k)
                inside = [i for i in range(4) if colour[corners[i]] is not None]
                if len(inside) != 2 or not f.fits(b, k):
                    continue
                i, j = inside
                odd = (colour[corners[i]] ^ colour[corners[j]]) != ((j - i) & 1)
                f.exchange(b, k)
                after = f.loops()
                f.exchange(b, k, on=False)
                total += 1
                twisted += odd
                right += (after == base - 2) == odd
    print(f"q = {q}, {lo} <= p < {hi}: {total} squares with two corners in the tree, "
          f"{twisted} twisted, the rule right for {right}")


def ring(f, b, j):
    """The squares of the twisted ring through the coset b that starts with the level j."""
    q, p = f.q, f.p
    out, x = [], b
    for i in range((q - 1) // 2):
        k = (j + 2 * i) % q
        out.append((x, k))
        x = (x + f.powers[k] + f.powers[(k + 1) % q]) % p
    k = (j + q - 2) % q
    assert (x + f.powers[(k + 1) % q]) % p == b
    out.append((x, k))
    return out


def cosets(f, squares):
    return {c for b, k in squares for c in f.corners(b, k)}


def rings(q, lo, hi, seed):
    random.seed(seed)
    runs = good = 0
    for p, r in cases(q, lo, hi):
        for _ in range(3):
            f = Factor(p, q, r)
            inside = {0}
            for _ in range(4 * p):
                a = random.choice(sorted(inside))
                if random.random() < 0.5:
                    block = [random.choice(list(f.through(a)))]
                else:
                    j = random.randrange(q)
                    at = random.choice(sorted(cosets(f, ring(f, 0, j))))
                    block = ring(f, (a - at) % p, j)
                new = cosets(f, block)
                if len(new) != 3 * len(block) + (len(block) == 1) or len(new & inside) != 1:
                    continue
                if not all(f.fits(b, k) for b, k in block):
                    continue
                for b, k in block:
                    f.exchange(b, k)
                inside |= new
            runs += 1
            good += f.loops() == p - len(inside) + 1
    print(f"q = {q}, {lo} <= p < {hi}: {runs} trees of squares and twisted rings, "
          f"one loop on what is covered in {good}")


def toggle(f, present, square):
    if square in present:
        f.exchange(*square, on=False)
        present.discard(square)
        return True
    if f.fits(*square):
        f.exchange(*square)
        present.add(square)
        return True
    return False


def lower(f, present, loops):
    """One change of one or two squares that lowers the number of loops; the new number."""
    q = f.q
    label, _ = labels(f)
    for b in range(f.p):
        for k in range(q):
            first = (b, k)
            corners = f.corners(b, k)
            met = {label[c * q + k] for c in corners} | {label[c * q + (k + 1) % q] for c in corners}
            if len(met) < 2:
                continue
            around = [t for c in corners for t in f.through(c) if t != first]
            if toggle(f, present, first):
                after = labels(f)[1]
                if 0 < after < loops:
                    return after
                for second in around:
                    if toggle(f, present, second):
                        after = labels(f)[1]
                        if 0 < after < loops:
                            return after
                        toggle(f, present, second)
                toggle(f, present, first)
            else:
                for second in around:
                    if second in present:
                        toggle(f, present, second)
                        if toggle(f, present, first):
                            after = labels(f)[1]
                            if 0 < after < loops:
                                return after
                            toggle(f, present, first)
                        toggle(f, present, second)
    return loops


def repair(q, lo, hi):
    total = several = one = within = 0
    for p, r in cases(q, lo, hi):
        total += 1
        f, squares, _, loops = grow(p, q, r)
        if loops == 1:
            continue
        several += 1
        present = set(squares)
        start = loops
        while loops > 1:
            after = lower(f, present, loops)
            if after == loops:
                break
            loops = after
        assert f.loops() == loops
        if loops == 1:
            one += 1
            within += len(f.taken) - 1 <= 2 * (p * q - 1) // (q + 1)
            assert len(f.taken) - 1 <= (p * q - 1) // 2
        print(f"p = {p}, r = {r}: {start} loops after grow, {loops} after the changes, "
              f"{len(f.taken)} edges of n", flush=True)
    print(f"q = {q}, {lo} <= p < {hi}: {total} cases, {several} with several loops after grow, "
          f"one loop after the changes in {one}, of which {within} within 2(pq - 1)/(q + 1) "
          f"edges of n and all within (pq - 1)/2")


def walk_one(p, q, r, rng, most=2000):
    """(holes left by the tree, holes at the end, loops at the end)."""
    f, squares = tree(p, q, r)
    present = set(squares)
    on = [set() for _ in range(p)]  # the squares through every coset
    for square in present:
        for c in f.corners(*square):
            on[c].add(square)
    holes = {a for a in range(p) if not on[a]}
    start = len(holes)
    banned = set()

    def put(square):
        f.exchange(*square)
        present.add(square)
        for c in f.corners(*square):
            on[c].add(square)
            holes.discard(c)

    def take(square):
        f.exchange(*square, on=False)
        present.discard(square)
        for c in f.corners(*square):
            on[c].discard(square)
            if not on[c]:
                holes.add(c)

    def is_end(square):
        return sum(len(on[c]) == 1 for c in f.corners(*square)) == 3

    def fill():
        changed = True
        while changed and holes:
            changed = False
            for z in sorted(holes):
                if z not in holes:
                    continue
                for square in f.through(z):
                    covered = sum(bool(on[c]) for c in f.corners(*square))
                    if covered not in (1, 2) or not f.fits(*square):
                        continue
                    if covered == 1:
                        if len(holes) % 2 and square not in banned:
                            put(square)
                            changed = True
                            break
                    else:
                        before = f.loops()
                        put(square)
                        if f.loops() == before - 2:
                            changed = True
                            break
                        take(square)

    def moves(z):
        for square in f.through(z):
            corners = f.corners(*square)
            free = [c for c in corners if c != z and len(on[c]) == 1]
            for i, a in enumerate(free):
                for b in free[i + 1:]:
                    (end,) = on[a]
                    if on[b] != {end} or not is_end(end):
                        continue
                    (third,) = [c for c in corners if c not in (z, a, b)]
                    if on[third] and on[third] != {end}:
                        yield end, square

    fill()
    for _ in range(most):
        if not holes:
            break
        choices = [m for z in sorted(holes) for m in moves(z)]
        if not choices or rng.random() < 0.002:
            end = rng.choice([s for s in sorted(present) if is_end(s)])
            take(end)
            banned.clear()
            banned.add(end)
        else:
            end, square = rng.choice(choices)
            take(end)
            put(square if f.fits(*square) else end)
        fill()
    return start, len(holes), f.loops()


def walk(q, lo, hi, seed):
    rng = random.Random(seed)
    total = one = 0
    for p, r in cases(q, lo, hi):
        start, left, loops = walk_one(p, q, r, rng)
        total += 1
        one += loops == 1
        print(f"p = {p}, r = {r}: {start} holes after the tree, {left} at the end, {loops} loops",
              flush=True)
    print(f"q = {q}, {lo} <= p < {hi}: {total} cases, one loop at the end in {one}")


def main():
    modes = {"twist": twist, "rings": rings, "repair": repair, "walk": walk}
    if len(sys.argv) not in (5, 6) or sys.argv[1] not in modes:
        sys.exit(__doc__)
    q, lo, hi = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if sys.argv[1] in ("rings", "walk"):
        modes[sys.argv[1]](q, lo, hi, int(sys.argv[5]) if len(sys.argv) == 6 else 1)
    else:
        modes[sys.argv[1]](q, lo, hi)


if __name__ == "__main__":
    main()
