"""Tours of the ring Z/p with steps alternately +-1 and +-r or +-1/r, built from linked pieces
(notes/problems/gillibert-fair-traversal.md, "Linked pieces in place of one path").

  python scripts/fair_pq_linked.py search LO HI   every ratio r up to r -> -r and r -> 1/r, with r^2 != +-1,
                                                  for the primes LO <= p < HI: looks for a linked cut, builds
                                                  the tour from it and checks the tour from the definition
  python scripts/fair_pq_linked.py one P R [ROUNDS]  the same for one prime P and one ratio R (a longer search:
                                                  ROUNDS exchanges from each start, 2500 by default)
  python scripts/fair_pq_linked.py bricks LO HI   the two families of the brick lemma (p = +-1 modulo 2 mu,
                                                  mu odd), for the primes LO <= p < HI: tours with no search
  python scripts/fair_pq_linked.py grow LO HI [K] the two growth steps of the note: K linked cuts (3 by default)
                                                  for each ratio and prime LO <= p < HI; wherever a cut has
                                                  a seam, the block is inserted and the longer line tested
  python scripts/fair_pq_linked.py reach N [CAP]  the line of N cells (N odd) and every two jumps A < B < N / 2 with no
                                                  common factor with N: is there a linked cut that contains a
                                                  block as `grow` inserts it? Exact search with a limit of CAP
                                                  steps for each place of the block (6000 by default); counted
                                                  by the size of the smaller jump against N / 4 and N / 3
  python scripts/fair_pq_linked.py graph P Q      r of order Q modulo P: a tour of the ring, then the
                                                  Hamiltonian path of the Cayley graph of {n, c} that it
                                                  gives, checked on all P Q vertices (it has P - 1 steps n)

The ring is 0, ..., p - 1. The unit pairing joins x and x + 1 for x odd; the note v left out loses its
partner v', which is paired with 0. A cut is a partition of the ring without v into dominos {x, x + r},
{x, x + 1/r} and squares {x, x + r, x + 1/r, x + r + 1/r}. It is linked when the pieces are connected
through the unit pairing. The joining rule (the note gives its sources) then chooses one or two edges
inside each piece so that these edges and the unit pairing form one cycle; without the pair {0, v'} and
with v after v', this is a tour from 0 to v. `search` finds a linked cut by exchanging loops between two
forced domino cuts and by merging parallel dominos into squares; it is a search, and "missing" means
not found.
"""
import random
import sys


def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def unit_pairing(p, v):
    """The pairs {odd x, x + 1}, with v's partner paired with 0 instead; returns it with that partner."""
    pair = {}
    for x in range(1, p, 2):
        pair[x] = x + 1
        pair[x + 1] = x
    partner = pair[v]
    del pair[v], pair[partner]
    pair[0] = partner
    pair[partner] = 0
    return pair, partner


def classes(pieces, pair):
    """Number of classes of pieces linked through the pairing."""
    parent = {x: x for _, cells in pieces for x in cells}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for _, cells in pieces:
        for x in cells[1:]:
            parent[find(x)] = find(cells[0])
    for x, y in pair.items():
        parent[find(x)] = find(y)
    return len({find(x) for x in parent})


def matchings(piece):
    kind, cells = piece
    if kind == "domino":
        return [[(cells[0], cells[1])]]
    a, b, d, c = cells  # in cyclic order
    return [[(a, b), (d, c)], [(b, d), (c, a)]]


def one_cycle(cells, pair, inside):
    start = cur = cells[0]
    n = 0
    while True:
        cur = inside[pair[cur]]
        n += 2
        if cur == start:
            return n == len(cells)
        if n > 2 * len(cells):
            return False


def join(pieces, pair):
    """The joining rule for linked pieces: edges inside the pieces that make one cycle with the pairing.

    A piece that does not disconnect the others is taken out, the ends of the pairs that leave it are
    paired with each other, and the rest is joined first; the paths this leaves between those ends give
    a pairing of the piece alone, which one of its matchings completes to a cycle."""
    pair = dict(pair)
    owner = {x: i for i, (_, cells) in enumerate(pieces) for x in cells}
    alive = set(range(len(pieces)))
    removed = []
    while len(alive) > 1:
        first = next(iter(alive))
        seen, order = {first}, [first]
        for i in order:
            for x in pieces[i][1]:
                j = owner[pair[x]]
                if j not in seen:
                    seen.add(j)
                    order.append(j)
        if len(seen) != len(alive):
            return None  # not linked
        last = order[-1]
        cross = [(x, pair[x]) for x in pieces[last][1] if owner[pair[x]] != last]
        ends = [c for _, c in cross]
        for i in range(0, len(ends), 2):
            pair[ends[i]] = ends[i + 1]
            pair[ends[i + 1]] = ends[i]
        removed.append((last, cross))
        alive.discard(last)
    inside = {}

    def complete(piece, pairing):
        for m in matchings(piece):
            trial = {}
            for a, b in m:
                trial[a] = b
                trial[b] = a
            if one_cycle(piece[1], pairing, trial):
                inside.update(trial)
                return
        raise AssertionError("no matching of the piece closes the cycle")

    complete(pieces[next(iter(alive))], pair)
    while removed:
        last, cross = removed.pop()
        end_of = {c: x for x, c in cross}
        through = {}
        for x, c in cross:
            cur = c
            while inside[cur] not in end_of:
                cur = pair[inside[cur]]
            through[x] = end_of[inside[cur]]
        for x, c in cross:
            pair[c] = x
            pair[x] = c
        complete(pieces[last], {x: through.get(x, pair[x]) for x in pieces[last][1]})
    return pair, inside


def forced_cut(p, step, v):
    """The only cut of the ring without v into dominos {x, x + step}."""
    inv = pow(step, p - 2, p)
    cut = {}
    for x in range(p):
        w = (x - v) * inv % p
        if w:
            cut[x] = (x + step) % p if w % 2 else (x - step) % p
    return cut


def with_squares(p, s, cut, pair, rng):
    """Pieces of a domino cut, two parallel dominos becoming a square when that links two classes."""
    t = pow(s, p - 2, p)
    by_s = {x for x, y in cut.items() if (x + s) % p == y}
    by_t = {x for x, y in cut.items() if (x + t) % p == y}
    parent = list(range(p))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in list(cut.items()) + list(pair.items()):
        parent[find(x)] = find(y)
    candidates = [("s", x) for x in by_s if (x + t) % p in by_s]
    candidates += [("t", x) for x in by_t if (x + s) % p in by_t]
    rng.shuffle(candidates)
    merged, pieces = set(), []
    for kind, x in candidates:
        y = (x + t) % p if kind == "s" else (x + s) % p
        if (kind, x) in merged or (kind, y) in merged or find(x) == find(y):
            continue
        parent[find(x)] = find(y)
        merged.update(((kind, x), (kind, y)))
        d = s if kind == "s" else t
        pieces.append(("square", [x, (x + d) % p, (y + d) % p, y]))
    pieces += [("domino", [x, (x + s) % p]) for x in by_s if ("s", x) not in merged]
    pieces += [("domino", [x, (x + t) % p]) for x in by_t if ("t", x) not in merged]
    return pieces, classes(pieces, pair)


def tour_from(pieces, pair, partner, v):
    pair, inside = join(pieces, pair)
    seq, cur = [0], 0
    while True:
        cur = inside[cur]
        seq.append(cur)
        if cur == partner:
            return seq + [v]
        cur = pair[cur]
        seq.append(cur)


def search(p, r, rng, rounds=2500, starts=8, cut_only=False):
    """A linked cut for the ratio r, and its tour; None when none was found.

    With cut_only, the pieces of the cut and the note left out instead of the tour."""
    s, t = r, pow(r, p - 2, p)
    for start in range(starts):
        v = 1 + rng.randrange(p - 1)
        pair, partner = unit_pairing(p, v)
        cut = forced_cut(p, t if start % 2 else s, v)
        pieces, n = with_squares(p, s, cut, pair, rng)
        for _ in range(rounds):
            if n == 1:
                break
            u = rng.randrange(p)
            other = forced_cut(p, rng.choice((s, t)), u)
            seen, loops = {v, u}, []
            for x in range(p):
                if x in seen:
                    continue
                loop, closed, stack = [x], True, [x]
                seen.add(x)
                while stack:
                    z = stack.pop()
                    for nb in (cut.get(z), other.get(z)):
                        if nb is None or nb in (u, v):
                            closed = False
                        elif nb not in seen:
                            seen.add(nb)
                            loop.append(nb)
                            stack.append(nb)
                if closed and len(loop) > 2:
                    loops.append(loop)
            if not loops:
                continue
            trial = dict(cut)
            for loop in rng.sample(loops, min(len(loops), rng.choice((1, 1, 2, 3)))):
                for x in loop:
                    trial[x] = other[x]
            pieces2, n2 = with_squares(p, s, trial, pair, rng)
            if n2 <= n:
                cut, pieces, n = trial, pieces2, n2
        if n == 1:
            return (pieces, v) if cut_only else tour_from(pieces, pair, partner, v)
    return None


def seams(n, lengths_x, lengths_y, pieces, v):
    """The places where a block can be inserted for the jump with the two lengths lengths_x.

    An edge (a side of a piece) crosses a when a lies above its lower end and not above its upper
    end. Odd length m, a even: no edge of length m crosses a. Even length e, a odd: the edges of
    length e that cross a are the dominoes {x, x + e} for all x of one parity in [a - e, a). In both
    cases every edge of the other length of the jump crosses a, and of the two lengths of the other
    jump one always crosses a and the other never. Yields (a, length, parity or None, the length
    of the other jump that does not cross)."""
    dominoes, edges = set(), []
    for kind, cells in pieces:
        if kind == "domino":
            dominoes.add((min(cells), max(cells)))
            edges.append((min(cells), max(cells)))
        else:
            for i in range(4):
                x, y = cells[i], cells[(i + 1) % 4]
                edges.append((min(x, y), max(x, y)))
    for length in lengths_x:
        other = n - length
        for a in range(2 if length % 2 else length + 1, n, 2):
            if length % 2 and v in (a - 1, a):
                continue
            crosses, crossing, fine = {}, [], True
            for lo, hi in edges:
                c = lo < a <= hi
                if hi - lo == length:
                    if c:
                        crossing.append((lo, hi))
                elif crosses.setdefault(hi - lo, c) != c:
                    fine = False
                    break
            if not fine or not crosses.get(other, True):
                continue
            parity = None
            if length % 2:
                if crossing:
                    continue
            else:
                parities = {lo % 2 for lo, _ in crossing}
                if len(parities) != 1 or any(d not in dominoes for d in crossing):
                    continue
                parity = parities.pop()
                if {lo for lo, _ in crossing} != {x for x in range(a - length, a) if x % 2 == parity}:
                    continue
            ya, yb = lengths_y
            ca, cb = crosses.get(ya), crosses.get(yb)
            if ca is not None and ca == cb:
                continue
            keep = ya if (ca is False or cb is True or (ca is None and cb is None)) else yb
            yield a, length, parity, keep


def insert_block(n, pieces, v, a, length, parity):
    """The cut of the line of n + 2 length cells with a block inserted at the seam a."""
    def shift(x):
        return x + 2 * length if x >= a else x

    grown = []
    for kind, cells in pieces:
        lo, hi = min(cells), max(cells)
        if parity is not None and kind == "domino" and hi - lo == length and lo < a <= hi:
            grown += [("domino", [lo, lo + length]), ("domino", [lo + 2 * length, lo + 3 * length])]
        else:
            grown.append((kind, [shift(x) for x in cells]))
    if parity is None:  # a brick
        grown += [("domino", [a + k, a + k + length]) for k in range(length)]
    else:  # two stacked rows
        grown += [("domino", [y, y + length]) for y in range(a, a + length) if y % 2 != parity]
    return n + 2 * length, grown, shift(v)


def reached(n, jump_a, jump_b, cap, rng):
    """Whether the line of n cells with the jumps a, b has a linked cut containing an inserted block.

    The block, its place a and the crossing conditions are those of `seams` after the insertion: the
    edges of the other length of the block's jump and of one length of the other jump pass over the
    block, the other edges lie beside it. Every cut into dominoes is tried, with squares made of two
    parallel dominoes wherever that joins two classes. Returns "yes", "no" (every case tried) or
    "not found" (the limit of cap steps was reached for some place of the block)."""
    sys.setrecursionlimit(10000)
    configs = []
    for x, y in ((jump_a, jump_b), (jump_b, jump_a)):
        odd = x if x % 2 else n - x
        even = n - odd
        for over in (y, n - y):
            configs += [(odd, over, a, None) for a in range(2, n - 2 * odd, 2)]
            configs += [(even, over, a, parity) for a in range(even + 1, n - 3 * even + 1, 2) for parity in (0, 1)]
    rng.shuffle(configs)
    complete = True
    for length, over, a, parity in configs:
        end = a + 2 * length
        if parity is None:
            block = [(a + k, a + k + length) for k in range(length)]
        else:
            block = [d for x in range(a - length, a) if x % 2 == parity
                     for d in ((x, x + length), (x + 2 * length, x + 3 * length))]
            block += [(y, y + length) for y in range(a, a + length) if y % 2 != parity]
        taken = {c for d in block for c in d}
        passes = {n - length: True, over: True, length: False, n - over: False}

        def allowed(lo, hi):
            return lo not in taken and hi not in taken and passes.get(hi - lo) == (lo < a and hi >= end)

        def same_jump(d, e):
            return (d in (jump_a, n - jump_a)) == (e in (jump_a, n - jump_a))

        steps = 0
        for v in range(1, n):
            if v in taken or (parity is None and v in (a - 1, end)):
                continue
            pair, _ = unit_pairing(n, v)
            free = [c for c in range(n) if c not in taken and c != v]
            used, cut = set(), []

            def linked():
                parent = list(range(n))

                def find(c):
                    while parent[c] != c:
                        parent[c] = parent[parent[c]]
                        c = parent[c]
                    return c
                for c, d in block + cut + list(pair.items()):
                    parent[find(c)] = find(d)
                dominoes, in_square = set(cut), set()
                for c, d in cut:
                    for t in passes:
                        other = (c + t, d + t)
                        if (not same_jump(d - c, t) and other in dominoes and (c, d) not in in_square
                                and other not in in_square and find(c) != find(c + t)
                                and allowed(c, c + t) and allowed(d, d + t)):
                            parent[find(c)] = find(c + t)
                            in_square |= {(c, d), other}
                return len({find(c) for c in range(n) if c != v}) == 1

            def extend(i):
                nonlocal steps
                while i < len(free) and free[i] in used:
                    i += 1
                if i == len(free):
                    return linked()
                steps += 1
                if steps > cap:
                    return None
                c = free[i]
                for d in sorted(passes):
                    if c + d < n and c + d not in used and c + d != v and allowed(c, c + d):
                        used.add(c + d)
                        cut.append((c, c + d))
                        found = extend(i + 1)
                        cut.pop()
                        used.discard(c + d)
                        if found is not False:
                            return found
                return False

            found = extend(0)
            if found:
                return "yes"
            if found is None:
                complete = False
                break
    return "no" if complete else "not found"


def is_tour(p, seq, steps):
    """Every note once, each step +-1 or one of +-steps, and the two kinds in turn."""
    if sorted(seq) != list(range(p)):
        return False
    kinds = []
    for a, b in zip(seq, seq[1:]):
        d = (b - a) % p
        if d in (1, p - 1):
            kinds.append(True)
        elif d in steps or p - d in steps:
            kinds.append(False)
        else:
            return False
    return all(x != y for x, y in zip(kinds, kinds[1:]))


def ratios(p):
    """One r in each class {r, -r, 1/r, -1/r}, with r^2 != +-1."""
    seen = set()
    for r in range(2, p - 1):
        if r in seen or r * r % p in (1, p - 1):
            continue
        inv = pow(r, p - 2, p)
        seen.update((r, p - r, inv, p - inv))
        yield r


def brick_tours(p):
    """The tours of the brick lemma for p: (mu, tour), mu odd, 3 <= mu < p/2, p = +-1 modulo 2 mu."""

    def brick(a, mu, columns):
        out = []
        for k in range(columns):
            out += [a + k, a + k + mu] if k % 2 == 0 else [a + k + mu, a + k]
        return out

    for mu in range(3, (p + 1) // 2, 2):
        if (p - 1) % (2 * mu) == 0:
            seq = []
            for a in range(0, p - 1, 2 * mu):
                seq += brick(a, mu, mu)
            yield mu, seq + [p - 1]
        elif (p + 1) % (2 * mu) == 0:
            seq = []
            for a in range(0, p + 1 - 2 * mu, 2 * mu):
                seq += brick(a, mu, mu)
            yield mu, seq + brick(p + 1 - 2 * mu, mu, mu - 1) + [p - mu]


def graph_path(p, q, r, seq):
    """The path of the Cayley graph of {n, c} that passes the columns in the order seq; checked.

    Vertices (a, k), a modulo p, k modulo q; n joins (a, k) and (a + r^k, k), c joins (a, k) and
    (a, k + 1). Returns the number of steps n."""
    powers = [pow(r, k, p) for k in range(q)]

    def level(step):
        for k in range(q):
            if step % p in (powers[k], p - powers[k]):
                return k
        raise AssertionError("not a step")

    levels = [level(b - a) for a, b in zip(seq, seq[1:])]
    path = []
    for i, a in enumerate(seq):
        if i == 0:
            order = [(levels[0] + 1 + j) % q for j in range(q)]
        else:
            came = levels[i - 1]
            if i == len(seq) - 1 or (levels[i] - came) % q == q - 1:
                order = [(came + j) % q for j in range(q)]
            else:
                assert (levels[i] - came) % q == 1, "levels not next to each other"
                order = [(came - j) % q for j in range(q)]
            assert i == len(seq) - 1 or order[-1] == levels[i]
        path += [(a, k) for k in order]
    assert len(path) == p * q == len(set(path)), "not every vertex once"
    steps_n = 0
    for (a, k), (b, l) in zip(path, path[1:]):
        if a == b and (l - k) % q in (1, q - 1):
            continue
        assert k == l and (b - a) % p in (powers[k], p - powers[k]), "not an edge"
        steps_n += 1
    return steps_n


def main():
    command = sys.argv[1] if len(sys.argv) > 1 else ""
    rng = random.Random(3)
    if command == "search":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        total, missing = 0, []
        for p in filter(isprime, range(max(lo, 7), hi)):
            for r in ratios(p):
                total += 1
                seq = search(p, r, rng)
                if seq is None:
                    missing.append((p, r))
                else:
                    assert is_tour(p, seq, (r, pow(r, p - 2, p))), (p, r)
            print(p, "ratios so far", total, "missing", missing, flush=True)
        print("primes", lo, "to", hi, ":", total, "ratios, a checked tour for", total - len(missing), "missing", missing)
    elif command == "one":
        p, r = int(sys.argv[2]), int(sys.argv[3])
        rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 2500
        seq = search(p, r, rng, rounds=rounds)
        if seq is None:
            print(p, r, "no linked cut found")
        else:
            assert is_tour(p, seq, (r, pow(r, p - 2, p)))
            print(p, r, "checked tour:", " ".join(map(str, seq)))
    elif command == "bricks":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        count = 0
        for p in filter(isprime, range(max(lo, 7), hi)):
            for mu, seq in brick_tours(p):
                assert is_tour(p, seq, (mu,)), (p, mu)
                count += 1
        print("primes", lo, "to", hi, ":", count, "brick tours, all checked")
    elif command == "grow":
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        per_ratio = int(sys.argv[4]) if len(sys.argv) > 4 else 3
        cuts = bricks = rows = 0
        for p in filter(isprime, range(max(lo, 7), hi)):
            for r in ratios(p):
                jumps = [(min(j, p - j), p - min(j, p - j)) for j in (r, pow(r, p - 2, p))]
                for _ in range(per_ratio):
                    found = search(p, r, rng, rounds=1500, starts=4, cut_only=True)
                    if found is None:
                        continue
                    pieces, v = found
                    cuts += 1
                    for x, y in ((0, 1), (1, 0)):
                        for a, length, parity, keep in seams(p, jumps[x], jumps[y], pieces, v):
                            n, grown, hole = insert_block(p, pieces, v, a, length, parity)
                            assert sorted(c for _, cells in grown for c in cells) == [
                                c for c in range(n) if c != hole], (p, r, a)
                            pair, partner = unit_pairing(n, hole)
                            assert classes(grown, pair) == 1, (p, r, a)
                            assert is_tour(n, tour_from(grown, pair, partner, hole), (length, keep)), (p, r, a)
                            if parity is None:
                                bricks += 1
                            else:
                                rows += 1
        print("primes", lo, "to", hi, ":", cuts, "linked cuts;", bricks, "bricks and", rows,
              "pairs of rows inserted, every longer line linked and its order checked")
    elif command == "reach":
        n = int(sys.argv[2])
        cap = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
        gcd = lambda x, y: x if y == 0 else gcd(y, x % y)
        bands = {"A < N/4": {}, "N/4 < A < N/3": {}, "N/3 < A": {}}
        for a in range(2, n // 2 + 1):
            for b in range(a + 1, n // 2 + 1):
                if gcd(gcd(a, b), n) == 1:
                    band = "A < N/4" if 4 * a < n else "N/4 < A < N/3" if 3 * a < n else "N/3 < A"
                    answer = reached(n, a, b, cap, rng)
                    bands[band].setdefault(answer, []).append((a, b))
        for band, answers in bands.items():
            print(n, band, ":", ", ".join("%s %d" % (k, len(answers[k])) for k in sorted(answers)))
            for k in ("no", "not found"):
                if band == "A < N/4" and k in answers:
                    print("   ", k, ":", answers[k])
    elif command == "graph":
        p, q = int(sys.argv[2]), int(sys.argv[3])
        assert isprime(p) and isprime(q) and q > 3 and (p - 1) % q == 0
        g = 2
        while pow(g, (p - 1) // q, p) == 1:
            g += 1
        for e in range(1, (q + 1) // 2):
            r = pow(g, (p - 1) // q * e, p)
            seq = search(p, r, rng)
            if seq is None:
                print("r =", r, ": no linked cut found")
                continue
            assert is_tour(p, seq, (r, pow(r, p - 2, p)))
            steps_n = graph_path(p, q, r, seq)
            print("r = %d: Hamiltonian path on %d vertices with %d steps n (fair needs at most %d)"
                  % (r, p * q, steps_n, (p * q - 1) // 2))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
