"""Hamiltonian cycles of {n, c} in the non-abelian group of order p q with at most 4p/3 steps n,
built from bricks (notes/problems/gillibert-large-p.md).

  python scripts/fair_pq_bricks.py table           checks the table of cycles from the definition
  python scripts/fair_pq_bricks.py cycle P Q [R]   builds a cycle for the prime P and checks it on
                                                   the group, all P Q vertices (R of order Q)

The graph: vertices (a, k), a modulo p, k modulo q; c goes from (a, k) to (a, k + 1), n from (a, k)
to (a + r^k, k). Only the levels -1, 0, 1 (layers u, v, w, numbered 0, 1, 2) carry steps n, so a cycle
is written on the 3p vertices (a, layer), with the edge u w standing for the walk through the other
levels. The residue i/r + j + k r has the coordinates (i, j, k); a step n in the layer l adds 1 to the
coordinate l. The table (fair_pq_bricks_table.txt) gives each cycle as its first cell and its moves:
u, v, w change the layer, + and - are steps n, * is a virtual edge."""
import itertools, os, random, sys, time
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
BOX = lambda a, b, c: set(itertools.product(range(a), range(b), range(c)))
# standard ports and joint pairs, by the direction normal to the face: in-plane coordinates
STD = {0: ((1, 1), (2, 1)), 1: ((1, 2), (2, 2)), 2: ((0, 2), (1, 2))}
JOINT = {0: ((1, 1), (2, 1)), 1: ((1, 2), (2, 2)), 2: ((1, 2), (2, 2))}


def put(l, h, ab):
    t = list(ab)
    t.insert(l, h)
    return tuple(t)


def port(l, h, pair):
    """The virtual edge of the layer l between two cells of the plane 'coordinate l = h'."""
    return tuple((put(l, h, x), l) for x in pair)


def expected():
    """Name -> (cells, virtual edges) for every entry of the table but the columns."""
    want = {}
    for a, b, c in itertools.product((3, 4, 6), (4, 5), (3, 4, 6)):
        if a == c == 3:
            continue
        d = (a, b, c)
        for F in range(64):
            want[f'brick_{a},{b},{c}_{F}'] = (BOX(*d), [
                port(f // 2, (d[f // 2] - 1) * (f % 2), STD[f // 2]) for f in range(6) if F >> f & 1])
    B = BOX(4, 4, 4)
    for l in range(3):
        want[f'joint_{l}_below'] = (B, [port(l, 0, STD[l]), port(l, 3, JOINT[l])])
        for d in itertools.product(*[(0,) if t == 1 else (0, 1) for t in range(3) if t != l]):
            want[f'joint_{l}_above_{d[0]}{d[1]}'] = (B, [
                port(l, 3, STD[l]), port(l, 0, [(x - d[0], y - d[1]) for x, y in JOINT[l]])])
    for h in (0, 1):  # h = 1: the high v-face is dented
        for i, k in itertools.product(range(4), repeat=2):
            for i2, k2 in ((i + 1, k), (i, k + 1)):
                if max(i2, k2) < 4:
                    want[f'dent_{h}_{i}{k}_{i2}{k2}'] = (
                        B - {(i, 3 * h, k), (i2, 3 * h, k2)}, [port(1, 3 - 3 * h, STD[1])])
    want['strip'] = (BOX(4, 4, 3) - {(0, j, k) for j in range(4) for k in (0, 1)},
                     [port(0, 3, STD[0])])
    return want


def column_cells(l):
    """The column of length l: its cells, with what it borrows."""
    hi = ((0, 0), (1, 0)) if l % 2 == 0 else ((1, 0), (2, 0))
    ex = {(3, j, k) for j in range(4, 8) for k in (0, 1)} if l % 2 else set()
    return BOX(3, l, 3) | {(0, -1, 0), (1, -1, 0)} | {(i, l, k) for i, k in hi} | ex


COLUMN_PORT = port(0, 0, STD[0])


def read_table():
    """Name -> list of edges ((cell, layer), (cell, layer)); columns: parity -> (l, cut, edges)."""
    entries, columns = {}, {}
    want = expected()
    for line in open(os.path.join(HERE, 'fair_pq_bricks_table.txt')):
        name, start, moves = line.split()
        ports = [COLUMN_PORT] if name.startswith('column') else want[name][1]
        other = {}
        for x, y in ports:
            other[x], other[y] = y, x
        at = (tuple(map(int, start.split(','))), 0)
        first, edges = at, []
        for m in moves:
            cell, l = at
            if m in 'uvw':
                to = (cell, 'uvw'.index(m))
            elif m == '*':
                to = other[at]
            else:
                x = list(cell)
                x[l] += 1 if m == '+' else -1
                to = (tuple(x), l)
            edges.append((at, to))
            at = to
        assert at == first
        if name.startswith('column'):
            _, parity, l, cut = name.split('_')
            columns[int(l) % 2] = (int(l), int(cut), edges)
        else:
            entries[name] = edges
    return entries, columns


def is_virtual(e):
    """Is this edge neither a step n nor inside a cell?"""
    (a, l), (b, m) = e
    return a != b and [abs(x - y) for x, y in zip(a, b)] != [int(t == l) for t in range(3)]


def lengthen(column, l):
    """The edges of the column of length l: the planes cut, cut + 1 are repeated."""
    l0, cut, edges = column
    m = l - l0
    assert m >= 0 and m % 2 == 0
    out = []
    for a, b in edges:
        low = min(a[0][1], b[0][1])
        up = lambda v, d: ((v[0][0], v[0][1] + d, v[0][2]), v[1])
        for d in [0] if low < cut else [m] if low >= cut + 2 else range(0, m + 1, 2):
            out.append((up(a, d), up(b, d)))
    return out


def check_entry(cells, ports, edges):
    """One cycle through the three vertices of every cell, with every edge u w and every port."""
    E = {frozenset(e) for e in edges}
    P = {frozenset(e) for e in ports}
    assert len(E) == len(edges) == 3 * len(cells) and P <= E and len(P) == len(ports)
    adj = {(c, l): [] for c in cells for l in range(3)}
    flat = 0
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
        if a[1] == b[1]:
            flat += 1
            assert frozenset((a, b)) in P or \
                [abs(x - y) for x, y in zip(a[0], b[0])] == [int(t == a[1]) for t in range(3)]
        else:
            assert a[0] == b[0]
    assert all(len(v) == 2 for v in adj.values())
    assert all(frozenset(((c, 0), (c, 2))) in E for c in cells)
    first = at = next(iter(adj))
    before, n = None, 0
    while True:
        to = adj[at][0] if adj[at][0] != before else adj[at][1]
        before, at, n = at, to, n + 1
        if at == first:
            break
    assert n == len(adj) and 3 * flat <= 4 * len(cells)


def pairing(edges, cut):
    """How the part below the plane 'cut' joins the vertices whose edge crosses the plane."""
    adj, crossing = {}, []
    for a, b in edges:
        below = [a[0][1] < cut, b[0][1] < cut]
        if all(below):
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        elif any(below):
            assert a[1] == b[1] == 1
            crossing.append(a if below[0] else b)
    pairs = set()
    for x in crossing:
        before, at = None, x
        while True:
            to = [y for y in adj.get(at, []) if y != before]
            if not to:
                break
            before, at = at, to[0]
        assert at in crossing
        pairs.add(frozenset((v[0][0], v[0][2]) for v in (x, at)))
    return pairs


def check_table():
    entries, columns = read_table()
    want = expected()
    assert set(want) == set(entries)
    for name, (cells, ports) in want.items():
        check_entry(cells, ports, entries[name])
    print(len(want), 'bricks: each one cycle with its ports, at most 4/3 steps n for each coset')
    for parity in (0, 1):
        l0, cut, edges = columns[parity]
        for l in range(l0, l0 + 60, 2):
            check_entry(column_cells(l), [COLUMN_PORT], lengthen(columns[parity], l))
        # the induction for every length: same crossings, same pairs, two planes further
        assert pairing(edges, cut) == pairing(edges, cut + 2)
        print(f'columns of length {l0}, {l0 + 2}, ...: tested to {l}, same pairing at {cut} and {cut + 2}')


# ---------------------------------------------------------------- the cycle for a prime p

class Retry(Exception):
    pass


def long_enough(n):
    """Can a side of length n hold the pieces it needs, and one more place?"""
    return n >= 23 if n % 2 else n >= 20


def towers(p, s, r, A, C):
    """Z/p as boxes: the residues i s + k r, i < A, k < C, and above each the residues up to the next
    one of them. Those with the same next one are cut into rectangles. None if a side is short."""
    row = [k * r % p for k in range(C)]
    order = sorted(((i * s + x) % p, i, k) for i in range(A) for k, x in enumerate(row))
    label, count = {}, {}
    for (x, i, k), (y, i2, k2) in zip(order, order[1:] + [(order[0][0] + p,) + order[0][1:]]):
        if y - x < 20:
            return None
        t = label[i, k] = (y - x, i2 - i, k2 - k)
        count[t] = count.get(t, 0) + 1
    if min(count.values()) < 400:
        return None
    boxes = []
    for i, k in itertools.product(range(A), range(C)):
        t = label.get((i, k))
        if t is None:
            continue

        def grow(first, second):
            n = [1, 1]
            for l in (first, second):
                while all(label.get((i + (n[0] if l == 0 else v), k + (v if l == 0 else n[1]))) == t
                          for v in range(n[1 - l])):
                    n[l] += 1
            return n
        a, c = max(grow(0, 1), grow(1, 0), key=lambda n: n[0] * n[1])
        if not (long_enough(a) and long_enough(c)):
            return None
        for x, z in itertools.product(range(a), range(c)):
            del label[i + x, k + z]
        boxes.append(((i, 0, k), (a, t[0], c)))
    return boxes


def fits(gap, l):
    """Can a gap between two chosen pieces be cut? A gap is never empty."""
    if l == 1:  # sums of 4 and 5
        return gap in (4, 5, 8, 9, 10) or gap >= 12
    return gap >= 4 and gap % 2 == 0  # sums of 4 and 6


def fill(gap, l):
    out = []
    if l == 1:
        for f in range(4):
            if gap >= 5 * f and (gap - 5 * f) % 4 == 0:
                return [5] * f + [4] * ((gap - 5 * f) // 4)
    if gap % 4:
        out.append(6)
        gap -= 6
    return out + [4] * (gap // 4)


class Box:
    def __init__(self, corner, size):
        self.o, self.d = corner, size
        self.clear()

    def clear(self):
        self.res = [sorted({(0, 4), (n - 4, 4)} | ({(4, 4)} if l == 1 else set()))
                    for l, n in enumerate(self.d)]
        self.three = [None, None, None]

    def start(self, l, t):
        """The start of a piece 4 of the direction l at t or t + 1, by parity."""
        if l == 1:
            return t
        three = self.three[l]
        return t + (t % 2 if three is None or t < three else (t + 1) % 2)

    def reserve(self, l, t, n):
        new = sorted(self.res[l] + [(t, n)])
        i = new.index((t, n))
        if i == 0 or i + 1 == len(new):
            raise Retry
        ends = [new[i - 1][0] + new[i - 1][1], new[i + 1][0]]
        if not fits(t - ends[0], l) or not fits(ends[1] - t - n, l):
            raise Retry
        return new


def reserve(plans):
    """All or nothing: plans is a list of (box, direction, start, length)."""
    old = [(b, l, b.res[l]) for b, l, _, _ in plans]
    try:
        for b, l, t, n in plans:
            b.res[l] = b.reserve(l, t, n)
    except Retry:
        for b, l, v in reversed(old):
            b.res[l] = v
        raise


def attempt(fn, tries=60):
    for _ in range(tries):
        try:
            return fn()
        except Retry:
            pass
    raise Retry


def layout(boxes, out, rng):
    """Places for the columns, for the bricks they borrow from, and for the joints between boxes."""
    # a piece 3 on each odd side, then the piece 4 that follows it
    cols, special = [], {}
    for X in boxes:
        odd = [l for l in (0, 2) if X.d[l] % 2]

        def threes():
            t = {l: 2 * rng.randrange(4, max(5, (X.d[l] - 10) // 2)) for l in odd}
            plans = []
            for l in odd:
                if not fits(t[l] - 4, l) or X.d[l] - 4 - t[l] - 7 < 4:
                    raise Retry
            if len(odd) < 2:
                for l in odd:
                    X.three[l] = t[l]
                    X.res[l] = sorted(X.res[l] + [(t[l], 3), (t[l] + 3, 4)])
                return
            hi = ((0, 0), (1, 0)) if X.d[1] % 2 == 0 else ((1, 0), (2, 0))
            dents = []
            for h, y, cells in ((1, -1, ((0, 0), (1, 0))), (0, X.d[1], hi)):
                got = [out(X, t[0] + i, y, t[2] + k) for i, k in cells]
                if got[0][0] != got[1][0] or got[1][1] != got[0][1] + 1 or got[0][3] != got[1][3]:
                    raise Retry
                dents.append((h, got))
            return t, dents
        got = attempt(threes)
        if got:
            cols.append((X, *got))
    for X, t, _ in cols:
        for l in (0, 2):
            X.three[l] = t[l]
            X.res[l] = sorted(X.res[l] + [(t[l], 3), (t[l] + 3, 4)])
    for X, t, dents in cols:
        for h, got in dents:
            Y = boxes[got[0][0]]
            assert got[0][2] == (Y.d[1] - 1 if h else 0)
            starts = []
            for l in (0, 2):
                g = got[0][l + 1]
                a = Y.start(l, g - 1)
                starts.append(a)
            i, k = got[0][1] - starts[0], got[0][3] - starts[1]
            if not (0 <= i <= 2 and 0 <= k <= 3):
                raise Retry
            reserve([(Y, 0, starts[0], 4), (Y, 2, starts[1], 4)])
            special[got[0][0], starts[0], Y.d[1] - 4 if h else 0, starts[1]] = \
                (f'dent_{h}_{i}{k}_{i + 1}{k}', 2 if h else 3)
        if X.d[1] % 2:
            special[boxes.index(X), t[0] + 3, 4, t[2]] = ('strip', 1)
    # joints: a tree of contacts between the boxes
    joints, seen, waiting = [], {0}, 0
    while len(seen) < len(boxes):
        waiting += 1
        if waiting > 1500:
            raise Retry
        b = rng.choice(sorted(seen))
        X, l, up = boxes[b], rng.randrange(3), rng.random() < .5
        plane = [t for t in range(3) if t != l]
        c = [rng.randrange(X.d[t]) for t in range(3)]
        c[l] = X.d[l] if up else -1
        got = out(X, *c)
        if got[0] in seen:
            continue
        lo, hi = (X, boxes[got[0]]) if up else (boxes[got[0]], X)
        cl = [c[t] if up else got[t + 1] for t in range(3)]
        ch = [got[t + 1] if up else c[t] for t in range(3)]
        if ch[l] != 0 and up or not up and cl[l] != lo.d[l] - 1:
            continue
        plans, start, shift = [], {}, []
        for t in plane:
            a = lo.start(t, cl[t])
            e = hi.start(t, ch[t] + a - cl[t])
            start[t] = (a, e)
            shift.append(e - ch[t] - (a - cl[t]))
            plans += [(lo, t, a, 4), (hi, t, e, 4)]
        # the two pieces must face each other
        ok = True
        for x, y in itertools.product((0, 3), repeat=2):
            z = [0, 0, 0]
            z[plane[0]], z[plane[1]] = start[plane[0]][0] + x, start[plane[1]][0] + y
            z[l] = lo.d[l]
            if any(not 0 <= z[t] < lo.d[t] for t in plane):
                ok = False
                break
            g = out(lo, *z)
            w = [z[t] - cl[t] + ch[t] for t in range(3)]
            w[l] = 0
            ok = ok and g == (boxes.index(hi), *w)
        if not ok:
            continue
        try:
            reserve(plans)
        except Retry:
            continue
        below, above = [0] * 3, [0] * 3
        below[l] = lo.d[l] - 4
        for t in plane:
            below[t], above[t] = start[t]
        kb, ka = (boxes.index(lo), *below), (boxes.index(hi), *above)
        special[kb] = (f'joint_{l}_below', 2 * l)
        special[ka] = (f'joint_{l}_above_{shift[0]}{shift[1]}', 2 * l + 1)
        joints.append((kb, ka, l, shift))
        seen.add(got[0])
    return cols, special, joints


def build(p, s, r, shape, rng, table):
    """The edges of a cycle on the vertices (residue, layer)."""
    entries, columns = table
    boxes = [Box(o, d) for o, d in shape]
    residue = lambda c: (c[0] * s + c[1] + c[2] * r) % p
    where = array('q', [-1]) * p
    for b, X in enumerate(boxes):
        for x, z in itertools.product(range(X.d[0]), range(X.d[2])):
            base = residue((X.o[0] + x, X.o[1], X.o[2] + z))
            for y in range(X.d[1]):
                assert where[(base + y) % p] < 0
                where[(base + y) % p] = ((b << 16 | x) << 16 | y) << 16 | z
    assert min(where) >= 0

    def out(X, x, y, z):
        """Box and place in it of a cell given by its place in X, inside or just outside X."""
        v = where[residue((X.o[0] + x, X.o[1] + y, X.o[2] + z))]
        return v >> 48, v >> 32 & 65535, v >> 16 & 65535, v & 65535
    for _ in range(3000):
        for X in boxes:
            X.clear()
        try:
            cols, special, joints = layout(boxes, out, rng)
            break
        except Retry:
            pass
    else:
        raise Retry
    # the pieces of the partition
    pieces, grid = {}, []
    in_col = {boxes.index(X): (t, X) for X, t, _ in cols}
    for b, X in enumerate(boxes):
        cuts = []
        for l in range(3):
            line, at = [], 0
            for t, n in X.res[l]:
                line += fill(t - at, l) + [n]
                at = t + n
            assert at == X.d[l] == sum(line)
            starts = [sum(line[:i]) for i in range(len(line))]
            cuts.append(list(zip(starts, line)))
        grid.append(cuts)
        for (x, a), (y, h), (z, c) in itertools.product(*cuts):
            if a == c == 3:
                continue
            key = (b, x, y, z)
            pieces[key] = [(a, h, c), special.get(key, (None, None))]
    assert all(k in pieces for k in special)
    # contacts, and a spanning tree of them
    contact = {k: [] for k in pieces}
    for b, cuts in enumerate(grid):
        index = [{t: i for i, (t, _) in enumerate(line)} for line in cuts]
        for key in [k for k in pieces if k[0] == b]:
            for l in range(3):
                i = index[l][key[l + 1]] + 1
                if i == len(cuts[l]):
                    continue
                other = list(key)
                other[l + 1] = cuts[l][i][0]
                other = tuple(other)
                if other in pieces and all(pieces[k][1][0] is None or pieces[k][1][1] == f
                                           for k, f in ((key, 2 * l + 1), (other, 2 * l))):
                    contact[key].append((2 * l + 1, other))
                    contact[other].append((2 * l, key))
        if b in in_col:
            t, X = in_col[b]
            x = cuts[0][index[0][t[0]] - 1][0]
            contact[b] = []
            contact[(b, x, 0, t[2])].append((1, b))
    for kb, ka, l, shift in joints:
        contact[kb].append(('joint', ka))
        contact[ka].append(('joint', kb))
    root = next(k for k in pieces if pieces[k][1][0] is None)
    reached, todo, faces, glue = {root}, [root], {k: 0 for k in pieces}, []
    while todo:
        k = todo.pop()
        for f, m in contact[k]:
            if m not in reached:
                reached.add(m)
                todo.append(m)
                glue.append((k, f, m))
                if f != 'joint':
                    faces[k] |= 1 << f
                    if not isinstance(m, int):
                        faces[m] |= 1 << (f ^ 1)
    if len(reached) != len(contact):
        raise AssertionError('pieces not connected')
    # the edges: two neighbours for each vertex, 3 residue + layer
    near, degree, virtual = array('q', [-1]) * (6 * p), bytearray(3 * p), 0

    def add(a, b):
        for x, y in ((a, b), (b, a)):
            near[2 * x + degree[x]] = y  # a third neighbour would raise an error below
            degree[x] += 1
            assert degree[x] <= 2
    corner = lambda k: [boxes[k[0]].o[t] + k[t + 1] for t in range(3)]
    vertex = lambda o, v: 3 * residue([o[t] + v[0][t] for t in range(3)]) + v[1]
    plain = {}
    for k, (d, (name, _)) in pieces.items():
        name = name or f'brick_{d[0]},{d[1]},{d[2]}_{faces[k]}'
        if name not in plain:
            plain[name] = [e for e in entries[name] if not is_virtual(e)]
        virtual += len(entries[name]) - len(plain[name])
        o = residue(corner(k))
        for (c, l), (e, m) in plain[name]:
            add(3 * ((o + c[0] * s + c[1] + c[2] * r) % p) + l, 3 * ((o + e[0] * s + e[1] + e[2] * r) % p) + m)
    col_at = {b: [X.o[0] + t[0], X.o[1], X.o[2] + t[2]] for b, (t, X) in in_col.items()}
    for b, (t, X) in in_col.items():
        for e in lengthen(columns[X.d[1] % 2], X.d[1]):
            if is_virtual(e):
                virtual += 1
            else:
                add(*(vertex(col_at[b], x) for x in e))
    of = {(ka, kb): (l, shift) for kb, ka, l, shift in joints}
    for k, f, m in glue:
        if f == 'joint':
            lo, hi = (k, m) if (m, k) in of else (m, k)
            l, shift = of[hi, lo]
            pl = port(l, 3, JOINT[l])
            ph = port(l, 0, [(x - shift[0], y - shift[1]) for x, y in JOINT[l]])
            ol, oh = corner(lo), corner(hi)
        else:
            l = f // 2
            lo, hi = (k, m) if f % 2 else (m, k)
            pl = port(l, pieces[lo][0][l] - 1, STD[l])
            ph = port(l, 0, STD[l])
            ol, oh = corner(lo), col_at[hi] if isinstance(hi, int) else corner(hi)
        for x, y in zip(pl, ph):
            add(vertex(ol, x), vertex(oh, y))
    assert virtual == 2 * len(glue)
    assert degree.count(2) == 3 * p
    info = dict(boxes=[X.d for X in boxes], pieces=len(contact), columns=len(cols), joints=len(joints))
    return near, info


def check_on_group(p, q, r, near):
    """Follows the cycle on the p q vertices of the graph of {n, c}, checking every step from the
    definition; returns whether it goes through all of them and its number of steps n."""
    level = (q - 1, 0, 1)
    power = [pow(r, k, p) for k in range(q)]
    seen = bytearray(p * q)
    flat = 0

    def step(a, k, b, m):
        """One step of the cycle, to (b, m)."""
        nonlocal flat
        if a == b:
            assert (m - k) % q in (1, q - 1)
        else:
            assert k == m and (b - a - power[k]) * (b - a + power[k]) % p == 0
            flat += 1
        assert not seen[b * q + m]
        seen[b * q + m] = 1
    before, at = -1, 0
    while True:
        to = near[2 * at] if near[2 * at] != before else near[2 * at + 1]
        (a, l), (b, m) = divmod(at, 3), divmod(to, 3)
        if a == b and {l, m} == {0, 2}:  # through the levels 1, ..., q - 1, or back
            path = range(1, q) if l == 2 else range(q - 1, 0, -1)
            for k, k2 in zip(path, path[1:]):
                step(a, k, a, k2)
        else:
            step(a, level[l], b, level[m])
        before, at = at, to
        if at == 0:
            break
    return seen.count(1) == p * q, flat


def cycle(p, q, r, seed=1, table=None, seconds=600):
    """Looks for boxes with long enough sides, then builds and checks a cycle."""
    rng = random.Random(seed)
    s = pow(r, -1, p)
    table = table or read_table()
    end = time.time() + seconds
    while time.time() < end:
        A, C = (rng.randrange(40, max(60, int((p / 20) ** .5 * 2))) for _ in range(2))
        if A * C * 25 > p:
            continue
        shape = towers(p, s, r, A, C)
        if not shape:
            continue
        for _ in range(1):
            try:
                near, info = build(p, s, r, shape, rng, table)
            except Retry:
                continue
            one, steps = check_on_group(p, q, r, near)
            return dict(one=one, steps=steps, ratio=round(steps / p, 4), **info)
    return None


if __name__ == '__main__':
    if sys.argv[1:] == ['table']:
        check_table()
    else:
        p, q = int(sys.argv[2]), int(sys.argv[3])
        rs = [int(sys.argv[4])] if len(sys.argv) > 4 else sorted(
            {pow(g, (p - 1) // q, p) for g in range(2, 60)} - {1})
        for r in rs:
            print(p, q, r, cycle(p, q, r))
