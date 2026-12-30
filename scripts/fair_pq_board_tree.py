"""A switching for every loop on a 4 x 5 board, with the lines put in one at a time
(notes/problems/gillibert-fair-traversal.md, "Many steps in N: every p, with one class on the line").

  python scripts/fair_pq_board_tree.py          the counts, and a random test against a graph
  python scripts/fair_pq_board_tree.py table    also the switchings used, as in Paths/BoardSwitching.lean

fair_pq_boards.cpp goes through all 8! 2^8 orders and directions of the 9 lines. Here a partial order is
dropped as soon as a switching that touches only its lines leaves one loop."""
import itertools
import random
import sys

SEQ = [('r', 0), ('c', 0), ('r', 1), ('c', 1), ('r', 2), ('c', 2), ('r', 3), ('c', 3), ('r', 4)]


def pairs(cells):
    """Is the sorted list cut in pairs of neighbours?"""
    return len(cells) % 2 == 0 and all(b == a + 1 for a, b in zip(cells[::2], cells[1::2]))


def switchings(a=4, b=5):
    """The switchings of the a x b board: (places, ends on each line)."""
    rows = [s for r in range(0, a + 1, 2) for s in itertools.combinations(range(a), r) if pairs(s)]
    out = []
    for ch in itertools.product(rows, repeat=b):  # the row y holds the places x of ch[y]
        cols = [[y for y in range(b) if x in ch[y]] for x in range(a)]
        if any(ch) and all(pairs(c) for c in cols):
            lines = {('r', y): [(x, y) for x in ch[y]] for y in range(b) if ch[y]}
            lines.update({('c', x): [(x, y) for y in cols[x]] for x in range(a) if cols[x]})
            out.append(([(x, y) for y in range(b) for x in ch[y]], lines))
    return out


def one_loop(order, lines):
    """Does the switching leave one loop, when the loop meets the lines as in order?"""
    ends = []  # the ends of the dropped edges along the loop, two by two
    for line, sign in order:
        ends += [(line[0], c) for c in lines.get(line, [])[::sign]]
    m, place = len(ends), {e: i for i, e in enumerate(ends)}
    i = steps = 0
    while True:
        level, c = ends[i]
        j = place[('c' if level == 'r' else 'r', c)]
        i = (j + 1) % m if j % 2 else (j - 1) % m
        steps += 1
        if i == 0:
            return 2 * steps == m


def on_graph(order, places):
    """The same from the 40 vertices of the board, a graph where each has two neighbours."""
    near, where, segments = {}, set(places), []

    def join(u, v):
        near.setdefault(u, []).append(v)
        near.setdefault(v, []).append(u)

    for (level, i), sign in order:
        line = [('r', x, i) for x in range(4)] if level == 'r' else [('c', i, y) for y in range(5)]
        hit = [t for t, v in enumerate(line) if v[1:] in where]
        for t in range(len(line) - 1):
            if t not in hit[::2]:
                join(line[t], line[t + 1])
        segments.append((line[0], line[-1])[::sign])
    for s, t in zip(segments, segments[1:] + segments[:1]):
        join(s[1], t[0])
    for c in where:
        join(('r', *c), ('c', *c))
    assert len(near) == 40 and all(len(v) == 2 for v in near.values())
    seen, todo = {('r', 0, 0)}, [('r', 0, 0)]
    while todo:
        for w in near[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == 40


def lean(places):
    """The ends on the lines 0, ..., 8, as in Paths/BoardSwitching.lean."""
    rows = [[2 * (x + 4 * y) for x, y in sorted(places) if y == t] for t in range(5)]
    cols = [[2 * (x + 4 * y) + 1 for x, y in sorted(places, key=lambda c: c[1]) if x == t]
            for t in range(4)]
    return [rows[t // 2] if t % 2 == 0 else cols[t // 2] for t in range(9)]


if __name__ == '__main__':
    every = switchings()
    rng = random.Random(5)
    for _ in range(5000):
        o = [(SEQ[0], 1)] + [(line, rng.choice((1, -1))) for line in rng.sample(SEQ[1:], 8)]
        places, lines = rng.choice(every)
        assert one_loop(o, lines) == on_graph(o, places)
    left, tests, used = [((SEQ[0], 1),)], 0, 0
    for t in range(1, 9):
        new, have = SEQ[t], set(SEQ[:t + 1])
        some = [(c, li) for c, li in every if new in li and set(li) <= have]
        cases = [s[:i] + ((new, d),) + s[i:] for s in left for i in range(1, len(s) + 1) for d in (1, -1)]
        works = [{i for i, o in enumerate(cases) if one_loop(o, li)} for _, li in some]
        todo, pick = set().union(*works), []
        left = [o for i, o in enumerate(cases) if i not in todo]
        while todo:
            best = max(range(len(some)), key=lambda i: (len(works[i] & todo), -len(some[i][0])))
            pick.append(some[best][0])
            todo -= works[best]
        tests, used = tests + len(cases), used + len(pick)
        print(f'line {t}: {len(cases)} partial orders, {len(left)} left, {len(pick)} switchings')
        if sys.argv[1:] == ['table']:
            print(*map(lean, pick), sep='\n')
    assert not left
    print(f'{tests} partial orders, {used} of the {len(every)} switchings used, none left')
