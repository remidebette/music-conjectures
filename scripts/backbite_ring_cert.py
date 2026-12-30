"""Certificates for MusicConjectures/Paths/BackbiteRing.lean: two steps on a given number of notes.

    python scripts/backbite_ring_cert.py DIR OUT NAME n:p:q ...    one file OUT/Notes<NAME>.lean for these
                                                                   (several for one long list)

DIR has the trees of cases n.p.q found by scripts/backbite_thirds.cpp (P=p J=q ... ring n), p being the rail. The reading of the
trees, the entries of the book and their operations are those of scripts/backbite_thirds_cert.py. Everything is run here before it
is printed, and nothing here is trusted: the kernel checks the result.
"""
import sys
from collections import deque
from math import gcd
import backbite_thirds_cert as T


def setup(n, p, q):
    T.C = 0; T.RING = n; T.S = (p, -p, q, -q)
    T.rail = lambda a, b: (a - b) % n in (p, n - p)
    T.plain = lambda n: tuple((p * i + (n + q - p) * (i // (n // gcd(n, p)))) % n for i in range(n))


def moves(r):
    """the rows one move away: read backwards (999), or a backbite of the first note"""
    return [(999, r[::-1])] + [(y, T.play(r, [y], lambda u, v: True)[0]) for y in T.nb(r[0]) if r.index(y) > 1]


def shift(n):
    """backbites from the plain row to the plain row seen from another note t, prime to n. The rows near the plain row are listed
    until two of them, r and r + t, differ by such a shift: the way to r + t, then the way to r, shifted, read backwards"""
    p = T.plain(n); D = {p: ()}; Q = deque([p]); seen = {}
    while Q:
        r = Q.popleft(); key = tuple((a - r[0]) % n for a in r)
        for s in seen.setdefault(key, []):
            t = (r[0] - s[0]) % n
            if gcd(t, n) == 1:
                way = [tuple((a + t) % n for a in p)]
                for m in D[s]: way.append(T.play(way[-1], [m if m == 999 else (m + t) % n], lambda u, v: True)[0])
                assert way[-1] == r; back = [next(m for m, z in moves(x) if z == y) for x, y in zip(way[:0:-1], way[-2::-1])]
                out = D[r] + tuple(back); assert T.play(p, out, lambda u, v: True)[0] == way[0] and len(out) < 30
                return t, out
        seen[key].append(r)
        for m, z in moves(r):
            if z not in D: D[z] = D[r] + (m,); Q.append(z)
    raise ValueError(n)


HEAD = """module

public import MusicConjectures.Paths.BackbiteRing

/-!
# Two steps on %s

Printed by `scripts/backbite_ring_cert.py` from the trees of cases that `scripts/backbite_thirds.cpp`
finds for each number of notes and each pair of steps: %s. Nothing here is trusted: the kernel
checks it (`ringPasses`).
-/

@[expose] public section

namespace Backbite.Ring

open Backbite.Thirds
"""


def write(out, name, where, what, body, imports=()):
    import textwrap
    head = HEAD % (where, what); i = head.index('Printed by'); j = head.index('-/\n\n@')
    head = head[:i] + textwrap.fill(' '.join(head[i:j].split()), 100, break_on_hyphens=False) + '\n' + head[j:]
    first = 'public import MusicConjectures.Paths.BackbiteRing\n'; assert first in head
    if imports: head = head.replace(first, ''.join('public import MusicConjectures.Paths.BackbiteRings.Notes%s\n' % f for f in imports))
    open('%s/Notes%s.lean' % (out, name), 'w', encoding='utf-8', newline='\n').write(head + '\n' + '\n'.join(body + ['end Backbite.Ring', '']))


def main(d, out, name, items):
    items = [tuple(map(int, x.split(':'))) for x in items]; notes = sorted({n for n, _, _ in items})
    where = '%d notes' % notes[0] if len(notes) == 1 else '%d to %d notes' % (notes[0], notes[-1])
    what = ', '.join('%d and %d on %d' % (min(p, q), max(p, q), n) for n, p, q in items); o = []
    for n, p, q in items:
        setup(n, p, q); N, K = T.load(open('%s/%d.%d.%d' % (d, n, p, q))); E, num = T.tree(N, K)
        assert N[0][1] == (0, p, None) and N[1][1] == (0, q, None)
        t, m = shift(n); x = T.plain(n)[-1]; P = T.chunks([e[1] for e in E]); b = 'book%dS%dS%d' % (n, p, q); a = 0; at = []
        size = sum(len(e[1]) for e in E); print(name, n, p, q, 'cases', len(N), 'entries', len(E), 'operations', size, 'shift', t, m, flush=True)
        book = ['/-- The %d cases for the steps %d and %d on %d notes. -/\nnoncomputable def %s : Lean.RArray ℕ :=' % (len(E), p, q, n, b),
                T.wrap(T.array([1000 * T.enc(e[0]) for e in E])), '']
        ops, ok = [], []
        for i, c in enumerate(P):
            ops.append(['noncomputable def %sOps%d : List (List ℕ) :=' % (b, i), T.wrap('[' + ', '.join(map(str, c)) + ']'), ''])
            ok.append(['theorem %s_ok%d : ringPasses %d %d %d %s %sOps%d %d = true := by\n  decide +kernel' % (b, i, n, p, q, b, b, i, a),
                       'theorem %s_len%d : %sOps%d.length = %d := by decide +kernel' % (b, i, b, i, len(c)), ''])
            at.append(a); a += len(c)
        end = ['/-- Backbites link all rows of the steps %d and %d on %d notes. -/' % (min(p, q), max(p, q), n),
               'theorem linked%dS%dS%d : BackbiteLinked (Tree.steps %d %d %d) := by' % (n, p, q, n, p, q),
               '  refine backbiteLinked_ring (B := %s) (N := %d) (i₀ := %d) (j₀ := %d) (t := %d) (x := %d)' % (b, a, num[0], num[1], t, x),
               '    (ms := %d) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % T.code(m),
               '    (fun i hi => ?_) (by decide +kernel)'] + T.allok(b, b + '_ok', b + '_len', at + [a]) + ['']
        if len(items) == 1 and size > PART * 1.3:   # a long one: the book, its checks in parts, and the theorem
            k = -(-size // PART); each = -(-len(P) // k); parts = [range(i, min(i + each, len(P))) for i in range(0, len(P), each)]
            write(out, name + 'Book', where, what, book)
            for i, r in enumerate(parts): write(out, '%sPart%d' % (name, i + 1), where, what, [l for j in r for l in ops[j] + ok[j]], [name + 'Book'])
            write(out, name, where, what, end, ['%sPart%d' % (name, i + 1) for i in range(len(parts))]); return
        o += book + [l for c in ops for l in c] + [l for c in ok for l in c] + end
    write(out, name, where, what, o)


PART = 30000     # operations checked in one file, when a list is longer than that


if __name__ == '__main__': main(*sys.argv[1:4], sys.argv[4:])
