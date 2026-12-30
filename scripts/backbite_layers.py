"""Backbites on notes in layers: finds the lists of cases for the kernel of Lean, and prints them.

k notes in a layer form a ring (the rungs); each note is joined to the note of its line in the next layer (a rail).
A note is numbered k * layer + line. Three kinds of lists (see `BackbiteLayersRules.lean` and `BackbiteLayersLast.lean`):

  start        any row: backbites give fewer rungs, or a layer boundary with all its rails in the row, near an end;
  sweep        such a boundary just below layer C, the first note in layer C or C + 1: one more boundary, or fewer rungs;
  ring s t     the last layers: a ring of s + 1 layers turned by t lines, the rails between layers 0 and 1 never cut;
  whole 2 t    the same with 3 layers: every row is linked to one row (`target`).

A case is a partial row (None stands for a gap). It is closed by a few backbites, or by a case treated before;
otherwise a question splits it. Nothing here is trusted: the kernel of Lean checks the lists.

Usage: python scripts/backbite_layers.py k kind [s t] depth     prints the number of cases
       python scripts/backbite_layers.py k print dir          writes the Lean files for k lines (k = 3) in dir
"""
import sys, textwrap
from collections import deque, Counter

sys.setrecursionlimit(100000)
C = 4                                     # the layer numbered 0 in the proofs
MOST = 20000                              # more questions than this: the search stops


class Net:
    def __init__(self, k, kind, s=0, t=0, depth=4):
        self.whole = kind == 'whole'
        if self.whole: kind = 'ring'
        self.k, self.kind, self.s, self.t, self.depth = k, kind, s, t, depth
        if kind == 'ring': self.lo, self.hi = 0, k * (s + 1) - 1
        elif kind == 'start': self.lo, self.hi = k * (C - 3), k * (C + 4) - 1
        else: self.lo, self.hi = k * (C - 2), k * (C + 6) - 1
        self.nb = {v: (self.up(v), self.dn(v), self.rt(v), self.lf(v)) for v in range(self.lo, self.hi + 1)}
        self.named = [v for v in self.nb if all(u in self.nb for u in self.nb[v])]
        self.rows, self.ops, self.place, self.stat = [], [], {}, Counter()

    def up(self, v):
        if self.kind != 'ring' or v < self.k * self.s: return v + self.k
        return (v - self.k * self.s + self.t) % self.k

    def dn(self, v):
        if self.kind != 'ring' or v >= self.k: return v - self.k
        return self.k * self.s + (v + self.k - self.t) % self.k

    def rt(self, v): return self.k * (v // self.k) + (v % self.k + 1) % self.k
    def lf(self, v): return self.k * (v // self.k) + (v % self.k + self.k - 1) % self.k
    def rung(self, a, b): return a // self.k == b // self.k

    def partner(self, v):
        """The note known to stand beside v."""
        if self.kind == 'start': return None
        low = 0 if self.kind == 'ring' else C - 1
        return v + self.k if v // self.k == low else v - self.k if v // self.k == low + 1 else None

    def may_cut(self, z, y):
        if self.kind == 'start': return True
        if self.kind == 'ring': return self.partner(z) != y or self.rung(z, y)
        return all(C - 1 <= v // self.k <= C + 4 for v in (z, y))

    # --- partial rows ---
    @staticmethod
    def con(r, a, b): return any((x, y) in ((a, b), (b, a)) for x, y in zip(r, r[1:]))

    @staticmethod
    def free(u, r):
        for i, a in enumerate(r):
            if a == u: return (i > 0 and r[i - 1] is None) or (i + 1 < len(r) and r[i + 1] is None)
        return True

    def bad(self, r):
        """Why no row has this shape: the operation of kind 4, or None."""
        here = set(r) - {None}
        for v in here:
            p = self.partner(v)
            if p is not None and not self.free(v, r) and not self.con(r, v, p): return 10000 + v
        lone = []
        near = {u for a in here for u in self.nb[a] if u in self.nb} - here
        for w in sorted(near):
            c = sum(self.free(u, r) for u in self.nb[w])
            if c == 0 or (c == 1 and r[-1] is not None): return w
            if c == 1: lone.append(w)
        if len(lone) > 1: return lone[0] + 100 * lone[1]

    def ask(self, r, kind, v):
        """The answers to a question, in the order of the checker's stack."""
        here = set(r) - {None}
        if kind == 1: return [r[:i] + (None, v, None) + r[i + 1:] for i, x in enumerate(r) if x is None]
        i, out = r.index(v), []
        if kind == 2:
            s = r[i + 2:]
            if not s or s[0] is None or s[0] in self.nb[v]: out.append(r[:i + 1] + s)
            out += [r[:i + 1] + (u, None) + s for u in self.nb[v] if u not in here]
        else:
            t = r[:i - 1]
            if not t or t[-1] in self.nb[v]: out.append(t + r[i:])
            out += [t + (None, u) + r[i:] for u in self.nb[v] if u not in here]
        return out

    def bites(self, r):
        x, out = r[0], []
        for y in self.nb[x]:
            if y in r:
                q = r.index(y); z = r[q - 1]
                if q > 1 and z is not None and self.may_cut(z, y):
                    out.append((y, r[:q][::-1] + r[q:], self.rung(x, y) - self.rung(z, y)))
        return out

    def seen(self, s, x, a):
        """The note a, when the row is seen from its first note x: s >= 2 upside down, s odd with the lines turned."""
        k = self.k; i = x // k + a // k - C if s < 2 else x // k + C - a // k
        return k * i + ((x % k + a % k) % k if s % 2 == 0 else (x % k + k - a % k) % k)

    @staticmethod
    def emb(p, r):
        """Every row that fits r fits p."""
        strands, cur = [], []
        for a in p:
            if a is None: strands.append(tuple(cur)); cur = []
            else: cur.append(a)
        strands.append(tuple(cur))
        if len(strands) == 1: return tuple(r) == strands[0]
        if r[:len(strands[0])] != strands[0]: return False
        j, hi = len(strands[0]), len(r) - len(strands[-1])
        if strands[-1] and r[hi:] != strands[-1]: return False
        for s in strands[1:-1]:
            if s[0] not in r: return False
            q = r.index(s[0])
            if q < j or r[q:q + len(s)] != s: return False
            j = q + len(s)
        return j <= hi

    def fits_view(self, p, r):
        """The view s in which r fits the case p of the start."""
        here = set(r)
        for s in range(4):
            q = tuple(None if a is None else self.seen(s, r[0], a) for a in p)
            if self.emb(q, r): return s

    # --- closing a case ---
    def gap(self, r, low): return all(self.con(r, self.k * low + l, self.up(self.k * low + l)) for l in range(self.k))

    def reason(self, r, ex):
        k = self.k; x = r[0] // k
        if self.whole: return 0 if r == self.target() else None
        if self.kind == 'start':
            if ex < 0: return 0
            for u in (0, 1):
                for s in (0, 2):
                    top = x - u if s < 2 else x + u
                    if self.gap(r, top - 1 if s < 2 else top): return 10 + 4 * u + s
            if ex <= 0 and r[-1] is not None and r[-1] in self.nb[r[0]][:2]: return 1
        elif self.kind == 'sweep':
            if not self.gap(r, C - 1): return None
            u = 0
            while self.gap(r, C + u): u += 1
            for v in range(min(u, 4), 0, -1):
                if x - C - v in (0, 1): return v
            if ex < 0 and x in (C, C + 1): return 0
        else:
            s = self.s
            if s <= 3:
                if self.gap(r, 1): return 3
                if self.gap(r, s): return 4
            else:
                if self.gap(r, 1) and x in (2, 3): return 1
                if self.gap(r, s) and x in (s, s - 1): return 2
            if ex < 0 and x in (0, 1, 2, s): return 0

    def earlier(self, r, limit):
        if self.kind == 'sweep' and not self.gap(r, C - 1): return None
        for j in range(limit):
            if self.kind == 'start':
                s = self.fits_view(self.rows[j], r)
                if s is not None: return 100 + 4 * j + s
            elif self.emb(self.rows[j], r): return 100 + j

    def close(self, r):
        seen = {r: 0}; queue = deque([(r, (), 0)])
        while queue:
            s, mv, ex = queue.popleft()
            why = self.reason(s, ex)
            if why is None and (ex <= 0 or self.whole): why = self.earlier(s, len(self.rows))
            if why is not None: return mv, why
            nxt = [(y, s2, ex + e) for y, s2, e in self.bites(s)] if sum(y != 'r' for y in mv) < self.depth else []
            if s[-1] is not None and (not mv or mv[-1] != 'r'): nxt.append(('r', s[::-1], ex))
            for y, s2, e in nxt:
                if s2 in seen and seen[s2] <= e: continue
                seen[s2] = e; queue.append((s2, mv + (y,), e))

    def pick(self, r):
        best, here, ok = None, set(r) - {None}, set(self.named)
        qs = [(2, a) for i, a in enumerate(r) if a in ok and i + 1 < len(r) and r[i + 1] is None]
        qs += [(3, a) for i, a in enumerate(r) if a in ok and i > 0 and r[i - 1] is None]
        qs += [(1, u) for u in sorted({u for a in here for u in self.nb[a]} & ok - here)]
        for kind, v in qs:
            live = [s for s in self.ask(r, kind, v) if self.bad(s) is None]
            sc = (len(live), abs(v // self.k - r[0] // self.k) if self.kind != 'ring' else 0)
            if best is None or sc < best[0]: best = (sc, kind, v)
        return best

    def treat(self, r):
        """The operations that settle r; whole subtrees become cases of the book."""
        w = self.bad(r)
        if w is not None: self.stat['bad'] += 1; return [10 * w + 4]
        c = self.close(r)
        if c:
            mv, why = c; ms = 0
            for y in reversed(mv): ms = 100 * ms + (99 if y == 'r' else y + 1)
            self.stat['closed'] += 1; self.stat['most'] = max(self.stat['most'], sum(y != 'r' for y in mv))
            return [10 * (why + 10000 * ms)]
        b = self.pick(r)
        if b is None: self.stuck.append(r); return None
        self.stat['questions'] += 1
        if self.stat['questions'] > MOST: raise SystemExit('too many cases')
        ops = [10 * b[2] + b[1]]
        for s in self.ask(r, b[1], b[2]):
            sub = self.treat(s)
            ops = None if ops is None or sub is None else ops + sub
        if ops is None: return None           # some case below waits for a case not treated yet
        self.rows.append(r); self.ops.append(ops)
        if self.kind == 'sweep' and not self.gap(r, C - 1): return ops      # the checker follows a reference only from a row with the whole gap
        return [10 * (100 + (4 if self.kind == 'start' else 1) * (len(self.rows) - 1))]

    def fill(self):
        """Goes over the beginnings until no case waits, then keeps the cases that are used."""
        left = None
        while left != 0:
            self.stuck = []
            tops = [self.treat(r) for r in self.roots()]
            print('waiting:', len(self.stuck), 'cases:', len(self.rows), file=sys.stderr, flush=True)
            if left is not None and len(self.stuck) >= left[0] and len(self.rows) == left[1]: raise SystemExit('stuck: %s' % (self.stuck[0],))
            left = (len(self.stuck), len(self.rows)) if self.stuck else 0
        q = 4 if self.kind == 'start' else 1
        refs = lambda ops: [op // 10 % 10000 for op in ops if op % 10 == 0 and op // 10 % 10000 >= 100]
        used, todo = set(), [(w - 100) // q for t in tops for w in refs(t)]
        while todo:
            j = todo.pop()
            if j in used: continue
            used.add(j); todo += [(w - 100) // q for w in refs(self.ops[j])]
        new = {j: n for n, j in enumerate(sorted(used))}
        def move(op):
            w = op // 10 % 10000
            return op if op % 10 or w < 100 else op + 10 * q * (new[(w - 100) // q] - (w - 100) // q)
        self.rows = [self.rows[j] for j in sorted(used)]
        self.ops = [[move(op) for op in self.ops[j]] for j in sorted(used)]
        return [[move(op) for op in t] for t in tops]

    def target(self):
        """Up and down the lines in turn: the gap above the block is full too."""
        return tuple(k * j + l for k in [self.k] for l in range(k) for j in (range(self.s + 1) if l % 2 == 0 else range(self.s, -1, -1)))

    def roots(self):
        k = self.k
        if self.whole: return [(c, None) for c in range(self.hi + 1)]
        if self.kind == 'start': return [(k * C, k * C + 1, None), (k * C, k * C + k, None)]
        if self.kind == 'sweep': return [(k * C, None), (k * C + k, None)]
        return [(k, None), (2 * k, None)]


# --- the Lean files ---
def enc(r):
    """A row as a number, two digits for each place from the right: 1 for a gap, note + 2."""
    x = 0
    for a in reversed(r): x = 100 * x + (1 if a is None else a + 2)
    return x

def array(L, a=0):
    if len(L) == 1: return '(.leaf %d)' % L[0]
    h = len(L) // 2
    return '(.branch %d %s %s)' % (a + h, array(L[:h], a), array(L[h:], a + h))

def wrap(s, ind='  '):
    return '\n'.join(textwrap.wrap(s, 100, initial_indent=ind, subsequent_indent=ind, break_long_words=False, break_on_hyphens=False))

def book(name, what, N, net, kit, size=2000):
    """The cases, the operations in parts, and the proof that all pass."""
    tops = N.fill(); rows = N.rows + N.roots(); ops = N.ops + tops
    assert all(len(r) < 60 for r in rows) and len(rows) < 9800 // (4 if N.kind == "start" else 1)
    print(name, len(rows), 'cases', sum(map(len, ops)), 'operations', dict(N.stat), flush=True)
    parts, cur, w = [], [], 0
    for e in ops:
        cur.append(e); w += len(e)
        if w >= size: parts.append(cur); cur = []; w = 0
    if cur: parts.append(cur)
    at = [sum(map(len, parts[:i])) for i in range(len(parts) + 1)]
    o = ['/-- The %d cases %s; the last %d are the ways to begin. -/' % (len(rows), what, len(tops)),
         'noncomputable def %s : Lean.RArray ℕ :=' % name, wrap(array([enc(r) for r in rows])), '']
    for i, c in enumerate(parts):
        o += ['noncomputable def %sOps%d : List (List ℕ) :=' % (name, i), wrap('[' + ', '.join(map(str, c)) + ']'), '']
    call = '(passes (%s) (%s %s) %s)' % (net, kit, name, name)
    for i, c in enumerate(parts):
        o += ['theorem %s_ok%d :' % (name, i), '    passAll %s %sOps%d %d = true := by' % (call, name, i, at[i]), '  decide +kernel',
              'theorem %s_len%d : %sOps%d.length = %d := by decide +kernel' % (name, i, name, i, len(c))]
    o += ['', '/-- Every case passes. -/', 'theorem %s_ok : ∀ i < %d, ∃ ops,' % (name, len(rows)), '    %s i ops = true := by' % call[1:-1], '  intro i hi']
    h = lambda i: 'h%d' % i if i else '(Nat.zero_le _)'
    for i in range(len(parts)):
        line = 'exact passAll_spec %s_ok%d %s (by rw [%s_len%d]; omega)' % (name, i, h(i), name, i)
        if i < len(parts) - 1: o += ['  rcases Nat.lt_or_ge i %d with h%d | h%d' % (at[i + 1], i + 1, i + 1), '  · ' + line]
        else: o += ['  ' + line]
    o += ['', '/-- The ways to begin are the cases from %d on. -/' % len(N.rows),
          'theorem %s_roots : (List.range %d).map (fun i => dec (%s.get (%d + i))) =' % (name, len(tops), name, len(N.rows)),
          wrap('[' + ', '.join('[' + ', '.join('none' if a is None else 'some %d' % a for a in r) + ']' for r in N.roots()) + '] := by', '    '), '  decide +kernel', '']
    return '\n'.join(o)

HEAD = """module

public import MusicConjectures.Paths.BackbiteLayersLast

/-!
# Three notes in a layer: the lists for %s

Printed by `scripts/backbite_layers.py`. Nothing here is trusted: the kernel checks it (`passes`).
How to read a case and its operations: `BackbiteLayers`.
-/

@[expose] public section

namespace Backbite.Layers

open Backbite.Thirds (dec passAll passAll_spec)

"""

def write(k, out):
    def put(name, title, books): open(out + '/BackbiteLayers%s.lean' % name, 'w', encoding='utf-8', newline='\n').write(HEAD % title + '\n'.join(books) + '\nend Backbite.Layers\n')
    put('Sweep3', 'the sweep', [book('sweep%d' % k, 'of the sweep', Net(k, 'sweep', depth=7), 'band %d %d %d' % (k, C - 2, C + 5), 'sweep %d %d %d' % (k, C - 2, C + 5))])
    put('Small3', 'the start and the last layers', [book('start%d' % k, 'of the start', Net(k, 'start', depth=5), 'band %d %d %d' % (k, C - 3, C + 3), 'start %d %d %d' % (k, C - 3, C + 3))]
        + [book('last%d%d%d' % (k, s, t), 'for %d gaps left and the turn %d' % (s, t), Net(k, 'ring', s, t, d), 'ring %d %d %d' % (k, s, t), 'last %d %d %d' % (k, s, t)) for s, d in ((4, 5), (3, 4)) for t in (0, 1)]
        + [book('whole%d%d' % (k, t), 'for 2 gaps left and the turn %d' % t, Net(k, 'whole', 2, t, 4), 'ring %d 2 %d' % (k, t), 'whole %d 2 %d row%d' % (k, t, k)) for t in (0, 1)])

if __name__ == '__main__':
    k, kind = int(sys.argv[1]), sys.argv[2]
    if kind == 'print': write(k, sys.argv[3]); sys.exit()
    rest = [int(x) for x in sys.argv[3:]]
    N = Net(k, kind, *rest) if kind in ('ring', 'whole') else Net(k, kind, depth=rest[0])
    for r, got in zip(N.roots(), N.fill()): print(r, got)
    print(sys.argv[1:], len(N.rows), 'cases', sum(map(len, N.ops)), 'operations', dict(N.stat))
