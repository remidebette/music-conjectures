"""Sets of (Z/8)^k written with formulas in the Witt coordinates (x, y, z) of W_3(F), F the field of q = 2^k
elements: the element is [x] + 2 [sqrt y] + 4 [z^(1/4)], with [.] the Teichmuller lift. Three tests.

  blocks K               blocks {(x, lam x^(2^e), mu x^(2^m + 2^n)) : x in F}, one element in each class modulo 2
                         (the orbits of the Teichmuller units, with 0, are e = 1, m = n = 1): which are Sidon sets
                         together with the Teichmuller set (x, 0, 0), and which unions of the Teichmuller set
                         with two or three of them are.
  families K SECS SEED [TY TZ]
                         K even, F0 the subfield of 2^(K/2) elements: the sets {(x, y(x, w), z(x, w)) : x in F,
                         w in F0} of 2^(3K/2) elements, y and z sums of TY and TZ monomials c x^i w^j. Annealing
                         on the coefficients and exponents for SECS seconds; printed: the lowest number of
                         coincidences found, next to that of a random set of the same size, N^4 / (8 n).
  reduction K            K even: the set {(x, y, g(x) y^2) : x in A, y in F0}, with A a set of 2^(K/2) elements
                         of F whose sums of two are distinct and g a bijection from A to theta F0. Counts the
                         coincidences by the number of classes modulo 2 on each side; the argument in the note
                         says that none has two classes on both sides.
  digits                 the largest sets I of Z/8 (containing 0) with an injective map phi to (Z/2)^3 such that
                         x + y = z + w in Z/8 implies phi(x) + phi(y) = phi(z) + phi(w): a binary Sidon set read
                         digit by digit through such a map is a Sidon set of (Z/8)^k.
"""
import sys
import itertools
import time
from collections import Counter, defaultdict
import numpy as np
from sidon_sum_slices import Ring


def element(R, x, y, z):
    q = R.q
    return R.pack((R.T[x] + 2 * R.T[R.fpow(y, q // 2)] + 4 * R.T[R.fpow(z, q // 4)]) % 8)


def is_sidon(R, P):
    P = np.unique(P); n = len(P); i0, i1 = np.triu_indices(n, 1)
    ps = R.padd(P[i0], P[i1]); u = np.unique(ps)
    return len(u) == len(ps) and not np.isin(u, R.padd(P, P)).any()


def blocks():
    k = int(sys.argv[2]); R = Ring(k); q = R.q; xs = np.arange(q)

    def block(lam, e, mu, m, n):
        d = (2 ** m + 2 ** n) % (q - 1) or q - 1
        return element(R, xs, R.fmul(lam, R.fpow(xs, 2 ** e)), R.fmul(mu, R.fpow(xs, d)))

    base = block(0, 0, 0, 0, 0); assert is_sidon(R, base)
    L = []; par = []
    for e in range(k):
        for m in range(k):
            for n in range(m, k):
                for lam in range(q):
                    for mu in range(q):
                        if (lam == 0 and mu == 0) or (lam == 0 and e > 0) or (mu == 0 and (m, n) != (0, 0)): continue
                        B = block(lam, e, mu, m, n)
                        if len(np.unique(B)) == q and is_sidon(R, np.concatenate([base, B])):
                            L.append(B); par.append((lam, e, mu, m, n))
    print('k', k, 'blocks that are Sidon with the Teichmuller set:', len(L))
    print('  by (e, m, n):', sorted(Counter((p[1], p[3], p[4]) for p in par).items()))
    N = len(L); ok = np.zeros((N, N), dtype=bool)
    for i in range(N):
        for j in range(i + 1, N):
            ok[i, j] = ok[j, i] = is_sidon(R, np.concatenate([base, L[i], L[j]]))
    print('  unions with two blocks:', int(ok.sum() // 2), 'by (e, m, n) of the two:',
          sorted(Counter(tuple(sorted(((par[i][1], par[i][3], par[i][4]), (par[j][1], par[j][3], par[j][4]))))
                         for i, j in np.argwhere(ok) if i < j).items()))
    three = 0
    for i in range(N):
        nb = np.flatnonzero(ok[i]); nb = nb[nb > i]
        for a, b in itertools.combinations(nb, 2):
            if ok[a, b] and is_sidon(R, np.concatenate([base, L[i], L[a], L[b]])): three += 1
    print('  unions with three blocks:', three)


def families():
    k = int(sys.argv[2]); secs = float(sys.argv[3]); rng = np.random.default_rng(int(sys.argv[4]))
    ny = int(sys.argv[5]) if len(sys.argv) > 5 else 3; nz = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    R = Ring(k); q = R.q; q0 = 1 << (k // 2)
    F0 = np.array([i for i in range(q) if int(R.fpow(np.array([i]), q0)[0]) == i]); assert len(F0) == q0
    X = np.repeat(np.arange(q), q0); W = np.tile(F0, q); N = len(X)
    EX = [e for e in range(q) if bin(e).count('1') <= 2]; EW = list(range(q0)); pw = {}

    def mon(i, j):
        if (i, j) not in pw:
            a = R.fpow(X, i) if i else np.full(N, 1); b = R.fpow(W, j) if j else np.full(N, 1); pw[(i, j)] = R.fmul(a, b)
        return pw[(i, j)]

    def poly(terms):
        acc = np.zeros(N, dtype=np.int64)
        for c, i, j in terms: acc = R.fadd(acc, R.fmul(np.full(N, c), mon(i, j)))
        return acc

    i0, i1 = np.triu_indices(N, 1)

    def cost(ty, tz):
        P = element(R, X, poly(ty), poly(tz))
        if len(np.unique(P)) < N: return 10 ** 9
        ps = R.padd(P[i0], P[i1]); _, c = np.unique(ps, return_counts=True)
        return int((c * (c - 1) // 2).sum() + np.isin(ps, R.padd(P, P)).sum())

    term = lambda: (int(rng.integers(1, q)), int(rng.choice(EX)), int(rng.choice(EW)))
    ty = [term() for _ in range(ny)]; tz = [term() for _ in range(nz)]
    cur = cost(ty, tz); best = cur; kept = (list(ty), list(tz)); t0 = time.time(); steps = 0; temp = max(1.0, 0.02 * N)
    while time.time() - t0 < secs:
        steps += 1; cy = list(ty); cz = list(tz); L = cy if rng.random() < ny / (ny + nz) else cz
        r = int(rng.integers(len(L))); c, i, j = L[r]; m = rng.random()
        L[r] = (int(rng.integers(1, q)), i, j) if m < 0.6 else ((c, int(rng.choice(EX)), j) if m < 0.8 else (c, i, int(rng.choice(EW))))
        new = cost(cy, cz)
        if new <= cur or rng.random() < np.exp((cur - new) / temp): ty, tz, cur = cy, cz, new
        if cur < best: best = cur; kept = (list(ty), list(tz))
        temp = max(0.3, temp * 0.9995)
    print('k', k, 'N', N, 'random set:', N ** 4 // (8 * 8 ** k), '| fewest coincidences:', best, 'after', steps,
          'steps | y:', kept[0], 'z:', kept[1])


def reduction():
    k = int(sys.argv[2]); R = Ring(k); q = R.q; q0 = 1 << (k // 2); rng = np.random.default_rng(1)
    one = lambda v: np.array([v])
    F0 = [i for i in range(q) if int(R.fpow(one(i), q0)[0]) == i]
    theta = next(i for i in range(1, q) if i not in F0)
    A = []; sums = set()
    for c in rng.permutation(q):
        c = int(c); new = {int(R.fadd(one(c), one(a))[0]) for a in A}
        if not (new & sums) and len(new) == len(A): A.append(c); sums |= new
        if len(A) == q0: break
    g = {a: int(R.fmul(one(theta), one(F0[i]))[0]) for i, a in enumerate(A)}
    P = []; cls = []
    for a in A:
        for y in F0:
            P.append(int(element(R, one(a), one(y), R.fmul(one(g[a]), R.fpow(one(y), 2)))[0])); cls.append(a)
    P = np.array(P); N = len(P); assert len(set(P.tolist())) == N
    by_sum = defaultdict(list)
    for i in range(N):
        for j in range(i, N): by_sum[int(R.padd(P[i], P[j]))].append((i, j))
    kinds = Counter()
    for pairs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(pairs, 2):
            if a == b and c == d: continue
            kinds[tuple(sorted((1 if cls[a] == cls[b] else 2, 1 if cls[c] == cls[d] else 2)))] += 1
    print('k', k, 'classes', len(A), 'size', N, 'coincidences by number of classes on the two sides:', dict(kinds))


def digits():
    for r in range(8, 0, -1):
        found = []
        for I in itertools.combinations(range(8), r):
            if 0 not in I: continue
            rel = [(x, y, z, w) for x in I for y in I for z in I for w in I if (x + y - z - w) % 8 == 0]
            for img in itertools.permutations(range(8), r):
                if img[0] == 0 and all(img[I.index(x)] ^ img[I.index(y)] == img[I.index(z)] ^ img[I.index(w)] for x, y, z, w in rel):
                    found.append((I, img)); break
        if found:
            print('largest size', r, '| sets:', [f[0] for f in found], '| one map:', found[0]); return


if __name__ == '__main__':
    {'blocks': blocks, 'families': families, 'reduction': reduction, 'digits': digits}[sys.argv[1]]()
