"""Sidon sets (Babai and Sos) in (Z/8)^k by a smooth search: every element has a weight in [0, 1],
the weights follow a mean-field annealing of  F(w) = sum(w) - LAMBDA * V(w),  where V is the
multilinear count of forbidden coincidences of sums (V = number of coincidences when w is a set),
computed with Fourier transforms on the group. The result is rounded, repaired and filled greedily.

Usage: python3 scripts/sidon_smooth_search.py K RUNS [SEED] [LAMBDA] [STEPS] [ETA] [MODE] [T0]   (MODE 0 mean field, 1 logit steps)
"""
import sys, numpy as np
k = int(sys.argv[1]); RUNS = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
LAM = float(sys.argv[4]) if len(sys.argv) > 4 else 1.5; STEPS = int(sys.argv[5]) if len(sys.argv) > 5 else 400
ETA = float(sys.argv[6]) if len(sys.argv) > 6 else 0.05; MODE = int(sys.argv[7]) if len(sys.argv) > 7 else 0; TT0 = float(sys.argv[8]) if len(sys.argv) > 8 else 1.0
n = 8 ** k; shape = (8,) * k
idx = np.arange(n).reshape(shape)
digits = np.stack(np.unravel_index(np.arange(n), shape), 1)
dbl = np.ravel_multi_index(((2 * digits) % 8).T, shape)          # index of a + a
def conv(A, B): return np.real(np.fft.ifftn(np.fft.fftn(A) * np.fft.fftn(B)))
def corr(A, B): return np.real(np.fft.ifftn(np.conj(np.fft.fftn(A)) * np.fft.fftn(B)))   # sum_b A(b) B(a + b)
def parts(w):
    W = w.reshape(shape)
    D = np.bincount(dbl, weights=w, minlength=n)                 # D(s) = sum of w_c, 2c = s
    D2 = np.bincount(dbl, weights=w * w, minlength=n)
    P = (conv(W, W).ravel() - D2) / 2                            # P(s) = sum over pairs a < b, a + b = s
    return P, D
def V(w):
    P, D = parts(w)
    # sum over two different pairs of the same sum of y y', plus P D
    W = w.reshape(shape); Y2 = (conv(W * W, W * W).ravel() - np.bincount(dbl, weights=w ** 4, minlength=n)) / 2
    return float(np.sum((P * P - Y2) / 2 + P * D))
def gradV(w):
    P, D = parts(w); Q = P + D
    g = corr(w.reshape(shape), Q.reshape(shape)).ravel() - w * Q[dbl]      # sum over b != a of w_b Q(a + b)
    g -= w * (np.sum(w * w) - w * w)
    return g + P[dbl]
def add(a, b): return int(np.ravel_multi_index(((digits[a] + digits[b]) % 8), shape))
def finish(w, rng):
    """round, repair, fill; returns a Sidon set as a list"""
    order = list(np.argsort(-w + 1e-9 * rng.random(n)))
    S = []; pc = np.zeros(n, int); dc = np.zeros(n, int)
    A = ADD
    def can(v):
        if pc[A[v, v]]: return False
        if S:
            s = A[v, S]
            if pc[s].any() or dc[s].any(): return False
        return True
    for v in order:
        if can(v):
            if S: np.add.at(pc, A[v, S], 1)
            dc[A[v, v]] += 1; S.append(int(v))
    return S
if __name__ == "__main__":
    rng = np.random.default_rng(seed)
    ADD = np.ravel_multi_index(((digits[:, None, :] + digits[None, :, :]) % 8).transpose(2, 0, 1), shape).astype(np.int32)
    if "--check" in sys.argv:
        w = rng.random(n); eps = 1e-5; g = gradV(w)
        for a in rng.integers(0, n, 5):
            e = np.zeros(n); e[a] = eps
            print("grad", g[a], (V(w + e) - V(w - e)) / (2 * eps))
        for _ in range(3):
            S = rng.choice(n, 12, replace=False); w = np.zeros(n); w[S] = 1
            pc = np.zeros(n, int); dc = np.zeros(n, int)
            for i, a in enumerate(S):
                dc[add(a, a)] += 1
                for b in S[:i]: pc[add(a, b)] += 1
            print("V", V(w), int(np.sum(pc * (pc - 1) // 2 + pc * dc)))
        sys.exit()
    best = 0; sizes = []; base = []
    for run in range(RUNS):
        w = np.clip(1.0 / np.sqrt(n) * (1 + rng.standard_normal(n)), 0.001, 0.999)
        T0, T1 = TT0, 0.01
        for t in range(STEPS):
            T = T0 * (T1 / T0) ** (t / (STEPS - 1))
            f = 1 - LAM * gradV(w)
            if MODE == 0:
                target = 1 / (1 + np.exp(-np.clip(f / T, -40, 40)))
                w = (1 - ETA) * w + ETA * target
            else:                                   # logit dynamics: a small step uphill for every weight
                w = np.clip(w + ETA * w * (1 - w) * np.clip(f, -5, 5) + T * 0.01 * rng.standard_normal(n), 0.001, 0.999)
            w[0] = 1.0
        S = finish(w, rng); sizes.append(len(S))
        base.append(len(finish(rng.random(n), rng)))
        if len(S) > best:
            best = len(S); print("run", run, "size", best, "soft size %.1f" % w.sum(), "V %.2f" % V(w), flush=True)
            if best >= {2: 8, 3: 21, 4: 42}.get(k, 0): print(" ".join("".join(map(str, digits[v])) for v in sorted(S)), flush=True)
    print("k", k, "smooth: best", best, "mean %.2f" % np.mean(sizes), "| plain random greedy: best", max(base), "mean %.2f" % np.mean(base))
