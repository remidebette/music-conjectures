"""Is the Teichmuller set T of (Z/8)^k, with one translated copy (1 + 2 c) T + g of it, a Sidon set of
2^(k + 1) elements in the sense of Babai and Sos, for some c in (Z/4)^k and g in (Z/8)^k?  Such a set is the
image of a cube of dimension k + 1 under a map of degree 3.  All c and g are tried.

  sidon_two_blocks.py K        (K = 3, 4: none)
"""
import sys
import itertools
import numpy as np
from sidon_sum_slices import Ring

k = int(sys.argv[1]); R = Ring(k); q = R.q; n = 8 ** k
Tp = R.pack(R.T)
G = np.arange(n, dtype=np.int64)
G = G[np.all(((G[:, None] >> (3 * np.arange(k))) & 7) < 8, axis=1)]
i0, i1 = np.triu_indices(2 * q, 1)
found = 0; tried = 0
for c in itertools.product(range(4), repeat=k):
    u = np.array([1] + [0] * (k - 1), dtype=np.int64) + 2 * np.array(c, dtype=np.int64)
    B = R.pack(R.mul(R.T, u % 8))
    P = np.concatenate([np.broadcast_to(Tp, (n, q)), R.padd(B[None, :], G[:, None])], axis=1)   # (n, 2q)
    ps = np.sort(R.padd(P[:, i0], P[:, i1]), axis=1)
    ok = (np.diff(ps, axis=1) != 0).all(axis=1)
    idx = np.nonzero(ok)[0]
    for j in idx:
        d = np.unique(R.padd(P[j], P[j]))
        if len(np.unique(P[j])) == 2 * q and not np.isin(ps[j], d).any():
            found += 1
            if found <= 3: print("c =", c, "g =", oct(int(G[j])), "set:", " ".join(oct(int(v))[2:] for v in sorted(P[j])))
    tried += n
print("k =", k, "tried", tried, "found", found)
