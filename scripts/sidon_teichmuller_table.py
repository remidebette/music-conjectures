"""Write the Teichmuller units xi^0, ..., xi^(2^k - 2) of the Galois ring (Z/8)[x]/(f), as integers
with 3 bits per digit, for scripts/sidon_cube_orbits_shape.cpp. xi is the fourth power of x, of
order 2^k - 1 (f is a lift of a primitive polynomial modulo 2, so the order of x divides 4 (2^k - 1)).

Usage: python3 scripts/sidon_teichmuller_table.py K > TK.txt      (K = 4, 6, 8, 10)
"""
import sys
import numpy as np
# f = x^k + sum of c[i] x^i, the same polynomials as in the notes
POLY = {4: [1, 1, 0, 0], 6: [1, 1, 0, 0, 0, 0], 8: [1, 0, 1, 1, 1, 0, 0, 0], 10: [1, 0, 0, 1, 0, 0, 0, 0, 0, 0]}
k = int(sys.argv[1]); c = POLY[k]
C = np.zeros((k, k), dtype=object)
for i in range(1, k): C[i, i - 1] = 1
for i in range(k): C[i, k - 1] = (-c[i]) % 8
def mpow(M, e):
    R = np.eye(k, dtype=object); B = M.copy()
    while e:
        if e & 1: R = (R @ B) % 8
        B = (B @ B) % 8; e >>= 1
    return R
S = mpow(C, 4); q1 = 2 ** k - 1; I = np.eye(k, dtype=object)
assert (mpow(S, q1) == I).all() and all(not (mpow(S, q1 // p) == I).all() for p in range(2, q1) if q1 % p == 0)
v = np.zeros(k, dtype=object); v[0] = 1; out = []
for i in range(q1):
    out.append(sum(int(v[j]) << (3 * j) for j in range(k))); v = (S @ v) % 8
print(k); print(" ".join(map(str, out)))
