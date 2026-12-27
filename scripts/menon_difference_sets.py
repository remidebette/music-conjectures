"""Menon (Hadamard) difference sets on the abelian groups of order 36.

A Menon difference set has parameters (4u², 2u² − u, u² − u): its ±1 indicator (−1 on the set)
has every nontrivial periodic autocorrelation equal to 0. On the cyclic group ℤ/36 (a note clock
of 36 notes) there is none (Turyn 1965; for every u > 1, openai/math family 179). This script

* checks a 15-element difference set with λ = 6 in ℤ/4 × ℤ/3 × ℤ/3, which shows that the
  cyclic Sylow 3-subgroup used by family 179's alternating-product step cannot be dropped;
* runs a short simulated-annealing search on each group given, which finds a set in
  ℤ/4 × ℤ/3 × ℤ/3 and ℤ/2 × ℤ/6 × ℤ/3 and none in ℤ/2 × ℤ/2 × ℤ/9 or ℤ/4 × ℤ/9 (= ℤ/36);
  no set there is what the exponent bound says (D. Jungnickel, B. Schmidt, *Difference sets: an
  update*, Theorem 2.5; notes/problems/wp-lander-s-conjecture.md).
  A failed search proves nothing.

Usage:
    python scripts/menon_difference_sets.py            # the check, then searches on the four groups
    python scripts/menon_difference_sets.py 4 3 3      # search one group
"""

import itertools
import math
import random
import sys
from collections import Counter

sys.stdout.reconfigure(encoding="utf-8")

# Found by the search below; elements of ℤ/4 × ℤ/3 × ℤ/3.
EXAMPLE = [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 2), (1, 0, 1), (1, 1, 0),
           (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (3, 0, 2), (3, 1, 0), (3, 2, 1)]


def differences(dims, D):
    """How often each nonzero difference occurs among ordered pairs of D."""
    return Counter(tuple((x - y) % m for x, y, m in zip(a, b, dims)) for a in D for b in D if a != b)


def is_difference_set(dims, D, lam):
    c = differences(dims, D)
    return len(c) == math.prod(dims) - 1 and set(c.values()) == {lam}


def search(dims, restarts=40, steps=20000, seed=1):
    """Anneal a ±1 function with all nontrivial periodic autocorrelations 0; return its −1 set."""
    rng = random.Random(seed)
    els = list(itertools.product(*(range(m) for m in dims)))
    n = len(els)
    pos = {e: i for i, e in enumerate(els)}
    add = [[pos[tuple((x + y) % m for x, y, m in zip(a, b, dims))] for b in els] for a in els]
    sub = [[pos[tuple((x - y) % m for x, y, m in zip(a, b, dims))] for b in els] for a in els]
    for _ in range(restarts):
        h = [rng.choice((1, -1)) for _ in range(n)]
        P = [sum(h[j] * h[add[j][t]] for j in range(n)) for t in range(n)]
        cost = sum(p * p for p in P[1:])
        T = 40.0
        for _ in range(steps):
            j = rng.randrange(n)
            # flipping h[j] changes P[t] by −2 h[j] (h[j + t] + h[j − t]) for t ≠ 0
            dP = [0] * n
            for t in range(1, n):
                dP[t] = -2 * h[j] * (h[add[j][t]] + h[sub[j][t]]) if add[j][t] != j else 0
            new = sum((P[t] + dP[t]) ** 2 for t in range(1, n))
            if new <= cost or rng.random() < math.exp((cost - new) / T):
                h[j] = -h[j]
                P = [P[t] + dP[t] for t in range(n)]
                cost = new
                if cost == 0:
                    return [e for e, s in zip(els, h) if s < 0]
            T = max(0.5, T * 0.9997)
    return None


def report(dims):
    name = " × ".join(f"ℤ/{m}" for m in dims)
    D = search(dims)
    if D is None:
        print(f"{name}: none found")
        return
    k = len(D)
    u = math.isqrt(math.prod(dims) // 4)
    # the −1 set or its complement has 2u² − u elements
    if k != 2 * u * u - u:
        D = [e for e in itertools.product(*(range(m) for m in dims)) if e not in D]
    print(f"{name}: found, {len(D)} elements, difference set:",
          is_difference_set(dims, D, u * u - u))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        report(tuple(int(a) for a in sys.argv[1:]))
    else:
        print("example in ℤ/4 × ℤ/3 × ℤ/3 is a (36, 15, 6) difference set:",
              is_difference_set((4, 3, 3), EXAMPLE, 6))
        for dims in [(4, 3, 3), (2, 6, 3), (2, 2, 9), (4, 9)]:
            report(dims)
