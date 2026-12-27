"""Cyclic case of Lander's conjecture on small note clocks (up to 500 notes).

Lists the parameters (v, k, λ) with 3 ≤ k ≤ v/2 and k(k − 1) = λ(v − 1) whose order n = k − λ
shares a prime with v, and keeps those that two classical tests do not rule out:

* v even ⇒ n is a square (M.-P. Schützenberger, 1949);
* the self-conjugate prime test: if p^j ≡ −1 modulo w for a divisor w of v, then an odd power of
  p in n is impossible, and p^(e/2) is bounded by v / w (R. J. Turyn, Character sums and
  difference sets, Pacific J. Math. 15 (1965), 319–346; see also D. Jungnickel, B. Schmidt,
  Difference sets: an update (1997), section 3).

Usage:
    python scripts/lander_small_clocks.py
"""
import sys
from math import gcd, isqrt

sys.stdout.reconfigure(encoding="utf-8")


def factorint(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def n_order(p, w):
    k, x = 1, p % w
    while x != 1:
        x = x * p % w
        k += 1
    return k


def self_conjugate(p, w):
    return w <= 2 or any(pow(p, j, w) == w - 1 for j in range(1, n_order(p, w) + 1))


def ruled_out(v, k, lam):
    n = k - lam
    if v % 2 == 0 and isqrt(n) ** 2 != n:
        return "square"
    for p, e in factorint(n).items():
        s, u = 0, v
        while u % p == 0:
            u //= p
            s += 1
        for w in divisors(u):
            if self_conjugate(p, w):
                if e % 2 and w > 1 and s == 0:
                    return f"odd power {p} mod {w}"
                if w * p**s > 1 and p ** (e // 2) > v // (w * p**s):
                    return f"large {p}^{e // 2} mod {w * p**s}"
    return None


if __name__ == "__main__":
    # known cyclic difference sets must survive the tests
    for t in [(7, 3, 1), (11, 5, 2), (13, 4, 1), (15, 7, 3), (21, 5, 1), (31, 6, 1), (35, 17, 8),
              (37, 9, 2), (40, 13, 4), (57, 8, 1), (121, 40, 13), (133, 33, 8), (156, 31, 6),
              (341, 85, 21), (364, 121, 40)]:
        assert ruled_out(*t) is None, t
    total, left = 0, []
    for v in range(3, 501):
        for k in range(3, v // 2 + 1):
            if k * (k - 1) % (v - 1) == 0:
                lam = k * (k - 1) // (v - 1)
                if gcd(v, k - lam) > 1:
                    total += 1
                    if not ruled_out(v, k, lam):
                        left.append((v, k, lam))
    print(f"up to 500 notes: {total} parameter sets with gcd(v, n) > 1, {len(left)} left:", left)
