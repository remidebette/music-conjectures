"""Arithmetic shared by the fair_pq_*.py scripts (notes/problems/gillibert-fair-traversal.md,
"Groups of order pq"): primes p = 1 modulo q, and the residues of order q modulo p.

Usage: imported by the scripts, which are run from the repository root or from scripts/.
"""


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def primes_with_q(q, lo, hi):
    """The primes p = 1 modulo q with lo <= p < hi."""
    return [p for p in range(max(lo, q + 1), hi) if p % q == 1 and is_prime(p)]


def element_of_order(p, q):
    """A residue of order q modulo the prime p = 1 mod q (q prime): g^((p - 1)/q) for the
    least g >= 2 that does not give 1."""
    return next(r for r in (pow(g, (p - 1) // q, p) for g in range(2, p)) if r != 1)


def elements_of_order(p, q):
    """The q - 1 residues r != 1 with r^q = 1 modulo p, in increasing order (q prime)."""
    r = element_of_order(p, q)
    return sorted(pow(r, j, p) for j in range(1, q))
