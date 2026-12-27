"""Directed Hamiltonian cycles of Cay(Z_p x| Z_q; n, c) by descent: turn one straight site at a
time, keeping one loop.

The setting is that of scripts/fair_pq_directed.cpp and of the note
(notes/problems/gillibert-fair-traversal.md, "Every step forwards"): elements (z, k), z the site
in Z/p and k the level in Z/q, a set U of straight sites and the other sites turn sites, and

    n is  z -> z + r^k                (straight on),
    c is  k -> k + 1, z -> z + r^k    (turn to the next level, then one step in it).

With one turn site the walk is one loop. The descent starts there, with p - 1 straight sites,
and makes a straight site a turn site as long as some site allows it, chosen at random among
those that keep one loop. Site z allows it exactly when the loop, read at the q elements of z,
meets the levels in an order tau (the level met next after k is tau(k)) for which
k -> tau(k + 1) is one cycle of the q levels: after the change the walk leaves (z, k) for the
element that used to follow (z, k + 1).

At every state the program also checks a count. Number the elements along the loop from any one
of them, and call a step of a cycle a descent when it goes to a smaller number. With the cycles
(z, k) -> (z, k - 1) of the straight sites and the cycles g -> gc of the cosets of <c>,

    (descents of the sites - u) + (descents of the cosets - p) = (q - 1) u - p + 1.

(The loop is L = c o pi, pi the product of the site cycles, so a step h -> hc of a coset is a
descent exactly when the step of pi that arrives at h is not, apart from the one place where the
numbering wraps round; and each site cycle has q steps.) This is the count of trisections of a
map with one face, twice its genus: G. Chapuy, A new combinatorial identity for unicellular
maps, via a direct bijective approach, Adv. Appl. Math. 47 (2011) 874-893,
doi:10.1016/j.aam.2011.04.004, arXiv:1006.5053, Definition 2 and Lemma 3, p. 6 of the arXiv
version; here the map has a vertex for each coset and each site and an edge for each element.
For q = 3 a site can be turned exactly when its cycle has two descents.

A Hamiltonian cycle with u straight sites, less one arc of n, is a Hamiltonian path with
q u - 1 edges of n. For the set {n, c} alone the fairness proof of the note needs at most
(pq - 1)/2 of them, that is u <= (p - 1)/2 ("pair"); for every generating set on one line,
at most 2(pq - 1)/(q + 1) ("line"). The least number possible is (p - 1)/(q - 1), rounded up.

What it shows (nothing is proved by it; a descent that stops early says nothing about other
descents). With 5 descents for each case and the seed 1:
    3 7 200:   21 cases, 105 descents: 102 stop at (p - 1)/2, the least number possible there
               (a turning order), and 3 stop one site above it (p = 37, 73, 199)
    5 11 400:  34 cases, 170 descents: 168 stop within the pair allowance and 36 within the
               line allowance; they stop at 0.29 p to 0.74 p, 0.35 p on average. The two
               outside the pair allowance are for p = 31 (16 and 23 sites against 15)
    7 29 400:  33 cases, 165 descents: all within the pair allowance, 4 within the line
               allowance; 0.23 p to 0.45 p, 0.29 p on average
So a Hamiltonian cycle with more than (p - 1)/2 straight sites need not have a site that can be
turned, for q = 3 as for q = 5.

Usage:
    python3 scripts/fair_pq_descent.py Q LO HI [TRIES [SEED]]
        every prime p = 1 mod Q with LO <= p < HI and every r of order Q, one of r and 1/r;
        TRIES (5) descents each
"""
import random
import sys

from fair_pq_arith import elements_of_order, primes_with_q


def positions(p, q, pw, straight):
    """The place of each element along the loop from (0, 0), or None if there are several loops."""
    pos = {}
    z = k = 0
    while (z, k) not in pos:
        pos[(z, k)] = len(pos)
        if straight[z]:
            z = (z + pw[k]) % p
        else:
            k = (k + 1) % q
            z = (z + pw[k]) % p
    return pos if len(pos) == p * q else None


def can_turn(q, pos, z):
    """Whether making the straight site z a turn site keeps one loop."""
    levels = sorted(range(q), key=lambda k: pos[(z, k)])
    tau = {levels[j]: levels[(j + 1) % q] for j in range(q)}
    k, seen = tau[1 % q], 1
    while k != 0:
        k, seen = tau[(k + 1) % q], seen + 1
    return seen == q


def check_descents(p, q, pw, straight, pos):
    """The count of descents of the docstring, asserted."""
    u = sum(straight)
    sites = sum(pos[(z, (k - 1) % q)] < pos[(z, k)]
                for z in range(p) if straight[z] for k in range(q))
    cosets = 0
    for z in range(p):
        for k in range(q):
            k1 = (k + 1) % q
            cosets += pos[((z + pw[k1]) % p, k1)] < pos[(z, k)]
    assert (sites - u) + (cosets - p) == (q - 1) * u - p + 1


def descent(p, q, r, rng):
    """The number of straight sites at which one random descent stops."""
    pw = [pow(r, k, p) for k in range(q)]
    straight = [z != 0 for z in range(p)]
    while True:
        pos = positions(p, q, pw, straight)
        assert pos is not None
        check_descents(p, q, pw, straight, pos)
        free = [z for z in range(p) if straight[z] and can_turn(q, pos, z)]
        if not free:
            return sum(straight)
        straight[rng.choice(free)] = False


def main():
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    q, lo, hi = (int(x) for x in sys.argv[1:4])
    tries = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    cases = runs = in_pair = in_line = 0
    low, high, total = 1.0, 0.0, 0.0
    for p in primes_with_q(q, lo, hi):
        pair = (p - 1) // 2
        line = (2 * (p * q - 1) // (q + 1) + 1) // q
        least = -(-(p - 1) // (q - 1))
        for r in elements_of_order(p, q):
            if pow(r, p - 2, p) < r:
                continue
            ends = sorted(descent(p, q, r, rng) for _ in range(tries))
            cases += 1
            runs += tries
            in_pair += sum(u <= pair for u in ends)
            in_line += sum(u <= line for u in ends)
            low, high = min(low, ends[0] / p), max(high, ends[-1] / p)
            total += sum(ends) / p
            print(f"p = {p}, r = {r}: descents stop at {ends} straight sites "
                  f"(least {least}, line {line}, pair {pair})", flush=True)
    if runs:
        print(f"q = {q}, {lo} <= p < {hi}: {cases} cases, {runs} descents, {in_pair} within the "
              f"pair allowance, {in_line} within the line allowance; they stop at "
              f"{low:.2f} p to {high:.2f} p, {total / runs:.2f} p on average")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
