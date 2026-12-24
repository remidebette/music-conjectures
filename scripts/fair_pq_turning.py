"""Turning orders of Z/p for the groups of order p q, q >= 5, found by search and checked.

A *turning order* of Z/p for a residue t of multiplicative order q goes through every residue
once; the step from one residue to the next is + or - t^e, and the exponent e moves by 1 or -1
modulo q from each step to the next. `MusicConjectures/Paths/TurningOrder.lean` states it
(`HasTurningOrder`), and `fair_order_pq_of_turning` (`FairOrderThreePrime.lean`) shows that the
Cayley graphs of the non-abelian group of order p q are all fair once every such t has one. For
q = 3 there is a construction (`scripts/fair_pq.py`); for q >= 5 none is known, and this script
finds one for each t by search, order by order.

Method. The search keeps a path of residues with the exponent of each step. At an end of the
path it adds a residue not yet used when one fits; otherwise it rotates the path (join the end
to a residue inside the path and drop the step after it, which reverses the tail: L. Pósa,
Hamiltonian circuits in random graphs, Discrete Math. 14 (1976) 359-364), allowed when the exponents on both sides of the new step still differ by one; when
nothing fits it drops a few residues. The search is random with a fixed seed, so a run repeats.
`check` then tests the result from the definition alone, without the search's data.

Limits. A finite list of orders, not a proof for every p; the search is slow or fails for p in
the thousands, and some residues need a thousand runs. Whether a turning order exists for every
p, q and t is open.

Usage:
    uv run scripts/fair_pq_turning.py              # every order p q < 1000 with q >= 5 (45 s)
    uv run scripts/fair_pq_turning.py 2000         # ... below 2000 (an hour or more; 1673 and
                                                   # 1967 may end without one for every t)
    uv run scripts/fair_pq_turning.py 60 --show    # print the orders found
    uv run scripts/fair_pq_turning.py 1000 --json out/turning.json   # save them
"""

from __future__ import annotations

import json
import random
import sys
from pathlib import Path


def is_prime(n: int) -> bool:
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def roots(p: int, q: int) -> list[int]:
    """The residues t != 1 with t^q = 1 modulo p (q prime dividing p - 1)."""
    r = next(pow(g, (p - 1) // q, p) for g in range(2, p) if pow(g, (p - 1) // q, p) != 1)
    return sorted(pow(r, j, p) for j in range(1, q))


def check(p: int, q: int, t: int, xs: list[int], es: list[int]) -> bool:
    """`xs` holds every residue once, step k is + or - t^es[k], and es moves by 1 or -1 mod q."""
    if sorted(xs) != list(range(p)) or len(es) != p - 1:
        return False
    for k in range(p - 1):
        if (xs[k + 1] - xs[k]) % p not in (pow(t, es[k], p), -pow(t, es[k], p) % p):
            return False
        if k and (es[k] - es[k - 1]) % q not in (1, q - 1):
            return False
    return True


def search(p: int, q: int, t: int, seed: int, steps: int) -> tuple[list[int], list[int]] | None:
    """One random run of at most `steps` moves; the residues and the exponents of the steps."""
    rng = random.Random(seed)
    power = [pow(t, e, p) for e in range(q)]
    xs, es = [0], []
    used = {0}
    for _ in range(steps):
        if len(xs) == p:
            return xs, es
        if rng.random() < 0.5:
            xs.reverse()
            es.reverse()
        x = xs[-1]
        exps = [(es[-1] + 1) % q, (es[-1] - 1) % q] if es else list(range(q))
        new, turn = [], []
        for e in exps:
            for y in ((x + power[e]) % p, (x - power[e]) % p):
                if y not in used:
                    new.append((y, e))
                    continue
                i = xs.index(y)
                # joining the end to xs[i] drops the step xs[i] -> xs[i + 1]
                if i < len(xs) - 2 and (i == 0 or (e - es[i - 1]) % q in (1, q - 1)):
                    turn.append((i, e))
        if new:
            y, e = rng.choice(new)
            xs.append(y)
            es.append(e)
            used.add(y)
        elif turn:
            i, e = rng.choice(turn)
            xs[i + 1 :] = xs[:i:-1]
            es[i:] = [e] + es[:i:-1]
        elif len(xs) > 1 and rng.random() < 0.25:
            for _ in range(min(rng.randint(1, 3), len(xs) - 1)):
                used.discard(xs.pop())
                es.pop()
    return (xs, es) if len(xs) == p else None


def turning_order(p: int, q: int, t: int, tries: int = 3000) -> tuple[list[int], list[int]] | None:
    for seed in range(1, tries + 1):
        found = search(p, q, t, seed, 300 * p)
        if found:
            assert check(p, q, t, *found), (p, q, t)
            return found
    return None


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    args = sys.argv[1:]
    bound = int(args[0]) if args and args[0].isdigit() else 1000
    cases = sorted(
        (p * q, p, q)
        for q in range(5, bound)
        if is_prime(q)
        for p in range(q + 1, bound // q + 1)
        if is_prime(p) and p % q == 1
    )
    saved: dict[str, dict[str, list[int]]] = {}
    failed = []
    for n, p, q in cases:
        missing = []
        for t in roots(p, q):
            found = turning_order(p, q, t)
            if found is None:
                missing.append(t)
                continue
            saved[f"{p},{q},{t}"] = {"residues": found[0], "exponents": found[1]}
            if "--show" in args:
                print(f"p = {p}, q = {q}, t = {t}")
                print("  residues ", *found[0])
                print("  exponents", *found[1])
        print(f"order {n} = {p} x {q}: " + ("none found for t = " + str(missing) if missing
                                              else f"a turning order for each of the {q - 1} t"))
        failed += [(p, q, t) for t in missing]
    if "--json" in args:
        path = Path(args[args.index("--json") + 1])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(saved))
    print(f"{len(cases)} orders below {bound}, {len(failed)} residues without a turning order")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
