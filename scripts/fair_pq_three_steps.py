"""Turning orders with three step sizes only, and their picture as domino tilings (a search).

`scripts/fair_pq_turning.py` looks for a turning order of Z/p for a residue t of order q: every
residue once, steps + or - t^e, the exponent e moving by one modulo q. Here the exponent stays in
0, 1, 2: the steps are +-1, +-t, +-t^2 and every second step is +-t. The order q of t plays no
part any more, so t is any residue with t^2 not 1 or -1 (when t^2 = -1 there are only two step
sizes, and t has order 4, which is not the order of an element of our groups).

Statement tested (open; it would settle the groups of order p q for every p):

    for p prime and t with t^2 different from 1 and -1 modulo p, Z/p has an order of all its
    residues whose steps are alternately +-t and one of +-1, +-t^2.

The same after dividing by t: the steps are alternately +-1 and one of +-t, +-1/t. The steps +-1
then pair the residues as dominoes {1, 2}, {3, 4}, ..., {p - 2, p - 1}, with 0 last, and the other
steps are edges of the grid of Z/p with the two directions t and 1/t. The order exists exactly
when this grid, less one residue (the hole, where the order starts), has a tiling by dominoes
along t or 1/t that, together with the first dominoes, forms a single path from the hole to 0.

Two searches, both random with fixed seeds:
- `three_steps`: the search of `fair_pq_turning.py` (a path rotated at its ends), exponents 0, 1, 2;
- `tiling`: start from the tiling by t alone, flip two parallel dominoes or slide the hole, and
  keep a move that does not raise the number of loops.
Each result is tested from the definition (`check`). Residues are taken up to t -> -t and
t -> 1/t, which do not change the statement.

Limits. A search: a failure decides nothing. `three_steps` finds an order for every t up to
p = 113; above, it misses some small t. `tiling` finds one for every t up to p = 401, and has
left a few undecided above (the note of the problem lists them).

Usage:
    uv run scripts/fair_pq_three_steps.py            # every t for p < 80, both searches
    uv run scripts/fair_pq_three_steps.py 114        # ... for p < 114 (about 40 s)
"""

from __future__ import annotations

import random
import sys


def is_prime(n: int) -> bool:
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def check(p: int, t: int, xs: list[int]) -> bool:
    """Every residue once; steps alternately +-t and one of +-1, +-t^2 (either kind first)."""
    if sorted(xs) != list(range(p)):
        return False
    kinds = [{t, p - t}, {1, p - 1, t * t % p, -t * t % p}]
    steps = [(b - a) % p for a, b in zip(xs, xs[1:])]
    return any(all(s in kinds[(k + first) % 2] for k, s in enumerate(steps)) for first in (0, 1))


def three_steps(p: int, t: int, seed: int, steps: int) -> list[int] | None:
    """One run of the rotation search, the exponent of each step in 0, 1, 2."""
    rng = random.Random(seed)
    power = [1, t, t * t % p]
    xs, es = [0], []
    used = {0}
    for _ in range(steps):
        if len(xs) == p:
            return xs
        if rng.random() < 0.5:
            xs.reverse()
            es.reverse()
        x = xs[-1]
        exps = [e for e in (es[-1] + 1, es[-1] - 1) if 0 <= e <= 2] if es else [0, 1, 2]
        new, turn = [], []
        for e in exps:
            for y in ((x + power[e]) % p, (x - power[e]) % p):
                if y not in used:
                    new.append((y, e))
                    continue
                i = xs.index(y)
                if i < len(xs) - 2 and (i == 0 or abs(e - es[i - 1]) == 1):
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
    return xs if len(xs) == p else None


def partner(y: int) -> int:
    """The other half of the first domino of y (y not 0)."""
    return y + 1 if y % 2 else y - 1


def path_from(p: int, tile: list[int | None], hole: int) -> list[int]:
    """The path of first dominoes and tiling dominoes from the hole, up to 0."""
    ys = [hole]
    while ys[-1] != 0:
        ys.append(partner(ys[-1]))
        nxt = tile[ys[-1]]
        assert nxt is not None
        ys.append(nxt)
    return ys


def pieces(p: int, tile: list[int | None], hole: int) -> int:
    """The path from the hole to 0, and the number of loops beside it, plus one."""
    seen = set(path_from(p, tile, hole))
    count = 1
    for v in range(1, p):
        w = v
        fresh = w not in seen
        while w not in seen:
            seen.add(w)
            w = partner(w)
            seen.add(w)
            nxt = tile[w]
            assert nxt is not None
            w = nxt
        count += fresh
    return count


def tiling(p: int, t: int, seed: int, moves: int) -> list[int] | None:
    """Flips and slides from the tiling by t; the order, in the residues before dividing by t."""
    rng = random.Random(seed)
    m = pow(t, -1, p)
    gens = [t, p - t, m, p - m]
    tile: list[int | None] = [None] * p
    for i in range(2, (p - 1) // 2 + 1):
        a, b = (2 * i - 1) * t % p, 2 * i * t % p
        tile[a], tile[b] = b, a
    tile[t], tile[0] = 0, t
    hole = 2 * t % p
    count = pieces(p, tile, hole)
    for _ in range(moves):
        if count == 1:
            return [y * t % p for y in path_from(p, tile, hole)]
        if rng.random() < 0.3:  # slide the hole
            a = (hole + rng.choice(gens)) % p
            b = tile[a]
            if b is None or b == 0:
                continue
            tile[hole], tile[a], tile[b] = a, hole, None
            after = pieces(p, tile, b)
            if after <= count or rng.random() < 0.2:
                count, hole = after, b
            else:
                tile[b], tile[a], tile[hole] = a, b, None
        else:  # flip two parallel dominoes
            a = rng.randrange(p)
            b = tile[a]
            s = rng.choice(gens)
            if b is None:
                continue
            c, d = (a + s) % p, (b + s) % p
            if hole in (c, d) or c == b or d == a or tile[c] != d:
                continue
            tile[a], tile[c], tile[b], tile[d] = c, a, d, b
            after = pieces(p, tile, hole)
            if after <= count or rng.random() < 0.2:
                count = after
            else:
                tile[a], tile[b], tile[c], tile[d] = b, a, d, c
    return None


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    total = 0
    missed: dict[str, list[tuple[int, int]]] = {"three_steps": [], "tiling": []}
    for p in [x for x in range(7, bound) if is_prime(x)]:
        for t in range(2, p - 1):
            inv = pow(t, -1, p)
            if t != min(t, p - t, inv, p - inv) or t * t % p in (1, p - 1):
                continue
            total += 1
            runs = {
                "three_steps": (three_steps(p, t, seed, 15 * p) for seed in range(1, 4001)),
                "tiling": (tiling(p, t, seed, 400 * p) for seed in range(1, 6)),
            }
            for name, tries in runs.items():
                found = next(filter(None, tries), None)
                if found is None:
                    missed[name].append((p, t))
                else:
                    assert check(p, t, found), (name, p, t)
    print(f"{total} residues t (up to sign and inverse) for the primes below {bound}")
    for name, bad in missed.items():
        print(f"  {name}: an order found and tested for {total - len(bad)}; none found for {bad}")
    sys.exit(1 if any(missed.values()) else 0)


if __name__ == "__main__":
    main()
