# /// script
# requires-python = ">=3.11"
# ///
"""Head-final chord grammars: the greedy parser, and whether a finite automaton could do.

Words. A *head-final grammar* on a finite set of chords has rules X -> Y X for Y in a set D(X)
of chords allowed before X (prolongation: X in D(X); preparation: its dominant, and so on), and
X -> X (a chord is its own surface). The chord strings derived from a chord r are the readings,
in order, of trees whose every chord is a dependent of a later chord: the language L(r).

What this script does, computed, nothing proved (the proved part is
`MusicConjectures/Grammar/HarmonySyntax.lean`: with prolongation and applied dominants only, L is not
regular, on every note clock):

1. `check_greedy`: reading left to right with a stack of finished subtrees, each new chord y takes
   as its dependents the longest run on top of the stack lying in D(y). For random grammars on 4
   chords and every string up to length 7, this greedy parser accepts exactly L(r) (compared
   with a CYK parse of the grammar).
2. `completion`: for chords named by their roots on 12 notes, and four rule sets, the fewest
   chords needed to complete a given opening to a string of L(C). A finite automaton with N states
   can always complete within N chords, so a completion length that grows without bound with the
   opening shows that L(C) is not regular. Printed: rising chains of fifths (and of whole tones)
   against the fewest closing chords.

Usage: `uv run scripts/harmony_syntax.py`.
"""

import itertools
import random
from collections import deque


def greedy(w, D, r):
    st = []
    for y in w:
        while st and st[-1] in D[y]:
            st.pop()
        st.append(y)
    return st == [r]


def cyk(w, D, r, alphabet):
    m = len(w)
    T = {}
    for i in range(m):
        T[i, i + 1] = {w[i]}
    for ln in range(2, m + 1):
        for i in range(m - ln + 1):
            j = i + ln
            s = set()
            for k in range(i + 1, j):
                for X in T[k, j]:
                    if any(Y in D[X] for Y in T[i, k]):
                        s.add(X)
            T[i, j] = s
    return m > 0 and r in T[0, m]


def check_greedy(trials=30, n=4, maxlen=7, seed=1):
    rng = random.Random(seed)
    alphabet = list(range(n))
    bad = 0
    for _ in range(trials):
        D = {x: {x} | {y for y in alphabet if rng.random() < 0.35} for x in alphabet}
        for m in range(1, maxlen + 1):
            for w in itertools.product(alphabet, repeat=m):
                if greedy(w, D, 0) != cyk(w, D, 0, alphabet):
                    bad += 1
    print(f"greedy parser against CYK: {trials} random grammars on {n} chords, strings up to {maxlen}: {bad} differences")


def stack_after(w, D):
    st = []
    for y in w:
        while st and st[-1] in D[y]:
            st.pop()
        st.append(y)
    return tuple(st)


def completion(prefix, D, r, n=12):
    """Fewest chords to append so that the greedy parse ends on [r].

    Each appended chord that reaches the opening's stack must first take the appended chord
    before it as a dependent, so a shortest completion is a chain y1, y2, ..., yk = r with
    y(j) in D(y(j+1)), each eating the longest run left on top of the stack within D(y(j)).
    Breadth first on (chords eaten, last chord)."""
    s = stack_after(prefix, D)[::-1]  # top first
    if s == (r,):
        return 0
    def eat(i, y):
        while i < len(s) and s[i] in D[y]:
            i += 1
        return i
    start = [(eat(0, y), y) for y in range(n)]
    dist = {st: 1 for st in start}
    q = deque(start)
    while q:
        i, y = q.popleft()
        if i == len(s) and y == r:
            return dist[i, y]
        for y2 in range(n):
            if y in D[y2]:
                st = (eat(i, y2), y2)
                if st not in dist:
                    dist[st] = dist[i, y] + 1
                    q.append(st)
    return None


RULES = {
    "prolong + V/X": [0, 7],
    "prolong + V/X + IV/X (plagal)": [0, 7, 5],
    "prolong + V/X + vii°/X + ii/X": [0, 7, 11, 2],
    "prolong + V/X + vii°/X + ii/X + IV/X": [0, 7, 11, 2, 5],
}


def main():
    import sys
    sys.stdout.reconfigure(encoding='utf-8')
    check_greedy()
    for name, ivs in RULES.items():
        D = {x: {(x + i) % 12 for i in ivs} for x in range(12)}
        for step, label in ((7, "rising fifths"), (2, "rising whole tones")):
            row = []
            for L in (4, 8, 12, 16, 20, 24):
                pre = [(step * i) % 12 for i in range(L + 1)]
                row.append(completion(pre, D, 0))
            print(f"{name:40s} {label:18s} openings of 5..25 chords, fewest closing chords: {row}")


if __name__ == "__main__":
    main()
