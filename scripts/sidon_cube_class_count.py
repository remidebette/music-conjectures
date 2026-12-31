"""Count, straight from the definition, of the Sidon sets of (Z/8)^K with a given list of class sizes.

Counts the subsets of (Z/8)^K that contain 0, e_1, .., e_K, have m_x elements in the class x of the
group modulo its doubles (x = sum of (x_i mod 2) 2^i), and are Sidon in the sense of Babai and Sos
(a + b = c + d only when {a, b} = {c, d}, or a = b and c = d). It goes class by class through all the
choices, so it is for small lists only: a count to compare with `scripts/sidon_cube_class_search.cpp`
(K = 3, the number of sets found by `full`), with which it shares no code.

Usage:
  sidon_cube_class_count.py K m_0 .. m_(2^K - 1)     for instance: 2 4 2 2 0 (4 sets), 3 2 1 1 0 2 0 0 0
"""
import itertools
import sys


def main():
    k = int(sys.argv[1])
    m = [int(v) for v in sys.argv[2:2 + 2 ** k]]
    group = list(itertools.product(range(8), repeat=k))

    def cls(a):
        return sum((a[i] & 1) << i for i in range(k))

    def is_sidon(s):
        sums = {}
        for i, a in enumerate(s):
            for b in s[i:]:
                sums.setdefault(tuple((x + y) % 8 for x, y in zip(a, b)), []).append(a == b)
        return all(len(v) == 1 or all(v) for v in sums.values())

    frame = [tuple([0] * k)] + [tuple(1 if j == i else 0 for j in range(k)) for i in range(k)]
    need = m[:]
    for f in frame:
        need[cls(f)] -= 1
    assert min(need) >= 0, "the classes of 0, e_1, .., e_K must not be empty"
    by_class = [[g for g in group if cls(g) == x and g not in frame] for x in range(2 ** k)]

    def count(x, cur):
        if x == 2 ** k:
            return 1
        return sum(count(x + 1, cur + list(c)) for c in itertools.combinations(by_class[x], need[x])
                   if is_sidon(cur + list(c)))

    print(count(0, frame))


if __name__ == "__main__":
    main()
