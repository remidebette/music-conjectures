"""Check lists of words of digits 0..7 as Sidon sets in the sense of Babai and Sos in (Z/8)^K:
all sums of two different elements are different, and none of them is a double a + a.

Usage: python3 scripts/sidon_check_words.py FILE     (blocks of words separated by lines starting with #)
"""
import sys
from collections import Counter
def check(words):
    S = [tuple(map(int, w)) for w in words]
    add = lambda a, b: tuple((x + y) % 8 for x, y in zip(a, b))
    pairs = Counter(add(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
    doubles = Counter(add(a, a) for a in S)
    ok = len(set(S)) == len(S) and all(v == 1 for v in pairs.values()) and not (set(pairs) & set(doubles))
    classes = Counter(tuple(d % 2 for d in a) for a in S)
    return ok, all(v == 1 for v in doubles.values()), sorted(Counter(classes.values()).items())
blocks = [[]]
for line in open(sys.argv[1]):
    if line.startswith("#"):
        if blocks[-1]: blocks.append([])
    else: blocks[-1] += line.split()
bad = False
for b in blocks:
    if not b: continue
    ok, strict, prof = check(b)
    bad |= not ok
    print(len(b), "words of", len(b[0]), "digits:", "Sidon" if ok else "NOT Sidon",
          "(also with different doubles)" if ok and strict else "", "| (elements in a class modulo 2G, number of such classes):", prof)
sys.exit(1 if bad else 0)
