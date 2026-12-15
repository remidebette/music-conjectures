"""The metrical strength of every chord of the Jazz Harmony Treebank's analysed tunes.

    python scripts/jht_metre.py <treebank.json> <out.txt>

One line a tune, `<id>|<strength> <strength> ...`, for the leaves of the same tree as
`jht_convert.py`. The strength of a chord that does not start on the first beat of a bar is 0; on
a first beat it is 1, and one more for each time 2 divides the number of bars before it (2: every
other bar, 3: every fourth, 4: every eighth, 5 at most). The bars are counted from the start of the
tune, so a tune with a section of an odd length is read wrongly after it. The treebank's
`turnaround` field says where the tree ends: after the last chord, some chords before it, or on the
first chord played again, which then counts as the bar after the last.
"""

import difflib
import json
import sys

from jht_convert import spans


def strength(bar, beat):
    if beat != 1:
        return 0
    v, m = 1, bar - 1
    while m % 2 == 0 and v < 5:
        m //= 2
        v += 1
    return v


def main(src, dst):
    out, odd = [], []
    for i, tune in enumerate(json.load(open(src, encoding="utf-8"))):
        if "trees" not in tune:
            continue
        leaves, _ = spans(tune["trees"][0]["complete_constituent_tree"])
        when = list(zip(tune["measures"], tune["beats"]))
        chords = tune["chords"] + tune["chords"][:1]
        when.append((when[-1][0] + 1, 1))
        if chords[:len(leaves)] == leaves:
            place = when[:len(leaves)]
        else:  # the leaves are not a prefix of the chords: match what can be matched
            place = [None] * len(leaves)
            for a, b, n in difflib.SequenceMatcher(None, leaves, chords, False).get_matching_blocks():
                place[a:a + n] = when[b:b + n]
            odd.append((i, len(leaves), len(chords) - 1, place.count(None)))
        out.append(f"{i}|{' '.join(str(strength(*p)) if p else '0' for p in place)}")
    with open(dst, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print(len(out), "tunes; leaves that are not the first chords, as (id, leaves, chords, unmatched):", odd)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
