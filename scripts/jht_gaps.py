"""Name the steps of the experts' trees that Rohrmeier's 2020 grammar cannot make.

    python scripts/jht_gaps.py <treebank.json> <output of scripts/TreebankGaps.lean>

For each span listed by the Lean script it looks up the node of the experts' tree and prints the
step as `<left head> + <right head> -> <head>`, each chord written as its root's distance in
semitones above the tune's tonic and its form, then the counts of each kind of step. No title is
printed.
"""

import json
import sys
from collections import Counter

from jht_convert import chord, pitch


def node_at(tree, i, j, start=0):
    """The node of the tree whose leaves are i..j-1, with the number of leaves below each node."""
    def size(t):
        return 1 if not t["children"] else sum(size(c) for c in t["children"])
    if start == i and size(tree) == j - i:
        return tree
    pos = start
    for c in tree["children"]:
        n = size(c)
        if pos <= i and j <= pos + n:
            return node_at(c, i, j, pos)
        pos += n
    return None


def rel(label, tonic):
    pc, form = chord(label)
    return f"{(pc - tonic) % 12}{form or 'M'}"


def main(src, gaps):
    data = json.load(open(src, encoding="utf-8"))
    kinds = Counter()
    roots = Counter()
    for line in open(gaps, encoding="utf-8", errors="replace"):
        line = line.strip()
        if not line or not line[0].isdigit():
            continue
        ident, *items = line.split("|")
        tune = data[int(ident)]
        tree = tune["trees"][0]["complete_constituent_tree"]
        key = tune["key"]
        tonic = pitch(key[0].upper() + key[1:])
        mode = "minor" if key[0].islower() else "major"
        for it in items:
            if it.startswith("root"):
                desc = f"{mode}: whole tune headed by {rel(tree['label'], tonic)}"
                roots[desc] += 1
                print(ident, desc)
                continue
            i, _, j = it.split(",")
            n = node_at(tree, int(i), int(j))
            left, right = n["children"]
            side = "R" if right["label"] == n["label"] else ("L" if left["label"] == n["label"] else "?")
            lp, lf = chord(left["label"])
            rp, rf = chord(right["label"])
            step = f"{(lp - rp) % 12}: {lf or 'M'} + {rf or 'M'} head {side}"
            kinds[step] += 1
            print(ident, mode, f"{rel(left['label'], tonic)} + {rel(right['label'], tonic)} -> {rel(n['label'], tonic)}",
                  f"(leaves {len(left['children']) == 0},{len(right['children']) == 0})")
    print("\nsteps by (left root above right root, forms, head side):")
    for k, v in kinds.most_common():
        print(f"  {v:3d}  {k}")
    print("\nroots:")
    for k, v in roots.most_common():
        print(f"  {v:3d}  {k}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
