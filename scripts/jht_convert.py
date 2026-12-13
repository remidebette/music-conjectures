"""Turn the Jazz Harmony Treebank into plain lines for scripts/TreebankEval.lean.

The treebank (Harasim, Finkensiep, Ericson, O'Donnell and Rohrmeier, "The Jazz Harmony Treebank",
ISMIR 2020; https://github.com/DCMLab/JazzHarmonyTreebank, CC BY-NC-SA 4.0) is not in this
repository. Run with the path of its `treebank.json` and of the output file, both outside it:

    python scripts/jht_convert.py <treebank.json> <out.txt> [--key-from-head]

With `--key-from-head` the key of a tune is read from the chord that heads the experts' tree (its
root, minor when the chord is minor) and not from the tune's `key` field: in a few tunes the two
differ, and the grammar's start symbol must be the tonic the tree is about.

Each analysed tune gives one line, numbered by its place in the file and without its title:

    <id>|<tonic pitch class> <minor 0/1>|<pc>:<quality> ...|<i>,<j> ...

the chords are the leaves of the first `complete_constituent_tree`; the spans are its inner nodes
(`i` the first leaf, `j` one past the last, 0-based). Quality names are those of `Progression.Quality`.
"""

import json
import re
import sys
from collections import Counter

PC = {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}

# Treebank chord forms (its readme) to our qualities. Forms the 2020 grammar has no kind for are
# sent to the nearest one and counted in the report: m6 and m^7 to min, + to dom7.
QUALITY = {"": "maj", "^": "maj", "^7": "maj7", "6": "six", "7": "dom7", "m": "min",
           "m7": "min7", "m6": "min", "m^7": "min", "%7": "hdim", "%": "hdim", "o7": "dim7",
           "o": "dim", "sus": "dom7sus4", "sus7": "dom7sus4", "+": "dom7", "+7": "dom7"}
APPROX = {"m6", "m^7", "+", "+7"}


def pitch(name):
    pc = PC[name[0]]
    for acc in name[1:]:
        pc += {"#": 1, "b": -1, "-": -1}[acc]
    return pc % 12


def chord(label):
    m = re.fullmatch(r"([A-G][#b]?)(.*)", label)
    return pitch(m.group(1)), m.group(2)


def spans(tree, start=0):
    """The leaves of a tree and the spans of its inner nodes."""
    if not tree["children"]:
        return [tree["label"]], []
    leaves, out = [], []
    pos = start
    for child in tree["children"]:
        ls, sp = spans(child, pos)
        leaves += ls
        out += sp
        pos += len(ls)
    out.append((start, pos))
    return leaves, out


def main(src, dst, from_head=False):
    data = json.load(open(src, encoding="utf-8"))
    forms = Counter()
    lines = []
    moved = 0
    for i, tune in enumerate(data):
        if "trees" not in tune:
            continue
        leaves, sp = spans(tune["trees"][0]["complete_constituent_tree"])
        key = tune["key"]
        tonic = pitch(key[0].upper() + key[1:])
        minor = 1 if key[0].islower() else 0
        if from_head:
            head_pc, head_form = chord(tune["trees"][0]["complete_constituent_tree"]["label"])
            head_minor = 1 if head_form.startswith("m") else 0
            if (head_pc, head_minor) != (tonic, minor):
                moved += 1
            tonic, minor = head_pc, head_minor
        cs = []
        for lab in leaves:
            pc, form = chord(lab)
            forms[form] += 1
            cs.append(f"{pc}:{QUALITY[form]}")
        lines.append(f"{i}|{tonic} {minor}|{' '.join(cs)}|{' '.join(f'{a},{b}' for a, b in sp)}")
    with open(dst, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    approx = sum(n for f_, n in forms.items() if f_ in APPROX)
    print(f"{len(lines)} trees, {sum(forms.values())} chords, {approx} with an approximated form:",
          dict(forms.most_common()))
    if from_head:
        print(f"{moved} tunes whose tree is not headed by the tonic of their key field")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], "--key-from-head" in sys.argv[3:])
