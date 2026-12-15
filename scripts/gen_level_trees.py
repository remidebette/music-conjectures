# /// script
# requires-python = ">=3.11"
# ///
"""Print the levels of the region enumerator as Lean search trees, for the kernel to check.

`MusicConjectures/Regions/LevelCheck.lean` checks a level of `level m sa sb dirs` (NoteGrid.lean) against
a tree of natural numbers instead of running `level` in the kernel. This script grows the levels
the way `level` does (a neighbour along `dirs` with a note not yet used, then the region moved to
the corner and its cells sorted) and prints each level as a balanced binary search tree of keys,
one key per region: bit 16 a + b set for each cell (a, b) (`LevelCheck.keyB`), and a witness: the
key of a region of the level before and the cell that grows it into this one.

The trees need not be right for the proof to be sound: the kernel checks that each level is what
the previous one grows into (`checkA`, `checkB`). The script only saves the kernel the search.

Usage (the two data files of the library; the data goes to standard output, redirect it to the
file of `--module`, here MusicConjectures/Regions/Data/TwelveNotesData.lean and TwelveHex/Data.lean):
    python scripts/gen_level_trees.py --n 12 --steps 4 3 --dirs square
        --module MusicConjectures.Regions.Data.TwelveNotesData --prefix sq
    python scripts/gen_level_trees.py --n 12 --steps 4 3 --dirs hex
        --module MusicConjectures.Regions.TwelveHex.Data --prefix hx --chunk 256
        --checks-dir MusicConjectures/Regions/TwelveHex --checks-prefix Checks
        --checks-ns TwelveHex --chain-from 7
(each command on one line).

With `--checks-dir` the script also writes the check modules (one per step, each level checked in
parts of `--chunk` keys). Measured on the 12-note hexagonal levels: one check module holds up to
about 18 GB while the kernel runs it, so the heavy steps are chained (`--chain-from`) and build
one at a time.
"""

import argparse
import sys

SQUARE = [(1, 0), (-1, 0), (0, 1), (0, -1)]
HEX = SQUARE + [(1, 1), (-1, -1)]


def levels(n, sa, sb, dirs):
    def note(c):
        return (sa * c[0] + sb * c[1]) % n

    def canon(cells):
        a = min(c[0] for c in cells)
        b = min(c[1] for c in cells)
        return tuple(sorted((c[0] - a, c[1] - b) for c in cells))

    lv = {((0, 0),): None}
    out = [lv]
    for _ in range(1, n):
        new = {}
        for r in lv:
            notes = {note(c) for c in r}
            for c in r:
                for v in dirs:
                    d = (c[0] + v[0], c[1] + v[1])
                    if note(d) not in notes:
                        new.setdefault(canon((d,) + r), (r, d))
        lv = new
        out.append(lv)
    return out


def key(region):
    """One bit per cell: bit 16 a + b for the cell (a, b) (`LevelCheck.keyB`)."""
    k = 0
    for a, b in region:
        assert 0 <= a < 15 and 0 <= b < 15
        k |= 1 << (16 * a + b)
    return k


def witness(parent):
    """The parent's key and the added cell, each coordinate shifted by one (`LevelCheck.wCell`)."""
    if parent is None:
        return 0
    r, (a, b) = parent
    assert 0 <= a + 1 < 32 and 0 <= b + 1 < 32
    return key(r) * 1024 + 32 * (a + 1) + (b + 1)


def tree(items):
    """A balanced tree over (key, witness) sorted by key, as a Lean term (`N` node, `E` leaf)."""
    if not items:
        return "E"
    mid = len(items) // 2
    k, w = items[mid]
    return f"(N {tree(items[:mid])} {k} {w} {tree(items[mid + 1:])})"


def build(items, name, chunk, defs):
    """Split a balanced tree into parts of at most `chunk` keys, each its own definition."""
    if not items:
        return ("leaf",)
    if len(items) <= chunk:
        nm = f"{name}_{len(defs)}"
        defs.append((nm, tree(items), len(items)))
        return ("part", nm)
    mid = len(items) // 2
    left = build(items[:mid], name, chunk, defs)
    right = build(items[mid + 1:], name, chunk, defs)
    return ("node", left, items[mid], right)


def term(st):
    if st[0] == "leaf":
        return "E"
    if st[0] == "part":
        return st[1]
    return f"(N {term(st[1])} {st[2][0]} {st[2][1]} {term(st[3])})"


def proof(st, f, lemma):
    """A proof that the check `f` holds on the whole tree, from one lemma per part."""
    if st[0] == "leaf":
        return f"(KTree.all_leaf_true {f})"
    if st[0] == "part":
        return lemma(st[1])
    k, w = st[2]
    return (f"(KTree.all_node_true {proof(st[1], f, lemma)}" + NL + "    "
            f"(by decide +kernel : {f} {k} {w} = true) {proof(st[3], f, lemma)})")


NL = chr(10)

CHECK_HEADER = """module

public import {data}

/-!
# Kernel checks of the levels, step {k} to {k1} (generated)

Printed by `scripts/gen_level_trees.py` (do not edit by hand). Part of the count proved from
`{data}`: each part of a level is checked by the kernel (`decide +kernel`) with
the checks of `LevelCheck`, and the parts are put together with
`KTree.all_node_true`. The levels are split into parts so that no single kernel check holds too
much memory, and the steps into modules so that they build in parallel.
-/

@[expose] public section

namespace {ns}

open FundamentalDomains NoteGrid LevelCheck {data_ns}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

"""


def write_checks(a, structs, dirsname):
    n, sa, sb = a.n, a.steps[0], a.steps[1]
    for k in range(len(structs) - 1):
        data_ns = a.namespace or a.module.rsplit(".", 1)[-1]
        out = [CHECK_HEADER.format(data=a.module, data_ns=data_ns, k=k, k1=k + 1, ns=a.checks_ns)]
        if a.chain_from is not None and k > a.chain_from:
            # heavy steps one after the other: each kernel check module holds many GB
            mod = a.module.rsplit(".", 1)[0] + "." + a.checks_prefix + str(k - 1)
            out[0] = out[0].replace("public import " + a.module + NL, "public import " + a.module + NL
                                    + "public import " + mod + NL, 1)

        def part_checks(j, f, tag, statement):
            st, parts = structs[j]
            for nm, _, _ in parts:
                out.append(f"theorem {tag}_{nm} : {nm}.all {f} = true := by decide +kernel" + NL)
            out.append(statement + " :=" + NL + "  " + proof(st, f, lambda nm: f"{tag}_{nm}")
                       + NL + NL)

        vf = "(fun k _ => validB k)"
        for j in ([0, 1] if k == 0 else [k + 1]):
            part_checks(j, vf, "valid", f"theorem valid{j} : validAll {a.prefix}{j} = true")
        part_checks(k, f"(growsB {n} {sa} {sb} {dirsname} {a.prefix}{k + 1})", "grow",
                    f"theorem grow{k} : checkA {n} {sa} {sb} {dirsname} {a.prefix}{k} "
                    f"{a.prefix}{k + 1} = true")
        part_checks(k + 1, f"(parentOK {n} {sa} {sb} {dirsname} {a.prefix}{k})", "parent",
                    f"theorem parent{k} : checkB {n} {sa} {sb} {dirsname} {a.prefix}{k} "
                    f"{a.prefix}{k + 1} = true")
        out.append(f"end {a.checks_ns}" + NL)
        path = a.checks_dir + "/" + a.checks_prefix + str(k) + ".lean"
        with open(path, "w", encoding="utf-8", newline=NL) as f:
            f.write("".join(out))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--steps", type=int, nargs=2, required=True)
    p.add_argument("--dirs", choices=["square", "hex"], required=True)
    p.add_argument("--module", required=True)
    p.add_argument("--namespace", help="namespace of the data module (default: its module name)")
    p.add_argument("--prefix", required=True)
    p.add_argument("--chunk", type=int, default=0,
                   help="split each level into parts of at most this many keys")
    p.add_argument("--checks-dir", help="also write one check module per step in this folder")
    p.add_argument("--checks-prefix", help="file and module name prefix of the check modules")
    p.add_argument("--checks-ns", help="namespace of the check modules")
    p.add_argument("--chain-from", type=int,
                   help="each check module after this step imports the one before, so that the "
                        "heavy ones build one at a time")
    a = p.parse_args()
    dirs = SQUARE if a.dirs == "square" else HEX
    lvs = levels(a.n, a.steps[0], a.steps[1], dirs)
    w = sys.stdout.write
    w("module\n\npublic import MusicConjectures.Regions.LevelCheck\n\n")
    w(f"/-!\n# Levels of the region enumerator, {a.n} notes, steps {a.steps[0]} and {a.steps[1]}, "
      f"{a.dirs} touching (generated)\n\n")
    w("Printed by `scripts/gen_level_trees.py` (do not edit by hand): level `k` as a search tree "
      "of keys,\none per region of `k + 1` cells (`LevelCheck.keyB`) with a "
      "witness. Sizes: "
      + ", ".join(str(len(l)) for l in lvs) + ".\nThe kernel checks these trees; they are data, "
      "not trusted.\n-/\n\n@[expose] public section\n\n")
    data_ns = a.namespace or a.module.rsplit(".", 1)[-1]
    w(f"namespace {data_ns}\n\nopen LevelCheck\n\n")
    w("set_option maxRecDepth 100000\n\n")
    w("local notation \"E\" => KTree.leaf\nlocal notation \"N\" => KTree.node\n\n")
    structs = []
    for k, lv in enumerate(lvs):
        items = sorted((key(r), witness(q)) for r, q in lv.items())
        if a.chunk:
            parts = []
            st = build(items, f"{a.prefix}{k}", a.chunk, parts)
            for nm, t, size in parts:
                w(f"/-- A part of level {k}: {size} regions. -/\ndef {nm} : KTree :=\n  {t}\n\n")
            structs.append((st, parts))
            body = term(st)
        else:
            body = tree(items)
        w(f"/-- Level {k}: {len(items)} regions of {k + 1} cells. -/\n")
        w(f"def {a.prefix}{k} : KTree :=\n  {body}\n\n")
    w(f"end {data_ns}\n")
    if a.checks_dir:
        write_checks(a, structs, "squareDirs" if a.dirs == "square" else "hexDirs")


if __name__ == "__main__":
    main()
