"""The cases of the complete search for a Sidon set of N elements in (Z/8)^3, and its record.

A Sidon set (in the sense of Babai and Sos: a + b = c + d only when {a, b} = {c, d}, or a = b and
c = d) of G = (Z/8)^3 has a list of class sizes: m_x elements in the class x of G modulo 2G. The
count of differences by class leaves few lists: sum of m_x (m_x - 1) <= 70 (the 63 non-zero elements
of 2G, the 7 of order 2 twice), and sum of m_x m_(x + c) <= 64 for each class c other than 0
(`notes/problems/green31-above-cube-root.md`, "The other direction"). The affine maps of (Z/2)^3
lift to affine maps of G, which carry Sidon sets to Sidon sets, so one list per orbit is enough;
`scripts/sidon_cube_class_search.cpp` then searches each list completely.

Usage:
  sidon_cube_class_cases.py orbits [N]        the lists for N elements (22 by default) and their orbits
  sidon_cube_class_cases.py check RECORD      checks a record of a search: every orbit of lists has
                                              one case, with a list the search accepts, and no set
  sidon_cube_class_cases.py run RECORD SEARCH [MAX_NODES]   also runs again, with the compiled search
                                              program, the cases of at most MAX_NODES nodes (all by
                                              default: about 15 hours on one core for 22 elements) and
                                              compares branches, nodes and sets with the record

A record (`scripts/sidon_cube_class_search_22.tsv`) has one line per orbit: the list searched (one
arrangement of the orbit, with the classes 0, e_1, e_2, e_3 not empty), the rule, the number of
branches (partial sets of 7 elements), the number of nodes and the number of sets found.
"""
import itertools
import os
import subprocess
import sys


def pairs(m, c):
    return sum(m[x] * m[x ^ c] for x in range(8))


def lists(n):
    out = []

    def rec(pref, left):
        if len(pref) == 7:
            m = pref + [left]
            if sum(v * (v - 1) for v in m) <= 70 and all(pairs(m, c) <= 64 for c in range(1, 8)):
                out.append(tuple(m))
            return
        for v in range(min(left, 8) + 1):
            rec(pref + [v], left - v)

    rec([], n)
    return out


def affine_maps():
    """The 1344 maps x -> A x + t of (Z/2)^3, as permutations of the classes 0..7."""
    perms = []
    for cols in itertools.product(range(1, 8), repeat=3):
        lin = [(cols[0] if x & 1 else 0) ^ (cols[1] if x & 2 else 0) ^ (cols[2] if x & 4 else 0) for x in range(8)]
        if len(set(lin)) == 8:
            perms += [tuple(y ^ t for y in lin) for t in range(8)]
    return perms


def orbits(n):
    perms = affine_maps()
    seen, reps = set(), []
    for m in sorted(lists(n), reverse=True):
        if m not in seen:
            orb = {tuple(m[p[x]] for x in range(8)) for p in perms}
            seen |= orb
            reps.append((m, orb))
    return reps


def read_record(path):
    rows = []
    for line in open(path, encoding="utf-8"):
        t = line.split("\t")
        if line.startswith("#") or len(t) < 5:
            continue
        rows.append((tuple(int(v) for v in t[0].split()), int(t[1]), int(t[2]), int(t[3]), int(t[4])))
    return rows


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    mode = sys.argv[1]
    if mode == "orbits":
        n = int(sys.argv[2]) if len(sys.argv) > 2 else 22
        reps = orbits(n)
        print(sum(len(o) for _, o in reps), "lists,", len(reps), "orbits")
        for m, orb in reps:
            print(*m, "| lists in the orbit:", len(orb))
        return
    rows = read_record(sys.argv[2])
    reps = orbits(sum(rows[0][0]))
    most = int(float(sys.argv[4])) if len(sys.argv) > 4 else None
    ok = True
    for m, orb in reps:
        mine = [r for r in rows if r[0] in orb]
        if len(mine) != 1 or mine[0][4] != 0 or min(mine[0][0][x] for x in (0, 1, 2, 4)) < 1:
            ok = False
            print("orbit of", *m, ":", "no case" if not mine else "case %s, sets %d" % (mine[0][0], mine[0][4]))
    print(len(reps), "orbits,", len(rows), "cases,", sum(r[3] for r in rows), "nodes,", sum(r[4] for r in rows), "sets")
    if mode == "run":
        for arr, rule, branches, nodes, sets in sorted(rows, key=lambda r: r[3]):
            if most is not None and nodes > most:
                continue
            out = subprocess.run([sys.argv[3], "full"] + [str(v) for v in arr] + ["0", "-1", "7"],
                                 env=dict(os.environ, RULE=str(rule)), capture_output=True, text=True).stdout
            b = [line.split() for line in out.splitlines() if line.startswith("B ")]
            got = (len(b), sum(int(t[2]) for t in b), sum(int(t[3]) for t in b))
            same = got == (branches, nodes, sets)
            ok &= same
            print(*arr, "| rule", rule, "| branches, nodes, sets:", *got, "| same as the record" if same else "| DIFFERS", flush=True)
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
