"""60 onsets on 720 pulses: the sizes of the classes modulo 3 and 9 when both places in base 3 are linked.

A plan check, not a proof. For a spectral pair (A, B) the constraints are those of
`notes/problems/fuglede-720.md`, "The sizes of the classes modulo 3 and 9". Prints the patterns left.
"""
from itertools import combinations_with_replacement as cwr


def side(tops, other):
    """For each class size in `tops`, the triples of children with their integer m."""
    out = []
    for s in tops:
        opts = []
        for ch in cwr(range(0, 21), 3):
            if sum(ch) != s:
                continue
            for m in range(0, 21):
                if all(c * o >= 20 * m and (c * o - 20 * m) % 60 == 0 for c in ch for o in other):
                    opts.append((ch, m))
        out.append(opts)
    return out


n = 0
tops = [t for t in cwr(range(1, 59), 3) if sum(t) == 60]
for A in tops:
    for B in tops:
        if A > B or any(a * b % 60 for a in A for b in B):
            continue
        ca, cb = side(A, B), side(B, A)
        if all(ca) and all(cb) and any(m for o in ca for _, m in o) and any(m for o in cb for _, m in o):
            n += 1
            print("A mod 3", A, " B mod 3", B)
            print("   A mod 9", [sorted(o, key=lambda x: -x[1])[:6] for o in ca], [len(o) for o in ca])
            print("   B mod 9", [sorted(o, key=lambda x: -x[1])[:6] for o in cb], [len(o) for o in cb])
print(n, "patterns")
