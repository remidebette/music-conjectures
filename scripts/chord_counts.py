"""Which counts of tonic, subdominant and dominant functions a phrase can have (pure Python).

Enumerates, up to a length, the words of the region level of Rohrmeier's 2011 grammar,
rules (4)-(10): TR -> DR t | TR DR | TR TR | t, DR -> SR d | DR DR | d, SR -> SR SR | s,
and compares their counts (t, s, d) with the set proved in
MusicConjectures/Grammar/FunctionCounts.lean: at least one t, and a d whenever there is an s.

Also explores the diatonic-fifth rule of the same grammar on the seven degrees, rule (18):
X -> (the degree a fifth above X) X, with each degree also written as its chord, with or without
the repetition rule (28) x -> x x. This part is exploration only.

Run: python scripts/chord_counts.py
"""

RULES = {
    "TR": [["DR", "t"], ["TR", "DR"], ["TR", "TR"], ["t"]],
    "DR": [["SR", "d"], ["DR", "DR"], ["d"]],
    "SR": [["SR", "SR"], ["s"]],
}


def words(rules, start, maxlen):
    """All terminal words of length <= maxlen derivable from start (no rule shortens a form)."""
    seen, out, todo = set(), set(), [(start,)]
    while todo:
        form = todo.pop()
        if form in seen or len(form) > maxlen:
            continue
        seen.add(form)
        i = next((k for k, x in enumerate(form) if x in rules), None)
        if i is None:
            out.add(form)
            continue
        for rhs in rules[form[i]]:
            todo.append(form[:i] + tuple(rhs) + form[i + 1:])
    return out


def main():
    L = 9
    got = {(w.count("t"), w.count("s"), w.count("d")) for w in words(RULES, "TR", L)}
    want = {(t, s, d) for t in range(L + 1) for s in range(L + 1) for d in range(L + 1)
            if t + s + d <= L and t >= 1 and (s == 0 or d >= 1)}
    print(f"region level, phrases of at most {L} functions:",
          "counts match the proved set" if got == want else ("MISMATCH", got ^ want))

    fifth = lambda d: (d + 4) % 7
    names = ["I", "II", "III", "IV", "V", "VI", "VII"]
    for rep in (False, True):
        rules = {f"X{d}": [[f"X{fifth(d)}", f"X{d}"], [names[d]]] + ([[names[d], names[d]]] if rep else [])
                 for d in range(7)}
        counts = {tuple(w.count(x) for x in names) for w in words(rules, "X0", 7)}
        chain = [0, 4, 1, 5, 2, 6, 3]
        def ok(c):
            present = [c[d] > 0 for d in chain]
            prefix = all(present[i] or not any(present[i:]) for i in range(7))
            return c[0] >= 1 and prefix and (rep or c[0] == 1 or c[3] > 0)
        cand = {c for c in counts}
        print(f"diatonic fifths{' with repetition' if rep else ''}, up to 7 chords:",
              len(counts), "count vectors;",
              "all satisfy" if all(ok(c) for c in cand) else "some violate",
              "'I at least once, a degree only with the one a fifth below"
              + ("" if rep else ", a second I only with a IV") + "'")


if __name__ == "__main__":
    main()
