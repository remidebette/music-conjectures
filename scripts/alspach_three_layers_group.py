"""Layers of 9 to 18 places that are not cyclic, with six neighbours: exchanges that repeat.

The same search as alspach_three_layers.py, for the groups of places that are not note clocks and
have three steps or more that are not their own opposite. The places are pairs or triples, numbered
in order; the choices of steps and shift are taken up to automorphisms of the group.

    python scripts/alspach_three_layers_group.py           search, print the layers of a base
    python scripts/alspach_three_layers_group.py --lean     write Paths/ThreeLayersPair.lean
    python scripts/alspach_three_layers_group.py --more     search the layers of 20 to 28 places
    python scripts/alspach_three_layers_group.py --more --lean
                                    write Paths/ThreeLayersPair2x10.lean and the six other files
    python scripts/alspach_three_layers_group.py --odd      search the case that parity left out
    python scripts/alspach_three_layers_group.py --odd --lean
                                    write Paths/OddLayersPair2x6.lean and the eight other files

ThreeLayersGroup.lean says what the kernel checks of each answer, and OddLayersGroup.lean for
`--odd`: an odd number of layers, and a subgroup of index 2 that holds the shift and none of the
steps. There the gaps leave two steep tours, and one exchange more, from the last layer back to the
first, joins them (as alspach_odd_step_layers.py does on note clocks).
"""

import random
import sys
from itertools import combinations, product
from pathlib import Path

from alspach_small_layers import edge, wrapped
from alspach_three_layers import base, block, cap, split, steps_of, triples

GROUPS = ((3, 3), (2, 6), (4, 4), (2, 8), (2, 2, 4), (3, 6))
# the groups of 19 to 28 places that are not cyclic; each gets its own file
MORE = ((2, 10), (2, 12), (2, 2, 6), (5, 5), (3, 9), (3, 3, 3), (2, 14))
# groups with many automorphisms: a certificate for every shift, so that one automorphism for each
# choice of steps is enough
EVERY = ((5, 5), (3, 3, 3))
# the groups of 28 places or fewer that are not cyclic, have a subgroup of index 2 and six elements
# or more that are not their own opposite
ODD = ((2, 6), (4, 4), (2, 8), (2, 2, 4), (3, 6), (2, 10), (2, 12), (2, 2, 6), (2, 14))


class Group:
    def __init__(self, sizes):
        self.places = list(product(*map(range, sizes)))
        self.n = len(self.places)
        number = {x: i for i, x in enumerate(self.places)}
        self.add = [[number[tuple((a + b) % m for a, b, m in zip(x, y, sizes))]
                     for y in self.places] for x in self.places]
        self.neg = [row.index(0) for row in self.add]
        self.units = [number[tuple(int(i == j) for j in range(len(sizes)))]
                      for i in range(len(sizes))]
        self.sizes = sizes
        self.auts = self.automorphisms()
        self.parts = {self.closure(g) for k in range(4) for g in combinations(range(self.n), k)}

    def times(self, k, x):
        y = 0
        for _ in range(k):
            y = self.add[y][x]
        return y

    def closure(self, gens):
        found, new = {0}, [0]
        while new:
            x = new.pop()
            for g in gens:
                y = self.add[x][g]
                if y not in found:
                    found.add(y)
                    new.append(y)
        return tuple(sorted(found))

    def automorphisms(self):
        out = []
        for images in product(range(self.n), repeat=len(self.sizes)):
            if any(self.times(m, y) for m, y in zip(self.sizes, images)):
                continue
            f = []
            for x in self.places:
                y = 0
                for k, image in zip(x, images):
                    y = self.add[y][self.times(k, image)]
                f.append(y)
            if len(set(f)) == self.n:
                out.append(f)
        return out

    def closed(self, ends, n, s):
        """The number of closed tours when the top is joined to the bottom, moved by s."""
        seen, count = [False] * (2 * n), 0
        for start in range(2 * n):
            i = start
            count += not seen[i]
            while not seen[i]:
                j = ends[i]
                seen[i] = seen[j] = True
                i = self.add[j - n][s] if j >= n else n + self.add[j][self.neg[s]]
        return count


def settle(g, steps, shifts, halves, rng):
    """The tours of a layer and a certificate for each shift and parity."""
    n = g.n
    edges = {edge(v, g.add[v][d]) for d in steps for v in range(n)}
    for _ in range(200):
        runs = split(edges, n, 3, rng)
        if not runs:
            continue
        tours, out = [steps_of(r) for r in runs], []
        for s in shifts:
            for parity in (1, 0):
                if parity == 0 and any(s in h and not set(steps) & set(h) for h in halves):
                    continue
                index = n // len(g.closure([s]))
                least = max(1 if s else 2, -(-(index - 1) // 3))
                length = least + (least - parity) % 2
                for _ in range(300):
                    found = base(n, tours, length, s, rng, g.closed)
                    more = found and block(found[1], n, tours, found[0][-1], rng)
                    if more:
                        out.append((s, found[0], more, found[1]))
                        break
                else:
                    break
            else:
                continue
            break
        else:
            return runs, out
    raise SystemExit(f"nothing found for {g.sizes, steps}")


def search(g, rng, every=False):
    """The certificates, the automorphisms that take each choice to one, and the subgroups."""
    def low(x):
        return min(x, g.neg[x])

    whole = tuple(range(g.n))
    most = [p for p in g.parts if p != whole and
            not any(set(p) < set(q) for q in g.parts if q != whole)]
    halves = sorted(p for p in most if 2 * len(p) == g.n)
    first = [x for x in range(g.n) if x < g.neg[x]]
    seen, groups, wanted = {}, {}, []
    for steps in combinations(first, 3):
        if g.closure(steps) != whole:
            continue
        if every:
            if steps not in seen:
                groups[steps] = list(range(g.n))
                for f in g.auts:
                    seen.setdefault(tuple(sorted(low(f[x]) for x in steps)), steps)
            continue
        for s in range(g.n):
            if (steps, s) not in seen:
                groups.setdefault(steps, []).append(s)
                for i, f in enumerate(g.auts):
                    key = tuple(sorted(low(f[x]) for x in steps)), f[s]
                    seen.setdefault(key, (steps, s))
    # which automorphisms take each choice to its first one
    for key, goal in seen.items():
        if every:
            wanted.append({i for i, f in enumerate(g.auts)
                           if tuple(sorted(low(f[x]) for x in key)) == goal})
            continue
        wanted.append({i for i, f in enumerate(g.auts)
                       if (tuple(sorted(low(f[x]) for x in key[0])), f[key[1]]) == goal})
    # the automorphism that serves most choices first; the counts are kept up to date
    used, serves = [], [[] for _ in g.auts]
    for k, w in enumerate(wanted):
        for i in w:
            serves[i].append(k)
    count, left = [len(x) for x in serves], [True] * len(wanted)
    while any(left):
        best = max(range(len(g.auts)), key=count.__getitem__)
        used.append(g.auts[best])
        for k in serves[best]:
            if left[k]:
                left[k] = False
                for i in wanted[k]:
                    count[i] -= 1
    found = {steps: settle(g, steps, shifts, halves, rng) for steps, shifts in groups.items()}
    return found, used, sorted(most), halves


HEAD = """module

public import MusicConjectures.Paths.ThreeLayersGroup

/-!
# Layers with six neighbours each that are not cyclic: 9 to 18 places

Generated by `scripts/alspach_three_layers_group.py --lean`; do not edit.

`settlesLayer_K_M`: any number of layers `ZMod K × ZMod M`, two or more, gives four Hamilton cycles
(`SettlesLayer`, `ThreeLayersGroup.lean`), and the same for `ZMod 2 × ZMod 2 × ZMod 4`. Each
certificate has the three tours of a layer, the edges exchanged in the first gaps, and a block of
two gaps that can be repeated (`LayerBasesMany.lean`). The lists of automorphisms take every choice
of steps and shift to a certificate.
-/

@[expose] public section

namespace LayerStages
"""


def lean(g, answer):
    found, used, most, halves = answer
    name = "_".join(map(str, g.sizes))
    what = " × ".join(f"ZMod {m}" for m in g.sizes)
    if len(g.sizes) == 2:
        add, coding = "addPair {} {}".format(*g.sizes), "coding_pair {} {}".format(*g.sizes)
    else:
        k, a, b = g.sizes
        add = f"add{name}"
        coding = f"((coding_zmod {k}).prod (coding_pair {a} {b}))"

    def show(gaps):
        return "[" + ", ".join(str(list(gap)) for gap in gaps) + "]"

    out = [f"\n/-! ### `{what}` -/\n"]
    if len(g.sizes) == 3:
        out.append(f"\nprivate abbrev add{name} : ℕ → ℕ → ℕ := fun x y =>\n"
                   f"  (x / {a * b} + y / {a * b}) % {k} * {a * b} + "
                   f"addPair {a} {b} (x % {a * b}) (y % {a * b})\n")
    names = []
    for i, (steps, (runs, rows)) in enumerate(found.items()):
        names.append(f"{name}_{i}")
        out.append(f"\nprivate def t{names[-1]} : List (List ℕ) :=\n{wrapped(str(runs))}\n"
                   f"\nprivate def c{names[-1]} : List (Stock 3) := [\n")
        out.append(",\n".join(wrapped(
            f"⟨{g.n}, {list(steps)}, {s}, t{names[-1]}, {show(gaps)}, {show(more)}, {ends}⟩")
            for s, gaps, more, ends in rows) + "]\n")
        out.append(f"\nprivate theorem ok{names[-1]} : ∀ K ∈ c{names[-1]}, K.OkIn ({add}) := by\n"
                   "  decide +kernel\n")
    lists = ("auts", used), ("parts", most), ("halves", halves)
    are_auts = "by decide +kernel"
    for kind, rows in lists:
        rows = [list(row) for row in rows]
        if len(rows) > 128:  # a long list in pieces: Lean reads a list of some hundred rows only
            pieces = [rows[i:i + 64] for i in range(0, len(rows), 64)]
            for j, piece in enumerate(pieces):
                out.append(f"\nprivate def {kind}{name}_{j} : List (List ℕ) :=\n"
                           f"{wrapped(str(piece))}\n")
                if kind == "auts":  # checked piece by piece, each within the usual limit
                    out.append(f"\nprivate theorem aut{name}_{j} :\n    {kind}{name}_{j}.all "
                               f"(isAutIn {g.n} ({add})) = true := by\n  decide +kernel\n")
            rows = " ++ ".join(f"{kind}{name}_{j}" for j in range(len(pieces)))
            if kind == "auts":
                are_auts, proved = f"aut{name}", wrapped(
                    f"simp only [auts{name}, List.all_append, " + ", ".join(
                        f"aut{name}_{j}" for j in range(len(pieces))) + ", Bool.and_self]")
        out.append(f"\nprivate def {kind}{name} : List (List ℕ) :=\n{wrapped(str(rows))}\n")
        if kind == "auts" and are_auts != "by decide +kernel":
            out.append(f"\nprivate theorem aut{name} :\n    auts{name}.all "
                       f"(isAutIn {g.n} ({add})) = true := by\n{proved}\n")
    names_of = "[" + ", ".join(f"c{x}" for x in names) + "]"
    out.append(f"\nprivate def certs{name} : List (List (Stock 3)) :=\n{wrapped(names_of)}\n"
               f"\nprivate theorem covered{name} :\n    coveredLayer {g.n} ({add}) auts{name} "
               f"parts{name} halves{name} certs{name} = true := by\n  decide +kernel\n")
    term = "List.forall_mem_nil _"
    for x in reversed(names):
        term = f"List.forall_mem_cons.2 ⟨ok{x}, {term}⟩"
    out.append(f"\n/-- **Layers `{what}`.** -/\n"
               f"theorem settlesLayer_{name} : SettlesLayer ({what}) :=\n"
               f"  settlesLayer_of ({coding}) (by simp [place]) (A := auts{name})\n"
               f"    (B := parts{name}) (H := halves{name}) (L := certs{name})\n"
               f"    ({are_auts}) (by decide +kernel) (by decide +kernel)\n"
               f"{wrapped('(' + term + ')')}\n    covered{name}\n")
    return "".join(out)


def open_base(g, tours, length, s, rng):
    """`length` gaps that leave two tours at most, or None."""
    n = g.n
    ends, gaps, last = [(i + n) % (2 * n) for i in range(2 * n)], [], (None,) * 3
    for left in reversed(range(length)):
        best = None
        for k, gap in enumerate(triples(tours, last, rng)):
            if k > 60:
                break
            new = cap(ends, n, gap)
            count = new and g.closed(new, n, s)
            if not new or count > 3 * left + 2:
                continue
            value = count + 1.5 * rng.random()
            if best is None or value < best[0]:
                best = value, gap, new
        if best is None:
            return None
        last, ends = best[1:]
        gaps.append(last)
    return gaps, ends


def last_exchange(g, run, ends, s, ban, first):
    """An edge that the first tour runs the same way when moved by s, and that leaves one tour."""
    n = g.n
    turns = {(run[i], run[(i + 1) % n]) for i in range(n)}
    for u, v in sorted(turns):
        up = g.add[u][s], g.add[v][s]
        if up not in turns or edge(u, v) in ban or edge(*up) == first:
            continue
        new = cap(ends, n, [(u, v)])
        if new and g.closed(new, n, s) == 1:
            return u, v
    return None


def settle_odd(g, steps, s, rng):
    """The tours of a layer, an even number of gaps, a block and the last exchange."""
    n = g.n
    edges = {edge(v, g.add[v][d]) for d in steps for v in range(n)}
    index = n // len(g.closure([s]))
    least = max(2, -(-(index - 2) // 3))
    least += least % 2
    for _ in range(400):
        runs = split(edges, n, 3, rng)
        if not runs:
            continue
        tours = [steps_of(r) for r in runs]
        for _ in range(40):
            found = open_base(g, tours, least, s, rng)
            more = found and block(found[1], n, tours, found[0][-1], rng)
            last = more and last_exchange(g, runs[0], found[1], s,
                                          {found[0][-1][0], more[-1][0]}, found[0][0][0])
            if last:
                return runs, found[0], more, found[1], last
    raise SystemExit(f"nothing found for {g.sizes, steps, s}")


def search_odd(g, rng):
    """The certificates of the case that parity left out, the automorphisms and the subgroups."""
    def low(x):
        return min(x, g.neg[x])

    whole = tuple(range(g.n))
    most = [p for p in g.parts if p != whole and
            not any(set(p) < set(q) for q in g.parts if q != whole)]
    halves = [p for p in most if 2 * len(p) == g.n]
    first = [x for x in range(g.n) if x < g.neg[x]]
    seen, todo = {}, []
    for steps in combinations(first, 3):
        if g.closure(steps) != whole:
            continue
        for s in range(g.n):
            if not any(s in h and not set(steps) & set(h) for h in halves):
                continue
            if (steps, s) not in seen:
                todo.append((steps, s))
                for f in g.auts:
                    seen.setdefault((tuple(sorted(low(f[x]) for x in steps)), f[s]), (steps, s))
    wanted = [{i for i, f in enumerate(g.auts)
               if (tuple(sorted(low(f[x]) for x in key[0])), f[key[1]]) == goal}
              for key, goal in seen.items()]
    used, left = [], list(wanted)
    while left:
        best = max(range(len(g.auts)), key=lambda i: sum(i in w for w in left))
        used.append(g.auts[best])
        left = [w for w in left if best not in w]
    return [(steps, s, settle_odd(g, steps, s, rng)) for steps, s in todo], used, sorted(most)


ODD_HEAD = """module

public import MusicConjectures.Paths.OddLayersGroup

/-!
# Layers `WHAT`, an odd number of them: the case that parity left out

Generated by `scripts/alspach_three_layers_group.py --odd --lean`; do not edit.

`settlesOddLayer_NAME`: an odd number of these layers, three or more, gives four Hamilton cycles
when a subgroup of index 2 holds the shift and none of the six steps (`SettlesOddLayer`,
`OddLayersGroup.lean`). Each certificate has the three tours of a layer, the edges exchanged in the
first gaps, a block of two gaps that can be repeated, and the edge of one exchange more, from the
last layer back to the first. The list of automorphisms takes every choice of steps and shift to a
certificate.
-/

@[expose] public section

namespace LayerStages
"""


def lean_odd(g, answer):
    rows, used, most = answer
    name = "_".join(map(str, g.sizes))
    what = " × ".join(f"ZMod {m}" for m in g.sizes)
    if len(g.sizes) == 2:
        add, coding = "addPair {} {}".format(*g.sizes), "coding_pair {} {}".format(*g.sizes)
    else:
        k, a, b = g.sizes
        add = f"oddAdd{name}"
        coding = f"((coding_zmod {k}).prod (coding_pair {a} {b}))"

    def show(gaps):
        return "[" + ", ".join(str(list(gap)) for gap in gaps) + "]"

    out = []
    if len(g.sizes) == 3:
        out.append(f"\nprivate abbrev {add} : ℕ → ℕ → ℕ := fun x y =>\n"
                   f"  (x / {a * b} + y / {a * b}) % {k} * {a * b} + "
                   f"addPair {a} {b} (x % {a * b}) (y % {a * b})\n")
    out.append(f"\nprivate def oddCerts{name} : List (Stock 3 × (ℕ × ℕ)) := [\n" + ",\n".join(
        wrapped(f"(⟨{g.n}, {list(steps)}, {s}, {runs}, {show(gaps)}, {show(more)}, {ends}⟩, "
                f"{last})") for steps, s, (runs, gaps, more, ends, last) in rows) + "]\n")
    out.append(f"\nprivate theorem oddOk{name} :\n    ∀ K ∈ oddCerts{name}, "
               f"K.1.OpenIn ({add}) ∧ K.1.wrapOk ({add}) K.2 = true := by\n  decide +kernel\n")
    for kind, lists in ("Auts", used), ("Parts", most):
        out.append(f"\nprivate def odd{kind}{name} : List (List ℕ) :=\n"
                   f"{wrapped(str([list(row) for row in lists]))}\n")
    out.append(f"\nprivate theorem oddCovered{name} :\n    coveredOddLayer {g.n} ({add}) "
               f"oddAuts{name} oddParts{name} oddCerts{name} = true := by\n  decide +kernel\n"
               f"\n/-- **Layers `{what}`, the case that parity left out.** -/\n"
               f"theorem settlesOddLayer_{name} : SettlesOddLayer ({what}) :=\n"
               f"  settlesOddLayer_of ({coding}) (by simp [place])\n"
               f"    (A := oddAuts{name}) (B := oddParts{name}) (G := oddCerts{name})\n"
               f"    (by decide +kernel) (by decide +kernel) oddOk{name} oddCovered{name}\n")
    return "".join(out)


def odd():
    """One file for each group, each from its own random numbers."""
    path = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
    only = [a for a in sys.argv[1:] if not a.startswith("--")]
    for sizes in ODD:
        name = "x".join(map(str, sizes))
        if only and name not in only:
            continue
        g = Group(sizes)
        answer = search_odd(g, random.Random(7))
        longest = max((len(r[1]) for _, _, r in answer[0]), default=0)
        print(f"places {sizes}: {len(answer[0])} certificates, {len(answer[1])} automorphisms, "
              f"from {longest + 1} layers at most")
        if "--lean" in sys.argv:
            what = " × ".join(f"ZMod {m}" for m in sizes)
            head = ODD_HEAD.replace("WHAT", what).replace("NAME", "_".join(map(str, sizes)))
            (path / f"OddLayersPair{name}.lean").write_text(
                head + lean_odd(g, answer) + "\nend LayerStages\n", encoding="utf-8",
                newline="\n")


def more():
    """One file for each group of 20 to 28 places, each from its own random numbers."""
    path = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
    only = [a for a in sys.argv[1:] if not a.startswith("--")]
    for sizes in MORE:
        name = "x".join(map(str, sizes))
        if only and name not in only:
            continue
        g = Group(sizes)
        answer = search(g, random.Random(7), sizes in EVERY)
        rows = sum(len(r) for _, r in answer[0].values())
        longest = max(len(gaps) for _, r in answer[0].values() for _, gaps, _, _ in r)
        print(f"places {sizes}: {len(answer[0])} choices of steps, {rows} certificates, "
              f"{len(answer[1])} automorphisms, from {longest + 1} layers at most")
        if "--lean" in sys.argv:
            what = " × ".join(f"ZMod {m}" for m in sizes)
            head = HEAD.replace("9 to 18 places", f"`{what}`").replace(
                "--lean`", f"--more --lean`").replace(
                "`settlesLayer_K_M`: any number of layers `ZMod K × ZMod M`, two or more, gives "
                "four Hamilton cycles\n(`SettlesLayer`, `ThreeLayersGroup.lean`), and the same for "
                "`ZMod 2 × ZMod 2 × ZMod 4`. Each\n",
                f"`settlesLayer_{'_'.join(map(str, sizes))}`: any number of layers "
                f"`{what}`, two or more,\ngives four Hamilton cycles (`SettlesLayer`, "
                "`ThreeLayersGroup.lean`). Each\n")
            (path / f"ThreeLayersPair{name}.lean").write_text(
                head + lean(g, answer) + "\nend LayerStages\n", encoding="utf-8", newline="\n")


def main():
    if "--more" in sys.argv:
        return more()
    if "--odd" in sys.argv:
        return odd()
    rng, text = random.Random(7), HEAD
    for sizes in GROUPS:
        g = Group(sizes)
        answer = search(g, rng)
        for steps, (_, rows) in answer[0].items():
            for s, gaps, _, _ in rows:
                print(f"places {sizes}, steps {steps}, shift {s}: from {len(gaps) + 1} layers")
        text += lean(g, answer)
    if "--lean" in sys.argv:
        path = Path(__file__).resolve().parent.parent / "MusicConjectures" / "Paths"
        (path / "ThreeLayersPair.lean").write_text(
            text + "\nend LayerStages\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
