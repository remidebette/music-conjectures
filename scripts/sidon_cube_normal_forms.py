"""Control of `scripts/sidon_cube_class_search.cpp`: it must find every normal form of a known set.

A frame of a set S of (Z/8)^3 is four of its elements s_0, .., s_3 with s_1 - s_0, s_2 - s_0, s_3 - s_0
independent modulo 2. The affine map that sends the frame to 0, e_1, e_2, e_3 sends S to a set in the
normal form of the search; S is Sidon exactly when its image is. This script lists all the normal forms
of S from its frames, by list of class sizes, then asks the search for all the Sidon sets with each of
these lists and compares: no normal form may be missing, and every set printed must be Sidon (checked
here on the sums, straight from the definition). It shares no code with the search.

Usage:
  sidon_cube_normal_forms.py SEARCH [RULE] [z z ..]
      SEARCH: the compiled search program; RULE: 0 or 1 (1 by default); z: the elements of S as
      x0 + 8 x1 + 64 x2. Without elements, S is a set of 21 elements, three orbits of the units of
      order 7 of (Z/8)[x]/(x^3 + x + 1) in a normal form: 1,152 normal forms over 8 lists, and the
      search finds these and no other set.
"""
import itertools
import os
import subprocess
import sys

KNOWN = [0, 1, 8, 64, 68, 101, 115, 117, 137, 195, 206, 225, 234, 257, 260, 300, 355, 425, 473, 501, 505]


def point(z):
    return (z & 7, (z >> 3) & 7, z >> 6)


def is_sidon(zs):
    pts = [point(z) for z in zs]
    sums = {}
    for i, a in enumerate(pts):
        for b in pts[i:]:
            sums.setdefault(tuple((p + q) % 8 for p, q in zip(a, b)), []).append(a == b)
    return len(set(pts)) == len(pts) and all(len(v) == 1 or all(v) for v in sums.values())


def inverse(m):
    """The inverse modulo 8 of a 3 x 3 matrix, or None when its determinant is even."""
    (a, b, c), (d, e, f), (g, h, i) = m
    det = (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 8
    if det % 2 == 0:
        return None
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[(det * v) % 8 for v in row] for row in adj]  # an odd number is its own inverse modulo 8


def normal_forms(zs):
    pts = [point(z) for z in zs]
    out = {}
    for s0 in pts:
        diffs = [tuple((a - b) % 8 for a, b in zip(s, s0)) for s in pts]
        for c1, c2, c3 in itertools.permutations([d for d in diffs if any(d)], 3):
            inv = inverse([[c1[r], c2[r], c3[r]] for r in range(3)])
            if inv is None:
                continue
            image, sizes = [], [0] * 8
            for d in diffs:
                y = [sum(inv[r][j] * d[j] for j in range(3)) % 8 for r in range(3)]
                image.append(y[0] + 8 * y[1] + 64 * y[2])
                sizes[(y[0] & 1) | (y[1] & 1) << 1 | (y[2] & 1) << 2] += 1
            out.setdefault(tuple(sizes), set()).add(tuple(sorted(image)))
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    search = sys.argv[1]
    rule = sys.argv[2] if len(sys.argv) > 2 else "1"
    zs = [int(v) for v in sys.argv[3:]] or KNOWN
    assert is_sidon(zs)
    ok, total = True, 0
    for sizes, want in sorted(normal_forms(zs).items()):
        out = subprocess.run([search, "full"] + [str(v) for v in sizes],
                             env=dict(os.environ, RULE=rule, ALLSETS="1"), capture_output=True, text=True).stdout
        found = {tuple(sorted(int(v) for v in line.split()[1:])) for line in out.splitlines() if line.startswith("A")}
        good = all(is_sidon(f) for f in found)
        ok &= good and not want - found
        total += len(want)
        print(*sizes, "| normal forms", len(want), "| found by the search", len(found), "| missing", len(want - found),
              "| other sets", len(found - want), "| all Sidon:", good, flush=True)
    print(total, "normal forms;", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
