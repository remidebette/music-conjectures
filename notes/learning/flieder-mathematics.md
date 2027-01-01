# The mathematics behind Flieder's two papers

Start here to learn the mathematical ideas that two papers by D. Flieder rest on. No music is needed: every example uses
small numbers, small pictures or a few lines of Python. The musical path through the same papers is [`flieder.md`](flieder.md);
the two can be read in either order.

- **S**: *A theory of scales and orbit covers*, [arXiv:2604.02373](https://arxiv.org/abs/2604.02373)
- **P**: *Mathematical principles of a generalized tonal practice*, [arXiv:2609.22975](https://arxiv.org/abs/2609.22975)

**The whole path in one sentence.** Symmetries act on a set; counting, comparing and composing what they do leads to categories;
categories stacked on one another make a tower; a grammar at the top writes sequences.

**What you need:** remainders, sets, functions, and reading a short Python program. Groups and categories are defined when they come.

| Steps | Idea | Used in |
|---|---|---|
| 1 to 4 | arithmetic modulo `n`, groups acting, counting up to symmetry | S §2–3, P §2 |
| 5 | the shape of an overlap: nerves, holes | S §4, P §4.4 |
| 6 | orders | P §3.3 |
| 7 to 9 | arrows: categories, groupoids, towers | P §3.3.3, §4, §5 |
| 10 and 11 | grammars, and maps between them | P §6 |

Two natural stopping places: after step 5 you have the mathematics of S, after step 9 that of P up to §5.

**Books to go further** (free on arXiv; pages are those of the PDF)

- **Lei**: T. Leinster, *Basic Category Theory*, Cambridge University Press (2014), [arXiv:1612.09375](https://arxiv.org/abs/1612.09375).
- **FS**: B. Fong, D. I. Spivak, *Seven Sketches in Compositionality*, [arXiv:1803.05316](https://arxiv.org/abs/1803.05316). Gentler, with solved exercises.
- **LR**: F. Loregian, E. Riehl, *Categorical notions of fibration*, [arXiv:1806.06129](https://arxiv.org/abs/1806.06129). For step 9 only, and much harder.

## For the tutor

- One step at a time, in order. The learner does the small example by hand before the general statement.
- Ask the question without its answer. Move on when it is answered without help.
- The learner codes in Python. Let them change the numbers in a program and predict the result before running it.
- Each step ends with **In the papers**: one sentence that says what the idea is for. Do not open the papers before that.
- Where it says **Slip**, a printed statement does not hold. Ask the learner to find why before telling.
- Mathlib's name for each notion is given for later. Never ask the learner to read a Lean proof.

Lean paths are from `MusicConjectures/`.

## Step 1. Arithmetic modulo `n`, and the maps `x ↦ u x + b`

`Z_n` is `{0, 1, …, n − 1}` with addition and multiplication modulo `n`. A **unit** is a number `u` with an inverse: some `v` has
`u v = 1`. This happens exactly when `u` and `n` have no common factor. Modulo 7 all of 1 to 6 are units; modulo 12 only 1, 5, 7, 11.

An **affine map** is `x ↦ u x + b` with `u` a unit. It is a permutation of `Z_n`. Write `T_i` for the shift `x ↦ x + i`.

**Fact.** If `f(x) = u x + b`, then `f(x + i) = f(x) + u i`. In words: shifting by `i` and then applying `f` is the same as applying
`f` and then shifting by `u i`.

*Example.* Modulo 7 with `f(x) = 2x`: the set `{0, 2, 4}` goes to `{0, 4, 1}`, and its shift `{1, 3, 5}` goes to `{2, 6, 3}`, which
is `{0, 1, 4}` shifted by 2.

**Question.** How many affine maps are there modulo 7, and modulo 12?
*Answer: 6 × 7 = 42, and 4 × 12 = 48.*

**In the papers.** The Fact is S Prop. 4.2 (p. 13) and P Lemma 5.1 (p. 43). Almost everything in S follows from it. Mathlib: `ZMod`, `Units`.

## Step 2. A group acting on a set

A **group** is a set of moves that can be composed and undone, with a move that does nothing. The shifts `T_0, …, T_{n−1}` form
a group. So do the affine maps.

A group `G` **acts** on a set `S` when each move `g` sends each `s` to some `g·s`, composing as it should. For one `s`:

- its **orbit** is everything it can be sent to;
- its **stabiliser** is the set of moves that leave it where it is.

> **Orbit–stabiliser.** For a finite group, (size of the orbit) × (size of the stabiliser) = (size of `G`).

*Why.* Sort the moves by where they send `s`. If `g` sends `s` to `t`, the moves that do so are exactly these: first a move of the
stabiliser, then `g`. So every box holds as many moves as the stabiliser.

*Example.* The shifts of `Z_6` act on the subsets of `Z_6`. The orbit of `{0, 2, 4}` is `{0, 2, 4}`, `{1, 3, 5}`: two sets, and three
shifts (0, 2, 4) leave it in place. 2 × 3 = 6.

> **Coprime sizes.** If `A` has `k` elements and `k`, `n` have no common factor, then the `n` shifts of `A` are all different.

*Why.* The shifts that fix `A` form a group of some size `m`, which divides `n`. They cut `A` into blocks of `m` elements, so `m`
divides `k` too. Hence `m = 1`.

**Question.** Is the converse true: if all shifts of `A` are different, must `k` and `n` be coprime?
*Answer: no. In `Z_4`, `{0, 1}` has four different shifts and 2 divides 4.*

**In the papers.** The orbit of a subset under the shifts is the *orbit cover* (S Def. 3.2, p. 8); all shifts different is what makes it usable
as a list indexed by `Z_n`. Lean: `translate_injective_of_coprime` in `Chords/OrbitCoverLibrary.lean`. Mathlib: `MulAction`.

## Step 3. A group that has forgotten its zero: torsors

An action is **simply transitive** when for any `s` and `t` exactly one move sends `s` to `t`. A set with such an action of `G` is a
**`G`-torsor**.

*Example.* Days. "Three days later" makes sense, so the numbers act on the days, and between two days there is exactly one number of
days. But no day is day zero, and adding two days together means nothing. Days are a torsor, lengths of time are the group.

Choose any point `o` and call it zero: then each `s` gets a number, the move from `o` to `s`, and the torsor becomes a copy of the
group. Another choice shifts all the numbers by the same amount. So *torsor = group without a chosen zero*, and *torsor + chosen point = group*.

There are two ways to say it: by the action, or by a function `int(s, t)` ("the move from `s` to `t`") with
`int(r, s) + int(s, t) = int(r, t)`, and for each `s` and each move `i` exactly one `t` with `int(s, t) = i`.

**Question.** `Z_6` acts on the two sets of the example in step 2. Is that a torsor?
*Answer: no. It is transitive, but three shifts send `{0, 2, 4}` to `{1, 3, 5}`, not one.*

**In the papers.** S Defs. 2.3–2.4 (p. 6) and P Defs. 2.3–2.5 (pp. 11–12): a *scale* is the torsor, a *mode* is the torsor with a chosen
point. Mathlib: `AddTorsor`.

## Step 4. Counting up to symmetry

How many subsets of 3 elements does `Z_7` have, if shifted copies count once? There are 35 subsets. By step 2 each orbit has 7 members
(3 and 7 are coprime). So 35 / 7 = **5**.

When orbits have different sizes, this division fails, and one counts fixed points instead:

> **Burnside's lemma.** The number of orbits is the average, over the moves `g`, of the number of points that `g` leaves in place.

*Why.* Count the pairs `(g, s)` with `g·s = s`. By points, this is the sum of the sizes of the stabilisers, that is, of `|G| / |orbit of s|`. In
one orbit these terms add up to `|G|`. So the total is `|G|` times the number of orbits.

*Example.* Three elements of `Z_6`, up to shift. Shift 0 fixes all 20 subsets. Shifts 2 and 4 each fix two, the evens and the odds. Shifts 1,
3 and 5 fix none. (20 + 2 + 2) / 6 = **4**.

**A second view.** Instead of a subset, write the gaps between its elements, going round: `{0, 2, 4}` in `Z_7` is `(2, 2, 3)`. A list of `k` positive
numbers with sum `n` is a **composition** of `n`. Shifting the subset changes nothing; starting from another element rotates the list.
There are `C(6, 2) = 15` compositions of 7 in three parts, in rotations of three: 15 / 3 = 5 again.

**Now with more symmetry.** Let all 42 affine maps act. Multiplying `{0, 2, 4}` by 2 gives `{0, 1, 4}`, then `{0, 1, 2}`. Multiplying
`{0, 1, 3}` by 2 gives `{0, 2, 6}`, which is `{0, 1, 3}` shifted by 6: it stays in its own class. The five classes fall into **two**.

```python
from itertools import combinations
from math import gcd

def orbits(points, moves):
    """Classes of points under a list of moves that form a group."""
    left, out = set(points), []
    while left:
        p = min(left, key=sorted)
        orbit = {m(p) for m in moves}
        out.append(orbit)
        left -= orbit
    return out

def affine(n, u, b): return lambda A: frozenset((u * a + b) % n for a in A)
def shifts(n): return [affine(n, 1, b) for b in range(n)]
def all_affine(n): return [affine(n, u, b) for u in range(n) if gcd(u, n) == 1 for b in range(n)]
def subsets(n, k): return [frozenset(c) for c in combinations(range(n), k)]

print(len(orbits(subsets(7, 3), shifts(7))), len(orbits(subsets(6, 3), shifts(6))))
print([(sorted(min(o, key=sorted)), len(o)) for o in orbits(subsets(7, 3), all_affine(7))])
```

**Question.** The program says that the two affine classes have 21 and 14 members. How many affine maps leave a set of each class in place?
*Answer: 42/21 = 2 and 42/14 = 3. For `{0, 1, 2}` they are the identity and `x ↦ 2 − x`.*

**In the papers.** The five classes are S Thm 3.1 (p. 10), the two are S Thm 4.1 (p. 14). Compositions are S formula (5), p. 9. Lean: `card_chordTypes_seven`
in `Chords/ChordTypeNecklace.lean`, `card_affineClasses_seven` in `Chords/OrbitCover.lean`. Mathlib:
`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`.

## Step 5. The shape of an overlap: nerves and holes

A **simplicial complex** is a set of points, with some pairs joined, some triples filled in, and so on, where every part of a
filled piece is there too. A piece with `p + 1` points has dimension `p`.

Take a family of sets `C_1, C_2, …`. Its **nerve** has one point for each set; a group of sets is filled in when they have an element
in common. It forgets what the elements are and keeps how the sets meet.

*Example.* The shifts of `{0, 1}` in `Z_5`: each set meets the next one, no three meet. The nerve is a ring of five edges.

*Measuring a shape.* Let `b₀` be the number of separate parts, `b₁` the number of independent loops that nothing fills, `b₂` the number of closed
hollow surfaces. These **Betti numbers** satisfy, in dimension 2,

> points − edges + triangles = `b₀ − b₁ + b₂` (the **Euler characteristic**).

So counting pieces often gives the holes. For the two classes of step 4:

| set in `Z_7` | points, edges, triangles | Euler | `b₀, b₁, b₂` |
|---|---|---|---|
| `{0, 2, 4}` | 7, 14, 7 | 0 | 1, 1, 0 |
| `{0, 1, 3}` | 7, 21, 7 | −7 | 1, 8, 0 |

```python
def nerve(n, A, top=3):
    """faces[p]: the (p+1)-tuples of shifts of A with a common element."""
    sets = [{(a + i) % n for a in A} for i in range(n)]
    return [[J for J in combinations(range(n), p + 1) if set.intersection(*(sets[j] for j in J))]
            for p in range(top)]

def rank2(rows):
    """Rank over the field with two elements; each row is an integer used as a list of bits."""
    pivots = {}
    for r in rows:
        while r and r.bit_length() in pivots: r ^= pivots[r.bit_length()]
        if r: pivots[r.bit_length()] = r
    return len(pivots)

def betti(faces):
    ranks = [0]
    for low, high in zip(faces, faces[1:]):
        index = {J: i for i, J in enumerate(low)}
        ranks.append(rank2([sum(1 << index[J[:m] + J[m+1:]] for m in range(len(J))) for J in high]))
    ranks.append(0)
    return [len(f) - ranks[p] - ranks[p + 1] for p, f in enumerate(faces)]

for n, A in [(5, (0, 1)), (7, (0, 2, 4)), (7, (0, 1, 4)), (7, (0, 1, 3)), (5, (0, 1, 2))]:
    f = nerve(n, A)
    print(n, A, [len(x) for x in f], betti(f))
```

**When are two nerves the same?** If `f` is affine, it sends the shifts of `A` to the shifts of `f(A)` (step 1) and common elements to common
elements. So affine images have the same nerve. The converse is a real theorem, and not always true: it holds for sets of three
elements, and for four elements it fails exactly when 8 divides `n`. The path [`bci-note-clocks.md`](bci-note-clocks.md) is about this question.

**Question.** Find by hand the Euler characteristic of the nerve of the shifts of `{0, 1, 2}` in `Z_5`, and then `b₁`, knowing that `b₀ = 1` and
`b₂ = 0`. *Answer: 5 points; any two shifts meet, so 10 edges; one triangle for each element, so 5. 5 − 10 + 5 = 0, so `b₁ = 1`.*

**In the papers.** S §4 (pp. 11–14). **Slip:** P Thm 4.1 (p. 32) states the converse for all sets, and four elements on 8 already break it. S Cor. 4.1 (p. 14)
states it when `n` and the size of the set are coprime, and it still fails, for five elements on 24 (`nerveIso_twentyFour` in `Chords/OrbitCover.lean`). Lean: `Chords/NerveBetti.lean`, `Chords/TriadThird.lean`, `Chords/TetradNerve.lean`.

## Step 6. Orders

A **partial order** is a relation `≤` with: `x ≤ x`; if `x ≤ y` and `y ≤ z` then `x ≤ z`; if `x ≤ y` and `y ≤ x` then `x = y`. Two elements may be
**incomparable**. Without the third rule it is a **preorder** (FS Def. 1.30, PDF p. 25).

*Example, the main one here.* Lists of numbers, compared place by place: `(1, 0, 2) ≤ (1, 1, 2)`, while `(1, 0)` and `(0, 1)` are incomparable.

- A map **respects** the order when `x ≤ y` gives `f(x) ≤ f(y)`. It **reverses** it when it gives `f(y) ≤ f(x)`.
- From any relation "one small step", "reachable in some number of small steps" is always a preorder. It is the **closure** of the relation.

*A relation that is not yet an order.* Take the pairs of points on a circle of 4, going round: `(0, 2)`. A *small move* lowers each point by less than the gap
to the point below. The gaps are 2, so each point goes down by 0 or 1. Lower both by 1, twice. Each time the move is small; the two
together lower both points by 2, which is not small. So small moves do not compose, and their closure is a larger relation.

**Question.** In `{0, 1} × {0, 1, 2}`, compared place by place, how many pairs of elements are incomparable?
*Answer: three: (1,0) with (0,1), (1,0) with (0,2), (1,1) with (0,2).*

**Question.** Seven points on a circle have gaps 2, 2, 1, 2, 2, 2, 1. Each may go down by less than the gap below it. How many ways, doing
nothing included? *Answer: 2⁵ × 1² = 32. Going up gives as many, and raising point `i` by `d` pairs with lowering point `i + 1` by `d`: a
one-to-one map that reverses the order.*

**In the papers.** The small moves are P's *deformations* (Def. 3.1, p. 15); the reversing map is P Prop. 3.1 (p. 17). Lean:
`Harmony/DeformationOrder.lean`, which also says what the closure is: everything that is lower place by place. Mathlib: `PartialOrder`,
`Relation.ReflTransGen`.

## Step 7. Arrows that compose: categories and functors

A **quiver** is a directed graph: points, arrows, and several arrows are allowed between the same two points. Nothing composes.

A **category** is a quiver where arrows compose: from `f : a → b` and `g : b → c` an arrow `g∘f : a → c`, with `h∘(g∘f) = (h∘g)∘f`, and at each point an arrow
`id` that changes nothing (Lei Def. 1.1.1, PDF p. 18; FS Def. 3.6, PDF p. 93).

Four examples to keep in mind:

| Category | Objects | Arrows |
|---|---|---|
| sets | sets | functions |
| an order | its elements | one arrow `x → y` when `x ≤ y` |
| a group | a single point | the moves |
| paths of a quiver | its points | all paths, composed end to end |

The last one turns any quiver into a category (FS Def. 3.7, PDF p. 94). If one prefers fewer arrows, one decides that some paths are equal.

A **functor** `F` sends objects to objects and arrows to arrows, with `F(id) = id` and `F(g∘f) = F(g)∘F(f)` (Lei Def. 1.2.1, PDF p. 25). Between two orders it is a map
that respects the order; between two groups, a homomorphism; from a group to sets, an action of step 2.

An **isomorphism** is an arrow with an inverse. *Which objects count as the same depends on the arrows one chose*: this is the main use of
the notion in P.

*Example.* Objects: the subsets of `Z_7`. Arrows `A → B`: the affine maps `f` with `f(A) ⊆ B`. They compose, since
`g(f(A)) ⊆ g(B) ⊆ C`. In this category `{0, 2, 4}` and `{0, 1, 4}` are isomorphic, and there is an arrow from `{0, 2, 4}` to
`{0, 2, 4, 5}` with none back.

**Question (Slip).** S Def. 2.2 (p. 5) and P Def. 2.2 (p. 10) choose for each pair of sizes `n`, `m` the map `Z_n → Z_m`, `j ↦ a j`, with `a = m / gcd(n, m)`, and say that
these maps make a category. Try 2 → 4 → 2. *Answer: `a` is 2, then 1, so the composite is `j ↦ 2j = 0` in `Z_2`. The chosen map 2 → 2 is the
identity. The chosen maps are not closed under composition.*

**In the papers.** P §3.3.3 (p. 20) has a quiver because its small moves do not compose, and closes it under composition on p. 33. The
example is P Def. 5.2 (p. 44). Lean: `Chords/CoverCategory.lean`, `Harmony/ModeMorphism.lean`. Mathlib: `Quiver`, `CategoryTheory.Paths`, `CategoryTheory.Functor`.

## Step 8. Groupoids: an action seen as a category

A **groupoid** is a category where every arrow has an inverse. A group is a groupoid with one object.

From an action of `G` on `S` build the **action groupoid**: the objects are the elements of `S`, and an arrow `s → t` is a move `g` with
`g·s = t`. It holds steps 2 and 3 in one picture:

| In the action | In the groupoid |
|---|---|
| orbit | a connected part |
| stabiliser of `s` | the arrows from `s` to itself |
| torsor | exactly one arrow between any two objects |
| size of `G` | the number of arrows leaving any object |

*Why not only the set of orbits?* Because that forgets *how* two things are the same. The groupoid keeps every way.

*Two actions at once.* If `G` acts on `S` and `H` on `S'`, then pairs of moves act on pairs. A pair `(g, h)` comes back to the start after the
least common multiple of the two periods.

**Question.** `Z_6` acts on the 20 subsets of 3 elements of `Z_6`. In the action groupoid, how many connected parts, and how many arrows in all?
*Answer: 4 parts (step 4), and 20 × 6 = 120 arrows.*

**Question.** One move adds 3 modulo 12 and, at the same time, 5 modulo 7. After how many times is everything back? *Answer: the
periods are 4 and 7, so 28.*

**In the papers.** P Def. 5.1 (p. 35). The second question is P Example 3.2 (pp. 19–20). Mathlib: `CategoryTheory.ActionCategory`.

## Step 9. Stacking layers: the Grothendieck construction

This is the central construction of P. It is simpler than its name.

**With sets.** For each `c` in a set `C` let `F(c)` be a set. Put them all together, remembering where each element comes from: the set of pairs `(c, x)` with
`x` in `F(c)`. The projection `(c, x) ↦ c` forgets the second part, and what lies above `c`, its **fibre**, is `F(c)`. In Python:
`[(c, x) for c in C for x in F[c]]`.

**With categories.** Now `C` is a category, each `F(c)` is a category, and each arrow `f : c → c'` gives a functor `F(f) : F(c) → F(c')`, so
that `F` is itself a functor. The **Grothendieck construction** `∫F` has

- objects: the pairs `(c, x)` with `x` in `F(c)`;
- arrows `(c, x) → (c', x')`: a pair of an arrow `f : c → c'` below, and an arrow `g : F(f)(x) → x'` inside the fibre over `c'`.

In words: *carry `x` along `f`, then finish the journey inside the new fibre.* Two arrows in a row, `(f, g)` then `(f', g')`, compose to
`(f'∘f, g'∘F(f')(g))`.

*Small example.* Below: two objects `a`, `b` and one arrow `f : a → b`. Above `a`: two points 1 and 2, with no arrow between them. Above
`b`: an order `x ≤ y`. Let `F(f)` send 1 to `x` and 2 to `y`. Apart from identities the arrows of `∫F` are: `x → y`; `1 → x`; `1 → y`, which goes
to `x` and then to `y`; and `2 → y`. There is none from 2 to `x`.

**You have met two already.**

- *The action groupoid.* Below: a group `G`, seen as one object. Above it: the set `S`. Then `∫F` is the action groupoid of step 8.
- *The affine maps.* Below: the units of `Z_n`, one object. Above: the shifts, one object, with `F(u)(T_i) = T_{ui}`, which is the Fact of step 1. The
  composition rule above gives `(u, b)` after `(u', b')` = `(u u', u b' + b)`: exactly how `x ↦ u x + b` composes.

**Towers.** `∫F` is a category, so it can be the floor of a next layer. On the types of scale as ground floor, P builds four more: a mode,
a chord shape, the allowed alterations, the functions. An object at the top is a list of choices, each depending on those before. An arrow at the top is a change of everything at once, in a coherent way.

*A word on names.* The projection `∫F → C` is called a **fibration** in P (§5.1, pp. 34–35). When `F` carries fibres *forward* along arrows, as here, many authors say
**opfibration**, and keep "fibration" for fibres carried backward (LR Def. 2.2.1, Thm 2.2.3 and Def. 2.2.7, pp. 4–6).

**Question.** Check with the small example that two arrows in a row compose: what is `1 → x` followed by `x → y`, as a pair `(f, g)`?
*Answer: `(f, x → y)`, the arrow `1 → y`.*

**Question (Slip).** In P the arrows below are maps between sets of notes, and each should shift the numbering of the points by some amount `δ`. But three moves in
a row can bring the set back to itself with the numbering shifted by one. Why is this a problem? *Answer: below, the composite is the identity; above,
it acts as a shift by one. Then `F(id)` is not `id`, so `F` is not a functor and there is no tower. The repair is to keep the numbering in the arrows
below.*

**In the papers.** P §5 (pp. 33–69); the version with sets is P Def. 3.5 (p. 25). Lean: `Harmony/HarmonicVocabulary.lean` (the tower, with the repair),
`Harmony/AlteredScales.lean` (`sharp_three_cMajor`), `Chords/CoverFibration.lean`. Mathlib: `CategoryTheory.Grothendieck`.

## Step 10. Grammars

A **context-free grammar** has *terminal* symbols (what one sees at the end), *non-terminal* symbols (still to be developed), a start symbol, and rules that replace
one non-terminal by a list of symbols. Its **language** is the set of lists of terminals that can be reached. "Context-free" means that a rule looks at one symbol, never at its neighbours.

*A first example.* `S → a S b`, `S → a b`. Its language is `ab`, `aabb`, `aaabbb`, …: each `a` waits for its `b`.

A derivation is best drawn as a **tree**: the start symbol at the top, each rule as a branching, the result read along the leaves. A list with two different trees is
**ambiguous**. The tree, not the list, carries the analysis.

*The example for P.* Non-terminals `TR`, `DR`, `SR` (regions), terminals `T`, `D`, `S`, start `TR`:

```python
from functools import lru_cache

RULES = {"TR": [("DR", "TR1"), ("TR", "DR"), ("TR", "TR")],   # TR1 stands for the single letter T
         "DR": [("SR", "DR1"), ("DR", "DR")],
         "SR": [("SR", "SR")]}
LETTER = {"TR": "T", "DR": "D", "SR": "S", "TR1": "T", "DR1": "D"}

def trees(word, start="TR"):
    """Number of trees of a word, a string of letters T, D, S."""
    @lru_cache(None)
    def count(symbol, i, j):
        total = int(j - i == 1 and word[i] == LETTER[symbol])
        for left, right in RULES.get(symbol, []):
            total += sum(count(left, i, m) * count(right, m, j) for m in range(i + 1, j))
        return total
    return count(start, 0, len(word))

for w in ["T", "SDT", "TSDT", "DS", "TD", "TTT", "TTTT", "SSDT"]:
    print(w, trees(w))
```

The rules are `TR → DR T`, `TR → TR DR`, `DR → SR D`, `XR → XR XR` for each region, and `XR → X`. They are M. Rohrmeier's, as quoted in P (p. 85).

**Question.** Why does `TTTT` have 5 trees? *Answer: only `TR → TR TR` can split it, so a tree is a way to put brackets on four letters in pairs. There are 5 of them.*

**Question.** `SDT` has one tree. Draw it. *Answer: `TR → DR T`; `DR → SR D`; `SR → S`.*

**Symbols with several roles.** In P a chord may have several functions, so the assignment is a map `Φ` from chords to *sets* of functions. To know which chords can stand for `α`, take all chords `R`
with `α` in `Φ(R)`, and add a rule `α → R` for each. A map to sets, a table of yes and no, and a list of rules are three forms of one **relation**.

**In the papers.** P §6.4 (pp. 77–91). **Slip:** P's general formula (42) for the allowed pairs (p. 85) leaves out `TR → DR T`, one of the rules it generalises.
Lean: `Grammar/FunctionalExpansion.lean`. Mathlib: `ContextFreeGrammar`.

## Step 11. Maps between grammars

Let `G` and `G'` be two grammars, and let `g` rename the symbols of `G` into symbols of `G'`. Ask only this: *each rule of `G`, renamed, is a rule of `G'`.*

> **Fact.** Then each list in the language of `G`, renamed, is in the language of `G'` (if `g` sends start to start and terminals to terminals).

*Why.* Rename every symbol of the tree. Each branching was a rule of `G`, so it is now a rule of `G'`. It is a tree of `G'`, and its leaves are the renamed list. ∎

`G'` may have more rules, so the condition is an inclusion, not an equality. Such maps compose, so grammars form a category, and "take the language" is a functor from it to sets.

**Everything together.** P's *harmonic practice* is an object at the top of the tower of step 9, with a choice of rules as in step 10. A map between two practices is an arrow of the
tower that also sends rules to rules. By the Fact, it carries every sequence the first allows to one the second allows.

**Question.** Let `G` have `S → a S b` and `S → a b`, and let `G'` have `S → x S x`, `S → x x`, `S → x`. Rename `a` and `b` both to `x`. What does the Fact say, and is every list of `G'` obtained?
*Answer: `aabb` goes to `xxxx`, which is in the language of `G'`. Not all are obtained: `xxx` is not.*

**In the papers.** P Def. 6.10 (p. 101). **Slip:** the rules for secondary chords depend on which chord is the home of which key, and the definition does not ask the map to respect this. Those
rules are carried only if it does. Lean: `derives_map`, `secondary_not_carried` in `Harmony/PracticeMorphism.lean`, `Harmony/PracticeCategory.lean`.

## Final check

Say these without looking:

1. why shifting then multiplying by `u` is multiplying then shifting by `u i`;
2. orbit, stabiliser, and how to count orbits when they have different sizes;
3. what a torsor has, and what it lacks;
4. what a nerve keeps and what it forgets, and one way to count its loops;
5. why a quiver is not a category, and two ways to make one from it;
6. an arrow of `∫F` in one sentence;
7. why renaming rules to rules carries a whole language.

Then take [`flieder.md`](flieder.md): `Z_7` becomes the degrees of a scale, a subset becomes a chord, and each step here has its sound there. What is proved and what was
repaired is in [`../problems/orbit-covers.md`](../problems/orbit-covers.md).
