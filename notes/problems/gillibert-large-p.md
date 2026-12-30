# Groups of order pq, p large: a fair traversal for every generating set (on paper)

This note proves one case of the question in
[`gillibert-fair-traversal.md`](gillibert-fair-traversal.md). It can be read alone. It is a proof
on paper with a finite table; the table and whole cycles for some primes are checked by
[`scripts/fair_pq_bricks.py`](../../scripts/fair_pq_bricks.py). It is not in Lean.

## Statement

Let p and q be primes, q odd, p ≡ 1 mod q, and r of order q modulo p. The group G has the elements
(a, k), a modulo p and k modulo q, with (a, k)(b, l) = (a + r^k b, k + l). Up to isomorphism it is
the only non-commutative group of order pq. Put n = (1, 0) and c = (0, 1). In the Cayley graph of
{n, c} the vertex (a, k) is joined to (a + r^k, k) and (a − r^k, k), the **steps n**, and to (a, k
+ 1) and (a, k − 1), the **steps c**. N is the subgroup of the (a, 0), of order p. The number k is
the **level**.

> **Theorem 1.** Let q ≥ 5 and p ≥ 10^(24(q − 1)). For every r of order q modulo p, the Cayley
> graph of {n, c} has a Hamiltonian cycle with at most 4p/3 steps n.

A **fair traversal** of a graph is a nonempty list of Hamiltonian paths that use every edge the
same positive number of times.

> **Theorem 2.** For the same p and q, the Cayley graph of every generating set S of G has a
> fair traversal.

### Theorem 1 gives Theorem 2

If the elements of S outside N do not all lie in one subgroup of order q, this is `fair_order_pq`
(`Paths/FairOrderPQ.lean`), for every p. Otherwise let C be that subgroup. The identity, if it is
in S, gives no edge and is left out. A **class** is a pair {s, s⁻¹} of S; let there be A classes
in N and B in C. S generates G, so A ≥ 1 and B ≥ 1; and A ≤ (p − 1)/2, B ≤ (q − 1)/2. By linear
duality (`fair_of_dual`) it is enough to show: if F gives a weight to each class, and its sum
along every Hamiltonian path is at most 0, then the sum X of F over the classes of N and the sum Y
over those of C have X + Y ≤ 0.

Let n′ be a step of S in N and c′ one in C. They generate G, and an automorphism of G carries them
to (1, 0) and (0, 1) for some r of order q. So Theorem 1 gives a Hamiltonian cycle of steps n′ and
c′ with ν ≤ 4p/3 steps n′. Take away each of its pq edges in turn and add up: ν F(n′) + (pq − ν)
F(c′) ≤ 0. We may take the same number ν for all pairs, the largest: the paths that walk each
coset of N whole by n′ and step by c′ between them have q(p − 1) steps n′ and q − 1 steps c′, so
q(p − 1) F(n′) + (q − 1) F(c′) ≤ 0, and a mixture of the two inequalities has any share of n′ in
between. Sum both over all pairs:

- (i) ν B X + (pq − ν) A Y ≤ 0,
- (ii) q(p − 1) B X + (q − 1) A Y ≤ 0.

If Y ≤ 0, (ii) gives X ≤ (q − 1)A|Y|/(q(p − 1)B) ≤ |Y|, as A ≤ (p − 1)/2. If Y > 0, (i) gives −X ≥
(pq − ν)A Y/(ν B), which is at least Y when pq/ν ≥ 1 + B/A. This holds, since 1 + B/A ≤ (q + 1)/2
and ν(q + 1) ≤ 4p(q + 1)/3 ≤ 2pq. So X + Y ≤ 0 in both cases. ∎

The rest of the note proves Theorem 1.

## 1. Three layers

Only the levels −1, 0, 1 will carry steps n. Call them the **layers** u, v, w, numbered 0, 1, 2.
For each a the vertices (a, 1), (a, 2), …, (a, q − 1) are walked in one go, by q − 2 steps c; as q
− 1 is the level −1, this is a path from (a, w) to (a, u). Replace it by one edge, the **tie** of
a. So let Γ be the graph on the 3p vertices (a, u), (a, v), (a, w), a modulo p, with, for each a,
the tie and the two steps c between u and v and between v and w, and with the steps n: a to a ±
1/r in the layer u, a ± 1 in the layer v, a ± r in the layer w. **A Hamiltonian cycle of Γ through
every tie gives a Hamiltonian cycle of the Cayley graph with the same steps n.**

Let Φ : ℤ³ → ℤ/p, Φ(i, j, k) = i/r + j + kr, and Λ its kernel, of index p. The coordinates i, j, k
are numbered 0, 1, 2 like the layers, and e₀, e₁, e₂ are the unit vectors: a step n in the layer l
adds ± e_l. Points of ℤ³ are called **cells**, and a cell x stands for the residue Φ(x) with its
three vertices.

**Lemma 1 (no short relation).** Let D ≥ 1. If Λ has a point (i, j, k) ≠ 0 with |i|, |j|, |k| < D,
then p ≤ (3D)^(q − 1).

*Proof.* P(x) = kx² + jx + i has P(r) = r Φ(i, j, k) = 0 modulo p. Let ζ be a primitive q-th root
of 1. The ring map ℤ[ζ] → ℤ/p with ζ ↦ r exists, since 1 + r + … + r^(q−1) = 0 modulo p. The norm
of P(ζ) is an integer and a multiple of P(ζ) in ℤ[ζ], so its image is 0 and p divides it. It is
not 0: P is not 0 and has degree at most 2 < q − 1, the degree of ζ. (This is where q ≥ 5 is
used.) It is a product of q − 1 numbers P(ζ^t), each of absolute value less than 3D. ∎

Fix **m = 10^16, L = 160000 m = 1.6·10^21, D = 100 L = 1.6·10^23**. Then 3D = 4.8·10^23 < 10^24,
so for p ≥ 10^(24(q − 1)) the lattice Λ has no nonzero point with all coordinates less than D in
absolute value. So Φ is injective on every box of sides at most D, and what happens inside such a
box is the same as in ℤ³.

A **box** is a product of three intervals of integers; its **faces** normal to l are its first and
last plane in the direction l. A face **coordinate** is where the interval begins, or where it
ends plus 1: [α, β) has the face coordinates α and β.

## 2. ℤ/p cut into boxes with faces far apart

There is no box that is a fundamental domain of Λ (p is prime), and none is needed. This section
shows:

**Lemma 2.** ℤ/p is a disjoint union of images of boxes with sides at least m and less than 4L,
such that:
1. if x is in the box X and x + e_l is not, let Y be the box of x + e_l, placed so that it holds
   this cell. Then the last plane of X in the direction l is next to the first plane of Y, and the
   common part of the two faces, the **contact** of X and Y, is a rectangle with both sides at
   least m;
2. take a box X and the contacts on its two faces normal to direction 1. In each of the directions
   0 and 2, the ends of all these rectangles, for both faces taken together, are equal or at least
   m apart;
3. a box has at most κ = 2.5·10^12 contacts.

*Proof.* Let M be a maximal set of residues, the **markers**, with no two different ones that
differ by an element of Φ((−L, L)³). As M is maximal, every residue is x + Φ(d) with x in M, d in
(−L, L)³. Two markers x, y are **near** when y − x = Φ(d) with |d_l| < 17L for l = 0, 1, 2; the d
is then unique, as 34L < D. A marker x has at most 34³ = 39304 near ones, itself included: cut the
cube (−17L, 17L)³ into 34³ cubes of side L; two markers in one of them would differ by an element
of Φ((−L, L)³).

For each marker x and each l choose integers α, β in [0, L), and let K_x be the box around x that
is [−L − α, L + β) in the direction l. Choose them one after the other, so that the face
coordinates of K_x are at least m away from those already chosen, in the same direction, for the
markers near x, all seen from x. This is possible: there are at most 2·39304 of these, each
excludes fewer than 2m values, and 4·39304 m = 157216 m < L. The two face coordinates of K_x in
one direction are at least 2L apart. So, for two different faces with the same normal of K_y and
K_z, y near z or y = z, **the face coordinates differ by at least m**. (∗)

The K_x cover ℤ/p, as they hold x + (−L, L)³. Their sides are less than 4L. Put the markers in
some order. Cut each K_x by every plane that holds a face of some K_y that meets K_x. This gives
smaller boxes, each inside or outside K_y for each such y. Keep those that are outside every
earlier K_y. A residue is then in one kept box: the one that holds it in the first K_x it belongs
to. So the kept boxes are disjoint and cover ℤ/p.

*Sides.* The planes that cut K_x come from markers y with K_y meeting K_x, so |d_l| < 4L for y −
x. Two of these are less than 8L apart, so near, and (∗) says that the planes are at least m
apart. So the sides of the kept boxes are at least m.

*1.* Write z for the cell of X and z + e_l for that of Y, and let X come from K_x and Y from K_y,
both boxes placed around these cells. Then y − x has coordinates at most 4L in absolute value, so
x and y are near or equal. We show that Y begins between z and z + e_l, where X ends. If x = y,
the two boxes are separated by one of the planes that cut K_x, and it cuts all of K_x. If K_x is
earlier in the order, z + e_l is not in K_x, so K_x has its last face normal to l there. By (∗)
K_y has no face at this coordinate, so z is in K_y as well: K_x meets K_y, and the plane of its
face cuts K_y between z and z + e_l. If K_y is earlier, z is not in K_y, so K_y has its first face
there, K_x has none by (∗), z + e_l is in K_x, and K_x is cut there. So X ends and Y begins there,
and also K_x and K_y meet. A box does not touch a translate of itself by Λ, and two boxes touch in
one place only: otherwise Λ would have a nonzero point with coordinates less than 12L < D in
absolute value.

In another direction, the sides of X and Y are intervals whose ends are face coordinates of
markers whose boxes meet K_x, or K_y. Two of these are less than 4L + 4L + 4L = 12L apart, so
near. The common part is not empty, and its two ends are different face coordinates, so at least m
apart, by (∗). So the contact is a rectangle, the product of these common parts in the two
directions, with sides at least m.

*2.* The same with the chain: a marker for a side of the box under X, that box, X, the box over X,
a marker for a side of it. The distance is less than 16L, so (∗) applies.

*3.* The contacts on one face are disjoint rectangles of area at least m² in a square of area less
than (4L)²; so there are at most 6(4L/m)² = 6·640000² < 2.5·10^12. ∎

As a step ± e_l leads from any residue to any other (already with l = 1), the graph whose vertices
are the boxes and whose edges are the contacts is connected. Fix a **spanning tree T** of it.

## 3. Bricks

A **piece** is a finite set of cells. A **virtual edge** joins two vertices of one layer l, in two
cells of the piece whose coordinates l are equal; it is not an edge of Γ. A **cycle of the piece**
with a given set of virtual edges is a cycle that goes once through each of the three vertices of
each of its cells, by edges of Γ between cells of the piece, all the ties and exactly these
virtual edges.

**Lemma 3 (gluing).** Let 𝒜 and ℬ be cycles of two disjoint pieces. Suppose 𝒜 has the virtual edge
{y, y′} and ℬ the virtual edge {z, z′}, all four in the layer l, with z = y + e_l and z′ = y′ +
e_l. Take away these two edges and add the steps n {y, z} and {y′, z′}. The result is one cycle,
of the union of the pieces. It keeps all the other virtual edges, and its number of steps n plus
virtual edges is the sum of the two.

*Proof.* What is left of 𝒜 is a path from y to y′, and of ℬ a path from z to z′. The two steps
join y to z and y′ to z′, so the two paths make one cycle. ∎

The layer of a virtual edge matters: a step ± e_l exists only in the layer l. In this note a
virtual edge "on a face normal to l" is always in the layer l.

**Ports.** A brick is a box a × b × c, its cells numbered from 0 in each direction. Its **standard
port** on a face normal to l is the virtual edge between the two cells of this face with the
following two other coordinates, in increasing order of direction:

- l = 0, coordinates (j, k): (1, 1) and (2, 1);
- l = 1, coordinates (i, k): (1, 2) and (2, 2);
- l = 2, coordinates (i, j): (0, 2) and (1, 2).

So when two bricks have equal sides in the two other directions and one follows the other in the
direction l, their standard ports face each other as in Lemma 3.

**Lemma 4 (table).** The following pieces have a cycle with the virtual edges named, and in each
the number of steps n plus the number of virtual edges is at most 4/3 of the number of cells.

1. *Bricks* a × b × c with a, c in {3, 4, 6}, not both 3, and b in {4, 5}: for each of the 64 sets
   of faces, a cycle with the standard ports of these faces.
2. *Joint bricks* 4 × 4 × 4. Let Q₀ = {(1, 1), (2, 1)}, Q₁ = Q₂ = {(1, 2), (2, 2)}. For each l,
   "below": the standard port on the first face normal to l, and the pair Q_l on the last one.
   "Above, shift δ": the standard port on the last face, and the pair Q_l − δ on the first; δ has
   a coordinate in {0, 1} for each of the directions 0, 2 other than l, and 0 for the direction 1.
3. *Dented bricks*: 4 × 4 × 4 without two neighbouring cells of its first (or its last) face
   normal to direction 1, any two; with the standard port on the opposite face.
4. The *strip brick*: 4 × 4 × 3 without the 8 cells i = 0, k in {0, 1}, with the standard port on
   the last face normal to direction 0.
5. *Columns* of length λ, for every even λ ≥ 12 and every odd λ ≥ 17: the box 3 × λ × 3 with the
   two cells (0, −1, 0), (1, −1, 0) under it, and two over it: (0, λ, 0), (1, λ, 0) for λ even,
   (1, λ, 0), (2, λ, 0) for λ odd; and for λ odd also the 8 cells (3, j, k), 4 ≤ j ≤ 7, k in {0,
   1}. The virtual edge is the standard port on the first face normal to direction 0, between (0,
   1, 1) and (0, 2, 1).

*Proof.* `scripts/fair_pq_bricks_table.txt` lists the 1084 cycles of 1 to 4 and the columns of
length 12 and 17; `python scripts/fair_pq_bricks.py table` checks each from this definition. For
the other lengths, let 𝒞 be the cycle of the column of length 12 (17), and h = 8 (11). The table
has this property, checked by the same program: the edges of 𝒞 between the planes j = h − 1 and j
= h, and those between j = h + 1 and j = h + 2, are at the same places (i, k) (they are all in the
layer v), and the part of 𝒞 below the first plane joins their ends in the same pairs as the part
below the second. The 8 cells and the lower ones are below h. So repeat the edges with lower end
in the planes h, h + 1 any number of times: after each repetition the part below joins the same
ends in the same pairs, and no cycle closes in it. The part above is the same as in 𝒞, so the
whole is again one cycle. Two planes more bring 18 cells and at most 24 steps n. ∎

The columns are there because a brick 3 × b × 3 is not in the list. The next section shows that
bricks and columns are enough.

## 4. The boxes cut into bricks

Let X be a box of Lemma 2. Each side is cut into intervals, called **slices**: of lengths 4 and 5
in the direction 1; of lengths 4 and 6 in the directions 0 and 2, with exactly one slice 3 when
the side is odd. Two rules: the first and the last slice are 4, and in the direction 1 the second
too; the slice after a slice 3 is 4. The three cuttings make a grid of bricks. Call X **odd** when
its sides in the directions 0 and 2 are both odd: then the two slices 3 cross in bricks 3 × b × 3,
one above the other in the direction 1. They are replaced by one column over the whole length λ of
X, λ ≥ m.

A column borrows cells from other bricks: two from the box under X and two from the box over X,
and when λ is odd 8 from X itself. These have to be bricks 4 × 4 × 4, which become dented, and the
brick that follows the column in the direction 0, at the second slice of the direction 1, a brick
4 × 4 × 3, which becomes the strip brick.

**Places.** These choices are made for all the boxes together, one after the other. A place is an
integer, a coordinate in one direction.

- (a) For each edge XY of T, a contact normal to l with X below: in each of the two other
  directions e a place t_e in the contact.
- (b) For each odd box X: places t₀, t₂ for its two slices 3, counted from the start of X, both
  even, such that the square of cells within 100 of the column's section lies in one contact on
  the first face of X normal to direction 1, and in one contact on the last. By 2 of Lemma 2, in
  each direction the ends of all these contacts cut the side of X into intervals of length at
  least m; take one interval for each direction.
- (c) For a box with one odd side in the directions 0, 2: an even place on it, from its start, for
  its slice 3.

Every place is chosen more than 100 away from the ends of the interval it is chosen in and of the
boxes it concerns, and more than 100 away from the places already chosen in the same direction
that concern one of the same boxes. A place (a) concerns X and Y; a place (b) concerns X and the
two boxes under and over the column; a place (c) concerns X. A box has at most κ contacts, so in
one direction at most κ places (a), at most κ places of columns of its neighbours, and one of its
own concern it. So at most 3(2κ + 1) < 1.6·10^13 earlier places count; each excludes at most 201
values, 3.3·10^15 in all; and there are at least m/2 − 200 > 4.9·10^15 values, even ones only. So
all places can be chosen. (Places seen from different boxes are compared after moving them into
one box, which can be done in one way only, since all the boxes concerned are within 12L.)

**Slices at the places.** The slices 3 are fixed first, from (b) and (c), since they fix the
parities. A cutting of the directions 0 or 2 with these slices can have a slice 4 that starts at t
if and only if (far from the ends and from other fixed slices) t minus the start of the box is
even when t is before the slice 3, and odd when it is after it. In the direction 1 a slice 4 can
start anywhere.

- (a) In the direction 1, X and Y both get the slice [t_e, t_e + 4). In a direction 0 or 2, X gets
  a slice 4 that starts at t_e or t_e + 1, whichever its parity allows, at t say, and Y one that
  starts at t or t + 1: at t + δ_e with δ_e in {0, 1}. (The side of X and that of Y have different
  starts, so the parities can differ.) At these slices, on their faces that meet, X gets the joint
  brick "below" and Y the joint brick "above, shift δ". The pair Q_l of X is at t + Q_l, and that
  of Y at t + δ + (Q_l − δ): they face each other.
- (b) X gets the slices [t_e, t_e + 3), and after them [t_e + 3, t_e + 7). The box Y under X gets
  in the directions 0 and 2 a slice 4 that starts at t_e or t_e − 1, by parity. The brick 4 × 4 ×
  4 of Y there, on its last face normal to direction 1, holds the two cells the column borrows:
  their coordinates are t₀, t₀ + 1 in the direction 0 and t₂ in the direction 2. The same for the
  box over X, with t₀, t₀ + 1 or t₀ + 1, t₀ + 2.
- (c) X gets the slices [t, t + 3) and [t + 3, t + 7).

*What is left between fixed slices.* In the directions 0 and 2 all gaps are even, by the parities,
and at least 80, so sums of 4 and 6. (The gap after the slice 3 and up to the end is even, as the
side is odd exactly when it has a slice 3.) In the direction 1 they are at least 80, so sums of 4
and 5.

The bricks at the places (a) are the **joint bricks**, those that lose two cells the **dented**
ones. With the strip bricks and the columns they are the **special** pieces; the others are the
**ordinary** bricks. As each place belongs to one special brick or column only, no brick is
special in two ways. So ℤ/p is the disjoint union of pieces of Lemma 4, all inside boxes, where Φ
is injective; a column with what it borrows is inside three boxes one over the other, less than
12L long in each direction.

## 5. The pieces joined along a tree

**Contacts of pieces.** The following pairs of pieces have virtual edges facing each other, as in
Lemma 3:

- two ordinary bricks of one box, neighbours in the grid: their standard ports;
- a joint, dented or strip brick and the brick behind it, its neighbour in the grid of its box on
  the side of its standard port. The two share both slices of the other directions. For a joint or
  dented brick one of these is at a place in the direction 0 or 1, and no other special piece has
  it. For a strip brick one is the slice of length 3 of the direction 2, which only the strip
  brick and its column have, and both have other slices in the direction 0. So the neighbour is
  ordinary;
- a column and the brick before it in the direction 0, at the first slice of the direction 1. This
  one has the slices [0, 4) in the direction 1 and [t₂, t₂ + 3) in the direction 2, so its
  standard port on its last face normal to 0 is next to that of the column; it is ordinary;
- the two joint bricks of each edge of T: the pairs Q_l.

On each face of a brick there is at most one contact.

**Lemma 5.** The graph of the pieces with these contacts is connected.

*Proof.* First, the ordinary bricks of one box X are connected. A brick has a slice number in each
direction. *Fix the slice numbers of directions 0 and 1; in this row, which goes along direction
2, at most one piece is not ordinary*: two special pieces of X never have the same slice at a
place in the direction 0 or 1 (the column and its strip brick share the slice 3 of the direction 2
only); a joint brick normal to 0 has a place in the direction 1, one normal to 2 has one in each
of 0 and 1, one normal to 1, a dented brick, a column and a strip brick have one in the direction
0 (the strip brick has the slice after the 3), and in the direction 0 the first and last slices
hold no place. So two special pieces in one row have the same normal 0 and the same place in the
direction 1, so they are the same. (On the two faces normal to 0 the slice numbers of direction 0
differ.)

So from an ordinary brick one can go along its row, in the direction 2, away from the special
piece of the row if there is one, through ordinary bricks, to the second or the last but one
slice. (If the brick is in the first or last slice, the special piece is not in the second or last
but one, as places are more than 100 from the ends; so one can step to that slice.) No special
piece has one of these two slices in the direction 2: a special piece has the first or the last
slice there, or a slice at a place, or the slice of length 3 for the column and the strip brick.
So all bricks of the plane "second slice of direction 2" are ordinary, and so for the last but
one. In such a plane go to a slice of the direction 1 that is not the first, the second or the
last and is not at a place. In that layer of the grid the only special piece, if any, is the
column: a joint brick normal to 0 or 2 has a slice at a place in the direction 1, joint bricks
normal to 1 and dented bricks are in the first or last slice, the strip brick in the second. A
grid of at least 3 × 3 bricks without one inner brick is connected. So any two ordinary bricks are
joined, both through this layer.

Every special piece has a contact with an ordinary brick of its box. For each edge XY of T there
is a contact between a joint brick of X and one of Y. T is connected, so all pieces are. ∎

**End of the proof of Theorem 1.** Take a spanning tree of the graph of Lemma 5. The contact
between the two joint bricks of an edge of T is in it, since every path in the graph between the
pieces of the boxes on one side of this edge of T and those on the other side uses it. The contact
of a joint brick with the brick behind it is in it too, since without it the joint brick and all
that lies beyond it would be cut off from the ordinary bricks of its box, which exist. A dented
brick, a strip brick and a column have one contact each, which is in it. So these pieces use all
the virtual edges of their cycle in Lemma 4. An ordinary brick uses the standard ports of some set
of its faces, and Lemma 4 has a cycle for each set. Take these cycles and join them along the
edges of the tree, by Lemma 3, one after the other: each time two disjoint cycles become one. At
the end there is one cycle, no virtual edge is left, and it goes through all 3p vertices of Γ and
all ties. Its number of steps n is the sum over the pieces of the steps n and virtual edges, at
most 4p/3. ∎

## What was checked by program

`python scripts/fair_pq_bricks.py table` checks Lemma 4. `python scripts/fair_pq_bricks.py cycle P
Q R` runs sections 3 to 5 for a prime P far below the bound of Theorem 1. The boxes are not those
of Lemma 2: the program takes the residues i/r + kr with i < A and k < C, puts over each the
residues that follow it up to the next one of them, and groups those with the same next one; it
draws A and C until all sides are long enough. Then it draws the places and joins the pieces as in
sections 4 and 5. The cycle is followed step by step on the PQ vertices, from the definition of
the group. Results:

- p = 4000081, q = 5, r = 436896: four cycles, from four choices of the boxes (10 or 11 boxes each),
  with 4743988, 4744456, 4771740 and 4782124 steps n, between 1.186 p and 1.196 p; each goes through
  all 20000405 vertices. They have one or two columns, 53725 to 56253 pieces, and contacts between
  boxes in all three directions are allowed.
- p = 4500211, q = 11, r = 655676: one cycle through all 49502321 vertices, with 11 boxes, 63213
  pieces, two columns and 5382860 steps n (1.196 p).
- No choice of A and C with long enough sides was found in 15 minutes each for p = 4000081 with
  r = 2249658; p = 4200043, q = 7 with r = 305238, 682775 and 2127883; p = 4500211 with r = 433309
  and 945942; and p = 5000087, q = 13 with r = 35318. Sides that suit the bricks are not common at
  this size.

So sections 3 to 5 are tested on real primes, and Lemmas 1 and 2 are not. The bound 10^(24(q − 1))
comes only from the size of m, L and D in Lemma 2, where nothing was done to make it small.

## Between the tables and the bound

The bound of Theorem 1 is far above the orders settled case by case (for q = 5: p < 5000,
`fair_order_five_mul_prime_of_lt` in `Paths/FairSquaresFive.lean`). One way to close the distance would have two
parts: (a) a cut into boxes, with sides just long enough for the pieces of Lemma 4, for every p
and r such that Λ has no point other than 0 with all coordinates below some D in absolute value;
(b) the pairs (p, r) for which Λ has such a point, finitely many by Lemma 1, one by one and by
another method, since a box of sides D then folds onto itself. We tried this for q = 5. It does
not look feasible, for the two reasons below, and the question stays open between the tables and
the bound, apart from the p of the good ratios
([`gillibert-fair-traversal.md`](gillibert-fair-traversal.md), "Two levels whose steps are in a
good ratio").

*The cuts of the program are not enough for (a).* The layout of the program needs sides of at
least 20 (23 when odd). Its boxes are towers: two of the three step sizes span a base, the
residues i x + k y with i < A and k < C, and above each of them come the residues that follow it
by the third step size, up to the next residue of the base. Take r = 22 and p = 245411 = 1 + 22 +
22² + 22³ + 22⁴. The shortest relation has size 22, and every cut into towers with A, C ≤ 520, in
each of the three directions, has a box with a side of 1
([`scripts/fair_pq_towers_scan.cpp`](../../scripts/fair_pq_towers_scan.cpp)). The reason does not
depend on 22. When r is an integer a and p = 1 + a + a² + a³ + a⁴, the lattice Λ has the basis
(a, −1, 0), (0, a, −1), (1, a + 1, a² + a), and holds (1, 1, a² + a + 1). All the residues but
a + 1 are those of one box a × a × (a² + a + 1), on which Φ is injective (by program for a = 22),
and the faces of this box meet their neighbours shifted by one cell. A tower then has, next to
it, towers that are one cell wide. So a long shortest relation does not by itself give towers
with long sides, in this family at least. Boxes that are shifted against each other, as the
markers of Lemma 2 give them, are not excluded; the program does not make them, and Lemma 2
pays for them with its constants.

*The pairs of (b) are too many.* A box with all sides D folds as soon as Λ has a point with
coordinates below D, so (a) cannot have D below the sides the pieces need, and the count of the
pairs with such a point, for q = 5
([`scripts/fair_pq_short_relations.cpp`](../../scripts/fair_pq_short_relations.cpp)), is:

| D | pairs (p, r) | largest p | sum of the p |
|---|---|---|---|
| 20 | 7,876 | 1,373,891 | 9.0·10⁸ |
| 30 | 26,954 | 7,163,951 | 1.5·10¹⁰ |
| 40 | 64,100 | 24,415,381 | 1.0·10¹¹ |
| 60 | 218,048 | 127,250,261 | 1.7·10¹² |
| 100 | 1,007,212 | 1,047,981,331 | 5.5·10¹³ |

The number of pairs grows like D³, the largest p like D⁴ and the sum of the p, which measures
the work of building one cycle for each pair, like D⁷. The pieces need sides of 20 to 23, so D is
at least 23; it is 60 or more as soon as the shortest side of a cut is a third of the shortest
relation, and the argument of Lemma 2 needs far more.

## Sources

Ours: the statements and the proofs. The norm of Lemma 1 is the usual argument for small vectors
of such lattices; the markers of Lemma 2 are a maximal separated set and its cover (a Voronoi or
Delone set argument).
