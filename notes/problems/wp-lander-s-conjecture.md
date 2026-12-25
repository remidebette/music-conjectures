# Lander's conjecture on difference sets (wp-lander-s-conjecture)

| | |
|---|---|
| Id | [wp-lander-s-conjecture](https://lefttosolve.com/p/wp-lander-s-conjecture) · source: [Wikipedia, Difference set](https://en.wikipedia.org/wiki/Difference_set#Ryser_and_Lander_conjectures) |
| Lean | site repository, `statements/wp-lander-s-conjecture.lean` (PR #1976) |
| Kind | formal statement refuted |
| Difficulty | 60/100 |
| Tag | C: background for mo-182266 |
| State | formal statement **refuted** on the site by a difference set of 73,536 elements in an abelian group of order 147,456, its match with the question under review there (PR [#330482](https://github.com/lefttosolve2/open-math-agents/pull/330482)) |

## The question

If an abelian group of size v contains a difference set of order n (k notes, each nonzero
difference λ times, n = k − λ > 0), and a prime p divides both v and n, then the Sylow p-subgroup of
the group is not cyclic. For a cyclic group (a note clock) every Sylow subgroup is cyclic, so the
conjecture says: on a note clock, v and n share no prime factor. It implies Ryser's conjecture and the
circulant Hadamard conjecture.

Worked example: on ℤ/7, {0, 1, 3} has order 2, and 7 and 2 share no prime: consistent. On ℤ/15,
the difference set {0, 1, 2, 4, 5, 8, 10} (k = 7, λ = 3) has order 4; 15 and 4 share no prime.

## In music

- **Our reading**: on a note clock, it would forbid flat-interval chords whose order shares a factor
  with the note clock's size. On 12 and 24 notes there are no nontrivial difference sets at all
  ([mo-182266](mo-182266.md)), so nothing musical is at stake.

## For Hearsight

- Background only. **24 notes**: nothing.

## What could be proved here

- Out of reach (open). Small note clocks: for each v ≤ 30 the list of cyclic difference sets is a finite
  search, and the conjecture can be checked on it (a Python check is easy; not done here).

## Not verified

- The ℤ/15 example was checked by a one-line Python count (every nonzero difference 3 times).
