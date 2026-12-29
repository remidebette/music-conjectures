# (T2) for every length: the argument used in Lean

The statement, a conjecture of 1999-2003 (E. M. Coven, A. Meyerowitz, J. Algebra 212 (1999); S. Konyagin, I.
Łaba, J. Number Theory 103 (2003), Conj. 1.3): if `A ⊕ B = ℤ/N`, if `Φ_s` divides the mask of `A` for some
powers `s` of different primes, then `Φ_d` divides it for their product `d`. Two preprints prove it:

- **P**: P. Prajapati, arXiv:2609.22280v1, Thm 1 p. 1, Thm 6 p. 6;
- **H**: W. Hu, C. Li, C. Wang, E. Wang, J. Wu, F. Zhu, arXiv:2609.14026v2, Thm 1.1 p. 2, Thm 1.3 p. 3.

The plan below is H's: one prime at a time, slices, a common complement, induction on the length. Two steps are
P's. Only the middle of the proof (step 3) is arranged differently, to stay on values at roots of unity: no
Chinese remainder coordinates, no stripes. The Lean is written from this page.

## Words

`a`, `b` are polynomials with coefficients in ℕ. They are a *pair of length `N`* when `a(1) b(1) = N` and `a(z)
b(z) = 0` for each complex `z ≠ 1` with `z^N = 1`: the masks of a canon are one. `a` *vanishes at the order `n`*
when it does at one primitive `n`-th root of unity, so at all of them. Let `N = p M`, `p` prime, `M = R p^k`
with `p ∤ R`, and `κ` with `p κ ≡ 1` modulo `R`.

*Slices.* `a(X) = Σ_r X^r a_r(X^p)`, `0 ≤ r < p`. Put `E_r = X^(κ r) a_r`, and `C_q = X^(κ q) b_q` for `b`. If
`w^R = 1` and `ξ = w^κ`, then `ξ^p = w`, and `a(ξ ω) = Σ_r ω^r E_r(w)` for each `p`-th root `ω` of 1. (The shift
by `κ r` is P's, §3 p. 4; H uses coordinates.)

## 1. An order belongs to one factor

If `q^j` divides `N`, `j ≥ 1`, exactly one of `a`, `b` vanishes at the order `q^j`. One does, by the product. If
both did, the `Φ_(q^i)` would give at least `v_q(N) + 1` factors `q = Φ_(q^i)(1)` in `a(1) b(1) = N` (Coven,
Meyerowitz, Lemma 2.1). So, exchanging `a` and `b`, let `b` vanish at the order `p`; `a` does not.

## 2. The slices at a root of unity

Let `w^M = 1`.

- *If `w^R ≠ 1`*: all the `E_r(w)` are 0 or all the `C_q(w)` are. The `p`-th roots `ζ ω` of `w` all have the
  order `p · ord(w)`, so one of `a`, `b` vanishes at all of them, and `Σ_r ω^r ζ^r a_r(w) = 0` for all `ω` gives
  `a_r(w) = 0`.
- *If `w^R = 1`, `w ≠ 1`*: all the `E_r(w)` are equal or all the `C_q(w)` are, as the `ξ ω`, `ω ≠ 1`, have the
  same order. And `Σ E_r(w) · Σ C_q(w) = a(ξ) b(ξ) = 0`.
- *If `w = 1`*: the `C_q(1)` are equal, since `b` vanishes at the order `p`.

## 3. The sum of the slices of `a` completes each slice of `b`

**Claim.** `Σ_r E_r(w) · C_q(w) = 0` for each `q` and each `w ≠ 1` with `w^M = 1`.

For `i` modulo `M` let `m_rq(i) ∈ ℕ` be the number of times `E_r C_q` reaches `i`. A function on `ℤ/M` is known
from its sums at the `w`. So, by step 2:

- (a) `Σ_r m_(r, c-r)(i) = 1` for each `c` modulo `p` and each `i`;
- (b) `m_rq(i)` depends only on `i` modulo `R`.

Fix `r`, `q₀`. Let `T(X) = Σ_(i<R) Σ_q m_rq(i) X^i` and `m(X) = Σ_(i<R) m_(r q₀)(i) X^i`. By (b), `p^k T(w) =
E_r(w) Σ_q C_q(w)` when `w^R = 1`, and the same for `m`. So `T (T - p m)` is 0 at each such `w`: if the `C_q(w)`
are equal the second factor is, and if the `E_r(w)` are, the first is. So `X^R - 1` divides `T (T - p m)`, and
modulo `p` it divides `T²`. As `p ∤ R` it has no square factor modulo `p`, so it divides `T`, of smaller degree:
`T = 0` modulo `p`. (Both articles find a square that is 0 in this ring; H p. 7, P Lemma 5 p. 5.)

So each row sum `Σ_q m_rq(i)` is a multiple of `p`. All the rows add up to `p`, by (a). So for each `i` one row
is not 0, and by (a) again it is `1, …, 1`: `Σ_r m_rq(i) = 1` for each `q`. ∎

**Shifts.** For any `s_r ∈ ℕ`, `D_s = Σ_r X^(R s_r) E_r` and `C_q` are a pair of length `M`: if `w^R = 1` the
shift is not seen, if not each `E_r(w) C_q(w)` is 0.

## 4. Induction

Let `a`, `b` be a pair of length `N`, `d ∣ N`, `d ≠ 1`, and suppose that `a` vanishes at the order `q^(v_q(d))`
for each prime `q` of `d`. Take a prime `p` of `d`; `d' = d / p`.

- **`a` vanishes at the order `p`** (its slices are then the `C_q`, with `b` in the role of `a` above). If `d =
  p` there is nothing to do. Each `C_q` vanishes at the orders `q'^(v(d'))`: for `q' ≠ p` because `D_0` does not
  (its value is one of `b`, step 1), for `p` by step 2. By induction `C_q` vanishes at the order `d'`, for each
  `q`, and so does `a` at the order `d`.
- **`b` does.** Then `p²` divides `d`. Each `D_s` vanishes at the orders `q'^(v(d'))`, so at the order `d'`, for
  all `s`. Let `w` have the order `d'`; `w^R ≠ 1`. Comparing two `s` that differ in one place, `(w^R - 1) E_r(w)
  = 0` (P, p. 6; H interpolates, Lemma 4.2 p. 8). So `a` vanishes at the order `d`. ∎

## What follows

With (T1), known for tiles, a tile of `ℤ/N` has a spectrum (I. Łaba, J. London Math. Soc. 65 (2002), Thm
1.5(i)). So tile ⇒ spectral for every length.

That spectrum is read on the prime powers `s` with `Φ_s ∣ A(X)`. By step 1 they are those that the partner
leaves, so all the partners of one set have one spectrum in common (`exists_forall_isSpectralPair_of_isTiling`).
This is step H2 of the reduction of Fuglede's conjecture on the line ([fuglede-dim-1.md](fuglede-dim-1.md)).
