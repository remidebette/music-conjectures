# The Tonnetz torus: Conjecture H₂ for the square groups

This note continues `sandpile-tonnetz.md` (§6, "Towards H₂" and "The curve is rational") and
uses its notation: `P` an abelian 3-group with generators `g, h`, the triad graph with offsets
`0, g, h`, `z = h − 1`, `s = g + h − 2`, `σ = s/z`, the regular ring
`𝔹 = ℤ₃[[u, v]]/(uv − 6)` with `u = σ`, `v = 6/σ`, its maximal ideal `𝔪 = (u, v)`, the notes'
ring `𝔸` and the triads' module `M` inside it.

**Result** (ours, proved on paper below, with the checks listed at the end). For
`P = Z/3^j × Z/3^j` with its standard generators, every `j ≥ 1`, the 3-part of the triads'
sandpile group is

    (2j + 1, 2j, 2j, 2j − 1, 2j − 1), then for ℓ = 1, …, j − 1:
    2·3^ℓ parts equal to 2j − 2ℓ and 2·3^ℓ parts equal to 2j − 2ℓ − 1,

and the 3-part of the notes' group is the same with `(2j + 1, 2j, 2j − 1, 2j − 1, 2j − 1)` in
place of the first five parts: one box less, in the third row. So Conjecture H₂ and its sharper
form hold for these groups, and with them pattern 3 and Conjecture C. With item d of "The curve
is rational" this gives `Z/3^i × Z/3^j` for every `i ≥ j`. For the quotient of `𝔹` the same holds
with `(2j, 2j, 2j − 1, 2j − 1)` in place of the first five parts. The triads go up one level at a
time (§3, §4); the notes do so only from odd levels (§4′), and at odd levels they are read off the
triads instead (§4″).

## 1. The torus and its steps

The triad graph of `Z/3^j × Z/3^j` is the hexagonal tiling of a torus, the Tonnetz itself with
`3^j` notes along each side, and it has a symmetry of order three that the rectangle groups
lack. Let `ω` be a cube root of unity, `O = ℤ[ω]`, `π = 1 − ω` (so `π² = −3ω`), and let the
exponents be elements of `O`: `g^(a + c(1 + ω)) := g^a h^c`. The offsets `0, 1, 1 + ω` are
turned into one another by `x ↦ ωx + 1`. For `a ≥ 0` let

    L_a = π^a O,    P_a = O / L_a  (3^a elements),    I_a = (g^e − 1 : e ∈ L_a).

`P_(2j)` is `Z/3^j × Z/3^j` with its standard generators, and `P_(2j+1)` is
`Z/3^(j+1) × Z/3^j` with two generators of order `3^(j+1)`. One step `a → a + 1` multiplies the
group by 3 only, where a step between squares multiplies it by 9.

For a module `N` over the power series in `g − 1, h − 1` write `Q_a(N) = N / I_a N`; its
torsion is the group of the note for `P_a`. Put `d_a = 3^(a/2)` for even `a` and
`2·3^((a−1)/2)` for odd `a`.

**Theorem.** For `N = 𝔹` and every `a ≥ 1`, and for `N = M` and every `a ≥ 2`, the kernel of
`Q_(a+1)(N) → Q_a(N)` is exactly the 3-torsion `Q_(a+1)(N)[3]`. Hence the parts of
`Q_(a+1)(N)` are those of `Q_a(N)` each increased by one, and `2(d_(a+1) − d_a)` new parts
equal to 1.

The second sentence follows from the first: `Q_a ≅ Q_(a+1)/Q_(a+1)[3] ≅ 3Q_(a+1)`, and the
number of parts of `Q_(a+1)` is its number of generators minus its free rank, which §2 and §4
give as `2d_(a+1) − 2` for `𝔹` and `2d_(a+1) − 1` for `M`. Starting from `Z/3 × Z/3`
(`a = 2`: `(2, 2, 1, 1)` for `𝔹`, `(3, 2, 2, 1, 1)` for the triads, the graph's own Smith form),
the parts born at the step into `a = 2k + 1` and into `a = 2k + 2` number `2·3^k` each, and at
`a = 2j` they have grown to `2j − 2k` and `2j − 2k − 1`: the Result.

## 2. The branches modulo 3

`𝔹/3 = F₃[[u, v]]/(uv)`: a function is a pair of power series, in `u` on the branch `v = 0`
and in `v` on the branch `u = 0`, with the same constant term. By item a of "The curve is
rational", `g = (4 − 2u)(1 − v/4)` and `h = (u − 2)(1 − v/2)/(1 − u)`, so on the two branches

    g^a h^c ≡ (1 + u)^(a+c) (1 − u)^(−c)    and    g^a h^c ≡ (1 − v)^a (1 + v)^c.

*Lemma 1.* For `e ∈ L_a ∖ L_(a+1)`, `g^e − 1` vanishes to order exactly `d_a` on each branch,
and its two leading coefficients are opposite.

*Proof.* Write `e = 3^t e₀` with `e₀ = a₀ + c₀(1 + ω)` not divisible by 3; cubing is the
Frobenius map modulo 3, so it is enough to treat `t = 0`. If `a₀ ≢ c₀` modulo 3 (`e₀` a unit of
`O`) the linear terms are `(a₀ − c₀)u` and `(c₀ − a₀)v`. If `a₀ ≡ c₀` (`e₀` divisible by `π`
once), `a₀ = c₀ + 3k` and the two series are `((1 + u)²/(1 − u))^(c₀) (1 + u³)^k = 1 + c₀u² + …`
and `(1 − v²)^(c₀)(1 − v³)^k = 1 − c₀v² + …`. ∎

So `𝔹/(3, I_a)` has dimension `2d_a`: the ideal contains every pair of orders above `d_a`, and
one more dimension goes because all leading terms are proportional. `Q_a(𝔹)` has free rank two
(`I_a ⊂ z𝔹` and `𝔹/z𝔹 = O`), hence `2d_a − 2` parts.

Also `z = (2u + v − 6)/(1 − u)`, of order one on each branch.

## 3. The step for `𝔹`

Let `e = π^a`, `G₁ = g^e`, `G₂ = g^(ωe)`, `x_k = G_k − 1`: these generate `I_a`, and
`y₁ = g^(πe) − 1 = G₁G₂⁻¹ − 1`, `y₂ = g^(ωπe) − 1 = G₁G₂² − 1` generate `I_(a+1)`. Before any
relation,

    y₁ = G₂⁻¹ x₁ − G₂⁻¹ x₂,    y₂ = G₂² x₁ + (G₂ + 1) x₂,

a matrix of determinant `Δ = G₂⁻¹(1 + G₂ + G₂²) = G₂⁻¹(3 + 3x₂ + x₂²)`.

In `𝔹` all four are multiples of `z`; write `x_k = z x_k'`, `y_k = z y_k'`, `I_a' = (x₁', x₂')`,
`J = I_(a+1)' = (y₁', y₂')`, with the same matrix. Both ideals are primary to `𝔪`: a prime
dividing `x₁'` and `x₂'` would give a point in characteristic 0 where `g` and `h` are roots of
unity on the notes' curve, and the only one is `g = h = 1`, where `x₁'` takes the value of `e`
(§4), not zero. So `I_a'` and `J` are generated by regular sequences in a regular local ring,
and by the linkage of complete intersections (Simon–Strooker, Prop. 1.2 p. 4; Sources)

    (J : I_a') = J + (Δ),    (J : (J + (Δ))) = I_a'.

*Lemma 2.* For `a ≥ 1`, `x₂² ∈ J + 3𝔪`. Hence `Δ ≡ 3·(unit)` modulo `J`.

*Proof.* `G₂ = α(u)β(v)` with `α, β` power series, so
`x₂ = [α(u)β(0) − 1] + α(0)[β(v) − β(0)] + (α(u) − α(0))(β(v) − β(0))`. By Lemma 1 the first two
brackets are `p(u) = 3p̃(u) + u^d r(u)` and `q(v) = 3q̃(v) + v^d r̃(v)` with `d = d_a ≥ 2`, and
the last term is `6·A(u)B(v)` with `A = (α − α(0))/u`, `B = (β − β(0))/v`, where
`A(0) = α'(0) ≡ 0` modulo 3 (the bracket in `u` has order `d ≥ 2` modulo 3 and `β(0)` is a
unit): so `A ∈ (3, u) ⊂ 𝔪` and the term lies in `6𝔪 ⊂ 3𝔪`. Squaring, and using `u^k v^l ∈ 6^(min(k, l)) 𝔹`, every term of `x₂²` lies in `3𝔪`
except `u^(2d) r² + v^(2d) r̃²`. On the other side `y₁'` has order exactly `d' − 1` on each
branch, `d' = d_(a+1) ≥ 3`, so `u y₁' ≡ (unit)·u^(d')` modulo `3𝔪`: write
`y₁' = c + uF(u) + vG(v)` (every element of `𝔹` has this form, as `uv = 6`); then
`u y₁' = cu + u²F(u) + 6G(v)`, the part in `u` is `3φ(u) + u^(d')ρ(u)` with `φ(0) = 0` and `ρ` a
unit, and `G(0) ≡ 0` modulo 3 because `y₁'` has order `d' − 1 ≥ 2` on the branch `u = 0`, so
`6G(v) ∈ 3𝔪`. Hence `u^(d') ∈ J + 3𝔪`; the same for `v`. As `2d ≥ d'`, `x₂² ∈ J + 3𝔪`: `x₂² = j + 3β` with `β ∈ 𝔪`,
and `Δ = G₂⁻¹(3(1 + x₂ + β) + j)`. ∎

Therefore `(J : 3) = (J : Δ) = I_a'`, that is `(I_(a+1) : 3) = I_a` in `𝔹`: the Theorem for
`𝔹`.

## 4. The step for the triads

`M` is the set of elements of `𝔹` whose value in `O = 𝔹/z𝔹` lies on the line `ℤ₃v̄`
(item b), so `z𝔹 ⊂ M`, `M = z𝔹 + vℤ₃[[z]]`, and `𝔹/M ≅ ℤ₃` with `g, h` acting trivially.
The value of `(g^f − 1)/z` in `O` is the exponent `f` itself, up to the identification
`a + c(1+ω) ↦ a(σ̄ − 1) + c` (as `g − 1 = z(σ − 1)`, `h − 1 = z`, and `σ̄ − 1` is a primitive
sixth root of unity): the values of `x_k'` generate `π^a O` and those of `y_k'` generate
`π^(a+1) O`.

**Orders.** The Koszul complex of `x₁, x₂` on `0 → M → 𝔹 → ℤ₃ → 0` gives

    0 → ℤ₃²/θ(π^a O) → Q_a(M) → Q_a(𝔹) → ℤ₃ → 0,

where `H₁` of `𝔹` is `O` (the pairs `(x₂'n, −x₁'n)` modulo `z`) and `θ : O → ℤ₃²` reads the
two values modulo the line; `θ(O)` has index 3 for the line `ℤ₃v̄`. So the torsion of `Q_a(M)`
has `3^(a+1)` times the order of the torsion of `Q_a(𝔹)`, the kernel of
`Q_(a+1)(M) → Q_a(M)` has `3^(2d' − 1)` elements, and `Q_(a+1)(M)` has `2d' − 1` parts: modulo
3 the triads' matrix is `[[0, −b], [−b*, 0]]`, and `F₃[P]/(b)` is the branch `u = 0` cut at
order `d'` (Lemma 1). So the kernel and the 3-torsion have the same order, and the Theorem for
`M` is the inclusion `3 I_a M ⊂ I_(a+1) M`.

**The inclusion** (`a ≥ 2`). For `n ∈ z𝔹` it follows from §3. For `n = v`, write
`3x_k' = α₁y₁' + α₂y₂'` in `𝔹` from §3: with `Δ = G₂⁻¹(3ε + j₁y₁' + j₂y₂')`, `ε = 1 + x₂ + β`,
and the adjugate (`Δx₁' = (G₂ + 1)y₁' + G₂⁻¹y₂'`, `Δx₂' = −G₂²y₁' + G₂⁻¹y₂'`),
`α₁ = ε⁻¹(G₂(G₂ + 1) − j₁x₁')`, `α₂ = ε⁻¹(1 − j₂x₁')` for `k = 1` and
`α₁ = −ε⁻¹(G₂³ + j₁x₂')`, `α₂ = ε⁻¹(1 − j₂x₂')` for `k = 2`. The pair `(α₁, α₂)` may be
changed by `t(y₂', −y₁')`, and `3x_k v ∈ I_(a+1)M` as soon as, for some `t`, the values of
`α₁v + ty₂'` and `α₂v − ty₁'` lie on `ℤ₃v̄`. Write `Y = ȳ₁'`, so `ȳ₂' = ωY`
(the values are the exponents `πe` and `ωπe`, up to one unit), and `v̄` has valuation one. The
second condition says `t̄Y = (ᾱ₂ − λ)v̄` for some `λ ∈ ℤ₃`; the first then says
`ᾱ₁ + ωᾱ₂ − ωλ ∈ ℤ₃`, where `ᾱ₁ + ωᾱ₂ = 3x̄_k'/Y` is `3/π = 2 + ω` for `k = 1` and
`ω(2 + ω) = ω − 1` for `k = 2`: both force `λ = 1`. So the condition is `ᾱ₂ ∈ 1 + π^a O`, and
as `Ḡ₂ = 1`, `x̄₂ = 0` and `x̄_k' ∈ π^a O`, `ᾱ₂ ≡ (1 + β̄)⁻¹` modulo `π^a`: it is
**`β̄ ∈ π^a O`**. Now `x₂` vanishes at `z = 0`, so `0 = 3β̄ + j̄₁ȳ₁' + j̄₂ȳ₂'`, that is
`3β̄ = −Y(j̄₁ + ωj̄₂)`, and it is enough that `j̄₁ + ωj̄₂ ∈ πO`, that is
`j₁(0) + j₂(0) = 0` in `𝔹/𝔪 = F₃`. On the branch `v = 0` modulo 3, `j₁y₁' + j₂y₂' ≡ x₂²` has
order `2d ≥ d'`, while `y₁'` and `y₂'` have order `d' − 1` with leading coefficients `c₁`, `c₂`,
so `j₁(0)c₁ + j₂(0)c₂ = 0`. And `c₁ = c₂`: by Lemma 1 the leading coefficient of `g^f − 1` on
that branch depends only on `f/3^t` modulo `π²` (`f` of valuation `2t + 1`) or modulo `π`
(valuation `2t`), and `ωf ≡ f` modulo `π^(k+1)` when `f` has valuation `k`. ∎

## 4′. The step for the notes at odd `a`

**Proposition** (ours, proved on paper). For `a ≥ 1`, `3 I_a 𝔸 ⊂ I_(a+1) 𝔸` holds if and only if
`a` is odd. Hence for odd `a` the kernel of `Q_(a+1)(𝔸) → Q_a(𝔸)` is `Q_(a+1)(𝔸)[3]`, and the
notes' parts at `a + 1` are those at `a` each increased by one, then parts equal to 1 up to
`2d_(a+1) − 1` parts in all: `2(d_(a+1) − d_a)` new ones for odd `a ≥ 3`, three at `a = 1`
(where the notes have two parts, not `2d_1 − 1 = 3`).

*The criterion.* `𝔸 = z𝔹 + ℤ₃[[z]]·1`, and `3 I_a z𝔹 ⊂ I_(a+1) z𝔹` by §3, so only
`3x_k ∈ I_(a+1)𝔸` is to be shown. As in §4, with `v̄` replaced by 1, it holds if and only if, for
some `t`, the values of `α₁ + ty₂'` and `α₂ − ty₁'` lie in `ℤ₃`; the first again forces the
value of the second to be 1, so the condition is `ᾱ₂ ≡ 1` modulo `π^(a+1)`. One power of `π`
more than for the triads, so the term `j̄₂ x̄_k'` of `ᾱ₂` (of valuation at least `a`) now counts:
with `ε̄ = 1 + β̄` the condition is `β̄ + j̄₂ x̄_k' ∈ π^(a+1) O`. Write the values as
`x̄₁' = κe`, `x̄₂' = κωe`, `Y = κπe` (`κ` the unit of the identification of §4, `e = π^a`) and
use `3β̄ = −Y(j̄₁ + ωj̄₂)` and `3 = −ω²π²`: then `β̄ = κeω(j̄₁ + ωj̄₂)/π`, and for both `k` the
condition becomes

    j̄₁ + j̄₂ ∈ 3O,

that is `j₁ + j₂ ∈ (3, z)`. Any splitting `x₂² = j₁y₁' + j₂y₂' + 3β` may be used: the criterion
is an equivalence for each.

*Reading it on the branches.* Modulo 3, `z = (v − u)/(1 − u)`, a unit times `v − u` (as `uv = 0`),
so `𝔹/(3, z) = F₃[u]/(u²)`,
and an element of `𝔹/3`, a pair of series `P(u)`, `R(v)` with `P(0) = R(0)`, lies in `(z)` if and
only if `P(0) = 0` and `P'(0) + R'(0) = 0`. On the branch `v = 0`, modulo 3,
`j₁y₁' + j₂y₂' = x₂²`. Here `y_k = g^f − 1` with `f` of 3-adic valuation `t = ⌊(a+1)/2⌋ ≥ 1`, so
by Frobenius `y_k = (g^(f/3^t) − 1)^(3^t)` has no term between `u^(d')` and `u^(d' + 3^t)`: the
two series `y₁'`, `y₂'` (that is `y_k / z`, `z ≡ −u/(1 − u)`) begin `c' u^(d'−1)(1 + p'u + …)` with
the same `c'` (§4: `c₁ = c₂`) and the same `p'`. The coefficients of `u^(d'−1)` and `u^(d')` give
`j₁(0) + j₂(0) = 0` and

    c'·(linear coefficient of j₁ + j₂ on the branch) = coefficient of u^(d') in x₂².

The same holds on the branch `u = 0`, with the same `c'` (the leading coefficients of `y_k` and of
`z` both change sign between the branches, Lemma 1) and the same leading coefficient `b²` of `x₂²`
(the square of `±b`). Now `x₂` has order exactly `d = d_a`. For odd `a`, `d' = 3^((a+1)/2) < 2d`,
the right-hand sides vanish, and the condition holds. For even `a`, `d' = 2·3^(a/2) = 2d`, both
right-hand sides are `b² ≠ 0`, the two linear coefficients add to `2b²/c' ≠ 0`, and the condition
fails. ∎

*The step.* The kernel `I_a𝔸 / I_(a+1)𝔸` then lies in the 3-torsion, and has the order of it:
by the Koszul count of §4 (the index of `θ(O)` is now 1) the torsion of `Q_a(𝔸)` has `3^a` times
the order of that of `Q_a(𝔹)`, so the kernel has `3^(2d' − 1)` elements; and `Q_b(𝔸)` has
`2d_b − 1` parts for `b ≥ 2`, as its 3-part is `W/(ℤ₃x₁' + ℤ₃x₂')` (§4″), where `x₁'` and `x₂'`
have order `d_b − 1` and `x₁' − x₂'` order `d_(b+1) − 1 > d_b` on each branch, so that they span
a line of `W/3W = 𝔹/(3, I_b)`, of dimension `2d_b` (§2).

This agrees with `--torus 6` (the inclusion for the notes at `a = 1, 3, 5`, not at `a = 2, 4`).

## 4″. The notes at every level

**Proposition** (ours, proved on paper). For every `b ≥ 1`, the 3-part of the notes' group of
`P_b` is the triads' with one box taken from a part of length `b`. At `b = 2j` the triads begin
`(2j + 1, 2j, 2j, …)` and the notes `(2j + 1, 2j, 2j − 1, …)`, with the same parts after the
fifth: the Result.

At `b = 1` (three notes) and `b = 2` (nine notes) the graphs' own Smith forms give `(2, 1)`
against `(2, 1, 1)`, and `(3, 2, 1, 1, 1)` against `(3, 2, 2, 1, 1)` (§1). For odd `b ≥ 3`, §4′
and §4 carry the statement to `b + 1`: they add one to every part of both groups, then parts
equal to 1 until each has `2d_(b+1) − 1` parts. So what is to be proved is the statement at odd
`b ≥ 3`, from the triads (§4). The proof does not follow the lattice of the notes through a
step; it compares the
two groups at the same level, inside one quotient of `𝔹`.

*The two quotients.* `𝔸 = z𝔹 + ℤ₃[[z]]·1` and `M = z𝔹 + ℤ₃[[z]]·v` are extensions of the trivial
module `ℤ₃` by `z𝔹 ≅ 𝔹`. The Koszul sequence of `x₁, x₂` on `0 → z𝔹 → N → ℤ₃ → 0` has
connecting map `ℤ₃² → Q_b(z𝔹) ≅ Q_b(𝔹)` sending the two basis vectors to `x₁·1 / z = x₁'` and
`x₂'` for the notes, to `x₁'v` and `x₂'v` for the triads. Hence, with `W = Q_b(𝔹)`, the
3-parts are

    notes:  N_b = W / Λ,    triads:  T_b = W / vΛ,    Λ = ℤ₃x₁' + ℤ₃x₂'

(each `N` adds one free `ℤ₃`, and `W/Λ`, `W/vΛ` are finite). Both lattices lie in
`S = I_b'/zI_b' ⊂ W`. As `3^r(W/Λ) ≅ 3^rW/(3^rW ∩ Λ)` and `3^rW ∩ Λ = S_r ∩ Λ` with
`S_r = S ∩ 3^rW`, the difference `D_r = log₃|3^r T_b| − log₃|3^r N_b|` is

    D_r = log₃ [S_r + vΛ : vΛ] − log₃ [S_r + Λ : Λ]

(`3^rW` is infinite, as `W` has free rank 2, but `[3^rW : S_r]` is finite, as `W/S = 𝔹/I_b'` is,
and it is the same for both lattices, so it cancels).

The Proposition says `D_r = 1` for `r < b` and `D_r = 0` for `r ≥ b` (`log₃|3^{r−1}X| − log₃|3^rX|`
counts the parts of `X` of length at least `r`). `D_0 = 1` by the orders (§4).

*Coordinates on `S`.* An element `c₁x₁' + c₂x₂'` of `I_b'` (`c_k ∈ 𝔹`) has its class in `S`
determined by the values `c̄ = (c̄₁, c̄₂) ∈ O²`, up to the syzygy `(x̄₂', −x̄₁')O`. With the columns
`e₁ = (1, ω)`, `e₂ = (0, 1)`, the map `c̄ ↦ (c̄·e₁, c̄·e₂)` identifies `S` with `O ⊕ O/π^b`
(`O`-linearly; the first coordinate is the value of the element over that of `x₁'`, the syzygy
goes to `(0, π^b·unit)`). In these coordinates `Λ` is spanned over `ℤ₃` by `(1, 0)` and `(ω, 1)`:
it is the graph of `φ : O → O/π^b`, `φ(s + tω) = t`. And `v` acts on `S` as `v̄ = πθ`, `θ` a unit,
so `vΛ` is the graph of `ψ(w) = v̄φ(w/v̄)` on `v̄O`.

*The steps are triangular.* For `a ≥ 1`, §3 and §4 write `3x'` at level `a` over `x'` at level
`a + 1` with the matrix of values

    Mat_a = ε̄⁻¹ (M₀ − κπ^a e₁ jᵀ),    M₀ = [[2, 1], [−1, 1]],    j = (j̄₁, j̄₂),

since the column of values of `x₁', x₂'` is `κπ^a e₁`. Now `M₀e₁ = λe₁` with `λ = 2 + ω = 3/π`,
`M₀e₂ = e₁ + πe₂`, and `κπ^a(j̄₁ + ωj̄₂) = −λβ̄` (§4), so `Mat_a e₁ = λe₁` exactly and
`Mat_a e₂ = μ_a e₁ + ν_a e₂` with `μ_a = ε̄⁻¹(1 − κπ^a j̄₂) ≡ 1` and `ν_a = π/ε̄` (`ε̄ ≡ 1` modulo
`π^a`, as `j̄₁ + j̄₂ ∈ πO`, §4). In the basis `e₁, e₂`,

    Mat_a = E T_a E⁻¹,    T_a = [[λ, μ_a], [0, ν_a]],    E = [e₁ e₂] (determinant 1).

*`S_r` for `r < b`.* By §3, `(I_b' : 3^r) = I'_(b−r)`, so `S_r` is the image of `3^r I'_(b−r)`:
the `O`-span of the classes of `3^r x_k'` of level `b − r`, whose coefficient rows are the rows
of `Mat_(b−r) ⋯ Mat_(b−1)`. Their coordinates are the rows of that product times `E`, that is of
`E·T_(b−r) ⋯ T_(b−1)`, which span the same module as the rows of `T_(b−r) ⋯ T_(b−1)`. That product
is upper triangular with diagonal `λ^r = 3^r/π^r` and `π^r·(unit)`, and corner
`Σ λ^(k) μ (Π ν)`, `r` terms of valuation `r − 1`; as `λ/π = −ω² ≡ −1` and `μ ≡ ν/π ≡ 1` modulo
`π`, the corner is `π^(r−1)(1 − 1 + 1 − ⋯)`: of valuation `r − 1` for odd `r`, at least `r` for
even `r`. So

    S_r = π^r S                                     for even r,
    S_r = {(3^m π x, −3^m x + π^r y) : x, y ∈ O}    for odd r = 2m + 1.

*The count for `1 ≤ r < b`.* `S_r ⊂ v̄O ⊕ O/π^b`, and `S/Λ`, `(v̄O ⊕ O/π^b)/vΛ` are both
`O/π^b` through `(x, y) ↦ y − φ(x)` and `y − ψ(x)`; so the two indices are the orders of the
images of `S_r` under these maps. Both images contain `π^r O/π^b`, and only their classes modulo
`π^r` count. Note `φ(πy) = 2t − s ≡ −ȳ` modulo 3 for `y = s + tω` (`ȳ` its class modulo `π`).
For even `r = 2m` (`π^r = 3^m(−ω)^m`; units are dropped where only images matter, as `x`
runs over `O`): `y − φ(x)` gives `−3^mφ(x) ≡ 0`, and `y − ψ(x)` gives `−πθ3^(m−1)φ(λx/θ)`, which
takes the value `π^(r−1)` times every element of `ℤ₃`: `D_r = 1`. For odd `r`: `y − φ(x)` gives
`−3^m(x + φ(πx)) ≡ −3^m(x̄ − x̄) = 0`, and `y − ψ(x)` gives `−3^m x − 3^mπθφ(x/θ) ≡ −3^m x`:
again `D_r = 1`.

*Level one.* `3 ∈ I_1'`, and `z ∉ I_1'`. At level 0, `x₁' = σ − 1` and `x₂' = (g^ω − 1)/z`
are units, with values `κ` and `κω`; at level 1, from §3,
`y₁' = G₂⁻¹(x₁' − x₂')` and `y₂' = Φ x₁' − G₂(G₂ + 1) y₁'` with `Φ = 1 + G₂ + G₂²`, and
`G₂ − g = x₂ − x₁ ∈ zI_1'`. So, as `g^ω = g⁻¹h` gives `x₂' = g⁻¹(2 − σ)`,

    I_1' = (g(σ − 1) + σ − 2,  1 + g + g²).

Modulo `I_1'`: `(g − 1)² = −3g`, that is `z²(σ − 1)² = −3g`, while the first generator says
`z(σ − 1)² = 3 − 2σ`; so `z(3 − 2σ) = −3g`, which with `g = 1 + zσ − z` is `zσ = −3`. Then the
first generator gives `σ = 3 + z`, `zσ = −3` gives `z² + 3z + 3 = 0`, and the relation
`(2 + z)σ² = (6 + z)σ − 6` of `𝔹` becomes `(3 + z)z(z + 4) + 6 = 0`, that is
`−3(z + 4) + 6 = −3(z + 2) = 0`. As `z + 2 = 1 + h` is a unit, `3 ∈ I_1'`. And `𝔹 → F₃[z]/(z²)`,
`z ↦ z`, `σ ↦ z`, respects the relation of `𝔹` and kills both generators
(`3z − 3 = 0`, `3 − 3z = 0`), so `z ∉ I_1'`.

*The top, `r ≥ b`* (`b = 2m + 1 ≥ 3`). `3I_a' ⊂ I'_(a+1)` (§3), so `3^b ∈ I_b'`, and
`S_b = 3^bW = O·[3^b]`. Write `3 = γ₁x₁' + γ₂x₂'` at level 1. Then `3^b = 3^(b−1)·3` has
coefficient row `γ̄ Mat_1 ⋯ Mat_(b−1)`, and coordinates
`(γ̄·e₁, γ̄·e₂) T_1 ⋯ T_(b−1) = (P, q)` with `γ̄·e₁ = 3/(κπ)` (values) and, `b − 1` being even,
the corner of `T_1 ⋯ T_(b−1)` in `π^(b−1)O`:

    P = 3^b/(κπ^b),    q ≡ π^(b−1) γ̄₂ (unit ≡ 1)   modulo π^b.

* `3^(b+1) N_b = 0`: `3S_b` lies in `Λ`, as `φ(3xP) ∈ 3^(m+1)ℤ₃ ⊂ π^bO` and `3q ∈ π^b O`.
* `|3^b N_b| = 3`: the image of `S_b` under `y − φ(x)` is that of `x ↦ xq − φ(xP)`, which is
  `3^m(x q₀ − φ(πηx))` with `P = 3^mπη`, `q = 3^m q₀`, and so modulo `π^b` it is `3^m x̄(q̄₀ + η̄)`:
  it is not zero exactly when `πq + P ∉ π^(b+1)O`. Here
  `(πq + P)/π^b ≡ γ̄₂ + (3/π²)(λ/π)^(b−1)/κ ≡ γ̄₂ − κ⁻¹` modulo `π` (here `b` odd is used).
  `γ̄₂` modulo `π` does not depend on the decomposition of 3, as the syzygy `(y₂', −y₁')` changes
  it by `κπO`. And `γ̄₂ ≢ κ⁻¹`: at level 0, `3(1 + x₂) = Φ − x₂²`, and `Φ, 3 ∈ I_1'`, so
  `x₂² ∈ I_1'`; write `x₂² = ρ₁y₁' + ρ₂y₂'`. As `x̄₂ = 0`, `ρ̄₁ȳ₁' + ρ̄₂ȳ₂' = 0`, so
  `ρ̄ = c(ω, −1)` for some `c ∈ O`, and `γ̄₂ = κ⁻¹ + c` (the coefficient of `y₂'` in `Φ` is
  `1/x₁'`, of value `κ⁻¹`). If `c ∈ πO`, a syzygy makes `ρ̄ = 0`, so `x₂² ∈ zI_1'`, so
  `z x₂'² ∈ I_1'` and `z ∈ I_1'` (`x₂'` is a unit), which is false.

The triads have one part `b + 1` (§1), so `3^bT_b = Z/3` and `3^(b+1)T_b = 0`: `D_b = 0` and
`D_r = 0` for `r > b`. ∎

This agrees with `--torus-coordinates 7`, which computes the classes of `3^r x_k'` of level
`b − r` and of `3^b` in these coordinates at `b = 3, 5, 7`, and with `--torus 6` for the types.

## 5. What is not proved

* The other generating pairs, beyond what item d and its extension give.
* Lean: all of it is now formalised (`sandpile-h2-lean.md`): the torus types at every level are
  `Sandpile.CurveRing.card_torsionBy_quot_v_level` (triads, `SandpileTorusTriads.lean`) and
  `Sandpile.CurveRing.card_torsionBy_quot_one_level` (notes, §4″ in `SandpileTorusCoords.lean`
  and `SandpileTorusOdd.lean`), and H₂ for every generating pair is `Sandpile.sandpile_h2`
  (`SandpileH2.lean`).

## Checks

* `python scripts/sandpile.py --torus 6`: for `a = 1, …, 6` the three types; the step of the
  Theorem holds for `𝔹` and the triads from `a = 1` on, for the notes from `a = 2` on; three
  times the relations of size `a` lie in those of size `a + 1` for `𝔹` and the triads at every
  `a ≤ 5`, for the notes at `a = 1, 3, 5` only.
* `python scripts/sandpile.py --torus-two-steps 6`: nine times the relations of size `a` lie in
  those of size `a + 2` for `𝔹` and the triads at `a = 1, …, 4`, for the notes at odd `a` only.
* `python scripts/sandpile.py --normalised 3 3` and `--rank-two 3 3`: the Result at `j = 3`.
* `python scripts/sandpile.py --torus-coordinates 7`: `3 ∈ I_1'`; at `b = 3, 5, 7`, the classes
  of `3^r x_k'` of level `b − r` span the `S_r` of §4″ for `r = 1, …, b − 1`, and the class of
  `3^b` has the two valuations of §4″ (the check fails if the sign of the corner is changed).

## Sources

* The linkage of complete intersections used in §3: A.-M. Simon, J. R. Strooker, "Complete
  intersections of dimension zero: variations on a theme of Wiebe", arXiv:math/0703880 (2007),
  Proposition 1.2 p. 4: if `y = A x` with `y` a regular sequence (more generally completely
  sequent) in a commutative ring, then `(y) : (x) = (y, det A)` and `(y) : (y, det A) = (x)`.
  A published form: H. Wiebe, "Über homologische Invarianten lokaler Ringe", Math. Ann. 179
  (1969) 257–274, Satz 2, https://doi.org/10.1007/BF01350771.
* J. S. Milne, *Algebraic Number Theory*, v3.08, Prop. 7.55 p. 129, for `O` as the ring of
  integers of `ℚ₃(√−3)`.
