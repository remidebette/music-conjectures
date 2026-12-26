module

public import MusicConjectures.Paths.FairOrderPQCycles

/-!
# Coordinates in the groups of order `p q`

`G` is a group of order `p q` with a map `φ` onto `ℤ/q` as in `IsPQ`, `n ≠ 1` in its kernel and `c`
outside it. Every element is `n ^ a * c ^ k` for one residue `a` modulo `p` and one `k` modulo `q`
(`IsPQ.pt_bijective`); there is `r ≠ 1` modulo `p`, `r ^ q = 1`, with `c ^ k * n = n ^ (r ^ k) * c ^ k`
(`IsPQ.exists_conj`), so in the coordinates `(a, k)` a step by `n` or `n⁻¹` changes `a` by `± r ^ k`
(`IsPQ.pt_step`) and a step by a power of `c` changes `k` alone (`IsPQ.pt_inv_mul_pt`).

Used by `FairOrderThreePrime.lean` and `FairWeb.lean`. Ours (no source): the statements and the
proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

variable {G : Type*} [Group G] {p q : ℕ}

/-! ### Powers with exponents modulo `N` -/

/-- The power of `g` with an exponent modulo `N`; in use `g ^ N = 1`. -/
def zpw {N : ℕ} (g : G) (x : ZMod N) : G := g ^ x.val

section Powers

variable {N : ℕ} {g : G}

theorem zpw_zero : zpw g (0 : ZMod N) = 1 := by rw [zpw, ZMod.val_zero, pow_zero]

theorem zpw_one (hN : 1 < N) : zpw g (1 : ZMod N) = g := by
  have : Fact (1 < N) := ⟨hN⟩
  rw [zpw, ZMod.val_one, pow_one]

theorem zpw_add [NeZero N] (hg : g ^ N = 1) (x y : ZMod N) :
    zpw g (x + y) = zpw g x * zpw g y := by
  rw [zpw, zpw, zpw, ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

theorem zpw_neg [NeZero N] (hg : g ^ N = 1) (x : ZMod N) : zpw g (-x) = (zpw g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zpw_add hg, neg_add_cancel, zpw_zero])

theorem zpw_inj [NeZero N] (hg : orderOf g = N) {x y : ZMod N} (h : zpw g x = zpw g y) : x = y :=
  ZMod.val_injective N (pow_injOn_Iio_orderOf (by rw [hg]; exact ZMod.val_lt x)
    (by rw [hg]; exact ZMod.val_lt y) h)

end Powers

variable [Fintype G] {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- **Conjugation.** `c ^ i` moves past `n ^ y` by multiplying `y` with `r ^ i`, where `r ≠ 1` and
`r ^ q = 1` modulo `p`. -/
theorem IsPQ.exists_conj (h : IsPQ p q φ) (hp : p.Prime) {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1)
    (hc : φ c ≠ 1) : ∃ r : ZMod p, r ≠ 1 ∧ r ^ q = 1 ∧
      ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hord : orderOf n = p := by
    rw [← Nat.card_zpowers, zpowers_eq_ker h.card_ker hp hn hn1, h.card_ker]
  have hnp : n ^ p = 1 := hord ▸ pow_orderOf_eq_one n
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, zpw n r = c * n * c⁻¹ := by
    have h1 : c * n * c⁻¹ ∈ Subgroup.zpowers n := by
      rw [zpowers_eq_ker h.card_ker hp hn hn1, MonoidHom.mem_ker, map_mul, map_mul, hn, mul_one,
        map_inv, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 h1)
    exact ⟨(k : ZMod p), by rw [zpw, ZMod.val_natCast, ← pow_eq_pow_mod _ hnp]; exact hk⟩
  have h1 : ∀ y : ZMod p, c * zpw n y = zpw n (r * y) * c := by
    intro y
    have h2 : n ^ r.val = c * n * c⁻¹ := hr
    rw [zpw, zpw, ZMod.val_mul, ← pow_eq_pow_mod _ hnp, pow_mul, h2, conj_pow,
      inv_mul_cancel_right]
  have h2 : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih => intro y; rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ,
        ← mul_assoc, ← pow_succ]
  refine ⟨r, fun h3 => hn1 (h.free c n hc hn ?_), ?_, h2⟩
  · rw [h3, zpw_one hp.one_lt] at hr
    nth_rw 2 [hr]; rw [inv_mul_cancel_right]
  · have h3 := h2 q 1
    rw [h.pow_eq_one hc, one_mul, mul_one, mul_one] at h3
    exact (zpw_inj hord h3).symm

/-- The element of coordinates `(a, k)`. -/
def pt (n c : G) (a : ZMod p) (k : ZMod q) : G := zpw n a * zpw c k

theorem IsPQ.orderOf_ker (h : IsPQ p q φ) (hp : p.Prime) {n : G} (hn : φ n = 1) (hn1 : n ≠ 1) :
    orderOf n = p := by
  rw [← Nat.card_zpowers, zpowers_eq_ker h.card_ker hp hn hn1, h.card_ker]

/-- The coordinates name each element once. -/
theorem IsPQ.pt_bijective (h : IsPQ p q φ) (hp : p.Prime) {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1)
    (hc : φ c ≠ 1) : Function.Bijective fun x : ZMod p × ZMod q => pt n c x.1 x.2 := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨a, k⟩ ⟨b, l⟩ hab
    have hφ : ∀ (y : ZMod p) (z : ZMod q), φ (pt n c y z) = φ c ^ z.val := fun y z => by
      rw [pt, map_mul, zpw, zpw, map_pow, map_pow, hn, one_pow, one_mul]
    have h1 := congrArg φ hab
    simp only [hφ] at h1
    have h2 := ZMod.val_injective q (pow_inj hc (ZMod.val_lt _) (ZMod.val_lt _) h1)
    simp only [pt, h2] at hab
    exact Prod.ext (zpw_inj (h.orderOf_ker hp hn hn1) (mul_right_cancel hab)) h2
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, h.card]

/-- A step inside a coset of `⟨c⟩`. -/
theorem IsPQ.pt_inv_mul_pt (h : IsPQ p q φ) {n c : G} (hc : φ c ≠ 1) (a : ZMod p) (k l : ZMod q) :
    (pt n c a k)⁻¹ * pt n c a l = zpw c (l - k) := by
  rw [pt, pt, sub_eq_neg_add, zpw_add (h.pow_eq_one hc), zpw_neg (h.pow_eq_one hc)]
  group

/-- A step by `n` or `n⁻¹` between two cosets of `⟨c⟩`, at the same `k`. -/
theorem IsPQ.pt_step (h : IsPQ p q φ) (hp : p.Prime) {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1)
    {r : ZMod p} (hconj : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i)
    (a : ZMod p) (k : ZMod q) :
    (pt n c a k)⁻¹ * pt n c (a + r ^ k.val) k = n ∧
      (pt n c a k)⁻¹ * pt n c (a - r ^ k.val) k = n⁻¹ := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hnp : n ^ p = 1 := h.orderOf_ker hp hn hn1 ▸ pow_orderOf_eq_one n
  have h4 : ∀ y : ZMod p, zpw c k * zpw n y = zpw n (r ^ k.val * y) * zpw c k := hconj _
  constructor
  · have h6 := h4 1
    rw [mul_one, zpw_one hp.one_lt] at h6
    rw [pt, pt, zpw_add hnp, mul_assoc (zpw n a) _ (zpw c k), ← h6]
    group
  · have h6 := h4 (-1)
    rw [mul_neg, mul_one, zpw_neg hnp, zpw_neg hnp, zpw_one hp.one_lt] at h6
    rw [pt, pt, sub_eq_add_neg, zpw_add hnp, zpw_neg hnp, mul_assoc (zpw n a) _ (zpw c k), ← h6]
    group

end FairOrderPQ
