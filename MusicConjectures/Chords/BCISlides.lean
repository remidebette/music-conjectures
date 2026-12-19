module

public import MusicConjectures.Chords.BCINoteClocks
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# The "only if" half of the BCI note clock conjecture

`BCINoteClockConjecture` says that the note clocks on which the shared-note web of a chord fixes
the chord up to an affine map (the BCI note clocks, `IsBCI`) are 9 and the numbers `k`, `2 k`, `4 k`
with `k` odd and squarefree. This file proves the "only if" half (`IsBCI.eq_nine_or_exists`), so
that the conjecture is now its "if" half (`bciNoteClockConjecture_iff`).

A note clock that is not of that form has 8, 18, 27, `p²` or `9 p` notes inside it, for a prime
`p ≥ 5`, and being BCI passes to the note clocks inside (`IsBCI.of_dvd`). The first three are
decided in `BCINoteClocks`; the two infinite families are new pairs of chords, one for each `p`,
found with `scripts/bci_families.js` and proved here for every `p` at once.

## Sliding pairs

Both families have the same shape. Take a subgroup `H` of `ZMod n` that sits inside the
multiples of some `d ∣ n`, and two notes `1` and `1 + j` with `j` a multiple of `d`. The chord
`A = H ∪ {1, 1 + j}` and the chord `B = H ∪ {1, 1 + u j}`, where the second extra note has slid
from `1 + j` to `1 + u j` for a unit `u`, have the same web as soon as `(1 - u) c ∈ H` for every
multiple `c` of `d` (`nerveIso_slide`). The renaming of notes multiplies by `u` inside each class
modulo `d` and keeps the class (`slideMap`, `slidePerm`): `r + d k ↦ r + u d k`. When `u` is not
`1` modulo `d` the two chords are not affine images of each other (`not_affineEquiv_slide`).

* `not_isBCI_sq` : on `p²` notes, `p ≥ 5` prime, `H` the multiples of `p`, `j = p`, `u = 2`. On 25
  notes this is the pair `{0, 1, 5, 6, 10, 15, 20}`, `{0, 1, 5, 10, 11, 15, 20}`.
* `not_isBCI_nine_mul` : on `9 p` notes, `p ≥ 5` prime, `H = {0, 3 p, 6 p}`, `d = 3`, `j = -3`,
  `u = 1 + p²` (which is `1` modulo `p` and `2` modulo 3). On 45 notes this is the pair
  `{0, 1, 15, 30, 43}`, `{0, 1, 15, 30, 13}`.

On 18 notes, `9 p` with `p = 2`, the same construction (`u = 5`) gives a pair as well; the pair
used for 18 in `BCINoteClocks` is another one.

## What is known

The "only if" half is known for every `n` but those with 18 inside, by another road: a BCI group
is a CI group (A. Sattari, M. Arezoomand and M. A. Iranmanesh, "On BCI-groups and CI-groups",
arXiv:2003.06624, 2020, Theorem 1, p. 2), and the cyclic CI groups are those of order 8, 9, 18 or
`k`, `2 k`, `4 k` with `k` odd squarefree (M. Muzychuk, J. Combin. Theory Ser. A 72 (1995),
118–134, and Discrete Math. 167 (1997), 497–510, as quoted by Sattari et al., Theorem 3, p. 5).
For `p²` it also follows from Sattari et al., Theorem 4, p. 5 (a BCI `p`-group is cyclic of order
`p` or 4, or elementary abelian of small rank). The proof here uses neither: it names a pair of
chords on each forbidden note clock, so the whole half rests on explicit renamings.
-/

@[expose] public section

open Finset

/-- A residue of `ZMod n` reduces to zero modulo `d ∣ n` exactly when `d` divides its value. -/
theorem ZMod.castHom_eq_zero_iff_dvd_val {n d : ℕ} [NeZero n] (hd : d ∣ n) (a : ZMod n) :
    ZMod.castHom hd (ZMod d) a = 0 ↔ d ∣ a.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

namespace OrbitCover

variable {n : ℕ}

section Slide

variable {d : ℕ} [NeZero d] (hd : d ∣ n)

/-- The residue of `x` modulo `d`, the number `0 ≤ r < d`, read back in `ZMod n`. -/
def slideRes (x : ZMod n) : ZMod n := ((ZMod.castHom hd (ZMod d) x).val : ZMod n)

theorem castHom_slideRes (x : ZMod n) :
    ZMod.castHom hd (ZMod d) (slideRes hd x) = ZMod.castHom hd (ZMod d) x := by
  rw [slideRes, map_natCast, ZMod.natCast_zmod_val]

omit [NeZero d] in
theorem slideRes_add (x c : ZMod n) (hc : ZMod.castHom hd (ZMod d) c = 0) :
    slideRes hd (x + c) = slideRes hd x := by
  rw [slideRes, slideRes, map_add, hc, add_zero]

/-- Multiply by `u` inside each class modulo `d`, keeping the class: `r + d k ↦ r + u d k`, where
`r` is the residue. -/
def slideMap (u x : ZMod n) : ZMod n := u * x + (1 - u) * slideRes hd x

theorem castHom_slideMap (u x : ZMod n) :
    ZMod.castHom hd (ZMod d) (slideMap hd u x) = ZMod.castHom hd (ZMod d) x := by
  rw [slideMap, map_add, map_mul, map_mul, map_sub, map_one, castHom_slideRes]; ring

omit [NeZero d] in
theorem slideMap_add (u x c : ZMod n) (hc : ZMod.castHom hd (ZMod d) c = 0) :
    slideMap hd u (x + c) = slideMap hd u x + u * c := by
  rw [slideMap, slideMap, slideRes_add hd x c hc]; ring

theorem slideMap_slideMap {u v : ZMod n} (huv : u * v = 1) (x : ZMod n) :
    slideMap hd v (slideMap hd u x) = x := by
  have hr : slideRes hd (slideMap hd u x) = slideRes hd x := by
    rw [slideRes, slideRes, castHom_slideMap]
  show v * slideMap hd u x + (1 - v) * slideRes hd (slideMap hd u x) = x
  rw [hr, slideMap]
  linear_combination (x - slideRes hd x) * huv

/-- `slideMap u` as a permutation, for a unit `u`; its inverse is `slideMap u⁻¹`. -/
def slidePerm (U : (ZMod n)ˣ) : Equiv.Perm (ZMod n) where
  toFun := slideMap hd (U : ZMod n)
  invFun := slideMap hd ↑U⁻¹
  left_inv := slideMap_slideMap hd U.mul_inv
  right_inv := slideMap_slideMap hd U.inv_mul

theorem slidePerm_apply (U : (ZMod n)ˣ) (x : ZMod n) : slidePerm hd U x = slideMap hd U x := rfl

variable {H : Finset (ZMod n)} {j : ZMod n}

/-- **The blocks of a sliding pair.** The transposition `x - A` of `A = H ∪ {1, 1 + j}` is renamed
`y - B` with `B = H ∪ {1, 1 + u j}` and `y = slideMap u (x - 1) + 1`. -/
theorem slide_blocks (U : (ZMod n)ˣ)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hmul : ∀ c, ∀ a ∈ H, c * a ∈ H)
    (hH : ∀ a ∈ H, ZMod.castHom hd (ZMod d) a = 0) (hj : ZMod.castHom hd (ZMod d) j = 0)
    (hU : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → (1 - (U : ZMod n)) * c ∈ H) (x : ZMod n) :
    ((insert 1 (insert (1 + j) H)).image (x - ·)).map (slidePerm hd U).toEmbedding =
      (insert 1 (insert (1 + U * j) H)).image ((slideMap hd U (x - 1) + 1) - ·) := by
  set u : ZMod n := (↑U : ZMod n)
  have hneg : ∀ a, ZMod.castHom hd (ZMod d) a = 0 → ZMod.castHom hd (ZMod d) (-a) = 0 :=
    fun a ha => by rw [map_neg, ha, neg_zero]
  have hδ : slideMap hd u (x - 1) + 1 - slideMap hd u x ∈ H := by
    have := hU (1 + slideRes hd (x - 1) - slideRes hd x)
      (by rw [map_sub, map_add, map_one, castHom_slideRes, castHom_slideRes, map_sub, map_one]; ring)
    convert this using 1
    simp only [slideMap]; ring
  have e1 : slideMap hd u (x - 1) + 1 - 1 = slideMap hd u (x - 1) := add_sub_cancel_right _ _
  have e2 : slideMap hd u (x - 1) + 1 - (1 + u * j) = slideMap hd u (x - (1 + j)) := by
    rw [show x - (1 + j) = x - 1 + -j by ring, slideMap_add hd _ _ _ (hneg j hj)]; ring
  have e3 : (H.image (x - ·)).map (slidePerm hd U).toEmbedding =
      H.image ((slideMap hd u (x - 1) + 1) - ·) := by
    ext y
    simp only [mem_map, mem_image, Equiv.coe_toEmbedding, slidePerm_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(slideMap hd u (x - 1) + 1 - slideMap hd u x) + u * a, hadd _ hδ _ (hmul _ _ ha), ?_⟩
      rw [show x - a = x + -a by ring, slideMap_add hd _ _ _ (hneg a (hH a ha))]
      ring
    · rintro ⟨b, hb, rfl⟩
      have hm : (U⁻¹ : (ZMod n)ˣ) * (b + -1 * (slideMap hd u (x - 1) + 1 - slideMap hd u x)) ∈ H :=
        hmul _ _ (hadd _ hb _ (hmul _ _ hδ))
      refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
      rw [sub_eq_add_neg x, slideMap_add hd _ _ _ (hneg _ (hH _ hm))]
      linear_combination (slideMap hd u (x - 1) + 1 - slideMap hd u x - b) * U.mul_inv
  simp only [image_insert, Finset.map_insert, Equiv.coe_toEmbedding, slidePerm_apply]
  rw [e1, e2, e3]

theorem nerveIso_slide (U : (ZMod n)ˣ)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hmul : ∀ c, ∀ a ∈ H, c * a ∈ H)
    (hH : ∀ a ∈ H, ZMod.castHom hd (ZMod d) a = 0) (hj : ZMod.castHom hd (ZMod d) j = 0)
    (hU : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → (1 - (U : ZMod n)) * c ∈ H) :
    NerveIso (insert 1 (insert (1 + j) H)) (insert 1 (insert (1 + U * j) H)) := by
  refine nerveIso_of_blocks (slidePerm hd U)
    (fun x => ⟨_, slide_blocks hd U hadd hmul hH hj hU x⟩) fun y => ⟨slideMap hd ↑U⁻¹ (y - 1) + 1, ?_⟩
  rw [slide_blocks hd U hadd hmul hH hj hU, add_sub_cancel_right,
    slideMap_slideMap hd U.inv_mul, sub_add_cancel]

theorem card_slide (U : (ZMod n)ˣ)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hmul : ∀ c, ∀ a ∈ H, c * a ∈ H)
    (hH : ∀ a ∈ H, ZMod.castHom hd (ZMod d) a = 0) (hj : ZMod.castHom hd (ZMod d) j = 0)
    (hU : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → (1 - (U : ZMod n)) * c ∈ H) :
    (insert 1 (insert (1 + j) H)).card = (insert 1 (insert (1 + U * j) H)).card := by
  have := congrArg Finset.card (slide_blocks hd U hadd hmul hH hj hU 0)
  rwa [card_map, card_image_of_injective _ (fun a b h => by simpa using h),
    card_image_of_injective _ (fun a b h => by simpa using h)] at this

end Slide

variable [NeZero n]

omit [NeZero n] in
/-- **No affine map between a sliding pair**, when `u` is not `1` modulo the class of `j`. The
hypotheses ask for an ideal `H` with three distinct elements `0`, `h`, `2 h`, killed by `j`, and
missing `1` and `1 + j`. -/
theorem not_affineEquiv_slide {u j h : ZMod n} {H : Finset (ZMod n)}
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hmul : ∀ c, ∀ a ∈ H, c * a ∈ H)
    (hh : h ∈ H) (hh0 : h ≠ 0) (hh2 : 2 * h ≠ 0)
    (h1 : (1 : ZMod n) ∉ H) (h1j : 1 + j ∉ H) (hjH : ∀ a ∈ H, j * a = 0)
    (ha : (1 - u) * j ≠ 0) (hb : (1 + u) * j + u * j ^ 2 ≠ 0) :
    ¬ AffineEquiv (insert 1 (insert (1 + j) H)) (insert 1 (insert (1 + u * j) H)) := by
  rintro ⟨w, v, b, hwv, himg⟩
  have mem : ∀ a ∈ insert 1 (insert (1 + j) H),
      w * a + b = 1 ∨ w * a + b = 1 + u * j ∨ w * a + b ∈ H := by
    intro a ha'
    have : w * a + b ∈ insert 1 (insert (1 + u * j) H) := by
      rw [← himg]; exact mem_image_of_mem (fun x => w * x + b) ha'
    simpa only [mem_insert] using this
  have inj : ∀ x y, w * x + b = w * y + b → x = y := by
    intro x y hxy
    have hw : w * x = w * y := add_right_cancel hxy
    calc x = v * (w * x) := by linear_combination (-x) * hwv
      _ = v * (w * y) := by rw [hw]
      _ = y := by linear_combination y * hwv
  -- the translation `b` lies in `H`: otherwise `0`, `h`, `2 h` all go to the two notes outside `H`
  have hbH : b ∈ H := by
    by_contra hbH
    have out : ∀ a ∈ H, w * a + b = 1 ∨ w * a + b = 1 + u * j := by
      intro a ha'
      rcases mem a (by simp [ha']) with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · have := hadd _ e _ (hmul (-w) a ha')
        rw [show w * a + b + -w * a = b by ring] at this
        exact absurd this hbH
    have h0 : (0 : ZMod n) ∈ H := by simpa using hmul 0 h hh
    have h2 : 2 * h ∈ H := hmul 2 h hh
    have d01 : w * 0 + b ≠ w * h + b := fun e => hh0 (inj _ _ e).symm
    have d02 : w * 0 + b ≠ w * (2 * h) + b := fun e => hh2 (inj _ _ e).symm
    have d12 : w * h + b ≠ w * (2 * h) + b := fun e => hh0 (by linear_combination -(inj _ _ e))
    rcases out 0 h0 with e0 | e0 <;> rcases out h hh with e1 | e1 <;>
      rcases out (2 * h) h2 with e2 | e2 <;>
      first
      | exact d01 (e0.trans e1.symm)
      | exact d02 (e0.trans e2.symm)
      | exact d12 (e1.trans e2.symm)
  -- so the notes outside `H` go outside `H`
  have notH : ∀ a, a ∉ H → w * a + b ∉ H := by
    intro a haH hfa
    apply haH
    have hwa : w * a ∈ H := by
      have := hadd _ hfa _ (hmul (-1) b hbH)
      rwa [show w * a + b + -1 * b = w * a by ring] at this
    have := hmul v _ hwa
    rwa [show v * (w * a) = a by linear_combination a * hwv] at this
  have hjb : j * b = 0 := hjH b hbH
  have hj0 : j ≠ 0 := by rintro rfl; exact ha (mul_zero _)
  rcases mem 1 (by simp) with f1 | f1 | f1
  · rcases mem (1 + j) (by simp) with fj | fj | fj
    · exact hj0 (by linear_combination -(inj _ _ (f1.trans fj.symm)))
    · exact ha (by linear_combination fj - (1 + j) * f1 + hjb)
    · exact notH _ h1j fj
  · rcases mem (1 + j) (by simp) with fj | fj | fj
    · exact hb (by linear_combination fj - (1 + j) * f1 + hjb)
    · exact hj0 (by linear_combination -(inj _ _ (f1.trans fj.symm)))
    · exact notH _ h1j fj
  · exact notH _ h1 f1

/-- **A sliding pair forbids BCI.** -/
theorem not_isBCI_slide {d : ℕ} [NeZero d] (hd : d ∣ n) (U : (ZMod n)ˣ) {H : Finset (ZMod n)}
    {j h : ZMod n}
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hmul : ∀ c, ∀ a ∈ H, c * a ∈ H)
    (hH : ∀ a ∈ H, ZMod.castHom hd (ZMod d) a = 0) (hj : ZMod.castHom hd (ZMod d) j = 0)
    (hU : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → (1 - (U : ZMod n)) * c ∈ H)
    (hh : h ∈ H) (hh0 : h ≠ 0) (hh2 : 2 * h ≠ 0)
    (h1 : (1 : ZMod n) ∉ H) (h1j : 1 + j ∉ H) (hjH : ∀ a ∈ H, j * a = 0)
    (ha : (1 - (U : ZMod n)) * j ≠ 0) (hb : (1 + (U : ZMod n)) * j + U * j ^ 2 ≠ 0) :
    ¬ IsBCI n := fun hn =>
  not_affineEquiv_slide hadd hmul hh hh0 hh2 h1 h1j hjH ha hb
    (hn _ _ (card_slide hd U hadd hmul hH hj hU) (nerveIso_slide hd U hadd hmul hH hj hU))

/-- The multiples of `m` in `ZMod n`, for `m ∣ n`: the subgroup of order `n / m`. -/
def multiples {m : ℕ} (hm : m ∣ n) : Finset (ZMod n) :=
  univ.filter fun a => ZMod.castHom hm (ZMod m) a = 0

theorem mem_multiples {m : ℕ} (hm : m ∣ n) (a : ZMod n) :
    a ∈ multiples hm ↔ ZMod.castHom hm (ZMod m) a = 0 := by
  simp only [multiples, Finset.mem_filter, Finset.mem_univ, true_and]

theorem add_mem_multiples {m : ℕ} (hm : m ∣ n) :
    ∀ a ∈ multiples hm, ∀ b ∈ multiples hm, a + b ∈ multiples hm := by
  intro a ha b hb
  rw [mem_multiples] at *
  rw [map_add, ha, hb, add_zero]

theorem mul_mem_multiples {m : ℕ} (hm : m ∣ n) :
    ∀ c, ∀ a ∈ multiples hm, c * a ∈ multiples hm := by
  intro c a ha
  rw [mem_multiples] at *
  rw [map_mul, ha, mul_zero]

private theorem five_le_of_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : 5 ≤ q := by
  have := hq.two_le
  by_contra h
  interval_cases q
  · exact h2 rfl
  · exact h3 rfl
  · exact absurd hq (by norm_num)

/-- **No note clock of `p²` notes is BCI**, for a prime `p ≥ 5`: the chords
`{multiples of p} ∪ {1, 1 + p}` and `{multiples of p} ∪ {1, 1 + 2 p}` have the same web. -/
theorem not_isBCI_sq {p : ℕ} [NeZero p] (hp : p.Prime) (h5 : 5 ≤ p) : ¬ IsBCI (p * p) := by
  have hd : p ∣ p * p := dvd_mul_right p p
  have hcop : Nat.Coprime 2 (p * p) := by
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact Nat.Coprime.mul_right this this
  have hU : (ZMod.unitOfCoprime 2 hcop : ZMod (p * p)) = 2 := by
    rw [ZMod.coe_unitOfCoprime]; norm_num
  have hpp : (p : ZMod (p * p)) * p = 0 := by exact_mod_cast ZMod.natCast_self (p * p)
  have hdvd : ∀ k : ℕ, (k : ZMod (p * p)) = 0 → p * p ∣ k :=
    fun k hk => (ZMod.natCast_eq_zero_iff _ _).mp hk
  have hp0 : ZMod.castHom hd (ZMod p) (p : ZMod (p * p)) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hne : (p : ZMod (p * p)) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd hp.pos (hdvd p h0); nlinarith
  have : Fact (1 < p) := ⟨by omega⟩
  refine not_isBCI_slide hd (ZMod.unitOfCoprime 2 hcop) (H := multiples hd) (j := p) (h := p)
    (add_mem_multiples hd) (mul_mem_multiples hd) (fun a ha => (mem_multiples hd a).mp ha) hp0
    (fun c hc => (mem_multiples hd _).mpr (by rw [map_mul, hc, mul_zero]))
    ((mem_multiples hd _).mpr hp0) hne ?_ ?_ ?_ ?_ ?_ ?_
  · intro h0
    have : ((2 * p : ℕ) : ZMod (p * p)) = 0 := by push_cast; exact h0
    have h2 := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_right hp.pos (hdvd _ this))
    omega
  · rw [mem_multiples, map_one]; exact one_ne_zero
  · rw [mem_multiples, map_add, map_one, hp0, add_zero]; exact one_ne_zero
  · intro a ha
    rw [mem_multiples, ZMod.castHom_eq_zero_iff_dvd_val] at ha
    obtain ⟨k, hk⟩ := ha
    rw [← ZMod.natCast_zmod_val a, hk]
    push_cast
    linear_combination (k : ZMod (p * p)) * hpp
  · rw [hU]; intro h0; exact hne (by linear_combination -h0)
  · rw [hU]; intro h0
    have : ((3 * p : ℕ) : ZMod (p * p)) = 0 := by push_cast; linear_combination h0 - 2 * hpp
    have h3 := Nat.le_of_dvd three_pos (Nat.dvd_of_mul_dvd_mul_right hp.pos (hdvd _ this))
    omega

/-- **No note clock of `9 p` notes is BCI**, for a prime `p ≥ 5`: the chords
`{0, 3 p, 6 p} ∪ {1, -2}` and `{0, 3 p, 6 p} ∪ {1, -2 - 3 p²}` have the same web. -/
theorem not_isBCI_nine_mul {q : ℕ} [NeZero q] (hq : q.Prime) (h5 : 5 ≤ q) : ¬ IsBCI (9 * q) := by
  have hd : 3 ∣ 9 * q := ⟨3 * q, by ring⟩
  have hm : 3 * q ∣ 9 * q := ⟨3, by ring⟩
  have h3q : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have hcop : Nat.Coprime (1 + q * q) (9 * q) := by
    refine Nat.Coprime.mul_right ?_
      ((Nat.coprime_add_mul_right_left 1 q q).mpr (Nat.coprime_one_left q))
    have h3 : Nat.Coprime (1 + q * q) 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.dvd_iff_mod_eq_zero]
      have : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases this with h | h <;> rw [Nat.add_mod, Nat.mul_mod, h] <;> decide
    simpa using Nat.Coprime.pow_right 2 h3
  have hU : (ZMod.unitOfCoprime (1 + q * q) hcop : ZMod (9 * q)) = 1 + q * q := by
    rw [ZMod.coe_unitOfCoprime]; push_cast; ring
  have hdvd : ∀ k : ℕ, (k : ZMod (9 * q)) = 0 → 9 * q ∣ k :=
    fun k hk => (ZMod.natCast_eq_zero_iff _ _).mp hk
  have : Fact (1 < 3 * q) := ⟨by omega⟩
  refine not_isBCI_slide hd (ZMod.unitOfCoprime (1 + q * q) hcop) (H := multiples hm) (j := -3)
    (h := ((3 * q : ℕ) : ZMod (9 * q))) (add_mem_multiples hm) (mul_mem_multiples hm) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_multiples, ZMod.castHom_eq_zero_iff_dvd_val] at ha
    rw [ZMod.castHom_eq_zero_iff_dvd_val]
    exact dvd_trans (dvd_mul_right 3 q) ha
  · rw [map_neg, map_ofNat]; decide
  · intro c hc
    rw [ZMod.castHom_eq_zero_iff_dvd_val] at hc
    obtain ⟨k, hk⟩ := hc
    rw [mem_multiples, ← ZMod.natCast_zmod_val c, hk, hU]
    have h3 : (3 : ZMod (3 * q)) * q = 0 := by exact_mod_cast ZMod.natCast_self (3 * q)
    simp only [map_mul, map_sub, map_add, map_one, map_natCast, map_ofNat, Nat.cast_mul,
      Nat.cast_ofNat]
    linear_combination (-(q : ZMod (3 * q)) * k) * h3
  · rw [mem_multiples, map_natCast, ZMod.natCast_self]
  · intro h0
    have := Nat.le_of_dvd (by omega) (hdvd _ h0); omega
  · intro h0
    have : ((6 * q : ℕ) : ZMod (9 * q)) = 0 := by push_cast at h0 ⊢; linear_combination h0
    have := Nat.le_of_dvd (by omega) (hdvd _ this); omega
  · rw [mem_multiples, map_one]; exact one_ne_zero
  · rw [mem_multiples, map_add, map_one, map_neg, map_ofNat]
    intro h0
    have : ((2 : ℕ) : ZMod (3 * q)) = 0 := by push_cast; linear_combination -h0
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp this); omega
  · intro a ha
    rw [mem_multiples, ZMod.castHom_eq_zero_iff_dvd_val] at ha
    obtain ⟨k, hk⟩ := ha
    rw [← ZMod.natCast_zmod_val a, hk]
    have h9 : (9 : ZMod (9 * q)) * q = 0 := by exact_mod_cast ZMod.natCast_self (9 * q)
    push_cast
    linear_combination (-(k : ZMod (9 * q))) * h9
  · rw [hU]; intro h0
    have : ((3 * q * q : ℕ) : ZMod (9 * q)) = 0 := by push_cast; linear_combination h0
    have h9 : 3 * q * 3 ∣ 3 * q * q := by
      have := hdvd _ this; rwa [show 9 * q = 3 * q * 3 by ring] at this
    exact h3q (Nat.dvd_of_mul_dvd_mul_left (by omega) h9)
  · rw [hU]; intro h0
    have : ((3 + 6 * q * q : ℕ) : ZMod (9 * q)) = 0 := by push_cast; linear_combination h0
    have hq3 : q ∣ 3 + 6 * q * q := dvd_trans ⟨9, by ring⟩ (hdvd _ this)
    have : q ∣ 3 := (Nat.dvd_add_right (show q ∣ 6 * q * q from ⟨6 * q, by ring⟩)).mp (by rwa [add_comm] at hq3)
    have := Nat.le_of_dvd three_pos this; omega

private theorem ne_two_of_dvd_odd {p m : ℕ} (hm : Odd m) (hp : p ∣ m) : p ≠ 2 := by
  rintro rfl
  exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hp)

/-- **The "only if" half of `BCINoteClockConjecture`.** A BCI note clock has 9 notes, or `k`, `2 k`
or `4 k` notes with `k` odd and squarefree. Otherwise it has 8, 18, 27, `p²` or `9 p` notes inside
it for a prime `p ≥ 5` (`not_isBCI_of_dvd_of_mem`, `not_isBCI_sq`, `not_isBCI_nine_mul`). -/
theorem IsBCI.eq_nine_or_exists (h : IsBCI n) :
    n = 9 ∨ ∃ k, Odd k ∧ Squarefree k ∧ (n = k ∨ n = 2 * k ∨ n = 4 * k) := by
  obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  have hdvd : ∀ k, k ∣ m → k ∣ n := fun k hk => hn ▸ Dvd.dvd.mul_left hk _
  have ha : a ≤ 2 := by
    by_contra ha
    refine not_isBCI_of_eight_dvd ?_ h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
    exact hn ▸ ⟨2 ^ b * m, by ring⟩
  by_cases hsq : Squarefree m
  · right
    refine ⟨m, hm, hsq, ?_⟩
    interval_cases a <;> simp [hn]
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpm⟩ := hsq
  have hp2 : p ≠ 2 := ne_two_of_dvd_odd hm (dvd_trans (dvd_mul_right p p) hpm)
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨m', rfl⟩ := hpm
    have h27 : ¬ 3 ∣ m' := fun h3 => by
      obtain ⟨t, rfl⟩ := h3
      exact not_isBCI_of_dvd_of_mem (m := 27) (by simp) (hdvd _ ⟨t, by ring⟩) h
    have ha0 : a = 0 := by
      by_contra ha0
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      exact not_isBCI_of_dvd_of_mem (m := 18) (by simp) (hn ▸ ⟨2 ^ b * m', by ring⟩) h
    subst ha0
    by_cases hm1 : m' = 1
    · left; subst hm1; simpa using hn
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hq2 : q ≠ 2 := ne_two_of_dvd_odd hm (dvd_trans hqm ⟨3 * 3, by ring⟩)
    have hq3 : q ≠ 3 := fun h3 => h27 (h3 ▸ hqm)
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨t, rfl⟩ := hqm
    exact absurd h (not_isBCI_of_dvd (not_isBCI_nine_mul hq (five_le_of_prime hq hq2 hq3))
      (hdvd _ ⟨t, by ring⟩))
  · have : NeZero p := ⟨hp.ne_zero⟩
    exact absurd h (not_isBCI_of_dvd (not_isBCI_sq hp (five_le_of_prime hp hp2 hp3)) (hdvd _ hpm))

/-- With the "only if" half proved, `BCINoteClockConjecture` is its "if" half: every note clock
of 9, `k`, `2 k` or `4 k` notes, `k` odd and squarefree, is BCI. -/
theorem bciNoteClockConjecture_iff : BCINoteClockConjecture ↔
    ∀ (n : ℕ) [NeZero n],
      (n = 9 ∨ ∃ k, Odd k ∧ Squarefree k ∧ (n = k ∨ n = 2 * k ∨ n = 4 * k)) → IsBCI n :=
  ⟨fun h n _ => (h n).mpr, fun h n _ => ⟨IsBCI.eq_nine_or_exists, h n⟩⟩

end OrbitCover
