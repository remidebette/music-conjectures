module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sparse first-digit class and the three-line case

Local lemmas for §§3–4 of the manuscript. The two prefix divisibilities are hypotheses
where they are used. An inverse-root matrix is used in place of an inner product.
-/

@[expose] public section

namespace TriplePriority.Star

open Finset

section Counts

variable {p q r : ℕ}

/-- At least one of the two sides consists entirely of multiples of r. -/
theorem orient {I J : Type*} (hr : r.Prime) (n : I → ℕ) (b : J → ℕ)
    (h : ∀ i j, p * q * r ∣ n i * b j) : (∀ i, r ∣ n i) ∨ (∀ j, r ∣ b j) := by
  by_cases hn : ∀ i, r ∣ n i
  · exact .inl hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact .inr fun j => (hr.dvd_mul.mp ((Nat.dvd_mul_left r _).trans (h i j))).resolve_left hi

private theorem exists_le_avg {k a : ℕ} (hk : 0 < k) (f : Fin k → ℕ)
    (hs : ∑ i, f i = k * a) : ∃ i, f i ≤ a := by
  let _ : NeZero k := ⟨hk.ne'⟩
  by_contra hn
  have h : ∑ _i : Fin k, a < ∑ i, f i :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => lt_of_not_ge fun he => hn ⟨i, he⟩
  simp [hs] at h

private theorem uniform_of_ge_avg {k a : ℕ} (f : Fin k → ℕ)
    (hs : ∑ i, f i = k * a) (hb : ∀ i, a ≤ f i) (i : Fin k) : f i = a := by
  refine le_antisymm (le_of_not_gt fun hh => ?_) (hb i)
  have h : ∑ _j : Fin k, a < ∑ j, f j :=
    sum_lt_sum (fun j _ => hb j) ⟨i, mem_univ i, hh⟩
  simp [hs] at h

private theorem not_dvd_of_small {x y : ℕ} (hx : 0 < x) (hxy : x < y) : ¬ y ∣ x :=
  fun h => (Nat.not_le_of_lt hxy) (Nat.le_of_dvd hx h)

private theorem prod_dvd_of_prime_dvd {n : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (h1 : q ∣ n) (h2 : r ∣ n) : q * r ∣ n :=
  ((Nat.coprime_primes hq hr).mpr hqr.ne).mul_dvd_of_dvd_of_dvd h1 h2

/-- After orientation, the reflected-prefix divisibility forces each exact row
label size to be a multiple of r. -/
theorem exact_multiple {I : Type*} (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (n b : Fin q → ℕ) (f : I → ℕ)
    (hn : ∀ i, 0 < n i) (hb : ∀ j, 0 < b j)
    (sn : ∑ i, n i = p * q * r) (sb : ∑ j, b j = p * q * r)
    (ho : ∀ i, r ∣ n i) (h : ∀ i j, p * q * r ∣ n i * b j)
    (hf : ∀ z j, p * q * r ∣ q * (f z * b j)) : ∀ z, r ∣ f z := by
  have hm : p * q * r = q * (p * r) := by rw [mul_comm p q, mul_assoc]
  obtain ⟨i, hi⟩ := exists_le_avg hq.pos n (sn.trans hm)
  obtain ⟨j, hj⟩ := exists_le_avg hq.pos b (sb.trans hm)
  have hlt : p * r < q * r := (Nat.mul_lt_mul_right hr.pos).mpr hpq
  have hqni : ¬ q ∣ n i := fun hd =>
    not_dvd_of_small (hn i) (hi.trans_lt hlt) (prod_dvd_of_prime_dvd hq hr hqr hd (ho i))
  have hqbj : q ∣ b j :=
    (hq.dvd_mul.mp (((Nat.dvd_mul_left q p).trans (Nat.dvd_mul_right _ r)).trans
      (h i j))).resolve_left hqni
  have hrbj : ¬ r ∣ b j := fun hd =>
    not_dvd_of_small (hb j) (hj.trans_lt hlt) (prod_dvd_of_prime_dvd hq hr hqr hqbj hd)
  intro z
  have h1 : r ∣ q * (f z * b j) := (Nat.dvd_mul_left _ _).trans (hf z j)
  exact (hr.dvd_mul.mp ((hr.dvd_mul.mp h1).resolve_left
    (not_dvd_of_small hq.pos hqr))).resolve_right hrbj

/-- A class with at least q units forces a positive class smaller than p units. -/
theorem small_class (hpq : p < q) (hr : 0 < r) (n : Fin q → ℕ)
    (hn : ∀ i, 0 < n i) (sn : ∑ i, n i = p * q * r)
    (ho : ∀ i, r ∣ n i) (heavy : ∃ i, q * r ≤ n i) :
    ∃ i u, 0 < u ∧ u < p ∧ n i = r * u := by
  have hm : p * q * r = q * (p * r) := by rw [mul_comm p q, mul_assoc]
  have hex : ∃ i, n i < p * r := by
    by_contra h
    obtain ⟨j, hj⟩ := heavy
    have he := uniform_of_ge_avg n (sn.trans hm) (fun i => le_of_not_gt fun hl => h ⟨i, hl⟩) j
    exact (Nat.not_le_of_lt ((Nat.mul_lt_mul_right hr).mpr hpq)) (he ▸ hj)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨u, hu⟩ := ho i
  refine ⟨i, u, Nat.pos_of_ne_zero (fun he => ?_), ?_, hu⟩
  · exact (hn i).ne' (by rw [hu, he, mul_zero])
  · apply (Nat.mul_lt_mul_left hr).mp
    rw [← hu, mul_comm r p]
    exact hi

/-- Saturation of a p-parent. Counts c are populations over all columns with a
given exact p-label. Every other hypothesis is a one-cell prefix relation or a
size bound. In the intended application v is a nonempty proper child of v₀. -/
theorem circle_saturation (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (c n : Fin p → ℕ)
    (hc : ∀ l, 0 < c l ∧ c l ≤ q)
    (hn : ∀ i, 0 < n i) (sn : ∑ i, n i = p * q * r)
    (h1 : ∀ i l, p * q * r ∣ p * (n i * c l))
    (h2 : ∀ i, p * q * r ∣ n i * ∑ l, c l)
    (h3 : ∃ i v, 0 < v ∧ v < n i ∧ p * q * r ∣ p * (v * ∑ l, c l)) :
    ∀ l, c l = q := by
  have hm : p * q * r = p * (q * r) := mul_assoc _ _ _
  have cancel (x y : ℕ) (hd : p * q * r ∣ p * (x * y))
      (hyq : ¬ q ∣ y) (hyr : ¬ r ∣ y) : q * r ∣ x := by
    rw [hm] at hd
    have ha := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    exact prod_dvd_of_prime_dvd hq hr hqr
      ((hq.dvd_mul.mp ((Nat.dvd_mul_right _ _).trans ha)).resolve_right hyq)
      ((hr.dvd_mul.mp ((Nat.dvd_mul_left _ _).trans ha)).resolve_right hyr)
  intro l
  refine le_antisymm (hc l).2 (le_of_not_gt fun hl => ?_)
  have he : ∀ i, n i = q * r := uniform_of_ge_avg n (sn.trans hm) fun i =>
    Nat.le_of_dvd (hn i) (cancel _ _ (h1 i l)
      (not_dvd_of_small (hc l).1 hl) (not_dvd_of_small (hc l).1 (hl.trans hqr)))
  obtain ⟨i, v, hv, hvn, hd⟩ := h3
  rw [he i] at hvn
  have hC := h2 i
  rw [he i, hm, mul_comm p (q * r)] at hC
  obtain ⟨d, hcd⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hq.pos hr.pos) hC
  have hsum : ∑ j, c j < ∑ _j : Fin p, q :=
    sum_lt_sum (fun j _ => (hc j).2) ⟨l, mem_univ l, hl⟩
  have hsmall : d < q := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    simpa [← hcd] using hsum
  have hpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hh := single_le_sum (f := c) (fun j _ => Nat.zero_le _) (mem_univ l)
    rw [hcd, hzero, mul_zero] at hh
    exact (Nat.not_le_of_lt (hc l).1) hh
  rw [hcd] at hd
  exact not_dvd_of_small hv hvn (cancel _ _ hd
    (fun hh => not_dvd_of_small hpos hsmall ((hq.dvd_mul.mp hh).resolve_left
      (not_dvd_of_small hp.pos hpq)))
    (fun hh => not_dvd_of_small hpos (hsmall.trans hqr) ((hr.dvd_mul.mp hh).resolve_left
      (not_dvd_of_small hp.pos (hpq.trans hqr)))))

/-- Even cardinality 2qr. A purported column difference with equal r-labels
and different q-labels would give equal sibling parities, either at the first
level or on all parents of some deeper level. The counts in each deeper
child are multiples of r by exact_multiple and addition. -/
theorem even_middle_impossible {M : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h2q : 2 < q) (hqr : q < r) (n : Fin q → ℕ)
    (hn : ∀ i, 0 < n i) (sn : ∑ i, n i = 2 * q * r)
    (ho : ∀ i, r ∣ n i) (heavy : ∃ i, q * r ≤ n i)
    (hpar : (∀ i j, n i % 2 = n j % 2) ∨
      ∃ c : Fin q → Fin M → Fin q → ℕ,
        (∀ i, ∑ a, ∑ j, c i a j = n i) ∧ (∀ i a j, r ∣ c i a j) ∧
        (∀ i a j l, c i a j % 2 = c i a l % 2)) : False := by
  obtain ⟨i, u, hu, hsmall, hi⟩ := small_class h2q hr.pos n hn sn ho heavy
  have he : u = 1 := le_antisymm (Nat.le_of_lt_succ hsmall) hu
  rw [he, mul_one] at hi
  have hqodd := hq.eq_two_or_odd.resolve_left h2q.ne'
  have hrodd := hr.eq_two_or_odd.resolve_left (h2q.trans hqr).ne'
  rcases hpar with hfirst | ⟨c, hc, hd, hs⟩
  · have hrest (j : Fin q) : n j % 2 = 1 := by rw [hfirst j i, hi, hrodd]
    have hh := sum_nat_mod univ 2 n
    rw [sn] at hh
    simp only [hrest, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hqodd, mul_assoc, Nat.mul_mod_right] at hh
    contradiction
  · have ht := (hc i).trans hi
    have hz : (∑ a, ∑ j, c i a j) % 2 = 1 := by rw [ht, hrodd]
    rw [sum_nat_mod] at hz
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := fun a => (∑ j, c i a j) % 2) (fun hh => by rw [hh] at hz; contradiction)
    rw [sum_nat_mod] at hne
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := fun j => c i a j % 2) (fun hh => by rw [hh] at hne; contradiction)
    have hpos (l : Fin q) : 0 < c i a l := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hj (by rw [hs i a j l, h, Nat.zero_mod])
    have hbound : ∑ _l : Fin q, r ≤ ∑ l, c i a l :=
      sum_le_sum fun l _ => Nat.le_of_dvd (hpos l) (hd i a l)
    have hle := hbound.trans (single_le_sum (f := fun a => ∑ j, c i a j)
      (fun _ _ => Nat.zero_le _) ha)
    rw [ht] at hle
    have hqrle : q * r ≤ r := by simpa using hle
    exact (Nat.not_le_of_lt ((Nat.mul_lt_mul_right hr.pos).mpr hq.one_lt))
      (by simpa using hqrle)

end Counts

section Coordinates

variable {Y A B C : Type*}

/-- Two nonconstant coordinates have a pair on which both change. -/
theorem vary_together (a : Y → A) (b : Y → B)
    (ha : ∃ x y, a x ≠ a y) (hb : ∃ x y, b x ≠ b y) :
    ∃ x y, a x ≠ a y ∧ b x ≠ b y := by
  obtain ⟨x, y, hxy⟩ := ha
  obtain ⟨s, t, hst⟩ := hb
  by_contra hn
  have h : ∀ x y, a x ≠ a y → b x = b y :=
    fun u v huv => by_contra fun hne => hn ⟨u, v, huv, hne⟩
  have hh (z : Y) : b z = b x := by
    by_cases he : a z = a x
    · exact (h z y (he ▸ hxy)).trans (h x y hxy).symm
    · exact h _ _ he
  exact hst ((hh s).trans (hh t).symm)

/-- With at least three values of a and both b,c nonconstant, absence of a
pair changing all coordinates forces a union of three concurrent lines. -/
theorem three_lines (a : Y → A) (b : Y → B) (c : Y → C)
    (ha : ∀ i j, ∃ x, a x ≠ i ∧ a x ≠ j)
    (hb : ∃ x y, b x ≠ b y) (hc : ∃ x y, c x ≠ c y)
    (hn : ∀ x y, a x = a y ∨ b x = b y ∨ c x = c y) :
    ∃ i j k, ∀ x, (a x = i ∧ b x = j) ∨ (a x = i ∧ c x = k) ∨
                           (b x = j ∧ c x = k) := by
  obtain ⟨s, t, hst⟩ := hb
  obtain ⟨u, hu, _⟩ := ha (a s) (a s)
  obtain ⟨x, y, hax, hbx⟩ := vary_together a b ⟨u, s, hu⟩ ⟨s, t, hst⟩
  have hcx : c x = c y := ((hn x y).resolve_left hax).resolve_left hbx
  have hout (w : Y) (hw : c w ≠ c x) :
      (a w = a x ∧ b w = b y) ∨ (a w = a y ∧ b w = b x) := by
    have h1 := hn w x
    have h2 := hn w y
    grind
  obtain ⟨z, hz⟩ : ∃ z, c z ≠ c x := by
    obtain ⟨w, v, h⟩ := hc
    by_cases he : c w = c x
    · exact ⟨v, fun hh => h (he.trans hh.symm)⟩
    · exact ⟨w, he⟩
  have hcorner (w : Y) (hw : c w ≠ c x) : a w = a z ∧ b w = b z := by
    have h1 := hout w hw
    have h2 := hout z hz
    by_contra hne
    have hbw : b w ≠ b z := by grind
    obtain ⟨v, hvx, hvy⟩ := ha (a x) (a y)
    have hv : c v = c x := by
      by_contra hcv
      have h3 := hout v hcv
      grind
    have h4 := hn v w
    have h5 := hn v z
    grind
  refine ⟨a z, b z, c x, fun v => ?_⟩
  by_cases hv : c v = c x
  · have hh := hn v z
    grind
  · exact .inl (hcorner v hv)

end Coordinates

section Pairing

variable {X Y K A : Type*} [Fintype Y] [DecidableEq X] [CommSemiring K]

/-- The restricted inverse row cannot annihilate every column. This works over
any commutative semiring for which the displayed inverse and entry data hold. -/
theorem restricted_row (L : X → Y → K) (R : Y → X → K)
    (hLR : ∀ x z, ∑ y, L x y * R y z = if x = z then 1 else 0)
    (F : Finset X) (u : Y) (hF : ∃ x ∈ F, R u x ≠ 0) :
    ∃ y, ∑ x ∈ F, R u x * L x y ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := hF
  by_contra hn
  have hzero : ∀ y, ∑ x ∈ F, R u x * L x y = 0 :=
    fun y => by_contra fun h => hn ⟨y, h⟩
  apply hne
  calc
    R u z = ∑ x ∈ F, R u x * (∑ y, L x y * R y z) := by simp [hLR, hz]
    _ = ∑ y, (∑ x ∈ F, R u x * L x y) * R y z := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = 0 := by simp [hzero]

/-- In distinct prefix classes proportional restrictions of inverse rows are
impossible, even if direct self-pairing on F vanishes. -/
theorem prefix_of_proportional (L : X → Y → K) (R : Y → X → K)
    (hLR : ∀ x z, ∑ y, L x y * R y z = if x = z then 1 else 0)
    (F : Finset X) (u v : Y) (hF : ∃ x ∈ F, R u x ≠ 0)
    (a : Y → A)
    (hort : ∀ y z, a y ≠ a z → ∑ x ∈ F, R y x * L x z = 0)
    (hprop : ∃ d : K, ∀ x ∈ F, R u x = d * R v x) : a u = a v := by
  obtain ⟨d, hd⟩ := hprop
  obtain ⟨w, hw⟩ := restricted_row L R hLR F u hF
  have hu : a u = a w := by_contra fun hn => hw (hort _ _ hn)
  have hv : a v = a w := by
    by_contra hn
    apply hw
    calc
      _ = d * ∑ x ∈ F, R v x * L x w := by
        rw [mul_sum]
        exact sum_congr rfl fun x hx => by rw [hd x hx, mul_assoc]
      _ = 0 := by rw [hort v w hn, mul_zero]
  exact hu.trans hv.symm

end Pairing

section Slices

variable {p q r : ℕ} {I Y X A B K : Type*}

/-- Sibling parity at a primitive frequency on a slice with fewer than p points
makes every residue multiplicity even. Each parent is allowed its own counts. -/
theorem small_slice_even (c : I → Fin p → ℕ)
    (hsize : ∀ i, ∑ j, c i j < p)
    (hsib : ∀ i j k, c i j % 2 = c i k % 2) :
    ∀ i j, c i j % 2 = 0 := by
  intro i j
  by_contra h
  have hpos (k : Fin p) : 1 ≤ c i k := by
    by_contra hlt
    have he : c i k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_not_ge hlt))
    exact h ((hsib i j k).trans (by rw [he]))
  have hh : ∑ _k : Fin p, 1 ≤ ∑ k, c i k := sum_le_sum fun k _ => hpos k
  exact (Nat.not_le_of_lt (hsize i)) (by simpa using hh)

variable [Fintype Y] [DecidableEq X] [CommSemiring K]

/-- Exact-label separation in the Q,R configuration.

Here a is the first q-digit, b the exact p-label, e the exponent of the
p-difference order. Z d and V d are vanishing at all primitive roots of
order p^d on the leaf F and on its small r-slice. The Fourier inputs are kept
explicit. Only one cross-colour witness w is needed, since larger exponents
are unchanged on switching from u to w. -/
theorem exact_separation (L : X → Y → K) (R : Y → X → K)
    (hLR : ∀ x z, ∑ y, L x y * R y z = if x = z then 1 else 0)
    (F : Finset X) (a : Y → A) (o : A) (b : Y → B) (e : Y → Y → ℕ)
    (u z w : Y) (hF : ∃ x ∈ F, R u x ≠ 0)
    (hu : a u ≠ o) (hw : a w ≠ o) (hdiff : a u ≠ a w)
    (hort : ∀ y, a u ≠ a y → ∑ x ∈ F, R u x * L x y = 0)
    (hord : ∀ y, e u w < e u y → e w y = e u y)
    (Z V : ℕ → Prop)
    (hcross : ∀ y y', a y ≠ o → a y' ≠ o → a y ≠ a y' → Z (e y y'))
    (hrow : ∀ y, a u = a y → Z (e u y) → ∑ x ∈ F, R u x * L x y = 0)
    (hslice : b u = b z → ∀ y, a y ≠ o → (Z (e u y) ↔ V (e u y)))
    (c : I → Fin p → ℕ)
    (hsize : ∀ i, ∑ j, c i j < p)
    (hsib : V (e u w) → ∀ i j k, c i j % 2 = c i k % 2)
    (hlow : (∀ i j, c i j % 2 = 0) → ∀ d ≤ e u w, V d) :
    b u ≠ b z := by
  intro hshared
  obtain ⟨y, hy⟩ := restricted_row L R hLR F u hF
  have hay : a u = a y := by_contra fun h => hy (hort y h)
  have hyo : a y ≠ o := hay ▸ hu
  apply hy
  apply hrow _ hay
  by_cases h : e u y ≤ e u w
  · have hv := (hslice hshared w hw).mp (hcross u w hu hw hdiff)
    exact (hslice hshared y hyo).mpr
      (hlow (small_slice_even c hsize (hsib hv)) _ h)
  · rw [← hord y (lt_of_not_ge h)]
    exact hcross w y hw hyo (fun he => hdiff (hay.trans he.symm))

/-- Equality of supports in the q-children on any fixed p-parent.
The hypothesis hdiff is the parity relation for the symmetric difference.
The capacity and full-circle implications only concern labels which occur. -/
theorem children_agree (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (T : Fin q → Fin p → Prop) (c n : Fin p → ℕ)
    (hdiff : ∀ j k l, T j l ≠ T k l → ∀ t, T j t ≠ T k t)
    (hcap : ∀ j l, T j l → 0 < c l ∧ c l ≤ q)
    (hfull : ∀ j l, T j l → c l = q → ∀ k, T k l)
    (hn : ∀ i, 0 < n i) (sn : ∑ i, n i = p * q * r)
    (h1 : ∀ i l, p * q * r ∣ p * (n i * c l))
    (h2 : ∀ i, p * q * r ∣ n i * ∑ l, c l)
    (h3 : ∃ i v, 0 < v ∧ v < n i ∧ p * q * r ∣ p * (v * ∑ l, c l)) :
    ∀ j k, T j = T k := by
  have h (j k : Fin q) (l : Fin p) (hj : T j l) : T k l := by
    by_contra hk
    have hall := hdiff j k l (fun he => hk (he ▸ hj))
    have hc (t : Fin p) : 0 < c t ∧ c t ≤ q := by
      by_cases he : T j t
      · exact hcap j t he
      · apply hcap k t
        exact by_contra fun hh => hall t (propext ⟨fun h' => False.elim (he h'),
          fun h' => False.elim (hh h')⟩)
    exact hk (hfull j l hj (circle_saturation hp hq hr hpq hqr c n hc hn sn h1 h2 h3 l) k)
  exact fun j k => funext fun l => propext ⟨h j k l, h k j l⟩

end Slices

section Branch

variable {p q r : ℕ} {X Y K I A B C W H J D : Type*} [Fintype Y]

/-- A column at a particular q-parent, q-child and exact p-label. -/
def Present (b : Y → B) (t : Y → H × Fin q) (h : H) (j : Fin q) (x : B) : Prop :=
  ∃ y, b y = x ∧ t y = (h, j)

/-- Odd-coordinate injectivity, uniqueness of the q-parent and constancy of
the r-coordinate give both the capacity bound and the equality case. -/
theorem capacity [DecidableEq B] (b : Y → B) (t : Y → H × Fin q) (k : Y → C)
    (hinj : ∀ y z, b y = b z → t y = t z → k y = k z → y = z)
    (hpar : ∀ y z, b y = b z → k y = k z → (t y).1 = (t z).1)
    {h : H} {j : Fin q} {x : B} (hy : Present b t h j x)
    (hk : ∀ y z, b y = x → b z = x → k y = k z) :
    0 < Fintype.card {y // b y = x} ∧ Fintype.card {y // b y = x} ≤ q ∧
      (Fintype.card {y // b y = x} = q → ∀ l, Present b t h l x) := by
  obtain ⟨u, hu, ht⟩ := hy
  let f : {y // b y = x} → Fin q := fun y => (t y.1).2
  have hf : Function.Injective f := by
    rintro ⟨y, hy⟩ ⟨z, hz⟩ he
    have hb := hy.trans hz.symm
    have hr := hk y z hy hz
    exact Subtype.ext (hinj y z hb (Prod.ext (hpar y z hb hr) he) hr)
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hle
  refine ⟨Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩, hle, fun hq l => ?_⟩
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, hq.trans (Fintype.card_fin q).symm⟩
  obtain ⟨⟨y, hy⟩, he⟩ := hbij.surjective l
  have hfst := hpar y u (hy.trans hu.symm) (hk y u hy hu)
  rw [ht] at hfst
  exact ⟨y, hy, Prod.ext hfst he⟩

variable [DecidableEq X] [CommSemiring K]

/-- A fixed row cut G i is used at each depth i. Columns in different
prefixes at i pair to zero on it. With other labels fixed and the preceding
prefix shared, inverse rows on the same cut differ by a scalar. -/
theorem common_parent (L : X → Y → K) (R : Y → X → K)
    (hLR : ∀ x z, ∑ y, L x y * R y z = if x = z then 1 else 0)
    (b : Y → B) (t : Y → H × Fin q) (k : Y → C)
    (G : J → Finset X) (prev curr : J → Y → D)
    (hsplit : ∀ u v, (t u).1 ≠ (t v).1 → ∃ i, prev i u = prev i v ∧ curr i u ≠ curr i v)
    (hG : ∀ i u, ∃ x ∈ G i, R u x ≠ 0)
    (hcut : ∀ i y z, curr i y ≠ curr i z → ∑ x ∈ G i, R y x * L x z = 0)
    (hprop : ∀ i u v, b u = b v → k u = k v → prev i u = prev i v →
      ∃ d : K, ∀ x ∈ G i, R u x = d * R v x) :
    ∀ u v, b u = b v → k u = k v → (t u).1 = (t v).1 := by
  intro u v hb hk
  by_contra hh
  obtain ⟨i, hprev, hcurr⟩ := hsplit u v hh
  exact hcurr (prefix_of_proportional L R hLR (G i) u v (hG i u) (curr i)
    (hcut i) (hprop i u v hb hk hprev))

/-- Conditional conclusion of the three-line argument. The input is stated
at the level of the reduced matrix, first and last digits, and row populations.

The Fourier inputs at the small leaf are stated explicitly as the cut
identities and inversion on an r-slice. Z,V encode vanishing on the leaf
and on the chosen slice at *all* primitive p-power roots. The remaining
structural inputs are sibling parity, the low-order consequence of even
residue counts, symmetric differences, the endpoint lifting rule, activity
and prefix divisibilities. No separation or capacity conclusion is assumed. -/
theorem three_way_difference [DecidableEq W]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (L : X → Y → K) (R : Y → X → K)
    (hLR : ∀ x z, ∑ y, L x y * R y z = if x = z then 1 else 0)
    (f : Y → A) (a : Y → B) (k : Y → C)
    (hf : ∀ i j, ∃ x, f x ≠ i ∧ f x ≠ j)
    (ha : ∀ i j, ∃ x, a x ≠ i ∧ a x ≠ j)
    (hk : ∃ x y, k x ≠ k y)
    (b : Y → W × Fin p) (t : Y → H × Fin q)
    (hfirst : ∀ y z, (t y).1 = (t z).1 → a y = a z)
    (hinj : ∀ y z, b y = b z → t y = t z → k y = k z → y = z)
    (G : J → Finset X) (prev curr : J → Y → D)
    (hsplit : ∀ u v, (t u).1 ≠ (t v).1 → ∃ i, prev i u = prev i v ∧ curr i u ≠ curr i v)
    (hG : ∀ i u, ∃ x ∈ G i, R u x ≠ 0)
    (hcut : ∀ i y z, curr i y ≠ curr i z → ∑ x ∈ G i, R y x * L x z = 0)
    (hprop : ∀ i u v, b u = b v → k u = k v → prev i u = prev i v →
      ∃ d : K, ∀ x ∈ G i, R u x = d * R v x)
    (F : Finset X) (hF : ∀ u, ∃ x ∈ F, R u x ≠ 0)
    (hort : ∀ u y, a u ≠ a y → ∑ x ∈ F, R u x * L x y = 0)
    (e : W × Fin p → W × Fin p → ℕ) (Z V : ℕ → Prop)
    (hpos : ∀ i j, i ≠ j → 0 < e i j)
    (hord : ∀ i j l, e i j < e i l → e j l = e i l)
    (hcross : ∀ y z, k y = k z → a y ≠ a z → Z (e (b y) (b z)))
    (hrow : ∀ y z, k y = k z → Z (e (b y) (b z)) → ∑ x ∈ F, R y x * L x z = 0)
    (hslice : ∀ y z, k y ≠ k z → a y ≠ a z → (Z (e (b y) (b z)) ↔ V (e (b y) (b z))))
    (c : ℕ → I → Fin p → ℕ)
    (hsize : ∀ d i, ∑ j, c d i j < p)
    (hsib : ∀ d, 0 < d → V d → ∀ i j l, c d i j % 2 = c d i l % 2)
    (hlow : ∀ D, 0 < D → (∀ i j, c D i j % 2 = 0) → ∀ d ≤ D, V d)
    (n : Fin p → ℕ) (v : Fin q → ℕ)
    (hn : ∀ i, 0 < n i) (sn : ∑ i, n i = p * q * r)
    (hv : ∀ i, 0 < v i) (sv : ∑ i, v i = p * q * r)
    (ho : ∀ i, r ∣ v i) (heavy : ∃ i, q * r ≤ v i)
    (pop : W → Fin p → ℕ)
    (hpop : ∀ w l, pop w l = Fintype.card {y // b y = (w, l)})
    (h1 : ∀ w i l, p * q * r ∣ p * (n i * pop w l))
    (h2 : ∀ w i, p * q * r ∣ n i * ∑ l, pop w l)
    (h3 : ∀ w, ∃ i s, 0 < s ∧ s < n i ∧ p * q * r ∣ p * (s * ∑ l, pop w l))
    (hdiff : ∀ h κ, (∀ y, (t y).1 = h → k y = κ) → ∀ w j j' l,
        Present b t h j (w, l) ≠ Present b t h j' (w, l) →
        ∀ l', Present b t h j (w, l') ≠ Present b t h j' (w, l'))
    (hend : ∀ h κ, (∃ u, (t u).1 = h) → (∀ y, (t y).1 = h → k y = κ) →
        (∀ j j' x, Present b t h j x ↔ Present b t h j' x) → ∀ i l, v i = v l) :
    ∃ y z, f y ≠ f z ∧ a y ≠ a z ∧ k y ≠ k z := by
  by_contra hnot
  have hpair (u z : Y) : f u = f z ∨ a u = a z ∨ k u = k z := by
    by_cases h : f u = f z
    · exact .inl h
    by_cases g : a u = a z
    · exact .inr (.inl g)
    exact .inr (.inr (by_contra fun l => hnot ⟨u, z, h, g, l⟩))
  obtain ⟨y₀, y₁, h₀⟩ := hk
  obtain ⟨y₂, h₂, _⟩ := ha (a y₀) (a y₀)
  obtain ⟨_, o, κ, hlines⟩ := three_lines f a k hf ⟨y₂, y₀, h₂⟩ ⟨y₀, y₁, h₀⟩ hpair
  have hQ (u : Y) (hu : a u ≠ o) : k u = κ := by
    rcases hlines u with h | h | h
    · exact (hu h.2).elim
    · exact h.2
    · exact h.2
  have hpar := common_parent L R hLR b t k G prev curr hsplit hG hcut hprop
  have hsep (u z : Y) (hu : a u ≠ o) (hz : k z ≠ κ) : b u ≠ b z := by
    obtain ⟨w, hw, hwa⟩ := ha o (a u)
    have heq : k u = k w := (hQ u hu).trans (hQ w hw).symm
    have he : 0 < e (b u) (b w) :=
      hpos _ _ fun h => hwa (hfirst u w (hpar u w h heq)).symm
    apply exact_separation L R hLR F a o b (fun s t => e (b s) (b t)) u z w
      (hF u) hu hw hwa.symm (hort u) (fun y => hord _ _ _) Z V
      (fun y y' hy hy' => hcross y y' ((hQ y hy).trans (hQ y' hy').symm))
      (fun y hy => hrow u y ((hQ u hu).trans (hQ y (hy ▸ hu)).symm))
      _ (c _) (hsize _) (hsib _ he) (hlow _ he)
    intro h y hy
    have hzy : k z ≠ k y := fun hh => hz (hh.trans (hQ y hy))
    have hza : a z = o := by_contra fun g => hz (hQ z g)
    rw [h]
    exact hslice z y hzy (fun hh => hy (hh.symm.trans hza))
  obtain ⟨u, hu, _⟩ := ha o o
  let h := (t u).1
  have hact (y : Y) (hy : (t y).1 = h) : a y ≠ o := (hfirst y u hy).symm ▸ hu
  have hfix (y : Y) (hy : (t y).1 = h) := hQ y (hact y hy)
  have hcap (w : W) (j : Fin q) (l : Fin p) (hj : Present b t h j (w, l)) :
      0 < pop w l ∧ pop w l ≤ q ∧ (pop w l = q → ∀ j', Present b t h j' (w, l)) := by
    rw [hpop]
    apply capacity b t k hinj hpar hj
    obtain ⟨y, hy, ht⟩ := hj
    have hyQ := hact y (by rw [ht])
    have hg (z : Y) (hz : b z = (w, l)) : k z = κ :=
      by_contra fun hkz => hsep y z hyQ hkz (hy.trans hz.symm)
    exact fun z z' hz hz' => (hg z hz).trans (hg z' hz').symm
  have hall (j j' : Fin q) (x : W × Fin p) : Present b t h j x ↔ Present b t h j' x := by
    obtain ⟨w, l⟩ := x
    have hT := children_agree hp hq hr hpq hqr (fun a d => Present b t h a (w, d))
      (pop w) n (hdiff h κ hfix w)
      (fun a d ha => ⟨(hcap w a d ha).1, (hcap w a d ha).2.1⟩)
      (fun a d ha => (hcap w a d ha).2.2)
      hn sn (h1 w) (h2 w) (h3 w) j j'
    exact Iff.of_eq (congrFun hT l)
  have heq := hend h κ ⟨u, rfl⟩ hfix hall
  obtain ⟨i, s, _, hs, hi⟩ := small_class hpq hr.pos v hv sv ho heavy
  obtain ⟨j, hj⟩ := heavy
  rw [heq j i, hi, mul_comm r s] at hj
  exact (Nat.not_le_of_lt ((Nat.mul_lt_mul_right hr.pos).mpr (hs.trans hpq))) hj

end Branch

end TriplePriority.Star
