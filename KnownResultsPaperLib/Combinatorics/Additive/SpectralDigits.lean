module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLevelMatching
public import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The base-`p` levels of a spectral pair

Let `p` be a prime and `b` prime to `p`. A spectral pair of `ℤ/p^(n+1) b` is written here with two
finite sets of indices, the *rows* `A` and the *columns* `B`, of the same size `k`: a row has a value
`z` modulo `p ^ (n + 1)` and a value `x` modulo `b`, a column has `w` and `y`, and different rows
are orthogonal for every twist (`UnusedPrimePow.RowOrth`).

* `HasOrder j t`: the residue `t` has additive order `p ^ j`.
* `Pure A z j`, `pl A z`: `j` is a *level* of the rows when the characters of order `p ^ j` of `z`
  sum to `0`. Then the classes modulo `p ^ j` in one class modulo `p ^ (j - 1)` have the same size
  (`Pure.mul_card`), so the levels are at most the factors `p` in `k` (`card_pl_le`).
* Two rows with the same `x` differ in `z` by the order of a level of the columns
  (`exists_level_of_x_eq`), so a value of `x` is taken at most `p ^ m` times, `m` the number of
  levels at hand (`card_filter_x_le`).
* A class of rows modulo `p ^ h` and a class of columns modulo `p ^ (n + 1 - h)` are
  *complementary*: their Gram matrix squares to `k` times itself (`sum_gram_cl`). So `k` divides the
  product of their sizes (`card_dvd_card_mul_card`), and `k ≤ b M_A M_B` for bounds `M_A`, `M_B` on
  the repetitions of `x` and `y` in them (`card_le_of_mult`).
* When `k = p ^ v * c`, `p ∤ c` and `b < p c`, there are exactly `v` levels on each side (`card_pl`),
  and if `j` is the smallest for the columns, `n + 2 - j` is one for the rows
  (`mem_pl_of_isLeast`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 2 p. 5 (levels and
divisibility) and Lemma 3 p. 5 (matching of the levels, with the norm bound). Only the smallest level
is matched here, and the modulus `p ^ (n + 1)` is kept.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

/-! ### Classes modulo a power of `p`, and orders -/

section Order

variable {p n : ℕ} [hp : Fact p.Prime]

/-- A value modulo `p ^ (n + 1)` of additive order `p ^ j`, `1 ≤ j ≤ n + 1`. -/
def HasOrder (j : ℕ) (t : ZMod (p ^ (n + 1))) : Prop :=
  1 ≤ j ∧ j ≤ n + 1 ∧ p ^ (n + 1 - j) ∣ t.val ∧ ¬ p ^ (n + 1 - j + 1) ∣ t.val

theorem exists_hasOrder {t : ZMod (p ^ (n + 1))} (ht : t ≠ 0) : ∃ j, HasOrder j t := by
  have h0 : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero _).1 h)
  have hle : t.val.factorization p < n + 1 := by
    by_contra! h
    exact h0 (Nat.eq_zero_of_dvd_of_lt
      ((pow_dvd_pow p h).trans (Nat.ordProj_dvd _ _)) t.val_lt)
  refine ⟨n + 1 - t.val.factorization p, by lia, by lia, ?_, ?_⟩
  · rw [Nat.sub_sub_self hle.le]
    exact Nat.ordProj_dvd _ _
  · rw [Nat.sub_sub_self hle.le]
    exact Nat.pow_succ_factorization_not_dvd h0 hp.out

omit hp in
theorem HasOrder.pow_dvd_iff {j h : ℕ} {t : ZMod (p ^ (n + 1))} (ht : HasOrder j t) :
    p ^ h ∣ t.val ↔ h ≤ n + 1 - j := by
  refine ⟨fun hd => ?_, fun hle => (pow_dvd_pow p hle).trans ht.2.2.1⟩
  by_contra! hlt
  exact ht.2.2.2 ((pow_dvd_pow p hlt).trans hd)

omit hp in
theorem HasOrder.exists_val_eq {j : ℕ} {t : ZMod (p ^ (n + 1))} (ht : HasOrder j t) :
    ∃ d, t.val = p ^ (n + 1 - j) * d ∧ ¬ p ∣ d := by
  obtain ⟨d, hd⟩ := ht.2.2.1
  refine ⟨d, hd, fun ⟨e, he⟩ => ht.2.2.2 ⟨e, ?_⟩⟩
  rw [hd, he, pow_succ, mul_assoc]

theorem mod_eq_iff {h : ℕ} (hh : h ≤ n + 1) (t t' : ZMod (p ^ (n + 1))) :
    t.val % p ^ h = t'.val % p ^ h ↔ p ^ h ∣ (t - t').val :=
  (dvd_val_sub_iff (pow_dvd_pow p hh) t t').symm

theorem mul_eq_zero_of_pow_dvd {h : ℕ} (hh : h ≤ n + 1) {s t : ZMod (p ^ (n + 1))}
    (hs : p ^ h ∣ s.val) (ht : p ^ (n + 1 - h) ∣ t.val) : s * t = 0 := by
  rw [← ZMod.natCast_zmod_val s, ← ZMod.natCast_zmod_val t, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  have := mul_dvd_mul hs ht
  rwa [← pow_add, Nat.add_sub_cancel' hh] at this

end Order

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime]

/-- The elements in the class of `t` modulo `p ^ h`. -/
def cl (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) (h : ℕ) (t : ZMod (p ^ (n + 1))) : Finset ι :=
  A.filter fun a => (z a).val % p ^ h = t.val % p ^ h

omit hp in
theorem mem_cl {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {h : ℕ} {t : ZMod (p ^ (n + 1))}
    {a : ι} : a ∈ cl A z h t ↔ a ∈ A ∧ (z a).val % p ^ h = t.val % p ^ h := Finset.mem_filter

omit hp in
theorem cl_subset (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) (h : ℕ) (t : ZMod (p ^ (n + 1))) :
    cl A z h t ⊆ A := Finset.filter_subset _ _

omit hp in
theorem cl_zero (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) (t : ZMod (p ^ (n + 1))) :
    cl A z 0 t = A := by simp [cl, Nat.mod_one]

omit hp in
/-- If the sums of `f` over the classes modulo `p ^ h` vanish, so does the sum over a union of
classes. -/
theorem sum_filter_eq_zero_of_cl {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {h : ℕ} {f : ι → ℂ}
    (h0 : ∀ t, ∑ a ∈ cl A z h t, f a = 0) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a a', (z a).val % p ^ h = (z a').val % p ^ h → (P a ↔ P a')) :
    ∑ a ∈ A.filter P, f a = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := A.image fun a => (z a).val % p ^ h)
    (g := fun a => (z a).val % p ^ h)
    (fun a ha => Finset.mem_image_of_mem _ (Finset.mem_filter.1 ha).1)]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hr
  by_cases hP₀ : P a₀
  · rw [← h0 (z a₀)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [cl, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, (hP _ _ h3).2 hP₀⟩, h3⟩⟩
  · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
    intro a ha h3
    exact hP₀ ((hP _ _ h3).1 (Finset.mem_filter.1 ha).2)

/-! ### Pure levels -/

/-- Level `j`: the characters of order `p ^ j` of `z` sum to `0` over `A`, for every twist. -/
def Pure (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) (j : ℕ) : Prop :=
  ∀ u : ℕ, ¬ p ∣ u → ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (n + 1))) *
    (((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * z a)) = 0

open Classical in
/-- The levels of `A`. -/
noncomputable def pl (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) : Finset ℕ :=
  (Finset.Icc 1 (n + 1)).filter (Pure A z)

theorem mem_pl {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {j : ℕ} :
    j ∈ pl A z ↔ (1 ≤ j ∧ j ≤ n + 1) ∧ Pure A z j := by simp [pl]

theorem val_pow {j : ℕ} (hj : 1 ≤ j) :
    (((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1)))).val = p ^ (n + 1 - j) * 1 := by
  rw [mul_one, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (by lia))]

/-- **The child test**, unweighted: at a level `j`, the classes modulo `p ^ j` in a class modulo
`p ^ (j - 1)` have the same size. -/
theorem Pure.mul_card {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (h : Pure A z j) (t : ZMod (p ^ (n + 1))) :
    p * (cl A z j t).card = (cl A z (j - 1) t).card := by
  have h1 := mul_sum_filter_eq_of_twist (F := fun _ => 1)
    (v := fun a => ((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * z a)
    (fun u hu => by simpa only [mul_one] using h u hu)
    (((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * t)
  have hd := val_pow (p := p) (n := n) hj1
  have hd1 := hp.out.not_dvd_one
  simp only [← sub_eq_zero (a := _ * z _), ← mul_sub, mul_eq_zero_iff_of_val hjn hd hd1,
    natCast_mul_mul_eq_zero_iff_of_val hj1 hjn hd hd1, dvd_val_sub_iff (pow_dvd_pow p hjn),
    dvd_val_sub_iff (pow_dvd_pow p (show j - 1 ≤ n + 1 by lia)), Finset.sum_const, nsmul_eq_mul,
    mul_one] at h1
  exact_mod_cast h1

/-- At a level `j` the sum with the character vanishes over each class modulo `p ^ (j - 1)`. -/
theorem Pure.sum_cl {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (h : Pure A z j) {u : ℕ} (hu : ¬ p ∣ u) (t : ZMod (p ^ (n + 1))) :
    ∑ a ∈ cl A z (j - 1) t, stdAddChar ((u : ZMod (p ^ (n + 1))) *
      (((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * z a)) = 0 := by
  have h1 := sum_filter_twist_eq_zero (F := fun _ => 1)
    (v := fun a => ((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * z a)
    (fun u hu => by simpa only [mul_one] using h u hu)
    (((p ^ (n + 1 - j) : ℕ) : ZMod (p ^ (n + 1))) * t) hu
  simpa only [← mul_sub, natCast_mul_mul_eq_zero_iff_of_val hj1 hjn (val_pow (p := p) hj1)
    hp.out.not_dvd_one, dvd_val_sub_iff (pow_dvd_pow p (show j - 1 ≤ n + 1 by lia)),
    mul_one, cl] using h1

/-- A selection at a lower place keeps the levels above it. -/
theorem Pure.filter {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (h : Pure A z j) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a a', (z a).val % p ^ (j - 1) = (z a').val % p ^ (j - 1) → (P a ↔ P a')) :
    Pure (A.filter P) z j :=
  fun _ hu => sum_filter_eq_zero_of_cl (h.sum_cl hj1 hjn hu) P hP

/-- Some class modulo `p ^ h` has no more factors `p` than the levels up to `h` allow. -/
theorem exists_not_dvd_card_cl {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {e : ℕ}
    (he : ¬ p ^ e ∣ A.card) {h : ℕ} (hh : h ≤ n + 1) :
    ∃ t, ¬ p ^ e ∣ p ^ ((pl A z).filter (· ≤ h)).card * (cl A z h t).card := by
  induction h with
  | zero =>
    refine ⟨0, ?_⟩
    rw [cl_zero, Finset.filter_eq_empty_iff.2 fun j hj h0 => ?_]
    · simpa using he
    · have := (mem_pl.1 hj).1.1
      lia
  | succ h ih =>
    obtain ⟨t, ht⟩ := ih (by lia)
    by_cases hmem : h + 1 ∈ pl A z
    · refine ⟨t, ?_⟩
      have h1 : (pl A z).filter (· ≤ h + 1) = insert (h + 1) ((pl A z).filter (· ≤ h)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h2, h3⟩
          rcases Nat.lt_or_ge h j with h4 | h4
          · exact Or.inl (by lia)
          · exact Or.inr ⟨h2, h4⟩
        · rintro (rfl | ⟨h2, h3⟩)
          · exact ⟨hmem, le_rfl⟩
          · exact ⟨h2, by lia⟩
      have h2 := (mem_pl.1 hmem).2.mul_card (by lia) hh t
      rw [Nat.add_sub_cancel] at h2
      rwa [h1, Finset.card_insert_of_notMem (by simp), pow_succ, mul_assoc, h2]
    · by_contra! hall
      have h1 : (pl A z).filter (· ≤ h + 1) = (pl A z).filter (· ≤ h) := by
        refine Finset.filter_congr fun j hj => ⟨fun h2 => ?_, fun h2 => by lia⟩
        have : j ≠ h + 1 := fun h3 => hmem (h3 ▸ hj)
        lia
      rw [h1] at hall
      refine ht ?_
      classical
      rw [Finset.card_eq_sum_card_image fun a => (z a).val % p ^ (h + 1), Finset.mul_sum]
      refine Finset.dvd_sum fun r hr => ?_
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hr
      convert hall (z a₀) using 3
      ext a
      simp only [cl, Finset.mem_filter]
      refine ⟨fun ⟨⟨h2, _⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨h2, ?_⟩, h3⟩⟩
      have h4 := congrArg (· % p ^ h) h3
      simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p h.le_succ)] at h4
      exact h4.trans (mem_cl.1 ha₀).2

/-- There are at most as many levels as factors `p` in the size. -/
theorem card_pl_le {A : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {v : ℕ}
    (hv : ¬ p ^ (v + 1) ∣ A.card) : (pl A z).card ≤ v := by
  obtain ⟨t, ht⟩ := exists_not_dvd_card_cl (z := z) hv le_rfl
  rw [Finset.filter_true_of_mem fun j hj => (mem_pl.1 hj).1.2] at ht
  by_contra! hlt
  exact ht ((pow_dvd_pow p hlt).trans (dvd_mul_right _ _))

/-- **The digit bound.** Elements told apart by the digits at the places of `T` are at most
`p ^ |T|`. -/
theorem card_le_pow_of_hasOrder {S : Finset ι} {z : ι → ZMod (p ^ (n + 1))} {T : Finset ℕ}
    (h : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → ∃ j ∈ T, HasOrder j (z a - z a')) : S.card ≤ p ^ T.card := by
  classical
  have hcard := Finset.card_le_card_of_injOn (s := S) (t := Finset.univ)
    (fun a (i : T) => (⟨(z a).val / p ^ (n + 1 - i) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p))
    (by simp) ?_
  · simpa using hcard
  intro a ha a' ha' hf
  by_contra hne
  obtain ⟨j, hjT, hj⟩ := h a ha a' ha' hne
  have hdig := congrArg Fin.val (congrFun hf ⟨j, hjT⟩)
  exact hj.2.2.2 (pow_succ_dvd_val_sub_of_digit_eq
    (pow_dvd_pow p (by have := hj.1; have := hj.2.1; lia)) hj.2.2.1 hdig)

/-! ### Spectral pairs in coordinates -/

variable [NeZero b] {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
  {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))}

/-- The twisted orthogonality of the columns, from that of the rows: the matrix is square. -/
theorem rowOrth_swap {m : ℕ} (hcard : A.card = B.card) {z : ι → ZMod (p ^ m)}
    {w : κ → ZMod (p ^ m)} (hrow : RowOrth A B x y m z w) : RowOrth B A y x m w z := by
  intro u hu β hβ β' hβ' hbb
  have hrow' : RowOrth A B x y m (fun a => (u : ZMod (p ^ m)) * z a) w := by
    intro u' hu' a ha a' ha' haa
    have h := hrow (u' * u) (fun h => (Nat.Prime.dvd_mul hp.out).1 h |>.elim hu' hu) a ha a' ha' haa
    rw [← h]
    refine Finset.sum_congr rfl fun β _ => ?_
    push_cast
    ring_nf
  have h := colOrth_of_rowOrth hcard hrow' β hβ β' hβ' hbb
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cc]
  congr 1 <;> congr 1 <;> ring

/-- Two different rows with the same `x` differ in `z` by an order that is a level of the
columns. -/
theorem exists_level_of_x_eq (hrow : RowOrth A B x y (n + 1) z w) (hB : B.card ≠ 0) {a a' : ι}
    (ha : a ∈ A) (ha' : a' ∈ A) (haa : a ≠ a') (hx : x a = x a') :
    ∃ j ∈ pl B w, HasOrder j (z a - z a') := by
  have hcc : ∀ β, cc x y a a' β = 1 := fun β => by simp [cc, hx]
  have h := fun u hu => hrow.twist ha ha' haa u hu
  simp only [hcc] at h
  have hz : z a - z a' ≠ 0 := fun hz => by
    simpa [hz, hB] using h 1 hp.out.not_dvd_one
  obtain ⟨j, hj⟩ := exists_hasOrder hz
  obtain ⟨d, hd, hdp⟩ := hj.exists_val_eq
  have hd' : z a - z a' = (d : ZMod (p ^ (n + 1))) * ((p ^ (n + 1 - j) : ℕ) : ZMod _) := by
    rw [← ZMod.natCast_zmod_val (z a - z a'), hd, Nat.cast_mul, mul_comm]
  simp only [hd', mul_assoc] at h
  refine ⟨j, mem_pl.2 ⟨⟨hj.1, hj.2.1⟩, fun u hu => ?_⟩, hj⟩
  simpa only [mul_one] using twist_of_isUnit ((ZMod.isUnit_iff_coprime _ _).2
    ((hp.out.coprime_iff_not_dvd.2 hdp).symm.pow_right _)) h hu

/-- **The fibre bound.** In a class modulo `p ^ h` of the rows, a value of `x` is taken at most
`p ^ m` times, `m` the number of levels of the columns up to `n + 1 - h`. -/
theorem card_filter_x_le (hrow : RowOrth A B x y (n + 1) z w) (hB : B.card ≠ 0) {h : ℕ}
    (hh : h ≤ n + 1) (t : ZMod (p ^ (n + 1))) (s : ZMod b) :
    ((cl A z h t).filter fun a => x a = s).card ≤
      p ^ ((pl B w).filter (· ≤ n + 1 - h)).card := by
  refine card_le_pow_of_hasOrder (z := z) fun a ha a' ha' haa => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha'
  obtain ⟨j, hj, hjo⟩ := exists_level_of_x_eq hrow hB (mem_cl.1 h1).1 (mem_cl.1 h3).1 haa
    (h2.trans h4.symm)
  have := hjo.pow_dvd_iff.1
    ((mod_eq_iff hh _ _).1 ((mem_cl.1 h1).2.trans (mem_cl.1 h3).2.symm))
  exact ⟨j, Finset.mem_filter.2 ⟨hj, by have := hjo.2.1; lia⟩, hjo⟩

/-! ### The Gram matrix of a class of rows over a complementary class of columns -/

/-- Rows in different classes modulo `p ^ h` are orthogonal, for every twist, over the columns
selected by a condition on `w` modulo `p ^ (n + 1 - h)`. -/
theorem sum_twist_filter_eq_zero (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) {h : ℕ} (hh : h ≤ n + 1) (hne : (z a).val % p ^ h ≠ (z a').val % p ^ h) {u : ℕ}
    (hu : ¬ p ∣ u) (P : κ → Prop) [DecidablePred P]
    (hP : ∀ β β', (w β).val % p ^ (n + 1 - h) = (w β').val % p ^ (n + 1 - h) → (P β ↔ P β')) :
    ∑ β ∈ B.filter P, stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * w β)) *
      cc x y a a' β = 0 := by
  have haa : a ≠ a' := fun h => hne (by rw [h])
  have hz : z a - z a' ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.1 h0])
  obtain ⟨j, hj⟩ := exists_hasOrder hz
  obtain ⟨d, hd, hdp⟩ := hj.exists_val_eq
  have hj1 := hj.1
  have hjn := hj.2.1
  have hlt : n + 1 - h ≤ j - 1 := by
    by_contra! h0
    exact hne ((mod_eq_iff hh _ _).2 (hj.pow_dvd_iff.2 (by lia)))
  refine sum_filter_eq_zero_of_cl (z := w) (h := j - 1) (fun w₀ => ?_) P fun β β' hβ => hP β β' ?_
  · have h := sum_filter_twist_eq_zero (hrow.twist ha ha' haa) ((z a - z a') * w₀) hu
    simp only [← mul_sub, natCast_mul_mul_eq_zero_iff_of_val hj1 hjn hd hdp,
      dvd_val_sub_iff (pow_dvd_pow p (show j - 1 ≤ n + 1 by lia))] at h
    exact h
  · have h4 := congrArg (· % p ^ (n + 1 - h)) hβ
    simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hlt)] using h4

theorem gram_self (Bs : Finset κ) (a : ι) : gram (x := x) (y := y) z w Bs a a = Bs.card := by
  simp [gram, cc]

theorem conj_gram (Bs : Finset κ) (a a' : ι) :
    starRingEnd ℂ (gram (x := x) (y := y) z w Bs a a') = gram (x := x) (y := y) z w Bs a' a := by
  simp only [gram, map_sum, map_mul, conj_cc, ← AddChar.map_neg_eq_conj]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 2
  ring

theorem gram_cl_eq_zero (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) {h : ℕ} (hh : h ≤ n + 1) (hne : (z a).val % p ^ h ≠ (z a').val % p ^ h)
    (w₀ : ZMod (p ^ (n + 1))) :
    gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀) a a' = 0 := by
  have h1 := sum_twist_filter_eq_zero hrow ha ha' hh hne hp.out.not_dvd_one
    (fun β => (w β).val % p ^ (n + 1 - h) = w₀.val % p ^ (n + 1 - h))
    fun β β' hβ => by rw [hβ]
  simpa only [Nat.cast_one, one_mul, gram, cl] using h1

/-- **Complementary cuts.** Within a class of rows modulo `p ^ h`, the Gram matrix over a class of
columns modulo `p ^ (n + 1 - h)` squares to `k` times itself. -/
theorem sum_gram_cl (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card) {h : ℕ}
    (hh : h ≤ n + 1) (w₀ t : ZMod (p ^ (n + 1))) {a : ι} (ha : a ∈ cl A z h t) (a' : ι) :
    ∑ a'' ∈ cl A z h t, gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀) a a'' *
      gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀) a'' a' =
        A.card * gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀) a a' := by
  classical
  rw [← sum_gram_mul_gram (colOrth_of_rowOrth hAB hrow) (cl_subset B w (n + 1 - h) w₀) a a']
  refine Finset.sum_subset (cl_subset _ _ _ _) fun a'' ha'' hn => ?_
  rw [gram_cl_eq_zero hrow (mem_cl.1 ha).1 ha'' hh (fun h0 => hn (mem_cl.2
    ⟨ha'', h0.symm.trans (mem_cl.1 ha).2⟩)), zero_mul]

/-- For two rows of one class modulo `p ^ h`, the phase is constant on a class of columns modulo
`p ^ (n + 1 - h)`. -/
theorem gram_cl_eq {a a' : ι} {h : ℕ} (hh : h ≤ n + 1)
    (hcl : (z a).val % p ^ h = (z a').val % p ^ h) (w₀ : ZMod (p ^ (n + 1))) :
    gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀) a a' =
      stdAddChar ((z a - z a') * w₀) * Qj B x y w (n + 1 - h) w₀ a a' := by
  rw [gram, Qj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h1 := mul_eq_zero_of_pow_dvd hh ((mod_eq_iff hh _ _).1 hcl)
    ((mod_eq_iff (Nat.sub_le _ _) _ _).1 (mem_cl.1 hβ).2)
  rw [show (z a - z a') * w β = (z a - z a') * w₀ by linear_combination h1]

/-- The same without the phases. -/
theorem sum_Qj_mul_Qj (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card) {h : ℕ}
    (hh : h ≤ n + 1) (w₀ t : ZMod (p ^ (n + 1))) {a a' : ι} (ha : a ∈ cl A z h t)
    (ha' : a' ∈ cl A z h t) :
    ∑ a'' ∈ cl A z h t, Qj B x y w (n + 1 - h) w₀ a a'' * Qj B x y w (n + 1 - h) w₀ a'' a' =
      A.card * Qj B x y w (n + 1 - h) w₀ a a' := by
  have hcl : ∀ {a₁ a₂}, a₁ ∈ cl A z h t → a₂ ∈ cl A z h t →
      (z a₁).val % p ^ h = (z a₂).val % p ^ h := fun h1 h2 =>
    (mem_cl.1 h1).2.trans (mem_cl.1 h2).2.symm
  have h1 := sum_gram_cl (x := x) (y := y) hrow hAB hh w₀ t ha a'
  rw [gram_cl_eq hh (hcl ha ha'), Finset.sum_congr rfl fun a'' ha'' => by
    rw [gram_cl_eq hh (hcl ha ha''), gram_cl_eq hh (hcl ha'' ha')]] at h1
  have h2 : ∀ a'', stdAddChar ((z a - z a'') * w₀) * Qj B x y w (n + 1 - h) w₀ a a'' *
      (stdAddChar ((z a'' - z a') * w₀) * Qj B x y w (n + 1 - h) w₀ a'' a') =
        stdAddChar ((z a - z a') * w₀) * (Qj B x y w (n + 1 - h) w₀ a a'' *
          Qj B x y w (n + 1 - h) w₀ a'' a') := fun a'' => by
    rw [show (z a - z a') * w₀ = (z a - z a'') * w₀ + (z a'' - z a') * w₀ by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun a'' _ => h2 a'', ← Finset.mul_sum, mul_left_comm] at h1
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h1

/-- If `G² = k G` on a finite set, the trace of `G` is `k` times a natural number. -/
theorem exists_trace_eq_mul_nat {ι : Type*} (s : Finset ι) (G : ι → ι → ℂ) {k : ℂ} (hk : k ≠ 0)
    (h : ∀ a ∈ s, ∀ a' ∈ s, ∑ a'' ∈ s, G a a'' * G a'' a' = k * G a a') :
    ∃ r : ℕ, ∑ a ∈ s, G a a = k * r := by
  classical
  let P : Matrix s s ℂ := Matrix.of fun i j => G i j / k
  have hP : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_coe_sort s (fun a => G i a / k * (G a j / k))]
    have := h i i.2 j j.2
    rw [show ∑ a ∈ s, G i a / k * (G a j / k) = (∑ a ∈ s, G i a * G a j) / k ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, this]
    field_simp
  have htr := Matrix.IsIdempotentElem.trace_eq_rank (e := P) hP
  refine ⟨P.rank, ?_⟩
  rw [← htr, Matrix.trace]
  simp only [Matrix.diag, P, Matrix.of_apply]
  rw [Finset.sum_coe_sort s (fun a => G a a / k), ← Finset.sum_div]
  field_simp

/-- **The rank identity.** `k` divides `|A_α| |B_β|` for complementary classes. -/
theorem card_dvd_card_mul_card (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hA : A.card ≠ 0) {h : ℕ} (hh : h ≤ n + 1) (t w₀ : ZMod (p ^ (n + 1))) :
    A.card ∣ (cl A z h t).card * (cl B w (n + 1 - h) w₀).card := by
  obtain ⟨r, hr⟩ := exists_trace_eq_mul_nat (cl A z h t)
    (gram (x := x) (y := y) z w (cl B w (n + 1 - h) w₀)) (Nat.cast_ne_zero.2 hA)
    fun a ha a' _ => sum_gram_cl hrow hAB hh w₀ t ha a'
  refine ⟨r, ?_⟩
  simp only [gram_self, Finset.sum_const, nsmul_eq_mul] at hr
  exact_mod_cast hr

/-- **The norm bound.** Complementary classes of rows and of columns, with no value of `x` repeated
more than `M_A` times and no value of `y` more than `M_B` times: `k ≤ b M_A M_B`. -/
theorem card_le_of_mult (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    {h : ℕ} (hh : h ≤ n + 1) {t w₀ : ZMod (p ^ (n + 1))} (hAc : (cl A z h t).Nonempty)
    (hBc : (cl B w (n + 1 - h) w₀).Nonempty) {MA MB : ℕ}
    (hMA : ∀ s, ((cl A z h t).filter fun a => x a = s).card ≤ MA)
    (hMB : ∀ s, ((cl B w (n + 1 - h) w₀).filter fun β => y β = s).card ≤ MB) :
    A.card ≤ b * MA * MB := by
  classical
  obtain ⟨a₀, ha₀⟩ := hAc
  set Bc := cl B w (n + 1 - h) w₀ with hBcdef
  have hG : ∑ a ∈ cl A z h t, ‖gram (x := x) (y := y) z w Bc a a₀‖ ^ 2 =
      A.card * Bc.card := by
    have h := sum_gram_cl (x := x) (y := y) hrow hAB hh w₀ t ha₀ a₀
    rw [gram_self] at h
    apply Complex.ofReal_injective
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.mul_conj', conj_gram, mul_comm]
  have hphase : ∀ a ∈ cl A z h t, ‖gram (x := x) (y := y) z w Bc a a₀‖ =
      ‖∑ β ∈ Bc, stdAddChar (x a * y β) * stdAddChar (-(x a₀ * y β))‖ := by
    intro a ha
    rw [gram_cl_eq hh ((mem_cl.1 ha).2.trans (mem_cl.1 ha₀).2.symm), norm_mul, AddChar.norm_apply,
      one_mul]
    refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
    rw [cc, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
  have hF := sum_norm_sq_le (cl A z h t) Bc x y hMA hMB fun β => stdAddChar (-(x a₀ * y β))
  simp only [AddChar.norm_apply, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hF
  have h3 : (A.card : ℝ) * Bc.card ≤ b * MA * MB * Bc.card := by
    rw [← hG, Finset.sum_congr rfl fun a ha => by rw [hphase a ha]]
    exact hF
  have hpos : (0 : ℝ) < Bc.card := by exact_mod_cast hBc.card_pos
  exact_mod_cast le_of_mul_le_mul_right h3 hpos

/-! ### Counting the levels -/

section Count

variable {v c : ℕ}

omit hp in
theorem card_pos_of_eq (hp0 : 0 < p) (hc : ¬ p ∣ c) (hA : A.card = p ^ v * c) : 0 < A.card := by
  rw [hA]
  exact Nat.mul_pos (pow_pos hp0 _) (Nat.pos_of_ne_zero fun h => hc (h ▸ dvd_zero p))

theorem not_pow_succ_dvd (hc : ¬ p ∣ c) : ¬ p ^ (v + 1) ∣ p ^ v * c := fun h =>
  hc (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos v) (by rwa [← pow_succ]))

omit [NeZero b] in
theorem le_of_pow_mul_le (hb : b < p * c) {m : ℕ} (h : p ^ v * c ≤ b * p ^ m) : v ≤ m := by
  by_contra! hlt
  have h1 : p ^ m * (p * c) ≤ p ^ v * c := by
    rw [← mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_right c (Nat.pow_le_pow_right hp.out.pos hlt)
  have h2 := Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.out.pos m)
  rw [mul_comm b] at h
  lia

/-- **The number of levels** is the number of factors `p` in the size, when `b < p c`. -/
theorem card_pl (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = p ^ v * c)
    (hB : B.card = p ^ v * c) (hc : ¬ p ∣ c) (hb : b < p * c) : (pl B w).card = v := by
  classical
  refine le_antisymm (card_pl_le (hB ▸ not_pow_succ_dvd hc)) (le_of_pow_mul_le hb ?_)
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := A) (t := Finset.univ) (f := x)
    (fun _ _ => Finset.mem_univ _) (p ^ (pl B w).card) fun s _ => by
      have := card_filter_x_le hrow (card_pos_of_eq hp.out.pos hc hB).ne' (Nat.zero_le _) 0 s
      rw [cl_zero] at this
      exact this.trans (Nat.pow_le_pow_right hp.out.pos (Finset.card_filter_le _ _))
  rwa [Finset.card_univ, ZMod.card, hA, mul_comm (p ^ (pl B w).card)] at h1

/-- **Matching the smallest level.** If `j` is the smallest level of the columns, `n + 2 - j` is a
level of the rows. -/
theorem mem_pl_of_isLeast (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = p ^ v * c)
    (hB : B.card = p ^ v * c) (hc : ¬ p ∣ c) (hb : b < p * c) {j : ℕ} (hj : j ∈ pl B w)
    (hmin : ∀ j' ∈ pl B w, j ≤ j') : n + 1 - j + 1 ∈ pl A z := by
  classical
  have hAB : A.card = B.card := hA.trans hB.symm
  have hcol := rowOrth_swap hAB hrow
  have hA0 := card_pos_of_eq hp.out.pos hc hA
  have hB0 := card_pos_of_eq hp.out.pos hc hB
  obtain ⟨⟨hj1, hjn⟩, -⟩ := mem_pl.1 hj
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hA0
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.1 hB0
  have hlow : (pl B w).filter (· ≤ j - 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j' hj' h => by have := hmin j' hj'; lia
  have he : n + 1 - (n + 1 - j + 1) = j - 1 := by lia
  -- the norm bound: `v` levels of the rows up to `n + 2 - j`
  have h1 : v ≤ ((pl A z).filter (· ≤ n + 1 - j + 1)).card := by
    refine le_of_pow_mul_le hb ?_
    have h := card_le_of_mult (x := x) (y := y) hrow hAB (h := n + 1 - j + 1) (by lia)
      (t := z a₀) (w₀ := w β₀) ⟨a₀, mem_cl.2 ⟨ha₀, rfl⟩⟩ ⟨β₀, mem_cl.2 ⟨hβ₀, rfl⟩⟩
      (card_filter_x_le hrow hB0.ne' (by lia) _) (fun s => card_filter_x_le hcol hA0.ne' (by lia) _ s)
    rwa [he, hlow, Finset.card_empty, pow_zero, mul_one, hA,
      show n + 1 - (j - 1) = n + 1 - j + 1 by lia] at h
  by_contra hi
  have h2 : (pl A z).filter (· ≤ n + 1 - j + 1) = (pl A z).filter (· ≤ n + 1 - j) :=
    Finset.filter_congr fun i' hi' => ⟨fun h => by
      have : i' ≠ n + 1 - j + 1 := fun h' => hi (h' ▸ hi')
      lia, fun h => by lia⟩
  rw [h2] at h1
  -- a class of rows with a size prime to `p`, a class of columns with at most `v - 1` factors `p`
  obtain ⟨t, ht⟩ := exists_not_dvd_card_cl (z := z) (hA ▸ not_pow_succ_dvd (v := v) hc)
    (Nat.sub_le (n + 1) j)
  obtain ⟨w₀, hw₀⟩ := exists_not_dvd_card_cl (z := w) (hB ▸ not_pow_succ_dvd (v := v) hc) hjn
  have ht' : ¬ p ∣ (cl A z (n + 1 - j) t).card := fun h => ht (by
    rw [pow_succ]; exact mul_dvd_mul (pow_dvd_pow p h1) h)
  have hw' : ¬ p ^ v ∣ (cl B w j w₀).card := fun h => hw₀ (by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_pow_self p (Finset.card_ne_zero_of_mem
      (Finset.mem_filter.2 ⟨hj, le_rfl⟩))) h)
  have h3 := card_dvd_card_mul_card hrow hAB hA0.ne' (Nat.sub_le (n + 1) j) t w₀
  rw [Nat.sub_sub_self hjn, hA] at h3
  exact hw' (((hp.out.coprime_iff_not_dvd.2 ht').pow_left v).dvd_of_dvd_mul_left
    ((dvd_mul_right _ _).trans h3))

end Count

end Digits

end TilingCanons
