module

public import KnownResults.Combinatorics.Additive.SidonBox
public import Mathlib.Data.Nat.ModEq

/-!
# Intervals of whole numbers inside a product of note clocks

In a product `(i : ι) → ZMod (n i)` of note clocks, an *interval of length `N` carried by a set `J`
of coordinates* is a map `f` from the natural numbers to the product, zero outside `J`, such that
`f a + f b = f c + f d` forces `a + b = c + d` for `a, b, c, d < N`. A Sidon set of whole numbers
below `N` then maps to a Sidon set of the product, in the sense of Babai and Sós.

* `SidonInterval.single`: one note clock of `m` notes carries an interval of length `⌈m / 2⌉`;
* `SidonInterval.pair`: two note clocks with coprime numbers of notes `m`, `m'` carry together an
  interval of length `⌈m m' / 2⌉`, as the note clock of `m m'` notes would (for `m = 3`, `m' = 5`:
  length 8, where the two separately give `2 * 3 = 6`);
* `SidonInterval.mul`: intervals carried by disjoint sets of coordinates multiply (mixed radix);
* `SidonInterval.prod`, `SidonInterval.prod_pair`: so do single clocks over a set of coordinates,
  and pairs along an injective map;
* `SidonInterval.exists_isBabaiSosSidon`: an interval of length `N` gives a Sidon set `X`, zero
  outside `J` and with no two elements of the same double, with `N ≤ 4 |X| ^ 2`;
* `SidonIntervalPow n p q J`: the coordinates in `J` carry an interval of length `N` with
  `(∏ i ∈ J, n i) ^ p ≤ N ^ q`, built from single clocks and pairs.

This is the box of `KnownResults/Combinatorics/Additive/SidonBox.lean`, cut into pieces that can
be merged, for theorem 2 of `notes/problems/green31-above-cube-root.md`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Corollary 5.4 p. 107 (the box in `(ℤ / m) ^ k`).
* `notes/problems/green31-above-cube-root.md`, "Tools" and case A of theorem 2 (the merging).
-/

@[expose] public section

open Finset

/-- `SidonInterval n J N`: the product of the note clocks `ZMod (n i)` holds an interval of whole
numbers of length `N` carried by the coordinates in `J`: a map `f`, zero outside `J`, with
`f a + f b = f c + f d → a + b = c + d` for `a, b, c, d < N`. -/
def SidonInterval {ι : Type*} (n : ι → ℕ) (J : Finset ι) (N : ℕ) : Prop :=
  ∃ f : ℕ → ((i : ι) → ZMod (n i)), (∀ x i, i ∉ J → f x i = 0) ∧
    ∀ a < N, ∀ b < N, ∀ c < N, ∀ d < N, f a + f b = f c + f d → a + b = c + d

namespace SidonInterval

variable {ι : Type*} {n : ι → ℕ}

/-- The empty set of coordinates carries an interval of length 1. -/
theorem empty : SidonInterval n (∅ : Finset ι) 1 :=
  ⟨fun _ => 0, fun _ _ _ => rfl, fun a ha b hb c hc d hd _ => by omega⟩

/-- A note clock of `m` notes carries an interval of length `⌈m / 2⌉`: two such numbers add up to
less than `m`. -/
theorem single [DecidableEq ι] (i : ι) : SidonInterval n {i} ((n i + 1) / 2) := by
  refine ⟨fun x => Pi.single i (x : ZMod (n i)), fun x j hj => ?_, fun a ha b hb c hc d hd h => ?_⟩
  · exact Pi.single_eq_of_ne (fun hji => hj (by rw [hji]; exact mem_singleton_self i)) _
  · have h1 := congrFun h i
    simp only [Pi.add_apply, Pi.single_eq_same] at h1
    rw [← Nat.cast_add, ← Nat.cast_add] at h1
    exact Nat.eq_of_natCast_zmod_eq (by omega) (by omega) h1

/-- Two note clocks with coprime numbers of notes `m`, `m'` carry together an interval of length
`⌈m m' / 2⌉`: the Chinese remainder theorem. -/
theorem pair [DecidableEq ι] {i i' : ι} (hne : i ≠ i') (hcop : (n i).Coprime (n i')) (hi : n i ≠ 0)
    (hi' : n i' ≠ 0) : SidonInterval n {i, i'} ((n i * n i' + 1) / 2) := by
  refine ⟨fun x => Pi.single i (x : ZMod (n i)) + Pi.single i' (x : ZMod (n i')),
    fun x j hj => ?_, fun a ha b hb c hc d hd h => ?_⟩
  · have hji : j ≠ i := fun hji => hj (by rw [hji]; exact mem_insert_self i _)
    have hji' : j ≠ i' := fun hji' =>
      hj (by rw [hji']; exact mem_insert_of_mem (mem_singleton_self i'))
    simp only [Pi.add_apply, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji', add_zero]
  · have hpos : 0 < n i * n i' := Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hi')
    have h1 := congrFun h i
    have h2 := congrFun h i'
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at h1
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, zero_add] at h2
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at h1 h2
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
    generalize n i * n i' = P at ha hb hc hd hpos h3
    exact h3.eq_of_lt_of_lt (by omega) (by omega)

/-- **Mixed radix.** Intervals carried by disjoint sets of coordinates multiply. -/
theorem mul [DecidableEq ι] {J J' : Finset ι} {N N' : ℕ} (hJ : Disjoint J J') (hN : 0 < N)
    (h : SidonInterval n J N) (h' : SidonInterval n J' N') :
    SidonInterval n (J ∪ J') (N * N') := by
  obtain ⟨f, hf0, hf⟩ := h
  obtain ⟨g, hg0, hg⟩ := h'
  refine ⟨fun x => f (x % N) + g (x / N), fun x i hi => ?_, fun a ha b hb c hc d hd h => ?_⟩
  · rw [mem_union, not_or] at hi
    simp only [Pi.add_apply, hf0 _ i hi.1, hg0 _ i hi.2, add_zero]
  · have hF : f (a % N) + f (b % N) = f (c % N) + f (d % N) := by
      funext i
      by_cases hi : i ∈ J
      · have hi' : i ∉ J' := disjoint_left.1 hJ hi
        have h1 := congrFun h i
        simp only [Pi.add_apply, hg0 _ i hi', add_zero] at h1
        simpa only [Pi.add_apply] using h1
      · simp only [Pi.add_apply, hf0 _ i hi]
    have hG : g (a / N) + g (b / N) = g (c / N) + g (d / N) := by
      funext i
      by_cases hi : i ∈ J
      · have hi' : i ∉ J' := disjoint_left.1 hJ hi
        simp only [Pi.add_apply, hg0 _ i hi']
      · have h1 := congrFun h i
        simp only [Pi.add_apply, hf0 _ i hi, zero_add] at h1
        simpa only [Pi.add_apply] using h1
    have hr := hf _ (Nat.mod_lt a hN) _ (Nat.mod_lt b hN) _ (Nat.mod_lt c hN) _
      (Nat.mod_lt d hN) hF
    have hq := hg _ (Nat.div_lt_of_lt_mul ha) _ (Nat.div_lt_of_lt_mul hb) _
      (Nat.div_lt_of_lt_mul hc) _ (Nat.div_lt_of_lt_mul hd) hG
    have hq' : N * (a / N) + N * (b / N) = N * (c / N) + N * (d / N) := by
      rw [← Nat.mul_add, ← Nat.mul_add, hq]
    have ea := Nat.div_add_mod a N
    have eb := Nat.div_add_mod b N
    have ec := Nat.div_add_mod c N
    have ed := Nat.div_add_mod d N
    omega

/-- The note clocks of a set `J` of coordinates carry an interval of length the product of the
`⌈n i / 2⌉`. -/
theorem prod [DecidableEq ι] (J : Finset ι) (hJ : ∀ i ∈ J, n i ≠ 0) :
    SidonInterval n J (∏ i ∈ J, (n i + 1) / 2) := by
  induction J using Finset.induction_on with
  | empty => simpa using (SidonInterval.empty : SidonInterval n (∅ : Finset ι) 1)
  | insert i J hi ih =>
    have hni : n i ≠ 0 := hJ i (mem_insert_self i J)
    rw [prod_insert hi, insert_eq]
    exact SidonInterval.mul (disjoint_singleton_left.2 hi) (by omega) (SidonInterval.single i)
      (ih fun j hj => hJ j (mem_insert_of_mem hj))

private theorem insert_union_image [DecidableEq ι] (i : ι) (A : Finset ι) (φ : ι → ι) :
    insert i A ∪ (insert i A).image φ = {i, φ i} ∪ (A ∪ A.image φ) := by
  ext j
  simp only [image_insert, mem_union, mem_insert, mem_singleton]
  tauto

private theorem disjoint_pair_union_image [DecidableEq ι] {i : ι} {A : Finset ι} {φ : ι → ι}
    (hi : i ∉ A) (hinj : Set.InjOn φ (insert i A : Finset ι))
    (hφ : ∀ k ∈ insert i A, φ k ∉ insert i A) :
    Disjoint ({i, φ i} : Finset ι) (A ∪ A.image φ) := by
  have hiA : i ∈ insert i A := mem_insert_self i A
  rw [disjoint_left]
  intro j hj hj'
  rw [mem_insert, mem_singleton] at hj
  rw [mem_union, mem_image] at hj'
  rcases hj with rfl | rfl
  · rcases hj' with h | ⟨k, hk, hkj⟩
    · exact hi h
    · exact hφ k (mem_insert_of_mem hk) (by rw [hkj]; exact mem_insert_self _ A)
  · rcases hj' with h | ⟨k, hk, hkj⟩
    · exact hφ i hiA (mem_insert_of_mem h)
    · have hki : k = i := hinj (mem_insert_of_mem hk) hiA hkj
      exact hi (hki ▸ hk)

/-- Pairs of coprime note clocks, along a map `φ` injective on `A` with values outside `A`, carry
an interval of length the product of the `⌈n i * n (φ i) / 2⌉`. -/
theorem prod_pair [DecidableEq ι] (A : Finset ι) (φ : ι → ι) (hinj : Set.InjOn φ A)
    (hφ : ∀ i ∈ A, φ i ∉ A)
    (hcop : ∀ i ∈ A, (n i).Coprime (n (φ i))) (h0 : ∀ i ∈ A, n i ≠ 0)
    (h0' : ∀ i ∈ A, n (φ i) ≠ 0) :
    SidonInterval n (A ∪ A.image φ) (∏ i ∈ A, (n i * n (φ i) + 1) / 2) := by
  induction A using Finset.induction_on with
  | empty => simpa using (SidonInterval.empty : SidonInterval n (∅ : Finset ι) 1)
  | insert i A hi ih =>
    have hiA : i ∈ insert i A := mem_insert_self i A
    have hne : i ≠ φ i := fun h => hφ i hiA (by rw [← h]; exact hiA)
    have hpos : 0 < n i * n (φ i) :=
      Nat.mul_pos (Nat.pos_of_ne_zero (h0 i hiA)) (Nat.pos_of_ne_zero (h0' i hiA))
    rw [prod_insert hi, insert_union_image]
    exact SidonInterval.mul (disjoint_pair_union_image hi hinj hφ) (by omega)
      (SidonInterval.pair hne (hcop i hiA) (h0 i hiA) (h0' i hiA))
      (ih (hinj.mono (coe_subset.2 (subset_insert i A)))
        (fun k hk h => hφ k (mem_insert_of_mem hk) (mem_insert_of_mem h))
        (fun k hk => hcop k (mem_insert_of_mem hk)) (fun k hk => h0 k (mem_insert_of_mem hk))
        (fun k hk => h0' k (mem_insert_of_mem hk)))

/-- **From an interval to a Sidon set.** An interval of length `N ≥ 1` carried by `J` gives a
Sidon set `X` of the product, in the sense of Babai and Sós, zero outside `J`, with no two
elements of the same double, and with `N ≤ 4 |X| ^ 2`. -/
theorem exists_isBabaiSosSidon [DecidableEq ((i : ι) → ZMod (n i))] {J : Finset ι} {N : ℕ}
    (h : SidonInterval n J N) (hN : 1 ≤ N) :
    ∃ X : Finset ((i : ι) → ZMod (n i)), X.IsBabaiSosSidon ∧ (∀ x ∈ X, ∀ i, i ∉ J → x i = 0) ∧
      (∀ x ∈ X, ∀ y ∈ X, x + x = y + y → x = y) ∧ N ≤ 4 * #X ^ 2 := by
  obtain ⟨f, hf0, hf⟩ := h
  obtain ⟨A, hA, hAsub, hAcard⟩ := Nat.exists_isSidon_subset_range N hN
  have hlt : ∀ a ∈ A, a < N := fun a ha => mem_range.1 (hAsub ha)
  have hinj : Set.InjOn f A := fun a ha b hb hab => by
    have := hf a (hlt a ha) a (hlt a ha) b (hlt b hb) b (hlt b hb) (by rw [hab])
    omega
  refine ⟨A.image f, hA.isBabaiSosSidon.image fun a ha b hb c hc d hd hsum =>
    hf a (hlt a ha) b (hlt b hb) c (hlt c hc) d (hlt d hd) hsum, ?_, ?_, ?_⟩
  · intro x hx i hi
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact hf0 a i hi
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    have := hf a (hlt a ha) a (hlt a ha) b (hlt b hb) b (hlt b hb) hxy
    rw [show a = b by omega]
  · rw [card_image_of_injOn hinj]
    exact hAcard

end SidonInterval

/-- `SidonIntervalPow n p q J`: the coordinates in `J` carry an interval of some length `N ≥ 1`
with `(∏ i ∈ J, n i) ^ p ≤ N ^ q`: the interval keeps the power `p / q` of the order of these
coordinates. -/
def SidonIntervalPow {ι : Type*} (n : ι → ℕ) (p q : ℕ) (J : Finset ι) : Prop :=
  ∃ N, 1 ≤ N ∧ SidonInterval n J N ∧ (∏ i ∈ J, n i) ^ p ≤ N ^ q

namespace SidonIntervalPow

variable {ι : Type*} [DecidableEq ι] {n : ι → ℕ} {p q : ℕ}

/-- One note clock, when `⌈m / 2⌉ ^ q ≥ m ^ p` for its number of notes `m`. -/
theorem single (i : ι) (hi : n i ≠ 0) (h : n i ^ p ≤ ((n i + 1) / 2) ^ q) :
    SidonIntervalPow n p q {i} :=
  ⟨(n i + 1) / 2, by omega, SidonInterval.single i, by rw [prod_singleton]; exact h⟩

/-- Two coprime note clocks, when `⌈m m' / 2⌉ ^ q ≥ (m m') ^ p`. -/
theorem pair {i i' : ι} (hne : i ≠ i') (hcop : (n i).Coprime (n i')) (hi : n i ≠ 0)
    (hi' : n i' ≠ 0) (h : (n i * n i') ^ p ≤ ((n i * n i' + 1) / 2) ^ q) :
    SidonIntervalPow n p q {i, i'} := by
  have hpos : 0 < n i * n i' := Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hi')
  exact ⟨(n i * n i' + 1) / 2, by omega, SidonInterval.pair hne hcop hi hi', by
    rw [Finset.prod_pair hne]; exact h⟩

/-- Disjoint sets of coordinates. -/
theorem union {J J' : Finset ι} (hd : Disjoint J J') (h : SidonIntervalPow n p q J)
    (h' : SidonIntervalPow n p q J') : SidonIntervalPow n p q (J ∪ J') := by
  obtain ⟨N, hN, hint, hle⟩ := h
  obtain ⟨N', hN', hint', hle'⟩ := h'
  refine ⟨N * N', Nat.mul_pos hN hN', SidonInterval.mul hd hN hint hint', ?_⟩
  rw [prod_union hd, mul_pow, mul_pow]
  exact Nat.mul_le_mul hle hle'

/-- A set of note clocks taken one by one. -/
theorem of_forall (J : Finset ι) (h : ∀ i ∈ J, n i ≠ 0 ∧ n i ^ p ≤ ((n i + 1) / 2) ^ q) :
    SidonIntervalPow n p q J := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, le_refl 1, SidonInterval.empty, by simp⟩
  | insert i J hi ih =>
    rw [insert_eq]
    exact SidonIntervalPow.union (disjoint_singleton_left.2 hi)
      (SidonIntervalPow.single i (h i (mem_insert_self i J)).1 (h i (mem_insert_self i J)).2)
      (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Pairs of coprime note clocks along a map `φ` injective on `A` with values outside `A`. -/
theorem of_pairs (A : Finset ι) (φ : ι → ι) (hinj : Set.InjOn φ A) (hφ : ∀ i ∈ A, φ i ∉ A)
    (h : ∀ i ∈ A, (n i).Coprime (n (φ i)) ∧ n i ≠ 0 ∧ n (φ i) ≠ 0 ∧
      (n i * n (φ i)) ^ p ≤ ((n i * n (φ i) + 1) / 2) ^ q) :
    SidonIntervalPow n p q (A ∪ A.image φ) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [image_empty, union_empty]
    exact ⟨1, le_refl 1, SidonInterval.empty, by simp⟩
  | insert i A hi ih =>
    have hiA : i ∈ insert i A := mem_insert_self i A
    have hne : i ≠ φ i := fun h' => hφ i hiA (by rw [← h']; exact hiA)
    obtain ⟨hcop, h0, h0', hle⟩ := h i hiA
    rw [SidonInterval.insert_union_image]
    exact SidonIntervalPow.union (SidonInterval.disjoint_pair_union_image hi hinj hφ)
      (SidonIntervalPow.pair hne hcop h0 h0' hle)
      (ih (hinj.mono (coe_subset.2 (subset_insert i A)))
        (fun k hk h' => hφ k (mem_insert_of_mem hk) (mem_insert_of_mem h'))
        (fun k hk => h k (mem_insert_of_mem hk)))

end SidonIntervalPow
