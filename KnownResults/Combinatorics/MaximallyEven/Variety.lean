module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

/-!
# Cardinality equals variety: how many step patterns a maximally even scale has

A *run of `n` steps* of a scale is the list of the `n` consecutive steps (sizes, in steps of the
note clock) going up from one note of the scale: the step pattern of `n + 1` consecutive notes.
In C major (`c = 12`, `d = 7`) the runs of 2 steps are `2 2`, `2 1` and `1 2`: three forms
for three notes, hence the name *cardinality equals variety*.

Sources:

* J. Clough and G. Myerson, *Variety and multiplicity in diatonic systems*, J. Music Theory 29
  (1985) 249–270, https://doi.org/10.2307/843615 (journal pages): cardinality equals variety for
  the usual diatonic scale, Thm 1, p. 260;
* E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210v1
  (2006), Thm 12, p. 10 (whose general proof refers to J. Clough and J. Douthett, *Maximally even
  sets*, J. Music Theory 35 (1991), Thm 1.10, p. 114): for a maximally even scale of `d` notes
  on a note clock of `c` notes, with `d' = d / gcd(c, d)`, the runs of `n` steps take
  `min(n + 1, d')` forms.

Here, with the scales of `Defs.lean` (`a : ℤ → ℤ`, going round the note clock in `d` steps):

* `stepRun a n i`: the run of `n` steps from note `i`;
* `IsMaximallyEven.ncard_range_stepRun`: in a maximally even scale, `0 < d`, any `c`, the runs
  of `n` steps take exactly `min(n + 1, d / gcd(c, d))` forms.

The proof is ours and stays in the integers. Dividing `c`, `d` and the mode index by
`gcd(c, d)` leaves the J-function unchanged (`jFun_eq_jFun_div_gcd`), so `c` and `d` may be
taken coprime. The run of the J-function from note `i` depends only on `r = (c i + m) mod d`
(`stepRun_jFun`): its partial sums are `⌊(c j + r) / d⌋`, `j ≤ n`, rising with `r`, and `r`
takes every value in `[0, d)`. They jump exactly when `r` crosses one of the values
`(-c j) mod d`, `0 ≤ j ≤ n` (the set `breaks`), so each run is the run of the largest of these
values below its `r` (`runOf_eq_runOf_maxBreak`), and two of these values give two different
runs (`runOf_injOn`). As `c` is prime to `d`, there are `min(n + 1, d)` of them.
-/

@[expose] public section

namespace MaximallyEven

/-- The run of `n` steps from note `i` of the scale: the sizes of the steps from note `i + j` to
note `i + j + 1`, for `j < n`. -/
def stepRun (a : ℤ → ℤ) (n : ℕ) (i : ℤ) : List ℤ :=
  List.ofFn fun j : Fin n => a (i + (j : ℕ) + 1) - a (i + (j : ℕ))

/-- Dividing the note clock, the scale size and the mode index by `gcd(c, d)` leaves the
J-function unchanged. -/
theorem jFun_eq_jFun_div_gcd {c d : ℤ} (hd : 0 < d) (m i : ℤ) :
    jFun c d m i =
      jFun (c / Int.gcd c d) (d / Int.gcd c d) (m / Int.gcd c d) i := by
  set g : ℤ := ((Int.gcd c d : ℕ) : ℤ) with hg
  have g0 : 0 < g := by
    rw [hg]; exact_mod_cast Int.gcd_pos_of_ne_zero_right c hd.ne'
  obtain ⟨c', hc'⟩ : g ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : g ∣ d := Int.gcd_dvd_right c d
  have ec : c / g = c' := by rw [hc', Int.mul_ediv_cancel_left _ g0.ne']
  have ed : d / g = d' := by rw [hd', Int.mul_ediv_cancel_left _ g0.ne']
  rw [ec, ed]
  unfold jFun
  rw [hc', hd', ← Int.ediv_ediv_of_nonneg g0.le,
    show g * c' * i + m = m + g * (c' * i) by ring, Int.add_mul_ediv_left _ _ g0.ne',
    add_comm]

section Coprime

variable {c d : ℤ}

/-- The partial sums of a run read at offset `r`: `⌊(c j + r) / d⌋`. -/
def partSum (c d r j : ℤ) : ℤ := (c * j + r) / d

/-- The run of `n` steps of offset `r`. -/
def runOf (c d : ℤ) (n : ℕ) (r : ℤ) : List ℤ :=
  List.ofFn fun j : Fin n => partSum c d r ((j : ℕ) + 1) - partSum c d r (j : ℕ)

/-- The run of a J-function from note `i` depends only on `(c i + m) mod d`. -/
theorem stepRun_jFun (hd : 0 < d) (m : ℤ) (n : ℕ) (i : ℤ) :
    stepRun (jFun c d m) n i = runOf c d n ((c * i + m) % d) := by
  unfold stepRun runOf
  congr 1
  funext j
  have key : ∀ k : ℤ, jFun c d m (i + k) = partSum c d ((c * i + m) % d) k + (c * i + m) / d := by
    intro k
    unfold jFun partSum
    rw [← Int.add_mul_ediv_left _ _ hd.ne']
    congr 1
    have := emod_add_mul_ediv' (c * i + m) d
    linear_combination -this
  rw [key, show i + ((j : ℕ) : ℤ) + 1 = i + (((j : ℕ) : ℤ) + 1) by ring, key]
  ring

/-- Equal partial sums up to `n` give equal runs. -/
theorem runOf_eq_of_partSum {n : ℕ} {r r' : ℤ}
    (h : ∀ j : ℕ, j ≤ n → partSum c d r j = partSum c d r' j) : runOf c d n r = runOf c d n r' := by
  unfold runOf
  congr 1
  funext j
  have h1 := h (j + 1) (by omega)
  have h0 := h j (by omega)
  push_cast at h1
  rw [h1, h0]

/-- Equal runs give equal partial sums up to `n`, when the offsets are in `[0, d)`. -/
theorem partSum_eq_of_runOf {n : ℕ} {r r' : ℤ} (hr : 0 ≤ r ∧ r < d)
    (hr' : 0 ≤ r' ∧ r' < d) (h : runOf c d n r = runOf c d n r') :
    ∀ j : ℕ, j ≤ n → partSum c d r j = partSum c d r' j := by
  unfold runOf at h
  have hf := List.ofFn_injective h
  intro j hj
  induction j with
  | zero =>
    unfold partSum
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [Int.ediv_eq_zero_of_lt hr.1 hr.2, Int.ediv_eq_zero_of_lt hr'.1 hr'.2]
  | succ k ih =>
    have e := congrFun hf ⟨k, by omega⟩
    simp only at e
    push_cast at e ⊢
    have := ih (by omega)
    linarith

/-- The offsets where a run of `n` steps changes: `(-c j) mod d`, `0 ≤ j ≤ n`. -/
def breaks (c d : ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.range (n + 1)).image fun j : ℕ => (-(c * j)) % d

theorem zero_mem_breaks (n : ℕ) : (0 : ℤ) ∈ breaks c d n :=
  Finset.mem_image.2 ⟨0, by simp, by simp⟩

theorem mem_breaks_bounds (hd : 0 < d) {n : ℕ} {b : ℤ} (hb : b ∈ breaks c d n) :
    0 ≤ b ∧ b < d := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩

/-- The largest break at or below `r`. -/
def maxBreak (c d : ℤ) (n : ℕ) (r : ℤ) (hr : 0 ≤ r) : ℤ :=
  ((breaks c d n).filter (· ≤ r)).max' ⟨0, Finset.mem_filter.2 ⟨zero_mem_breaks n, hr⟩⟩

theorem maxBreak_mem (n : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    maxBreak c d n r hr ∈ breaks c d n ∧ maxBreak c d n r hr ≤ r :=
  Finset.mem_filter.1 (Finset.max'_mem _ _)

theorem le_maxBreak (n : ℕ) {r b : ℤ} (hr : 0 ≤ r) (hb : b ∈ breaks c d n) (hbr : b ≤ r) :
    b ≤ maxBreak c d n r hr :=
  Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hb, hbr⟩)

/-- Between the largest break below `r` and `r`, no partial sum moves. -/
theorem runOf_eq_runOf_maxBreak (hd : 0 < d) (n : ℕ) {r : ℤ} (hr : 0 ≤ r ∧ r < d) :
    runOf c d n (maxBreak c d n r hr.1) = runOf c d n r := by
  obtain ⟨hbB, hbr⟩ := maxBreak_mem (c := c) (d := d) n hr.1
  set b := maxBreak c d n r hr.1
  have hb0 := (mem_breaks_bounds hd hbB).1
  apply runOf_eq_of_partSum
  intro j hj
  unfold partSum
  have hle : (c * j + b) / d ≤ (c * j + r) / d := Int.ediv_le_ediv hd (by linarith)
  by_contra hne
  have hlt : (c * j + b) / d < (c * j + r) / d := lt_of_le_of_ne hle hne
  set k := (c * j + r) / d
  have h1 : c * j + b < k * d := (Int.ediv_lt_iff_lt_mul hd).1 hlt
  have h2 : k * d ≤ c * j + r := (Int.le_ediv_iff_mul_le hd).1 le_rfl
  -- the break `k d - c j` lies in `(b, r]`
  have hmem : k * d - c * j ∈ breaks c d n := by
    refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    rw [show -(c * (j : ℤ)) = (k * d - c * j) + d * (-k) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by linarith)]
  have := le_maxBreak n hr.1 hmem (by linarith)
  linarith

/-- Two different breaks give two different runs. -/
theorem runOf_injOn (hd : 0 < d) (n : ℕ) :
    Set.InjOn (runOf c d n) (breaks c d n : Set ℤ) := by
  have key : ∀ b b', b ∈ breaks c d n → b' ∈ breaks c d n → b < b' →
      runOf c d n b ≠ runOf c d n b' := by
    intro b b' hb hb' hlt heq
    have hbd := mem_breaks_bounds hd hb
    have hbd' := mem_breaks_bounds hd hb'
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 hb'
    have hj := Finset.mem_range.1 hj
    have e := partSum_eq_of_runOf hbd hbd' heq j (by omega)
    unfold partSum at e
    -- `c j + b'` is a multiple of `d`
    have hdvd : d ∣ c * j + b' := by
      rw [← hj', Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl d),
        ← Int.add_emod, add_neg_cancel, Int.zero_emod]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Int.mul_ediv_cancel_left _ hd.ne'] at e
    have : c * j + b < q * d := by linarith
    have := (Int.ediv_lt_iff_lt_mul hd).2 this
    omega
  intro b hb b' hb' heq
  rcases lt_trichotomy b b' with h | h | h
  · exact absurd heq (key b b' hb hb' h)
  · exact h
  · exact absurd heq.symm (key b' b hb' hb h)

/-- When `c` is prime to `d`, there are `min(n + 1, d)` breaks. -/
theorem card_breaks (hd : 0 < d) (hcop : Int.gcd c d = 1) (n : ℕ) :
    ((breaks c d n).card : ℤ) = min ((n : ℤ) + 1) d := by
  have inj : ∀ N : ℕ, (N : ℤ) ≤ d → Set.InjOn (fun j : ℕ => (-(c * j)) % d) (Finset.range N) := by
    intro N hN j hj j' hj' e
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have h1 : d ∣ c * ((j' : ℤ) - j) := by
      have := Int.emod_emod_of_dvd (-(c * (j : ℤ))) (dvd_refl d)
      have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).1 e
      rw [Int.dvd_iff_emod_eq_zero, show c * ((j' : ℤ) - j) = -(c * j) - -(c * j') by ring]
      exact this
    have h2 : d ∣ (j' : ℤ) - j := by
      apply Int.dvd_of_dvd_mul_right_of_gcd_one h1
      rw [Int.gcd_comm]; exact hcop
    have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by omega)
    omega
  rcases le_or_gt ((n : ℤ) + 1) d with h | h
  · rw [min_eq_left h]
    unfold breaks
    rw [Finset.card_image_of_injOn (inj (n + 1) (by push_cast; exact h)), Finset.card_range]
    push_cast; ring
  · rw [min_eq_right h.le]
    obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = d := ⟨d.toNat, Int.toNat_of_nonneg hd.le⟩
    apply le_antisymm
    · -- every break is in `[0, d)`
      have hsub : breaks c d n ⊆ Finset.Ico 0 d := fun b hb =>
        Finset.mem_Ico.2 (mem_breaks_bounds hd hb)
      have := Finset.card_le_card hsub
      rw [Int.card_Ico, sub_zero] at this
      omega
    · -- the first `d` of them are distinct
      have hsub : (Finset.range D).image (fun j : ℕ => (-(c * j)) % d) ⊆ breaks c d n :=
        Finset.image_subset_image (Finset.range_subset_range.2 (by omega))
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (inj D hD.le), Finset.card_range] at this
      omega

/-- Coprime case: a J-function with `c` prime to `d` has `min(n + 1, d)` runs of `n` steps. -/
theorem ncard_range_stepRun_jFun_of_coprime (hd : 0 < d) (hcop : Int.gcd c d = 1) (m : ℤ)
    (n : ℕ) : ((Set.range (stepRun (jFun c d m) n)).ncard : ℤ) = min ((n : ℤ) + 1) d := by
  have hrange : Set.range (stepRun (jFun c d m) n) = ((breaks c d n).image (runOf c d n) : Set _) := by
    ext L
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      have hr : 0 ≤ (c * i + m) % d ∧ (c * i + m) % d < d :=
        ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
      exact ⟨_, (maxBreak_mem n hr.1).1, by rw [runOf_eq_runOf_maxBreak hd n hr, stepRun_jFun hd]⟩
    · rintro ⟨b, hb, rfl⟩
      -- Bézout: some note has offset `b`
      have hbz : (1 : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := by
        rw [← Int.gcd_eq_gcd_ab, hcop]; rfl
      refine ⟨Int.gcdA c d * (b - m), ?_⟩
      rw [stepRun_jFun hd]
      congr 1
      have hbd := mem_breaks_bounds hd hb
      rw [show c * (Int.gcdA c d * (b - m)) + m = b + d * (-(Int.gcdB c d * (b - m))) by
        linear_combination -(b - m) * hbz, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hbd.1 hbd.2]
  rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injOn (runOf_injOn hd n),
    card_breaks hd hcop n]

end Coprime

variable {c d : ℤ} {a : ℤ → ℤ}

/-- **Cardinality equals variety** (Clough and Myerson 1985, Thm 1, p. 260, for the diatonic
scale; Amiot, arXiv:math/0604210, Thm 12, in general): in a maximally even scale of `d` notes on a
note clock of `c` notes, the runs of `n` consecutive steps take exactly
`min(n + 1, d / gcd(c, d))` forms. -/
theorem IsMaximallyEven.ncard_range_stepRun (hme : IsMaximallyEven a) (hd : 0 < d)
    (hc : IsCyclic c d a) (n : ℕ) :
    ((Set.range (stepRun a n)).ncard : ℤ) = min ((n : ℤ) + 1) (d / Int.gcd c d) := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd hc).1 hme
  have ha : a = jFun (c / Int.gcd c d) (d / Int.gcd c d) (m / Int.gcd c d) := by
    funext i; rw [hm, jFun_eq_jFun_div_gcd hd]
  have g0 : 0 < Int.gcd c d := Int.gcd_pos_of_ne_zero_right c hd.ne'
  have hd' : 0 < d / Int.gcd c d := by
    have g0' : (0 : ℤ) < Int.gcd c d := by exact_mod_cast g0
    rw [Int.lt_ediv_iff_mul_lt g0' (Int.gcd_dvd_right c d), zero_mul]
    exact hd
  rw [ha]
  exact ncard_range_stepRun_jFun_of_coprime hd' (Int.gcd_div_gcd_div_gcd g0) _ n

/-- C major (`jFun 12 7 5`: the notes `0, 2, 4, 5, 7, 9, 11`) read from C: steps `2 2`. -/
example : stepRun (jFun 12 7 5) 2 0 = [2, 2] := by decide

/-- The runs of 2 steps of C major take three forms (`2 2`, `2 1`, `1 2`). -/
example : (Set.range (stepRun (jFun 12 7 5) 2)).ncard = 3 := by
  have := (isMaximallyEven_jFun (by norm_num : (0 : ℤ) < 7) 12 5).ncard_range_stepRun
    (by norm_num) (isCyclic_jFun (by norm_num) 12 5) 2
  norm_num at this
  exact_mod_cast this

end MaximallyEven
