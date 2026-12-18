module

public import KnownResults.Combinatorics.MaximallyEven.Complement

/-!
# How many maximally even scales of `c - d` notes contain a given one of `d` notes

E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210 (2006),
Prop. 2, p. 7 (counterpart: E. Amiot, *David Lewin and maximally even sets*, J. Math. Music 1(3)
(2007) 157–172, doi:10.1080/17459730701654990, Thm 5.2, p. 171): when `gcd(c, d) = 1` and `2 d ≤ c`,
a maximally even set of `d` pitch classes on a note clock of `c` notes lies in exactly `c - 2 d + 1`
maximally even sets of `c - d` pitch classes.

Here (`ncard_maximallyEven_superset`), for every `gcd`: with `g = gcd(c, d)`, `1 ≤ d` and
`2 d ≤ c`, the sets of notes of the maximally even scales of `c - d` notes that contain the notes
of a given maximally even scale `a` of `d` notes are `(c - 2 d) / g + 1` in number. Scales and
sets of notes as in `CountSets.lean` (`Set.range` of a scale read upward without end).

The proof is ours. Write `c' = c / g`, `d' = d / g`, coprime.

* By `Complement.lean`, a set of `c - d` notes is maximally even exactly when the notes it leaves
  out are those of a maximally even scale of `d` notes; by `Count.lean`, these are the
  transpositions `a + u`, `0 ≤ u < c'`, pairwise different. The supersets of `a` are the
  complements of the transpositions `a + u` that share no note with `a`.
* `a` goes up `c'` notes every `d'` steps (`IsMaximallyEven.add_period`), so it is the J-function
  of `(c', d')` for some mode index (`isMaximallyEven_iff_exists_jFun`). Then `a + u` shares a note
  with `a` exactly when a multiple of `c'` lies strictly within `d'` of `d' u`
  (`exists_jFun_add_eq_iff`; the remainders of `c' i + m` mod `d'` take every value as `d'` and
  `c'` are coprime), that is when the remainder of `d' u` mod `c'` is not in `[d', c' - d']`.
* Multiplication by `d'` permutes the remainders mod `c'`, so `c' - 2 d' + 1` values of `u` are
  left, and `c' - 2 d' = (c - 2 d) / g`.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ}

/-- The floor bounds of a J-function. -/
theorem jFun_bounds (hd : 0 < d) (c m i : ℤ) :
    d * jFun c d m i ≤ c * i + m ∧ c * i + m < d * jFun c d m i + d := by
  unfold jFun
  have e := emod_add_mul_ediv' (c * i + m) d
  have r0 := Int.emod_nonneg (c * i + m) hd.ne'
  have r1 := Int.emod_lt_of_pos (c * i + m) hd
  constructor <;> linarith

/-- When `c` and `d` are coprime, some note of a J-function sits exactly at its even place. -/
theorem exists_mul_jFun_eq (hd : 0 < d) (hcop : IsCoprime c d) (m : ℤ) :
    ∃ i, d * jFun c d m i = c * i + m := by
  obtain ⟨A, B, hAB⟩ := hcop
  refine ⟨-(m * A), ?_⟩
  unfold jFun
  rw [show c * -(m * A) + m = d * (m * B) by linear_combination (-m) * hAB,
    Int.mul_ediv_cancel_left _ hd.ne']

/-- When `c` and `d` are coprime, a J-function transposed by `u` shares a note with itself exactly
when a multiple of `c` lies strictly within `d` of `d u`. -/
theorem exists_jFun_add_eq_iff (hd : 0 < d) (hcop : IsCoprime c d) (m u : ℤ) :
    (∃ i j, jFun c d m i + u = jFun c d m j) ↔ ∃ K, d * u - d < c * K ∧ c * K < d * u + d := by
  constructor
  · rintro ⟨i, j, h⟩
    obtain ⟨p1, p2⟩ := jFun_bounds hd c m i
    obtain ⟨q1, q2⟩ := jFun_bounds hd c m j
    have e : d * jFun c d m j = d * jFun c d m i + d * u := by rw [← h]; ring
    refine ⟨j - i, ?_, ?_⟩ <;> rw [mul_sub] <;> linarith
  · rintro ⟨K, h1, h2⟩
    obtain ⟨i, hi⟩ := exists_mul_jFun_eq hd hcop m
    rcases le_or_gt (d * u) (c * K) with h | h
    · refine ⟨i, i + K, ?_⟩
      symm
      show (c * (i + K) + m) / d = _
      apply ediv_eq_of_le_of_lt hd <;> rw [mul_add, mul_add] <;> linarith
    · refine ⟨i - K, i, ?_⟩
      rw [← eq_sub_iff_add_eq]
      show (c * (i - K) + m) / d = _
      apply ediv_eq_of_le_of_lt hd <;> rw [mul_sub, mul_sub] <;> linarith

/-- A multiple of `c` lies strictly within `e` of `x` exactly when the remainder of `x` mod `c`
is below `e` or above `c - e`. -/
theorem exists_mul_near_iff (hc : 0 < c) (x e : ℤ) :
    (∃ K, x - e < c * K ∧ c * K < x + e) ↔ x % c < e ∨ c - e < x % c := by
  have ex := emod_add_mul_ediv' x c
  have r0 := Int.emod_nonneg x hc.ne'
  have r1 := Int.emod_lt_of_pos x hc
  constructor
  · rintro ⟨K, h1, h2⟩
    by_contra hn
    push Not at hn
    rcases le_or_gt K (x / c) with hK | hK
    · have := mul_le_mul_of_nonneg_left hK hc.le
      linarith
    · have := mul_le_mul_of_nonneg_left (show x / c + 1 ≤ K by omega) hc.le
      linarith
  · rintro (h | h)
    · exact ⟨x / c, by linarith, by linarith⟩
    · exact ⟨x / c + 1, by rw [mul_add]; linarith, by rw [mul_add]; linarith⟩

/-- Multiplying by an inverse mod `c` undoes multiplying by `y`. -/
theorem mul_emod_mul_emod_of_add_eq_one {A x y : ℤ} (h : A * c + x * y = 1) (u : ℤ) :
    x * (y * u % c) % c = u % c := by
  have e := emod_add_mul_ediv' (y * u) c
  rw [show x * (y * u % c) = u + c * (-(A * u) - x * (y * u / c)) by
    linear_combination x * e + u * h, Int.add_mul_emod_self_left]

/-- In a coprime maximally even scale, the transposition by `u` shares no note with the scale
exactly when the remainder of `d u` mod `c` lies in `[d, c - d]`. -/
theorem jFun_disjoint_iff (hd : 0 < d) (hc : 0 < c) (hcop : IsCoprime c d) (m u : ℤ) :
    Set.range (jFun c d m) ⊆ (Set.range (fun i => jFun c d m i + u))ᶜ ↔
      d ≤ d * u % c ∧ d * u % c ≤ c - d := by
  have key : Set.range (jFun c d m) ⊆ (Set.range (fun i => jFun c d m i + u))ᶜ ↔
      ¬∃ i j, jFun c d m i + u = jFun c d m j := by
    constructor
    · rintro h ⟨i, j, hij⟩
      exact h (Set.mem_range_self j) ⟨i, hij⟩
    · rintro h _ ⟨j, rfl⟩ ⟨i, hij⟩
      exact h ⟨i, j, hij⟩
  rw [key, exists_jFun_add_eq_iff hd hcop, exists_mul_near_iff hc]
  omega

variable {a : ℤ → ℤ}

/-- **Amiot, Prop. 2**, for every `gcd`: with `g = gcd(c, d)`, `1 ≤ d` and `2 d ≤ c`, the
maximally even sets of `c - d` notes containing the notes of a maximally even scale of `d` notes
on a note clock of `c` notes are `(c - 2 d) / g + 1` in number. -/
theorem ncard_maximallyEven_superset (hd : 1 ≤ d) (hdc : 2 * d ≤ c) (hc : IsCyclic c d a)
    (hme : IsMaximallyEven a) :
    {S : Set ℤ | ∃ b : ℤ → ℤ, IsCyclic c (c - d) b ∧ IsMaximallyEven b ∧ Set.range b = S ∧
      Set.range a ⊆ S}.ncard = ((c - 2 * d) / Int.gcd c d + 1).toNat := by
  classical
  have hd0 : 0 < d := by omega
  have hc0 : 0 < c := by omega
  obtain ⟨hg0, hcg, hdg, hcop⟩ := gcd_facts (c := c) hd0
  set c' := c / (Int.gcd c d : ℤ) with hc'
  set d' := d / (Int.gcd c d : ℤ) with hd'
  have hd'0 : 0 < d' := by nlinarith
  have hc'd' : 2 * d' ≤ c' := by nlinarith
  have hc'0 : 0 < c' := by omega
  -- `a` is the J-function of `(c', d')` for some mode index
  have hA : IsCyclic c' d' a := fun i => by
    simpa using hme.add_period hd0 hc i 1
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd'0 hA).1 hme
  have hae : a = jFun c' d' m := funext hm
  have hs := hme.strictMono hd0 (by omega) hc
  -- the condition on `u`
  have hdisj : ∀ u, Set.range a ⊆ (Set.range (fun i => a i + u))ᶜ ↔
      d' ≤ d' * u % c' ∧ d' * u % c' ≤ c' - d' := fun u => by
    rw [hae]; exact jFun_disjoint_iff hd'0 hc'0 hcop m u
  have hset : {S : Set ℤ | ∃ b : ℤ → ℤ, IsCyclic c (c - d) b ∧ IsMaximallyEven b ∧
      Set.range b = S ∧ Set.range a ⊆ S} =
      ↑(((Finset.Ico 0 c').filter (fun u => d' ≤ d' * u % c' ∧ d' * u % c' ≤ c' - d')).image
        (fun u => (Set.range (fun i => a i + u))ᶜ)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_Ico,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hbc, hbm, rfl, hsub⟩
      obtain ⟨a', ha'c, ha'm, -, ha'r⟩ := hbm.exists_compl (by omega) (by omega) hbc
      rw [sub_sub_cancel] at ha'c
      obtain ⟨u, hu0, hu1, t, ht⟩ := hme.exists_transpose_lt ha'm hc0 hd0 hc ha'c
      have hr : Set.range a' = Set.range (fun i => a i + u) := by
        rw [show a' = fun i => a (i + t) + u from funext ht]
        exact range_comp_add (fun i => a i + u) t
      have hb : Set.range b = (Set.range (fun i => a i + u))ᶜ := by
        rw [← hr, ha'r, compl_compl]
      refine ⟨u, ⟨⟨hu0, hu1⟩, (hdisj u).1 (hb ▸ hsub)⟩, hb.symm⟩
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      obtain ⟨b, hbc, hbm, -, hbr⟩ :=
        (hme.add_const u).exists_compl hd0 (by omega) (hc.add_const u)
      exact ⟨b, hbc, hbm, hbr, (hdisj u).2 hu⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · obtain ⟨A, B, hAB⟩ := hcop
    have hAB' : A * c' + d' * B = 1 := by linear_combination hAB
    rw [Finset.card_nbij' (fun u => d' * u % c') (fun v => B * v % c')
      (t := Finset.Icc d' (c' - d')), Int.card_Icc]
    · have e : (c - 2 * d) / (Int.gcd c d : ℤ) = c' - 2 * d' := by
        rw [show c - 2 * d = (c' - 2 * d') * (Int.gcd c d : ℤ) by
          linear_combination (-1 : ℤ) * hcg + 2 * hdg]
        exact Int.mul_ediv_cancel _ hg0.ne'
      rw [e]
      congr 1
      ring
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact hu.2
    · intro v hv
      simp only [Finset.coe_Icc, Set.mem_Icc] at hv
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
      refine ⟨⟨Int.emod_nonneg _ hc'0.ne', Int.emod_lt_of_pos _ hc'0⟩, ?_⟩
      rw [mul_emod_mul_emod_of_add_eq_one hAB', Int.emod_eq_of_lt (a := v) (by omega) (by omega)]
      exact hv
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hu
      simp only
      rw [mul_emod_mul_emod_of_add_eq_one hAB, Int.emod_eq_of_lt hu.1.1 hu.1.2]
    · intro v hv
      simp only [Finset.coe_Icc, Set.mem_Icc] at hv
      simp only
      rw [mul_emod_mul_emod_of_add_eq_one hAB', Int.emod_eq_of_lt (a := v) (by omega) (by omega)]
  · intro u hu v hv huv
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hu hv
    have hsu : StrictMono (fun i => a i + u) := fun i j hij => by simpa using hs hij
    have hsv : StrictMono (fun i => a i + v) := fun i j hij => by simpa using hs hij
    obtain ⟨t, ht⟩ := (range_eq_range_iff_exists_add hsv hsu).1 (compl_inj_iff.1 huv)
    exact hme.eq_of_transpose hd0 hc hu.1.1 hu.1.2 hv.1.1 hv.1.2 ⟨t, fun i => ht i⟩

end MaximallyEven
