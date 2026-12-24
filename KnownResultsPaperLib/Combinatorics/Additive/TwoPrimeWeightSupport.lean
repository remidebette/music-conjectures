module

public import KnownResultsPaperLib.Combinatorics.Additive.TwoPrimeWeightReduction

/-!
# Where the transform of a weight can be positive

Let `S` have a weight on a cycle of `p ^ K * q ^ H` pulses, with `Φ_p` dividing the mask of `S`, and
let the transform be positive at some point that `p` does not divide. Then there is a last missing
level `T` for `q` such that `Φ_{p q^T}` divides the mask, and the transform is positive at the
points off `p` that `q` divides exactly `t - 1` times, for every missing `t ≤ T`
(`exists_last_level`).

When `Φ_q` divides the mask too, and the same holds with `p` and `q` exchanged, every class modulo
`p q` contains a point of `S` (`cnt_one_one_pos`).

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, Theorem 5.1 pp. 13-14 and Lemma 5.3 p. 15.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

theorem cnt_swap (i j x y : ℕ) : cnt q p (swap S) j i y x = cnt p q S i j x y := by
  have h : (cnt q p (swap S) j i y x : ℝ) = cnt p q S i j x y := by
    rw [cnt_cast, cnt_cast, sum_swap]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  exact_mod_cast h

/-- The transform off the multiples of `p`, as a transform in one variable. -/
theorem tr_zero_left (hK : 1 ≤ K) (b : ℕ) :
    tr p q K H f 0 b = tr1 q H (fun j => f 0 j - f 1 j) b := by
  rw [tr1_sub, tr, tr1_of_lt hK]
  simp

theorem row_nonneg (h : IsWeight p q K H S f) (hK : 1 ≤ K) :
    ∀ b ≤ H, 0 ≤ tr1 q H (fun j => f 0 j - f 1 j) b := fun b hb => by
  rw [← tr_zero_left (p := p) hK]
  exact h.tr_nonneg 0 (Nat.zero_le K) b hb

/-- A missing level transports positivity down. -/
theorem row_pos (hq : 1 < q) (h : IsWeight p q K H S f) (hK : 1 ≤ K) {t d : ℕ} (ht : t < d)
    (hd : d ≤ H) (h0 : f 0 (t + 1) = 0) (hpos : 0 < tr p q K H f 0 d) :
    0 < tr p q K H f 0 t := by
  have hn := row_nonneg h hK
  rw [tr_zero_left hK] at hpos ⊢
  have h1 := avg_pos_of_pos hq hn ht.le hd hpos
  rw [tr1_of_lt (by lia)]
  have h2 := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) t) (h.nonneg 1 (t + 1))
  rw [h0]
  linarith

section Concentration

/-- Where the transform is positive, two points in two classes modulo `p` agree further. -/
theorem modEq_succ_of_pos (h : IsWeight p q K H S f) (hK : 1 ≤ K) {d : ℕ} (hd : d < H)
    (hpos : 0 < tr p q K H f 0 d) {s s' : ℕ × ℕ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hp : ¬ s.1 ≡ s'.1 [MOD p]) (hq : s.2 ≡ s'.2 [MOD q ^ d]) : s.2 ≡ s'.2 [MOD q ^ (d + 1)] := by
  by_contra hcon
  have h1 := h.tr_eq_zero hs hs' fun he => hp (he ▸ rfl)
  rw [agree_eq (a := 0) hK (by simp [Nat.modEq_one]) (by simpa using hp), agree_eq hd hq hcon] at h1
  exact hpos.ne' h1

/-- The points of `S` in the class of `y` modulo `q ^ d` lie in one class modulo `p`. -/
def Single (p q : ℕ) (S : Finset (ℕ × ℕ)) (d y : ℕ) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, y ≡ s.2 [MOD q ^ d] → y ≡ s'.2 [MOD q ^ d] → s.1 ≡ s'.1 [MOD p]

/-- Otherwise, where the transform is positive, they lie in one class modulo `q ^ (d + 1)`. -/
theorem exists_class_of_pos (h : IsWeight p q K H S f) (hK : 1 ≤ K) {d y : ℕ} (hd : d < H)
    (hpos : 0 < tr p q K H f 0 d) (hy : ¬ Single p q S d y) :
    ∃ y', y ≡ y' [MOD q ^ d] ∧ ∀ s ∈ S, y ≡ s.2 [MOD q ^ d] → y' ≡ s.2 [MOD q ^ (d + 1)] := by
  unfold Single at hy
  push Not at hy
  obtain ⟨s, hs, s', hs', h1, h2, h3⟩ := hy
  have h4 := modEq_succ_of_pos h hK hd hpos hs hs' h3 (h1.symm.trans h2)
  refine ⟨s.2, h1, fun u hu hyu => ?_⟩
  by_cases h5 : s.1 ≡ u.1 [MOD p]
  · refine h4.trans (modEq_succ_of_pos h hK hd hpos hs' hu (fun h6 => h3 (h5.trans h6.symm))
      (h2.symm.trans hyu))
  · exact modEq_succ_of_pos h hK hd hpos hs hu h5 (h1.symm.trans hyu)

/-- If a class modulo `q ^ d` has points in one class modulo `q ^ (d + 1)` only, another
is empty. -/
theorem exists_empty_class (hq : 1 < q) {d y y' : ℕ} (hy : y ≡ y' [MOD q ^ d])
    (h : ∀ s ∈ S, y ≡ s.2 [MOD q ^ d] → y' ≡ s.2 [MOD q ^ (d + 1)]) :
    ∃ z, y ≡ z [MOD q ^ d] ∧ ∀ s ∈ S, ¬ z ≡ s.2 [MOD q ^ (d + 1)] := by
  have hlow : y' + q ^ d ≡ y' [MOD q ^ d] := by simp [Nat.ModEq]
  refine ⟨y' + q ^ d, hy.trans hlow.symm, fun s hs h1 => ?_⟩
  have h2 := h s hs (hy.trans (hlow.symm.trans (h1.of_dvd (pow_dvd_pow q (Nat.le_succ d)))))
  have h3 : q ^ (d + 1) ∣ q ^ d := by
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right y' (q ^ d))).1 (h2.trans h1.symm)
  exact absurd ((Nat.pow_dvd_pow_iff_le_right hq).1 h3) (by lia)

theorem cnt_eq_of_class {i d x y y' : ℕ} (hy : y ≡ y' [MOD q ^ d])
    (h : ∀ s ∈ S, y ≡ s.2 [MOD q ^ d] → y' ≡ s.2 [MOD q ^ (d + 1)]) :
    cnt p q S i d x y = cnt p q S i (d + 1) x y' := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun s hs => and_congr_right fun _ => ⟨h s hs, fun h1 => ?_⟩
  exact hy.trans (h1.of_dvd (pow_dvd_pow q (Nat.le_succ d)))

theorem cnt_eq_zero {i d x y : ℕ} (h : ∀ s ∈ S, ¬ y ≡ s.2 [MOD q ^ d]) :
    cnt p q S i d x y = 0 := by
  by_contra h1
  obtain ⟨s, hs, -, h2⟩ := cnt_pos_iff.1 (Nat.pos_of_ne_zero h1)
  exact h s hs h2

theorem cnt_of_single {d y : ℕ} (h : Single p q S d y) (x : ℕ) :
    cnt p q S 1 d x y = 0 ∨ cnt p q S 1 d x y = cnt p q S 0 d x y := by
  rcases Nat.eq_zero_or_pos (cnt p q S 1 d x y) with h0 | h0
  · exact Or.inl h0
  · right
    obtain ⟨s, hs, h1, h2⟩ := cnt_pos_iff.1 h0
    rw [pow_one] at h1
    unfold cnt
    congr 1
    refine Finset.filter_congr fun u hu => and_congr_left fun h3 => ?_
    simp only [pow_one, pow_zero, Nat.modEq_one, iff_true]
    exact h1.trans (h s hs u hu h2 h3)

end Concentration

/-! ### Refining the classes modulo the powers of `q` -/

section Refine

/-- The number of levels for `q` up to `d`. -/
noncomputable def numR (p q H : ℕ) (S : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  ((levR p q H S).filter (· ≤ d)).card

/-- A class modulo `q ^ d` reached by equal splittings at the levels only. -/
def Full (p q H : ℕ) (S : Finset (ℕ × ℕ)) (d y : ℕ) : Prop :=
  q ^ numR p q H S d * cnt p q S 0 d 0 y = S.card

theorem numR_mono {d d' : ℕ} (h : d ≤ d') : numR p q H S d ≤ numR p q H S d' :=
  Finset.card_le_card fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans h⟩

theorem numR_zero : numR p q H S 0 = 0 := by
  rw [numR, Finset.card_eq_zero]
  exact Finset.filter_false_of_mem fun j hj => by
    have := (mem_levR.1 hj).1
    lia

theorem numR_succ_of_mem {d : ℕ} (h : d + 1 ∈ levR p q H S) :
    numR p q H S (d + 1) = numR p q H S d + 1 := by
  have h1 : (levR p q H S).filter (· ≤ d + 1) =
      insert (d + 1) ((levR p q H S).filter (· ≤ d)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h2, h3⟩
      rcases h3.eq_or_lt with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨h2, by lia⟩
    · rintro (rfl | ⟨h2, h3⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨h2, by lia⟩
  rw [numR, h1, Finset.card_insert_of_notMem (by simp), numR]

theorem numR_succ_of_notMem {d : ℕ} (h : d + 1 ∉ levR p q H S) :
    numR p q H S (d + 1) = numR p q H S d := by
  unfold numR
  congr 1
  refine Finset.filter_congr fun j hj => ⟨fun h1 => ?_, fun h1 => by lia⟩
  refine Nat.le_of_lt_succ (lt_of_le_of_ne h1 ?_)
  rintro rfl
  exact h hj

theorem cnt_zero_left (j x x' y : ℕ) : cnt p q S 0 j x y = cnt p q S 0 j x' y :=
  cnt_congr (by simp [Nat.modEq_one]) rfl

theorem full_zero (y : ℕ) : Full p q H S 0 y := by simp [Full, numR_zero]

theorem Full.pos (hS : S.Nonempty) {d y : ℕ} (h : Full p q H S d y) (x : ℕ) :
    0 < cnt p q S 0 d x y := by
  rw [cnt_zero_left d x 0]
  exact Nat.pos_of_ne_zero fun h0 => hS.card_ne_zero (by rw [← h, h0, mul_zero])

theorem Full.succ_of_mem (hq : 0 < q) {d y y' : ℕ} (h : Full p q H S d y)
    (hd : d + 1 ∈ levR p q H S) (hy : y ≡ y' [MOD q ^ d]) : Full p q H S (d + 1) y' := by
  have h1 := (div_zero_succ_iff hq).1 (mem_levR.1 hd).2 0 y'
  unfold Full at h ⊢
  rw [numR_succ_of_mem hd, pow_succ, mul_assoc, h1, ← cnt_congr rfl hy, h]

theorem Full.succ_of_class {d y y' : ℕ} (h : Full p q H S d y)
    (hd : d + 1 ∉ levR p q H S) (hy : y ≡ y' [MOD q ^ d])
    (h' : ∀ s ∈ S, y ≡ s.2 [MOD q ^ d] → y' ≡ s.2 [MOD q ^ (d + 1)]) :
    Full p q H S (d + 1) y' := by
  unfold Full at h ⊢
  rw [numR_succ_of_notMem hd, ← cnt_eq_of_class hy h', h]

/-- Refining the class of `y` step by step, up to `q ^ L`: at a level it splits equally, at a
missing level it stays in one class or lies in one class modulo `p`. -/
theorem refine_induction (hq : 0 < q) (h : IsWeight p q K H S f) (hK : 1 ≤ K) {L : ℕ} (hL : L ≤ H)
    (hpos : ∀ t < L, t + 1 ∉ levR p q H S → 0 < tr p q K H f 0 t) (C : ℕ → ℕ → Prop)
    (h1 : ∀ d ≤ L, ∀ y, Full p q H S d y → Single p q S d y → C d y)
    (h2 : ∀ y, Full p q H S L y → ¬ Single p q S L y → C L y)
    (h3 : ∀ d < L, ∀ y, (∀ y', y ≡ y' [MOD q ^ d] → C (d + 1) y') → C d y)
    (h4 : ∀ d < L, ∀ y y', y ≡ y' [MOD q ^ d] →
      (∀ s ∈ S, y ≡ s.2 [MOD q ^ d] → y' ≡ s.2 [MOD q ^ (d + 1)]) → C (d + 1) y' → C d y)
    {d : ℕ} (hd : d ≤ L) : ∀ y, Full p q H S d y → C d y := by
  induction hd using Nat.decreasingInduction with
  | self => exact fun y hy => (em (Single p q S L y)).elim (h1 L le_rfl y hy) (h2 y hy)
  | of_succ d hd ih =>
    intro y hy
    by_cases hs : Single p q S d y
    · exact h1 d hd.le y hy hs
    by_cases hl : d + 1 ∈ levR p q H S
    · exact h3 d hd y fun y' hy' => ih y' (hy.succ_of_mem hq hl hy')
    · obtain ⟨y', hy', h5⟩ := exists_class_of_pos h hK (by lia) (hpos d hd hl) hs
      exact h4 d hd y y' hy' h5 (ih y' (hy.succ_of_class hl hy' h5))

/-- The size divides, up to a power of `q`, the part of a class in one class modulo `p`. -/
theorem dvd_of_single {L d y : ℕ} (hd : d ≤ L) (hy : Full p q H S d y) (hs : Single p q S d y)
    (x : ℕ) : S.card ∣ q ^ numR p q H S L * cnt p q S 1 d x y := by
  rcases cnt_of_single hs x with h0 | h0
  · rw [h0, mul_zero]
    exact dvd_zero _
  · rw [h0, cnt_zero_left d x 0, ← hy]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow q (numR_mono hd)) _

/-- The refinement cannot end in classes that all lie in one class modulo `p`. -/
theorem false_of_refine (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (hK : 1 ≤ K) (h10 : Div p q S 1 0) {L : ℕ} (hL : L ≤ H)
    (hpos : ∀ t < L, t + 1 ∉ levR p q H S → 0 < tr p q K H f 0 t)
    (h2 : ∀ y, Full p q H S L y → Single p q S L y) : False := by
  have key := refine_induction hq.pos h hK hL hpos
    (fun d y => ∀ x, S.card ∣ q ^ numR p q H S L * cnt p q S 1 d x y)
    (fun d hd y hy hs => dvd_of_single hd hy hs)
    (fun y hy hs => absurd (h2 y hy) hs)
    (fun d _ y hC x => by
      rw [cnt_eq_sum_right hq.pos, Finset.mul_sum]
      exact Finset.dvd_sum fun e _ => hC _ (by simp [Nat.ModEq]) x)
    (fun d _ y y' hy h5 hC x => by
      rw [cnt_eq_of_class hy h5]
      exact hC x)
    (Nat.zero_le L) 0 (full_zero 0) 0
  have h1 := (div_succ_zero_iff hp.pos).1 h10 0 0
  rw [cnt_zero_zero, zero_add] at h1
  have h0 : 0 < cnt p q S 1 0 0 0 := Nat.pos_of_ne_zero fun h0 => hS.card_ne_zero (by
    rw [← h1, h0, mul_zero])
  rw [← h1] at key
  have h3 := hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_right h0 key)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h3)

theorem eq_zero_of_notMem_levR (h : IsWeight p q K H S f) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ H)
    (hjL : j ∉ levR p q H S) : f 0 j = 0 := by
  by_contra h0
  exact hjL (mem_levR.2 ⟨hj, h.div 0 (Nat.zero_le K) j hj.2 (by lia) h0⟩)

/-- Below a point where the transform is positive, it is positive at the missing levels. -/
theorem pos_of_pos (hq : 1 < q) (h : IsWeight p q K H S f) (hK : 1 ≤ K) {L : ℕ} (hL : L ≤ H)
    (hpos : 0 < tr p q K H f 0 L) :
    ∀ t < L, t + 1 ∉ levR p q H S → 0 < tr p q K H f 0 t := fun t ht htL =>
  row_pos hq h hK ht hL (eq_zero_of_notMem_levR h (by lia) htL) hpos

/-- The transform vanishes off `p` just below a level. -/
theorem tr_eq_zero_of_mem (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (hK : 1 ≤ K) (h10 : Div p q S 1 0) {j : ℕ}
    (hj : j + 1 ∈ levR p q H S) : tr p q K H f 0 j = 0 := by
  have hjH := (mem_levR.1 hj).1
  by_contra h0
  have hpos := lt_of_le_of_ne (h.tr_nonneg 0 (Nat.zero_le K) j (by lia)) (Ne.symm h0)
  refine false_of_refine hp hq hpq hS h hK h10 (L := j) (by lia)
    (pos_of_pos hq.one_lt h hK (by lia) hpos) fun y hy => ?_
  by_contra hs
  obtain ⟨y', hy', h1⟩ := exists_class_of_pos h hK (by lia) hpos hs
  obtain ⟨z, hz, h2⟩ := exists_empty_class hq.one_lt hy' h1
  have h3 := (div_zero_succ_iff hq.pos).1 (mem_levR.1 hj).2 0 z
  rw [cnt_eq_zero h2, mul_zero, ← cnt_congr rfl hz] at h3
  exact (hy.pos hS 0).ne h3

/-- The transform vanishes off `p` at the multiples of `q ^ H`. -/
theorem tr_top_eq_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (hK : 1 ≤ K) (h10 : Div p q S 1 0) : tr p q K H f 0 H = 0 := by
  by_contra h0
  have hpos := lt_of_le_of_ne (h.tr_nonneg 0 (Nat.zero_le K) H le_rfl) (Ne.symm h0)
  refine false_of_refine hp hq hpq hS h hK h10 (L := H) le_rfl
    (pos_of_pos hq.one_lt h hK le_rfl hpos) fun y _ s hs s' hs' h1 h2 => ?_
  by_contra h3
  have h4 := h.tr_eq_zero hs hs' fun he => h3 (he ▸ rfl)
  rw [agree_eq (a := 0) hK (by simp [Nat.modEq_one]) (by simpa using h3),
    le_antisymm (agree_le _ _ _ _) ((le_agree_iff le_rfl).2 (h1.symm.trans h2))] at h4
  exact h0 h4

/-- **The last missing level** (Fan, Kiss, Theorem 5.1). -/
theorem exists_last_level (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (hK : 1 ≤ K) (h10 : Div p q S 1 0)
    (hrow : ∃ b ≤ H, tr p q K H f 0 b ≠ 0) :
    ∃ L < H, L + 1 ∉ levR p q H S ∧ Div p q S 1 (L + 1) ∧ 0 < tr p q K H f 0 L := by
  classical
  have hn := row_nonneg h hK
  let Z := (Finset.range (H + 1)).filter fun b => tr p q K H f 0 b ≠ 0
  have hZ : Z.Nonempty := by
    obtain ⟨b, hb, h0⟩ := hrow
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by lia), h0⟩⟩
  have hmem := Finset.mem_filter.1 (Z.max'_mem hZ)
  set L := Z.max' hZ
  have hLH : L ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmem.1)
  have hlt : L < H := lt_of_le_of_ne hLH fun he =>
    hmem.2 (by rw [he]; exact tr_top_eq_zero hp hq hpq hS h hK h10)
  have hpos := lt_of_le_of_ne (h.tr_nonneg 0 (Nat.zero_le K) L hLH) (Ne.symm hmem.2)
  have hmax : ∀ b, L < b → b ≤ H → tr1 q H (fun j => f 0 j - f 1 j) b = 0 := fun b hb hbH => by
    rw [← tr_zero_left (p := p) hK]
    by_contra h0
    exact absurd (Z.le_max' b (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by lia), h0⟩)) (by lia)
  have hnot : L + 1 ∉ levR p q H S := fun h1 =>
    hpos.ne' (tr_eq_zero_of_mem hp hq hpq hS h hK h10 h1)
  refine ⟨L, hlt, hnot, h.div 1 hK (L + 1) hlt (by lia) fun h1 => ?_, hpos⟩
  -- the later means vanish, so the mean at `L` comes from the entry `L + 1`
  have h2 : ∀ d ≤ H, L + 1 ≤ d → avg q (fun j => f 0 j - f 1 j) d = 0 := by
    intro d hd
    induction hd using Nat.decreasingInduction with
    | self => exact fun _ => hmax H hlt le_rfl
    | of_succ k hk ih =>
      intro hLk
      have h3 := mul_avg (p := q) (g := fun j => f 0 j - f 1 j) hk
      rw [hmax k (by lia) hk.le, ih (by lia), mul_zero, add_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hq.ne_zero)
  have h3 := avg_succ (p := q) (g := fun j => f 0 j - f 1 j) (d := L)
  rw [h2 (L + 1) hlt le_rfl] at h3
  rw [tr_zero_left hK, tr1_of_lt hlt] at hpos
  simp only [h1, eq_zero_of_notMem_levR h (by lia) hnot, sub_zero, mul_zero, add_zero] at h3 hpos
  exact hpos.ne h3

/-- Up to the last missing level, the part of a class modulo `q ^ d` in one class modulo `p` has a
size that `|S|` nearly divides, and either `|S|` divides it up to a power of `q` or all the
parts are nonempty. -/
theorem dvd_and_dvd_or_pos (hp : p.Prime) (hq : q.Prime) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (hK : 1 ≤ K) {L : ℕ} (hL : L < H)
    (hdiv : Div p q S 1 (L + 1)) (hpos : 0 < tr p q K H f 0 L) {d : ℕ} (hd : d ≤ L) :
    ∀ y, Full p q H S d y → (∀ x, S.card ∣ p * (q ^ numR p q H S L * cnt p q S 1 d x y)) ∧
      ((∀ x, S.card ∣ q ^ numR p q H S L * cnt p q S 1 d x y) ∨ ∀ x, 0 < cnt p q S 1 d x y) := by
  refine refine_induction hq.pos h hK hL.le (pos_of_pos hq.one_lt h hK hL.le hpos)
    (fun d y => (∀ x, S.card ∣ p * (q ^ numR p q H S L * cnt p q S 1 d x y)) ∧
      ((∀ x, S.card ∣ q ^ numR p q H S L * cnt p q S 1 d x y) ∨ ∀ x, 0 < cnt p q S 1 d x y))
    ?_ ?_ ?_ ?_ hd
  · intro d hd y hy hs
    have h1 := dvd_of_single hd hy hs
    exact ⟨fun x => (h1 x).mul_left p, Or.inl h1⟩
  · intro y hy hs
    obtain ⟨y', hy', h1⟩ := exists_class_of_pos h hK hL hpos hs
    obtain ⟨z, hz, h2⟩ := exists_empty_class hq.one_lt hy' h1
    have h3 : ∀ x, cnt p q S 0 L x y = p * cnt p q S 1 L x y := fun x => by
      have h4 := (div_succ_succ_iff (i := 0) hp.pos hq.pos).1 hdiv x z
      rw [cnt_eq_zero h2, cnt_eq_zero h2, mul_zero, mul_zero, zero_add, zero_add,
        ← cnt_congr rfl hz, ← cnt_congr rfl hz] at h4
      exact h4
    refine ⟨fun x => ?_, Or.inr fun x => ?_⟩
    · rw [mul_left_comm, ← h3, cnt_zero_left L x 0, hy]
    · exact Nat.pos_of_ne_zero fun h0 => (hy.pos hS x).ne' (by rw [h3, h0, mul_zero])
  · intro d _ y hC
    have hC' := fun e => hC (y + q ^ d * e) (by simp [Nat.ModEq])
    refine ⟨fun x => ?_, ?_⟩
    · rw [cnt_eq_sum_right hq.pos, Finset.mul_sum, Finset.mul_sum]
      exact Finset.dvd_sum fun e _ => (hC' e).1 x
    · by_cases h1 : ∃ e, ∀ x, 0 < cnt p q S 1 (d + 1) x (y + q ^ d * e)
      · obtain ⟨e, h1⟩ := h1
        refine Or.inr fun x => (h1 x).trans_le ((cnt_mono le_rfl (Nat.le_succ d)).trans_eq ?_)
        exact cnt_congr rfl (by simp [Nat.ModEq])
      · refine Or.inl fun x => ?_
        rw [cnt_eq_sum_right hq.pos, Finset.mul_sum]
        exact Finset.dvd_sum fun e _ => ((hC' e).2.resolve_right fun h2 => h1 ⟨e, h2⟩) x
  · intro d _ y y' hy h5 hC
    simpa only [cnt_eq_of_class hy h5] using hC

theorem full_one (hq : 0 < q) (h1 : 1 ∈ levR p q H S) (y : ℕ) : Full p q H S 1 y :=
  (full_zero 0).succ_of_mem hq h1 (by simp [Nat.modEq_one])

theorem numR_pos {L : ℕ} (h1 : 1 ∈ levR p q H S) (hL : 1 ≤ L) : numR p q H S L ≠ 0 :=
  Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨h1, hL⟩)

/-- **Every class modulo `p q` is met** (Fan, Kiss, Lemma 5.3). -/
theorem cnt_one_one_pos (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hS : S.Nonempty)
    (h : IsWeight p q K H S f) (h10 : 1 ∈ levL p q K S) (h01 : 1 ∈ levR p q H S)
    (hrow : ∃ b ≤ H, tr p q K H f 0 b ≠ 0) (hcol : ∃ a ≤ K, tr p q K H f a 0 ≠ 0) (x y : ℕ) :
    0 < cnt p q S 1 1 x y := by
  have hK := (mem_levL.1 h10).1.2
  have hH := (mem_levR.1 h01).1.2
  have hS' : (swap S).Nonempty := by
    rw [← Finset.card_pos, card_swap]
    exact hS.card_pos
  have h01' : 1 ∈ levR q p K (swap S) := by rwa [levR_swap]
  obtain ⟨L, hL, hLn, hLd, hLp⟩ := exists_last_level hp hq hpq.ne hS h hK (mem_levL.1 h10).2 hrow
  obtain ⟨L', hL', hLn', hLd', hLp'⟩ := exists_last_level hq hp hpq.ne' hS' h.swap hH
    (div_swap.2 (mem_levR.1 h01).2) (by
      obtain ⟨a, ha, h0⟩ := hcol
      exact ⟨a, ha, by rwa [← tr_swap]⟩)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h0 => hLn (by rwa [h0])
  have hL1' : 1 ≤ L' := Nat.one_le_iff_ne_zero.2 fun h0 => hLn' (by rwa [h0])
  have hA := fun y => (dvd_and_dvd_or_pos hp hq hS h hK hL hLd hLp hL1 y (full_one hq.pos h01 y)).1
  have hB := (dvd_and_dvd_or_pos hq hp hS' h.swap hH hL' hLd' hLp' hL1' x
    (full_one hp.pos h01' x)).2
  simp only [card_swap, cnt_swap] at hB
  refine hB.resolve_left (fun hB => ?_) y
  set a := numR q p K (swap S) L'
  set b := numR p q H S L
  -- `|S|` divides `p` times every part, and each part is too small
  have hM := hS.card_pos
  have hcop : (p ^ a).Coprime (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq.ne)
  have h0 : ∀ y, cnt p q S 1 1 x y = 0 := by
    intro y
    by_contra h0
    have h1 : S.card ∣ p * cnt p q S 1 1 x y := by
      have h2 := Nat.dvd_gcd ((hB y).mul_left p) (hA y x)
      rwa [Nat.gcd_mul_left, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at h2
    have h2 := Nat.le_of_dvd (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero h0)) h1
    have h3 := (div_zero_succ_iff (j := 0) hq.pos).1 (mem_levR.1 h01).2 x y
    rw [cnt_zero_zero, zero_add] at h3
    have h4 : cnt p q S 1 1 x y ≤ cnt p q S 0 1 x y := cnt_mono (Nat.zero_le 1) le_rfl
    have h5 := Nat.mul_lt_mul_of_pos_right hpq (Nat.pos_of_ne_zero h0)
    have h6 := Nat.mul_le_mul_left q h4
    lia
  have h1 := (div_succ_zero_iff (i := 0) hp.pos).1 (mem_levL.1 h10).2 x 0
  rw [cnt_zero_zero, zero_add, cnt_eq_sum_right hq.pos, Finset.sum_eq_zero fun e _ => h0 _,
    mul_zero] at h1
  exact hM.ne h1

end Refine

end TilingCanons.TwoPrime
