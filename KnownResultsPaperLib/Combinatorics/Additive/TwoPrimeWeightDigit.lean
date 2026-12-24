module

public import KnownResultsPaperLib.Combinatorics.Additive.TwoPrimeWeightSupport

/-!
# The first missing digit is determined

Let `p < q`, and let `S` have a weight on a cycle of `p ^ K * q ^ H` pulses, with `Φ_p` and `Φ_q`
dividing its mask and a transform that is positive somewhere off the multiples of `p` and somewhere
off the multiples of `q`. Let `u + 1` be the first exponent with `Φ_{q^(u+1)}` not dividing the
mask. Then the base-`q` digit of index `u` of a point of `S` is determined by the lower ones
(`exists_determined`).

The set is cut into *nodes*, classes modulo `p ^ d` and `q ^ m`, by steps where a class either stays
whole or splits into equal parts (`Node`). A node remembers how it was reached; this gives equal
splittings later (`Node.split`), and a power of `q` that divides its size.

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, section 6, pp. 15-21 (Theorem 6.1, Proposition 6.2, Lemmas 6.3 to 6.6). Lemma
6.6 is proved here with the equal splitting of a node, without the bound on the level `r`.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

theorem avg_mono (hp : 0 < p) {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {d d' : ℕ} (h : d ≤ d') :
    avg p g d ≤ avg p g d' := by
  induction d', h using Nat.le_induction with
  | base => exact le_rfl
  | succ d' _ ih =>
    rw [avg_succ]
    have h1 : (p : ℝ) ^ d' ≤ (p : ℝ) ^ (d' + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.le_succ d')
    have h2 := mul_nonneg (sub_nonneg.2 h1) (hg (d' + 1))
    linarith

theorem IsWeight.nonempty (hp : 0 < p) (hq : 0 < q) (h : IsWeight p q K H S f) : S.Nonempty := by
  have h0 : ∀ i, 0 ≤ avg q (f i) H := fun i =>
    (h.nonneg i 0).trans ((avg_zero (p := q) (g := f i)).symm.le.trans
      (avg_mono hq (h.nonneg i) (Nat.zero_le H)))
  have h1 : (1 : ℝ) ≤ S.card := by
    rw [← h.tr_card, ← h.zero]
    calc f 0 0 = avg q (f 0) 0 := avg_zero.symm
      _ ≤ avg q (f 0) H := avg_mono hq (h.nonneg 0) (Nat.zero_le H)
      _ = avg p (fun i => avg q (f i) H) 0 :=
        (avg_zero (p := p) (g := fun i => avg q (f i) H)).symm
      _ ≤ avg p (fun i => avg q (f i) H) K := avg_mono hp h0 (Nat.zero_le K)
  exact Finset.card_pos.1 (by exact_mod_cast zero_lt_one.trans_le h1)

/-- The entry `i` of the transform at the points that `q` divides exactly `j` times. -/
noncomputable def col (q H : ℕ) (f : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ := tr1 q H (f i) j

/-- The mean of that transform over the multiples of `p ^ d` vanishes. -/
def Zero (p q H : ℕ) (f : ℕ → ℕ → ℝ) (j d : ℕ) : Prop := avg p (col q H f j) d = 0

theorem tr_eq_col (a j : ℕ) : tr p q K H f a j = tr1 p K (col q H f j) a := rfl

theorem col_of_lt {i j : ℕ} (hj : j < H) :
    col q H f j i = avg q (f i) j - (q : ℝ) ^ j * f i (j + 1) := tr1_of_lt hj

theorem col_nonneg (h : IsWeight p q K H S f) {j : ℕ} (hj : j ≤ H) :
    ∀ a ≤ K, 0 ≤ tr1 p K (col q H f j) a := fun a ha => h.tr_nonneg a ha j hj

theorem Zero.mono (hp : 1 < p) (h : IsWeight p q K H S f) {j d d' : ℕ} (hj : j ≤ H)
    (h0 : Zero p q H f j d) (hd : d ≤ d') (hd' : d' ≤ K) : Zero p q H f j d' :=
  avg_eq_zero_of_le hp (col_nonneg h hj) h0 hd hd'

theorem Zero.col_eq (hp : 1 < p) (h : IsWeight p q K H S f) {j d : ℕ} (hj : j ≤ H)
    (h0 : Zero p q H f j d) (hd : d < K) : col q H f j (d + 1) = 0 :=
  eq_zero_of_avg hp (col_nonneg h hj) h0 le_rfl hd

/-- A node: a class modulo `p ^ d` and `q ^ m`, with the trace of how it was reached. -/
structure Node (p q K H μ : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) (m d x y : ℕ) : Prop where
  one_le : 1 ≤ d
  le : d ≤ K
  right : ∀ t < m, Zero p q H f t d ∨
    ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ t] → y ≡ s.2 [MOD q ^ (t + 1)]
  left : ∀ i < d, ∃ j ≤ m,
    (∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ j] → x ≡ s.1 [MOD p ^ (i + 1)]) ∨
      0 < col q H f j (i + 1)
  dvd : q ^ μ ∣ q ^ m * cnt p q S d m x y

section Split

variable {m d x y : ℕ}

theorem cnt_eq_of_right {i t x y y' : ℕ} (hy : y ≡ y' [MOD q ^ t])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ t] → y' ≡ s.2 [MOD q ^ (t + 1)]) :
    cnt p q S i t x y = cnt p q S i (t + 1) x y' := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun s hs => and_congr_right fun hx => ⟨h s hs hx, fun h1 => ?_⟩
  exact hy.trans (h1.of_dvd (pow_dvd_pow q (Nat.le_succ t)))

theorem cnt_eq_of_left {i t x x' y : ℕ} (hx : x ≡ x' [MOD p ^ i])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ t] → x' ≡ s.1 [MOD p ^ (i + 1)]) :
    cnt p q S i t x y = cnt p q S (i + 1) t x' y := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun s hs => and_congr_left fun hy => ⟨fun h1 => h s hs h1 hy, ?_⟩
  exact fun h1 => hx.trans (h1.of_dvd (pow_dvd_pow p (Nat.le_succ i)))

theorem cnt_filter {i t x x' y : ℕ} {d : ℕ} (hd : d ≤ i) (hx : x ≡ x' [MOD p ^ d]) :
    cnt p q (S.filter fun s => x ≡ s.1 [MOD p ^ d]) i t x' y = cnt p q S i t x' y := by
  unfold cnt
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun s _ => and_iff_right_of_imp fun h => ?_
  exact hx.trans (h.1.of_dvd (pow_dvd_pow p hd))

/-- **Equal splitting in the `p` direction** (Fan, Kiss, Lemma 6.4). -/
theorem split_left (hp : p.Prime) (hq : q.Prime) (h : IsWeight p q K H S f) (hm : m < H)
    (hd : d < K) (hright : ∀ t < m, Zero p q H f t d ∨
      ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ t] → y ≡ s.2 [MOD q ^ (t + 1)])
    (hpos : 0 < col q H f m (d + 1)) {x' : ℕ} (hx : x ≡ x' [MOD p ^ d]) :
    p * cnt p q S (d + 1) m x' y = cnt p q S d m x y := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hA : ∀ t, 0 ≤ avg q (f (d + 1)) t := fun t =>
    (h.nonneg (d + 1) 0).trans (avg_zero.symm.le.trans
      (avg_mono hq.pos (h.nonneg _) (Nat.zero_le t)))
  have hdiv : ∀ t < H, 0 < f (d + 1) (t + 1) → Div p q S (d + 1) (t + 1) := fun t ht h1 =>
    h.div _ hd _ ht (by lia) h1.ne'
  have key : ∀ t ≤ m, 0 < avg q (f (d + 1)) t →
      p * cnt p q S (d + 1) t x' y = cnt p q S d t x y := by
    intro t ht
    induction t with
    | zero =>
      intro h1
      rw [avg_zero] at h1
      rw [(div_succ_zero_iff hp.pos).1 (h.div _ hd 0 (Nat.zero_le H) (by lia) h1.ne') x' y]
      exact cnt_congr hx.symm rfl
    | succ t ih =>
      intro h1
      have htH : t < H := by lia
      have hcube := fun h2 => (div_succ_succ_iff hp.pos hq.pos).1 (hdiv t htH h2) x'
      rcases (hA t).eq_or_lt with h0 | h0
      · -- the first positive mean
        rw [avg_succ, ← h0, zero_add] at h1
        have hf : 0 < f (d + 1) (t + 1) := lt_of_le_of_ne (h.nonneg _ _) fun h2 => by
          rw [← h2, mul_zero] at h1
          exact lt_irrefl _ h1
        have hcl := (hright t (by lia)).resolve_left fun hz => by
          have h2 := hz.col_eq hp.one_lt h htH.le hd
          rw [col_of_lt htH, ← h0, zero_sub, neg_eq_zero] at h2
          exact (mul_pos (pow_pos hq0 t) hf).ne' h2
        obtain ⟨z, hz, hempty⟩ := exists_empty_class
          (S := S.filter fun s => x ≡ s.1 [MOD p ^ d]) (y := y) (y' := y) hq.one_lt rfl
          fun s hs => hcl s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
        have h2 := hcube hf z
        rw [← cnt_filter (S := S) (i := d + 1) (t := t + 1) (Nat.le_succ d) hx,
          ← cnt_filter (S := S) (i := d) (t := t + 1) le_rfl hx, cnt_eq_zero hempty,
          cnt_eq_zero hempty, mul_zero, mul_zero, zero_add, zero_add,
          ← cnt_congr hx hz, ← cnt_congr (i := d + 1) (x := x') rfl hz] at h2
        rw [← cnt_eq_of_right (y := y) (y' := y) rfl hcl,
          ← cnt_eq_of_right (y := y) (y' := y) rfl fun s hs h3 => hcl s hs
            (hx.trans (h3.of_dvd (pow_dvd_pow p (Nat.le_succ d))))]
        exact h2.symm
      · have h2 := ih (by lia) h0
        rcases hright t (by lia) with hz | hcl
        · have h3 := hz.col_eq hp.one_lt h htH.le hd
          rw [col_of_lt htH] at h3
          have hf : 0 < f (d + 1) (t + 1) := lt_of_le_of_ne (h.nonneg _ _) fun h4 => by
            rw [← h4, mul_zero, sub_zero] at h3
            exact h0.ne' h3
          have h4 := hcube hf y
          rw [h2, cnt_congr hx.symm (rfl : y ≡ y [MOD q ^ t]),
            cnt_congr hx.symm (rfl : y ≡ y [MOD q ^ (t + 1)])] at h4
          exact Nat.eq_of_mul_eq_mul_left hq.pos (by lia)
        · rwa [← cnt_eq_of_right (y := y) (y' := y) rfl hcl,
            ← cnt_eq_of_right (y := y) (y' := y) rfl fun s hs h3 => hcl s hs
              (hx.trans (h3.of_dvd (pow_dvd_pow p (Nat.le_succ d))))]
  refine key m le_rfl ?_
  rw [col_of_lt hm] at hpos
  have := mul_nonneg (pow_nonneg hq0.le m) (h.nonneg (d + 1) (m + 1))
  linarith

/-- Two points of a class that `q ^ (m + 1)` separates agree further modulo the powers of `p`,
where the transform is positive. -/
theorem exists_class_left (h : IsWeight p q K H S f) (hm : m < H) (hd : d < K)
    (hpos : 0 < tr p q K H f d m)
    (hs : ¬ ∀ s ∈ S, ∀ s' ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] →
      x ≡ s'.1 [MOD p ^ d] → y ≡ s'.2 [MOD q ^ m] → s.2 ≡ s'.2 [MOD q ^ (m + 1)]) :
    ∃ x', x ≡ x' [MOD p ^ d] ∧ ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] →
      x' ≡ s.1 [MOD p ^ (d + 1)] := by
  have key : ∀ s ∈ S, ∀ s' ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] →
      x ≡ s'.1 [MOD p ^ d] → y ≡ s'.2 [MOD q ^ m] → ¬ s.2 ≡ s'.2 [MOD q ^ (m + 1)] →
      s.1 ≡ s'.1 [MOD p ^ (d + 1)] := by
    intro s hs s' hs' h1 h2 h3 h4 h5
    by_contra h6
    have h7 := h.tr_eq_zero hs hs' fun he => h5 (he ▸ rfl)
    rw [agree_eq hd (h1.symm.trans h3) h6, agree_eq hm (h2.symm.trans h4) h5] at h7
    exact hpos.ne' h7
  push Not at hs
  obtain ⟨s, hs, s', hs', h1, h2, h3, h4, h5⟩ := hs
  refine ⟨s.1, h1, fun u hu h6 h7 => ?_⟩
  by_cases h8 : s.2 ≡ u.2 [MOD q ^ (m + 1)]
  · exact (key s hs s' hs' h1 h2 h3 h4 h5).trans
      (key s' hs' u hu h3 h4 h6 h7 fun h9 => h5 (h8.trans h9.symm))
  · exact key s hs u hu h1 h2 h6 h7 h8

variable {μ : ℕ}

/-- All the points of the class agree modulo `q ^ (m + 1)`. -/
def SingleR (p q : ℕ) (S : Finset (ℕ × ℕ)) (m d x y : ℕ) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] →
    x ≡ s'.1 [MOD p ^ d] → y ≡ s'.2 [MOD q ^ m] → s.2 ≡ s'.2 [MOD q ^ (m + 1)]

/-- Past the level where the mean vanishes, a node splits equally in the `q` direction. -/
theorem Node.split (hp : p.Prime) (hq : q.Prime) (h : IsWeight p q K H S f)
    (hm : m + 1 ∈ levR p q H S) (hN : Node p q K H μ S f m d x y)
    (hz : Zero p q H f m d) (hs : ¬ SingleR p q S m d x y) {y' : ℕ} (hy : y ≡ y' [MOD q ^ m]) :
    q * cnt p q S d (m + 1) x y' = cnt p q S d m x y := by
  classical
  have hmH : m < H := (mem_levR.1 hm).1.2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hex : ∃ r, Zero p q H f m r := ⟨d, hz⟩
  let r := Nat.find hex
  have hr : Zero p q H f m r := Nat.find_spec hex
  have hrd : r ≤ d := Nat.find_min' hex hz
  have hdK := hN.le
  -- the splitting at the level `r`
  have hbase : q * cnt p q S r (m + 1) x y' = cnt p q S r m x y := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, (div_zero_succ_iff hq.pos).1 (mem_levR.1 hm).2 x y']
      exact cnt_congr rfl hy.symm
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have hnz : ¬ Zero p q H f m r' := Nat.find_min hex (by lia : r' < r)
      rw [Nat.succ_eq_add_one] at hr'
      rw [hr'] at hr hrd ⊢
      have h1 := lt_of_le_of_ne (avg_nonneg hp.one_lt (col_nonneg h hmH.le) (by lia : r' ≤ K))
        (Ne.symm hnz)
      have h2 := mul_avg (p := p) (g := col q H f m) (by lia : r' < K)
      rw [show avg p (col q H f m) (r' + 1) = 0 from hr, add_zero] at h2
      have h3 : 0 < tr p q K H f r' m := by
        rw [tr_eq_col]
        exact pos_of_mul_pos_right (h2 ▸ mul_pos hp0 h1) (by linarith)
      have h4 : col q H f m (r' + 1) < 0 := by
        have h5 := avg_succ (p := p) (g := col q H f m) (d := r')
        rw [show avg p (col q H f m) (r' + 1) = 0 from hr] at h5
        have h6 : (0 : ℝ) < (p : ℝ) ^ (r' + 1) - (p : ℝ) ^ r' :=
          sub_pos.2 (pow_lt_pow_right₀ hp1 (Nat.lt_succ_self r'))
        by_contra h7
        have := mul_nonneg h6.le (not_lt.1 h7)
        linarith
      have hf : f (r' + 1) (m + 1) ≠ 0 := fun h5 => by
        rw [col_of_lt hmH, h5, mul_zero, sub_zero] at h4
        exact absurd ((h.nonneg _ 0).trans (avg_zero.symm.le.trans
          (avg_mono hq.pos (h.nonneg _) (Nat.zero_le m)))) (not_le.2 h4)
      have hdiv := h.div (r' + 1) (by lia) (m + 1) hmH (by lia) hf
      have hs' : ¬ SingleR p q S m r' x y := fun h5 => hs fun s hs s' hs' h6 h7 h8 h9 =>
        h5 s hs s' hs' (h6.of_dvd (pow_dvd_pow p (by lia))) h7
          (h8.of_dvd (pow_dvd_pow p (by lia))) h9
      obtain ⟨x', hx', hcl'⟩ := exists_class_left h hmH (by lia) h3 hs'
      -- the class is the one of `x`, since the node has a point
      have hcl : ∀ s ∈ S, x ≡ s.1 [MOD p ^ r'] → y ≡ s.2 [MOD q ^ m] →
          x ≡ s.1 [MOD p ^ (r' + 1)] := by
        unfold SingleR at hs
        push Not at hs
        obtain ⟨s, hs, -, -, h6, h7, -⟩ := hs
        have h8 := h6.of_dvd (pow_dvd_pow p hrd)
        have h9 := hcl' s hs (h6.of_dvd (pow_dvd_pow p (by lia))) h7
        exact fun u hu h10 h11 => h8.trans (h9.symm.trans (hcl' u hu h10 h11))
      -- a class modulo `p ^ (r' + 1)` that is empty
      have hlow : x + p ^ r' ≡ x [MOD p ^ r'] := by simp [Nat.ModEq]
      have hempty : ∀ s ∈ S, x + p ^ r' ≡ s.1 [MOD p ^ (r' + 1)] → ¬ y ≡ s.2 [MOD q ^ m] := by
        intro s hs h6 h7
        have h8 := hcl s hs (hlow.symm.trans (h6.of_dvd (pow_dvd_pow p (Nat.le_succ r')))) h7
        have h9 : p ^ (r' + 1) ∣ p ^ r' := by
          simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x (p ^ r'))).1 (h8.trans h6.symm)
        exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h9) (by lia)
      have h6 : cnt p q S (r' + 1) m (x + p ^ r') y' = 0 := by
        by_contra h7
        obtain ⟨s, hs, h8, h9⟩ := cnt_pos_iff.1 (Nat.pos_of_ne_zero h7)
        exact hempty s hs h8 (hy.trans h9)
      have h7 : cnt p q S (r' + 1) (m + 1) (x + p ^ r') y' = 0 :=
        Nat.eq_zero_of_le_zero (h6 ▸ cnt_mono le_rfl (Nat.le_succ m))
      have h8 := (div_succ_succ_iff hp.pos hq.pos).1 hdiv (x + p ^ r') y'
      rw [h6, h7, mul_zero, mul_zero, zero_add, add_zero, cnt_congr hlow hy.symm,
        cnt_congr hlow (rfl : y' ≡ y' [MOD q ^ (m + 1)])] at h8
      rw [← cnt_eq_of_left (x := x) (x' := x) rfl hcl,
        ← cnt_eq_of_left (x := x) (x' := x) (y := y') rfl fun s hs h9 h10 => hcl s hs h9
          (hy.trans (h10.of_dvd (pow_dvd_pow q (Nat.le_succ m))))]
      exact h8.symm
  -- it is kept along the way to the node
  have hstep : ∀ i, r ≤ i → i ≤ d → q * cnt p q S i (m + 1) x y' = cnt p q S i m x y := by
    intro i hri
    induction i, hri using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ i hri ih =>
      intro hid
      have h1 := ih (by lia)
      obtain ⟨j, hj, hcl | hpos⟩ := hN.left i (by lia)
      · rwa [← cnt_eq_of_left (x := x) (x' := x) (y := y) rfl fun s hs h2 h3 => hcl s hs h2
            (h3.of_dvd (pow_dvd_pow q hj)),
          ← cnt_eq_of_left (x := x) (x' := x) (y := y') rfl fun s hs h2 h3 => hcl s hs h2
            ((hy.trans (h3.of_dvd (pow_dvd_pow q (Nat.le_succ m)))).of_dvd (pow_dvd_pow q hj))]
      · have h2 : 0 < avg q (f (i + 1)) m := by
          rw [col_of_lt (by lia)] at hpos
          have h3 := mul_nonneg (pow_nonneg hq0.le j) (h.nonneg (i + 1) (j + 1))
          have h4 := avg_mono hq.pos (h.nonneg (i + 1)) hj
          linarith
        have h3 := (hr.mono hp.one_lt h hmH.le hri (by lia)).col_eq hp.one_lt h hmH.le (by lia)
        have hf : f (i + 1) (m + 1) ≠ 0 := fun h4 => by
          rw [col_of_lt hmH, h4, mul_zero, sub_zero] at h3
          exact h2.ne' h3
        have h4 := (div_succ_succ_iff hp.pos hq.pos).1
          (h.div (i + 1) (by lia) (m + 1) hmH (by lia) hf) x y'
        rw [h1, cnt_congr (rfl : x ≡ x [MOD p ^ i]) hy.symm,
          cnt_congr (rfl : x ≡ x [MOD p ^ (i + 1)]) hy.symm] at h4
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by lia)
  exact hstep d hrd le_rfl

/-- Refining a node in the `p` direction. -/
theorem node_induction (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : IsWeight p q K H S f)
    (hm : m < H) (Q : ℕ → ℕ → Prop)
    (h1 : ∀ d x, Node p q K H μ S f m d x y → SingleR p q S m d x y → Q d x)
    (h2 : ∀ d x, Node p q K H μ S f m d x y → ¬ SingleR p q S m d x y → Zero p q H f m d → Q d x)
    (h3 : ∀ d x, 1 ≤ d → (∀ x', x ≡ x' [MOD p ^ d] → Q (d + 1) x') → Q d x)
    (h4 : ∀ d x x', 1 ≤ d → x ≡ x' [MOD p ^ d] →
      (∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] → x' ≡ s.1 [MOD p ^ (d + 1)]) →
        Q (d + 1) x' → Q d x)
    (hdK : d ≤ K) : ∀ x, Node p q K H μ S f m d x y → Q d x := by
  -- what a refined class keeps
  have hkeep : ∀ d x x', d < K → Node p q K H μ S f m d x y → x ≡ x' [MOD p ^ d] →
      ((∀ s ∈ S, x' ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] → x' ≡ s.1 [MOD p ^ (d + 1)]) ∨
        0 < col q H f m (d + 1)) → q ^ μ ∣ q ^ m * cnt p q S (d + 1) m x' y →
      Node p q K H μ S f m (d + 1) x' y := by
    intro d x x' hd hN hx hlast hdvd
    refine ⟨by lia, hd, fun t ht => (hN.right t ht).imp
      (fun h5 => h5.mono hp.one_lt h (by lia) (Nat.le_succ d) hd) (fun h5 s hs h6 => h5 s hs
        (hx.trans (h6.of_dvd (pow_dvd_pow p (Nat.le_succ d))))), fun i hi => ?_, hdvd⟩
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hid
    · exact ⟨m, le_rfl, hlast⟩
    · obtain ⟨j, hj, h5⟩ := hN.left i hid
      refine ⟨j, hj, h5.imp_left fun h6 s hs h7 h8 => ?_⟩
      exact (hx.symm.of_dvd (pow_dvd_pow p hid)).trans
        (h6 s hs ((hx.of_dvd (pow_dvd_pow p hid.le)).trans h7) h8)
  induction hdK using Nat.decreasingInduction with
  | self =>
    intro x hN
    by_cases hs : SingleR p q S m K x y
    · exact h1 K x hN hs
    refine h2 K x hN hs ?_
    unfold SingleR at hs
    push Not at hs
    obtain ⟨s, hs, s', hs', h5, h6, h7, h8, h9⟩ := hs
    have h10 := h.tr_eq_zero hs hs' fun he => h9 (he ▸ rfl)
    rwa [agree_eq hm (h6.symm.trans h8) h9,
      le_antisymm (agree_le _ _ _ _) ((le_agree_iff le_rfl).2 (h5.symm.trans h7))] at h10
  | of_succ d hd ih =>
    intro x hN
    by_cases hs : SingleR p q S m d x y
    · exact h1 d x hN hs
    by_cases hz : Zero p q H f m d
    · exact h2 d x hN hs hz
    rcases (h.tr_nonneg d hd.le m hm.le).eq_or_lt with h0 | h0
    · have hpos : 0 < col q H f m (d + 1) := by
        rw [tr_eq_col, tr1_of_lt hd] at h0
        have h5 := lt_of_le_of_ne (avg_nonneg hp.one_lt (col_nonneg h hm.le) hd.le) (Ne.symm hz)
        refine pos_of_mul_pos_right (a := (p : ℝ) ^ d) (by linarith) ?_
        exact pow_nonneg (Nat.cast_nonneg p) d
      refine h3 d x hN.one_le fun x' hx => ih x' (hkeep d x x' hd hN hx (Or.inr hpos) ?_)
      have h5 := hN.dvd
      rw [← split_left hp hq h hm hd hN.right hpos hx, mul_left_comm] at h5
      exact (Nat.Coprime.pow_left μ ((Nat.coprime_primes hq hp).2 hpq.symm)).dvd_of_dvd_mul_left h5
    · obtain ⟨x', hx, hcl⟩ := exists_class_left h hm hd h0 hs
      refine h4 d x x' hN.one_le hx hcl (ih x' (hkeep d x x' hd hN hx
        (Or.inl fun s hs h5 => hcl s hs (hx.trans h5)) ?_))
      rw [← cnt_eq_of_left hx hcl]
      exact hN.dvd

end Split

/-! ### Sums over the nodes -/

section Cover

variable {μ : ℕ}

/-- The sum of `g` over the points of a class. -/
def csum (p q : ℕ) (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (d m x y : ℕ) : ℕ :=
  ∑ s ∈ S, if x ≡ s.1 [MOD p ^ d] then (if y ≡ s.2 [MOD q ^ m] then g s else 0) else 0

variable {g : ℕ × ℕ → ℕ} {d m x y : ℕ}

theorem csum_eq_sum_left (hp : 0 < p) : csum p q S g d m x y =
    ∑ e ∈ Finset.range p, csum p q S g (d + 1) m (x + p ^ d * e) y := by
  unfold csum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => (sum_ite_digit hp d x s.1 _).symm

theorem csum_eq_sum_right (hq : 0 < q) : csum p q S g d m x y =
    ∑ e ∈ Finset.range q, csum p q S g d (m + 1) x (y + q ^ m * e) := by
  unfold csum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h1 h2
  · rw [sum_ite_digit hq, ite_eq_left h2]
  · rw [sum_ite_digit hq, ite_eq_right h2]
  · simp

theorem csum_eq_of_left {x' : ℕ} (hx : x ≡ x' [MOD p ^ d])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] → x' ≡ s.1 [MOD p ^ (d + 1)]) :
    csum p q S g d m x y = csum p q S g (d + 1) m x' y := by
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hy : y ≡ s.2 [MOD q ^ m]
  · have h1 : x ≡ s.1 [MOD p ^ d] ↔ x' ≡ s.1 [MOD p ^ (d + 1)] := ⟨fun h1 => h s hs h1 hy,
      fun h1 => hx.trans (h1.of_dvd (pow_dvd_pow p (Nat.le_succ d)))⟩
    simp only [h1]
  · simp [hy]

theorem csum_eq_of_right {y' : ℕ} (hy : y ≡ y' [MOD q ^ m])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y ≡ s.2 [MOD q ^ m] → y' ≡ s.2 [MOD q ^ (m + 1)]) :
    csum p q S g d m x y = csum p q S g d (m + 1) x y' := by
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hx : x ≡ s.1 [MOD p ^ d]
  · have h1 : y ≡ s.2 [MOD q ^ m] ↔ y' ≡ s.2 [MOD q ^ (m + 1)] := ⟨fun h1 => h s hs hx h1,
      fun h1 => hy.trans (h1.of_dvd (pow_dvd_pow q (Nat.le_succ m)))⟩
    simp only [h1]
  · simp [hx]

/-- A divisor of all the sums over the nodes at the stage `m` divides the whole sum. -/
def Cover (p q K H μ : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ (g : ℕ × ℕ → ℕ) (D : ℕ),
    (∀ d x y, Node p q K H μ S f m d x y → D ∣ csum p q S g d m x y) → D ∣ ∑ s ∈ S, g s

theorem cover_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : IsWeight p q K H S f)
    (hK : 1 ≤ K) (h10 : Div p q S 1 0) (h00 : tr p q K H f 0 0 = 0)
    (hcol : ∃ a ≤ K, tr p q K H f a 0 ≠ 0) (hμ : q ^ μ ∣ S.card) : Cover p q K H μ S f 0 := by
  intro g D hD
  have h1 : ∑ s ∈ S, g s = csum p q S g 0 0 0 0 := by simp [csum, Nat.modEq_one]
  have hpos : 0 < col q H f 0 1 := by
    rw [tr_eq_col, tr1_of_lt hK, pow_zero, one_mul, sub_eq_zero, zero_add] at h00
    rw [← h00]
    obtain ⟨a, ha, h2⟩ := hcol
    exact avg_pos_of_pos hp.one_lt (col_nonneg h (Nat.zero_le H)) (Nat.zero_le a) ha
      (lt_of_le_of_ne (h.tr_nonneg a ha 0 (Nat.zero_le H)) (Ne.symm h2))
  rw [h1, csum_eq_sum_left hp.pos]
  refine Finset.dvd_sum fun e _ => hD _ _ _ ⟨le_rfl, hK, fun t ht => absurd ht (Nat.not_lt_zero t),
    fun i hi => ⟨0, le_rfl, Or.inr ?_⟩, ?_⟩
  · rwa [Nat.lt_one_iff.1 hi]
  · have h2 := (div_succ_zero_iff (i := 0) hp.pos).1 h10 (0 + p ^ 0 * e) 0
    rw [cnt_zero_zero] at h2
    rw [← h2] at hμ
    rw [pow_zero, one_mul]
    exact (Nat.Coprime.pow_left μ ((Nat.coprime_primes hq hp).2 hpq.symm)).dvd_of_dvd_mul_left hμ

theorem Cover.succ (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : IsWeight p q K H S f)
    (hm : m + 1 ∈ levR p q H S) (hC : Cover p q K H μ S f m) :
    Cover p q K H μ S f (m + 1) := by
  intro g D hD
  have hmH : m < H := (mem_levR.1 hm).1.2
  refine hC g D fun d x y hN => ?_
  -- a node at the next stage, from a node and its last splitting
  have hnext : ∀ d x y', Node p q K H μ S f m d x y → y ≡ y' [MOD q ^ m] →
      (Zero p q H f m d ∨ ∀ s ∈ S, x ≡ s.1 [MOD p ^ d] → y' ≡ s.2 [MOD q ^ m] →
        y' ≡ s.2 [MOD q ^ (m + 1)]) → q ^ μ ∣ q ^ (m + 1) * cnt p q S d (m + 1) x y' →
      Node p q K H μ S f (m + 1) d x y' := by
    intro d x y' hN hy hlast hdvd
    refine ⟨hN.one_le, hN.le, fun t ht => ?_, fun i hi => ?_, hdvd⟩
    · rcases (Nat.lt_succ_iff.1 ht).eq_or_lt with rfl | htm
      · exact hlast
      · refine (hN.right t htm).imp_right fun h1 s hs h2 h3 => ?_
        exact (hy.symm.of_dvd (pow_dvd_pow q htm)).trans
          (h1 s hs h2 ((hy.of_dvd (pow_dvd_pow q htm.le)).trans h3))
    · obtain ⟨j, hj, h1⟩ := hN.left i hi
      exact ⟨j, by lia, h1.imp_left fun h2 s hs h3 h4 =>
        h2 s hs h3 ((hy.of_dvd (pow_dvd_pow q hj)).trans h4)⟩
  refine node_induction (y := y) hp hq hpq h hmH (fun d x => D ∣ csum p q S g d m x y)
    ?_ ?_ ?_ ?_ hN.le x hN
  · intro d x hN hs
    by_cases hne : ∃ s ∈ S, x ≡ s.1 [MOD p ^ d] ∧ y ≡ s.2 [MOD q ^ m]
    · obtain ⟨s, hsS, hx, hy⟩ := hne
      have hcl : ∀ u ∈ S, x ≡ u.1 [MOD p ^ d] → y ≡ u.2 [MOD q ^ m] →
          s.2 ≡ u.2 [MOD q ^ (m + 1)] := fun u hu h1 h2 => hs s hsS u hu hx hy h1 h2
      rw [csum_eq_of_right hy hcl]
      refine hD _ _ _ (hnext d x s.2 hN hy (Or.inr fun u hu h1 h2 => hcl u hu h1 (hy.trans h2)) ?_)
      rw [← cnt_eq_of_right hy hcl, pow_succ, mul_assoc, mul_left_comm]
      exact hN.dvd.mul_left q
    · have h0 : csum p q S g d m x y = 0 := Finset.sum_eq_zero fun s hs => by
        split_ifs with h1 h2
        · exact absurd ⟨s, hs, h1, h2⟩ hne
        · rfl
        · rfl
      rw [h0]
      exact dvd_zero D
  · intro d x hN hs hz
    rw [csum_eq_sum_right hq.pos]
    refine Finset.dvd_sum fun e _ => ?_
    have hy : y ≡ y + q ^ m * e [MOD q ^ m] := by simp [Nat.ModEq]
    refine hD _ _ _ (hnext d x _ hN hy (Or.inl hz) ?_)
    rw [pow_succ, mul_assoc, hN.split hp hq h hm hz hs hy]
    exact hN.dvd
  · intro d x _ h1
    rw [csum_eq_sum_left hp.pos]
    exact Finset.dvd_sum fun e _ => h1 _ (by simp [Nat.ModEq])
  · intro d x x' _ hx hcl h1
    rwa [csum_eq_of_left hx hcl]

/-- If a class modulo `p` and `q ^ (m + 1)` is empty, a large power of `q` divides the size of the
classes beside it (Fan, Kiss, Lemma 6.6). -/
theorem Cover.dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : IsWeight p q K H S f)
    (hm : m + 1 ∈ levR p q H S) (hC : Cover p q K H μ S f m) {b₀ : ℕ}
    (h0 : cnt p q S 1 (m + 1) x b₀ = 0) {b : ℕ} (hb : b₀ ≡ b [MOD q ^ m]) :
    q ^ μ ∣ q ^ m * cnt p q S 1 (m + 1) x b := by
  have hmH : m < H := (mem_levR.1 hm).1.2
  have hsum : q ^ m * cnt p q S 1 (m + 1) x b = ∑ s ∈ S,
      if x ≡ s.1 [MOD p ^ 1] ∧ b ≡ s.2 [MOD q ^ (m + 1)] then q ^ m else 0 := by
    rw [cnt, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [hsum]
  refine hC _ _ fun d x' y hN => ?_
  set g : ℕ × ℕ → ℕ := fun s =>
    if x ≡ s.1 [MOD p ^ 1] ∧ b ≡ s.2 [MOD q ^ (m + 1)] then q ^ m else 0 with hg
  refine node_induction (y := y) hp hq hpq h hmH (fun d x' => q ^ μ ∣ csum p q S g d m x' y)
    ?_ ?_ ?_ ?_ hN.le x' hN
  · intro d x' hN hs
    by_cases hne : ∃ s ∈ S, x' ≡ s.1 [MOD p ^ d] ∧ y ≡ s.2 [MOD q ^ m] ∧
        x ≡ s.1 [MOD p ^ 1] ∧ b ≡ s.2 [MOD q ^ (m + 1)]
    · -- the node lies in the class
      obtain ⟨s, hsS, h1, h2, h3, h4⟩ := hne
      have h5 : csum p q S g d m x' y = q ^ m * cnt p q S d m x' y := by
        rw [cnt, Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases h6 : x' ≡ u.1 [MOD p ^ d]
        · by_cases h7 : y ≡ u.2 [MOD q ^ m]
          · have h8 : x ≡ u.1 [MOD p ^ 1] ∧ b ≡ u.2 [MOD q ^ (m + 1)] :=
              ⟨h3.trans ((h1.symm.trans h6).of_dvd (pow_dvd_pow p hN.one_le)),
                h4.trans (hs s hsS u hu h1 h2 h6 h7)⟩
            rw [ite_eq_left h6, ite_eq_left h7, ite_eq_left (And.intro h6 h7), mul_one]
            exact ite_eq_left h8
          · simp [h7]
        · simp [h6]
      rw [h5]
      exact hN.dvd
    · have h5 : csum p q S g d m x' y = 0 := Finset.sum_eq_zero fun s hs => by
        rw [hg]
        dsimp only
        split_ifs with h1 h2 h3
        · exact absurd ⟨s, hs, h1, h2, h3.1, h3.2⟩ hne
        all_goals rfl
      rw [h5]
      exact dvd_zero _
  · intro d x' hN hs hz
    by_cases hin : x ≡ x' [MOD p ^ 1] ∧ y ≡ b₀ [MOD q ^ m]
    · -- the node would split equally, and one part is empty
      have h1 := hN.split hp hq h hm hz hs hin.2
      have h2 : cnt p q S d (m + 1) x' b₀ = 0 := Nat.eq_zero_of_le_zero (by
        rw [← h0, cnt_congr hin.1 rfl]
        exact cnt_mono hN.one_le le_rfl)
      rw [h2, mul_zero] at h1
      refine absurd (fun s hsS s' _ h3 h4 _ _ => ?_) hs
      exact absurd (cnt_pos_iff.2 ⟨s, hsS, h3, h4⟩) (by lia)
    · have h5 : csum p q S g d m x' y = 0 := Finset.sum_eq_zero fun s hs => by
        rw [hg]
        dsimp only
        split_ifs with h1 h2 h3
        · exact absurd ⟨h3.1.trans (h1.of_dvd (pow_dvd_pow p hN.one_le)).symm,
            h2.trans ((hb.trans (h3.2.of_dvd (pow_dvd_pow q (Nat.le_succ m)))).symm)⟩ hin
        all_goals rfl
      rw [h5]
      exact dvd_zero _
  · intro d x _ h1
    rw [csum_eq_sum_left hp.pos]
    exact Finset.dvd_sum fun e _ => h1 _ (by simp [Nat.ModEq])
  · intro d x x' _ hx hcl h1
    rwa [csum_eq_of_left hx hcl]

end Cover

/-! ### The digit -/

theorem full_of_levels (hq : 0 < q) {k : ℕ} (hk : ∀ j < k, j + 1 ∈ levR p q H S) (y : ℕ) :
    Full p q H S k y ∧ numR p q H S k = k := by
  induction k with
  | zero => exact ⟨full_zero y, numR_zero⟩
  | succ k ih =>
    have h1 := ih fun j hj => hk j (by lia)
    exact ⟨h1.1.succ_of_mem hq (hk k (Nat.lt_succ_self k)) rfl, by
      rw [numR_succ_of_mem (hk k (Nat.lt_succ_self k)), h1.2]⟩

/-- **The first missing digit is determined** (Fan, Kiss, Theorem 6.1). -/
theorem exists_determined (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : IsWeight p q K H S f) (h10 : 1 ∈ levL p q K S) (h01 : 1 ∈ levR p q H S)
    (hrow : ∃ b ≤ H, tr p q K H f 0 b ≠ 0) (hcol : ∃ a ≤ K, tr p q K H f a 0 ≠ 0) :
    ∃ u < H, Determined q u S := by
  classical
  have hS := h.nonempty hp.pos hq.pos
  have hK := (mem_levL.1 h10).1.2
  have hd10 := (mem_levL.1 h10).2
  obtain ⟨L, hL, hLn, hLd, hLp⟩ := exists_last_level hp hq hpq.ne hS h hK hd10 hrow
  have hex : ∃ u, u + 1 ∉ levR p q H S := ⟨L, hLn⟩
  let u := Nat.find hex
  have hu : u + 1 ∉ levR p q H S := Nat.find_spec hex
  have hmin : ∀ j < u, j + 1 ∈ levR p q H S := fun j hj => not_not.1 (Nat.find_min hex hj)
  have huL : u ≤ L := Nat.find_min' hex hLn
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun h0 => hu (by rwa [h0])
  have h00 := tr_eq_zero_of_mem hp hq hpq.ne hS h hK hd10 (j := 0) h01
  obtain ⟨μ, m₀, hm₀, hM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hS.card_ne_zero q hq.ne_one
  have hcover : ∀ m ≤ u, Cover p q K H μ S f m := by
    intro m
    induction m with
    | zero => exact fun _ => cover_zero hp hq hpq.ne h hK hd10 h00 hcol (hM ▸ dvd_mul_right _ _)
    | succ m ih => exact fun hm => (ih (by lia)).succ hp hq hpq.ne h (hmin m hm)
  -- every class modulo `p q ^ k` is met
  have hmeet : ∀ k, 1 ≤ k → k ≤ u → ∀ x y, 0 < cnt p q S 1 k x y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => cnt_one_one_pos hp hq hpq hS h h10 h01 hrow hcol
    | succ m hm1 ih =>
      intro hmu x b₀
      by_contra hcon
      have h0 := Nat.eq_zero_of_not_pos hcon
      have hzero : ∀ b, b₀ ≡ b [MOD q ^ m] → cnt p q S 1 (m + 1) x b = 0 := by
        intro b hb
        by_contra hne
        have h1 := (hcover m (by lia)).dvd hp hq hpq.ne h (hmin m hmu) h0 hb
        obtain ⟨hfull, hnum⟩ := full_of_levels (p := p) hq.pos (k := m + 1)
          (fun j hj => hmin j (by lia)) b
        have h2 := (dvd_and_dvd_or_pos hp hq hS h hK hL hLd hLp (by lia : m + 1 ≤ L) b hfull).1 x
        set c := cnt p q S 1 (m + 1) x b
        have hcop : m₀.Coprime q := (hq.coprime_iff_not_dvd.2 hm₀).symm
        have h3 : m₀ ∣ p * c := by
          have h4 : m₀ ∣ q ^ numR p q H S L * (p * c) := by
            rw [mul_left_comm]
            exact (hM ▸ dvd_mul_left m₀ (q ^ μ) : m₀ ∣ S.card).trans h2
          exact (hcop.pow_right _).dvd_of_dvd_mul_left h4
        have h4 : S.card ∣ p * (q ^ m * c) := by
          rw [hM]
          refine (hcop.symm.pow_left μ).mul_dvd_of_dvd_of_dvd (h1.mul_left p) ?_
          rw [mul_left_comm]
          exact h3.mul_left _
        have hc : 0 < q ^ m * c := Nat.mul_pos (pow_pos hq.pos m) (Nat.pos_of_ne_zero hne)
        have h5 := Nat.le_of_dvd (Nat.mul_pos hp.pos hc) h4
        have h6 := Nat.mul_lt_mul_of_pos_right hpq hc
        have h7 : q * (q ^ m * c) ≤ S.card := by
          unfold Full at hfull
          rw [hnum] at hfull
          rw [← hfull, ← mul_assoc, ← pow_succ', cnt_zero_left (m + 1) 0 x]
          exact Nat.mul_le_mul_left _ (cnt_mono (Nat.zero_le 1) le_rfl)
        lia
      have h1 := ih (by lia) x b₀
      rw [cnt_eq_sum_right hq.pos, Finset.sum_eq_zero fun e _ =>
        hzero _ (by simp [Nat.ModEq])] at h1
      exact lt_irrefl _ h1
  have hpos : 0 < tr p q K H f 0 u := by
    rcases huL.eq_or_lt with h1 | h1
    · rwa [h1]
    · exact pos_of_pos hq.one_lt h hK hL.le hLp u h1 hu
  refine ⟨u, by lia, fun s hs s' hs' hss => ?_⟩
  have hnot : ¬ Single p q S u s.2 := fun h1 => by
    obtain ⟨a, ha, h2, h3⟩ := cnt_pos_iff.1 (hmeet u hu1 le_rfl 0 s.2)
    obtain ⟨b, hb, h4, h5⟩ := cnt_pos_iff.1 (hmeet u hu1 le_rfl 1 s.2)
    rw [pow_one] at h2 h4
    have h6 := (h2.trans (h1 a ha b hb h3 h5)).trans h4.symm
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.modEq_zero_iff_dvd).1 h6.symm))
  obtain ⟨y', -, h1⟩ := exists_class_of_pos h hK (by lia) hpos hnot
  exact (h1 s hs rfl).symm.trans (h1 s' hs' hss)

end TilingCanons.TwoPrime
