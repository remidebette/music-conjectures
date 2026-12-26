module

public import KnownResults.Combinatorics.Graph.CoprimeDiscrepancy
public import KnownResults.Combinatorics.Graph.CutSelection
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.IntervalCases

/-!
# A finite check for the number of cuts, one block of moduli at a time

* `CyclicCut.IsTable W N S G E`: running sums, for `k < N`, of `φ(k)`, of a lower bound of `W φ(k) / k` and
  of `W` times a discrepancy of `k`.
* `CyclicCut.goodAt`: the bound of Lemma 3.5 for a pair `(q, s)` at `M`, in whole numbers.
* **`CyclicCut.enough_of_blockCheck`**: a Boolean check for `M`, `M'` and `Q` gives, for every `m` from `M` to
  `M'` and every `a`, a shift among `a`, `a + 1`, `a + 2` with enough cuts.
* `CyclicCut.discCheck`: the check of the discrepancy of one `k`.

**Source.** The bound is Lemma 3.5, pp. 8–9, of J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan,
"Hamilton cycles in generalized dihedral Cayley graphs and digraphs", preprint,
[arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3). The blocks are ours.
-/

@[expose] public section

namespace CyclicCut

/-- Running sums over `k < i`, for `i ≤ N`. -/
structure IsTable (W N : ℕ) (S G E : ℕ → ℕ) : Prop where
  pos : 0 < W
  zero : S 0 = 0
  sum : ∀ k < N, S (k + 1) = S k + k.totient
  quot : ∀ k < N, k * G (k + 1) ≤ k * G k + W * k.totient
  disc : ∀ k < N, 0 < k → HasDiscrepancy k (((E (k + 1) : ℚ) - E k) / W)

variable {W N : ℕ} {S G E : ℕ → ℕ}

theorem IsTable.sum_slope_le (h : IsTable W N S G E) {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hN : s + q ≤ N) :
    (S s : ℚ) / (s * (s + q)) + ((G (s + q) : ℚ) - G s) / (W * q) -
      ((S (s + q) : ℚ) - S s) / (q * (s + q)) ≤ ∑ k ∈ Finset.Ico 1 (s + q), slope q s k := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  -- both parts, by induction on the upper end
  have low : ∀ i, 1 ≤ i → i ≤ s →
      ∑ k ∈ Finset.Ico 1 i, slope q s k = (S i : ℚ) / (s * (s + q)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have := h.sum 0 (by omega)
      simp [this, h.zero]
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast hi
      have hle : (i / s : ℚ) ≤ 1 := by
        rw [div_le_one hs']; exact_mod_cast (by omega : i ≤ s)
      rw [Finset.sum_Ico_succ_top hi, ih (by omega), h.sum i (by omega), slope, min_eq_right hle]
      push_cast
      field_simp
      ring
  have high : ∀ i, s ≤ i → i ≤ s + q →
      (S s : ℚ) / (s * (s + q)) + ((G i : ℚ) - G s) / (W * q) -
        ((S i : ℚ) - S s) / (q * (s + q)) ≤ ∑ k ∈ Finset.Ico 1 i, slope q s k := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [low s hs le_rfl]; simp
    | succ i hi ih =>
      intro his
      have hi' : (0 : ℚ) < i := by exact_mod_cast (by omega : 0 < i)
      have hle : 1 ≤ (i / s : ℚ) := by
        rw [one_le_div hs']; exact_mod_cast hi
      rw [Finset.sum_Ico_succ_top (by omega), slope, min_eq_left hle, h.sum i (by omega)]
      have h1 := ih (by omega)
      have h2 : (i : ℚ) * G (i + 1) ≤ i * G i + W * i.totient := by
        exact_mod_cast h.quot i (by omega)
      have h3 : ((G (i + 1) : ℚ) - G i) / (W * q) ≤ i.totient / i / q := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h4 : (1 - i / (s + q) : ℚ) * (i.totient / i) / q =
          i.totient / i / q - i.totient / (q * (s + q)) := by field_simp
      rw [h4]
      push_cast
      have h5 : ((G (i + 1) : ℚ) - G s) / (W * q) =
          ((G i : ℚ) - G s) / (W * q) + ((G (i + 1) : ℚ) - G i) / (W * q) := by ring
      have h6 : ((S i : ℚ) + i.totient - S s) / (q * (s + q)) =
          ((S i : ℚ) - S s) / (q * (s + q)) + i.totient / (q * (s + q)) := by ring
      rw [h5, h6]
      linarith
  exact high (s + q) (by omega) le_rfl

theorem IsTable.sum_disc (h : IsTable W N S G E) {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.Ico 1 i, (((E (k + 1) : ℚ) - E k) / W) ≤ (E i : ℚ) / W := by
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  have : ∑ k ∈ Finset.Ico 1 i, (((E (k + 1) : ℚ) - E k) / W) = ((E i : ℚ) - E 1) / W := by
    rw [← Finset.sum_div, Finset.sum_Ico_sub (fun k => (E k : ℚ)) hi]
  rw [this]
  gcongr
  have : (0 : ℚ) ≤ E 1 := by positivity
  linarith

/-- The bound for `(q, s)` at `M`, in whole numbers. -/
def goodAt (W N : ℕ) (S G E : ℕ → ℕ) (M q s : ℕ) : Bool :=
  let c := s * (s + q)
  let P := W * q * c
  let A := W * (s + q) * S s + c * G (s + q)
  let B := c * G s + W * s * S (s + q)
  Nat.ble 1 s && (Nat.ble (s + q) N && (Nat.ble (s + 1) M && (Nat.ble (P + 4 * B) (4 * A) &&
    Nat.blt ((M + 2) * P + 4 * (E (s + q) * (q * c)) + 4 * B * M) (4 * P + 4 * A * M))))

theorem IsTable.isGood_of_goodAt (h : IsTable W N S G E) {M m q s : ℕ} (hq : 0 < q)
    (hg : goodAt W N S G E M q s = true) (hMm : M ≤ m) : IsGood q s m ∧ s < m := by
  simp only [goodAt, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hg
  obtain ⟨hs, hN, hsM, h1, h2⟩ := hg
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hW : (0 : ℚ) < W := by exact_mod_cast h.pos
  have hsl := h.sum_slope_le hq hs hN
  have hE := h.sum_disc (i := s + q) (by omega)
  set P : ℚ := W * q * (s * (s + q)) with hP
  have hP0 : 0 < P := by positivity
  set A : ℚ := W * (s + q) * S s + s * (s + q) * G (s + q) with hA
  set B : ℚ := s * (s + q) * G s + W * s * S (s + q) with hB
  have e : (S s : ℚ) / (s * (s + q)) + ((G (s + q) : ℚ) - G s) / (W * q) -
      ((S (s + q) : ℚ) - S s) / (q * (s + q)) = (A - B) / P := by
    rw [hA, hB, hP]; field_simp; ring
  rw [e] at hsl
  have h1' : P + 4 * B ≤ 4 * A := by rw [hP, hA, hB]; exact_mod_cast h1
  have h2' : (M + 2) * P + 4 * (E (s + q) * (q * (s * (s + q)))) + 4 * B * M <
      4 * P + 4 * A * M := by rw [hP, hA, hB]; exact_mod_cast h2
  have h3 : (E (s + q) : ℚ) / W = E (s + q) * (q * (s * (s + q))) / P := by
    rw [hP]; field_simp
  have h4 : 1 / 4 ≤ (A - B) / P := by rw [div_le_div_iff₀ (by norm_num) hP0]; linarith
  refine ⟨isGood_of_le _ (Finset.Ico 1 (s + q))
    (fun k hk => h.disc k (by have := Finset.mem_Ico.1 hk; omega) (Finset.mem_Ico.1 hk).1)
    (fun k hk => (Finset.mem_Ico.1 hk).1) hq hs (h4.trans hsl) ?_ hMm, by omega⟩
  have h5 : (M + 2 : ℚ) < 4 * (1 + (A - B) / P * M - E (s + q) / W) := by
    rw [h3]
    have : 4 * (1 + (A - B) / P * M - E (s + q) * (q * (s * (s + q))) / P) =
        (4 * P + 4 * A * M - 4 * B * M - 4 * (E (s + q) * (q * (s * (s + q))))) / P := by
      field_simp
      ring
    rw [this, lt_div_iff₀ hP0]
    linarith
  have h6 : (A - B) / P * M ≤ (∑ k ∈ Finset.Ico 1 (s + q), slope q s k) * M :=
    mul_le_mul_of_nonneg_right hsl (by positivity)
  linarith

/-- For a half-width `h / 2` around the middle, one of the three choices of `s` is good. -/
def coveredAt (W N : ℕ) (S G E : ℕ → ℕ) (M q h : ℕ) : Bool :=
  goodAt W N S G E M q ((h - 3 * q) / 2) || (goodAt W N S G E M q ((h - q + (q - h)) / 2) ||
    goodAt W N S G E M q ((h + q) / 2))

/-- All half-widths `(q % 2 + 2 i) / 2` with `i < n`. -/
def rowCheck (W N : ℕ) (S G E : ℕ → ℕ) (M q : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => coveredAt W N S G E M q (q % 2 + 2 * i) && rowCheck W N S G E M q i

/-- All `q` from `1` to `n`. -/
def blockCheck (W N : ℕ) (S G E : ℕ → ℕ) (M M' Q : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => rowCheck W N S G E M (q + 1) (M' / (Q + 1) + 1) && blockCheck W N S G E M M' Q q

theorem coveredAt_of_rowCheck {M q : ℕ} : ∀ {n : ℕ}, rowCheck W N S G E M q n = true →
    ∀ i < n, coveredAt W N S G E M q (q % 2 + 2 * i) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [rowCheck, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact coveredAt_of_rowCheck h.2 i h1
    · exact h.1

theorem rowCheck_of_blockCheck {M M' Q : ℕ} : ∀ {n : ℕ}, blockCheck W N S G E M M' Q n = true →
    ∀ q, 0 < q → q ≤ n → rowCheck W N S G E M q (M' / (Q + 1) + 1) = true
  | 0, _, _, h0, hi => absurd h0 (by omega)
  | n + 1, h, q, h0, hq => by
    rw [blockCheck, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hq with h1 | rfl
    · exact rowCheck_of_blockCheck h.2 q h0 h1
    · exact h.1

/-- **A checked block**: every `m` from `M` to `M'` and every `a` has a shift with enough cuts. -/
theorem enough_of_blockCheck (h : IsTable W N S G E) {M M' Q m : ℕ} (hQ : 0 < Q)
    (hc : blockCheck W N S G E M M' Q Q = true) (h1 : M ≤ m) (h2 : m ≤ M') (hm : 0 < m) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  refine exists_shift_of_isGood hm hQ (fun q hq hqQ r hr => ?_) a
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg (2 * r + 3 * q))
  rw [hw] at hr
  have hr' : w * (Q + 1) ≤ 2 * M' := by
    have : w * (Q + 1) ≤ 2 * m := by exact_mod_cast hr
    omega
  have hpar : w % 2 = q % 2 := by
    rcases abs_cases (2 * r + 3 * (q : ℤ)) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  have hi : w / 2 < M' / (Q + 1) + 1 := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
    have : w / 2 * (Q + 1) * 2 ≤ w * (Q + 1) := by
      rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self w 2)
    omega
  have hcov := coveredAt_of_rowCheck (rowCheck_of_blockCheck hc q hq hqQ) _ hi
  rw [show q % 2 + 2 * (w / 2) = w by omega, coveredAt, Bool.or_eq_true, Bool.or_eq_true] at hcov
  have pack : ∀ {s : ℕ}, goodAt W N S G E M q s = true → 0 < s ∧ IsGood q s m ∧ s < m :=
    fun {s} hs => ⟨by
      simp only [goodAt, Bool.and_eq_true, Nat.ble_eq] at hs; exact hs.1,
      h.isGood_of_goodAt hq hs h1⟩
  rcases abs_cases (2 * r + 3 * (q : ℤ)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hw] at e <;>
    rcases hcov with hg | hg | hg <;> obtain ⟨hs0, hs1, hs2⟩ := pack hg
  · exact ⟨0, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · rcases le_total q w with hqw | hqw
    · exact ⟨1, by omega, _, hs2, hs1, .inl (by push_cast [Nat.cast_sub hqw]; omega)⟩
    · exact ⟨0, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
  · exact ⟨2, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · exact ⟨2, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
  · rcases le_total q w with hqw | hqw
    · exact ⟨1, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩
    · exact ⟨2, by omega, _, hs2, hs1, .inl (by push_cast; omega)⟩
  · exact ⟨0, by omega, _, hs2, hs1, .inr (by push_cast; omega)⟩

/-! ### Checking a table -/

/-- With `f` for `φ(k)`: goes through `t = i, i + 1, …`, with `c` the number of integers below `t` prime to `k`,
`hi` and `lo` bounds for `t f - k c` and `k c - t f`. At the end, `c` must be `f`, and `k e` large enough. -/
def discLoop (W k f e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, hi, lo => Nat.beq c f && Nat.ble (W * (f + hi + lo)) (k * e)
  | n + 1, t, c, hi, lo =>
    discLoop W k f e n (t + 1) (bif Nat.beq (Nat.gcd k t) 1 then c + 1 else c)
      (Nat.max hi (t * f - k * c)) (Nat.max lo (k * c - t * f))

/-- The check for one `k`: `f = φ(k)`, and `e / W` is a discrepancy. -/
def discCheck (W k f e : ℕ) : Bool := discLoop W k f e k 0 0 0 0

theorem discLoop_spec {k f e : ℕ} : ∀ {n t c hi lo : ℕ}, c = Nat.count (Nat.Coprime k) t →
    (∀ i < t, i * f ≤ k * Nat.count (Nat.Coprime k) i + hi ∧
      k * Nat.count (Nat.Coprime k) i ≤ i * f + lo) →
    discLoop W k f e n t c hi lo = true →
    Nat.count (Nat.Coprime k) (t + n) = f ∧ ∃ hi lo : ℕ, W * (f + hi + lo) ≤ k * e ∧
      ∀ i < t + n, i * f ≤ k * Nat.count (Nat.Coprime k) i + hi ∧
        k * Nat.count (Nat.Coprime k) i ≤ i * f + lo
  | 0, t, c, hi, lo, hc, hb, h => by
    simp only [discLoop, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨by rw [add_zero, ← hc]; exact h.1, hi, lo, h.2, hb⟩
  | n + 1, t, c, hi, lo, hc, hb, h => by
    have := discLoop_spec (n := n) (t := t + 1) (hi := Nat.max hi (t * f - k * c))
      (lo := Nat.max lo (k * c - t * f)) ?_ ?_ h
    · rwa [show t + 1 + n = t + (n + 1) by omega] at this
    · rw [Nat.count_succ, ← hc]
      by_cases hk : Nat.Coprime k t
      · have h1 : Nat.beq (Nat.gcd k t) 1 = true := by rw [Nat.beq_eq]; exact hk
        rw [h1]; simp [hk]
      · have h1 : Nat.beq (Nat.gcd k t) 1 = false := by
          rw [Bool.eq_false_iff]; exact fun h => hk (Nat.eq_of_beq_eq_true h)
        rw [h1]; simp [hk]
    · intro i hi'
      have m1 : hi ≤ Nat.max hi (t * f - k * c) := Nat.le_max_left _ _
      have m2 : t * f - k * c ≤ Nat.max hi (t * f - k * c) := Nat.le_max_right _ _
      have m3 : lo ≤ Nat.max lo (k * c - t * f) := Nat.le_max_left _ _
      have m4 : k * c - t * f ≤ Nat.max lo (k * c - t * f) := Nat.le_max_right _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h1 | rfl
      · have := hb i h1
        exact ⟨by omega, by omega⟩
      · rw [← hc]; exact ⟨by omega, by omega⟩

theorem of_discCheck {k f e : ℕ} (hW : 0 < W) (hk : 0 < k) (h : discCheck W k f e = true) :
    k.totient = f ∧ HasDiscrepancy k (e / W : ℚ) := by
  obtain ⟨h1, hi, lo, h2, h3⟩ := discLoop_spec (by simp) (by simp) h
  rw [zero_add] at h1 h3
  have hφ : k.totient = f := by
    rw [← h1, Nat.count_eq_card_filter_range]; rfl
  refine ⟨hφ, hasDiscrepancy_of_defect (lo := -lo) (hi := hi) hk (fun n hn => ?_) ?_⟩
  · have := h3 n hn
    unfold defect
    rw [hφ]
    zify at this
    constructor <;> linarith [this.1, this.2]
  · have hW' : (0 : ℚ) < W := by exact_mod_cast hW
    rw [hφ, ← mul_div_assoc, le_div_iff₀ hW']
    push_cast
    have : (W * (f + hi + lo) : ℚ) ≤ k * e := by exact_mod_cast h2
    linarith

/-- The check of all rows `k < n` of a table. -/
def tableCheck (W : ℕ) (S G E : ℕ → ℕ) : ℕ → Bool
  | 0 => Nat.ble 1 W && Nat.beq (S 0) 0
  | 1 => Nat.ble 1 W && (Nat.beq (S 0) 0 && Nat.beq (S 1) 0)
  | k + 2 => discCheck W (k + 1) (S (k + 2) - S (k + 1)) (E (k + 2) - E (k + 1)) &&
    (Nat.ble (S (k + 1)) (S (k + 2)) && (Nat.ble (E (k + 1)) (E (k + 2)) &&
    (Nat.ble ((k + 1) * G (k + 2)) ((k + 1) * G (k + 1) + W * (S (k + 2) - S (k + 1))) &&
      tableCheck W S G E (k + 1))))

theorem isTable_of_tableCheck : ∀ {N : ℕ}, tableCheck W S G E N = true → IsTable W N S G E
  | 0, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨h.1, h.2, by simp, by simp, by simp⟩
  | 1, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_, fun k hk h0 => absurd h0 (by omega)⟩
    · obtain rfl : k = 0 := by omega
      simp [h2, h3]
    · obtain rfl : k = 0 := by omega
      simp
  | n + 2, h => by
    simp only [tableCheck, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have ih := isTable_of_tableCheck h5
    obtain ⟨hf, hd⟩ := of_discCheck ih.pos (Nat.succ_pos n) h1
    refine ⟨ih.pos, ih.zero, fun k hk => ?_, fun k hk => ?_, fun k hk h0 => ?_⟩ <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact ih.sum k hk'
    · rw [hf]
      change S (n + 2) = S (n + 1) + (S (n + 2) - S (n + 1))
      omega
    · exact ih.quot k hk'
    · rw [hf]; exact h4
    · exact ih.disc k hk' h0
    · rwa [Nat.cast_sub h3] at hd

end CyclicCut
