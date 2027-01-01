module

public import MusicConjectures.Paths.ClassWalks

/-!
# A stretch of a closed walk modulo a subgroup, walked the other way

`K` is a subgroup of a commutative group `A`, and `q` is a closed walk modulo `K`
(`ClassWalks.Walk`): it meets each class once in `d` steps and is then moved by `t`. Take two places
`i < j` of one round. The walk that goes from the place `i` to the class of the place `j`, back
along the old walk to the class of the place `i + 1`, then to the class of the place `j + 1` and on
as before, is a closed walk modulo `K` again, whatever the elements of `K` by which the stretch and
the end are moved. This is the exchange of two edges of a Hamilton cycle for two others, seen on the
classes.

* `ClassWalks.switch`: the new walk. Its stretch is moved by `κ` and its end by `κ'`.
* **`ClassWalks.Walk.switch`**: it is a closed walk modulo `K`, moved by `t + κ'` after one round.
* `ClassWalks.rung`: an edge and its copies moved by the elements of `K`.
* **`ClassWalks.Walk.lift_switch`**: the lift of the new walk is the lift of the old one, without
  the copies of the two edges `i, i + 1` and `j, j + 1`, with the copies of the two new edges.

So the move after one round, which decides into how many cycles the lift falls, changes by an
element of `K` that is read on the two new edges.

To lift Hamilton cycles of a quotient is the method of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace ClassWalks

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {t κ κ' : A} {d : ℕ} {q : ℤ → A}
  {i j : ℤ}

/-- The place of the old walk whose class the new walk meets at the place `r` of a round. -/
def turned (i j r : ℤ) : ℤ := if r ≤ i then r else if r ≤ j then i + 1 + j - r else r

/-- The element of `K` by which the new walk is moved at the place `r` of a round. -/
def moved (i j : ℤ) (κ κ' : A) (r : ℤ) : A := if r ≤ i then 0 else if r ≤ j then κ else κ'

/-- The walk `q` with the stretch from `i + 1` to `j` walked the other way and moved by `κ`, and
the places after `j` moved by `κ'`. -/
def switch (q : ℤ → A) (d : ℕ) (i j : ℤ) (κ κ' t : A) (m : ℤ) : A :=
  q (turned i j (m % d)) + moved i j κ κ' (m % d) + (m / d) • (t + κ')

theorem turned_turned (r : ℤ) : turned i j (turned i j r) = r := by
  unfold turned; split_ifs <;> omega

theorem turned_mem (hi : 0 ≤ i) (hj : j < d) {r : ℤ} (h0 : 0 ≤ r) (hr : r < d) :
    0 ≤ turned i j r ∧ turned i j r < d := by
  unfold turned; split_ifs <;> omega

theorem moved_mem (hκ : κ ∈ K) (hκ' : κ' ∈ K) (r : ℤ) : moved i j κ κ' r ∈ K := by
  unfold moved; split_ifs
  exacts [K.zero_mem, hκ, hκ']

/-- An edge from `y` to `y'` and its copies moved by the elements of `K`. -/
def rung (K : AddSubgroup A) (y y' : A) : SimpleGraph A :=
  fromRel fun x x' => ∃ k ∈ K, x = y + k ∧ x' = y' + k

theorem switch_of_le (hij : i < j) (hj : j < d) {r : ℤ} (h0 : 0 ≤ r) (h1 : r ≤ i) :
    ClassWalks.switch q d i j κ κ' t r = q r := by
  have e1 : r % d = r := Int.emod_eq_of_lt h0 (by omega)
  have e2 : r / d = 0 := Int.ediv_eq_zero_of_lt h0 (by omega)
  simp [ClassWalks.switch, e1, e2, turned, moved, h1]

theorem switch_of_mid (hi : 0 ≤ i) (hj : j < d) {r : ℤ} (h1 : i < r) (h2 : r ≤ j) :
    ClassWalks.switch q d i j κ κ' t r = q (i + 1 + j - r) + κ := by
  have e1 : r % d = r := Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : r / d = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [ClassWalks.switch, e1, e2, turned, moved, not_le.2 h1, h2]

namespace Walk

variable (W : Walk K d q t)
include W

/-- A place and the place of the same class in the first round. -/
theorem sub_emod_mem (l : ℤ) : q l - q (l % d) ∈ K := by
  have h := W.shift_mul (l / d) (l % d)
  rw [show l % d + l / d * d = l by have := Int.emod_add_mul_ediv l d; lia] at h
  rw [h, add_sub_cancel_left]
  exact K.zsmul_mem W.mem _

theorem switch_sub_mem (hκ : κ ∈ K) (hκ' : κ' ∈ K) (m : ℤ) :
    ClassWalks.switch q d i j κ κ' t m - q (turned i j (m % d)) ∈ K := by
  rw [ClassWalks.switch, add_assoc, add_sub_cancel_left]
  exact K.add_mem (moved_mem hκ hκ' _) (K.zsmul_mem (K.add_mem W.mem hκ') _)

/-- **The walk with a stretch walked the other way is a closed walk modulo `K`.** -/
theorem switch (hi : 0 ≤ i) (hij : i < j) (hj : j < d) (hκ : κ ∈ K) (hκ' : κ' ∈ K) :
    Walk K d (ClassWalks.switch q d i j κ κ' t) (t + κ') where
  mem := K.add_mem W.mem hκ'
  shift := fun m => by
    have d0 : (d : ℤ) ≠ 0 := by omega
    have h1 : (m + d) % d = m % d := Int.add_emod_right _ _
    have h2 : (m + d) / d = m / d + 1 := by
      have := Int.add_mul_ediv_right m 1 d0
      rwa [one_mul] at this
    rw [ClassWalks.switch, ClassWalks.switch, h1, h2, add_smul, one_smul]
    abel
  surj := fun x => by
    have d0 : (0 : ℤ) < d := by omega
    obtain ⟨l, hl⟩ := W.surj x
    have h0 := Int.emod_nonneg l d0.ne'
    have h1 := Int.emod_lt_of_pos l d0
    obtain ⟨h2, h3⟩ := turned_mem hi hj h0 h1
    refine ⟨turned i j (l % d), ?_⟩
    have h4 := W.switch_sub_mem (i := i) (j := j) hκ hκ' (turned i j (l % d))
    rw [Int.emod_eq_of_lt h2 h3, turned_turned] at h4
    have := K.sub_mem (K.add_mem hl (W.sub_emod_mem l)) h4
    convert this using 1
    abel
  inj := fun {m m'} h => by
    have d0 : (0 : ℤ) < d := by omega
    have h0 := Int.emod_nonneg m d0.ne'
    have h1 := Int.emod_lt_of_pos m d0
    have h0' := Int.emod_nonneg m' d0.ne'
    have h1' := Int.emod_lt_of_pos m' d0
    obtain ⟨h2, h3⟩ := turned_mem hi hj h0 h1
    obtain ⟨h2', h3'⟩ := turned_mem hi hj h0' h1'
    have h4 : q (turned i j (m % d)) - q (turned i j (m' % d)) ∈ K := by
      have := K.add_mem (K.sub_mem h (W.switch_sub_mem (i := i) (j := j) hκ hκ' m))
        (W.switch_sub_mem (i := i) (j := j) hκ hκ' m')
      convert this using 1
      abel
    have h5 := Int.eq_zero_of_abs_lt_dvd (W.inj h4) (abs_lt.2 ⟨by omega, by omega⟩)
    have h6 : m % d = m' % d := by
      have := congrArg (turned i j) (sub_eq_zero.1 h5)
      rwa [turned_turned, turned_turned] at this
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h6)

/-- A place of a walk and the next one, named in the first round. -/
theorem exists_round {x x' : A} (d0 : 0 < d) (h : ∃ m, ∃ k ∈ K, x = q m + k ∧ x' = q (m + 1) + k) :
    ∃ r : ℤ, 0 ≤ r ∧ r < d ∧ ∃ k ∈ K, x = q r + k ∧ x' = q (r + 1) + k := by
  obtain ⟨m, k, hk, rfl, rfl⟩ := h
  have d0' : (d : ℤ) ≠ 0 := by omega
  have e : m % d + m / d * d = m := by have := Int.emod_add_mul_ediv m d; lia
  have h1 := W.shift_mul (m / d) (m % d)
  have h2 := W.shift_mul (m / d) (m % d + 1)
  rw [e] at h1
  rw [show m % d + 1 + m / d * d = m + 1 by lia] at h2
  refine ⟨m % d, Int.emod_nonneg m d0', Int.emod_lt_of_pos m (by omega), (m / d) • t + k,
    K.add_mem (K.zsmul_mem W.mem _) hk, ?_, ?_⟩
  · rw [h1, add_assoc]
  · rw [h2, add_assoc]

/-- The copies of an edge of the walk hold no other edge of it. -/
theorem not_rung_adj (hd : 3 ≤ d) {r l : ℤ} (h : ¬ (d : ℤ) ∣ r - l) {k : A} (hk : k ∈ K) :
    ¬ (rung K (q l) (q (l + 1))).Adj (q r + k) (q (r + 1) + k) := by
  rw [rung, fromRel_adj]
  rintro ⟨-, ⟨k', hk', h1, -⟩ | ⟨k', hk', h1, h2⟩⟩
  · exact h (W.inj (by
      rw [sub_eq_sub_iff_add_eq_add.2 (h1.trans (add_comm _ _))]; exact K.sub_mem hk' hk))
  · have h3 := W.inj (i := r + 1) (j := l) (by
      rw [sub_eq_sub_iff_add_eq_add.2 (h1.trans (add_comm _ _))]; exact K.sub_mem hk' hk)
    have h4 := W.inj (i := r) (j := l + 1) (by
      rw [sub_eq_sub_iff_add_eq_add.2 (h2.trans (add_comm _ _))]; exact K.sub_mem hk' hk)
    have h5 : (d : ℤ) ∣ 2 := by
      have := Int.dvd_sub h3 h4
      rwa [show r + 1 - l - (r - (l + 1)) = 2 by ring] at this
    have := Int.le_of_dvd (by omega) h5
    omega

theorem switch_of_gt (hi : 0 ≤ i) (hij : i < j) {r : ℤ} (h1 : j < r) (h2 : r ≤ d) :
    ClassWalks.switch q d i j κ κ' t r = q r + κ' := by
  rcases h2.lt_or_eq with h2 | rfl
  · have e1 : r % d = r := Int.emod_eq_of_lt (by omega) h2
    have e2 : r / d = 0 := Int.ediv_eq_zero_of_lt (by omega) h2
    simp [ClassWalks.switch, e1, e2, turned, moved, not_le.2 (hij.trans h1), not_le.2 h1]
  · have e1 : (d : ℤ) % d = 0 := Int.emod_self
    have e2 : (d : ℤ) / d = 1 := Int.ediv_self (by omega)
    have e3 := W.shift 0
    rw [zero_add] at e3
    simp [ClassWalks.switch, e1, e2, turned, moved, hi, e3, add_assoc]

/-- **The lift of the walk with a stretch walked the other way**: the old lift, without the copies
of the edges after the places `i` and `j`, with the copies of the two new edges. -/
theorem lift_switch (hd : 3 ≤ d) (hi : 0 ≤ i) (hij : i < j) (hj : j < d) (hκ : κ ∈ K)
    (hκ' : κ' ∈ K) :
    lift K (ClassWalks.switch q d i j κ κ' t) =
      (lift K q \ (rung K (q i) (q (i + 1)) ⊔ rung K (q j) (q (j + 1)))) ⊔
        (rung K (q i) (q j + κ) ⊔ rung K (q (i + 1) + κ) (q (j + 1) + κ')) := by
  have W' := W.switch hi hij hj hκ hκ'
  have nd : ∀ {r l : ℤ}, 0 ≤ r → r < d → 0 ≤ l → l < d → r ≠ l → ¬ (d : ℤ) ∣ r - l :=
    fun h1 h2 h3 h4 h5 h6 => h5 (sub_eq_zero.1
      (Int.eq_zero_of_abs_lt_dvd h6 (abs_lt.2 ⟨by omega, by omega⟩)))
  have no : ∀ {r : ℤ} {k : A}, 0 ≤ r → r < d → r ≠ i → r ≠ j → k ∈ K →
      ¬ (rung K (q i) (q (i + 1)) ⊔ rung K (q j) (q (j + 1))).Adj (q r + k) (q (r + 1) + k) := by
    intro r k h1 h2 h3 h4 hk
    rw [sup_adj, not_or]
    exact ⟨W.not_rung_adj hd (nd h1 h2 hi (by omega) h3) hk,
      W.not_rung_adj hd (nd h1 h2 (by omega) hj h4) hk⟩
  -- an edge of the new walk
  have key : ∀ x x' : A, x ≠ x' →
      (∃ m, ∃ k ∈ K, x = ClassWalks.switch q d i j κ κ' t m + k ∧
        x' = ClassWalks.switch q d i j κ κ' t (m + 1) + k) →
      ((lift K q \ (rung K (q i) (q (i + 1)) ⊔ rung K (q j) (q (j + 1)))) ⊔
        (rung K (q i) (q j + κ) ⊔ rung K (q (i + 1) + κ) (q (j + 1) + κ'))).Adj x x' := by
    intro x x' ne h
    obtain ⟨r, h1, h2, k, hk, rfl, rfl⟩ := W'.exists_round (by omega) h
    rw [sup_adj, sdiff_adj, sup_adj]
    rcases lt_trichotomy r i with h3 | rfl | h3
    · rw [switch_of_le hij hj h1 h3.le, switch_of_le hij hj (by omega) (by omega)] at ne ⊢
      exact Or.inl ⟨by rw [lift, fromRel_adj]; exact ⟨ne, Or.inl ⟨r, k, hk, rfl, rfl⟩⟩,
        no h1 h2 h3.ne (by omega) hk⟩
    · rw [switch_of_le hij hj h1 le_rfl, switch_of_mid hi hj (by omega) (by omega),
        show r + 1 + j - (r + 1) = j by ring] at ne ⊢
      exact Or.inr (Or.inl (by rw [rung, fromRel_adj]; exact ⟨ne, Or.inl ⟨k, hk, rfl, rfl⟩⟩))
    rcases lt_trichotomy r j with h4 | rfl | h4
    · rw [switch_of_mid hi hj h3 h4.le, switch_of_mid hi hj (by omega) (by omega),
        show i + 1 + j - r = i + j - r + 1 by ring,
        show i + 1 + j - (r + 1) = i + j - r by ring, add_assoc, add_assoc] at ne ⊢
      refine Or.inl ⟨?_, fun h => ?_⟩
      · rw [lift, fromRel_adj]
        exact ⟨ne, Or.inr ⟨i + j - r, κ + k, K.add_mem hκ hk, rfl, rfl⟩⟩
      · exact no (r := i + j - r) (by omega) (by omega) (by omega) (by omega) (K.add_mem hκ hk)
          (SimpleGraph.Adj.symm h)
    · rw [switch_of_mid hi hj h3 le_rfl, W.switch_of_gt hi hij (by omega) (by omega),
        show i + 1 + r - r = i + 1 by ring] at ne ⊢
      exact Or.inr (Or.inr (by rw [rung, fromRel_adj]; exact ⟨ne, Or.inl ⟨k, hk, rfl, rfl⟩⟩))
    · rw [W.switch_of_gt hi hij h4 h2.le, W.switch_of_gt hi hij (by omega) (by omega), add_assoc,
        add_assoc] at ne ⊢
      exact Or.inl ⟨by
        rw [lift, fromRel_adj]; exact ⟨ne, Or.inl ⟨r, κ' + k, K.add_mem hκ' hk, rfl, rfl⟩⟩,
        no h1 h2 (by omega) h4.ne' (K.add_mem hκ' hk)⟩
  -- an old edge that is kept
  have old : ∀ x x' : A, x ≠ x' → (∃ m, ∃ k ∈ K, x = q m + k ∧ x' = q (m + 1) + k) →
      ¬ (rung K (q i) (q (i + 1)) ⊔ rung K (q j) (q (j + 1))).Adj x x' →
      (lift K (ClassWalks.switch q d i j κ κ' t)).Adj x x' := by
    intro x x' ne h hn
    obtain ⟨r, h1, h2, k, hk, rfl, rfl⟩ := W.exists_round (by omega) h
    have ri : r ≠ i := by
      rintro rfl
      exact hn (Or.inl (by rw [rung, fromRel_adj]; exact ⟨ne, Or.inl ⟨k, hk, rfl, rfl⟩⟩))
    have rj : r ≠ j := by
      rintro rfl
      exact hn (Or.inr (by rw [rung, fromRel_adj]; exact ⟨ne, Or.inl ⟨k, hk, rfl, rfl⟩⟩))
    rw [lift, fromRel_adj]
    refine ⟨ne, ?_⟩
    rcases lt_or_gt_of_ne ri with h3 | h3
    · exact Or.inl ⟨r, k, hk, by rw [switch_of_le hij hj h1 h3.le],
        by rw [switch_of_le hij hj (by omega) (by omega)]⟩
    rcases lt_or_gt_of_ne rj with h4 | h4
    · refine Or.inr ⟨i + j - r, k - κ, K.sub_mem hk hκ, ?_, ?_⟩
      · rw [switch_of_mid hi hj (by omega) (by omega),
          show i + 1 + j - (i + j - r) = r + 1 by ring]
        abel
      · rw [switch_of_mid hi hj (by omega) (by omega),
          show i + 1 + j - (i + j - r + 1) = r by ring]
        abel
    · refine Or.inl ⟨r, k - κ', K.sub_mem hk hκ', ?_, ?_⟩
      · rw [W.switch_of_gt hi hij h4 h2.le]
        abel
      · rw [W.switch_of_gt hi hij (by omega) (by omega)]
        abel
  ext x x'
  constructor
  · intro h
    have h' := h
    rw [lift, fromRel_adj] at h'
    obtain ⟨ne, h1 | h1⟩ := h'
    · exact key x x' ne h1
    · exact (key x' x ne.symm h1).symm
  · intro h
    rw [sup_adj, sdiff_adj, sup_adj] at h
    rcases h with ⟨h1, h2⟩ | h1 | h1
    · have h1' := h1
      rw [lift, fromRel_adj] at h1'
      obtain ⟨ne, h3 | h3⟩ := h1'
      · exact old x x' ne h3 h2
      · exact (old x' x ne.symm h3 fun h => h2 (SimpleGraph.Adj.symm h)).symm
    · rw [rung, fromRel_adj] at h1
      obtain ⟨ne, ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ := h1
      · rw [lift, fromRel_adj]
        exact ⟨ne, Or.inl ⟨i, k, hk, by rw [switch_of_le hij hj hi le_rfl],
          by rw [switch_of_mid hi hj (by omega) (by omega),
            show i + 1 + j - (i + 1) = j by ring]⟩⟩
      · rw [lift, fromRel_adj]
        exact ⟨ne, Or.inr ⟨i, k, hk, by rw [switch_of_le hij hj hi le_rfl],
          by rw [switch_of_mid hi hj (by omega) (by omega),
            show i + 1 + j - (i + 1) = j by ring]⟩⟩
    · rw [rung, fromRel_adj] at h1
      obtain ⟨ne, ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ := h1
      · rw [lift, fromRel_adj]
        exact ⟨ne, Or.inl ⟨j, k, hk, by
          rw [switch_of_mid hi hj hij le_rfl, show i + 1 + j - j = i + 1 by ring],
          by rw [W.switch_of_gt hi hij (by omega) (by omega)]⟩⟩
      · rw [lift, fromRel_adj]
        exact ⟨ne, Or.inr ⟨j, k, hk, by
          rw [switch_of_mid hi hj hij le_rfl, show i + 1 + j - j = i + 1 by ring],
          by rw [W.switch_of_gt hi hij (by omega) (by omega)]⟩⟩

end Walk

end ClassWalks
