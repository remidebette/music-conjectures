module

public import KnownResults.Combinatorics.Graph.CutSelection
public import Mathlib.Data.List.GetD

/-!
# Enough cuts for small moduli, from a table

A table of lower bounds of the number of cuts, one packed row for each modulus, is checked against the
recurrence `CyclicCut.cutCount_add_le`. Only the first half of a row is kept; the reflection
`CyclicCut.cutCount_reflect` gives the other half. An entry `0` claims nothing, so that only the entries that
serve are checked, and a table can be checked in several parts.

* `CyclicCut.of_checkFrom`: a checked part of the table holds lower bounds, and gives enough cuts for its moduli.

**Source.** The recurrence is Lemma 3.3 (p. 6) of J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton
cycles in generalized dihedral Cayley graphs and digraphs", preprint,
[arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3), who also check the small moduli by computer.
-/

@[expose] public section

namespace CyclicCut

/-- Digit `a` in base 1024. -/
def digit (r a : ℕ) : ℕ := Nat.mod (Nat.shiftRight r (Nat.mul 10 a)) 1024

/-- Entry `a` of row `n`, from the row's first half. -/
def half (r n a : ℕ) : ℕ := digit r (bif Nat.blt (Nat.mul 2 a) n then a else Nat.sub (Nat.sub n 1) a)

/-- Entry `a` of row `m` may be `e`, from the row `d` of `m - a` and the row `u` of `a + 1`. -/
def entryCheck (m a u d e : ℕ) : Bool :=
  Nat.ble (Nat.add e (bif Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 then 1 else 0))
    (Nat.add (half d (Nat.sub m a) a) (half u (Nat.add a 1) (Nat.mod m (Nat.add a 1))))

/-- Entries `a, a + 1, …` of row `m`, packed in `s`, follow from the recurrence; an entry `0` claims nothing.
`up` holds the rows `a + 1, a + 2, …` and `down` the rows `m - a, m - a - 1, …`. Written with the recursor of lists,
which the kernel unfolds in half the time of a definition by pattern matching. -/
def checkRow (m : ℕ) (up : List ℕ) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool) (fun _ _ s => Nat.beq s 0)
    (fun u _ ih down a s =>
      List.rec (motive := fun _ => Bool) (Nat.beq s 0)
        (fun d down' _ =>
          bif Nat.beq (Nat.mod s 1024) 0 then ih down' (Nat.succ a) (Nat.shiftRight s 10) else
          bif entryCheck m a u d (Nat.mod s 1024) then ih down' (Nat.succ a) (Nat.shiftRight s 10) else
          false) down) up

theorem checkRow_cons {m u d a s : ℕ} {up down : List ℕ}
    (h : checkRow m (u :: up) (d :: down) a s = true) :
    (Nat.mod s 1024 = 0 ∨ entryCheck m a u d (Nat.mod s 1024) = true) ∧
      checkRow m up down (a + 1) (Nat.shiftRight s 10) = true := by
  change (bif Nat.beq (Nat.mod s 1024) 0 then checkRow m up down (a + 1) (Nat.shiftRight s 10) else
    bif entryCheck m a u d (Nat.mod s 1024) then checkRow m up down (a + 1) (Nat.shiftRight s 10) else
    false) = true at h
  cases h1 : Nat.beq (Nat.mod s 1024) 0
  · rw [h1, Bool.cond_false] at h
    cases h2 : entryCheck m a u d (Nat.mod s 1024)
    · rw [h2, Bool.cond_false] at h; exact absurd h Bool.false_ne_true
    · rw [h2, Bool.cond_true] at h; exact ⟨.inr rfl, h⟩
  · rw [h1, Bool.cond_true] at h
    exact ⟨.inl (Nat.eq_of_beq_eq_true h1), h⟩

/-- Entry `a` of row `r` is more than `t / 4`. -/
def more (r t a : ℕ) : Bool := Nat.blt t (Nat.mul 4 (digit r a))

/-- From an entry `a` that is large enough to the middle `h`, by steps of at most three. -/
def coverRow (r t h : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, a => Nat.ble h (Nat.add a 1) ||
      bif Nat.ble (Nat.add a 3) h && more r t (Nat.add a 3) then coverRow r t h n (Nat.add a 3) else
      bif more r t (Nat.add a 2) then coverRow r t h n (Nat.add a 2) else
      more r t (Nat.add a 1) && coverRow r t h n (Nat.add a 1)

/-- The first `n` rows of `rest`, numbered from `m`. `down` holds the rows `m - 1, …, 1` and `up` the rows
`2, 3, …`. -/
def checkRows (up : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, _, [], _ => false
  | n + 1, m, r :: rest, down =>
    Nat.ble (Nat.mod r 1024) 1 && (checkRow m up down 1 (Nat.shiftRight r 10) &&
      (more r (Nat.add m (Nat.mul 2 (Nat.mod m 2))) 1 &&
        (coverRow r (Nat.add m (Nat.mul 2 (Nat.mod m 2))) (Nat.div (Nat.sub m 1) 2) m 1 &&
          checkRows up n (Nat.add m 1) rest (r :: down))))

/-- The rows `m, …, m + n - 1` of a table that starts at row 1. -/
def checkFrom (rows : List ℕ) (n m : ℕ) : Bool :=
  Nat.ble (m - 1) rows.length && checkRows rows.tail n m (rows.drop (m - 1)) (rows.take (m - 1)).reverse

/-- The first half of row `n` holds lower bounds of the number of cuts. -/
def IsRow (r n : ℕ) : Prop := ∀ a, 2 * a < n → digit r a ≤ cutCount n a

theorem digit_zero_right (r : ℕ) : digit r 0 = Nat.mod r 1024 := by
  change (r >>> (10 * 0)) % 1024 = r % 1024
  simp

theorem digit_succ (r a : ℕ) : digit r (a + 1) = digit (Nat.shiftRight r 10) a := by
  change (r >>> (10 * (a + 1))) % 1024 = (r >>> 10 >>> (10 * a)) % 1024
  rw [show 10 * (a + 1) = 10 + 10 * a by ring, Nat.shiftRight_add]

theorem digit_zero (a : ℕ) : digit 0 a = 0 := by
  change (0 >>> (10 * a)) % 1024 = 0
  simp

theorem IsRow.half_le {r n a : ℕ} (h : IsRow r n) (ha : a < n) : half r n a ≤ cutCount n a := by
  unfold half
  by_cases h1 : 2 * a < n
  · have : Nat.blt (Nat.mul 2 a) n = true := by rw [Nat.blt_eq]; exact h1
    rw [this, Bool.cond_true]
    exact h a h1
  · have : Nat.blt (Nat.mul 2 a) n = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h1
    rw [this, Bool.cond_false, ← cutCount_reflect ha]
    exact h _ (by change 2 * (n - 1 - a) < n; omega)

theorem checkRow_spec {m : ℕ} : ∀ {up down : List ℕ} {a s : ℕ}, 0 < a → checkRow m up down a s = true →
    (∀ i, a + 1 + i < m → IsRow (up.getD i 0) (a + 1 + i)) →
    (∀ i, i + a < m → IsRow (down.getD i 0) (m - a - i)) →
    ∀ i, 2 * (a + i) < m → digit s i ≤ cutCount m (a + i)
  | [], _, _, s, _, h, _, _, i, _ => by
    obtain rfl : s = 0 := Nat.eq_of_beq_eq_true h
    rw [digit_zero]; exact Nat.zero_le _
  | _ :: _, [], _, s, _, h, _, _, i, _ => by
    obtain rfl : s = 0 := Nat.eq_of_beq_eq_true h
    rw [digit_zero]; exact Nat.zero_le _
  | u :: up, d :: down, a, s, h0, h, hu, hd, i, hi => by
    replace h := checkRow_cons h
    rcases i with - | i
    · rw [digit_zero_right, add_zero]
      rcases h.1 with h1 | h1
      · rw [h1]; exact Nat.zero_le _
      rw [entryCheck, Nat.ble_eq] at h1
      have h2 : half d (m - a) a ≤ cutCount (m - a) (a % (m - a)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        exact (show IsRow d (m - a) from hd 0 (by omega)).half_le (by omega)
      have h3 : half u (a + 1) (m % (a + 1)) ≤ cutCount (a + 1) ((m - 1 - a) % (a + 1)) := by
        rcases Nat.lt_or_ge (a + 1) m with h4 | h4
        · rw [show m - 1 - a = m - (a + 1) by omega, ← Nat.mod_eq_sub_mod h4.le]
          exact (show IsRow u (a + 1) from hu 0 h4).half_le (Nat.mod_lt _ (by omega))
        · omega
      have h4 := cutCount_add_le (m := m) (a := a) (by omega)
      have h5 : (bif Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 then 1 else 0) =
          if (m + 1).Coprime (a + 1) then 1 else 0 := by
        by_cases hc : (m + 1).Coprime (a + 1)
        · have : Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 = true := by rw [Nat.beq_eq]; exact hc
          rw [ite_eq_left hc, this, Bool.cond_true]
        · have : Nat.beq (Nat.gcd (Nat.add m 1) (Nat.add a 1)) 1 = false := by
            rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hc
          rw [ite_eq_right hc, this, Bool.cond_false]
      rw [h5] at h1
      change Nat.mod s 1024 + _ ≤ half d (m - a) a + half u (a + 1) (m % (a + 1)) at h1
      omega
    · rw [digit_succ, show a + (i + 1) = a + 1 + i by ring]
      refine checkRow_spec (a := a + 1) (by omega) h.2 (fun j hj => ?_) (fun j hj => ?_) i (by omega)
      · have := hu (j + 1) (by omega)
        rwa [List.getD_cons_succ, show a + 1 + (j + 1) = a + 1 + 1 + j by ring] at this
      · have := hd (j + 1) (by omega)
        rwa [List.getD_cons_succ, show m - a - (j + 1) = m - (a + 1) - j by omega] at this

theorem coverRow_spec {r t h : ℕ} : ∀ {n a : ℕ}, coverRow r t h n a = true → more r t a = true →
    a ≤ h → ∀ b, a ≤ b → b < h →
      (more r t b = true ∨ more r t (b + 1) = true) ∨ b + 2 ≤ h ∧ more r t (b + 2) = true
  | 0, _, hc, _, _, _, _, _ => absurd hc Bool.false_ne_true
  | n + 1, a, hc, ha, hah, b, hab, hbh => by
    rw [coverRow, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have : h ≤ a + 1 := by rwa [Nat.ble_eq] at hc
      obtain rfl : b = a := by omega
      exact .inl (.inl ha)
    · cases h3 : (Nat.ble (Nat.add a 3) h && more r t (Nat.add a 3))
      · rw [h3, Bool.cond_false] at hc
        cases h2 : more r t (Nat.add a 2)
        · rw [h2, Bool.cond_false, Bool.and_eq_true] at hc
          rcases Nat.eq_or_lt_of_le hab with rfl | hb
          · exact .inl (.inl ha)
          · exact coverRow_spec hc.2 hc.1 (by change a + 1 ≤ h; omega) b hb hbh
        · rw [h2, Bool.cond_true] at hc
          have h2' : more r t (a + 2) = true := h2
          rcases Nat.lt_or_ge b (a + 2) with hb | hb
          · rcases Nat.eq_or_lt_of_le hab with rfl | hb'
            · exact .inl (.inl ha)
            · obtain rfl : b = a + 1 := by omega
              exact .inl (.inr h2')
          · exact coverRow_spec hc h2 (by change a + 2 ≤ h; omega) b hb hbh
      · rw [h3, Bool.cond_true] at hc
        rw [Bool.and_eq_true, Nat.ble_eq] at h3
        have h3' : more r t (a + 3) = true := h3.2
        have h4 : a + 3 ≤ h := h3.1
        rcases Nat.lt_or_ge b (a + 3) with hb | hb
        · rcases Nat.eq_or_lt_of_le hab with rfl | hb'
          · exact .inl (.inl ha)
          · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hb') with h5 | h5
            · obtain rfl : b = a + 1 := h5.symm
              exact .inr ⟨h4, h3'⟩
            · obtain rfl : b = a + 2 := by omega
              exact .inl (.inr h3')
        · exact coverRow_spec hc h3.2 h4 b hb hbh

/-- A row that is covered gives enough cuts for every shift. -/
theorem enough_of_coverRow {r m n : ℕ} (hm : 3 ≤ m) (hr : IsRow r m)
    (h1 : more r (m + 2 * (m % 2)) 1 = true) (hc : coverRow r (m + 2 * (m % 2)) ((m - 1) / 2) n 1 = true)
    (a : ℕ) : ∃ k < 3, Enough m ((a + k) % m) := by
  have low : ∀ b, 2 * b < m → more r (m + 2 * (m % 2)) b = true → Enough m b := by
    intro b hb h
    rw [more, Nat.blt_eq] at h
    exact lt_of_lt_of_le h (Nat.mul_le_mul_left 4 (hr b hb))
  have refl : ∀ b, b < m → Enough m (m - 1 - b) → Enough m b := by
    intro b hb h
    rwa [Enough, cutCount_reflect hb] at h
  have key := coverRow_spec hc h1 (by omega)
  have g1 := low 1 (by omega) h1
  have hlt := Nat.mod_lt a (by omega : 0 < m)
  have hmod : ∀ k, (a + k) % m = (a % m + k) % m := fun k => by rw [Nat.mod_add_mod]
  simp only [hmod]
  generalize a % m = b at hlt ⊢
  have pick : ∀ k c, k < 3 → Enough m c → c < m ∧ (b + k = c ∨ b + k = c + m) →
      ∃ k < 3, Enough m ((b + k) % m) := by
    rintro k c hk hc ⟨hcm, h | h⟩
    · exact ⟨k, hk, by rwa [h, Nat.mod_eq_of_lt hcm]⟩
    · exact ⟨k, hk, by rwa [h, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]⟩
  -- the three shifts are read in the first half, or in its mirror
  rcases Nat.lt_or_ge b ((m - 1) / 2) with hb | hb
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact pick 1 1 (by omega) g1 (by omega)
    · rcases key b hb0 hb with (h | h) | ⟨h', h⟩
      · exact pick 0 b (by omega) (low b (by omega) h) (by omega)
      · exact pick 1 (b + 1) (by omega) (low _ (by omega) h) (by omega)
      · exact pick 2 (b + 2) (by omega) (low _ (by omega) h) (by omega)
  · -- `c = m - 3 - b` is the mirror of `b + 2`
    rcases Nat.lt_or_ge (b + 3) m with hb3 | hb3
    · rcases Nat.lt_or_ge (m - 3 - b) ((m - 1) / 2) with hd | hd
      · rcases key (m - 3 - b) (by omega) hd with (h | h) | ⟨h', h⟩
        · exact pick 2 (b + 2) (by omega) (refl _ (by omega) (by
            rw [show m - 1 - (b + 2) = m - 3 - b by omega]; exact low _ (by omega) h)) (by omega)
        · exact pick 1 (b + 1) (by omega) (refl _ (by omega) (by
            rw [show m - 1 - (b + 1) = m - 3 - b + 1 by omega]; exact low _ (by omega) h)) (by omega)
        · exact pick 0 b (by omega) (refl _ (by omega) (by
            rw [show m - 1 - b = m - 3 - b + 2 by omega]; exact low _ (by omega) h)) (by omega)
      · omega
    · have g2 : Enough m (m - 2) := refl _ (by omega) (by
        rw [show m - 1 - (m - 2) = 1 by omega]; exact g1)
      rcases Nat.lt_or_ge b (m - 1) with h | h
      · exact pick (m - 2 - b) (m - 2) (by omega) g2 (by omega)
      · exact pick 2 1 (by omega) g1 (by omega)

/-- The rows below `m` of a table are lower bounds. -/
def IsTableBelow (rows : List ℕ) (m : ℕ) : Prop := ∀ i, i + 1 < m → IsRow (rows.getD i 0) (i + 1)

theorem checkRows_spec {rows : List ℕ} : ∀ {n m : ℕ} {rest down : List ℕ}, 3 ≤ m →
    checkRows rows.tail n m rest down = true → IsTableBelow rows m →
    (∀ i, rest.getD i 0 = rows.getD (m - 1 + i) 0) →
    (∀ i, i + 1 < m → down.getD i 0 = rows.getD (m - 2 - i) 0) →
    IsTableBelow rows (m + n) ∧
      ∀ j, m ≤ j → j < m + n → ∀ a, ∃ k < 3, Enough j ((a + k) % j)
  | 0, m, _, _, _, _, hT, _, _ => ⟨hT, fun j h1 h2 => absurd h1 (by omega)⟩
  | n + 1, m, [], _, _, h, _, _, _ => absurd h Bool.false_ne_true
  | n + 1, m, r :: rest, down, hm, h, hT, hrest, hdown => by
    simp only [checkRows, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hr : r = rows.getD (m - 1) 0 := hrest 0
    have hrow : IsRow r m := by
      intro a ha
      rcases a with - | a
      · rw [digit_zero_right]; exact h1.trans (one_le_cutCount_zero (by omega))
      · rw [digit_succ, add_comm a 1]
        refine checkRow_spec (by omega) h2 (fun i hi => ?_) (fun i hi => ?_) a (by omega)
        · rw [show rows.tail.getD i 0 = rows.getD (i + 1) 0 by cases rows <;> simp,
            show 1 + 1 + i = i + 1 + 1 by ring]
          exact hT (i + 1) (by omega)
        · rw [hdown i hi, show m - 1 - i = m - 2 - i + 1 by omega]
          exact hT _ (by omega)
    have hT' : IsTableBelow rows (m + 1) := by
      intro i hi
      rcases Nat.lt_or_ge (i + 1) m with h6 | h6
      · exact hT i h6
      · obtain rfl : i = m - 1 := by omega
        rw [← hr, show m - 1 + 1 = m by omega]; exact hrow
    obtain ⟨g1, g2⟩ := checkRows_spec (m := m + 1) (by omega) h5 hT' (fun i => by
        rw [show m + 1 - 1 + i = m - 1 + (i + 1) by omega, ← hrest (i + 1), List.getD_cons_succ])
      (fun i hi => by
        rcases i with - | i
        · exact hr
        · rw [List.getD_cons_succ, hdown i (by omega)]
          congr 1
          omega)
    refine ⟨by rwa [show m + (n + 1) = m + 1 + n by ring], fun j h6 h7 => ?_⟩
    rcases Nat.eq_or_lt_of_le h6 with rfl | h8
    · exact enough_of_coverRow hm hrow h3 h4
    · exact g2 j h8 (by omega)

/-- **A checked part of the table.** -/
theorem of_checkFrom {rows : List ℕ} {n m : ℕ} (hm : 3 ≤ m) (h : checkFrom rows n m = true)
    (hT : IsTableBelow rows m) : IsTableBelow rows (m + n) ∧
      ∀ j, m ≤ j → j < m + n → ∀ a, ∃ k < 3, Enough j ((a + k) % j) := by
  rw [checkFrom, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hl, h⟩ := h
  refine checkRows_spec hm h hT (fun i => ?_) (fun i hi => ?_)
  · simp [List.getD_eq_getElem?_getD]
  · have hlen : (rows.take (m - 1)).length = m - 1 := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hlen]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_reverse, List.getElem_take]
    congr 1
    omega

end CyclicCut
