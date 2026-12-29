module

public import MusicConjectures.Paths.BackbiteLadder
public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Steps 2 and 3: the cycles with turn-backs

On a ring of `n` notes joined by the steps 2 and 3, a **turn-back** (`Turn`) is a pair of steps of
3, from `j` to `j + 3` and from `j + 2` to `j + 5`, with the steps of 2 from `j` to `j - 2`, `j + 1`
to `j + 3`, `j + 2` to `j + 4` and `j + 5` to `j + 7`: it joins the two strands above, and the two
below.

* **One turn-back only** (`Good.rail`). Let every step of 3 of a cycle through all the notes belong
  to a turn-back. Go up from one of them, note by note: a second one would join the two strands
  between them, which would then close without the other notes. So the cycle has two steps of 3.
* **An even number of notes** (`linked_row_succ`, `Good.linked`). The cycle is then known: it is the
  row `row k q`, closed. Three backbites lead from `row k q` to `row k (q + 1)`, up to where the
  cycle is cut. So all these cycles are linked.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.TwoThree

open List SimpleGraph Backbite.Tree

variable {n : ℕ} {C : SimpleGraph (ZMod n)} {q : ZMod n}

/-- The note `i` above `q`. -/
def at' (q : ZMod n) (i : ℤ) : ZMod n := q + i

theorem at_eq {i j : ℤ} : at' q i = at' q j ↔ (n : ℤ) ∣ i - j := by
  rw [at', at', add_right_inj, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem at_ne {i j : ℤ} (h : i ≠ j ∧ i - j < n ∧ j - i < n) : at' q i ≠ at' q j := by
  rw [Ne, at_eq]
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
  omega

/-- A turn-back of the cycle `C`, at the note `j` above `q`. -/
structure Turn (C : SimpleGraph (ZMod n)) (q : ZMod n) (j : ℤ) : Prop where
  up : C.Adj (at' q (j + 5)) (at' q (j + 7))
  up' : C.Adj (at' q (j + 2)) (at' q (j + 4))
  down : C.Adj (at' q (j + 3)) (at' q (j + 1))
  down' : C.Adj (at' q j) (at' q (j - 2))
  jump : C.Adj (at' q (j + 2)) (at' q (j + 5))
  jump' : C.Adj (at' q j) (at' q (j + 3))

/-- A cycle through all the notes with a turn-back at `q`, all of whose steps of 3 belong to
turn-backs. -/
structure Good (C : SimpleGraph (ZMod n)) (q : ZMod n) : Prop where
  loop : IsLoop C
  le : C ≤ Tree.steps n 2 3
  turn : Turn C q 0
  all (i : ℤ) : C.Adj (at' q i) (at' q (i + 3)) → Turn C q (i - 2) ∨ Turn C q i

namespace Good

/-- A note has two neighbours in the cycle, not three. -/
theorem three (h : Good C q) {i₁ i₂ i₃ a b c : ℤ} (h₁ : C.Adj (at' q i₁) (at' q a))
    (h₂ : C.Adj (at' q i₂) (at' q b)) (h₃ : C.Adj (at' q i₃) (at' q c))
    (hi : i₁ = i₂ ∧ i₁ = i₃) (hab : a ≠ b ∧ a - b < n ∧ b - a < n)
    (hac : c ≠ a ∧ c - a < n ∧ a - c < n) (hbc : c ≠ b ∧ c - b < n ∧ b - c < n) : False := by
  obtain ⟨rfl, rfl⟩ := hi
  exact (h.loop.eq_or_eq h₁ h₂ (at_ne hab) h₃).elim (at_ne hac) (at_ne hbc)

/-- Some of the notes cannot close a cycle alone. -/
theorem closed (h : Good C q) {I : ℤ → Prop} {j : ℤ} (hj : I j)
    (hI : ∀ j, I j → ∃ a b, I a ∧ I b ∧ C.Adj (at' q j) (at' q a) ∧ C.Adj (at' q j) (at' q b) ∧
      a ≠ b ∧ a - b < n ∧ b - a < n) (k : ℤ) : ∃ i, I i ∧ (n : ℤ) ∣ k - i := by
  obtain ⟨i, hi, e⟩ := h.loop.mem_of_closed (S := {v | ∃ i, I i ∧ at' q i = v}) ⟨j, hj, rfl⟩ (by
    rintro _ ⟨i, hi, rfl⟩ w hw
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hI i hi
    exact (h.loop.eq_or_eq h1 h2 (at_ne h3) hw).elim (fun e => ⟨a, ha, e.symm⟩)
      fun e => ⟨b, hb, e.symm⟩) (at' q k)
  exact ⟨i, hi, at_eq.mp e.symm⟩

/-- **One turn-back only**: from the note 4 up, the cycle takes every step of 2. -/
theorem rail (hn : 12 ≤ n) (h : Good C q) (i : ℕ) (h4 : 4 ≤ i) (hi : i < n) :
    C.Adj (at' q i) (at' q (i + 2)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have t := h.turn
  have t1 := t.up; have t2 := t.up'; have t3 := t.down; have t4 := t.down'
  have t5 := t.jump; have t6 := t.jump'
  norm_num at t1 t2 t3 t4 t5 t6
  have R : ∀ j : ℤ, 4 ≤ j → j < i → C.Adj (at' q j) (at' q (j + 2)) := fun j h1 h2 => by
    have := ih j.toNat (by omega) (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  -- the same step, read from above
  have R' : ∀ j : ℤ, 6 ≤ j → j < i + 2 → C.Adj (at' q j) (at' q (j - 2)) := fun j h1 h2 => by
    have := (R (j - 2) (by omega) (by omega)).symm
    rwa [sub_add_cancel] at this
  rcases eq_or_ne i 5 with rfl | h5
  · exact_mod_cast t1
  have hp : C.Adj (at' q i) (at' q (i - 2)) := by
    rcases eq_or_ne i 4 with rfl | h4'
    · exact_mod_cast t2.symm
    · exact R' i (by omega) (by omega)
  obtain ⟨y, hy, hiy⟩ := h.loop.exists_other (at' q i) (at' q (i - 2))
  have hy4 : y = at' q (i + 2) ∨ y = at' q (i - 2) ∨ y = at' q (i + 3) ∨ y = at' q (i - 3) := by
    have := (adj_steps (p := 2) (q := 3) (by omega) (by omega) (by omega) (by omega)).mp (h.le hiy)
    simp only [at'] at this ⊢
    push_cast at this ⊢
    simpa only [add_assoc, add_sub_assoc] using this
  rcases hy4 with rfl | rfl | rfl | rfl
  · exact hiy
  · exact absurd rfl hy
  · exfalso
    rcases h.all i hiy with k | k
    · exact h.three hp hiy k.up'  (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨j, hj, hd⟩ := h.closed (I := fun j => (2 ≤ j ∧ j ≤ i + 1 ∧ j ≠ 3) ∨ j = i + 3)
        (j := 2) (by omega) (fun j hj => by
          rcases (by omega : j = 2 ∨ j = 5 ∨ j = i + 3 ∨ (j = i ∧ j ≠ 5) ∨ (j = i + 1 ∧ j ≠ 5) ∨
            (j = 4 ∧ 6 ≤ i) ∨ (6 ≤ j ∧ j < i)) with e | e | e | e | e | e | e
          · subst e
            exact ⟨4, 5, by omega, by omega, t2, t5, by omega⟩
          · subst e
            exact ⟨2, 7, by omega, by omega, t5.symm, t1, by omega⟩
          · subst e
            exact ⟨i, i + 1, by omega, by omega, hiy.symm, k.down, by omega⟩
          · obtain ⟨rfl, -⟩ := e
            exact ⟨i - 2, i + 3, by omega, by omega, hp, hiy, by omega⟩
          · obtain ⟨rfl, e⟩ := e
            exact ⟨i + 1 - 2, i + 3, by omega, by omega, R' _ (by omega) (by omega),
              k.down.symm, by omega⟩
          · obtain ⟨rfl, e⟩ := e
            exact ⟨2, 4 + 2, by omega, by omega, t2.symm, R 4 (by omega) (by omega), by omega⟩
          · exact ⟨j - 2, j + 2, by omega, by omega, R' j (by omega) (by omega),
              R j (by omega) (by omega), by omega⟩) 3
      have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr (by omega))
      omega
  · exfalso
    rcases (by omega : i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ 9 ≤ i) with e | e | e | e | e
    · subst e
      have h1 : C.Adj (at' q 1) (at' q (1 + 3)) := by exact_mod_cast hiy.symm
      rcases h.all 1 h1 with k | k
      · exact h.three t2 t5 k.jump'.symm (by omega) (by omega) (by omega) (by omega)
      · exact h.three t3 t6.symm k.up' (by omega) (by omega) (by omega) (by omega)
    · subst e
      exact h.three t3 t6.symm hiy.symm (by omega) (by omega) (by omega) (by omega)
    · subst e
      exact h.three t2.symm (R 4 (by omega) (by omega)) hiy.symm (by omega) (by omega) (by omega)
        (by omega)
    · subst e
      exact h.three t5.symm t1 hiy.symm (by omega) (by omega) (by omega) (by omega)
    · exact h.three (R' (i - 3) (by omega) (by omega)) (R (i - 3) (by omega) (by omega)) hiy.symm
        (by omega) (by omega) (by omega) (by omega)

/-- The cycle has two steps of 3 at most, so a row that follows it has at most two joints. -/
theorem joints_le (hn : 12 ≤ n) (h : Good C q) {l : List (ZMod n)} (hl : IsHamPath C l) :
    joints (rails n 2) l ≤ 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine (joints_le_card hl.2.2 hl.1 (S := {s(at' q 0, at' q 3), s(at' q 2, at' q 5)})
    ?_).trans Finset.card_le_two
  intro v _ w _ hvw hr
  have t := h.turn
  have t1 := t.up; have t2 := t.up'; have t3 := t.down; have t4 := t.down'
  have t5 := t.jump; have t6 := t.jump'
  norm_num at t1 t2 t3 t4 t5 t6
  have rl : ∀ i : ℤ, (rails n 2).Adj (at' q i) (at' q (i + 2)) ∧
      (rails n 2).Adj (at' q i) (at' q (i - 2)) := fun i => by
    rw [adj_rails (by omega) (by omega), adj_rails (by omega) (by omega)]
    simp only [at']
    push_cast
    constructor
    · left; ring
    · right; ring
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < n ∧ at' q j = v :=
    ⟨(v - q).val, ZMod.val_lt _, by simp [at']⟩
  have R := h.rail hn
  have R' : 6 ≤ j → C.Adj (at' q j) (at' q (j - 2)) := fun h1 => by
    have := (R (j - 2) (by omega) (by omega)).symm
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat, sub_add_cancel] at this
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j)
    with e | e | e | e | e | e | e
  · subst e
    rcases h.loop.eq_or_eq t6 t4 (at_ne (by omega)) hvw with rfl | rfl
    · simp
    · exact absurd (rl 0).2 hr
  · subst e
    have h1 : C.Adj (at' q 1) (at' q (1 - 2)) := by
      have := (R (n - 1) (by omega) (by omega)).symm
      convert this using 1 <;> rw [at_eq] <;> push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      · exact ⟨-1, by ring⟩
      · exact ⟨-1, by ring⟩
    rcases h.loop.eq_or_eq t3.symm h1 (at_ne (by omega)) hvw with rfl | rfl
    · exact absurd (rl 1).1 hr
    · exact absurd (rl 1).2 hr
  · subst e
    rcases h.loop.eq_or_eq t2 t5 (at_ne (by omega)) hvw with rfl | rfl
    · exact absurd (rl 2).1 hr
    · simp
  · subst e
    rcases h.loop.eq_or_eq t3 t6.symm (at_ne (by omega)) hvw with rfl | rfl
    · exact absurd (rl 3).2 hr
    · simp [Sym2.eq_swap]
  · subst e
    rcases h.loop.eq_or_eq t2.symm (R 4 (by omega) (by omega)) (at_ne (by omega)) hvw
      with rfl | rfl
    · exact absurd (rl 4).2 hr
    · exact absurd (rl 4).1 hr
  · subst e
    rcases h.loop.eq_or_eq t5.symm t1 (at_ne (by omega)) hvw with rfl | rfl
    · simp [Sym2.eq_swap]
    · exact absurd (rl 5).1 hr
  · rcases h.loop.eq_or_eq (R' e) (R j (by omega) (by omega)) (at_ne (by omega)) hvw with rfl | rfl
    · exact absurd (rl j).2 hr
    · exact absurd (rl j).1 hr

end Good

/-! ### An even number of notes -/

theorem at_add (q : ZMod n) (d : ℕ) (i : ℤ) : at' (q + (d : ZMod n)) i = at' q (d + i) := by
  simp only [at']; push_cast; rw [add_assoc]

/-- The `k` notes 6, 8, 10… above `q`. -/
def strand (k : ℕ) (q : ZMod n) : List (ZMod n) := (range k).map fun i : ℕ => at' q (6 + 2 * i)

theorem strand_head {k : ℕ} (hk : 0 < k) : (strand k q).head? = some (at' q 6) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [strand, range_succ_eq_map]

theorem strand_getLast {k : ℕ} (hk : 0 < k) :
    (strand k q).getLast? = some (at' q (4 + 2 * k)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [strand, range_succ, map_append, map_cons, map_nil, getLast?_append, getLast?_singleton,
    Option.some_or]
  congr 2; push_cast; ring

theorem strand_shift (k : ℕ) (q : ZMod n) :
    at' q 6 :: strand k (q + ((2 : ℕ) : ZMod n)) = strand k q ++ [at' q (6 + 2 * k)] := by
  have h : strand (k + 1) q = strand k q ++ [at' q (6 + 2 * k)] := by simp [strand, range_succ]
  rw [← h, strand, strand, range_succ_eq_map, map_cons, List.map_map]
  congr 1
  refine map_congr_left fun i _ => ?_
  simp only [Function.comp, at_add]
  congr 1; push_cast; ring

theorem strand_chain {H : SimpleGraph (ZMod n)} {k : ℕ}
    (h : ∀ i : ℕ, i + 1 < k → H.Adj (at' q (6 + 2 * i)) (at' q (6 + 2 * i + 2))) :
    (strand k q).IsChain H.Adj := by
  rw [isChain_iff_getElem]
  intro i hi
  have := h i (by simpa [strand] using hi)
  simp only [strand, getElem_map, getElem_range]
  convert this using 2; push_cast; ring

/-- The cycle with one turn-back, cut between the notes 4 and 6 above `q`: up by steps of 2 to
`q`, across to 3, down to 5, across to 2, and 4. It has `2 k + 4` notes. -/
def row (k : ℕ) (q : ZMod n) : List (ZMod n) :=
  strand k q ++
    at' q 3 :: ((strand k (q + ((1 : ℕ) : ZMod n))).reverse ++ [at' q 5, at' q 2, at' q 4])

theorem row_isHamPath {k : ℕ} (hn : n = 2 * k + 4) (hk : 0 < k) {H : SimpleGraph (ZMod n)}
    (h : ∀ i : ℤ, 5 ≤ i → i < n → H.Adj (at' q i) (at' q (i + 2)))
    (h1 : H.Adj (at' q 3) (at' q 1)) (h2 : H.Adj (at' q 2) (at' q 4))
    (h3 : H.Adj (at' q 0) (at' q 3)) (h4 : H.Adj (at' q 2) (at' q 5)) :
    IsHamPath H (row k q) := by
  have : NeZero n := ⟨by omega⟩
  have hmem : ∀ v, v ∈ row k q := fun v => by
    obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < n ∧ at' q j = v :=
      ⟨(v - q).val, ZMod.val_lt _, by simp [at']⟩
    have ev : ∀ i < k, (n : ℤ) ∣ j - (6 + 2 * i) → at' q j ∈ row k q := fun i hi hd =>
      mem_append_left _ (mem_map.mpr ⟨i, mem_range.mpr hi, (at_eq.mpr hd).symm⟩)
    have od : ∀ i < k, (n : ℤ) ∣ j - (7 + 2 * i) → at' q j ∈ row k q := fun i hi hd => by
      refine mem_append_right _ (mem_cons_of_mem _ (mem_append_left _ (mem_reverse.mpr
        (mem_map.mpr ⟨i, mem_range.mpr hi, ?_⟩))))
      rw [at_add, eq_comm, at_eq]
      convert hd using 2; push_cast; ring
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      (6 ≤ j ∧ j % 2 = 0) ∨ (6 ≤ j ∧ j % 2 = 1)) with e | e | e | e | e | e | e | e
    · exact ev (k - 1) (by omega) ⟨-1, by push_cast [Nat.cast_sub hk]; omega⟩
    · exact od (k - 1) (by omega) ⟨-1, by push_cast [Nat.cast_sub hk]; omega⟩
    · subst e; simp [row]
    · subst e; simp [row]
    · subst e; simp [row]
    · subst e; simp [row]
    · exact ev ((j - 6) / 2) (by omega) ⟨0, by omega⟩
    · exact od ((j - 7) / 2) (by omega) ⟨0, by omega⟩
  have e0 : at' q (4 + 2 * k) = at' q 0 := at_eq.mpr ⟨1, by omega⟩
  have e1 : at' (q + ((1 : ℕ) : ZMod n)) (4 + 2 * k) = at' q 1 := by
    rw [at_add]; exact at_eq.mpr ⟨1, by push_cast; omega⟩
  have e5 : at' (q + ((1 : ℕ) : ZMod n)) 6 = at' q 7 := by rw [at_add]; rfl
  refine ⟨?_, hmem, ?_⟩
  · rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    have : (row k q : Multiset (ZMod n)).toFinset = Finset.univ := by ext v; simpa using hmem v
    rw [this, Finset.card_univ, ZMod.card]
    simp [row, strand]; omega
  · have c1 : (strand k q).IsChain H.Adj := strand_chain fun i hi => h _ (by omega) (by omega)
    have c2 : (strand k (q + ((1 : ℕ) : ZMod n))).IsChain H.Adj := strand_chain fun i hi => by
      have := h (1 + (6 + 2 * i)) (by omega) (by omega)
      rw [at_add, at_add]; convert this using 2; push_cast; ring
    have c3 : (strand k (q + ((1 : ℕ) : ZMod n))).reverse.IsChain H.Adj :=
      isChain_reverse.mpr (c2.imp fun _ _ h => h.symm)
    have h5 : H.Adj (at' q 5) (at' q 7) := h 5 le_rfl (by omega)
    simp only [row, isChain_append, isChain_cons, c1, c3, head?_append, head?_reverse,
      getLast?_reverse, strand_getLast hk, strand_head hk, e0, e1, e5]
    simp [h1, h2, h3, h4.symm, h5.symm]

theorem at_steps (hn : 4 ≤ n) (i : ℤ) : (Tree.steps n 2 3).Adj (at' q i) (at' q (i + 2)) ∧
    (Tree.steps n 2 3).Adj (at' q i) (at' q (i + 3)) := by
  rw [adj_steps (p := 2) (q := 3) (by omega) (by omega) (by omega) (by omega),
    adj_steps (p := 2) (q := 3) (by omega) (by omega) (by omega) (by omega)]
  simp only [at']
  push_cast
  exact ⟨Or.inl (by ring), Or.inr (Or.inr (Or.inl (by ring)))⟩

theorem row_steps {k : ℕ} (hn : n = 2 * k + 4) (hk : 0 < k) (q : ZMod n) :
    IsHamPath (Tree.steps n 2 3) (row k q) :=
  row_isHamPath hn hk (fun i _ _ => (at_steps (by omega) i).1) (at_steps (by omega) 1).1.symm
    (at_steps (by omega) 2).1 (at_steps (by omega) 0).2 (at_steps (by omega) 2).2

/-- **The next turn-back**: three backbites, then a turn of the cycle. -/
theorem linked_row_succ {k : ℕ} (hn : n = 2 * k + 4) (hk : 0 < k) (q : ZMod n) :
    Linked (Tree.steps n 2 3) (row k q) (row k (q + ((1 : ℕ) : ZMod n))) := by
  set A := strand k q
  set E := strand k (q + ((1 : ℕ) : ZMod n))
  have s := fun i : ℤ => at_steps (n := n) (q := q) (by omega) i
  have e0 : at' q (4 + 2 * k) = at' q 0 := at_eq.mpr ⟨1, by omega⟩
  have e2 : at' q (6 + 2 * k) = at' q 2 := at_eq.mpr ⟨1, by omega⟩
  have e1 : at' (q + ((1 : ℕ) : ZMod n)) (4 + 2 * k) = at' q 1 := by
    rw [at_add]; exact at_eq.mpr ⟨1, by push_cast; omega⟩
  have hA : A.reverse.head? = some (at' q 0) := by rw [head?_reverse, strand_getLast hk, e0]
  have hE : E.getLast? = some (at' q 1) := by rw [strand_getLast hk, e1]
  -- the three backbites
  have l1 := linked_front (U := A) (W := at' q 3 :: (E.reverse ++ [at' q 5, at' q 2, at' q 4]))
    (strand_head hk) rfl (s 3).2.symm
  have l2 := linked_front (U := A.reverse ++ at' q 3 :: (E.reverse ++ [at' q 5]))
    (W := [at' q 2, at' q 4]) (by rw [head?_append, hA]; rfl) rfl (s 0).1
  have l3 := linked_front (U := at' q 5 :: E) (W := at' q 3 :: (A ++ [at' q 2, at' q 4])) rfl rfl
    (s 3).1.symm
  have l : Linked (Tree.steps n 2 3) (row k q)
      ((at' q 4 :: at' q 2 :: (A.reverse ++ [at' q 3, at' q 5])) ++ E) := by
    refine l1.trans ?_
    refine Linked.trans (by simpa using l2) ?_
    refine Linked.trans (by simpa using l3) ?_
    simpa using Linked.reverse (G := Tree.steps n 2 3)
      (E.reverse ++ at' q 5 :: at' q 3 :: (A ++ [at' q 2, at' q 4]))
  refine l.trans ?_
  have hs : at' q 6 :: strand k (q + ((1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) = A ++ [at' q 2] := by
    rw [← e2, ← strand_shift]; push_cast; ring_nf
  have hr : row k (q + ((1 : ℕ) : ZMod n)) =
      E ++ (at' q 4 :: at' q 2 :: (A.reverse ++ [at' q 3, at' q 5])) := by
    have := congrArg reverse hs
    simp only [reverse_cons, reverse_append, reverse_nil, nil_append, singleton_append] at this
    rw [row, ← cons_append (a := at' q 2), ← this]
    simp only [at_add]
    simp [E]
  rw [hr]
  exact linked_rot (x := at' q 4) (y := at' q 1) (l.isHamPath (row_steps hn hk q)) rfl
    (by rw [getLast?_append, hE]; rfl) (s 1).2.symm

/-- **An even number of notes**: the rows that follow two such cycles are linked. -/
theorem Good.linked (hn : 12 ≤ n) (h2 : Even n) {C' : SimpleGraph (ZMod n)} {q' : ZMod n}
    (h : Good C q) (h' : Good C' q') {l l' : List (ZMod n)} (hl : IsHamPath C l)
    (hl' : IsHamPath C' l') : Linked (Tree.steps n 2 3) l l' := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 4 := by obtain ⟨j, hj⟩ := h2; exact ⟨j - 2, by omega⟩
  have key : ∀ {C q l}, Good C q → IsHamPath C l → Linked (Tree.steps n 2 3) l (row k q) :=
    fun {C q l} h hl => by
      have t := h.turn
      have t1 := t.up; have t2 := t.up'; have t3 := t.down
      have t5 := t.jump; have t6 := t.jump'
      norm_num at t1 t2 t3 t5 t6
      exact h.loop.linked_of_isHamPath h.le hl (row_isHamPath hk (by omega) (fun i h1 h2 => by
        have := h.rail hn i.toNat (by omega) (by omega)
        rwa [Int.toNat_of_nonneg (by omega)] at this) t3 t2 t6 t5)
  have all : ∀ d : ℕ, Linked (Tree.steps n 2 3) (row k q) (row k (q + d)) := fun d => by
    induction d with
    | zero => rw [Nat.cast_zero, add_zero]; exact .refl
    | succ d ih =>
      have := linked_row_succ hk (by omega) (q + d)
      rw [add_assoc, ← Nat.cast_add] at this
      exact ih.trans this
  have hq := all (q' - q).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at hq
  exact ((key h hl).trans hq).trans ((key h' hl').symm
    ⟨hl'.1, hl'.2.1, hl'.2.2.imp fun _ _ e => h'.le e⟩)

end Backbite.TwoThree
