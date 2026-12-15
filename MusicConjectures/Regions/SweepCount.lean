module

public import MusicConjectures.Regions.SweepTrack

/-!
# Regions read along the values: counting the accepted words

A numbered machine for `SweepTrack`, stored as a balanced tree so that the kernel finds a state
in a few steps (`Table`), and the count of the words it accepts with every note once, by a
search that stops at the dead state (`cnt`, `cnt_eq_accCard`), then the same search written for the kernel (`cntM`, `cntM_eq`).

The search keeps, beside the state of the machine, the notes already used (`mask`, a number
whose bit `r` says that the note `r` is used); a second cell with one note sends it to the dead
state at once. This is what makes the count fast: a word is followed only while it can still
be a region.
-/

@[expose] public section

namespace Regions.Sweep

open StepsOneTwo HexOneTwo Finset

/-! ### Counting words by their first letter -/

section Count

variable {S α : Type*} [Fintype α] (step : S → α → S) (acc : S → Bool)

/-- The words of length `r` that lead from `s` to an accepting state. -/
def accCard (r : ℕ) (s : S) : ℕ :=
  (univ.filter fun u : Fin r → α => acc ((List.ofFn u).foldl step s) = true).card

theorem accCard_zero (s : S) : accCard step acc 0 s = if acc s then 1 else 0 := by
  unfold accCard
  by_cases h : acc s = true
  · rw [ite_eq_left h, Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      List.ofFn_zero, List.foldl_nil, h]
    exact iff_of_true trivial (Subsingleton.elim _ _)
  · rw [Bool.not_eq_true] at h
    simp [h]

theorem accCard_succ (r : ℕ) (s : S) :
    accCard step acc (r + 1) s = ∑ x : α, accCard step acc r (step s x) := by
  unfold accCard
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ, Fin.cons_zero]

variable (dead : S → Bool)

/-- **The search.** The count of `accCard`, stopping at the dead state; `letters` lists the
letters. -/
def cnt (letters : List α) : ℕ → S → ℕ
  | 0, s => if dead s then 0 else if acc s then 1 else 0
  | r + 1, s => if dead s then 0 else (letters.map fun x => cnt letters r (step s x)).sum

variable {step acc dead}

theorem accCard_dead (hdead : ∀ s x, dead s = true → dead (step s x) = true)
    (hacc : ∀ s, dead s = true → acc s = false) :
    ∀ r s, dead s = true → accCard step acc r s = 0 := by
  intro r
  induction r with
  | zero => intro s hs; rw [accCard_zero, hacc s hs]; rfl
  | succ r ih =>
    intro s hs
    rw [accCard_succ]
    exact Finset.sum_eq_zero fun x _ => ih _ (hdead s x hs)

theorem cnt_eq_accCard [DecidableEq α] {letters : List α} (hn : letters.Nodup) (hall : ∀ x, x ∈ letters)
    (hdead : ∀ s x, dead s = true → dead (step s x) = true)
    (hacc : ∀ s, dead s = true → acc s = false) :
    ∀ r s, cnt step acc dead letters r s = accCard step acc r s := by
  intro r
  induction r with
  | zero =>
    intro s
    rw [cnt, accCard_zero]
    by_cases hs : dead s = true
    · rw [ite_eq_left hs, hacc s hs]; rfl
    · rw [ite_eq_right hs]
  | succ r ih =>
    intro s
    rw [cnt]
    by_cases hs : dead s = true
    · rw [ite_eq_left hs, accCard_dead hdead hacc _ _ hs]
    · rw [ite_eq_right hs, accCard_succ]
      simp only [ih]
      have hl : letters.toFinset = univ := by ext x; simp [hall x]
      rw [← hl, List.sum_toFinset _ hn]

end Count

/-! ### A numbered machine as a tree -/

/-- A numbered machine as a balanced tree of states: each leaf gives a state, the numbers of its
successors (by no cell first, then by each letter of a cell), whether it accepts, whether an
accepting state can be reached from it (`live`), and whether it is `done`. -/
inductive Table where
  | leaf (code : Option St) (next : List ℕ) (acc live fin : Bool)
  | node (l r : Table)

/-- The leaf of number `i`, at depth `d`. -/
def Table.get : Table → ℕ → ℕ → Table
  | .leaf c x a v f, _, _ => .leaf c x a v f
  | .node l r, d, i => if (i >>> d) % 2 = 0 then l.get (d - 1) i else r.get (d - 1) i

def Table.code : Table → Option St
  | .leaf c _ _ _ _ => c
  | .node _ _ => none

def Table.next : Table → List ℕ
  | .leaf _ x _ _ _ => x
  | .node _ _ => []

def Table.acc : Table → Bool
  | .leaf _ _ a _ _ => a
  | .node _ _ => false

def Table.live : Table → Bool
  | .leaf _ _ _ v _ => v
  | .node _ _ => false

def Table.fin : Table → Bool
  | .leaf _ _ _ _ f => f
  | .node _ _ => false

/-- A numbered machine: `size` states, numbered from `0`, in a tree of depth `depth + 1`. The
numbers from `size` on are the dead state. -/
structure Machine where
  size : ℕ
  depth : ℕ
  table : Table

namespace Machine

variable (M : Machine) {L : ℕ}

/-- The place of a letter in the list of successors. -/
def letterIdx : Letter L → ℕ
  | none => 0
  | some j => (j : ℕ) + 1

/-- The state of number `i`. -/
def code (i : ℕ) : Option St := if i < M.size then (M.table.get M.depth i).code else none

/-- The move of the machine. -/
def qstep (i : ℕ) (x : Letter L) : ℕ :=
  if i < M.size then (M.table.get M.depth i).next.getD (letterIdx x) M.size else M.size

/-- The state of number `i` accepts. -/
def accB (i : ℕ) : Bool := if i < M.size then (M.table.get M.depth i).acc else false

/-- An accepting state can be reached from the state of number `i`. -/
def liveB (i : ℕ) : Bool := if i < M.size then (M.table.get M.depth i).live else false

/-- The state of number `i` is `done`: no more cells. -/
def finB (i : ℕ) : Bool := if i < M.size then (M.table.get M.depth i).fin else false

theorem code_of_le {i : ℕ} (h : M.size ≤ i) : M.code i = none := by
  simp [code, not_lt.2 h]

theorem qstep_of_le {i : ℕ} (h : M.size ≤ i) (x : Letter L) : M.qstep i x = M.size := by
  simp [qstep, not_lt.2 h]

theorem accB_of_le {i : ℕ} (h : M.size ≤ i) : M.accB i = false := by
  simp [accB, not_lt.2 h]

theorem liveB_of_le {i : ℕ} (h : M.size ≤ i) : M.liveB i = false := by
  simp [liveB, not_lt.2 h]

/-- What the bits `live` and `fin` must say, for the states numbered below `size`: a state that is
not live does not accept, and leads only to states that are not live; a `done` state leads to a
`done` state with no cell, and to states that are not live with a cell. -/
def BitsOK (L : ℕ) : Prop :=
  ∀ i : Fin M.size,
    (M.liveB i = false → M.accB i = false ∧ ∀ x : Letter L, M.liveB (M.qstep i x) = false) ∧
    (M.finB i = true → M.finB (M.qstep (L := L) i none) = true ∧
      ∀ j : Fin L, M.liveB (M.qstep i (some j)) = false)

variable {M}

theorem liveB_qstep (h : M.BitsOK L) {i : ℕ} (hi : M.liveB i = false) (x : Letter L) :
    M.liveB (M.qstep i x) = false := by
  by_cases hs : i < M.size
  · exact (h ⟨i, hs⟩).1 hi |>.2 x
  · rw [M.qstep_of_le (not_lt.1 hs)]; exact M.liveB_of_le le_rfl

theorem accB_of_liveB (h : M.BitsOK L) {i : ℕ} (hi : M.liveB i = false) : M.accB i = false := by
  by_cases hs : i < M.size
  · exact (h ⟨i, hs⟩).1 hi |>.1
  · exact M.accB_of_le (not_lt.1 hs)

theorem finB_qstep (h : M.BitsOK L) {i : ℕ} (hi : M.finB i = true) :
    M.finB (M.qstep (L := L) i none) = true := by
  by_cases hs : i < M.size
  · exact (h ⟨i, hs⟩).2 hi |>.1
  · simp [finB, hs] at hi

theorem liveB_qstep_some (h : M.BitsOK L) {i : ℕ} (hi : M.finB i = true) (j : Fin L) :
    M.liveB (M.qstep i (some j)) = false := by
  by_cases hs : i < M.size
  · exact (h ⟨i, hs⟩).2 hi |>.2 j
  · simp [finB, hs] at hi

end Machine

/-! ### The search with the notes used -/

/-- The letters of `Letter L`: no cell, then each cell. -/
def letters (L : ℕ) : List (Letter L) := none :: (List.finRange L).map some

theorem letters_nodup (L : ℕ) : (letters L).Nodup := by
  unfold letters
  refine List.nodup_cons.2 ⟨by simp, (List.nodup_finRange L).map (Option.some_injective _)⟩

theorem mem_letters {L : ℕ} (x : Letter L) : x ∈ letters L := by
  rcases x with _ | j <;> simp [letters]

variable (M : Machine) (m : ℕ) {L : ℕ}

/-- A move of the search: `(c, i, mask)` is the number of letters read, the state, and the notes
used. A cell whose note is used sends it to the dead state. -/
def stepC : ℕ × ℕ × ℕ → Letter L → ℕ × ℕ × ℕ
  | (c, i, mask), none => (c + 1, M.qstep (L := L) i none, mask)
  | (c, i, mask), some j =>
    if (mask >>> ((c + 1) % m)) % 2 = 1 then (c + 1, M.size, mask)
    else (c + 1, M.qstep i (some j), mask ||| (1 <<< ((c + 1) % m)))

/-- The search accepts: the machine accepts, and every note is used. -/
def accC (s : ℕ × ℕ × ℕ) : Bool := M.accB s.2.1 && s.2.2 == 2 ^ m - 1

/-- The search cannot accept any more: the state is not live, or it is `done` while a note is
missing. -/
def deadC (s : ℕ × ℕ × ℕ) : Bool := !M.liveB s.2.1 || (M.finB s.2.1 && s.2.2 != 2 ^ m - 1)

variable {M m}

theorem deadC_stepC (h : M.BitsOK L) (s : ℕ × ℕ × ℕ) (x : Letter L) (hd : deadC M m s = true) :
    deadC M m (stepC M m s x) = true := by
  obtain ⟨c, i, mask⟩ := s
  simp only [deadC, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hd ⊢
  rcases hd with hd | ⟨hf, hm⟩
  · left
    rcases x with _ | j
    · exact Machine.liveB_qstep h hd none
    · simp only [stepC]; split_ifs
      · exact M.liveB_of_le le_rfl
      · exact Machine.liveB_qstep h hd _
  · rcases x with _ | j
    · right; exact ⟨Machine.finB_qstep h hf, hm⟩
    · left
      simp only [stepC]; split_ifs
      · exact M.liveB_of_le le_rfl
      · exact Machine.liveB_qstep_some h hf j

theorem accC_of_deadC (h : M.BitsOK L) (s : ℕ × ℕ × ℕ) (hd : deadC M m s = true) :
    accC M m s = false := by
  obtain ⟨c, i, mask⟩ := s
  simp only [deadC, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hd
  simp only [accC]
  rcases hd with hd | ⟨-, hm⟩
  · rw [Machine.accB_of_liveB h hd, Bool.false_and]
  · have : (mask == 2 ^ m - 1) = false := by simpa using hm
    rw [this, Bool.and_false]

/-- **The search counts the accepted words.** -/
theorem cnt_eq (h : M.BitsOK L) (r : ℕ) (s : ℕ × ℕ × ℕ) :
    cnt (stepC M m) (accC M m) (deadC M m) (letters L) r s =
      accCard (stepC (L := L) M m) (accC M m) r s :=
  cnt_eq_accCard (letters_nodup L) mem_letters (deadC_stepC h) (accC_of_deadC h) r s

/-! ### The search as the kernel runs it -/

variable (M m L) in
/-- The search `cnt` written for the kernel: the leaf of the state is found once, and the cells
whose note is used are skipped. -/
def cntM : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, i, mask =>
    if i < M.size then
      match M.table.get M.depth i with
      | .leaf _ _ a v f =>
        if !v || (f && mask != 2 ^ m - 1) then 0 else if a && mask == 2 ^ m - 1 then 1 else 0
      | .node _ _ => 0
    else 0
  | r + 1, c, i, mask =>
    if i < M.size then
      match M.table.get M.depth i with
      | .leaf _ nx _ v f =>
        if !v || (f && mask != 2 ^ m - 1) then 0 else
          let r0 := cntM r (c + 1) (nx.getD 0 M.size) mask
          if (mask >>> ((c + 1) % m)) % 2 = 1 then r0
          else (List.finRange L).foldl (fun acc (j : Fin L) =>
            acc + cntM r (c + 1) (nx.getD ((j : ℕ) + 1) M.size)
              (mask ||| (1 <<< ((c + 1) % m)))) r0
      | .node _ _ => 0
    else 0

theorem cnt_of_deadC {r : ℕ} {s : ℕ × ℕ × ℕ} (hd : deadC M m s = true) :
    cnt (stepC M m) (accC M m) (deadC M m) (letters L) r s = 0 := by
  cases r <;> simp [cnt, hd]

theorem sum_letters (g : Letter L → ℕ) :
    ((letters L).map g).sum = g none + ((List.finRange L).map (g ∘ some)).sum := by
  simp [letters, List.map_map]

theorem foldl_add_eq {β : Type*} (f : β → ℕ) :
    ∀ (l : List β) (a : ℕ), l.foldl (fun acc j => acc + f j) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons]; ring

/-- **The kernel's search is the search `cnt`.** -/
theorem cntM_eq :
    ∀ r c i mask, cntM M m L r c i mask =
      cnt (stepC M m) (accC M m) (deadC M m) (letters L) r (c, i, mask) := by
  have hsz : M.liveB M.size = false := M.liveB_of_le le_rfl
  intro r
  induction r with
  | zero =>
    intro c i mask
    unfold cntM
    split_ifs with hi
    · simp only [cnt, deadC, accC, Machine.liveB, Machine.finB, Machine.accB, hi, ite_true]
      generalize M.table.get M.depth i = T
      cases T <;> simp [Table.live, Table.fin, Table.acc]
    · rw [cnt_of_deadC]; simp [deadC, Machine.liveB, hi]
  | succ r ih =>
    intro c i mask
    unfold cntM
    by_cases hi : i < M.size
    · simp only [hi, ↓reduceIte]
      have hq : ∀ x : Letter L, M.qstep i x = (M.table.get M.depth i).next.getD
          (Machine.letterIdx x) M.size := fun x => by simp [Machine.qstep, hi]
      have hd : deadC M m (c, i, mask) = (!(M.table.get M.depth i).live ||
          ((M.table.get M.depth i).fin && mask != 2 ^ m - 1)) := by
        simp [deadC, Machine.liveB, Machine.finB, hi]
      rw [cnt, hd, sum_letters]
      revert hq
      generalize M.table.get M.depth i = T
      intro hq
      cases T with
      | node => simp [Table.live]
      | leaf code nx a v f =>
        simp only [Table.live, Table.fin, Table.next] at hq ⊢
        by_cases hdd : (!v || (f && mask != 2 ^ m - 1)) = true
        · simp only [hdd, ↓reduceIte]
        · simp only [hdd, ↓reduceIte, Bool.false_eq_true]
          rw [ih, foldl_add_eq (β := Fin L)]
          simp only [Function.comp_def, stepC, hq, Machine.letterIdx]
          by_cases hb : (mask >>> ((c + 1) % m)) % 2 = 1
          · have : cnt (stepC M m) (accC M m) (deadC M m) (letters L) r
                (c + 1, M.size, mask) = 0 := cnt_of_deadC (by simp [deadC, hsz])
            simp only [hb, ↓reduceIte, this, List.map_const', List.sum_replicate, smul_zero,
              add_zero]
          · simp only [hb, ↓reduceIte, ih]
    · simp only [hi, ↓reduceIte]
      rw [cnt_of_deadC]; simp [deadC, Machine.liveB, hi]

end Regions.Sweep
