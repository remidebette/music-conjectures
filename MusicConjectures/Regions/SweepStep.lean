module

public import MusicConjectures.Regions.SweepCount

/-!
# Regions read along the values: the moves of the window machine as a function

`stepS` is the move of the window machine of `SweepMachine`, written as a function on windows;
it does what `Spec` asks (`spec_stepS`). A numbered machine whose moves agree with `stepS` up to
the names of the pieces (`EquivS`, checked by the Boolean `equivB`) follows `Spec` too
(`spec_of_equiv`). This makes the kernel's check of a large table cheap: it computes one move
and compares, instead of deciding `Spec` with its quantifiers.
-/

@[expose] public section

namespace Regions.Sweep

variable {L : ℕ} (n : ℕ) (o : ℤ) (κ : ℕ → Option ℤ) (ok : ℕ → ℤ → Bool)

/-! ### The move -/

/-- The piece of slot `0` has a cell in another slot (as a Boolean search). -/
def keptB (s : Option St) : Bool := (List.finRange n).any fun a => sameS s 0 a.succ

/-- The piece of slot `k` touches a new cell of letter `j` (as a Boolean search). -/
def joinedB (s : Option St) (j : Fin L) (k : ℕ) : Bool :=
  (List.finRange (n + 1)).any fun k' => sameS s k k' && touchS n o κ s j k'

/-- A label larger than every label of the window. -/
def fresh (l : List (Option (ℤ × ℕ))) : ℕ := (l.map fun e => (e.map Prod.snd).getD 0).sum + 1

/-- **The move of the window machine.** -/
def stepS : Option St → Letter L → Option St
  | none, _ => none
  | some .done, none => some .done
  | some .done, some _ => none
  | some (.win l), none =>
    if (List.finRange n).all (fun a => !pres (some (.win l)) a.succ) then some .done
    else if pres (some (.win l)) 0 && !keptB n (some (.win l)) then none
    else some (.win ((List.finRange n).map (fun a => l.getD (a.succ : ℕ) none) ++ [none]))
  | some (.win l), some j =>
    if !(List.finRange (n + 1)).all (fun k => okS n o ok (some (.win l)) j k) then none
    else if pres (some (.win l)) 0 && !keptB n (some (.win l)) &&
        !joinedB n o κ (some (.win l)) j 0 then none
    else some (.win ((List.finRange n).map (fun a => (l.getD (a.succ : ℕ) none).map fun p =>
      (p.1 - ((j : ℤ) - o), if joinedB n o κ (some (.win l)) j a.succ then fresh l else p.2)) ++
        [some (0, fresh l)]))

/-! ### Facts about windows -/

variable {n o κ ok}

theorem keptB_eq (s : Option St) : keptB n s = keptS n s := by
  unfold keptB keptS
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

theorem joinedB_eq (s : Option St) (j : Fin L) (k : Fin (n + 1)) :
    joinedB n o κ s j k = joinedS n o κ s j k := by
  unfold joinedB joinedS
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

theorem getD_window {α : Type*} (g : Fin n → α) (z d : α) (a : Fin n) :
    ((List.finRange n).map g ++ [z]).getD (a.castSucc : ℕ) d = g a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_map]
  simp

theorem getD_window_last {α : Type*} (g : Fin n → α) (z d : α) :
    ((List.finRange n).map g ++ [z]).getD (Fin.last n : ℕ) d = z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem sameS_comm (s : Option St) (k k' : ℕ) : sameS s k k' = sameS s k' k := by
  unfold sameS
  cases pres s k <;> cases pres s k' <;> simp [eq_comm]

theorem sameS_trans {s : Option St} {a b c : ℕ} (h1 : sameS s a b = true)
    (h2 : sameS s b c = true) : sameS s a c = true := by
  unfold sameS at *
  simp only [Bool.and_eq_true, beq_iff_eq] at *
  exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2.trans h2.2⟩

theorem sameS_self {s : Option St} {a : ℕ} (h : pres s a = true) : sameS s a a = true := by
  simp [sameS, h]

theorem joinedB_of_sameS {s : Option St} {j : Fin L} {a b : ℕ} (h : sameS s a b = true) :
    joinedB n o κ s j a = joinedB n o κ s j b := by
  unfold joinedB
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h'⟩
    simp only [Bool.and_eq_true] at h'
    exact ⟨k, hk, by rw [sameS_trans (by rw [sameS_comm]; exact h) h'.1, h'.2]; rfl⟩
  · rintro ⟨k, hk, h'⟩
    simp only [Bool.and_eq_true] at h'
    exact ⟨k, hk, by rw [sameS_trans h h'.1, h'.2]; rfl⟩

theorem labS_lt_fresh {l : List (Option (ℤ × ℕ))} {k : ℕ} (h : pres (some (.win l)) k = true) :
    labS (some (.win l)) k < fresh l := by
  simp only [pres] at h; simp only [labS, fresh]
  have hk : k < l.length := by
    by_contra hk
    rw [List.getD_eq_default _ _ (by omega)] at h
    cases h
  rw [List.getD_eq_getElem _ _ hk] at h ⊢
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Option (ℤ × ℕ) =>
    (e.map Prod.snd).getD 0) (List.getElem_mem hk))
  omega

section Window

variable (g : Fin n → Option (ℤ × ℕ)) (z : Option (ℤ × ℕ)) (a : Fin n)

theorem pres_win_castSucc :
    pres (some (.win ((List.finRange n).map g ++ [z]))) (a.castSucc : ℕ) = (g a).isSome := by
  simp only [pres, getD_window]

theorem pres_win_last :
    pres (some (.win ((List.finRange n).map g ++ [z]))) (Fin.last n : ℕ) = z.isSome := by
  simp only [pres, getD_window_last]

theorem rowS_win_castSucc :
    rowS (some (.win ((List.finRange n).map g ++ [z]))) (a.castSucc : ℕ) =
      ((g a).map Prod.fst).getD 0 := by
  simp only [rowS, getD_window]

theorem rowS_win_last :
    rowS (some (.win ((List.finRange n).map g ++ [z]))) (Fin.last n : ℕ) =
      (z.map Prod.fst).getD 0 := by
  simp only [rowS, getD_window_last]

theorem labS_win_castSucc :
    labS (some (.win ((List.finRange n).map g ++ [z]))) (a.castSucc : ℕ) =
      ((g a).map Prod.snd).getD 0 := by
  simp only [labS, getD_window]

theorem labS_win_last :
    labS (some (.win ((List.finRange n).map g ++ [z]))) (Fin.last n : ℕ) =
      (z.map Prod.snd).getD 0 := by
  simp only [labS, getD_window_last]

end Window

theorem pres_succ_eq (l : List (Option (ℤ × ℕ))) (a : Fin n) :
    pres (some (.win l)) (a.succ : ℕ) = (l.getD (a.succ : ℕ) none).isSome := rfl

theorem all_not_pres_iff (s : Option St) :
    ((List.finRange n).all fun a => !pres s a.succ) = true ↔ ∀ a : Fin n, pres s a.succ = false := by
  simp [List.all_eq_true]

theorem all_okS_iff (s : Option St) (j : Fin L) :
    ((List.finRange (n + 1)).all fun k => okS n o ok s j k) = true ↔
      ∀ k : Fin (n + 1), okS n o ok s j k = true := by
  simp [List.all_eq_true]

theorem sameS_succ_eq {l : List (Option (ℤ × ℕ))} {a b : ℕ} {p q : ℤ × ℕ}
    (hp : l.getD a none = some p) (hq : l.getD b none = some q) :
    sameS (some (.win l)) a b = (p.2 == q.2) := by
  simp only [sameS, pres, labS, hp, hq, Option.isSome_some, Option.map_some, Option.getD_some,
    Bool.true_and]

/-- The move on no cell, from a window. -/
theorem specNone_stepS (l : List (Option (ℤ × ℕ))) :
    SpecNone n (some (.win l)) (stepS (L := L) n o κ ok (some (.win l)) none) := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ hk => ?_, fun ⟨a, ha⟩ h0 hk => ?_⟩
  · simp only [stepS, (all_not_pres_iff _).2 h, ↓reduceIte]
  · have h1 : ¬((List.finRange n).all fun a => !pres (some (St.win l)) a.succ) = true :=
      fun h => by rw [(all_not_pres_iff _).1 h a] at ha; cases ha
    have h2 : ¬(pres (some (St.win l)) 0 && !keptB n (some (St.win l))) = true := by
      rw [keptB_eq]
      cases h0 : pres (some (St.win l)) 0
      · simp
      · simp [hk h0]
    simp only [stepS, Bool.false_eq_true, h1, h2, ↓reduceIte]
    refine ⟨⟨rfl, fun b => ?_, fun b _ => ?_⟩, ?_, fun b c => ?_⟩
    · rw [pres_win_castSucc]; rfl
    · rw [rowS_win_castSucc, sub_zero]; rfl
    · rw [pres_win_last]; rfl
    · unfold sameS
      rw [pres_win_castSucc, pres_win_castSucc, labS_win_castSucc, labS_win_castSucc]; rfl
  · have h1 : ¬((List.finRange n).all fun a => !pres (some (St.win l)) a.succ) = true :=
      fun h => by rw [(all_not_pres_iff _).1 h a] at ha; cases ha
    have h2 : (pres (some (St.win l)) 0 && !keptB n (some (St.win l))) = true := by
      rw [keptB_eq, h0, hk]; rfl
    simp only [stepS, Bool.false_eq_true, h1, h2, ↓reduceIte]

/-- The move on a cell of letter `j`, from a window. -/
theorem specSome_stepS (l : List (Option (ℤ × ℕ))) (j : Fin L) :
    SpecSome n o κ ok (some (.win l)) j (stepS n o κ ok (some (.win l)) (some j)) := by
  have hj0 : joinedB n o κ (some (St.win l)) j 0 = joinedS n o κ (some (St.win l)) j 0 :=
    joinedB_eq _ j 0
  refine ⟨fun ⟨k, hk⟩ => ?_, fun hok h0 hk hj => ?_, fun hok hlost => ?_⟩
  · have h1 : (!(List.finRange (n + 1)).all fun k => okS n o ok (some (St.win l)) j k) =
        true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h; rw [(all_okS_iff _ _).1 h k] at hk; cases hk
    simp only [stepS, h1, ↓reduceIte]
  · have h1 : ¬(!(List.finRange (n + 1)).all fun k => okS n o ok (some (St.win l)) j k) =
        true := by
      rw [Bool.not_eq_true', Bool.not_eq_false]; exact (all_okS_iff _ _).2 hok
    have h2 : (pres (some (St.win l)) 0 && !keptB n (some (St.win l)) &&
        !joinedB n o κ (some (St.win l)) j 0) = true := by
      rw [keptB_eq, h0, hk, hj0, hj]; rfl
    simp only [stepS, h1, h2, ↓reduceIte, ite_self]
  · have h1 : ¬(!(List.finRange (n + 1)).all fun k => okS n o ok (some (St.win l)) j k) =
        true := by
      rw [Bool.not_eq_true', Bool.not_eq_false]; exact (all_okS_iff _ _).2 hok
    have h2 : ¬(pres (some (St.win l)) 0 && !keptB n (some (St.win l)) &&
        !joinedB n o κ (some (St.win l)) j 0) = true := by
      rw [keptB_eq, hj0]
      cases h0 : pres (some (St.win l)) 0
      · simp
      · cases hk : keptS n (some (St.win l))
        · simp [hlost h0 hk]
        · simp
    simp only [stepS, Bool.false_eq_true, h1, h2, ↓reduceIte]
    have hJ : ∀ b : Fin n, joinedB n o κ (some (.win l)) j (b.succ : ℕ) =
        joinedS n o κ (some (.win l)) j b.succ := fun b => joinedB_eq _ j b.succ
    have hlt : ∀ b : Fin n, pres (some (.win l)) (b.succ : ℕ) = true →
        labS (some (.win l)) (b.succ : ℕ) < fresh l := fun b hb => labS_lt_fresh hb
    refine ⟨⟨rfl, fun b => ?_, fun b hb => ?_⟩, ?_, ?_, fun b c hb hc => ?_,
      fun b hb => ?_, ?_⟩
    · rw [pres_win_castSucc]; simp only [Option.isSome_map]; rfl
    · rw [rowS_win_castSucc]
      simp only [pres_succ_eq] at hb
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hb
      simp only [rowS, hp, Option.map_some, Option.getD_some]
    · rw [pres_win_last]; rfl
    · rw [rowS_win_last]; rfl
    · have hb' := hb; have hc' := hc
      simp only [pres_succ_eq] at hb' hc'
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hb'
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hc'
      have hlb := hlt b hb; have hlc := hlt c hc
      simp only [labS, hp, hq, Option.map_some, Option.getD_some] at hlb hlc
      have hsame := sameS_succ_eq hp hq
      rw [← hJ b, ← hJ c, hsame]
      unfold sameS
      rw [pres_win_castSucc, pres_win_castSucc, labS_win_castSucc, labS_win_castSucc]
      simp only [hp, hq, Option.map_some, Option.isSome_some, Option.getD_some, Bool.true_and]
      have key : (p.2 == q.2) = true → joinedB n o κ (some (.win l)) j (b.succ : ℕ) =
          joinedB n o κ (some (.win l)) j (c.succ : ℕ) := fun h =>
        joinedB_of_sameS (hsame ▸ h)
      simp only [Fin.val_succ] at key ⊢
      by_cases hx : joinedB n o κ (some (.win l)) j (b + 1) = true <;>
        by_cases hy : joinedB n o κ (some (.win l)) j (c + 1) = true <;>
        (try simp only [Bool.not_eq_true] at hx hy) <;> simp only [hx, hy] at key ⊢ <;>
        by_cases hpq : p.2 = q.2 <;> simp [hpq] at key <;> simp [hpq] <;> omega
    · have hb' := hb
      simp only [pres_succ_eq] at hb'
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hb'
      have hlb := hlt b hb
      simp only [labS, hp, Option.map_some, Option.getD_some] at hlb
      rw [← hJ b]
      unfold sameS
      rw [pres_win_castSucc, pres_win_last, labS_win_castSucc, labS_win_last]
      simp only [hp, Option.map_some, Option.isSome_some, Option.getD_some, Bool.true_and]
      simp only [Fin.val_succ]
      by_cases hx : joinedB n o κ (some (.win l)) j (b + 1) = true
      · simp [hx]
      · simp only [Bool.not_eq_true] at hx
        simp [hx]
        omega
    · unfold sameS
      rw [pres_win_last, labS_win_last]; simp

/-- **The move does what `Spec` asks.** -/
theorem spec_stepS (s : Option St) (x : Letter L) : Spec n o κ ok s x (stepS n o κ ok s x) := by
  rcases s with _ | (l | _)
  · rfl
  · rcases x with _ | j
    · exact specNone_stepS l
    · exact specSome_stepS l j
  · rcases x with _ | j <;> rfl

/-! ### Windows with the same cells and pieces -/

/-- Two states agree on the first `n + 1` slots: the same kind, the same cells with the same
turns, and the same pieces, whatever their labels. -/
def EquivB (n : ℕ) (s t : Option St) : Bool :=
  match s, t with
  | none, none => true
  | some .done, some .done => true
  | some (.win l), some (.win l') =>
    (List.range (n + 1)).all fun k =>
      (pres (some (.win l)) k == pres (some (.win l')) k) &&
      (rowS (some (.win l)) k == rowS (some (.win l')) k) &&
      (List.range (n + 1)).all fun k' =>
        sameS (some (.win l)) k k' == sameS (some (.win l')) k k'
  | _, _ => false

theorem equivB_facts {s t : Option St} (h : EquivB n s t = true) :
    (s = none → t = none) ∧ (s = some .done → t = some .done) ∧ isWin s = isWin t ∧
      (∀ k < n + 1, pres s k = pres t k ∧ rowS s k = rowS t k) ∧
      ∀ k < n + 1, ∀ k' < n + 1, sameS s k k' = sameS t k k' := by
  rcases s with _ | (l | _) <;> rcases t with _ | (l' | _) <;> simp only [EquivB] at h <;>
    try cases h
  · simp [pres, rowS, sameS]
  · simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨by simp, by simp, rfl, fun k hk => (h k hk).1, fun k hk k' hk' => (h k hk).2 k' hk'⟩
  · simp [pres, rowS, sameS]

theorem shifted_of_equiv {s s' t : Option St} {d : ℤ} (h : EquivB n s' t = true)
    (hs : Shifted n s s' d) : Shifted n s t d := by
  obtain ⟨-, -, hw, hp, -⟩ := equivB_facts h
  refine ⟨hw ▸ hs.1, fun a => ?_, fun a ha => ?_⟩
  · rw [← (hp a.castSucc (by simp)).1]; exact hs.2.1 a
  · rw [← (hp a.castSucc (by simp)).2]; exact hs.2.2 a ha

/-- A move to a state that agrees with one that follows `Spec` follows `Spec` too. -/
theorem spec_of_equiv {s s' t : Option St} {x : Letter L} (hs : Spec n o κ ok s x s')
    (h : EquivB n s' t = true) : Spec n o κ ok s x t := by
  obtain ⟨hn, hd, -, hp, hsm⟩ := equivB_facts h
  have hl : (Fin.last n : ℕ) < n + 1 := Fin.is_lt _
  rcases s with _ | (l | _)
  · exact hn hs
  · rcases x with _ | j
    · obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨fun a => hd (h1 a), fun a b => ?_, fun a b c => hn (h3 a b c)⟩
      obtain ⟨e1, e2, e3⟩ := h2 a b
      refine ⟨shifted_of_equiv h e1, (hp _ hl).1 ▸ e2, fun a b => ?_⟩
      rw [← hsm _ (by simp) _ (by simp)]; exact e3 a b
    · obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨fun a => hn (h1 a), fun a b c d => hn (h2 a b c d), fun a b => ?_⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h3 a b
      refine ⟨shifted_of_equiv h e1, (hp _ hl).1 ▸ e2, (hp _ hl).2 ▸ e3, fun a b ha hb => ?_,
        fun a ha => ?_, hsm _ hl _ hl ▸ e6⟩
      · rw [← hsm _ (by simp) _ (by simp)]; exact e4 a b ha hb
      · rw [← hsm _ (by simp) _ hl]; exact e5 a ha
  · rcases x with _ | j
    · exact hd hs
    · exact hn hs

/-! ### A numbered machine checked against the move -/

/-- Every move of the numbered machine agrees with `stepS` (as a Boolean, for the kernel). -/
def Machine.StepOK (M : Machine) (n : ℕ) (o : ℤ) (κ : ℕ → Option ℤ) (ok : ℕ → ℤ → Bool)
    (L : ℕ) : Bool :=
  (List.range M.size).all fun i => (letters L).all fun x =>
    EquivB n (stepS n o κ ok (M.code i) x) (M.code (M.qstep i x))

/-- **The numbered machine follows `Spec`** once its moves agree with `stepS`. -/
theorem Machine.spec_of_stepOK {M : Machine} (h : M.StepOK n o κ ok L = true) (i : ℕ)
    (x : Letter L) : Spec n o κ ok (M.code i) x (M.code (M.qstep i x)) := by
  by_cases hi : i < M.size
  · simp only [Machine.StepOK, List.all_eq_true, List.mem_range] at h
    exact spec_of_equiv (spec_stepS _ x) (h i hi x (mem_letters x))
  · rw [M.code_of_le (not_lt.1 hi), M.qstep_of_le (not_lt.1 hi), M.code_of_le le_rfl]
    rfl

/-- The moves from the states `a` to `a + k - 1` agree with `stepS`: a piece of `StepOK`. -/
def Machine.StepOKR (M : Machine) (n : ℕ) (o : ℤ) (κ : ℕ → Option ℤ) (ok : ℕ → ℤ → Bool)
    (L a k : ℕ) : Bool :=
  (List.range' a k).all fun i => (letters L).all fun x =>
    EquivB n (stepS n o κ ok (M.code i) x) (M.code (M.qstep i x))

/-- **The numbered machine follows `Spec`** once its moves agree with `stepS`, checked in `Q`
pieces of `B` states. -/
theorem Machine.spec_of_stepOKR {M : Machine} {B Q : ℕ} (hQ : M.size ≤ Q * B)
    (h : ∀ q < Q, M.StepOKR n o κ ok L (q * B) B = true) (i : ℕ) (x : Letter L) :
    Spec n o κ ok (M.code i) x (M.code (M.qstep i x)) := by
  by_cases hi : i < M.size
  · have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hQ; omega
    have hq : i / B < Q := by
      rw [Nat.div_lt_iff_lt_mul hB]; omega
    have := h _ hq
    simp only [Machine.StepOKR, List.all_eq_true, List.mem_range'_1] at this
    exact spec_of_equiv (spec_stepS _ x)
      (this i ⟨Nat.div_mul_le_self i B, by
        have := Nat.lt_div_mul_add (a := i) hB; omega⟩ x (mem_letters x))
  · rw [M.code_of_le (not_lt.1 hi), M.qstep_of_le (not_lt.1 hi), M.code_of_le le_rfl]
    rfl

end Regions.Sweep
