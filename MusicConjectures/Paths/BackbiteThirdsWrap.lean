module

public import MusicConjectures.Paths.BackbiteThirdsRing

/-!
# Steps 3 and 4: the cases that go round the ring

A case of the two books of `BackbiteThirdsRules` holds for `n` notes when its stretch of the ring,
and those of the cases it needs, fit in `n` notes. For 25 to 43 notes some do not. A short book for
this number of notes, read modulo `n`, does these cases again; it may refer to the general cases
that hold for `n`, and to its own (`sweptAt`, `startedAt`). A list then says which case of the short
book stands for each general one that is needed and does not hold (`stands`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Thirds

open List SimpleGraph Backbite.Tree Backbite.Share

/-! ### The rules -/

/-- The note numbered `a` in a general book, modulo `n`. -/
def wrap (n a : ℕ) : ℕ := Nat.mod (Nat.add a (Nat.sub (Nat.mul 2 n) 30)) n

/-- Some note is twice in the row. -/
noncomputable def twice (r : Row) : Bool :=
  List.rec false (fun x r ih => Option.rec ih (fun a => has a r || ih) x) r

/-- `cutTo` modulo `n`: the steps of 4 may go, and the rails from the block up to `m`. -/
def cutAt (n m z y : ℕ) : Bool :=
  !isStep (ringPar n) 3 z y ||
    Nat.ble (Nat.mod (Nat.add (bif Nat.beq y (up (ringPar n) 3 z) then z else y) 11) n)
      (Nat.sub m 19)

/-- `longer` modulo `n`. -/
noncomputable def longerAt (n m t b : ℕ) (r : Row) : Bool :=
  Nat.ble 1 b && (every (fun v => con (Nat.mod (Nat.add v (Nat.sub n 11)) n)
      (Nat.mod (Nat.add v (Nat.sub n 8)) n) r) (Nat.add 9 b) 0 &&
    ((match r with
      | some x :: _ => Nat.ble (Nat.mod (Nat.add x (Nat.sub (Nat.add n 2) (Nat.mod b n))) n) 6
      | _ => false) || (Nat.beq t 1 && Nat.ble m (Nat.add 30 b))))

/-- The rules of the sweep on `n` notes: `B` is the general book, `C` the one for `n` notes, `i` the
case. The reasons: `b < 100`, the block has grown by `b` notes; `100 + 2 j`, the general case `j`;
`101 + 2 j`, the case `j` of `C`, treated before. -/
noncomputable def sweepAt (n N : ℕ) (B C : Lean.RArray ℕ) (i m t : ℕ) : Kit where
  cut := cutAt n m
  stop k r _ _ := Bool.rec
    (force (Nat.div (Nat.sub k 100) 2) fun j => Bool.rec
      (Nat.blt j N && force (B.get j) fun e =>
        Nat.ble (least e) n && (Nat.ble (lim e) m && ((Nat.beq (tag e) 0 ||
          (Nat.beq t 1 && Nat.beq (lim e) m)) && emb (wrap n) r false (row e))))
      (Nat.blt j i && force (C.get j) fun e =>
        Nat.ble (lim e) m && ((Nat.beq (tag e) 0 ||
          (Nat.beq t 1 && Nat.beq (lim e) m)) && emb (fun a => a) r false (rowOf e)))
      (Nat.beq (Nat.mod k 2) 1))
    (longerAt n m t k r) (Nat.blt k 100)
  bad r := twice r || (Nat.beq t 1 &&
    lacks (ringPar n) (known fun v => Nat.blt (Nat.sub m 30) v && Nat.ble v (Nat.sub n 12)) r 1)

/-- The case `i` of the book `C` passes. -/
noncomputable def sweepsAt (n N : ℕ) (B C : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) : Bool :=
  force (C.get i) fun e => force (lim e) fun m => force (tag e) fun t =>
    Nat.ble 19 m && forceRow (rowOf e) fun r =>
      insideB (ringPar n) r && run (ringPar n) (sweepAt n N B C i m t) ops [r]

/-- The rules of the start on `n` notes. The reasons: `99`, fewer joints; `e + 10 s`, a block, the
first note `e - 2` above its top, read upwards or downwards; `100 + 4 j + s`, the general case `j`;
`102 + 4 j + s`, the case `j` of `C`, treated before. -/
noncomputable def startAt (n N : ℕ) (B C : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut _ _ := true
  stop k r a b := match r with
    | some x :: _ => Bool.rec
      (Bool.rec
        (Nat.ble a b && force (Nat.div (Nat.sub k 100) 4) fun j => Bool.rec
          (Nat.blt j N && force (B.get j) fun e => Nat.ble (least e) n &&
            emb (fun a => seenMod n (Nat.mod k 2) x (wrap n a)) r false (row e))
          (Nat.blt j i && emb (seenMod n (Nat.mod k 2) x) r false (rowOf (C.get j)))
          (Nat.ble 2 (Nat.mod k 4)))
        (force (seenMod n (Nat.div k 10) x (Nat.sub (Nat.add n 2) (Nat.mod k 10))) fun t =>
          Nat.ble (Nat.mod k 10) 6 &&
            (Nat.beq (seenMod n (Nat.div k 10) t (Nat.sub (Nat.add n (Nat.mod k 10)) 2)) x &&
              every (fun v => con (seenMod n (Nat.div k 10) t (Nat.add v (Nat.sub n 11)))
                (seenMod n (Nat.div k 10) t (Nat.add v (Nat.sub n 8))) r) 9 0))
        (Nat.blt k 99))
      (Nat.blt a b) (Nat.beq k 99)
    | _ => false
  bad := twice

/-- The case `i` of the book `C` passes. -/
noncomputable def startsAt (n N : ℕ) (B C : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) : Bool :=
  forceRow (rowOf (C.get i)) fun r =>
    insideB (ringPar n) r && run (ringPar n) (startAt n N B C i) ops [r]

/-- One step of `stands`: the general entry `e`; `ih` treats the entries after it. -/
noncomputable def stand (n u M : ℕ) (C : Lean.RArray ℕ) (ih : List ℕ → Bool) (H : List ℕ) (e : ℕ) :
    Bool :=
  Bool.rec
    (match H with
      | [] => false
      | h :: H => (Nat.blt h M && force (C.get h) fun e' =>
          Nat.beq (lim e) (lim e') && (Nat.beq (tag e) (tag e') &&
            emb (fun a => a) ((row e).map (Option.map (wrap n))) false (rowOf e'))) && ih H)
    (ih H) (Nat.ble (least e) n || Nat.blt u (used e))

/-- From the case `j` of the general book `B` on, `N` cases: each one that is used for at most `u`
free notes holds for `n` notes, or is, modulo `n`, the next one of the list, a case of `C`. -/
noncomputable def stands (n u M : ℕ) (B C : Lean.RArray ℕ) (N : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih j H => force (B.get j) (stand n u M C (ih (Nat.succ j)) H)) N

/-! ### The rules are right -/

section

variable {V : Type*} {g : ℕ → V} {r : Row} {l : List V}

theorem mem_of_fits (hf : Fits g r l) {a : ℕ} (h : some a ∈ r) : g a ∈ l := by
  induction r generalizing l with
  | nil => simp at h
  | cons x r ih =>
    rcases x with _ | b
    · obtain ⟨u, l', rfl, hf⟩ := hf
      exact mem_append_right _ (ih hf (by simpa using h))
    · obtain ⟨l', rfl, hf⟩ := hf
      rcases mem_cons.mp h with h | h
      · rw [Option.some.inj h]; exact mem_cons_self
      · exact mem_cons_of_mem _ (ih hf h)

theorem not_fits_of_twice (h : twice r = true) (hl : l.Nodup) : ¬Fits g r l := by
  induction r generalizing l with
  | nil => simp [twice] at h
  | cons x r ih =>
    intro hf
    rcases x with _ | b
    · obtain ⟨u, l', rfl, hf⟩ := hf
      exact ih h (nodup_append.mp hl).2.1 hf
    · obtain ⟨l', rfl, hf⟩ := hf
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · exact (nodup_cons.mp hl).1 (mem_of_fits hf (has_iff.mp h))
      · exact ih h (nodup_cons.mp hl).2 hf

theorem fits_map {g' : ℕ → V} {φ : ℕ → ℕ} (hg : ∀ a, g' (φ a) = g a) (hf : Fits g r l) :
    Fits g' (r.map (Option.map φ)) l := by
  induction r generalizing l with
  | nil => exact hf
  | cons x r ih =>
    rcases x with _ | b
    · obtain ⟨u, l', rfl, hf⟩ := hf
      exact ⟨u, l', rfl, ih hf⟩
    · obtain ⟨l', rfl, hf⟩ := hf
      exact ⟨l', by rw [hg], ih hf⟩

end

variable {V : Type*} {G D : SimpleGraph V} [Ring V] {n : ℕ} {f : ℤ → V}

theorem f_mod (h : Line n 3 4 G D f) (a : ℕ) : f (a % n : ℕ) = f a := by
  rw [h.eq, ← dvd_neg, neg_sub, Int.natCast_emod]
  exact Int.dvd_self_sub_emod

theorem note_mod (h : Line n 3 4 G D f) {a : ℕ} {i : ℤ} {k : ℤ} (e : (a : ℤ) = i + n * k) :
    note (ringPar n) f (a % n) = f i := by
  change f ((a % n : ℕ) - (0 : ℕ)) = f i
  rw [Nat.cast_zero, sub_zero, f_mod h, h.eq]
  exact ⟨k, by rw [e]; ring⟩

theorem note_wrap (hn : 15 ≤ n) (h : Line n 3 4 G D f) (a : ℕ) :
    note (ringPar n) f (wrap n a) = mid f a :=
  note_mod h (k := 2) (a := a + (2 * n - 30)) (by push_cast [show 30 ≤ 2 * n by omega]; ring)

theorem kept_of_cutAt (hn : 12 ≤ n) (h : Line n 3 4 G D f) {m : ℕ} (hm : 19 ≤ m) {l l' : List V}
    (hk : Keeps (ringPar n) (cutAt n m) f l l') : Kept n m f l l' := by
  have w := ringWindow (by omega) h
  intro i h4 h5 h6
  rcases hk _ _ h6 with h7 | ⟨a, b, ha, hb, hc, h10⟩
  · exact h7
  exfalso
  have st : isStep (ringPar n) 3 a b = true := by
    rw [isStep_iff w (by omega) ha hb]
    rcases h10 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl (by rw [← e2]; exact line_add h _ _ e1)
    · right
      have h1 := line_add h _ _ (e1 : f i = f (b - (0 : ℕ)))
      have h2 : note (ringPar n) f a = f (b - (0 : ℕ) + 3) := e2 ▸ h1
      have h3 := (h.eq.mp h2)
      refine h.eq.mpr ?_
      change (n : ℤ) ∣ (b - (0 : ℕ)) - (a - (0 : ℕ) - (3 : ℕ))
      rw [← dvd_neg]; convert h3 using 1; push_cast; ring
  -- the lower note `v` of the rail
  have key : ∀ v, f i = note (ringPar n) f v → Nat.ble (Nat.mod (Nat.add v 11) n) (Nat.sub m 19) →
      False := by
    intro v e hv
    obtain ⟨k, hk⟩ := h.eq.mp e
    have hv : (v + 11) % n ≤ m - 19 := Nat.ble_eq.mp hv
    have e1 : ((v + 11 : ℕ) : ℤ) % n = i + 11 := by
      have : ((v + 11 : ℕ) : ℤ) = i + 11 + n * (-k) := by
        change i - (v - (0 : ℕ)) = n * k at hk
        push_cast at hk ⊢; linear_combination -hk
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [← Int.natCast_emod] at e1
    omega
  simp only [cutAt, st, Bool.not_true, Bool.false_or] at hc
  rcases h10 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : b = up (ringPar n) 3 a := w.eq_up ha hb (by omega) (by
      change note (ringPar n) f b = _
      rw [← e2]; exact line_add h _ _ e1)
    rw [this, Nat.beq_refl] at hc
    exact key a e1 hc
  · cases hb' : Nat.beq b (up (ringPar n) 3 a) <;> rw [hb'] at hc
    · exact key b e1 hc
    · -- then `a` and `b` are both 3 above the other
      have h1 := w.up (d := 3) ha (by omega) (Nat.eq_of_beq_eq_true hb' ▸ hb)
      rw [← Nat.eq_of_beq_eq_true hb'] at h1
      have h2 : f (a - (0 : ℕ)) = f (b - (0 : ℕ) + 3) := by
        have := line_add h _ _ (e1 : f i = f (b - (0 : ℕ)))
        exact e2.symm.trans this
      obtain ⟨x, hx⟩ := h.eq.mp h1
      obtain ⟨y, hy⟩ := h.eq.mp h2
      change (b - (0 : ℕ) : ℤ) - (a - (0 : ℕ) + (3 : ℕ)) = n * x at hx
      have : (n : ℤ) ∣ 6 := ⟨-(x + y), by push_cast at hx hy ⊢; linear_combination -hx - hy⟩
      have := Int.le_of_dvd (by norm_num) this
      omega

omit [Ring V] in
theorem lost_known {k : ℕ → Bool} {r : Row} (w : Window (ringPar n) 4 f)
    (hb : lacks (ringPar n) (known k) r 1 = true) (hr : Inside (ringPar n) r) {l : List V}
    (hl : l.Nodup) (hf : Fits (note (ringPar n) f) r l)
    (key : ∀ v, k v = true → Con (note (ringPar n) f v) (note (ringPar n) f (v + 3)) l) :
    False := by
  refine lacks_spec w hb hr (l₁ := []) hl hf (fun _ => .inl ⟨rfl, rfl⟩) fun a b _ hb' _ => ?_
  rcases mem_known hb' with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
  · exact key a h4
  · exact Share.Con.symm (key b h4)

theorem longerAt_spec (hn : 15 ≤ n) (h : Line n 3 4 G D f) {m t b : ℕ} {r : Row}
    (hb : longerAt n m t b r = true) {l : List V} (hf : Fits (note (ringPar n) f) r l) : 1 ≤ b ∧
      (∀ i : ℤ, -11 ≤ i → i < b - 2 → Con (f i) (f (i + 3)) l) ∧
      ((∃ e : ℤ, b - 2 ≤ e ∧ e ≤ b + 4 ∧ l.head? = some (f e)) ∨ (t = 1 ∧ m ≤ 30 + b)) := by
  simp only [longerAt, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1, fun i h4 h5 => ?_, h3.imp (fun h' => ?_) id⟩
  · have := (con_spec (every_spec h2 (i := (i + 11).toNat) (Nat.zero_le _)
      (by change _ < 0 + (9 + b); omega)) hf).2.2
    change Con (note (ringPar n) f (((i + 11).toNat + (n - 11)) % n))
      (note (ringPar n) f (((i + 11).toNat + (n - 8)) % n)) l at this
    rwa [show note (ringPar n) f _ = f i from note_mod h (k := 1)
        (a := (i + 11).toNat + (n - 11)) (by push_cast [show 11 ≤ n by omega]; omega),
      show note (ringPar n) f _ = f (i + 3) from note_mod h (k := 1)
        (a := (i + 11).toNat + (n - 8)) (by push_cast [show 8 ≤ n by omega]; omega)] at this
  · split at h'
    · next x _ =>
      have h' : (x + (n + 2 - b % n)) % n ≤ 6 := Nat.ble_eq.mp h'
      refine ⟨b - 2 + ((x + (n + 2 - b % n)) % n : ℕ), by omega, by omega, ?_⟩
      rw [hf.head? rfl]
      congr 1
      change f (x - (0 : ℕ)) = _
      have hb := Nat.mod_lt b (by omega : 0 < n)
      have e1 := Int.emod_add_mul_ediv ((x + (n + 2 - b % n) : ℕ) : ℤ) n
      have e2 := Int.emod_add_mul_ediv (b : ℤ) n
      have e3 : ((n + 2 - b % n : ℕ) : ℤ) = n + 2 - b % n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h.eq]
      refine ⟨((x + (n + 2 - b % n) : ℕ) : ℤ) / n - 1 - b / n, ?_⟩
      rw [Int.natCast_emod]
      have e4 : ((x + (n + 2 - b % n) : ℕ) : ℤ) = x + (n + 2 - b % n) := by
        rw [Nat.cast_add, e3]
      rw [e4] at e1 ⊢
      push_cast
      linear_combination -e1 + e2
    · simp at h'

/-- What a case of a book for `n` notes says. -/
def SweptAt (n : ℕ) (r : Row) (m t : ℕ) (G D : SimpleGraph V) : Prop :=
  ∀ f l, Line n 3 4 G D f → IsHamPath G l → (t = 1 → Above n m f l) →
    Fits (note (ringPar n) f) r l → Grown n m t G f l

/-- **The book of the sweep for `n` notes**: when every case passes, every case is right. -/
theorem sweptAt (hn : 15 ≤ n) {N M : ℕ} {B C : Lean.RArray ℕ}
    (hB : ∀ j < N, least (B.get j) ≤ n →
      Swept n (row (B.get j)) (lim (B.get j)) (tag (B.get j)) G D)
    (hC : ∀ i < M, ∃ ops, sweepsAt n N B C i ops = true) :
    ∀ i < M, SweptAt n (rowOf (C.get i)) (lim (C.get i)) (tag (C.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi f l h hl ha hf
  obtain ⟨ops, hrun⟩ := hC i hi
  simp only [sweepsAt, force_eq, forceRow_eq] at hrun
  generalize C.get i = e at hrun ha hf ⊢
  generalize lim e = m at hrun ha ⊢
  generalize tag e = t at hrun ha ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq] at hrun
  obtain ⟨hm, hr, hrun⟩ := hrun
  have w := ringWindow (by omega) h
  have hr := insideB_spec hr
  refine run_spec (P := ringPar n) w h ringSmall (fun k r a b l' hs hr hf hL _ hk => ?_)
    (fun r hb hr hf => ?_) hl hrun (by simpa using hr) mem_cons_self hf
  · have hk := kept_of_cutAt (by omega) h hm hk
    dsimp only [sweepAt] at hs
    cases hk1 : Nat.blt k 100 <;> rw [hk1] at hs
    · dsimp only at hs
      rw [force_eq] at hs
      -- a case settled before
      have done : ∀ {m' t'}, ((t' = 1 → Above n m' f l') → Grown n m' t' G f l') → m' ≤ m →
          (t' = 0 ∨ (t = 1 ∧ m' = m)) → Grown n m t G f l := by
        intro m' t' hg h5 h6
        refine Grown.of_linked (hg fun ht => ?_) hL hk h5 fun ht => ?_
        · rcases h6 with h6 | ⟨h6, h8⟩
          · omega
          · rw [h8]; exact fun i h10 h11 => hk i h10 h11 (ha h6 i h10 h11)
        · rcases h6 with h6 | h6
          · omega
          · exact h6
      cases hk2 : Nat.beq (Nat.mod k 2) 1 <;> rw [hk2] at hs <;> dsimp only at hs <;>
        rw [force_eq] at hs <;>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hs
      · obtain ⟨h4, h9, h5, h6, h7⟩ := hs
        exact done (fun ha => hB _ h4 h9 f l' h (hL.isHamPath hl) ha
          (emb_spec (free := false) h7 (fun a _ _ => (note_wrap hn h a).symm) hf)) h5 h6
      · obtain ⟨h4, h5, h6, h7⟩ := hs
        exact done (fun ha => ih _ h4 (h4.trans hi) f l' h (hL.isHamPath hl) ha
          (emb_spec (free := false) h7 (fun _ _ _ => rfl) hf)) h5 h6
    · obtain ⟨h4, h5, h6⟩ := longerAt_spec hn h hs hf
      exact ⟨l', k, h4, hL, hk, h5, h6⟩
  · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
    · exact not_fits_of_twice hb hl.1 hf
    simp only [Bool.and_eq_true, Nat.beq_eq] at hb
    refine lost_known w hb.2 hr hl.1 hf fun v hv => ?_
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.sub_eq] at hv
    have := ha hb.1 v (by omega) (by omega)
    simpa [note] using this

/-- What a case of the start says, for `n` notes. -/
def StartedAt (n : ℕ) (r : Row) (G D : SimpleGraph V) : Prop :=
  ∀ f l, Line n 3 4 G D f → IsHamPath G l → Fits (note (ringPar n) f) r l → Begun n G D l

/-- **The book of the start for `n` notes**: when every case passes, every case is right. -/
theorem startedAt (hn : 15 ≤ n) {N M : ℕ} {B C : Lean.RArray ℕ}
    (hB : ∀ j < N, least (B.get j) ≤ n → Started n (row (B.get j)) G D)
    (hC : ∀ i < M, ∃ ops, startsAt n N B C i ops = true) :
    ∀ i < M, StartedAt n (rowOf (C.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi f l h hl hf
  obtain ⟨ops, hrun⟩ := hC i hi
  have w := ringWindow (by omega) h
  rw [startsAt, forceRow_eq] at hrun
  obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
  have hr := insideB_spec hr
  refine run_spec (P := ringPar n) w h ringSmall (fun k r a b l' hs hr hf hL hj hk => ?_)
    (fun r hb _ hf => not_fits_of_twice hb hl.1 hf) hl hrun (by simpa using hr) mem_cons_self hf
  dsimp only [startAt] at hs
  split at hs
  · next x r =>
    have T := fun s x a => note_turnTo (by omega : 0 < n) h s x a
    cases hk1 : Nat.beq k 99 <;> rw [hk1] at hs
    · cases hk2 : Nat.blt k 99 <;> rw [hk2] at hs <;> dsimp only at hs
      · obtain ⟨h4, hs⟩ := (Bool.and_eq_true _ _).mp hs
        have h4 := Nat.ble_eq.mp h4
        have done : Begun n G D l' → Begun n G D l := fun ⟨m, h7, h8⟩ =>
          ⟨m, hL.trans h7, h8.imp (fun h => by omega) id⟩
        rw [force_eq] at hs
        cases hk3 : Nat.ble 2 (Nat.mod k 4) <;> rw [hk3] at hs <;> dsimp only at hs
        · rw [force_eq] at hs
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
          obtain ⟨h5, h6, h7⟩ := hs
          have h' := turnTo_line h (Nat.mod k 2) x
          exact done (hB _ h5 h6 _ l' h' (hL.isHamPath hl) (emb_spec (free := false) h7
            (fun a _ _ => (note_wrap hn h' a).symm.trans (T _ _ _)) hf))
        · obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp hs
          have h5 := Nat.blt_eq.mp h5
          exact done (ih _ h5 (h5.trans hi) _ l' (turnTo_line h (Nat.mod k 2) x)
            (hL.isHamPath hl) (emb_spec (free := false) h6 (fun a _ _ => T _ _ _) hf))
      · rw [force_eq] at hs
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
        obtain ⟨h4, h5, h6⟩ := hs
        generalize seenMod n (Nat.div k 10) x _ = t at h5 h6
        have h' := turnTo_line h (Nat.div k 10) t
        have at' : ∀ (a : ℕ) (i : ℤ), (a : ℤ) = i + n → note (ringPar n) f
            (seenMod n (Nat.div k 10) t a) = turnTo (Nat.div k 10) t f i := fun a i e => by
          rw [← T]
          exact h'.eq.mpr ⟨1, by change ((a : ℤ) - (0 : ℕ)) - i = _; rw [e]; push_cast; ring⟩
        refine ⟨l', hL, .inr ⟨_, h', fun i h7 h8 => ?_, (Nat.mod k 10 : ℕ) - 2, by omega, by omega,
          ?_⟩⟩
        · have := (con_spec (every_spec h6 (i := (i + 11).toNat) (Nat.zero_le _) (by omega)) hf).2.2
          rwa [at' _ i (by change (((i + 11).toNat + (n - 11) : ℕ) : ℤ) = _; omega),
            at' _ (i + 3) (by change (((i + 11).toNat + (n - 8) : ℕ) : ℤ) = _; omega)] at this
        · rw [hf.head? rfl, ← h5]
          exact congrArg some (at' _ _ (by
            change ((n + k % 10 - 2 : ℕ) : ℤ) = ((k % 10 : ℕ) : ℤ) - 2 + n; omega))
    · exact ⟨l', hL, .inl (by have := Nat.blt_eq.mp hs; omega)⟩
  · simp at hs

omit [Ring V] in
/-- What `stands` checks. -/
theorem stands_spec {u M N a : ℕ} {B C : Lean.RArray ℕ} {H : List ℕ}
    (h : stands n u M B C N a H = true) {j : ℕ} (h1 : a ≤ j) (h2 : j < a + N)
    (hu : used (B.get j) ≤ u) : least (B.get j) ≤ n ∨ ∃ i < M, lim (B.get j) = lim (C.get i) ∧
      tag (B.get j) = tag (C.get i) ∧ emb (fun a => a) ((row (B.get j)).map (Option.map (wrap n)))
        false (rowOf (C.get i)) = true := by
  induction N generalizing a H with
  | zero => omega
  | succ N ih =>
    have h : stand n u M C (stands n u M B C N (a + 1)) H (B.get a) = true :=
      (force_eq (B.get a) _).symm.trans h
    unfold stand at h
    cases hc : (Nat.ble (least (B.get a)) n || Nat.blt u (used (B.get a))) <;> rw [hc] at h <;>
      dsimp only at h
    · rcases H with _ | ⟨i, H⟩
      · simp at h
      obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
      rcases h1.eq_or_lt with rfl | h1
      · rw [force_eq] at h3
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h3
        exact .inr ⟨i, h3⟩
      · exact ih h4 h1 (by omega)
    · rcases h1.eq_or_lt with rfl | h1
      · simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
        exact .inl (hc.resolve_right (by omega))
      · exact ih h h1 (by omega)

/-- Every general case used for at most `u` free notes holds for `n` notes. -/
theorem swept_used (hn : 15 ≤ n) {N M u : ℕ} {B C : Lean.RArray ℕ} {H : List ℕ}
    (hB : ∀ j < N, least (B.get j) ≤ n →
      Swept n (row (B.get j)) (lim (B.get j)) (tag (B.get j)) G D)
    (hC : ∀ i < M, ∃ ops, sweepsAt n N B C i ops = true) (hH : stands n u M B C N 0 H = true) :
    ∀ j < N, used (B.get j) ≤ u →
      Swept n (row (B.get j)) (lim (B.get j)) (tag (B.get j)) G D := by
  intro j hj hu
  rcases stands_spec hH (Nat.zero_le _) (by omega) hu with h | ⟨i, hi, h1, h2, h3⟩
  · exact hB j hj h
  · intro f l h hl ha hf
    rw [h1, h2] at ha ⊢
    exact sweptAt hn hB hC i hi f l h hl ha
      (emb_spec (free := false) h3 (fun _ _ _ => rfl) (fits_map (note_wrap hn h) hf))

/-- Every general case of the start that is used holds for `n` notes. -/
theorem started_used (hn : 15 ≤ n) {N M u : ℕ} {B C : Lean.RArray ℕ} {H : List ℕ}
    (hB : ∀ j < N, least (B.get j) ≤ n → Started n (row (B.get j)) G D)
    (hC : ∀ i < M, ∃ ops, startsAt n N B C i ops = true) (hH : stands n u M B C N 0 H = true) :
    ∀ j < N, used (B.get j) ≤ u → Started n (row (B.get j)) G D := by
  intro j hj hu
  rcases stands_spec hH (Nat.zero_le _) (by omega) hu with h | ⟨i, hi, -, -, h3⟩
  · exact hB j hj h
  · exact fun f l h hl hf => startedAt hn hB hC i hi f l h hl
      (emb_spec (free := false) h3 (fun _ _ _ => rfl) (fits_map (note_wrap hn h) hf))

end Backbite.Thirds
