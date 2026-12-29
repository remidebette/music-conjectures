module

public import MusicConjectures.Paths.BackbiteThirdsChecks

/-!
# Steps 3 and 4: from any row to one with nothing left free

On a ring of `n ≥ 47` notes, backbites lead from any row of the steps 3 and 4 to a **full** one
(`exists_full`): a row that has every rail but those that cross one place of the ring, the seam.
The cases are in the two books of `BackbiteThirdsRules`, checked in `BackbiteThirdsChecks`.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Thirds

open List SimpleGraph Backbite.Tree Backbite.Share

variable {V : Type*} {G D : SimpleGraph V} [Ring V] {n : ℕ} {f : ℤ → V}

theorem started_all (hn : 47 ≤ n) : ∀ i < 523, Started (par 9 51) startBook n i G D :=
  started (by omega) (by omega) (by omega) (by omega) (by omega) startBook_ok

theorem swept_all (hn : 47 ≤ n) : ∀ i < 1883, Swept (par 19 60) sweepBook n i G D :=
  swept (by omega) (by omega) (by omega) (by omega) sweepBook_ok

/-- The row has every rail from the notes after `r`, up to the seam: `r` notes are free. -/
def Free (n r : ℕ) (f : ℤ → V) (l : List V) : Prop :=
  ∀ i : ℤ, r < i → i ≤ n - 3 → Con (f i) (f (i + 3)) l

theorem settles_spec {m : ℕ} {R T : List ℕ} (h : settles m R T = true) {x : ℕ} (hx : x ∈ R) :
    ∃ j < 1883, sweepBook.get j / 1000 = x ∧ lim (sweepBook.get j) ≤ 30 + m ∧
      (tag (sweepBook.get j) = 0 ∨ (m < 22 ∧ lim (sweepBook.get j) = 30 + m)) := by
  induction R generalizing T with
  | nil => simp at hx
  | cons y R ih =>
    rcases T with _ | ⟨j, T⟩
    · exact absurd h Bool.false_ne_true
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases mem_cons.mp hx with rfl | hx
    · rw [force_eq] at h1
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h1
      exact ⟨j, h1⟩
    · exact ih h2 hx

theorem eq_of_shift (h : Line n 3 4 G D f) {i j : ℤ} (e : i = j + n) : f i = f j :=
  h.eq.mpr (by rw [e]; simp)

omit [Ring V] in
/-- A step that no backbite may take away stays. -/
theorem con_of_keeps {P : Par} {l l' : List V} (h : Keeps P (fun _ _ => false) f l l') {u v : V}
    (hc : Con u v l) : Con u v l' := by
  rcases h u v hc with h | ⟨_, _, _, _, h, _⟩
  · exact h
  · simp at h

omit [Ring V] in
theorem note_three (lo hi : ℕ) (f : ℤ → V) (v : ℕ) :
    note (par lo hi) f (v + 3) = f ((v : ℤ) - 30 + 3) := by
  change f (((v + 3 : ℕ) : ℤ) - (30 : ℕ)) = _
  congr 1; push_cast; ring

/-- The row begins in one of the 216 ways, or its reverse does. -/
theorem exists_root (hn : 47 ≤ n) (h : Line n 3 4 G D f) {l : List V} (hl : IsHamPath G l)
    (blk : ∀ v : ℕ, 19 ≤ v → v ≤ 27 → Con (f ((v : ℤ) - 30)) (f ((v : ℤ) - 30 + 3)) l)
    {a : ℕ} (ha : 28 ≤ a) (ha' : a ≤ 34) (hh : l.head? = some (f ((a : ℤ) - 30))) :
    ∃ x ∈ sweepRoots, ∃ l', Linked G l l' ∧ (∀ u v, Con u v l → Con u v l') ∧
      ∀ lo hi, Fits (note (par lo hi) f) (dec x) l' := by
  have w : Window (par 15 57) 4 f := window h (by omega) (by omega)
  obtain ⟨ops, hrun⟩ := passAll_spec split_ok ha (by change a < 28 + 7; omega)
  refine run_spec (P := par 15 57) (K := splitKit) w h (small (by omega) (by omega)) (l := l)
    (fun k r _ _ l' hs _ hf' hL _ hk => ?_) (fun r hb hr hf' => ?_) hl hrun ?_ mem_cons_self ?_
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hs
    refine ⟨sweepRoots.getD k 0, ?_, l', hL, fun u v => con_of_keeps hk, fun lo hi =>
      emb_spec (free := false) h2 (fun _ _ _ => rfl) hf'⟩
    have h3 : k < sweepRoots.length := by
      rw [show sweepRoots.length = 216 by decide +kernel]; exact Nat.blt_eq.mp h1
    rw [getD_eq_getElem _ _ h3]
    exact getElem_mem h3
  · refine lacks_spec w hb hr (l₁ := []) hl.1 hf' (fun _ => .inl ⟨rfl, rfl⟩)
      fun a b ha hb' hb'' => ?_
    rcases mem_known hb' with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;>
      simp only [Bool.and_eq_true, Nat.ble_eq] at h4 <;> rw [note_three]
    · exact blk a h4.1 h4.2
    · exact Share.Con.symm (blk b h4.1 h4.2)
  · intro x hx b hb
    obtain rfl := by simpa using hx
    obtain rfl : b = a := by simpa using hb
    exact ⟨by change 15 ≤ _; omega, by change _ ≤ 57; omega⟩
  · rcases l with _ | ⟨y, l⟩
    · simp at hh
    · obtain rfl : y = f ((a : ℤ) - 30) := by simpa using hh
      exact ⟨l, rfl, l, [], by simp, rfl⟩

/-- **One step of the sweep**: with `r` notes free, backbites leave fewer free. -/
theorem exists_less (hn : 47 ≤ n) (h : Line n 3 4 G D f) {r : ℕ} (h0 : 0 < r) (hr : r + 12 ≤ n)
    {l : List V} (hl : IsHamPath G l) (hf : Free n r f l) {e : ℤ} (he : -2 ≤ e) (he' : e ≤ 4)
    (hh : l.head? = some (f e)) : ∃ f' l' r', Line n 3 4 G D f' ∧ Linked G l l' ∧ r' < r ∧
      Free n r' f' l' ∧ (r' = 0 ∨ ∃ e : ℤ, -2 ≤ e ∧ e ≤ 4 ∧ l'.head? = some (f' e)) := by
  have w : Window (par 19 60) 4 f := window h (by omega) (by omega)
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, e = (a : ℤ) - 30 := ⟨(e + 30).toNat, by omega⟩
  obtain ⟨x, hx, l₁, hL, hc, hfx⟩ := exists_root hn h hl (fun v h1 h2 => by
    have := hf ((v : ℤ) - 30 + n) (by omega) (by omega)
    rwa [eq_of_shift h (j := (v : ℤ) - 30) rfl,
      eq_of_shift h (i := (v : ℤ) - 30 + n + 3) (j := (v : ℤ) - 30 + 3) (by ring)] at this)
    (by omega) (by omega) hh
  have hf₁ : Free n r f l₁ := fun i h1 h2 => hc _ _ (hf i h1 h2)
  -- the entry of the book
  obtain ⟨m, m1, m2, m3, m4⟩ : ∃ m, 1 ≤ m ∧ m ≤ 22 ∧ m ≤ r ∧ (m < 22 → m = r) :=
    ⟨min r 22, by omega, by omega, by omega, by omega⟩
  obtain ⟨T, hT⟩ := passAll_spec last_ok m1 (by
    rw [show sweepLast.length = 22 by decide +kernel]; omega)
  obtain ⟨j, h1, rfl, h2, h3⟩ := settles_spec hT hx
  generalize hM : lim (sweepBook.get j) = M at h2 h3
  obtain ⟨l₂, b, h4, h5, h6, h7, h8⟩ := swept_all hn j h1 f l₁ h (hL.isHamPath hl) (fun ht => by
    intro v h1 h2 h4
    rw [note_three]
    have h2 : v + 3 ≤ 60 := h2.2
    rw [hM] at h4
    exact hf₁ ((v : ℤ) - 30) (by omega) (by omega)) (hfx 19 60)
  rw [hM] at h6 h8
  refine ⟨fun i => f (b + i), l₂, r - b, h.up b, hL.trans h5, by omega, fun i h9 h10 => ?_, ?_⟩
  · rcases le_or_gt (b + i : ℤ) (n - 12) with h11 | h11
    · have h12 := hf₁ (b + i) (by omega) (by omega)
      rw [add_assoc] at h12
      rcases h6 _ _ h12 with h13 | ⟨u, v, h13, h14, h15, h16⟩
      · exact h13
      · rw [← add_assoc] at h16
        obtain ⟨v, -, h17, h18, h19⟩ := cutTo_rail w (by decide) h13 h14 h15 h16 (line_add h)
        have h20 := Int.eq_zero_of_abs_lt_dvd (h.eq.mp h17) (by
          change |(b + i : ℤ) - (v - (30 : ℕ))| < n
          rw [abs_lt]; omega)
        change (b + i : ℤ) - (v - (30 : ℕ)) = 0 at h20
        omega
    · obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = b + i - n + 30 := ⟨(b + i - n + 30).toNat, by omega⟩
      have := h7 v (by omega) (by omega)
      rw [note_three] at this
      rwa [← eq_of_shift h (i := (b : ℤ) + (i + 3)) (j := (v : ℤ) - 30 + 3) (by omega),
        show note (par 19 60) f v = f ((b : ℤ) + i) from
          (eq_of_shift h (by change _ = (v : ℤ) - (30 : ℕ) + n; omega)).symm] at this
  · rcases h8 with ⟨x, h8, h9, h10⟩ | ⟨h8, h9⟩
    · refine .inr ⟨(x : ℤ) - 30 - b, by omega, by omega, ?_⟩
      have e : (b : ℤ) + (x - 30 - b) = x - (30 : ℕ) := by push_cast; ring
      change _ = some (f ((b : ℤ) + (x - 30 - b)))
      rw [h8, e]
      rfl
    · left; omega

/-- From any row, backbites lead to one with a block. -/
theorem exists_block (hn : 47 ≤ n) (h : ∀ v : V, ∃ f, Line n 3 4 G D f ∧ f 0 = v) {l : List V}
    (hl : IsHamPath G l) : ∃ l', Linked G l l' ∧ Block n G D l' := by
  induction hj : joints D l using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hj
    suffices hB : Begun n G D l by
      obtain ⟨l', h1, h2 | h2⟩ := hB
      · obtain ⟨m, h3, h4⟩ := ih _ h2 (h1.isHamPath hl) rfl
        exact ⟨m, h1.trans h3, h4⟩
      · exact ⟨l', h1, h2⟩
    have key : ∀ f, Line n 3 4 G D f → ∀ t, (l = f 0 :: f 3 :: t ∨ l = f 0 :: f 4 :: t) →
        Begun n G D l := by
      rintro f h t (e | e)
      · refine started_all hn 522 (by omega) f l h hl ?_
        rw [show rowOf (startBook.get 522) = [some 30, some 33, none] by decide +kernel, e]
        exact ⟨_, rfl, _, rfl, t, [], by simp, rfl⟩
      · refine started_all hn 332 (by omega) f l h hl ?_
        rw [show rowOf (startBook.get 332) = [some 30, some 34, none] by decide +kernel, e]
        exact ⟨_, rfl, _, rfl, t, [], by simp, rfl⟩
    obtain ⟨g, hg, -⟩ := h 0
    have h01 : g 0 ≠ g 1 := fun e => by
      have := Int.eq_zero_of_abs_lt_dvd (hg.eq.mp e) (by norm_num; omega)
      omega
    rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
    · exact absurd (hl.2.1 (g 0)) (by simp)
    · exact absurd ((mem_singleton.mp (hl.2.1 (g 0))).trans (mem_singleton.mp (hl.2.1 (g 1))).symm)
        h01
    obtain ⟨f, hf, rfl⟩ := h s
    have hd := hf.down 0
    rcases hf.adj.mp (isChain_cons_cons.mp hl.2.2).1 with e | e | e | e
    · exact key f hf l (.inl (by rw [e]; simp))
    · exact key _ hd l (.inl (by rw [e]; simp))
    · exact key f hf l (.inr (by rw [e]; simp))
    · exact key _ hd l (.inr (by rw [e]; simp))

/-- **Nothing left free**: from any row, backbites lead to one that has every rail but those across
the seam. -/
theorem exists_full (hn : 47 ≤ n) (h : ∀ v : V, ∃ f, Line n 3 4 G D f ∧ f 0 = v) {l : List V}
    (hl : IsHamPath G l) : ∃ f l', Line n 3 4 G D f ∧ Linked G l l' ∧ Free n 0 f l' := by
  obtain ⟨l₀, hL, f, hf, h1, e, h2, h3, h4⟩ := exists_block hn h hl
  have key : ∀ r f l₁, Line n 3 4 G D f → Linked G l l₁ → r + 12 ≤ n → Free n r f l₁ →
      (r = 0 ∨ ∃ e : ℤ, -2 ≤ e ∧ e ≤ 4 ∧ l₁.head? = some (f e)) →
      ∃ f l', Line n 3 4 G D f ∧ Linked G l l' ∧ Free n 0 f l' := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro f l₁ hf hL hr hF he
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · exact ⟨f, l₁, hf, hL, hF⟩
      obtain h' | ⟨e, h1, h2, h3⟩ := he
      · omega
      obtain ⟨f', l', r', h4, h5, h6, h7, h8⟩ :=
        exists_less hn hf h0 hr (hL.isHamPath hl) hF h1 h2 h3
      exact ih r' h6 f' l' h4 (hL.trans h5) (by omega) h7 h8
  refine key (n - 12) f l₀ hf hL (by omega) (fun i h5 h6 => ?_) (.inr ⟨e, h2, h3, h4⟩)
  have := h1 (i - n) (by omega) (by omega)
  rwa [← eq_of_shift hf (i := i) (j := i - n) (by ring),
    ← eq_of_shift hf (i := i + 3) (j := i - n + 3) (by ring)] at this

end Backbite.Thirds
