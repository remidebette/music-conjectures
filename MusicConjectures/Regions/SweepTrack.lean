module

public import MusicConjectures.Regions.SweepMachine

/-!
# Regions read along the values: the machine accepts exactly the connected words

For a numbered machine whose moves follow `Spec` (checked by the kernel for each grid), the
machine accepts a word with at most `B` cells exactly when its cells are connected
(`accepting_iff_connected`).

The proof follows the word value by value (`inv_take`); `HexOneTwoTrack` uses it for the
thirty-state machine of the hexagonal pads, a window of three values. After `c` letters the state describes the cells of value at most `c` (`Inv`).
A window gives, for each of the last `n + 1` values, whether it has a cell, its turn counted from
the last cell, and which of them are joined by cells up to `c` (`Conn`); every cell up to `c` is
joined to one of them. The dead state says the word is not connected, or has more than `B`
cells. Each move keeps this true:
* a new cell joins exactly the pieces it touches (`rtg_insert`);
* a piece that leaves the window can never be joined again, since cells touch only within
  `n + 1` values (`not_connected_of_closed`);
* a new cell at a turn that `ok` forbids cannot be in a connected set of at most `B` cells
  (`OkSound`).
-/

@[expose] public section

namespace Regions.Sweep

open StepsOneTwo HexOneTwo

variable {L : ℕ} (n : ℕ) (o : ℤ) (κ : ℕ → Option ℤ) (ok : ℕ → ℤ → Bool) (B : ℕ)

/-- `ok` allows every turn difference of two cells at most `n + 1` values apart in a connected
set of at most `B` cells. -/
def OkSound : Prop :=
  ∀ (β : ℤ → ℤ) (F : Finset ℤ), ((tGraph κ β).induce (F : Set ℤ)).Connected → F.card ≤ B →
    ∀ u ∈ F, ∀ v ∈ F, u < v → v - u ≤ n + 1 → ok (v - u).toNat (β v - β u) = true

/-- Cells touch only within `n + 1` values. -/
def KappaNear : Prop := ∀ d, n + 1 < d → κ d = none

variable (w : List (Letter L))

/-- The cells of `w` of value at most `c`. -/
def Fc (c : ℕ) : Finset ℤ := (cellSet w).filter (· ≤ (c : ℤ))

/-- Two values are joined by cells of `w` of value at most `c`. -/
def Conn (c : ℕ) (a b : ℤ) : Prop :=
  Relation.ReflTransGen (SStep (tGraph κ (turnZ o w)) (Fc w c : Set ℤ)) a b

/-- The word describes a region: its cells are connected, and there are at most `B`. -/
def Good : Prop :=
  ((tGraph κ (turnZ o w)).induce (cellSet w : Set ℤ)).Connected ∧ (cellSet w).card ≤ B

/-- The value of slot `k` of the window after `c` letters. -/
def slotVal (c : ℕ) (k : Fin (n + 1)) : ℤ := (c : ℤ) - n + (k : ℕ)

/-- What a window after `c` letters says. -/
def InvWin (c : ℕ) (s : Option St) : Prop :=
  isWin s = true ∧
  (∀ k : Fin (n + 1), pres s k = true ↔ slotVal n c k ∈ Fc w c) ∧
  (∀ k : Fin (n + 1), pres s k = true →
    rowS s k = turnZ o w (slotVal n c k) - turnF o w c) ∧
  (∀ k k' : Fin (n + 1), pres s k = true → pres s k' = true →
    (sameS s k k' = true ↔ Conn o κ w c (slotVal n c k) (slotVal n c k'))) ∧
  (∀ z ∈ Fc w c, ∃ k : Fin (n + 1), pres s k = true ∧ Conn o κ w c z (slotVal n c k))

/-- **What the state after `c` letters says about the cells up to `c`.** -/
def Inv (c : ℕ) (s : Option St) : Prop :=
  match s with
  | some .done => (∀ a ∈ Fc w c, ∀ b ∈ Fc w c, Conn o κ w c a b) ∧
      (∀ z ∈ Fc w c, z < (c : ℤ) - n)
  | some (.win _) => InvWin n o κ w c s
  | none => ¬Good o κ B w

variable {n o κ ok B w}

theorem inv_of_isWin {c : ℕ} {s : Option St} (h : isWin s = true) :
    Inv n o κ B w c s ↔ InvWin n o κ w c s := by
  rcases s with _ | (_ | _) <;> simp_all [isWin, Inv]

/-! ### Cells and joins -/

theorem mem_Fc {c : ℕ} {z : ℤ} : z ∈ Fc w c ↔ z ∈ cellSet w ∧ z ≤ c := by
  simp [Fc]

theorem zero_mem_Fc (c : ℕ) : (0 : ℤ) ∈ Fc w c := mem_Fc.2 ⟨zero_mem_cellSet w, by omega⟩

theorem mem_Fc_succ {c : ℕ} {z : ℤ} :
    z ∈ Fc w (c + 1) ↔ z ∈ Fc w c ∨ (z = ((c + 1 : ℕ) : ℤ) ∧ IsCellS w c) := by
  rw [mem_Fc, mem_Fc]
  constructor
  · rintro ⟨hz, hzc⟩
    by_cases h : z ≤ c
    · exact Or.inl ⟨hz, h⟩
    · have hz' : z = ((c + 1 : ℕ) : ℤ) := by push_cast at hzc ⊢; omega
      subst hz'
      exact Or.inr ⟨rfl, natCast_succ_mem_cellSet.1 hz⟩
  · rintro (⟨hz, hzc⟩ | ⟨rfl, hc⟩)
    · exact ⟨hz, by push_cast; omega⟩
    · exact ⟨natCast_succ_mem_cellSet.2 hc, le_refl _⟩

theorem Fc_succ_none {c : ℕ} (hc : ¬IsCellS w c) : Fc w (c + 1) = Fc w c := by
  ext z; rw [mem_Fc_succ]; constructor
  · rintro (h | ⟨-, h⟩); exact h; exact absurd h hc
  · exact Or.inl

theorem Fc_succ_some {c : ℕ} (hc : IsCellS w c) :
    (Fc w (c + 1) : Set ℤ) = insert (((c + 1 : ℕ) : ℤ)) (Fc w c : Set ℤ) := by
  ext z; simp only [Finset.mem_coe, Set.mem_insert_iff, mem_Fc_succ]
  constructor
  · rintro (h | ⟨rfl, -⟩); exact Or.inr h; exact Or.inl rfl
  · rintro (rfl | h); exact Or.inr ⟨rfl, hc⟩; exact Or.inl h

theorem not_mem_Fc_succ_self {c : ℕ} : (((c + 1 : ℕ) : ℤ)) ∉ Fc w c := by
  simp [mem_Fc]

theorem conn_refl {c : ℕ} (a : ℤ) : Conn o κ w c a a := Relation.ReflTransGen.refl

theorem Conn.symm {c : ℕ} {a b : ℤ} (h : Conn o κ w c a b) : Conn o κ w c b a := rtg_symm h

theorem Conn.trans {c : ℕ} {a b d : ℤ} (h : Conn o κ w c a b) (h' : Conn o κ w c b d) :
    Conn o κ w c a d :=
  Relation.ReflTransGen.trans h h'

theorem Conn.mono {c c' : ℕ} (hcc : c ≤ c') {a b : ℤ} (h : Conn o κ w c a b) :
    Conn o κ w c' a b :=
  rtg_mono (fun z hz => by
    rw [Finset.mem_coe, mem_Fc] at hz ⊢; exact ⟨hz.1, by omega⟩) h

theorem mem_of_conn {c : ℕ} {a b : ℤ} (h : Conn o κ w c a b) (hab : a ≠ b) : a ∈ Fc w c := by
  have := rtg_symm h
  induction this with
  | refl => exact absurd rfl hab
  | tail _ st _ => exact st.2.1

theorem conn_succ_none {c : ℕ} (hnc : ¬IsCellS w c) {a b : ℤ} :
    Conn o κ w (c + 1) a b ↔ Conn o κ w c a b := by
  unfold Conn; rw [Fc_succ_none hnc]

/-- Touching values are at most `n + 1` apart. -/
theorem adj_lt_of_near (hκ : KappaNear n κ) {β : ℤ → ℤ} {a b : ℤ} (h : (tGraph κ β).Adj a b)
    (hab : a < b) : b - a ≤ n + 1 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · by_contra hlt
    rw [hκ _ (by omega)] at h
    cases h
  · omega

/-- A piece of the cells up to `c` that no later cell can touch, beside a cell outside it: the
word is not connected. -/
theorem not_good_of_piece {c : ℕ} {x y : ℤ} (hx : x ∈ Fc w c) (hy : y ∈ cellSet w)
    (hxy : ¬Conn o κ w c y x)
    (hfar : ∀ a b, a ∈ Fc w c → Conn o κ w c a x → b ∈ cellSet w →
      (tGraph κ (turnZ o w)).Adj a b → b ≤ c) :
    ¬Good o κ B w := by
  intro hg
  refine not_connected_of_closed (G := tGraph κ (turnZ o w)) (S := (cellSet w : Set ℤ))
    (K := {z | z ∈ Fc w c ∧ Conn o κ w c z x}) (fun z hz => (mem_Fc.1 hz.1).1)
    ⟨hx, conn_refl x⟩ hy (fun hyK => hxy hyK.2) (fun a b ha hb hab => ?_) hg.1
  have hbc := hfar a b ha.1 ha.2 hb hab
  have hbF : b ∈ Fc w c := mem_Fc.2 ⟨hb, hbc⟩
  exact ⟨hbF, (Relation.ReflTransGen.head (sstep_symm ⟨ha.1, hbF, hab⟩) ha.2 :)⟩

/-! ### Slots -/

theorem slotVal_castSucc (c : ℕ) (a : Fin n) :
    slotVal n (c + 1) a.castSucc = slotVal n c a.succ := by
  simp only [slotVal, Fin.val_castSucc, Fin.val_succ]; push_cast; ring

theorem slotVal_last (c : ℕ) : slotVal n (c + 1) (Fin.last n) = ((c + 1 : ℕ) : ℤ) := by
  simp only [slotVal, Fin.val_last]; push_cast; ring

theorem slotVal_le (c : ℕ) (k : Fin (n + 1)) : slotVal n c k ≤ c := by
  have := k.isLt; simp only [slotVal]; omega

theorem exists_slotVal {c : ℕ} {z : ℤ} (h1 : (c : ℤ) - n ≤ z) (h2 : z ≤ c) :
    ∃ k : Fin (n + 1), z = slotVal n c k :=
  ⟨⟨(z - (c - n)).toNat, by omega⟩, by simp only [slotVal]; omega⟩

theorem slotVal_zero (c : ℕ) : slotVal n c 0 = (c : ℤ) - n := by simp [slotVal]

/-- A cell up to `c` touching the cell `c + 1` is in the window. -/
theorem slot_of_adj (hκ : KappaNear n κ) {c : ℕ} {t : ℤ} (ht : t ∈ Fc w c)
    (h : (tGraph κ (turnZ o w)).Adj t ((c + 1 : ℕ) : ℤ)) : ∃ k, t = slotVal n c k := by
  have htc := (mem_Fc.1 ht).2
  have := adj_lt_of_near hκ h (by push_cast; omega)
  exact exists_slotVal (by push_cast at this; omega) htc

/-- The cells of the piece of slot `0` that is in no other slot are of value at most `c - n`. -/
theorem le_of_not_kept {c : ℕ} {s : Option St} (hI : InvWin n o κ w c s) (h0 : pres s 0 = true)
    (hk : keptS n s = false) {a : ℤ} (ha : a ∈ Fc w c) (hac : Conn o κ w c a (slotVal n c 0)) :
    a ≤ (c : ℤ) - n := by
  by_contra hlt
  obtain ⟨k, rfl⟩ := exists_slotVal (n := n) (c := c) (z := a) (by omega) (mem_Fc.1 ha).2
  have hkp := (hI.2.1 k).2 ha
  have hk0 : k ≠ 0 := by rintro rfl; simp [slotVal] at hlt
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hk0
  have := (hI.2.2.2.1 0 b.succ h0 hkp).2 hac.symm
  unfold keptS at hk
  simp only [decide_eq_false_iff_not, not_exists] at hk
  exact hk b this

/-! ### A move by no cell -/

theorem inv_win_none (hκ : KappaNear n κ) {c : ℕ} (hc : c < w.length) (hx : w[c] = none)
    {s s' : Option St} (hspec : SpecNone n s s') (hI : InvWin n o κ w c s) :
    Inv n o κ B w (c + 1) s' := by
  have hnc : ¬IsCellS w c := by
    rintro ⟨j, hj⟩; rw [List.getElem?_eq_getElem hc, hx] at hj; cases hj
  have hF := Fc_succ_none (w := w) hnc
  have hturn : turnF o w (c + 1) = turnF o w c := by
    rw [turnF_succ o w hc, hx]; simp [off]
  obtain ⟨hw, hI1, hI2, hI3, hI4⟩ := hI
  obtain ⟨hs1, hs2, hs3⟩ := hspec
  by_cases hall : ∀ a : Fin n, pres s a.succ = false
  · rw [hs1 hall]
    have hk0 : ∀ k : Fin (n + 1), pres s k = true → k = 0 := by
      intro k hk
      by_contra h0
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 h0
      rw [hall b] at hk; cases hk
    refine ⟨fun a ha b hb => ?_, fun z hz => ?_⟩
    · rw [hF] at ha hb
      rw [conn_succ_none hnc]
      obtain ⟨ka, hka, ha'⟩ := hI4 a ha
      obtain ⟨kb, hkb, hb'⟩ := hI4 b hb
      rw [hk0 ka hka] at ha'; rw [hk0 kb hkb] at hb'
      exact ha'.trans hb'.symm
    · rw [hF] at hz
      have hzc := (mem_Fc.1 hz).2
      by_contra hlt
      obtain ⟨k, rfl⟩ := exists_slotVal (n := n) (c := c) (z := z) (by push_cast at hlt; omega) hzc
      have := hk0 k ((hI1 k).2 hz)
      subst this
      simp [slotVal] at hlt
  push Not at hall
  obtain ⟨a0, ha0⟩ := hall
  have ha0' : pres s a0.succ = true := by simpa using ha0
  by_cases hkept : pres s 0 = true → keptS n s = true
  · obtain ⟨⟨hw', hp', hr'⟩, hpl, hsame'⟩ := hs2 ⟨a0, ha0'⟩ hkept
    have hpk : ∀ a : Fin n, pres s' a.castSucc = true → pres s a.succ = true := fun a h => by
      rw [← hp' a]; exact h
    rw [inv_of_isWin hw']
    refine ⟨hw', fun k => ?_, fun k hk => ?_, fun k k' hk hk' => ?_, fun z hz => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) k
      · rw [hpl, slotVal_last, hF]
        exact ⟨fun h => (by cases h), fun h => absurd h not_mem_Fc_succ_self⟩
      · rw [hp' a, slotVal_castSucc, hF]; exact hI1 a.succ
    · induction k using Fin.lastCases with
      | last => rw [hpl] at hk; cases hk
      | cast a =>
        rw [hr' a (hpk a hk), hI2 _ (hpk a hk), slotVal_castSucc, hturn]; ring
    · induction k using Fin.lastCases with
      | last => rw [hpl] at hk; cases hk
      | cast a =>
        induction k' using Fin.lastCases with
        | last => rw [hpl] at hk'; cases hk'
        | cast b =>
          rw [hsame' a b, slotVal_castSucc, slotVal_castSucc, conn_succ_none hnc]
          exact hI3 _ _ (hpk a hk) (hpk b hk')
    · rw [hF] at hz
      obtain ⟨k, hk, hzk⟩ := hI4 z hz
      induction k using Fin.cases with
      | zero =>
        have hkk := hkept hk
        unfold keptS at hkk
        obtain ⟨b, hb⟩ := of_decide_eq_true hkk
        have hpb : pres s b.succ = true := by
          unfold sameS at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.2
        refine ⟨b.castSucc, by rw [hp']; exact hpb, ?_⟩
        rw [slotVal_castSucc, conn_succ_none hnc]
        exact hzk.trans ((hI3 0 b.succ hk hpb).1 hb)
      | succ a =>
        refine ⟨a.castSucc, by rw [hp']; exact hk, ?_⟩
        rw [slotVal_castSucc, conn_succ_none hnc]
        exact hzk
  · push Not at hkept
    obtain ⟨h0, hk0⟩ := hkept
    rw [hs3 ⟨a0, ha0'⟩ h0 (by simpa using hk0)]
    show ¬Good o κ B w
    refine not_good_of_piece ((hI1 0).1 h0) (mem_Fc.1 ((hI1 a0.succ).1 ha0')).1 ?_ ?_
    · intro hcon
      have := (hI3 0 a0.succ h0 ha0').2 hcon.symm
      unfold keptS at hk0
      simp only [ne_eq, decide_eq_true_eq, not_exists] at hk0
      exact hk0 a0 this
    · intro a b ha hak hb hab
      have hle := le_of_not_kept ⟨hw, hI1, hI2, hI3, hI4⟩ h0 (by simpa using hk0) ha hak
      by_contra hbc
      have := adj_lt_of_near hκ hab (by omega)
      have hbc1 : b = ((c + 1 : ℕ) : ℤ) := by push_cast; omega
      exact hnc (natCast_succ_mem_cellSet.1 (hbc1 ▸ hb))

/-! ### A move by a cell -/

theorem turnZ_natCast (c : ℕ) : turnZ o w (c : ℤ) = turnF o w c := by simp [turnZ]

theorem conn_succ_some {c : ℕ} (hcell : IsCellS w c) {a b : ℤ} :
    Conn o κ w (c + 1) a b ↔ Relation.ReflTransGen
      (SStep (tGraph κ (turnZ o w)) (insert (((c + 1 : ℕ) : ℤ)) (Fc w c : Set ℤ))) a b := by
  unfold Conn; rw [Fc_succ_some hcell]

theorem conn_pair {c : ℕ} (hcell : IsCellS w c) {a b : ℤ} (ha : a ∈ Fc w c) (hb : b ∈ Fc w c) :
    Conn o κ w (c + 1) a b ↔ Conn o κ w c a b ∨
      (JoinsTo (tGraph κ (turnZ o w)) (Fc w c) ((c + 1 : ℕ) : ℤ) a ∧
        JoinsTo (tGraph κ (turnZ o w)) (Fc w c) ((c + 1 : ℕ) : ℤ) b) := by
  rw [conn_succ_some hcell]
  constructor
  · intro h
    rcases rtg_insert (Finset.mem_coe.2 ha) h with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd hb not_mem_Fc_succ_self
  · rintro (h | ⟨ja, jb⟩)
    · exact rtg_mono (Set.subset_insert _ _) h
    · exact (rtg_insert_of_joins ja).trans (rtg_symm (rtg_insert_of_joins jb))

theorem conn_new {c : ℕ} (hcell : IsCellS w c) {a : ℤ} (ha : a ∈ Fc w c) :
    Conn o κ w (c + 1) a ((c + 1 : ℕ) : ℤ) ↔
      JoinsTo (tGraph κ (turnZ o w)) (Fc w c) ((c + 1 : ℕ) : ℤ) a := by
  rw [conn_succ_some hcell]
  constructor
  · intro h
    rcases rtg_insert (Finset.mem_coe.2 ha) h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact absurd hc not_mem_Fc_succ_self
    · exact h
  · exact rtg_insert_of_joins

theorem Fc_succ_le {c : ℕ} {z : ℤ} (hz : z ≤ c) : z ∈ Fc w (c + 1) ↔ z ∈ Fc w c := by
  rw [mem_Fc_succ]; constructor
  · rintro (h | ⟨rfl, -⟩); exact h; push_cast at hz; omega
  · exact Or.inl

/-- The turn of the new cell, counted from the cell of slot `k`. -/
theorem turn_new {c : ℕ} (hc : c < w.length) {j : Fin L} (hx : w[c] = some j)
    {s : Option St} (hI : InvWin n o κ w c s) {k : Fin (n + 1)} (hk : pres s k = true) :
    turnZ o w ((c + 1 : ℕ) : ℤ) - turnZ o w (slotVal n c k) = (j : ℤ) - o - rowS s k := by
  rw [hI.2.2.1 k hk, turnZ_natCast, turnF_succ o w hc, hx]
  simp only [off]; ring

theorem gap_slot (c : ℕ) (k : Fin (n + 1)) :
    (((c + 1 : ℕ) : ℤ) - slotVal n c k).toNat = n + 1 - (k : ℕ) := by
  have := k.isLt; simp only [slotVal]; push_cast; omega

/-- The new cell touches the cell of slot `k` exactly when the machine says so. -/
theorem adj_new_iff {c : ℕ} (hc : c < w.length) {j : Fin L} (hx : w[c] = some j)
    {s : Option St} (hI : InvWin n o κ w c s) {k : Fin (n + 1)} (hk : pres s k = true) :
    (tGraph κ (turnZ o w)).Adj (slotVal n c k) ((c + 1 : ℕ) : ℤ) ↔
      touchS n o κ s j k = true := by
  have hlt : slotVal n c k < ((c + 1 : ℕ) : ℤ) := by
    have := slotVal_le (n := n) c k; push_cast; omega
  show TAdj κ (turnZ o w) _ _ ↔ _
  unfold TAdj touchS
  rw [gap_slot, turn_new hc hx hI hk, hk, Bool.true_and, beq_iff_eq]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (not_lt.2 hlt.le)
  · intro h; exact Or.inl ⟨hlt, h⟩

theorem joins_iff (hκ : KappaNear n κ) {c : ℕ} (hc : c < w.length) {j : Fin L}
    (hx : w[c] = some j) {s : Option St} (hI : InvWin n o κ w c s) {k : Fin (n + 1)}
    (hk : pres s k = true) :
    JoinsTo (tGraph κ (turnZ o w)) (Fc w c) ((c + 1 : ℕ) : ℤ) (slotVal n c k) ↔
      joinedS n o κ s j k = true := by
  unfold joinedS
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, htc, hkt⟩
    obtain ⟨j', rfl⟩ := slot_of_adj hκ ht htc
    have hj := (hI.2.1 j').2 ht
    exact ⟨j', (hI.2.2.2.1 k j' hk hj).2 hkt, (adj_new_iff hc hx hI hj).1 htc⟩
  · rintro ⟨j', hsj, htj⟩
    have hj : pres s j' = true := by
      unfold sameS at hsj; simp only [Bool.and_eq_true] at hsj; exact hsj.1.2
    exact ⟨slotVal n c j', (hI.2.1 j').1 hj, (adj_new_iff hc hx hI hj).2 htj,
      (hI.2.2.2.1 k j' hk hj).1 hsj⟩

/-- **A move by a cell from a window.** -/
theorem inv_win_some (hκ : KappaNear n κ) (hok : OkSound n κ ok B) {c : ℕ} (hc : c < w.length)
    {j : Fin L} (hx : w[c] = some j) {s s' : Option St} (hspec : SpecSome n o κ ok s j s')
    (hI : InvWin n o κ w c s) : Inv n o κ B w (c + 1) s' := by
  have hcell : IsCellS w c := ⟨j, by rw [List.getElem?_eq_getElem hc, hx]⟩
  have hcF : ((c + 1 : ℕ) : ℤ) ∈ cellSet w := natCast_succ_mem_cellSet.2 hcell
  obtain ⟨hs1, hs2, hs3⟩ := hspec
  -- a cell at a turn that `ok` forbids
  by_cases hbad : ∃ k : Fin (n + 1), okS n o ok s j k = false
  · rw [hs1 hbad]
    show ¬Good o κ B w
    intro hg
    obtain ⟨k, hk⟩ := hbad
    unfold okS at hk
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hk
    have hkF := (hI.2.1 k).1 hk.1
    have := hok (turnZ o w) (cellSet w) hg.1 hg.2 _ (mem_Fc.1 hkF).1 _ hcF
      (by have := slotVal_le (n := n) c k; push_cast; omega)
      (by have := k.isLt; simp only [slotVal]; push_cast; omega)
    rw [gap_slot, turn_new hc hx hI hk.1, hk.2] at this
    cases this
  push Not at hbad
  have hbad' : ∀ k, okS n o ok s j k = true := fun k => by simpa using hbad k
  obtain ⟨hw, hI1, hI2, hI3, hI4⟩ := hI
  have hI' : InvWin n o κ w c s := ⟨hw, hI1, hI2, hI3, hI4⟩
  -- the piece of slot `0` lost
  by_cases hlost : pres s 0 = true ∧ keptS n s = false ∧ joinedS n o κ s j 0 = false
  · obtain ⟨h0, hk0, hj0⟩ := hlost
    rw [hs2 hbad' h0 hk0 hj0]
    show ¬Good o κ B w
    have hnc : ¬Conn o κ w c ((c + 1 : ℕ) : ℤ) (slotVal n c 0) := fun h =>
      not_mem_Fc_succ_self (mem_of_conn h (ne_of_gt (by
        have := slotVal_le (n := n) c 0; push_cast; omega)))
    refine not_good_of_piece ((hI1 0).1 h0) hcF hnc ?_
    intro a b ha hak hb hab
    have hle := le_of_not_kept hI' h0 hk0 ha hak
    by_contra hbc
    have := adj_lt_of_near hκ hab (by omega)
    have hb1 : b = ((c + 1 : ℕ) : ℤ) := by push_cast; omega
    subst hb1
    have : JoinsTo (tGraph κ (turnZ o w)) (Fc w c) ((c + 1 : ℕ) : ℤ) (slotVal n c 0) :=
      ⟨a, ha, hab, Conn.symm hak⟩
    rw [joins_iff hκ hc hx hI' h0, hj0] at this
    cases this
  have hok0 : pres s 0 = true → keptS n s = false → joinedS n o κ s j 0 = true := by
    intro h0 hk0; by_contra h; exact hlost ⟨h0, hk0, by simpa using h⟩
  obtain ⟨⟨hw', hp', hr'⟩, hpl, hrl, hsame', hsame2, hsame22⟩ := hs3 hbad' hok0
  rw [inv_of_isWin hw']
  have hpk : ∀ a : Fin n, pres s' a.castSucc = true → pres s a.succ = true := fun a h => by
    rw [← hp' a]; exact h
  have hJ : ∀ a : Fin n, pres s a.succ = true →
      (Conn o κ w (c + 1) (slotVal n c a.succ) ((c + 1 : ℕ) : ℤ) ↔
        joinedS n o κ s j a.succ = true) := by
    intro a ha
    rw [conn_new hcell ((hI1 _).1 ha), joins_iff hκ hc hx hI' ha]
  have hturn : turnF o w (c + 1) = turnF o w c + ((j : ℤ) - o) := by
    rw [turnF_succ o w hc, hx]; rfl
  refine ⟨hw', fun k => ?_, fun k hk => ?_, fun k k' hk hk' => ?_, fun z hz => ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      rw [hpl, slotVal_last]
      exact ⟨fun _ => mem_Fc_succ.2 (Or.inr ⟨rfl, hcell⟩), fun _ => rfl⟩
    | cast a =>
      rw [hp' a, slotVal_castSucc, Fc_succ_le (slotVal_le c _)]; exact hI1 a.succ
  · induction k using Fin.lastCases with
    | last => rw [hrl, slotVal_last, turnZ_natCast]; ring
    | cast a =>
      rw [hr' a (hpk a hk), hI2 _ (hpk a hk), slotVal_castSucc, hturn]; ring
  · induction k using Fin.lastCases with
    | last =>
      induction k' using Fin.lastCases with
      | last => rw [slotVal_last]; exact ⟨fun _ => conn_refl _, fun _ => hsame22⟩
      | cast b =>
        have hb := hpk b hk'
        rw [show sameS s' (Fin.last n) b.castSucc = sameS s' b.castSucc (Fin.last n) by
          unfold sameS; cases pres s' (Fin.last n) <;> cases pres s' b.castSucc <;>
            simp [eq_comm], hsame2 b hb, slotVal_last, slotVal_castSucc, ← hJ b hb]
        exact ⟨fun h => Conn.symm h, fun h => Conn.symm h⟩
    | cast a =>
      have ha := hpk a hk
      induction k' using Fin.lastCases with
      | last => rw [hsame2 a ha, slotVal_last, slotVal_castSucc, hJ a ha]
      | cast b =>
        have hb := hpk b hk'
        rw [hsame' a b ha hb, slotVal_castSucc, slotVal_castSucc,
          conn_pair hcell ((hI1 _).1 ha) ((hI1 _).1 hb),
          joins_iff hκ hc hx hI' ha, joins_iff hκ hc hx hI' hb, ← hI3 _ _ ha hb]
        simp
  · rcases mem_Fc_succ.1 hz with hz | ⟨rfl, -⟩
    · obtain ⟨k, hk, hzk⟩ := hI4 z hz
      induction k using Fin.cases with
      | zero =>
        by_cases hkk : keptS n s = true
        · unfold keptS at hkk
          obtain ⟨b, hb⟩ := of_decide_eq_true hkk
          have hpb : pres s b.succ = true := by
            unfold sameS at hb; simp only [Bool.and_eq_true] at hb; exact hb.1.2
          refine ⟨b.castSucc, by rw [hp']; exact hpb, ?_⟩
          rw [slotVal_castSucc]
          exact (hzk.trans ((hI3 0 b.succ hk hpb).1 hb)).mono (Nat.le_succ c)
        · have hj0 := hok0 hk (by simpa using hkk)
          refine ⟨Fin.last n, hpl, ?_⟩
          rw [slotVal_last]
          exact (hzk.mono (Nat.le_succ c)).trans
            ((conn_new hcell ((hI1 0).1 hk)).2 ((joins_iff hκ hc hx hI' hk).2 hj0))
      | succ a =>
        refine ⟨a.castSucc, by rw [hp']; exact hk, ?_⟩
        rw [slotVal_castSucc]
        exact hzk.mono (Nat.le_succ c)
    · exact ⟨Fin.last n, hpl, by rw [slotVal_last]; exact conn_refl _⟩

/-! ### Every move -/

theorem inv_succ (hκ : KappaNear n κ) (hok : OkSound n κ ok B) {c : ℕ} (hc : c < w.length)
    {s s' : Option St} (hspec : Spec n o κ ok s w[c] s') (h : Inv n o κ B w c s) :
    Inv n o κ B w (c + 1) s' := by
  generalize hx : w[c] = x at hspec
  rcases s with _ | (l | _)
  · rcases x with _ | j <;> (simp only [Spec] at hspec; subst hspec; exact h)
  · rcases x with _ | j
    · exact inv_win_none hκ hc hx hspec h
    · exact inv_win_some hκ hok hc hx hspec h
  · obtain ⟨hall, hlow⟩ := h
    rcases x with _ | j
    · simp only [Spec] at hspec; subst hspec
      have hnc : ¬IsCellS w c := by
        rintro ⟨j, hj⟩; rw [List.getElem?_eq_getElem hc, hx] at hj; cases hj
      show Inv n o κ B w (c + 1) (some .done)
      refine ⟨fun a ha b hb => ?_, fun z hz => ?_⟩
      · rw [Fc_succ_none hnc] at ha hb
        exact (conn_succ_none hnc).2 (hall a ha b hb)
      · rw [Fc_succ_none hnc] at hz; have := hlow z hz; push_cast; omega
    · simp only [Spec] at hspec; subst hspec
      show ¬Good o κ B w
      have hcell : IsCellS w c := ⟨j, by rw [List.getElem?_eq_getElem hc, hx]⟩
      refine not_good_of_piece (zero_mem_Fc c) (natCast_succ_mem_cellSet.2 hcell)
        (fun h' => not_mem_Fc_succ_self (mem_of_conn h' (by omega))) ?_
      intro a b ha _ _ hab
      have := hlow a ha
      by_contra hbc
      have := adj_lt_of_near hκ hab (by omega)
      omega

theorem Fc_length : Fc w w.length = cellSet w := by
  ext z
  rw [mem_Fc]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases mem_cellSet.1 h with rfl | ⟨h1, h2⟩
    · omega
    · have := h2.lt; omega

/-! ### The numbered machine -/

section Numbered

variable {ι : Type*} (code : ι → Option St) (qstep : ι → Letter L → ι) (i0 : ι)

/-- The state after reading a word. -/
def evalQ (l : List (Letter L)) : ι := l.foldl qstep i0

variable {code qstep i0}

theorem inv_zero (hw : isWin (code i0) = true)
    (hp : ∀ k : Fin (n + 1), pres (code i0) k = true ↔ k = Fin.last n)
    (hr : rowS (code i0) (Fin.last n) = 0) : Inv n o κ B w 0 (code i0) := by
  rw [inv_of_isWin hw]
  have hF : ∀ z, z ∈ Fc w 0 ↔ z = 0 := by
    intro z; rw [mem_Fc]
    exact ⟨fun h => by have := nonneg_of_mem_cellSet h.1; push_cast at h; omega,
      fun h => h ▸ ⟨zero_mem_cellSet w, le_refl _⟩⟩
  have hlast : slotVal n 0 (Fin.last n) = 0 := by simp [slotVal]
  have hsl : ∀ k : Fin (n + 1), slotVal n 0 k = 0 ↔ k = Fin.last n := by
    intro k
    constructor
    · intro h; apply Fin.ext; simp only [slotVal] at h; simp; omega
    · rintro rfl; exact hlast
  refine ⟨hw, fun k => by rw [hp, hF, hsl], fun k hk => ?_, fun k k' hk hk' => ?_,
    fun z hz => ?_⟩
  · rw [(hp k).1 hk, hr, hlast]; simp [turnZ, turnF_zero]
  · rw [(hp k).1 hk, (hp k').1 hk']
    simp only [sameS, (hp _).2 rfl, Bool.true_and, beq_self_eq_true, true_iff]
    exact conn_refl _
  · exact ⟨Fin.last n, (hp _).2 rfl, by rw [(hF z).1 hz, hlast]; exact conn_refl _⟩

variable (hspec : ∀ i x, Spec n o κ ok (code i) x (code (qstep i x)))
include hspec

/-- **The state after `c` letters says `Inv`.** -/
theorem inv_take (hκ : KappaNear n κ) (hok : OkSound n κ ok B) (h0 : Inv n o κ B w 0 (code i0)) :
    ∀ c ≤ w.length, Inv n o κ B w c (code (evalQ qstep i0 (w.take c))) := by
  intro c
  induction c with
  | zero => intro _; simpa [evalQ] using h0
  | succ c ih =>
    intro hc
    have htake : w.take (c + 1) = w.take c ++ [w[c]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htake, evalQ, List.foldl_append]
    exact inv_succ hκ hok (by omega) (hspec _ _) (ih (by omega))

/-- **The machine accepts exactly the connected words**, among the words of at most `B`
cells. -/
theorem accepting_iff_connected (hκ : KappaNear n κ) (hok : OkSound n κ ok B)
    (h0 : Inv n o κ B w 0 (code i0)) (hB : (cellSet w).card ≤ B) :
    Accepting n (code (evalQ qstep i0 w)) ↔
      ((tGraph κ (turnZ o w)).induce (cellSet w : Set ℤ)).Connected := by
  have hI := inv_take hspec hκ hok h0 w.length le_rfl
  rw [List.take_length] at hI
  generalize code (evalQ qstep i0 w) = s at hI
  rcases s with _ | (l | _)
  · have hacc : ¬Accepting n (none : Option St) := by
      unfold Accepting; rintro (h | ⟨h, -⟩) <;> cases h
    exact iff_of_false hacc fun hc => hI ⟨hc, hB⟩
  · have hI' : InvWin n o κ w w.length (some (.win l)) := hI
    obtain ⟨-, hI1, -, hI3, hI4⟩ := hI'
    have hacc : Accepting n (some (St.win l)) ↔ ∀ k k' : Fin (n + 1),
        pres (some (St.win l)) k = true → pres (some (St.win l)) k' = true →
          sameS (some (St.win l)) k k' = true := by
      unfold Accepting
      exact ⟨fun h => h.elim (fun h => by cases h) (fun h => h.2), fun h => Or.inr ⟨rfl, h⟩⟩
    rw [hacc]
    constructor
    · intro hsame
      have h0F := zero_mem_Fc (w := w) w.length
      obtain ⟨k0, hk0, -⟩ := hI4 0 h0F
      rw [← Fc_length (w := w)]
      refine connected_of_rtg ((hI1 k0).1 hk0) fun a ha => ?_
      obtain ⟨k, hk, hak⟩ := hI4 a ha
      exact ((hI3 k0 k hk0 hk).1 (hsame k0 k hk0 hk)).trans hak.symm
    · intro hconn k k' hk hk'
      rw [hI3 k k' hk hk']
      unfold Conn
      rw [Fc_length]
      exact rtg_of_connected hconn (Finset.mem_coe.2 (Fc_length (w := w) ▸ (hI1 k).1 hk))
        (Finset.mem_coe.2 (Fc_length (w := w) ▸ (hI1 k').1 hk'))
  · refine iff_of_true (Or.inl rfl) ?_
    obtain ⟨hall, -⟩ := hI
    rw [← Fc_length (w := w)]
    refine connected_of_rtg (zero_mem_Fc _) fun a ha => ?_
    exact hall 0 (zero_mem_Fc _) a ha

end Numbered

end Regions.Sweep
