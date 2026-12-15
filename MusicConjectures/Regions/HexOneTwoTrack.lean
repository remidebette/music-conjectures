module

public import MusicConjectures.Regions.HexOneTwoMachine

/-!
# Hexagonal pads, steps 1 and 2: the machine accepts exactly the connected words

For a word `w`, its cells (`cellSet w`, rows `rowFnW w`) are connected exactly when the machine
of `HexOneTwo` accepts it, its first cell having the letter of place `0` (`accepts_iff_good`).

The proof follows the word value by value (`inv_take`): after `c` letters, the state of the
numbered machine describes the cells below `c` (`Inv`). A window says which of the last three
values have a cell, their rows, and which of them are joined by cells below `c` (`Conn`); every
cell below `c` is joined to one of them. The dead state says the word is not connected. Each
move keeps this true: the facts about the moves are `spec_qstep` (checked by the kernel on the
thirty states); a new cell joins exactly the pieces it touches (`conn_succ`); a piece that leaves
the window can never be joined again, since cells touch only within three values; and a cell
more than one turn away from a cell three values or less before it cannot be joined to it
(`turn_le`, the key lemma).
-/

@[expose] public section

namespace HexOneTwo

open StepsOneTwo

/-! ### Joining one more value -/

section Join

variable {V : Type*} {G : SimpleGraph V}

theorem sstep_symm {S : Set V} {a b : V} (h : SStep G S a b) : SStep G S b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem rtg_symm {S : Set V} {a b : V} (h : Relation.ReflTransGen (SStep G S) a b) :
    Relation.ReflTransGen (SStep G S) b a :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ st ih => exact Relation.ReflTransGen.head (sstep_symm st) ih

theorem rtg_mono {S T : Set V} (hST : S ⊆ T) {a b : V}
    (h : Relation.ReflTransGen (SStep G S) a b) : Relation.ReflTransGen (SStep G T) a b :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ st ih => exact ih.tail ⟨hST st.1, hST st.2.1, st.2.2⟩

theorem rtg_mem {S : Set V} {a b : V} (h : Relation.ReflTransGen (SStep G S) a b) (ha : a ∈ S) :
    b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ h _ => exact h.2.1

/-- What a new vertex `c` joins: `a` is joined in `S` to a neighbour of `c`. -/
def JoinsTo (G : SimpleGraph V) (S : Set V) (c a : V) : Prop :=
  ∃ t ∈ S, G.Adj t c ∧ Relation.ReflTransGen (SStep G S) a t

/-- **Adding one vertex.** In `S` with a new vertex `c`, two vertices of `S` are joined when they
were, or when both are joined to neighbours of `c`; a vertex of `S` is joined to `c` when it is
joined to a neighbour of `c`. -/
theorem rtg_insert {S : Set V} {c a : V} (ha : a ∈ S) {y : V}
    (h : Relation.ReflTransGen (SStep G (insert c S)) a y) :
    (y ∈ S ∧ (Relation.ReflTransGen (SStep G S) a y ∨ (JoinsTo G S c a ∧ JoinsTo G S c y))) ∨
      (y = c ∧ JoinsTo G S c a) := by
  induction h with
  | refl => exact Or.inl ⟨ha, Or.inl Relation.ReflTransGen.refl⟩
  | @tail y y' _ hst ih =>
    obtain ⟨hy, hy', hadj⟩ := hst
    rcases ih with ⟨hyS, hr | ⟨ja, jy⟩⟩ | ⟨rfl, ja⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, y, hyS, hadj, hr⟩
      · exact Or.inl ⟨hy'S, Or.inl (hr.tail ⟨hyS, hy'S, hadj⟩)⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, ja⟩
      · obtain ⟨t, ht, htc, hyt⟩ := jy
        exact Or.inl ⟨hy'S, Or.inr ⟨ja, t, ht, htc,
          Relation.ReflTransGen.head (sstep_symm ⟨hyS, hy'S, hadj⟩) hyt⟩⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, ja⟩
      · exact Or.inl ⟨hy'S, Or.inr ⟨ja, y', hy'S, hadj.symm, Relation.ReflTransGen.refl⟩⟩

theorem rtg_insert_of_joins {S : Set V} {c a : V} (h : JoinsTo G S c a) :
    Relation.ReflTransGen (SStep G (insert c S)) a c := by
  obtain ⟨t, ht, htc, hat⟩ := h
  exact (rtg_mono (Set.subset_insert c S) hat).tail
    ⟨Set.mem_insert_of_mem c ht, Set.mem_insert c S, htc⟩

end Join

/-! ### The cells below `c` -/

variable (w : List Letter)

/-- The cells of `w` below `c`. -/
def Fc (c : ℕ) : Finset ℤ := (cellSet w).filter (· < (c : ℤ))

/-- Two values are joined by cells of `w` below `c`. -/
def Conn (c : ℕ) (a b : ℤ) : Prop :=
  Relation.ReflTransGen (SStep (hGraph (rowFnW w)) (Fc w c : Set ℤ)) a b

/-- The first cell of `w` has the letter of place `0`. -/
def FirstOK : Prop :=
  ∀ (v : ℕ) (p : Fin 3), w[v]? = some (some p) → (∀ u < v, ¬IsCell w u) → p = 1

/-- The word describes a region: it has a cell, its cells are connected, and its first cell has
the letter of place `0`. -/
def Good : Prop :=
  (cellSet w).Nonempty ∧ ((hGraph (rowFnW w)).induce (cellSet w : Set ℤ)).Connected ∧ FirstOK w

/-- The value of slot `k` of the window after `c` letters. -/
def slotVal (c : ℕ) (k : Fin 3) : ℤ := (c : ℤ) - 3 + (k : ℕ)

/-- What a window after `c` letters says: which slots have cells, their rows, which are joined
below `c`, and every cell below `c` joined to one of them. -/
def InvWin (c : ℕ) (s : Option St) : Prop :=
  (∀ k, pres s k = true ↔ slotVal c k ∈ Fc w c) ∧
  (∀ k k', pres s k = true → pres s k' = true →
    rowS s k - rowS s k' = rowFnW w (slotVal c k) - rowFnW w (slotVal c k')) ∧
  (∀ k k', pres s k = true → pres s k' = true →
    (sameS s k k' = true ↔ Conn w c (slotVal c k) (slotVal c k'))) ∧
  (∀ z ∈ Fc w c, ∃ k, pres s k = true ∧ Conn w c z (slotVal c k)) ∧ FirstOK w

/-- **What the state after `c` letters says about the cells below `c`.** -/
def Inv (c : ℕ) (s : Option St) : Prop :=
  match s with
  | some .start => ∀ z ∈ cellSet w, (c : ℤ) ≤ z
  | some .done => (Fc w c).Nonempty ∧ (∀ a ∈ Fc w c, ∀ b ∈ Fc w c, Conn w c a b) ∧
      (∀ z ∈ Fc w c, z < (c : ℤ) - 3) ∧ FirstOK w
  | some (.win _ _ _) => InvWin w c s
  | none => ¬Good w

variable {w}

theorem mem_Fc {c : ℕ} {z : ℤ} : z ∈ Fc w c ↔ z ∈ cellSet w ∧ z < c := by
  simp [Fc]

theorem nonneg_of_mem {z : ℤ} (h : z ∈ cellSet w) : 0 ≤ z := (mem_cellSet.1 h).1

theorem mem_Fc_succ {c : ℕ} {z : ℤ} : z ∈ Fc w (c + 1) ↔ z ∈ Fc w c ∨ (z = c ∧ IsCell w c) := by
  rw [mem_Fc, mem_Fc]
  constructor
  · rintro ⟨hz, hlt⟩
    by_cases h : z < c
    · exact Or.inl ⟨hz, h⟩
    · have hzc : z = c := by push_cast at hlt; omega
      subst hzc
      exact Or.inr ⟨rfl, natCast_mem_cellSet.1 hz⟩
  · rintro (⟨hz, hlt⟩ | ⟨rfl, hc⟩)
    · exact ⟨hz, by push_cast; omega⟩
    · exact ⟨natCast_mem_cellSet.2 hc, by push_cast; omega⟩

theorem Fc_succ_none {c : ℕ} (hc : ¬IsCell w c) : Fc w (c + 1) = Fc w c := by
  ext z; rw [mem_Fc_succ]; tauto

theorem Fc_succ_some {c : ℕ} (hc : IsCell w c) :
    (Fc w (c + 1) : Set ℤ) = insert (c : ℤ) (Fc w c : Set ℤ) := by
  ext z; simp only [Finset.mem_coe, Set.mem_insert_iff, mem_Fc_succ]; tauto

theorem not_mem_Fc_self {c : ℕ} : (c : ℤ) ∉ Fc w c := by simp [mem_Fc]

theorem conn_refl {c : ℕ} (a : ℤ) : Conn w c a a := Relation.ReflTransGen.refl

theorem Conn.symm {c : ℕ} {a b : ℤ} (h : Conn w c a b) : Conn w c b a := rtg_symm h

theorem Conn.trans {c : ℕ} {a b d : ℤ} (h : Conn w c a b) (h' : Conn w c b d) : Conn w c a d :=
  Relation.ReflTransGen.trans h h'

theorem Conn.mono {c c' : ℕ} (hcc : c ≤ c') {a b : ℤ} (h : Conn w c a b) : Conn w c' a b :=
  rtg_mono (fun z hz => by
    rw [Finset.mem_coe, mem_Fc] at hz ⊢; exact ⟨hz.1, by omega⟩) h

theorem inv_of_isWin {c : ℕ} {s : Option St} (h : isWin s = true) : Inv w c s ↔ InvWin w c s := by
  rcases s with _ | (_ | _ | _) <;> simp_all [isWin, Inv]

/-! ### Slots -/

theorem slotVal_castSucc (c : ℕ) (a : Fin 2) : slotVal (c + 1) a.castSucc = slotVal c a.succ := by
  simp only [slotVal, Fin.val_castSucc, Fin.val_succ]; push_cast; ring

theorem slotVal_two (c : ℕ) : slotVal (c + 1) 2 = c := by
  simp only [slotVal]; push_cast; simp; ring

theorem slotVal_lt (c : ℕ) (k : Fin 3) : slotVal c k < c := by
  have := k.isLt; simp only [slotVal]; omega

theorem slotVal_ge (c : ℕ) (k : Fin 3) : (c : ℤ) - 3 ≤ slotVal c k := by
  simp only [slotVal]; omega

theorem exists_slotVal {c : ℕ} {z : ℤ} (h1 : (c : ℤ) - 3 ≤ z) (h2 : z < c) :
    ∃ k : Fin 3, z = slotVal c k :=
  ⟨⟨(z - (c - 3)).toNat, by omega⟩, by simp only [slotVal]; omega⟩

theorem slotVal_inj {c : ℕ} {k k' : Fin 3} (h : slotVal c k = slotVal c k') : k = k' := by
  simp only [slotVal] at h; exact Fin.ext (by omega)

theorem le_lastK {s : Option St} {k : Fin 3} (h : pres s k = true) : k ≤ lastK s := by
  unfold lastK
  fin_cases k <;> split_ifs <;> simp_all

theorem pres_lastK {s : Option St} (h : ∃ k, pres s k = true) : pres s (lastK s) = true := by
  obtain ⟨k, hk⟩ := h
  unfold lastK
  fin_cases k <;> split_ifs <;> simp_all

theorem rise_eq_rowsApart (k : Fin 3) : rise ((3 : ℤ) - (k : ℕ)) = rowsApart (3 - (k : ℕ)) := by
  fin_cases k <;> decide

/-! ### The last cell of a window, and the row of a new cell -/

theorem isCell_of_mem_Fc {c : ℕ} {z : ℤ} (h : z ∈ Fc w c) : 0 ≤ z ∧ IsCell w z.toNat ∧ z < c := by
  rw [mem_Fc, mem_cellSet] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem lastCell_win {c : ℕ} (hc : c ≤ w.length) {s : Option St} (hI : InvWin w c s)
    (hne : ∃ k, pres s k = true) :
    lastCell (w.take c) =
      some ((slotVal c (lastK s)).toNat, rowAt w (slotVal c (lastK s)).toNat) := by
  set v := slotVal c (lastK s) with hv
  have hvF : v ∈ Fc w c := (hI.1 _).1 (pres_lastK hne)
  obtain ⟨hv0, hvc, hvlt⟩ := isCell_of_mem_Fc hvF
  obtain ⟨h1, h2⟩ := lastCell_take w c hc
  cases hL : lastCell (w.take c) with
  | none => exact absurd hvc (h1.1 hL _ (by omega))
  | some Lr =>
    obtain ⟨L, r⟩ := Lr
    obtain ⟨hLc, hLcell, hgap, hr⟩ := h2 L r hL
    have hvL : v.toNat ≤ L := by
      by_contra hlt; exact hgap v.toNat (by omega) (by omega) hvc
    have hLF : (L : ℤ) ∈ Fc w c := mem_Fc.2 ⟨natCast_mem_cellSet.2 hLcell, by omega⟩
    have hge := slotVal_ge c (lastK s)
    rw [← hv] at hge
    obtain ⟨k, hk⟩ := exists_slotVal (c := c) (z := L) (by omega) (by omega)
    have hkp : pres s k = true := (hI.1 k).2 (hk ▸ hLF)
    have hkle := le_lastK hkp
    have : (L : ℤ) ≤ v := by
      rw [hk, hv]; simp only [slotVal]; have := Fin.le_def.1 hkle; omega
    have hLv : L = v.toNat := by omega
    subst hLv; subst hr; rfl

/-- The row of a new cell, from the rows of the window. -/
theorem row_new {c : ℕ} (hc : c < w.length) {p : Fin 3} (hx : w[c]? = some (some p))
    {s : Option St} (hI : InvWin w c s) (hne : ∃ k, pres s k = true) {k : Fin 3}
    (hk : pres s k = true) :
    rowFnW w c - rowFnW w (slotVal c k) = rnS s p - rowS s k := by
  have hlast := lastCell_win hc.le hI hne
  have hrow := rowAt_cell hx
  rw [hlast] at hrow
  simp only [nextRow] at hrow
  have h2 := hI.2.1 (lastK s) k (pres_lastK hne) hk
  have hv0 : 0 ≤ slotVal c (lastK s) :=
    (isCell_of_mem_Fc ((hI.1 _).1 (pres_lastK hne))).1
  have hgap : c - (slotVal c (lastK s)).toNat = 3 - ((lastK s : Fin 3) : ℕ) := by
    have := (lastK s).isLt; simp only [slotVal] at hv0 ⊢; omega
  have hβc : rowFnW w (c : ℤ) = rowAt w c := by simp [rowFnW]
  have hβv : rowFnW w (slotVal c (lastK s)) = rowAt w (slotVal c (lastK s)).toNat := rfl
  rw [hgap] at hrow
  rw [hβc, hrow, ← hβv]
  unfold rnS
  linarith

/-- The new cell touches the cell of slot `k` exactly when it is where a touching cell would be. -/
theorem hadj_new_iff {c : ℕ} (hc : c < w.length) {p : Fin 3} (hx : w[c]? = some (some p))
    {s : Option St} (hI : InvWin w c s) (hne : ∃ k, pres s k = true) {k : Fin 3}
    (hk : pres s k = true) :
    HAdj (rowFnW w) (slotVal c k) c ↔ turnsS s p k = 0 := by
  have hr := row_new hc hx hI hne hk
  have hd : (c : ℤ) - slotVal c k = 3 - (k : ℕ) := by simp only [slotVal]; ring
  have hrise := rise_eq_rowsApart k
  unfold HAdj turnsS
  rw [hd, hrise]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h
    refine ⟨?_, by linarith⟩
    unfold Step; have := k.isLt; simp only [slotVal]; omega

/-- A value below `c` touching the new cell is in the window. -/
theorem slot_of_hadj {c : ℕ} {t : ℤ} (ht : t ∈ Fc w c) (h : HAdj (rowFnW w) t c) :
    ∃ k, t = slotVal c k := by
  have := (isCell_of_mem_Fc ht).2.2
  have h1 := h.1.2.2
  exact exists_slotVal (by omega) this

theorem fin3_last_cases (k : Fin 3) : (∃ a : Fin 2, k = a.castSucc) ∨ k = 2 := by
  fin_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr rfl

theorem fin3_zero_cases (k : Fin 3) : k = 0 ∨ ∃ a : Fin 2, k = a.succ := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

theorem conn_succ_none {c : ℕ} (hnc : ¬IsCell w c) {a b : ℤ} :
    Conn w (c + 1) a b ↔ Conn w c a b := by
  unfold Conn; rw [Fc_succ_none hnc]

/-- A piece of the cells below `c` that stays below `c - 2`, while there is a cell outside it:
when no later cell can touch it, the word is not connected. -/
theorem not_good_of_piece {c : ℕ} {x y : ℤ} (hx : x ∈ Fc w c) (hy : y ∈ cellSet w)
    (hxy : ¬Conn w c y x)
    (hfar : ∀ a b, a ∈ Fc w c → Conn w c a x → b ∈ cellSet w → HAdj (rowFnW w) a b → b < c) :
    ¬Good w := by
  intro hg
  refine not_connected_of_closed (G := hGraph (rowFnW w)) (S := (cellSet w : Set ℤ))
    (K := {z | z ∈ Fc w c ∧ Conn w c z x}) (fun z hz => (mem_Fc.1 hz.1).1) ⟨hx, conn_refl x⟩
    hy (fun hyK => hxy hyK.2) (fun a b ha hb hab => ?_) hg.2.1
  have hbc := hfar a b ha.1 ha.2 hb hab
  have hbF : b ∈ Fc w c := mem_Fc.2 ⟨hb, hbc⟩
  exact ⟨hbF, (Relation.ReflTransGen.head (sstep_symm ⟨ha.1, hbF, hab⟩) ha.2 :)⟩

/-- **A move by no cell from a window.** -/
theorem inv_win_none {c : ℕ} (hx : w[c]? = some none) {s s' : Option St}
    (hne : ∃ k, pres s k = true) (hspec : SpecNone s s') (hI : InvWin w c s) :
    Inv w (c + 1) s' := by
  have hnc : ¬IsCell w c := by rintro ⟨p, hp⟩; rw [hx] at hp; cases hp
  have hF := Fc_succ_none (w := w) hnc
  obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hI
  obtain ⟨hs1, hs2, hs3⟩ := hspec
  by_cases h12 : pres s 1 = false ∧ pres s 2 = false
  · rw [hs1 h12]
    obtain ⟨k, hk⟩ := hne
    have hk0 : ∀ k, pres s k = true → k = 0 := by
      intro k hk; fin_cases k
      · rfl
      · simp_all
      · simp_all
    refine ⟨?_, ?_, ?_, hI5⟩
    · rw [hF]; exact ⟨_, (hI1 k).1 hk⟩
    · intro a ha b hb
      rw [hF] at ha hb
      rw [conn_succ_none hnc]
      obtain ⟨ka, hka, ha'⟩ := hI4 a ha
      obtain ⟨kb, hkb, hb'⟩ := hI4 b hb
      rw [hk0 ka hka] at ha'; rw [hk0 kb hkb] at hb'
      exact ha'.trans hb'.symm
    · intro z hz
      rw [hF] at hz
      have hzc := (mem_Fc.1 hz).2
      have h1 : z ≠ slotVal c 1 := fun e => by
        have := (hI1 1).2 (e ▸ hz); simp_all
      have h2 : z ≠ slotVal c 2 := fun e => by
        have := (hI1 2).2 (e ▸ hz); simp_all
      simp only [slotVal] at h1 h2
      push_cast at h1 h2 ⊢
      simp at h1 h2
      omega
  have h12' : pres s 1 = true ∨ pres s 2 = true := by
    simp only [not_and_or, Bool.not_eq_false] at h12; exact h12
  by_cases hkept : ∀ k, pres s k = true → keptS s k = true
  · obtain ⟨hw', hp', hp2, hr', hsame'⟩ := hs2 h12' hkept
    rw [inv_of_isWin hw']
    have hpk : ∀ a : Fin 2, pres s' a.castSucc = true → pres s a.succ = true := fun a h => by
      rw [← hp' a]; exact h
    refine ⟨fun k => ?_, fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, fun z hz => ?_, hI5⟩
    · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
      · rw [hp' a, slotVal_castSucc, hF]; exact hI1 a.succ
      · rw [hp2, slotVal_two, hF]; simp [not_mem_Fc_self]
    · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
      · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
        · rw [hr' a b hk hk', slotVal_castSucc, slotVal_castSucc]
          exact hI2 _ _ (hpk a hk) (hpk b hk')
        · rw [hp2] at hk'; cases hk'
      · rw [hp2] at hk; cases hk
    · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
      · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
        · rw [hsame' a b, slotVal_castSucc, slotVal_castSucc, conn_succ_none hnc]
          exact hI3 _ _ (hpk a hk) (hpk b hk')
        · rw [hp2] at hk'; cases hk'
      · rw [hp2] at hk; cases hk
    · rw [hF] at hz
      obtain ⟨k, hk, hzk⟩ := hI4 z hz
      rcases fin3_zero_cases k with rfl | ⟨a, rfl⟩
      · have hk0 := hkept 0 hk
        unfold keptS at hk0
        rcases Bool.or_eq_true_iff.1 hk0 with h | h
        · have hp1 : pres s 1 = true := by unfold sameS at h; simp_all
          refine ⟨(0 : Fin 2).castSucc, by rw [hp']; exact hp1, ?_⟩
          rw [slotVal_castSucc, conn_succ_none hnc]
          exact hzk.trans ((hI3 0 1 hk hp1).1 h)
        · have hp1 : pres s 2 = true := by unfold sameS at h; simp_all
          refine ⟨(1 : Fin 2).castSucc, by rw [hp']; exact hp1, ?_⟩
          rw [slotVal_castSucc, conn_succ_none hnc]
          exact hzk.trans ((hI3 0 2 hk hp1).1 h)
      · refine ⟨a.castSucc, by rw [hp']; exact hk, ?_⟩
        rw [slotVal_castSucc, conn_succ_none hnc]
        exact hzk
  · push Not at hkept
    obtain ⟨k, hk, hkk⟩ := hkept
    rw [hs3 h12' ⟨k, hk, by simpa using hkk⟩]
    show ¬Good w
    have hnot : ∀ j : Fin 3, j ≠ 0 → pres s j = true → ¬Conn w c (slotVal c j) (slotVal c k) := by
      intro j hj0 hj hcj
      have := (hI3 k j hk hj).2 hcj.symm
      unfold keptS at hkk
      fin_cases j
      · exact hj0 rfl
      · simp_all
      · simp_all
    have hlow : ∀ z, Conn w c z (slotVal c k) → z ∈ Fc w c → z ≤ (c : ℤ) - 3 := by
      intro z hz hzF
      have hzc := (mem_Fc.1 hzF).2
      by_contra hlt
      obtain ⟨j, rfl⟩ := exists_slotVal (c := c) (z := z) (by omega) hzc
      have hj := (hI1 j).2 hzF
      rcases fin3_zero_cases j with rfl | ⟨a, rfl⟩
      · simp [slotVal] at hlt
      · exact hnot a.succ (Fin.succ_ne_zero a) hj hz
    have hfar : ∀ a b, a ∈ Fc w c → Conn w c a (slotVal c k) → b ∈ cellSet w →
        HAdj (rowFnW w) a b → b < c := by
      intro a b ha hak hb hab
      by_contra hbc
      have hbc' : b ≠ c := fun e => hnc (natCast_mem_cellSet.1 (e ▸ hb))
      have := hlow a hak ha
      have := hab.1.2.2
      omega
    rcases h12' with hp | hp
    · exact not_good_of_piece ((hI1 k).1 hk) (mem_Fc.1 ((hI1 1).1 hp)).1
        (hnot 1 (by decide) hp) hfar
    · exact not_good_of_piece ((hI1 k).1 hk) (mem_Fc.1 ((hI1 2).1 hp)).1
        (hnot 2 (by decide) hp) hfar

/-! ### A move by a cell -/

theorem sameS_comm (s : Option St) (k k' : Fin 3) : sameS s k k' = sameS s k' k := by
  unfold sameS
  cases pres s k <;> cases pres s k' <;> simp [eq_comm]

theorem mem_of_conn {c : ℕ} {a b : ℤ} (h : Conn w c a b) (hab : a ≠ b) : a ∈ Fc w c := by
  have := rtg_symm h
  induction this with
  | refl => exact absurd rfl hab
  | tail _ st _ => exact st.2.1

theorem conn_succ_some {c : ℕ} (hcell : IsCell w c) {a b : ℤ} :
    Conn w (c + 1) a b ↔
      Relation.ReflTransGen (SStep (hGraph (rowFnW w)) (insert (c : ℤ) (Fc w c : Set ℤ))) a b := by
  unfold Conn; rw [Fc_succ_some hcell]

/-- Two cells below `c`, with the cell `c`. -/
theorem conn_pair {c : ℕ} (hcell : IsCell w c) {a b : ℤ} (ha : a ∈ Fc w c) (hb : b ∈ Fc w c) :
    Conn w (c + 1) a b ↔ Conn w c a b ∨
      (JoinsTo (hGraph (rowFnW w)) (Fc w c) c a ∧ JoinsTo (hGraph (rowFnW w)) (Fc w c) c b) := by
  rw [conn_succ_some hcell]
  constructor
  · intro h
    rcases rtg_insert (Finset.mem_coe.2 ha) h with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd hb not_mem_Fc_self
  · rintro (h | ⟨ja, jb⟩)
    · exact rtg_mono (Set.subset_insert _ _) h
    · exact (rtg_insert_of_joins ja).trans (rtg_symm (rtg_insert_of_joins jb))

/-- A cell below `c`, with the cell `c`. -/
theorem conn_new {c : ℕ} (hcell : IsCell w c) {a : ℤ} (ha : a ∈ Fc w c) :
    Conn w (c + 1) a c ↔ JoinsTo (hGraph (rowFnW w)) (Fc w c) c a := by
  rw [conn_succ_some hcell]
  constructor
  · intro h
    rcases rtg_insert (Finset.mem_coe.2 ha) h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact absurd hc not_mem_Fc_self
    · exact h
  · exact rtg_insert_of_joins

theorem Fc_succ_lt {c : ℕ} {z : ℤ} (hz : z < c) : z ∈ Fc w (c + 1) ↔ z ∈ Fc w c := by
  rw [mem_Fc_succ]; constructor
  · rintro (h | ⟨rfl, -⟩); exact h; exact absurd hz (lt_irrefl _)
  · exact Or.inl

/-- The piece of slot `k` joins the new cell exactly when the machine says so. -/
theorem joins_iff {c : ℕ} (hc : c < w.length) {p : Fin 3} (hx : w[c]? = some (some p))
    {s : Option St} (hI : InvWin w c s) (hne : ∃ k, pres s k = true) {k : Fin 3}
    (hk : pres s k = true) :
    JoinsTo (hGraph (rowFnW w)) (Fc w c) c (slotVal c k) ↔ joinedS s p k = true := by
  unfold joinedS
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, htc, hkt⟩
    obtain ⟨j, rfl⟩ := slot_of_hadj ht htc
    have hj := (hI.1 j).2 ht
    exact ⟨j, hj, (hadj_new_iff hc hx hI hne hj).1 htc, (hI.2.2.1 j k hj hk).2 (Conn.symm hkt)⟩
  · rintro ⟨j, hj, htj, hsj⟩
    exact ⟨slotVal c j, (hI.1 j).1 hj, (hadj_new_iff hc hx hI hne hj).2 htj,
      Conn.symm ((hI.2.2.1 j k hj hk).1 hsj)⟩

/-- **A move by a cell from a window.** -/
theorem inv_win_some {c : ℕ} (hc : c < w.length) {p : Fin 3} (hx : w[c]? = some (some p))
    {s s' : Option St} (hne : ∃ k, pres s k = true) (hspec : SpecSome s p s')
    (hI : InvWin w c s) : Inv w (c + 1) s' := by
  have hcell : IsCell w c := ⟨p, hx⟩
  have hcF : (c : ℤ) ∈ cellSet w := natCast_mem_cellSet.2 hcell
  obtain ⟨hs1, hs2, hs3⟩ := hspec
  have hturn : ∀ k, pres s k = true → rowFnW w c - rowFnW w (slotVal c k) -
      rise (c - slotVal c k) = turnsS s p k := by
    intro k hk
    have hr := row_new hc hx hI hne hk
    have hd : (c : ℤ) - slotVal c k = 3 - (k : ℕ) := by simp only [slotVal]; ring
    rw [hd, rise_eq_rowsApart, hr]; unfold turnsS; ring
  have hstep : ∀ k, Step (slotVal c k) c := by
    intro k; unfold Step; have := k.isLt; simp only [slotVal]; omega
  -- a cell more than one turn away
  by_cases hfar : ∃ k, pres s k = true ∧ 1 < |turnsS s p k|
  · rw [hs1 hfar]
    show ¬Good w
    intro hg
    obtain ⟨k, hk, hk1⟩ := hfar
    have := turn_le hg.2.1 (Finset.mem_coe.2 (mem_Fc.1 ((hI.1 k).1 hk)).1)
      (Finset.mem_coe.2 hcF) (hstep k)
    rw [hturn k hk] at this
    omega
  push Not at hfar
  obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hI
  have hI' : InvWin w c s := ⟨hI1, hI2, hI3, hI4, hI5⟩
  -- a piece lost
  by_cases hlost : ∃ k, pres s k = true ∧ keptS s k = false ∧ joinedS s p k = false
  · rw [hs2 hfar hlost]
    show ¬Good w
    obtain ⟨k, hk, hkk, hkj⟩ := hlost
    have hnot : ∀ j : Fin 3, j ≠ 0 → pres s j = true → ¬Conn w c (slotVal c j) (slotVal c k) := by
      intro j hj0 hj hcj
      have := (hI3 k j hk hj).2 hcj.symm
      unfold keptS at hkk
      fin_cases j
      · exact hj0 rfl
      · simp_all
      · simp_all
    have hlow : ∀ z, Conn w c z (slotVal c k) → z ∈ Fc w c → z ≤ (c : ℤ) - 3 := by
      intro z hz hzF
      have hzc := (mem_Fc.1 hzF).2
      by_contra hlt
      obtain ⟨j, rfl⟩ := exists_slotVal (c := c) (z := z) (by omega) hzc
      have hj := (hI1 j).2 hzF
      rcases fin3_zero_cases j with rfl | ⟨a, rfl⟩
      · simp [slotVal] at hlt
      · exact hnot a.succ (Fin.succ_ne_zero a) hj hz
    have hnc : ¬Conn w c (c : ℤ) (slotVal c k) := fun h =>
      not_mem_Fc_self (mem_of_conn h (ne_of_gt (slotVal_lt c k)))
    refine not_good_of_piece ((hI1 k).1 hk) hcF hnc ?_
    intro a b ha hak hb hab
    by_contra hbc
    rcases eq_or_lt_of_le (not_lt.1 hbc) with hbc | hbc
    · subst hbc
      have : JoinsTo (hGraph (rowFnW w)) (Fc w c) c (slotVal c k) :=
        ⟨a, ha, hab, Conn.symm hak⟩
      rw [joins_iff hc hx hI' hne hk, hkj] at this
      cases this
    · have := hlow a hak ha
      have := hab.1.2.2
      omega
  push Not at hlost
  have hok : ∀ k, pres s k = true → keptS s k = true ∨ joinedS s p k = true := by
    intro k hk
    by_cases h : keptS s k = true
    · exact Or.inl h
    · exact Or.inr (by simpa using hlost k hk (by simpa using h))
  obtain ⟨hw', hp', hp2, hr', hsame', hsame2, hsame22⟩ := hs3 hfar hok
  rw [inv_of_isWin hw']
  have hpk : ∀ a : Fin 2, pres s' a.castSucc = true → pres s a.succ = true := fun a h => by
    rw [← hp' a]; exact h
  have hslotF : ∀ a : Fin 2, slotVal (c + 1) a.castSucc ∈ Fc w (c + 1) ↔
      slotVal c a.succ ∈ Fc w c := by
    intro a; rw [slotVal_castSucc]; exact Fc_succ_lt (slotVal_lt c _)
  have hrow2 : ∀ a : Fin 2, pres s' a.castSucc = true →
      rowS s' a.castSucc - rowS s' 2 = rowFnW w (slotVal c a.succ) - rowFnW w c := by
    intro a ha
    rw [hr' a ha]
    have := row_new hc hx hI' hne (hpk a ha)
    linarith
  have hJ : ∀ a : Fin 2, pres s a.succ = true →
      (Conn w (c + 1) (slotVal c a.succ) c ↔ joinedS s p a.succ = true) := by
    intro a ha
    rw [conn_new hcell ((hI1 _).1 ha), joins_iff hc hx hI' hne ha]
  refine ⟨fun k => ?_, fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, fun z hz => ?_, hI5⟩
  · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
    · rw [hp' a, hslotF a]; exact hI1 a.succ
    · rw [hp2, slotVal_two]; simp only [true_iff]; exact mem_Fc.2 ⟨hcF, by push_cast; omega⟩
  · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
    · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
      · have h1 := hrow2 a hk
        have h2 := hrow2 b hk'
        rw [slotVal_castSucc, slotVal_castSucc]
        linarith
      · rw [slotVal_castSucc, slotVal_two]; exact hrow2 a hk
    · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
      · rw [slotVal_castSucc, slotVal_two]; have := hrow2 b hk'; linarith
      · ring
  · rcases fin3_last_cases k with ⟨a, rfl⟩ | rfl
    · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
      · rw [hsame' a b, slotVal_castSucc, slotVal_castSucc,
          conn_pair hcell ((hI1 _).1 (hpk a hk)) ((hI1 _).1 (hpk b hk')),
          joins_iff hc hx hI' hne (hpk a hk), joins_iff hc hx hI' hne (hpk b hk'),
          ← hI3 _ _ (hpk a hk) (hpk b hk'), hpk a hk, hpk b hk']
        simp
      · rw [hsame2 a, slotVal_castSucc, slotVal_two, hJ a (hpk a hk), hpk a hk]
        simp
    · rcases fin3_last_cases k' with ⟨b, rfl⟩ | rfl
      · rw [sameS_comm, hsame2 b, slotVal_castSucc, slotVal_two, hpk b hk']
        simp only [Bool.true_and]
        rw [← hJ b (hpk b hk')]
        exact ⟨fun h => Conn.symm h, fun h => Conn.symm h⟩
      · simp only [hsame22, slotVal_two, true_iff]; exact conn_refl _
  · rcases mem_Fc_succ.1 hz with hz | ⟨rfl, -⟩
    · obtain ⟨k, hk, hzk⟩ := hI4 z hz
      rcases fin3_zero_cases k with rfl | ⟨a, rfl⟩
      · rcases hok 0 hk with h | h
        · unfold keptS at h
          rcases Bool.or_eq_true_iff.1 h with h | h
          · have hp1 : pres s 1 = true := by unfold sameS at h; simp_all
            refine ⟨(0 : Fin 2).castSucc, by rw [hp']; exact hp1, ?_⟩
            rw [slotVal_castSucc]
            exact (hzk.trans ((hI3 0 1 hk hp1).1 h)).mono (Nat.le_succ c)
          · have hp1 : pres s 2 = true := by unfold sameS at h; simp_all
            refine ⟨(1 : Fin 2).castSucc, by rw [hp']; exact hp1, ?_⟩
            rw [slotVal_castSucc]
            exact (hzk.trans ((hI3 0 2 hk hp1).1 h)).mono (Nat.le_succ c)
        · refine ⟨2, hp2, ?_⟩
          rw [slotVal_two]
          have : Conn w (c + 1) (slotVal c 0) c :=
            (conn_new hcell ((hI1 0).1 hk)).2 ((joins_iff hc hx hI' hne hk).2 h)
          exact (hzk.mono (Nat.le_succ c)).trans this
      · refine ⟨a.castSucc, by rw [hp']; exact hk, ?_⟩
        rw [slotVal_castSucc]
        exact hzk.mono (Nat.le_succ c)
    · exact ⟨2, hp2, by rw [slotVal_two]; exact conn_refl _⟩

/-! ### Every move -/

theorem rtg_of_connected {V : Type*} {G : SimpleGraph V} {S : Set V} (h : (G.induce S).Connected)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : Relation.ReflTransGen (SStep G S) a b := by
  have hr := h.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ y : S, Relation.ReflTransGen (G.induce S).Adj ⟨a, ha⟩ y →
      Relation.ReflTransGen (SStep G S) a y.1 := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail ⟨Subtype.prop _, Subtype.prop _, hst⟩
  exact key ⟨b, hb⟩ hr

theorem cell_ge_of_start {c : ℕ} (h : ∀ z ∈ cellSet w, (c : ℤ) ≤ z) {v : ℕ} (hv : IsCell w v) :
    c ≤ v := by
  have := h v (natCast_mem_cellSet.2 hv); omega

/-- **Each move keeps `Inv`.** -/
theorem inv_succ {c : ℕ} (hc : c < w.length) (i : Fin 30) (h : Inv w c (code i)) :
    Inv w (c + 1) (code (qstep i w[c])) := by
  have hspec := spec_qstep i w[c]
  have hx : w[c]? = some w[c] := List.getElem?_eq_getElem hc
  generalize code (qstep i w[c]) = s' at hspec ⊢
  generalize hs : code i = s at h hspec
  generalize w[c] = x at hspec hx
  rcases s with _ | (_ | _ | ⟨c₀, c₁, c₂⟩)
  · simp only [Spec] at hspec; subst hspec; exact h
  · -- start
    simp only [Inv] at h
    rcases x with _ | p
    · simp only [Spec] at hspec; subst hspec
      intro z hz
      have hz' := h z hz
      have hzc : z ≠ c := by
        rintro rfl
        obtain ⟨q, hq⟩ := natCast_mem_cellSet.1 hz
        rw [hx] at hq; cases hq
      push_cast; omega
    · simp only [Spec] at hspec
      obtain ⟨h1, h2⟩ := hspec
      by_cases hp : p = 1
      · subst hp
        obtain ⟨hw', hp0, hp1, hp2⟩ := h1 rfl
        have hcell : IsCell w c := ⟨1, hx⟩
        have hpres : ∀ k, pres s' k = true ↔ k = 2 := by
          intro k; fin_cases k <;> simp_all
        have hF : ∀ z, z ∈ Fc w (c + 1) ↔ z = c := by
          intro z
          rw [mem_Fc_succ]
          constructor
          · rintro (hz | ⟨rfl, -⟩)
            · have := h z (mem_Fc.1 hz).1; have := (mem_Fc.1 hz).2; omega
            · rfl
          · rintro rfl; exact Or.inr ⟨rfl, hcell⟩
        rw [inv_of_isWin hw']
        refine ⟨fun k => ?_, fun k k' hk hk' => ?_, fun k k' hk hk' => ?_, fun z hz => ?_, ?_⟩
        · rw [hpres, hF]
          fin_cases k <;> simp [slotVal] <;> omega
        · rw [(hpres k).1 hk, (hpres k').1 hk']; ring
        · rw [(hpres k).1 hk, (hpres k').1 hk']
          simp only [sameS, hp2, Bool.true_and, beq_self_eq_true, true_iff]
          exact conn_refl _
        · refine ⟨2, hp2, ?_⟩
          rw [(hF z).1 hz, slotVal_two]; exact conn_refl _
        · intro v q hv hbefore
          have hvc : v = c := by
            rcases Nat.lt_trichotomy v c with hlt | heq | hgt
            · exact absurd (cell_ge_of_start h ⟨q, hv⟩) (by omega)
            · exact heq
            · exact absurd hcell (hbefore c hgt)
          subst hvc
          rw [hx] at hv
          simpa using hv.symm
      · rw [h2 hp]
        show ¬Good w
        rintro ⟨-, -, hfirst⟩
        exact hp (hfirst c p hx fun u hu hcu => absurd (cell_ge_of_start h hcu) (by omega))
  · -- done
    obtain ⟨hne, hall, hlow, hfirst⟩ := h
    rcases x with _ | p
    · simp only [Spec] at hspec; subst hspec
      have hnc : ¬IsCell w c := by rintro ⟨q, hq⟩; rw [hx] at hq; cases hq
      rw [Inv, Fc_succ_none hnc]
      refine ⟨hne, fun a ha b hb => (conn_succ_none hnc).2 (hall a ha b hb), fun z hz => ?_, hfirst⟩
      have := hlow z hz; push_cast; omega
    · simp only [Spec] at hspec; subst hspec
      show ¬Good w
      obtain ⟨a0, ha0⟩ := hne
      have hcF : (c : ℤ) ∈ cellSet w := natCast_mem_cellSet.2 ⟨p, hx⟩
      refine not_good_of_piece ha0 hcF
        (fun h' => not_mem_Fc_self (mem_of_conn h' (by have := (mem_Fc.1 ha0).2; omega))) ?_
      intro a b ha _ _ hab
      have := hlow a ha
      have := hab.1.2.2
      omega
  · -- window
    have hI : InvWin w c (some (.win c₀ c₁ c₂)) := h
    rcases x with _ | p
    · exact inv_win_none hx hspec.1 hspec.2 hI
    · exact inv_win_some hc hx hspec.1 hspec.2 hI

/-- **The state after `c` letters says `Inv`.** -/
theorem inv_take : ∀ c ≤ w.length, Inv w c (code (qDFA.eval (w.take c))) := by
  intro c
  induction c with
  | zero =>
    intro _
    simp only [List.take_zero]
    show ∀ z ∈ cellSet w, ((0 : ℕ) : ℤ) ≤ z
    intro z hz; exact_mod_cast nonneg_of_mem hz
  | succ c ih =>
    intro hc
    have htake : w.take (c + 1) = w.take c ++ [w[c]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htake, DFA.eval_append_singleton]
    exact inv_succ (by omega) _ (ih (by omega))

/-! ### Accepted words -/

/-- A window accepts when its cells are all of one piece (checked on the thirty states). -/
theorem acceptQ_win : ∀ i : Fin 30, isWin (code i) = true →
    (acceptQ i = true ↔ ∀ k k' : Fin 3, pres (code i) k = true → pres (code i) k' = true →
      sameS (code i) k k' = true) := by
  decide

theorem exists_pres_win : ∀ i : Fin 30, isWin (code i) = true → ∃ k, pres (code i) k = true := by
  decide

theorem Fc_length : Fc w w.length = cellSet w := by
  ext z
  rw [mem_Fc]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := (mem_cellSet.1 h)
    have := this.2.lt
    omega

theorem connected_of_conn {F : Finset ℤ} {β : ℤ → ℤ} {a0 : ℤ} (ha0 : a0 ∈ F)
    (h : ∀ a ∈ F, Relation.ReflTransGen (SStep (hGraph β) (F : Set ℤ)) a0 a) :
    ((hGraph β).induce (F : Set ℤ)).Connected :=
  connected_of_rtg (Finset.mem_coe.2 ha0) fun y hy => h y hy

/-- **The machine accepts exactly the words that describe a region**: a cell, all cells
connected, the first cell with the letter of place `0`. -/
theorem accepts_iff_good (w : List Letter) : qDFA.eval w ∈ qDFA.accept ↔ Good w := by
  have hI := inv_take (w := w) w.length le_rfl
  rw [List.take_length] at hI
  show acceptQ (qDFA.eval w) = true ↔ Good w
  have hacc := acceptQ_win (qDFA.eval w)
  have hpres := exists_pres_win (qDFA.eval w)
  unfold acceptQ at hacc ⊢
  generalize code (qDFA.eval w) = s at hI hacc hpres ⊢
  rcases s with _ | (_ | _ | ⟨c₀, c₁, c₂⟩)
  · simp only [Option.any_none, Bool.false_eq_true, false_iff]; exact hI
  · simp only [Option.any_some, accepting, Bool.false_eq_true, false_iff]
    rintro ⟨⟨z, hz⟩, -⟩
    have h1 := hI z hz
    have h2 := (mem_cellSet.1 hz).2.lt
    omega
  · simp only [Option.any_some, accepting, true_iff]
    obtain ⟨⟨a0, ha0⟩, hall, -, hfirst⟩ := hI
    rw [Fc_length] at ha0 hall
    refine ⟨⟨a0, ha0⟩, connected_of_conn ha0 fun a ha => ?_, hfirst⟩
    have := hall a0 ha0 a ha
    unfold Conn at this; rwa [Fc_length] at this
  · have hI' : InvWin w w.length (some (.win c₀ c₁ c₂)) := hI
    obtain ⟨hI1, -, hI3, hI4, hI5⟩ := hI'
    rw [hacc rfl]
    obtain ⟨k0, hk0⟩ := hpres rfl
    constructor
    · intro hsame
      have hk0F := (hI1 k0).1 hk0
      refine ⟨⟨_, Fc_length (w := w) ▸ hk0F⟩, ?_, hI5⟩
      rw [← Fc_length (w := w)]
      refine connected_of_conn hk0F fun a ha => ?_
      obtain ⟨k, hk, hak⟩ := hI4 a ha
      exact ((hI3 k0 k hk0 hk).1 (hsame k0 k hk0 hk)).trans hak.symm
    · rintro ⟨-, hconn, -⟩ k k' hk hk'
      rw [hI3 k k' hk hk']
      unfold Conn
      rw [Fc_length]
      exact rtg_of_connected hconn (Finset.mem_coe.2 (Fc_length (w := w) ▸ (hI1 k).1 hk))
        (Finset.mem_coe.2 (Fc_length (w := w) ▸ (hI1 k').1 hk'))

end HexOneTwo
