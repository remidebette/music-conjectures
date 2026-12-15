module

public import MusicConjectures.Regions.SweepCount

/-!
# Regions read along the values: the accepted words are the regions up to translation

A note grid `G` on `ℤ²` with a *chart* (`Chart`): each point `x` has a value `val x` and a turn
`turn x`, the pair is a coordinate system of `ℤ²`, and two points touch in `G` exactly when their
values are a gap `d` apart and their turns differ by `κ d`. Then a region (a set of cells with
each note once, connected in `G`) is, moved so that its lowest value is at `0`, the word of its
values and turns (`decode`, `encodeWord`). The words the machine of `SweepCount` accepts with
every note once are those words (`count_of_machine`).

Two facts about a connected set `F` of values make the words short and their letters few.
* Values that touch are at most `n + 1` apart, so two consecutive values of `F` are too
  (`gap_le`), and the word of a region of `m` cells has at most `(m - 1) (n + 1)` letters
  (`exists_word`).
* Two values of `F` are joined by a path of fewer than `card F` steps (`reach_of_connected`):
  their gap and turns are a sum of at most `card F - 1` steps `± (d, κ d)` (`Reach`). This is how
  the turns allowed by `ok` are proved, for one grid at a time.
-/

@[expose] public section

namespace Regions.Sweep

open StepsOneTwo HexOneTwo FundamentalDomains NoteGrid Pointwise

/-! ### Paths in the graph of values -/

/-- `(a, b)` is a sum of at most `ℓ` steps `± (d, e)` with `κ d = some e`. -/
inductive Reach (κ : ℕ → Option ℤ) : ℕ → ℤ → ℤ → Prop
  | zero (ℓ : ℕ) : Reach κ ℓ 0 0
  | up {ℓ : ℕ} {a b : ℤ} {d : ℕ} {e : ℤ} : Reach κ ℓ a b → κ d = some e →
      Reach κ (ℓ + 1) (a + d) (b + e)
  | down {ℓ : ℕ} {a b : ℤ} {d : ℕ} {e : ℤ} : Reach κ ℓ a b → κ d = some e →
      Reach κ (ℓ + 1) (a - d) (b - e)

variable {κ : ℕ → Option ℤ} {β : ℤ → ℤ}

theorem Reach.mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {a b : ℤ} (hr : Reach κ ℓ a b) : Reach κ ℓ' a b := by
  induction hr generalizing ℓ' with
  | zero => exact .zero _
  | up _ hk ih =>
    obtain ⟨ℓ'', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ' by omega)
    exact .up (ih (by omega)) hk
  | down _ hk ih =>
    obtain ⟨ℓ'', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ' by omega)
    exact .down (ih (by omega)) hk

theorem reach_of_walk {S : Set ℤ} {u v : S} (p : ((tGraph κ β).induce S).Walk u v) :
    Reach κ p.length ((v : ℤ) - u) (β v - β u) := by
  induction p with
  | nil => simpa using Reach.zero 0
  | @cons x y z h _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h' : TAdj κ β x y := h
    rcases h' with ⟨hlt, hk⟩ | ⟨hlt, hk⟩
    · have := Reach.up ih hk
      have hd : (((y : ℤ) - x).toNat : ℤ) = (y : ℤ) - x := by omega
      rw [hd] at this
      convert this using 1 <;> ring
    · have := Reach.down ih hk
      have hd : (((x : ℤ) - y).toNat : ℤ) = (x : ℤ) - y := by omega
      rw [hd] at this
      convert this using 1 <;> ring

/-- **Two values of a connected set are joined by fewer steps than it has values.** -/
theorem reach_of_connected {F : Finset ℤ} (hc : ((tGraph κ β).induce (F : Set ℤ)).Connected)
    {u v : ℤ} (hu : u ∈ F) (hv : v ∈ F) : Reach κ (F.card - 1) (v - u) (β v - β u) := by
  obtain ⟨p⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hp := p.toPath.2.length_lt_natCard
  rw [show Nat.card (F : Set ℤ) = F.card from Nat.card_eq_finsetCard F] at hp
  exact (reach_of_walk p.toPath.1).mono (by omega)

/-- Values of a reach of `ℓ` steps of gaps at most `n + 1` are at most `ℓ (n + 1)` apart. -/
theorem Reach.abs_le_mul {n : ℕ} (hκ : KappaNear n κ) {ℓ : ℕ} {a b : ℤ} (h : Reach κ ℓ a b) :
    |a| ≤ ℓ * (n + 1) := by
  induction h with
  | zero => simp
  | @up ℓ a b d e _ hk ih =>
    have : d ≤ n + 1 := by by_contra hd; rw [hκ d (by omega)] at hk; cases hk
    push_cast; rw [_root_.abs_le] at ih ⊢; constructor <;> nlinarith [ih.1, ih.2]
  | @down ℓ a b d e _ hk ih =>
    have : d ≤ n + 1 := by by_contra hd; rw [hκ d (by omega)] at hk; cases hk
    push_cast; rw [_root_.abs_le] at ih ⊢; constructor <;> nlinarith [ih.1, ih.2]

/-- `ok` allows the turns of every reach of `B - 1` steps of gap `1` to `n + 1`: then it is
sound. -/
theorem okSound_of_reach {n : ℕ} {ok : ℕ → ℤ → Bool} {B : ℕ}
    (h : ∀ d e, Reach κ (B - 1) d e → 1 ≤ d → d ≤ n + 1 → ok d.toNat e = true) :
    OkSound n κ ok B := by
  intro β F hc hcard u hu v hv huv hvu
  exact h _ _ ((reach_of_connected hc hu hv).mono (by omega)) (by omega) hvu

/-! ### Gaps -/

/-- **Consecutive values of a connected set are at most `n + 1` apart.** -/
theorem gap_le {n : ℕ} (hκ : KappaNear n κ) {F : Finset ℤ}
    (hc : ((tGraph κ β).induce (F : Set ℤ)).Connected) {u v : ℤ} (hu : u ∈ F) (hv : v ∈ F)
    (huv : u < v) (hgap : ∀ z ∈ F, u < z → v ≤ z) : v - u ≤ n + 1 := by
  by_contra hlt
  refine not_connected_of_closed (G := tGraph κ β) (S := (F : Set ℤ))
    (K := {z | z ∈ F ∧ z ≤ u}) (fun z hz => hz.1) ⟨hu, le_rfl⟩ hv
    (fun h => by have := h.2; omega) (fun a b ha hb hab => ⟨hb, ?_⟩) hc
  have ha2 : a ≤ u := ha.2
  by_contra hbu
  push Not at hbu
  have := hgap b hb hbu
  have := adj_lt_of_near hκ hab (by omega)
  omega

/-! ### Charts -/

/-- A chart of a note grid `G`: values and turns form a coordinate system of `ℤ²` (`pos` gives the
point back), both additive, and two points touch exactly when their values are a gap `d` apart
and their turns differ by `κ d`. -/
structure Chart (G : SimpleGraph (Fin 2 → ℤ)) (κ : ℕ → Option ℤ) where
  val : (Fin 2 → ℤ) → ℤ
  turn : (Fin 2 → ℤ) → ℤ
  pos : ℤ → ℤ → (Fin 2 → ℤ)
  val_pos : ∀ v k, val (pos v k) = v
  turn_pos : ∀ v k, turn (pos v k) = k
  pos_val_turn : ∀ x, pos (val x) (turn x) = x
  val_add : ∀ x y, val (x + y) = val x + val y
  turn_add : ∀ x y, turn (x + y) = turn x + turn y
  adj_iff : ∀ v k v' k', G.Adj (pos v k) (pos v' k') ↔
    (v < v' ∧ κ (v' - v).toNat = some (k' - k)) ∨ (v' < v ∧ κ (v - v').toNat = some (k - k'))

variable {G : SimpleGraph (Fin 2 → ℤ)} (C : Chart G κ)

namespace Chart

/-- The cells of the values `F` with turns `β`. -/
def cells (F : Finset ℤ) (β : ℤ → ℤ) : Finset (Fin 2 → ℤ) := F.image fun v => C.pos v (β v)

theorem pos_injective : Function.Injective fun p : ℤ × ℤ => C.pos p.1 p.2 := by
  intro p q h
  have h1 := congrArg C.val h; have h2 := congrArg C.turn h
  simp only [val_pos, turn_pos] at h1 h2
  exact Prod.ext h1 h2

theorem pos_inj {v k v' k' : ℤ} : C.pos v k = C.pos v' k' ↔ v = v' ∧ k = k' :=
  ⟨fun h => by simpa using C.pos_injective (a₁ := (v, k)) (a₂ := (v', k')) h,
    fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem card_cells (F : Finset ℤ) (β : ℤ → ℤ) : (C.cells F β).card = F.card :=
  Finset.card_image_of_injective _ fun _ _ h => ((C.pos_inj).1 h).1

theorem mem_cells {F : Finset ℤ} {x : Fin 2 → ℤ} :
    x ∈ C.cells F β ↔ C.val x ∈ F ∧ x = C.pos (C.val x) (β (C.val x)) := by
  simp only [cells, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; rw [C.val_pos]; exact ⟨hv, rfl⟩
  · rintro ⟨hv, hx⟩; exact ⟨_, hv, hx.symm⟩

theorem val_zero : C.val 0 = 0 := by
  have := C.val_add 0 0; simp at this; linarith

theorem turn_zero : C.turn 0 = 0 := by
  have := C.turn_add 0 0; simp at this; linarith

theorem pos_zero : C.pos 0 0 = 0 := by
  have := C.pos_val_turn 0
  rwa [C.val_zero, C.turn_zero] at this

theorem vadd_pos (a : Fin 2 → ℤ) (v k : ℤ) :
    a +ᵥ C.pos v k = C.pos (C.val a + v) (C.turn a + k) := by
  rw [← C.pos_val_turn (a +ᵥ C.pos v k), vadd_eq_add, C.val_add, C.turn_add, C.val_pos,
    C.turn_pos]

/-- **The cells are connected in `G` exactly when their values are, in the graph of values.** -/
theorem connected_cells_iff (F : Finset ℤ) (β : ℤ → ℤ) :
    (G.induce (C.cells F β : Set (Fin 2 → ℤ))).Connected ↔
      ((tGraph κ β).induce (F : Set ℤ)).Connected := by
  let e : (F : Set ℤ) ≃ (C.cells F β : Set (Fin 2 → ℤ)) :=
    { toFun := fun v => ⟨C.pos v (β v), Finset.mem_image_of_mem _ v.2⟩
      invFun := fun x => ⟨C.val x, ((C.mem_cells).1 x.2).1⟩
      left_inv := fun v => Subtype.ext (C.val_pos _ _)
      right_inv := fun x => Subtype.ext (((C.mem_cells).1 x.2).2).symm }
  let iso : (tGraph κ β).induce (F : Set ℤ) ≃g G.induce (C.cells F β : Set (Fin 2 → ℤ)) :=
    { e with
      map_rel_iff' := by
        intro a b
        show G.Adj (C.pos a (β a)) (C.pos b (β b)) ↔ TAdj κ β a b
        rw [C.adj_iff]; rfl }
  exact iso.connected_iff.symm

/-- The note of a point is its value on the note clock. -/
def NoteOK (m : ℕ) (sa sb : ℤ) : Prop := ∀ x, noteHom m sa sb x = (C.val x : ZMod m)

end Chart

/-! ### Words, one letter more -/

section Words

variable {L : ℕ}

theorem getElem?_append_singleton (w : List (Letter L)) (x : Letter L) (v : ℕ) :
    (w ++ [x])[v]? = if v < w.length then w[v]? else if v = w.length then some x else none := by
  split_ifs with h1 h2
  · exact List.getElem?_append_left h1
  · subst h2; simp
  · rw [List.getElem?_eq_none]; simp only [List.length_append, List.length_singleton]; omega

theorem isCellS_append {w : List (Letter L)} {x : Letter L} {v : ℕ} :
    IsCellS (w ++ [x]) v ↔ IsCellS w v ∨ (v = w.length ∧ x.isSome) := by
  unfold IsCellS
  rw [getElem?_append_singleton]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h1 h2
    · exact Or.inl ⟨j, hj⟩
    · cases hj; exact Or.inr ⟨h2, by simp⟩
  · rintro (⟨j, hj⟩ | ⟨rfl, hx⟩)
    · have := IsCellS.lt ⟨j, hj⟩
      exact ⟨j, by simp only [this, ↓reduceIte]; exact hj⟩
    · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.1 hx
      exact ⟨j, by simp⟩

theorem cellSet_append_none (w : List (Letter L)) : cellSet (w ++ [none]) = cellSet w := by
  ext z
  simp only [mem_cellSet, isCellS_append, Option.isSome_none, Bool.false_eq_true, and_false,
    or_false]

theorem cellSet_append_some (w : List (Letter L)) (j : Fin L) :
    cellSet (w ++ [some j]) = insert ((w.length + 1 : ℕ) : ℤ) (cellSet w) := by
  ext z
  simp only [mem_cellSet, isCellS_append, Option.isSome_some, and_true, Finset.mem_insert]
  push_cast
  constructor
  · rintro (h | ⟨h1, h | h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h⟩)
    · left; omega
  · rintro (h | h | ⟨h1, h⟩)
    · right; exact ⟨by omega, Or.inr (by omega)⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h⟩

theorem le_length_of_mem_cellSet {w : List (Letter L)} {z : ℤ} (h : z ∈ cellSet w) :
    z ≤ w.length := by
  rcases mem_cellSet.1 h with h | ⟨h1, h2⟩
  · omega
  · have := h2.lt; omega

variable (m : ℕ)

/-- No two cells of the word have the same note. -/
def NoColl (w : List (Letter L)) : Prop := Set.InjOn (fun z : ℤ => z % (m : ℤ)) (cellSet w)

/-- Every note has a cell. -/
def AllNotes (w : List (Letter L)) : Prop :=
  ∀ b : ℕ, b < m → ∃ v ∈ cellSet w, v % (m : ℤ) = b

variable {m}

theorem testBit_iff_shift {mask b : ℕ} : (mask >>> b) % 2 = 1 ↔ mask.testBit b = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]

variable (M : Machine)

/-- **What the search keeps.** After the letters `w`: their number; and either the machine's
state after `w` with the notes of `w` and no two cells of one note, or the dead state. -/
theorem foldl_stepC (hm : 0 < m) (w : List (Letter L)) :
    (w.foldl (stepC M m) (0, 0, 1)).1 = w.length ∧
      ((NoColl m w ∧ (w.foldl (stepC M m) (0, 0, 1)).2.1 = evalQ M.qstep 0 w ∧
        ∀ b, (w.foldl (stepC M m) (0, 0, 1)).2.2.testBit b = true ↔
          b < m ∧ ∃ v ∈ cellSet w, v % (m : ℤ) = b) ∨
        (¬NoColl m w ∧ M.size ≤ (w.foldl (stepC M m) (0, 0, 1)).2.1)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, Or.inl ⟨?_, rfl, fun b => ?_⟩⟩
    · intro x hx y hy _
      simp only [cellSet, List.length_nil, Finset.range_zero, Finset.filter_empty,
        Finset.image_empty, Finset.coe_insert, Finset.coe_empty, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at hx hy
      rw [hx, hy]
    · simp only [List.foldl_nil]
      rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_iff]
      simp only [cellSet, List.length_nil, Finset.range_zero, Finset.filter_empty,
        Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false, exists_eq_left,
        Int.zero_emod]
      omega
  | append_singleton w x ih =>
    obtain ⟨hc, ih⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    generalize w.foldl (stepC M m) (0, 0, 1) = s at hc ih
    obtain ⟨c, i, mask⟩ := s
    simp only at hc ih ⊢
    subst hc
    rcases x with _ | j
    · simp only [stepC, cellSet_append_none]
      refine ⟨by simp, ?_⟩
      rcases ih with ⟨hn, hi, hb⟩ | ⟨hn, hi⟩
      · refine Or.inl ⟨by simpa [NoColl, cellSet_append_none] using hn, ?_, hb⟩
        rw [hi, evalQ, evalQ, List.foldl_append]; rfl
      · refine Or.inr ⟨by simpa [NoColl, cellSet_append_none] using hn, ?_⟩
        rw [M.qstep_of_le hi]
    · have hnew : ((w.length + 1 : ℕ) : ℤ) ∉ cellSet w := fun h => by
        have := le_length_of_mem_cellSet h; push_cast at this; omega
      have hb0 : ((w.length + 1) % m : ℕ) < m := Nat.mod_lt _ hm
      simp only [stepC]
      rcases ih with ⟨hn, hi, hb⟩ | ⟨hn, hi⟩
      · by_cases hbit : (mask >>> ((w.length + 1) % m)) % 2 = 1
        · simp only [hbit, ↓reduceIte]
          refine ⟨by simp, Or.inr ⟨?_, le_rfl⟩⟩
          obtain ⟨-, v, hv, hvm⟩ := (hb _).1 (testBit_iff_shift.1 hbit)
          intro hinj
          have := hinj (by rw [cellSet_append_some]; exact Finset.mem_insert_of_mem hv)
            (by rw [cellSet_append_some]; exact Finset.mem_insert_self _ _)
            (by simp only; rw [hvm]; push_cast; omega)
          exact hnew (this ▸ hv)
        · simp only [hbit, ↓reduceIte]
          refine ⟨by simp, Or.inl ⟨?_, ?_, fun b => ?_⟩⟩
          · intro x hx y hy hxy
            simp only [cellSet_append_some, Finset.coe_insert, Set.mem_insert_iff,
              Finset.mem_coe] at hx hy
            have hfree : ∀ v ∈ cellSet w, v % (m : ℤ) ≠ ((w.length + 1 : ℕ) : ℤ) % m := by
              intro v hv hvm
              apply hbit
              rw [testBit_iff_shift, hb]
              exact ⟨hb0, v, hv, by rw [hvm]; push_cast; omega⟩
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · rfl
            · exact absurd hxy.symm (hfree y hy)
            · exact absurd hxy (hfree x hx)
            · exact hn hx hy hxy
          · rw [hi, evalQ, evalQ, List.foldl_append]; rfl
          · rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hb,
              decide_eq_true_iff, cellSet_append_some]
            simp only [Finset.mem_insert, exists_eq_or_imp]
            constructor
            · rintro (⟨h1, h2⟩ | rfl)
              · exact ⟨h1, Or.inr h2⟩
              · exact ⟨hb0, Or.inl (Int.natCast_mod _ _).symm⟩
            · rintro ⟨h1, h2 | h2⟩
              · right; have := Int.natCast_mod (w.length + 1) m; omega
              · exact Or.inl ⟨h1, h2⟩
      · have hsub : (cellSet w : Set ℤ) ⊆ cellSet (w ++ [some j]) := by
          rw [cellSet_append_some]; exact Finset.coe_subset.2 (Finset.subset_insert _ _)
        refine ⟨by split_ifs <;> rfl, Or.inr ⟨fun hinj => hn (hinj.mono hsub), ?_⟩⟩
        split_ifs
        · exact le_rfl
        · simp only [M.qstep_of_le hi, le_refl]

theorem card_le_of_noColl (hm : 0 < m) {w : List (Letter L)} (h : NoColl m w) :
    (cellSet w).card ≤ m := by
  have := Finset.card_le_card_of_injOn (fun z : ℤ => z % (m : ℤ)) (t := Finset.Ico 0 (m : ℤ))
    (fun z _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩) h
  simpa using this

theorem mask_eq_iff {w : List (Letter L)} {mask : ℕ} (hb : ∀ b, mask.testBit b = true ↔ b < m ∧ ∃ v ∈ cellSet w,
    v % (m : ℤ) = b) : (mask == 2 ^ m - 1) = true ↔ AllNotes m w := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl b hbm
    exact ((hb b).1 (by simp [hbm])).2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hbm : b < m
    · rw [(hb b).2 ⟨hbm, h b hbm⟩, decide_eq_true hbm]
    · rw [decide_eq_false hbm, Bool.eq_false_iff]
      exact fun h' => hbm ((hb b).1 h').1

variable {n : ℕ} {o : ℤ} {ok : ℕ → ℤ → Bool}

/-- **The search accepts exactly the connected words with every note once.** -/
theorem accC_foldl_iff (hm : 0 < m)
    (hspec : ∀ i x, Spec n o κ ok (M.code i) x (M.code (M.qstep (L := L) i x)))
    (hacc : ∀ i, M.accB i = true ↔ Accepting n (M.code i))
    (hκ : KappaNear n κ) (hok : OkSound n κ ok m)
    (hw0 : isWin (M.code 0) = true) (hp0 : ∀ k : Fin (n + 1), pres (M.code 0) k = true ↔ k = Fin.last n)
    (hr0 : rowS (M.code 0) (Fin.last n) = 0) (w : List (Letter L)) :
    accC M m (w.foldl (stepC M m) (0, 0, 1)) = true ↔
      ((tGraph κ (turnZ o w)).induce (cellSet w : Set ℤ)).Connected ∧ NoColl m w ∧
        AllNotes m w := by
  obtain ⟨-, ⟨hn, hi, hb⟩ | ⟨hn, hi⟩⟩ := foldl_stepC M hm w
  · unfold accC
    rw [Bool.and_eq_true, hi, hacc, mask_eq_iff hb,
      accepting_iff_connected hspec hκ hok (inv_zero hw0 hp0 hr0) (card_le_of_noColl hm hn)]
    tauto
  · unfold accC
    rw [M.accB_of_le hi, Bool.false_and]
    exact iff_of_false (by simp) fun h => hn h.2.1

end Words

/-! ### The cells of a word -/

section Decode

variable {L : ℕ} (o : ℤ)

/-- The cells of a word, with the chart: value `v` at turn `turnZ o w v`. -/
def decode (w : List (Letter L)) : Finset (Fin 2 → ℤ) := C.cells (cellSet w) (turnZ o w)

variable {C o}

theorem turnZ_zero (w : List (Letter L)) : turnZ o w 0 = 0 := turnF_zero o w

theorem zero_mem_decode (w : List (Letter L)) : (0 : Fin 2 → ℤ) ∈ decode C o w := by
  rw [← C.pos_zero, ← turnZ_zero (o := o) w]
  exact Finset.mem_image_of_mem _ (zero_mem_cellSet w)

theorem val_nonneg_of_mem_decode {w : List (Letter L)} {x : Fin 2 → ℤ} (h : x ∈ decode C o w) :
    0 ≤ C.val x := nonneg_of_mem_cellSet ((C.mem_cells).1 h).1

theorem eq_of_mem_decode {w : List (Letter L)} {x y : Fin 2 → ℤ} (hx : x ∈ decode C o w)
    (hy : y ∈ decode C o w) (h : C.val x = C.val y) : x = y := by
  rw [((C.mem_cells).1 hx).2, ((C.mem_cells).1 hy).2, h]

theorem image_val_decode (w : List (Letter L)) : (decode C o w).image C.val = cellSet w := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ((C.mem_cells).1 hx).1
  · intro hv; exact ⟨_, Finset.mem_image_of_mem _ hv, C.val_pos _ _⟩

theorem turnZ_natCast' (w : List (Letter L)) (c : ℕ) : turnZ o w (c : ℤ) = turnF o w c := by
  simp [turnZ]

/-- **A word is given back by its cells.** -/
theorem eq_of_decode_eq {w w' : List (Letter L)} (hl : w.length = w'.length)
    (h : decode C o w = decode C o w') : w = w' := by
  have hcs : cellSet w = cellSet w' := by rw [← image_val_decode (C := C) (o := o) w, h,
    image_val_decode]
  have hturn : ∀ v ∈ cellSet w, turnZ o w v = turnZ o w' v := by
    intro v hv
    have hx : C.pos v (turnZ o w v) ∈ decode C o w' := h ▸ Finset.mem_image_of_mem _ hv
    have := ((C.mem_cells).1 hx).2
    rw [C.val_pos, C.pos_inj] at this
    exact this.2
  have hcell : ∀ c, IsCellS w c ↔ IsCellS w' c := fun c => by
    rw [← natCast_succ_mem_cellSet, ← natCast_succ_mem_cellSet, hcs]
  have hF : ∀ c ≤ w.length, turnF o w c = turnF o w' c := by
    intro c
    induction c with
    | zero => intro _; rw [turnF_zero, turnF_zero]
    | succ c ih =>
      intro hc
      by_cases hcc : IsCellS w c
      · have := hturn _ (natCast_succ_mem_cellSet.2 hcc)
        rwa [turnZ_natCast', turnZ_natCast'] at this
      · have hn : w[c]'(by omega) = none := by
          by_contra hne
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
          exact hcc ⟨j, by rw [List.getElem?_eq_getElem (by omega), hj]⟩
        have hn' : w'[c]'(by omega) = none := by
          by_contra hne
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
          exact hcc ((hcell c).2 ⟨j, by rw [List.getElem?_eq_getElem (by omega), hj]⟩)
        rw [turnF_succ o w (by omega), turnF_succ o w' (by omega), hn, hn', ih (by omega)]
  apply List.ext_getElem hl
  intro c hc hc'
  have hs := turnF_succ o w hc
  have hs' := turnF_succ o w' hc'
  rw [hF (c + 1) (by omega), hF c (by omega)] at hs
  rcases hx : w[c] with _ | j <;> rcases hx' : w'[c] with _ | j'
  · rfl
  · exact absurd ((hcell c).2 ⟨j', by rw [List.getElem?_eq_getElem hc', hx']⟩)
      (fun ⟨k, hk⟩ => by rw [List.getElem?_eq_getElem hc, hx] at hk; cases hk)
  · exact absurd ((hcell c).1 ⟨j, by rw [List.getElem?_eq_getElem hc, hx]⟩)
      (fun ⟨k, hk⟩ => by rw [List.getElem?_eq_getElem hc', hx'] at hk; cases hk)
  · rw [hx, hs'] at hs
    rw [hx'] at hs
    simp only [off, add_right_inj, sub_left_inj, Nat.cast_inj] at hs
    rw [Fin.ext hs]

end Decode

/-! ### The word of a set of values -/

section Encode

variable (V : Finset ℤ) (β : ℤ → ℤ) (o : ℤ) (L : ℕ)

/-- The last value of `V` up to `c`. -/
def prevV (c : ℕ) : ℤ :=
  if h : (V.filter (· ≤ (c : ℤ))).Nonempty then (V.filter (· ≤ (c : ℤ))).max' h else 0

/-- The letter of the value `c + 1`: no cell, or a cell whose turn is `j - o` from the last
cell. -/
def encL (c : ℕ) : Letter L :=
  if ((c + 1 : ℕ) : ℤ) ∈ V then
    if h : (β (c + 1 : ℕ) - β (prevV V c) + o).toNat < L then
      some ⟨(β (c + 1 : ℕ) - β (prevV V c) + o).toNat, h⟩
    else none
  else none

/-- The word of `N` letters of the values `V` with turns `β`. -/
def encodeWord (N : ℕ) : List (Letter L) := List.ofFn fun c : Fin N => encL V β o L c

variable {V β o L}

theorem prevV_spec (h0 : (0 : ℤ) ∈ V) (c : ℕ) :
    prevV V c ∈ V ∧ prevV V c ≤ c ∧ ∀ z ∈ V, z ≤ c → z ≤ prevV V c := by
  have hne : (V.filter (· ≤ (c : ℤ))).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, by omega⟩⟩
  unfold prevV
  simp only [hne, ↓reduceDIte]
  have hm := Finset.mem_filter.1 ((V.filter (· ≤ (c : ℤ))).max'_mem hne)
  exact ⟨hm.1, hm.2, fun z hz hzc => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hz, hzc⟩)⟩

theorem prevV_eq (h0 : (0 : ℤ) ∈ V) {c : ℕ} {p : ℤ} (hp : p ∈ V) (hpc : p ≤ c)
    (hmax : ∀ z ∈ V, z ≤ c → z ≤ p) : prevV V c = p := by
  obtain ⟨h1, h2, h3⟩ := prevV_spec h0 c
  exact le_antisymm (hmax _ h1 h2) (h3 p hp hpc)

theorem prevV_succ_mem (h0 : (0 : ℤ) ∈ V) {c : ℕ} (h : ((c + 1 : ℕ) : ℤ) ∈ V) :
    prevV V (c + 1) = ((c + 1 : ℕ) : ℤ) :=
  prevV_eq h0 h le_rfl fun _ _ hz => hz

theorem prevV_succ_not (h0 : (0 : ℤ) ∈ V) {c : ℕ} (h : ((c + 1 : ℕ) : ℤ) ∉ V) :
    prevV V (c + 1) = prevV V c := by
  obtain ⟨h1, h2, h3⟩ := prevV_spec h0 c
  refine prevV_eq h0 h1 (by push_cast; omega) fun z hz hzc => h3 z hz ?_
  rcases lt_or_eq_of_le hzc with hlt | heq
  · push_cast at hlt; omega
  · exact absurd (heq ▸ hz) h

theorem prevV_of_mem (h0 : (0 : ℤ) ∈ V) {c : ℕ} (h : (c : ℤ) ∈ V) : prevV V c = c :=
  prevV_eq h0 h le_rfl fun _ _ hz => hz

variable (V β o L) in
/-- The letters fit: each cell is between `-o` and `L - 1 - o` turns from the last cell. -/
def LettersFit : Prop :=
  ∀ c : ℕ, ((c + 1 : ℕ) : ℤ) ∈ V →
    0 ≤ β (c + 1 : ℕ) - β (prevV V c) + o ∧ β (c + 1 : ℕ) - β (prevV V c) + o < L

theorem encL_eq_some (hfit : LettersFit V β o L) {c : ℕ} (h : ((c + 1 : ℕ) : ℤ) ∈ V) :
    ∃ j : Fin L, encL V β o L c = some j ∧ ((j : ℕ) : ℤ) - o = β (c + 1 : ℕ) - β (prevV V c) := by
  obtain ⟨h1, h2⟩ := hfit c h
  have hL : (β (c + 1 : ℕ) - β (prevV V c) + o).toNat < L := by omega
  refine ⟨⟨_, hL⟩, ?_, ?_⟩
  · unfold encL; simp only [h, hL, ↓reduceIte, ↓reduceDIte]
  · simp only; omega

theorem encL_eq_none {c : ℕ} (h : ((c + 1 : ℕ) : ℤ) ∉ V) : encL V β o L c = none := by
  unfold encL; simp only [h, ↓reduceIte]

variable {N : ℕ}

theorem length_encodeWord : (encodeWord V β o L N).length = N := by simp [encodeWord]

theorem getElem_encodeWord {c : ℕ} (hc : c < (encodeWord V β o L N).length) :
    (encodeWord V β o L N)[c] = encL V β o L c := by
  simp [encodeWord]

theorem cellSet_encodeWord (hfit : LettersFit V β o L) (h0 : (0 : ℤ) ∈ V)
    (hnn : ∀ v ∈ V, 0 ≤ v) (hle : ∀ v ∈ V, v ≤ N) : cellSet (encodeWord V β o L N) = V := by
  ext z
  rw [mem_cellSet]
  constructor
  · rintro (rfl | ⟨h1, j, hj⟩)
    · exact h0
    · have hl := IsCellS.lt ⟨j, hj⟩
      rw [List.getElem?_eq_getElem hl, getElem_encodeWord] at hj
      by_contra hz
      rw [encL_eq_none (by rwa [show ((z.toNat - 1 + 1 : ℕ) : ℤ) = z by omega])] at hj
      cases hj
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hzpos : 1 ≤ z := by have := hnn z hz; omega
      have hzV : (((z.toNat - 1) + 1 : ℕ) : ℤ) ∈ V := by rwa [show ((z.toNat - 1 + 1 : ℕ) : ℤ) = z by omega]
      obtain ⟨j, hj, -⟩ := encL_eq_some hfit hzV
      have hl : z.toNat - 1 < (encodeWord V β o L N).length := by
        rw [length_encodeWord]; have := hle z hz; omega
      exact ⟨hzpos, j, by rw [List.getElem?_eq_getElem hl, getElem_encodeWord, hj]⟩

theorem turnF_encodeWord (hfit : LettersFit V β o L) (h0 : (0 : ℤ) ∈ V) (hβ0 : β 0 = 0) :
    ∀ c ≤ N, turnF o (encodeWord V β o L N) c = β (prevV V c) := by
  intro c
  induction c with
  | zero =>
    intro _
    rw [turnF_zero, prevV_of_mem h0 (by simpa using h0)]; simp [hβ0]
  | succ c ih =>
    intro hc
    have hl : c < (encodeWord V β o L N).length := by rw [length_encodeWord]; omega
    rw [turnF_succ o _ hl, getElem_encodeWord, ih (by omega)]
    by_cases hcV : ((c + 1 : ℕ) : ℤ) ∈ V
    · obtain ⟨j, hj, hjv⟩ := encL_eq_some hfit hcV
      rw [hj, off, hjv, prevV_succ_mem h0 hcV]; ring
    · rw [encL_eq_none hcV, off, prevV_succ_not h0 hcV, add_zero]

theorem turnZ_encodeWord (hfit : LettersFit V β o L) (h0 : (0 : ℤ) ∈ V) (hβ0 : β 0 = 0)
    (hnn : ∀ v ∈ V, 0 ≤ v) (hle : ∀ v ∈ V, v ≤ N) {v : ℤ} (hv : v ∈ V) :
    turnZ o (encodeWord V β o L N) v = β v := by
  have hv0 := hnn v hv
  unfold turnZ
  rw [turnF_encodeWord hfit h0 hβ0 _ (by have := hle v hv; omega),
    prevV_of_mem h0 (by rwa [Int.toNat_of_nonneg hv0]), Int.toNat_of_nonneg hv0]

end Encode

/-! ### Regions up to translation -/

section Count

variable {m : ℕ} {sa sb : ℤ}

theorem isDomainOf_iff [NeZero m] (hsurj : Function.Surjective (noteHom m sa sb))
    (D : Finset (Fin 2 → ℤ)) :
    IsDomainOf G m sa sb D ↔ D.card = m ∧ Set.InjOn (noteHom m sa sb) D ∧
      (G.induce (D : Set (Fin 2 → ℤ))).Connected := by
  rw [IsDomainOf, noteLattice, isFundamentalDomain_ker_iff _ hsurj, ZMod.card]
  tauto

variable {C}

theorem val_injOn (hnote : C.NoteOK m sa sb) {D : Finset (Fin 2 → ℤ)}
    (h : Set.InjOn (noteHom m sa sb) D) : Set.InjOn C.val D := fun x hx y hy hxy =>
  h hx hy (by rw [hnote, hnote, hxy])

theorem note_eq_iff (hnote : C.NoteOK m sa sb) (x y : Fin 2 → ℤ) :
    noteHom m sa sb x = noteHom m sa sb y ↔ C.val x % (m : ℤ) = C.val y % m := by
  rw [hnote, hnote, ZMod.intCast_eq_intCast_iff']

theorem card_eq_of_noColl_allNotes (hm : 0 < m) {V : Finset ℤ}
    (h1 : Set.InjOn (fun z : ℤ => z % (m : ℤ)) V) (h2 : ∀ b : ℕ, b < m → ∃ v ∈ V, v % (m : ℤ) = b) :
    V.card = m := by
  have hle := Finset.card_le_card_of_injOn (fun z : ℤ => z % (m : ℤ)) (t := Finset.Ico 0 (m : ℤ))
    (fun z _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩) h1
  have hge : (Finset.Ico 0 (m : ℤ)).card ≤ (V.image fun z : ℤ => z % (m : ℤ)).card := by
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_Ico] at hb
    obtain ⟨v, hv, hvb⟩ := h2 b.toNat (by omega)
    exact Finset.mem_image.2 ⟨v, hv, by rw [hvb]; omega⟩
  have := Finset.card_image_le (s := V) (f := fun z : ℤ => z % (m : ℤ))
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast] at hle hge
  omega

theorem allNotes_of_card (hm : 0 < m) {V : Finset ℤ} (h1 : Set.InjOn (fun z : ℤ => z % (m : ℤ)) V)
    (hcard : V.card = m) : ∀ b : ℕ, b < m → ∃ v ∈ V, v % (m : ℤ) = b := by
  have hsub : V.image (fun z : ℤ => z % (m : ℤ)) ⊆ Finset.Ico 0 (m : ℤ) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn h1, hcard, Int.card_Ico, sub_zero, Int.toNat_natCast])
  intro b hb
  have : (b : ℤ) ∈ V.image (fun z : ℤ => z % (m : ℤ)) := by
    rw [heq, Finset.mem_Ico]; omega
  obtain ⟨v, hv, hvb⟩ := Finset.mem_image.1 this
  exact ⟨v, hv, hvb⟩

variable {L : ℕ} {o : ℤ}

/-- **The cells of a word with every note once, connected, are a region.** -/
theorem isDomainOf_decode [NeZero m] (hnote : C.NoteOK m sa sb)
    (hsurj : Function.Surjective (noteHom m sa sb)) {w : List (Letter L)}
    (hc : ((tGraph κ (turnZ o w)).induce (cellSet w : Set ℤ)).Connected) (hn : NoColl m w)
    (ha : AllNotes m w) : IsDomainOf G m sa sb (decode C o w) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [isDomainOf_iff hsurj]
  refine ⟨?_, ?_, (C.connected_cells_iff _ _).2 hc⟩
  · rw [decode, C.card_cells]; exact card_eq_of_noColl_allNotes hm hn ha
  · intro x hx y hy hxy
    rw [note_eq_iff hnote] at hxy
    exact eq_of_mem_decode hx hy (hn ((C.mem_cells).1 hx).1 ((C.mem_cells).1 hy).1 hxy)

/-- **The word of a region is unique**: two words of one length whose cells are translates of
each other are the same. -/
theorem eq_of_vadd_decode {w w' : List (Letter L)} (hl : w.length = w'.length)
    {a a' : Fin 2 → ℤ} (h : a +ᵥ decode C o w = a' +ᵥ decode C o w') : w = w' := by
  have key : ∀ {w w' : List (Letter L)} {a a' : Fin 2 → ℤ},
      a +ᵥ decode C o w = a' +ᵥ decode C o w' → ∃ y ∈ decode C o w', a = a' + y := by
    intro w w' a a' h
    have : a ∈ a' +ᵥ decode C o w' := by
      rw [← h]; simpa using Finset.vadd_mem_vadd_finset (a := a) (zero_mem_decode (C := C) (o := o) w)
    obtain ⟨y, hy, hya⟩ := Finset.mem_vadd_finset.1 this
    exact ⟨y, hy, by rw [← hya, vadd_eq_add]⟩
  obtain ⟨y, hy, hay⟩ := key h
  obtain ⟨y', hy', hay'⟩ := key h.symm
  have hv := val_nonneg_of_mem_decode hy
  have hv' := val_nonneg_of_mem_decode hy'
  have e1 := congrArg C.val hay; have e2 := congrArg C.val hay'
  rw [C.val_add] at e1 e2
  have hy0 : y = 0 := eq_of_mem_decode hy (zero_mem_decode w') (by rw [C.val_zero]; omega)
  subst hy0
  rw [add_zero] at hay
  subst hay
  exact eq_of_decode_eq hl (by simpa using congrArg ((-a) +ᵥ ·) h)

theorem val_neg (x : Fin 2 → ℤ) : C.val (-x) = -C.val x := by
  have := C.val_add (-x) x; rw [neg_add_cancel, C.val_zero] at this; omega

theorem turn_neg (x : Fin 2 → ℤ) : C.turn (-x) = -C.turn x := by
  have := C.turn_add (-x) x; rw [neg_add_cancel, C.turn_zero] at this; omega

variable {n : ℕ} {ok : ℕ → ℤ → Bool}

/-- **Every region is a translate of the cells of a word** with every note once, connected,
whose values start at `0`. -/
theorem exists_word [NeZero m] (hnote : C.NoteOK m sa sb)
    (hsurj : Function.Surjective (noteHom m sa sb)) (hG : TransInv G) (hκ : KappaNear n κ)
    (hok : OkSound n κ ok m) {N : ℕ} (hN : (m - 1) * (n + 1) ≤ N)
    (hrange : ∀ (d : ℕ) (e : ℤ), 1 ≤ d → d ≤ n + 1 → ok d e = true → 0 ≤ e + o ∧ e + o < L)
    {D : Finset (Fin 2 → ℤ)} (hD : IsDomainOf G m sa sb D) :
    ∃ V β, ∃ a : Fin 2 → ℤ, D = a +ᵥ decode C o (encodeWord V β o L N) ∧
      ((tGraph κ (turnZ o (encodeWord V β o L N))).induce
        (cellSet (encodeWord V β o L N) : Set ℤ)).Connected ∧
      NoColl m (encodeWord V β o L N) ∧ AllNotes m (encodeWord V β o L N) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hcard, hinj, hconn⟩ := (isDomainOf_iff hsurj D).1 hD
  have hne : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image D C.val hne
  set E := (-x0) +ᵥ D with hE
  have hEgood : GoodOf G m sa sb E := GoodOf.vadd hG ⟨hconn, hinj⟩ (-x0)
  have hEcard : E.card = m := by rw [hE, Finset.card_vadd_finset, hcard]
  have hmemE : ∀ {x}, x ∈ E ↔ ∃ y ∈ D, x = -x0 + y := by
    intro x; rw [hE, Finset.mem_vadd_finset]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩
  have hval_nn : ∀ x ∈ E, 0 ≤ C.val x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hmemE.1 hx
    rw [C.val_add, val_neg]; have := hmin y hy; omega
  have h0E : (0 : Fin 2 → ℤ) ∈ E := hmemE.2 ⟨x0, hx0, by simp⟩
  have hvinj := val_injOn hnote hEgood.2
  -- the values and turns
  set V := E.image C.val with hV
  classical
  let β : ℤ → ℤ := fun v => if h : ∃ x ∈ E, C.val x = v then C.turn h.choose else 0
  have hβ : ∀ x ∈ E, β (C.val x) = C.turn x := by
    intro x hx
    have h : ∃ y ∈ E, C.val y = C.val x := ⟨x, hx, rfl⟩
    simp only [β, h, ↓reduceDIte]
    rw [hvinj h.choose_spec.1 hx h.choose_spec.2]
  have hEcells : E = C.cells V β := by
    ext x
    rw [C.mem_cells, hV, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rw [hβ x hx, C.pos_val_turn]
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      rw [hx, ← hyx, hβ y hy, C.pos_val_turn]; exact hy
  have hVconn : ((tGraph κ β).induce (V : Set ℤ)).Connected := by
    rw [← C.connected_cells_iff, ← hEcells]; exact hEgood.1
  have hVcard : V.card = m := by
    rw [hV, Finset.card_image_of_injOn hvinj, hEcard]
  have h0V : (0 : ℤ) ∈ V := Finset.mem_image.2 ⟨0, h0E, C.val_zero⟩
  have hβ0 : β 0 = 0 := by
    have := hβ 0 h0E; rwa [C.val_zero, C.turn_zero] at this
  have hnnV : ∀ v ∈ V, 0 ≤ v := by
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hval_nn x hx
  have hleV : ∀ v ∈ V, v ≤ N := by
    intro v hv
    have := (reach_of_connected hVconn h0V hv).abs_le_mul hκ
    rw [hVcard, sub_zero, abs_le] at this
    have hN' : (((m - 1 : ℕ) : ℤ) * ((n : ℤ) + 1)) ≤ N := by exact_mod_cast hN
    linarith [this.2]
  have hVinj : Set.InjOn (fun z : ℤ => z % (m : ℤ)) V := by
    intro v hv v' hv' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
    rw [hEgood.2 hx hy ((note_eq_iff hnote x y).2 h)]
  have hfit : LettersFit V β o L := by
    intro c hc
    obtain ⟨hp, hpc, hpmax⟩ := prevV_spec h0V c
    have hgap := gap_le hκ hVconn hp hc (by push_cast; omega) (fun z hz hzp => by
      by_contra hlt
      have := hpmax z hz (by push_cast at hlt; omega)
      omega)
    have hok' := hok β V hVconn (by omega) _ hp _ hc (by push_cast; omega) hgap
    exact hrange _ _ (by omega) (by omega) hok'
  -- the word
  have hcs := cellSet_encodeWord (N := N) hfit h0V hnnV hleV
  have hturn : ∀ v ∈ V, turnZ o (encodeWord V β o L N) v = β v :=
    fun v hv => turnZ_encodeWord hfit h0V hβ0 hnnV hleV hv
  have hdec : decode C o (encodeWord V β o L N) = E := by
    rw [decode, hcs, hEcells]
    exact Finset.image_congr fun v hv => by rw [hturn v hv]
  refine ⟨V, β, x0, ?_, ?_, ?_, ?_⟩
  · rw [hdec, hE, vadd_vadd, add_neg_cancel, zero_vadd]
  · rw [← C.connected_cells_iff, ← decode, hdec]; exact hEgood.1
  · rw [NoColl, hcs]; exact hVinj
  · rw [AllNotes, hcs]; exact allNotes_of_card hm hVinj hVcard

/-- **The regions up to translation are counted by the machine.** For a chart of the note grid
`G` and a numbered machine whose moves follow `Spec`: the words of `N` letters that the search
accepts (connected, every note once) number exactly the regions up to translation. -/
theorem count_of_machine [NeZero m] (hnote : C.NoteOK m sa sb)
    (hsurj : Function.Surjective (noteHom m sa sb)) (hG : TransInv G) (hκ : KappaNear n κ)
    (hok : OkSound n κ ok m) {N : ℕ} (hN : (m - 1) * (n + 1) ≤ N)
    (hrange : ∀ (d : ℕ) (e : ℤ), 1 ≤ d → d ≤ n + 1 → ok d e = true → 0 ≤ e + o ∧ e + o < L)
    (M : Machine) (hspec : ∀ i x, Spec n o κ ok (M.code i) x (M.code (M.qstep (L := L) i x)))
    (hacc : ∀ i, M.accB i = true ↔ Accepting n (M.code i))
    (hw0 : isWin (M.code 0) = true)
    (hp0 : ∀ k : Fin (n + 1), pres (M.code 0) k = true ↔ k = Fin.last n)
    (hr0 : rowS (M.code 0) (Fin.last n) = 0) :
    ∃ F : Finset (Finset (Fin 2 → ℤ)),
      F.card = accCard (stepC (L := L) M m) (accC M m) N (0, 0, 1) ∧
      (∀ E ∈ F, IsDomainOf G m sa sb E) ∧
      ∀ D, IsDomainOf G m sa sb D → ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hiff := accC_foldl_iff M (o := o) hm hspec hacc hκ hok hw0 hp0 hr0
  set S := Finset.univ.filter fun u : Fin N → Letter L =>
    accC M m ((List.ofFn u).foldl (stepC M m) (0, 0, 1)) = true with hS
  refine ⟨S.image fun u => decode C o (List.ofFn u), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rfl
    · intro u _ u' _ h
      exact List.ofFn_injective (eq_of_decode_eq (by simp) h)
  · intro E hE
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨hc, hn, ha⟩ := (hiff _).1 (Finset.mem_filter.1 hu).2
    exact isDomainOf_decode hnote hsurj hc hn ha
  · intro D hD
    obtain ⟨V, β, a, hDa, hc, hn, ha⟩ :=
      exists_word (L := L) hnote hsurj hG hκ hok hN hrange hD
    have hw : List.ofFn (fun c : Fin N => encL V β o L c) = encodeWord V β o L N := rfl
    refine ⟨decode C o (encodeWord V β o L N), ⟨Finset.mem_image.2 ⟨_, ?_, by rw [hw]⟩, a, hDa⟩,
      ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hw]; exact (hiff _).2 ⟨hc, hn, ha⟩⟩
    · rintro E' ⟨hE', a', hDa'⟩
      obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hE'
      have := eq_of_vadd_decode (by simp [length_encodeWord]) (hDa.symm.trans hDa')
      rw [this]

end Count

end Regions.Sweep
