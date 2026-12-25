module

public import MusicConjectures.Paths.StepBlockCheck

/-!
# Blocks that can be inserted in two directions

`StepBlocks.lean` inserts layers, for a fixed layer. Here the layer grows too. The places are `(r,
j, q)`: a row `r`, a column `j` and a place `q` of a fixed group `K`. Each step stays, or goes up
one row, or goes to the next column. A colouring is a table: `T r j i q` is the colour of the edge
from `(r, j, q)` along the step `i`.

Four tables are put together: a start `S`, columns `D` to insert beside it, rows `B` to insert
above it, and a tile `C` at the crossing of the two, where each strand goes straight across.

* `OneG.insert`: columns inserted in a start.
* `PassG.insert`: columns inserted in a block of rows, with the tile.
* **`Pieces.isHamiltonDecomposableInto`**: four such pieces give three Hamilton cycles with any
  number of insertions in both directions.

The method is our own.
-/

@[expose] public section

namespace GridBlocks

open SimpleGraph StepBlocks

universe v

variable {K : Type*} [AddCommGroup K]

/-- The colours: row, column, step, place. -/
abbrev Table (K : Type*) := ℕ → ℕ → Fin 3 → K → Fin 3

variable (e : Fin 3 → K) (up side : Fin 3 → Bool)

/-- `F` does not change along the edges of colour `c` that leave the first `R` rows and `M`
columns. -/
def KeepsG (T : Table K) (R M : ℕ) (c : Fin 3) (F : ℕ → ℕ → K → Prop) : Prop :=
  ∀ r < R, ∀ j < M, ∀ i q, T r j i q = c →
    F r j q = F (r + (up i).toNat) (j + (side i).toNat) (q + e i)

/-- The colour is in one piece when rows and columns close. -/
def OneG (T : Table K) (R M : ℕ) (c : Fin 3) : Prop :=
  ∀ F, KeepsG e up side T R M c F → (∀ r < R, ∀ q, F r M q = F r 0 q) →
    (∀ j < M, ∀ q, F R j q = F 0 j q) → ∀ r < R, ∀ j < M, ∀ q, F r j q = F 0 0 0

/-- Columns close: each strand that enters below leaves above at the same place, and these strands
meet every place. -/
def PassG (T : Table K) (R M : ℕ) (c : Fin 3) : Prop :=
  ∀ F, KeepsG e up side T R M c F → (∀ r < R, ∀ q, F r M q = F r 0 q) →
    (∀ j < M, ∀ i q, up i = true → T (R - 1) j i q = c → F 0 j (q + e i) = F R j (q + e i)) ∧
      ∀ r < R, ∀ j < M, ∀ q, ∃ j' < M, ∃ i q', up i = true ∧ T (R - 1) j' i q' = c ∧
        F r j q = F 0 j' (q' + e i)

/-- Rows close: each strand that enters on the left leaves on the right at the same place, and these
strands meet every place. -/
def PassD (D : Table K) (R d : ℕ) (c : Fin 3) : Prop :=
  ∀ F, KeepsG e up side D R d c F → (∀ j < d, ∀ q, F R j q = F 0 j q) →
    (∀ r < R, ∀ i q, side i = true → D r (d - 1) i q = c → F r 0 (q + e i) = F r d (q + e i)) ∧
      ∀ r < R, ∀ j < d, ∀ q, ∃ r' < R, ∃ i q', side i = true ∧ D r' (d - 1) i q' = c ∧
        F r j q = F r' 0 (q' + e i)

/-- The tile: each strand goes straight across, upwards or to the right, and they meet every
place. -/
def PassC (C : Table K) (R d : ℕ) (c : Fin 3) : Prop :=
  ∀ F, KeepsG e up side C R d c F →
    (∀ r < R, ∀ i q, side i = true → C r (d - 1) i q = c → F r 0 (q + e i) = F r d (q + e i)) ∧
    (∀ j < d, ∀ i q, up i = true → C (R - 1) j i q = c → F 0 j (q + e i) = F R j (q + e i)) ∧
      ∀ r < R, ∀ j < d, ∀ q,
        (∃ r' < R, ∃ i q', side i = true ∧ C r' (d - 1) i q' = c ∧ F r j q = F r' 0 (q' + e i)) ∨
        ∃ j' < d, ∃ i q', up i = true ∧ C (R - 1) j' i q' = c ∧ F r j q = F 0 j' (q' + e i)

/-- The colours at a place, when rows and columns close. -/
def nearG (T : Table K) (R M r j : ℕ) (q : K) (m : Fin 3 × Bool) : Fin 3 :=
  bif m.2 then T r j m.1 q else bif up m.1 then
    T (if r = 0 then R - 1 else r - 1) j m.1 (q - e m.1) else bif side m.1 then
      T r (if j = 0 then M - 1 else j - 1) m.1 (q - e m.1) else T r j m.1 (q - e m.1)

/-- Two edges of each colour at each place. -/
def TwoG (T : Table K) (R M : ℕ) : Prop :=
  ∀ r < R, ∀ j < M, ∀ q c,
    (Finset.univ.filter fun m => nearG e up side T R M r j q m = c).card = 2

/-- The columns of `D` after `M` columns of `T`. -/
def beside (T D : Table K) (M r j : ℕ) : Fin 3 → K → Fin 3 :=
  if j < M then T r j else D r (j - M)

/-- `T` and `D` have the same colours on the edges that leave them on the right. -/
def Fits (T D : Table K) (R M d : ℕ) : Prop :=
  ∀ r < R, ∀ i, side i = true → T r (M - 1) i = D r (d - 1) i

variable {e up side} {T D : Table K} {R M d : ℕ} {c : Fin 3} {F : ℕ → ℕ → K → Prop}

omit [AddCommGroup K] in
theorem beside_lt {r j : ℕ} (h : j < M) : beside T D M r j = T r j := ite_eq_left h

omit [AddCommGroup K] in
theorem beside_add (r j : ℕ) : beside T D M r (M + j) = D r j := by simp [beside]

omit [AddCommGroup K] in
theorem Fits.beside (hd : 0 < d) : Fits side (beside T D M) D R (M + d) d := fun r _ i _ => by
  rw [show M + d - 1 = M + (d - 1) by omega, beside_add]

/-- `F` without the inserted columns. -/
def cut (F : ℕ → ℕ → K → Prop) (M d r j : ℕ) (q : K) : Prop :=
  if j < M then F r j q else F r (M + d) q

omit [AddCommGroup K] in
theorem cut_lt {r j : ℕ} (h : j < M) (q : K) : cut F M d r j q = F r j q := by simp [cut, h]

theorem KeepsG.right (h : KeepsG e up side (beside T D M) R (M + d) c F) :
    KeepsG e up side D R d c fun r j => F r (M + j) := fun r hr j hj i q hc => by
  have := h r hr (M + j) (by omega) i q (by rwa [beside_add])
  rwa [Nat.add_assoc] at this

variable (dis : ∀ i, side i = true → up i = false)
include dis

theorem KeepsG.cut (h : KeepsG e up side (beside T D M) R (M + d) c F) (hf : Fits side T D R M d)
    (hi : ∀ r < R, ∀ i q, side i = true → D r (d - 1) i q = c →
      F r M (q + e i) = F r (M + d) (q + e i)) :
    KeepsG e up side T R M c (cut F M d) := fun r hr j hj i q hc => by
  have k := h r hr j (by omega) i q (by rwa [beside_lt hj])
  rw [cut_lt hj]
  cases hs : side i
  · rw [hs] at k
    rw [show j + false.toNat = j from rfl] at k ⊢
    rwa [cut_lt hj]
  · rw [hs, dis i hs] at k
    rw [dis i hs]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at k ⊢
    rcases Nat.lt_or_ge (j + 1) M with h1 | h1
    · rwa [cut_lt h1]
    · obtain rfl : M = j + 1 := by omega
      rw [k]
      simp only [GridBlocks.cut, lt_irrefl, ite_false]
      exact hi r hr i q hs (by rw [← hf r hr i hs]; exact hc)

/-- **Columns inserted in a start.** -/
theorem OneG.insert (h : OneG e up side T R M c) (hM : 0 < M) (hf : Fits side T D R M d)
    (hD : PassD e up side D R d c) : OneG e up side (beside T D M) R (M + d) c := by
  intro F hF h1 h2
  obtain ⟨p1, p2⟩ := hD _ hF.right fun j hj q => h2 (M + j) (by omega) q
  have key := h _ (hF.cut dis hf p1) (fun r hr q => by
      simpa [GridBlocks.cut, hM] using h1 r hr q) fun j hj q => by
    rw [cut_lt hj, cut_lt hj]; exact h2 j (by omega) q
  rw [cut_lt hM] at key
  have base : ∀ r < R, ∀ j < M, ∀ q, F r j q = F 0 0 0 := fun r hr j hj q => by
    rw [← key r hr j hj q, cut_lt hj]
  intro r hr j hj q
  rcases Nat.lt_or_ge j M with hj' | hj'
  · exact base r hr j hj' q
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
    obtain ⟨r', hr', i, q', hs, hc, k⟩ := p2 r hr j (by omega) q
    have := hF r' hr' (M - 1) (by omega) i q'
      (by rw [beside_lt (by omega), hf r' hr' i hs]; exact hc)
    rw [hs, dis i hs, show M - 1 + true.toNat = M by rw [Bool.toNat_true]; omega] at this
    exact k.trans (this.symm.trans (base r' hr' _ (by omega) q'))

/-- **Columns inserted in a block of rows**: they are a tile. -/
theorem PassG.insert (h : PassG e up side T R M c) (hM : 0 < M) (hf : Fits side T D R M d)
    (hD : PassC e up side D R d c) : PassG e up side (beside T D M) R (M + d) c := by
  intro F hF h1
  obtain ⟨p1, p2, p3⟩ := hD _ hF.right
  obtain ⟨k1, k2⟩ := h _ (hF.cut dis hf p1) fun r hr q => by
    simpa [GridBlocks.cut, hM] using h1 r hr q
  have base : ∀ r < R, ∀ j < M, ∀ q, ∃ j' < M + d, ∃ i q', up i = true ∧
      beside T D M (R - 1) j' i q' = c ∧ F r j q = F 0 j' (q' + e i) := fun r hr j hj q => by
    obtain ⟨j', hj', i, q', hu, hc, k⟩ := k2 r hr j hj q
    rw [cut_lt hj, cut_lt hj'] at k
    exact ⟨j', by omega, i, q', hu, by rwa [beside_lt hj'], k⟩
  constructor
  · intro j hj i q hu hc
    rcases Nat.lt_or_ge j M with hj' | hj'
    · have := k1 j hj' i q hu (by rwa [beside_lt hj'] at hc)
      rwa [cut_lt hj', cut_lt hj'] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
      exact p2 j (by omega) i q hu (by rwa [beside_add] at hc)
  · intro r hr j hj q
    rcases Nat.lt_or_ge j M with hj' | hj'
    · exact base r hr j hj' q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
      rcases p3 r hr j (by omega) q with ⟨r', hr', i, q', hs, hc, k⟩ | ⟨j', hj', i, q', hu, hc, k⟩
      · have := hF r' hr' (M - 1) (by omega) i q'
          (by rw [beside_lt (by omega), hf r' hr' i hs]; exact hc)
        rw [hs, dis i hs, show M - 1 + true.toNat = M by rw [Bool.toNat_true]; omega] at this
        obtain ⟨j', hj', i', q'', hu, hc', k'⟩ := base r' hr' (M - 1) (by omega) q'
        exact ⟨j', hj', i', q'', hu, hc', k.trans (this.symm.trans k')⟩
      · exact ⟨M + j', by omega, i, q', hu, by rwa [beside_add], k⟩

omit dis in
theorem TwoG.insert (h : TwoG e up side T R M) (hM : 0 < M) (hd : 0 < d)
    (hf : Fits side T D R M d) (hD : TwoG e up side D R d) :
    TwoG e up side (beside T D M) R (M + d) := by
  intro r hr j hj q c
  rcases Nat.lt_or_ge j M with hj' | hj'
  · rw [← h r hr j hj' q c]
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    suffices k : nearG e up side (beside T D M) R (M + d) r j q m = nearG e up side T R M r j q m by
      rw [k]
    unfold nearG
    rw [beside_lt hj', beside_lt hj']
    congr 2
    cases hs : side m.1
    · rfl
    · simp only [Bool.cond_true]
      split_ifs
      · rw [show M + d - 1 = M + (d - 1) by omega, beside_add, hf r hr _ hs]
      · rw [beside_lt (by omega)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [← hD r hr j (by omega) q c]
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    suffices k : nearG e up side (beside T D M) R (M + d) r (M + j) q m =
        nearG e up side D R d r j q m by rw [k]
    unfold nearG
    rw [beside_add, beside_add]
    congr 2
    cases hs : side m.1
    · rfl
    · simp only [Bool.cond_true]
      rw [ite_eq_right (show M + j ≠ 0 by omega)]
      split_ifs with h0
      · subst h0
        rw [Nat.add_zero, beside_lt (by omega), hf r hr _ hs]
      · rw [show M + j - 1 = M + (j - 1) by omega, beside_add]

omit dis

/-- `D` inserted `k` times. -/
def many (T D : Table K) (M d : ℕ) : ℕ → Table K
  | 0 => T
  | k + 1 => beside (many T D M d k) D (M + k * d)

omit [AddCommGroup K] in
theorem many_all {P : Table K → ℕ → Prop} (h0 : P T M) (hd : 0 < d) (hf : Fits side T D R M d)
    (h : ∀ T' M', 0 < M' → Fits side T' D R M' d → P T' M' → P (beside T' D M') (M' + d))
    (hM : 0 < M) (k : ℕ) : P (many T D M d k) (M + k * d) ∧
      Fits side (many T D M d k) D R (M + k * d) d := by
  induction k with
  | zero => simpa [many] using ⟨h0, hf⟩
  | succ k ih =>
    rw [show M + (k + 1) * d = M + k * d + d by ring]
    exact ⟨h _ _ (by omega) ih.2 ih.1, Fits.beside hd⟩

omit [AddCommGroup K] in
/-- Two starts that agree on a row still do after the insertion. -/
theorem many_congr {T' D' : Table K} {r r' : ℕ} {i : Fin 3} (h : ∀ j < M, T r j i = T' r' j i)
    (h' : ∀ j < d, D r j i = D' r' j i) (k : ℕ) :
    ∀ j < M + k * d, many T D M d k r j i = many T' D' M d k r' j i := by
  induction k with
  | zero => simpa [many] using h
  | succ k ih =>
    intro j hj
    rw [show M + (k + 1) * d = M + k * d + d by ring] at hj
    unfold many
    rcases Nat.lt_or_ge j (M + k * d) with h1 | h1
    · rw [beside_lt h1, beside_lt h1]; exact ih j h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [beside_add, beside_add]; exact h' j (by omega)

/-! ### Tables as words, by rows and by columns -/

/-- The rows of a table with `M` columns that close. -/
def rows (T : Table K) (M : ℕ) (r : ℕ) : Row (ZMod M × K) := fun i p => T r p.1.val i p.2

/-- The steps in a row. -/
def along (e : Fin 3 → K) (side : Fin 3 → Bool) (M : ℕ) (i : Fin 3) : ZMod M × K :=
  (((side i).toNat : ZMod M), e i)

theorem val_cast (hM : 0 < M) (x : ZMod M) : x.val < M ∧ ((x.val : ℕ) : ZMod M) = x := by
  have : NeZero M := ⟨hM.ne'⟩
  exact ⟨ZMod.val_lt x, ZMod.natCast_zmod_val x⟩

theorem keeps_rows {F : ℕ → ZMod M × K → Prop} (h : Keeps (along e side M) up (rows T M) R c F) :
    KeepsG e up side T R M c fun r j q => F r ((j : ZMod M), q) := fun r hr j hj i q hc => by
  have := h r hr i ((j : ZMod M), q) (by simpa [rows, ZMod.val_natCast_of_lt hj] using hc)
  simpa [along] using this

/-- A function on the rows, from one on the table. -/
theorem keeps_table (hM : 0 < M) (h : KeepsG e up side T R M c F)
    (h1 : ∀ r < R, ∀ q, F r M q = F r 0 q) (dis : ∀ i, side i = true → up i = false) :
    Keeps (along e side M) up (rows T M) R c fun r p => F r p.1.val p.2 := by
  intro r hr i ⟨x, q⟩ hc
  have : NeZero M := ⟨hM.ne'⟩
  have k := h r hr x.val (ZMod.val_lt x) i q hc
  simp only [along, Prod.mk_add_mk]
  rw [k]
  cases hs : side i
  · simp
  · rw [dis i hs]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.cast_one]
    rcases Nat.lt_or_ge (x.val + 1) M with h2 | h2
    · have h3 : x + 1 = ((x.val + 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h3, ZMod.val_natCast_of_lt h2]
    · have h3 : x.val + 1 = M := by have := ZMod.val_lt x; omega
      have : x + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add, h3, ZMod.natCast_self]
      rw [h3, this, ZMod.val_zero, h1 r hr]

theorem one_rows (hM : 0 < M) (h : OneG e up side T R M c) :
    One (along e side M) up (rows T M) R 0 c := fun F hF hs r hr p => by
  obtain ⟨h1, h2⟩ := val_cast hM p.1
  have := h _ (keeps_rows hF) (fun r _ q => by simp) (fun j _ q => by simpa using hs (j, q))
    r hr _ h1 p.2
  simp only [h2, Nat.cast_zero] at this
  exact this

theorem oneG_of_rows (dis : ∀ i, side i = true → up i = false)
    (h : One (along e side M) up (rows T M) R 0 c) : OneG e up side T R M c :=
  fun F hF h1 h2 r hr j hj q => by
    have hM : 0 < M := by omega
    have := h _ (keeps_table hM hF h1 dis) (fun p => by
      simpa using h2 p.1.val (val_cast hM p.1).1 p.2) r hr ((j : ZMod M), q)
    simpa [ZMod.val_natCast_of_lt hj] using this

theorem passes_rows (hM : 0 < M) (dis : ∀ i, side i = true → up i = false)
    (h : PassG e up side T R M c) :
    Passes (along e side M) up (rows T M) R (rows T M (R - 1)) c := fun F hF => by
  obtain ⟨p1, p2⟩ := h _ (keeps_rows hF) fun r _ q => by simp
  have flat : ∀ i, up i = true → side i = false := fun i hu => by
    cases hs : side i
    · rfl
    · rw [dis i hs] at hu; cases hu
  refine ⟨fun i p hu hc => ?_, fun r hr p => ?_⟩
  · obtain ⟨h1, h2⟩ := val_cast hM p.1
    have := p1 _ h1 i p.2 hu hc
    rw [h2] at this
    have e1 : p + along e side M i = (p.1, p.2 + e i) := by
      ext <;> simp [along, flat i hu]
    rwa [e1]
  · obtain ⟨h1, h2⟩ := val_cast hM p.1
    obtain ⟨j, hj, i, q, hu, hc, k⟩ := p2 r hr _ h1 p.2
    refine ⟨i, ((j : ZMod M), q), hu, by simpa [rows, ZMod.val_natCast_of_lt hj] using hc, ?_⟩
    have e1 : ((j : ZMod M), q) + along e side M i = ((j : ZMod M), q + e i) := by
      ext <;> simp [along, flat i hu]
    rw [e1, ← k, h2]

theorem passG_of_rows (dis : ∀ i, side i = true → up i = false)
    (h : Passes (along e side M) up (rows T M) R (rows T M (R - 1)) c) : PassG e up side T R M c :=
  fun F hF h1 => by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact ⟨fun j hj => absurd hj (by omega), fun r _ j hj => absurd hj (by omega)⟩
    obtain ⟨p1, p2⟩ := h _ (keeps_table hM hF h1 dis)
    have flat : ∀ i, up i = true → side i = false := fun i hu => by
      cases hs : side i
      · rfl
      · rw [dis i hs] at hu; cases hu
    refine ⟨fun j hj i q hu hc => ?_, fun r hr j hj q => ?_⟩
    · have := p1 i ((j : ZMod M), q) hu (by simpa [rows, ZMod.val_natCast_of_lt hj] using hc)
      simpa [along, flat i hu, ZMod.val_natCast_of_lt hj] using this
    · obtain ⟨i, p, hu, hc, k⟩ := p2 r hr ((j : ZMod M), q)
      refine ⟨_, (val_cast hM p.1).1, i, p.2, hu, hc, ?_⟩
      simpa [along, flat i hu, ZMod.val_natCast_of_lt hj] using k

/-- Rows and columns exchanged. -/
def turn (T : Table K) : Table K := fun r j => T j r

theorem passD_of_turn (h : PassG e side up (turn D) d R c) : PassD e up side D R d c :=
  fun F hF h2 => by
    obtain ⟨p1, p2⟩ := h (fun j r => F r j) (fun j hj r hr i q hc => hF r hr j hj i q hc) h2
    exact ⟨p1, fun r hr j hj q => p2 j hj r hr q⟩

theorem two_rows (h : TwoG e up side T R M) {r : ℕ} (hr : r < R) {κ : Row (ZMod M × K)}
    (hκ : κ = rows T M (if r = 0 then R - 1 else r - 1)) (hM : 0 < M)
    (dis : ∀ i, side i = true → up i = false) : Two (along e side M) up κ (rows T M r) := by
  subst hκ
  intro p c
  have : NeZero M := ⟨hM.ne'⟩
  rw [← h r hr p.1.val (ZMod.val_lt _) p.2 c]
  congr 1
  refine Finset.filter_congr fun m _ => ?_
  suffices k : near (along e side M) up (rows T M (if r = 0 then R - 1 else r - 1)) (rows T M r)
      p m = nearG e up side T R M r p.1.val p.2 m by rw [k]
  obtain ⟨i, _ | _⟩ := m
  · simp only [near, nearG, Bool.cond_false]
    cases hu : up i
    · cases hs : side i
      · simp [rows, along, hs]
      · simp only [Bool.cond_false, Bool.cond_true, rows, along, hs, Prod.fst_sub, Prod.snd_sub,
          Bool.toNat_true, Nat.cast_one]
        congr 1
        have h1 : (((if p.1.val = 0 then M - 1 else p.1.val - 1 : ℕ)) : ZMod M) = p.1 - 1 := by
          split_ifs with h0
          · have : p.1 = 0 := (ZMod.val_eq_zero _).1 h0
            rw [this, Nat.cast_sub hM, ZMod.natCast_self, Nat.cast_one]
          · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← h1, ZMod.val_natCast_of_lt]
        have := ZMod.val_lt p.1
        split_ifs <;> omega
    · have hs : side i = false := by
        cases hs : side i
        · rfl
        · rw [dis i hs] at hu; cases hu
      simp [rows, along, hs]
  · rfl

/-! ### Four pieces -/

/-- A start `S` of `R` rows and `M` columns, `d` columns `D` and `d'` rows `B` to insert, and the
tile `C`. -/
structure Pieces (e : Fin 3 → K) (up side : Fin 3 → Bool) (S D B C : Table K) (R M d' d : ℕ) :
    Prop where
  pos : 0 < R ∧ 0 < M ∧ 0 < d' ∧ 0 < d
  dis : ∀ i, side i = true → up i = false
  two : TwoG e up side S R M ∧ TwoG e up side D R d ∧ TwoG e up side B d' M ∧ TwoG e up side C d' d
  right : Fits side S D R M d ∧ Fits side B C d' M d
  top : (∀ j < M, ∀ i, up i = true → S (R - 1) j i = B (d' - 1) j i) ∧
    ∀ j < d, ∀ i, up i = true → D (R - 1) j i = C (d' - 1) j i
  one : ∀ c, OneG e up side S R M c
  passD : ∀ c, PassD e up side D R d c
  passB : ∀ c, PassG e up side B d' M c
  passC : ∀ c, PassC e up side C d' d c

/-- **Insertions in two directions**: `R + k d'` rows and `M + l d` columns. `z` goes up one row,
and `ι` places the first row. -/
theorem Pieces.isHamiltonDecomposableInto [Finite K] {S D B C : Table K} {R M d' d : ℕ}
    (P : Pieces e up side S D B C R M d' d) (k l : ℕ) {A : Type v} [AddCommGroup A] [Finite A]
    {u : Fin 3 → A} {z : A} {ι : ZMod (M + l * d) × K →+ A} (six : Function.Injective (val u))
    (hu : ∀ i, u i = (up i).toNat • z + ι (along e side (M + l * d) i))
    (hz : (R + k * d') • z = 0) (card : Nat.card A = (R + k * d') * ((M + l * d) * Nat.card K))
    (gen : AddSubgroup.closure (Set.range u) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  obtain ⟨⟨hR, hM, hd', hd⟩, dis, ⟨t1, t2, t3, t4⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, one, pD, pB, pC⟩ := P
  have hW : 0 < M + l * d := by omega
  have : NeZero (M + l * d) := ⟨hW.ne'⟩
  have s1 := fun c => (many_all (P := fun T M => OneG e up side T R M c) (one c) hd f1
    (fun _ _ h1 h2 h3 => h3.insert dis h1 h2 (pD c)) hM l).1
  have s2 := (many_all (P := fun T M => TwoG e up side T R M) t1 hd f1
    (fun _ _ h1 h2 h3 => h3.insert h1 hd h2 t2) hM l).1
  have b1 := fun c => (many_all (P := fun T M => PassG e up side T d' M c) (pB c) hd f2
    (fun _ _ h1 h2 h3 => h3.insert dis h1 h2 (pC c)) hM l).1
  have b2 := (many_all (P := fun T M => TwoG e up side T d' M) t3 hd f2
    (fun _ _ h1 h2 h3 => h3.insert h1 hd h2 t4) hM l).1
  refine isHamiltonDecomposableInto_of_block (n := R) (d := d') (s := 0)
    (w := rows (many S D M d l) (M + l * d)) (b := rows (many B C M d l) (M + l * d))
    (κ := rows (many B C M d l) (M + l * d) (d' - 1))
    ⟨fun r hr => two_rows s2 hr ?_ hW dis, fun c => one_rows hW (s1 c)⟩ hR (fun i hi => ?_)
    ⟨hd', fun _ _ => rfl, fun r hr => two_rows b2 hr ?_ hW dis, fun c => passes_rows hW dis (b1 c)⟩
    k six hu (by rw [hz, map_zero]) (by rw [card, Nat.card_prod, Nat.card_zmod]) gen
  · unfold below
    split_ifs <;> simp
  · funext p
    exact congrFun (many_congr (fun j hj => g1 j hj i hi) (fun j hj => g2 j hj i hi) l _
      (val_cast hW p.1).1) p.2
  · split_ifs <;> rfl

end GridBlocks
