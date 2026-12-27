module

public import MusicConjectures.Paths.LiftedThree

/-!
# Blocks of layers that can be inserted

A finite commutative group with three steps is cut into `n` layers, all copies of a group `H`. Each
step stays in its layer or climbs by one, and `n` layers up is the first layer moved by `s`. A
colouring of the edges in three colours is a word of `n` rows: a row gives the colours of the edges
that leave one layer (`Row`). The colouring is a sum of three Hamilton cycles when each place has
two edges of each colour and each colour is in one piece (`Word.Good`).

A block is a word of `d` rows. It passes (`Passes`) when each strand that enters it below leaves it
above at the same place, in each colour, and these strands meet all its places. If the start and the
block end with the same colours, then the block can be inserted any number of times.

* `isHamiltonDecomposableInto_of_good`: a good word gives three Hamilton cycles.
* **`Good.insert`**: a good word stays good when a block is added.
* **`isHamiltonDecomposableInto_of_block`**: so one start and one block give three Hamilton cycles
  for every number of layers `n + k d`.

The method is our own.
-/

@[expose] public section

namespace StepBlocks

open SimpleGraph

universe v

/-! ### Colours on the steps of a group -/

section colours

variable {A : Type v} [AddCommGroup A] (u : Fin 3 → A) (col : Fin 3 → A → Fin 3)

/-- A step or its opposite. -/
def val (m : Fin 3 × Bool) : A := bif m.2 then u m.1 else -u m.1

/-- The colour of the edge from `x` along a move. `col i x` is the colour of the edge from `x` to
`x + u i`. -/
def hue (x : A) (m : Fin 3 × Bool) : Fin 3 := bif m.2 then col m.1 x else col m.1 (x - u m.1)

/-- The edges of one colour. -/
def graph (c : Fin 3) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ i, (y = x + u i ∧ col i x = c) ∨ (x = y + u i ∧ col i y = c)
  symm := ⟨fun _ _ ⟨h, i, k⟩ => ⟨h.symm, i, k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {u col}

theorem val_ne_zero (six : Function.Injective (val u)) (m : Fin 3 × Bool) : val u m ≠ 0 := by
  intro h
  have : val u (m.1, !m.2) = val u m := by
    obtain ⟨i, _ | _⟩ := m <;> simp [val] at h ⊢ <;> simp [h]
  simpa using congrArg Prod.snd (six this)

theorem graph_adj (six : Function.Injective (val u)) {c : Fin 3} {x y : A} :
    (graph u col c).Adj x y ↔ ∃ m, y = x + val u m ∧ hue u col x m = c := by
  constructor
  · rintro ⟨-, i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨(i, true), rfl, h⟩
    · exact ⟨(i, false), by simp [val], by simpa [hue] using h⟩
  · rintro ⟨m, rfl, h⟩
    refine ⟨fun h' => val_ne_zero six m (by simpa using h'), m.1, ?_⟩
    obtain ⟨i, _ | _⟩ := m
    · exact Or.inr ⟨by simp [val], by simpa [hue, val, sub_eq_add_neg] using h⟩
    · exact Or.inl ⟨rfl, h⟩

/-- **Three colours on the steps**: two edges of each colour at each place, each colour in one
piece. -/
theorem isHamiltonDecomposableInto_of_colours [Finite A] (six : Function.Injective (val u))
    (two : ∀ x c, (Finset.univ.filter fun m => hue u col x m = c).card = 2)
    (con : ∀ c, (graph u col c).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  have inj : ∀ x : A, Function.Injective fun m => x + val u m := fun x m m' h =>
    six (by simpa using h)
  have deg : ∀ c x, ((graph u col c).neighborSet x).encard = 2 := by
    intro c x
    have : (graph u col c).neighborSet x = (fun m => x + val u m) ''
        (Finset.univ.filter fun m => hue u col x m = c : Finset (Fin 3 × Bool)) := by
      ext y
      rw [mem_neighborSet, graph_adj six]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨m, h1, h2⟩ => ⟨m, h2, h1.symm⟩, fun ⟨m, h1, h2⟩ => ⟨m, h2.symm, h1⟩⟩
    rw [this, (inj x).encard_image, Set.encard_coe_eq_coe_finsetCard, two]
    rfl
  have dis : ∀ c c', c ≠ c' → Disjoint (graph u col c) (graph u col c') := by
    intro c c' hc
    rw [disjoint_left]
    intro x y h h'
    obtain ⟨m, h1, h2⟩ := (graph_adj six).1 h
    obtain ⟨m', h1', h2'⟩ := (graph_adj six).1 h'
    obtain rfl := inj x (h1.symm.trans h1')
    exact hc (h2.symm.trans h2')
  have : Nonempty A := ⟨0⟩
  refine Layers.isHamiltonDecomposableInto_three (deg 0) (deg 1) (deg 2) (dis _ _ (by decide))
    (dis _ _ (by decide)) (dis _ _ (by decide)) (fun x y => ?_) (con 0) (con 1) (con 2)
  have all : ((graph u col 0).Adj x y ∨ (graph u col 1).Adj x y ∨ (graph u col 2).Adj x y) ↔
      ∃ m, y = x + val u m := by
    simp only [graph_adj six]
    constructor
    · rintro (⟨m, h, -⟩ | ⟨m, h, -⟩ | ⟨m, h, -⟩) <;> exact ⟨m, h⟩
    · rintro ⟨m, h⟩
      have : hue u col x m = 0 ∨ hue u col x m = 1 ∨ hue u col x m = 2 := by
        generalize hue u col x m = c
        fin_cases c <;> simp
      rcases this with k | k | k
      exacts [Or.inl ⟨m, h, k⟩, Or.inr (Or.inl ⟨m, h, k⟩), Or.inr (Or.inr ⟨m, h, k⟩)]
  rw [all, circulantGraph_adj]
  constructor
  · rintro ⟨⟨i, _ | _⟩, h⟩
    · refine ⟨fun h' => val_ne_zero six (i, false) (by simpa [h'] using h), Or.inl ⟨i, ?_⟩⟩
      rw [h]; simp [val]
    · refine ⟨fun h' => val_ne_zero six (i, true) (by simpa [h'] using h), Or.inr ⟨i, ?_⟩⟩
      rw [h]; simp [val]
  · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
    · exact ⟨(i, false), by simp [val, h]⟩
    · exact ⟨(i, true), by simp [val, h]⟩

end colours

/-! ### Words of rows -/

variable {H : Type*} [AddCommGroup H]

/-- The colours of the edges that leave one layer: `r i p` for the step `i` from the place `p`. -/
abbrev Row (H : Type*) := Fin 3 → H → Fin 3

variable (e : Fin 3 → H) (up : Fin 3 → Bool)

/-- The colours at the place `q` of a layer: `r` leaves it, `κ` comes from the layer below. -/
def near (κ r : Row H) (q : H) (m : Fin 3 × Bool) : Fin 3 :=
  bif m.2 then r m.1 q else bif up m.1 then κ m.1 (q - e m.1) else r m.1 (q - e m.1)

/-- Two edges of each colour at each place of a layer. -/
def Two (κ r : Row H) : Prop :=
  ∀ q c, (Finset.univ.filter fun m => near e up κ r q m = c).card = 2

/-- `F` does not change along the edges of colour `c` that leave the first `n` layers. -/
def Keeps (w : ℕ → Row H) (n : ℕ) (c : Fin 3) (F : ℕ → H → Prop) : Prop :=
  ∀ l < n, ∀ i p, w l i p = c → F l p = F (l + (up i).toNat) (p + e i)

/-- The colour `c` is in one piece, when the layer `n` is the first layer moved by `s`. -/
def One (w : ℕ → Row H) (n : ℕ) (s : H) (c : Fin 3) : Prop :=
  ∀ F, Keeps e up w n c F → (∀ p, F n p = F 0 (p + s)) → ∀ l < n, ∀ p, F l p = F 0 0

/-- Each strand of the colour `c` that enters the block `b` below leaves it above at the same place,
and each place of the block is on such a strand. `κ` gives the colours of the edges that enter. -/
def Passes (b : ℕ → Row H) (d : ℕ) (κ : Row H) (c : Fin 3) : Prop :=
  ∀ F, Keeps e up b d c F →
    (∀ i p, up i = true → κ i p = c → F 0 (p + e i) = F d (p + e i)) ∧
      ∀ l < d, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧ F l q = F 0 (p + e i)

/-- The row below the row `l`, in a word that closes with `s`. -/
def below (w : ℕ → Row H) (n : ℕ) (s : H) (l : ℕ) : Row H :=
  if l = 0 then fun i q => w (n - 1) i (q - s) else w (l - 1)

/-- The word gives three Hamilton cycles. -/
def Good (w : ℕ → Row H) (n : ℕ) (s : H) : Prop :=
  (∀ l < n, Two e up (below w n s l) (w l)) ∧ ∀ c, One e up w n s c

/-- `b` can be inserted after a word that ends with the colours `κ`. -/
def Block (b : ℕ → Row H) (d : ℕ) (κ : Row H) : Prop :=
  0 < d ∧ (∀ i, up i = true → b (d - 1) i = κ i) ∧
    (∀ l < d, Two e up (if l = 0 then κ else b (l - 1)) (b l)) ∧ ∀ c, Passes e up b d κ c

/-- The word `w` of `n` rows, then `b`. -/
def app (w b : ℕ → Row H) (n l : ℕ) : Row H := if l < n then w l else b (l - n)

variable {e up} {w b : ℕ → Row H} {n d : ℕ} {s : H} {κ : Row H}

theorem Two.congr {κ' r : Row H} (h : Two e up κ r) (hk : ∀ i, up i = true → κ i = κ' i) :
    Two e up κ' r := by
  have : near e up κ' r = near e up κ r := by
    funext q ⟨i, a⟩
    cases a <;> cases hi : up i <;> simp [near, hi]
    rw [hk i hi]
  unfold Two
  rw [this]
  exact h

/-- **A block added to a good word.** -/
theorem Good.insert (h : Good e up w n s) (hn : 0 < n) (hw : ∀ i, up i = true → w (n - 1) i = κ i)
    (B : Block e up b d κ) : Good e up (app w b n) (n + d) s ∧
      ∀ i, up i = true → app w b n (n + d - 1) i = κ i := by
  obtain ⟨hd, hb, two, pass⟩ := B
  have lo : ∀ {l}, l < n → app w b n l = w l := fun h => ite_eq_left h
  have hi : ∀ l, app w b n (n + l) = b l := fun l => by simp [app]
  have last : app w b n (n + d - 1) = b (d - 1) := by
    rw [show n + d - 1 = n + (d - 1) by omega, hi]
  refine ⟨⟨fun l hl => ?_, fun c F hF hs => ?_⟩, fun i hi' => by rw [last, hb i hi']⟩
  · rcases Nat.lt_or_ge l n with hl' | hl'
    · rw [lo hl']
      refine (h.1 l hl').congr fun i hi' => ?_
      unfold below
      split_ifs
      · funext q
        change w (n - 1) i (q - s) = app w b n (n + d - 1) i (q - s)
        rw [last, hb i hi', hw i hi']
      · rw [lo (by omega)]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'
      rw [hi]
      refine (two l (by omega)).congr fun i hi' => ?_
      rw [show below (app w b n) (n + d) s (n + l) = app w b n (n + l - 1) from
        ite_eq_right (by omega)]
      by_cases h0 : l = 0
      · subst h0
        rw [Nat.add_zero, lo (by omega), hw i hi']
        rfl
      · rw [ite_eq_right h0, show n + l - 1 = n + (l - 1) by omega, hi]
  · obtain ⟨p1, p2⟩ := pass c (fun l => F (n + l)) fun l hl i p hc => by
      have := hF (n + l) (by omega) i p (by rw [hi]; exact hc)
      rwa [Nat.add_assoc] at this
    -- the word without the block
    have key := h.2 c (fun l p => if l < n then F l p else F (n + d) p) (fun l hl i p hc => ?_)
      (fun p => ?_)
    · have base : ∀ l < n, ∀ p, F l p = F 0 0 := fun l hl p => by simpa [hl, hn] using key l hl p
      intro l hl p
      rcases Nat.lt_or_ge l n with hl' | hl'
      · exact base l hl' p
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'
        obtain ⟨i, q, hi', hc, k⟩ := p2 l (by omega) p
        rw [← hw i hi'] at hc
        have := hF (n - 1) (by omega) i q (by rw [lo (by omega)]; exact hc)
        rw [hi', show n - 1 + true.toNat = n by simp; omega] at this
        exact k.trans (this.symm.trans (base _ (by omega) q))
    · have k := hF l (by omega) i p (by rw [lo hl]; exact hc)
      simp only [hl, ite_true]
      split_ifs with h1
      · exact k
      · have hi' : up i = true := by
          cases h2 : up i
          · rw [h2] at h1
            exact absurd hl h1
          · rfl
        rw [hi'] at k h1
        obtain rfl : l = n - 1 := by rw [Bool.toNat_true] at h1; omega
        rw [show n - 1 + true.toNat = n by simp; omega] at k
        rw [k]
        exact p1 i p hi' (by rw [← hw i hi']; exact hc)
    · simpa [hn] using hs p

/-- The word `w`, then `k` times `b`. -/
def rep (w b : ℕ → Row H) (n d : ℕ) : ℕ → ℕ → Row H
  | 0 => w
  | k + 1 => app (rep w b n d k) b (n + k * d)

theorem Good.repeat (h : Good e up w n s) (hn : 0 < n)
    (hw : ∀ i, up i = true → w (n - 1) i = κ i) (B : Block e up b d κ) (k : ℕ) :
    Good e up (rep w b n d k) (n + k * d) s ∧
      ∀ i, up i = true → rep w b n d k (n + k * d - 1) i = κ i := by
  induction k with
  | zero => simpa [rep] using ⟨h, hw⟩
  | succ k ih =>
    rw [show n + (k + 1) * d = n + k * d + d by ring]
    exact ih.1.insert (by omega) ih.2 B

/-! ### Back to the group -/

section group

variable {A : Type v} [AddCommGroup A] {u : Fin 3 → A} {z : A} {ι : H →+ A}

/-- **A good word gives three Hamilton cycles.** `z` climbs one layer, `ι` places `H` as the first
layer, and `n z` is the place `s` of it. -/
theorem isHamiltonDecomposableInto_of_good [Finite A] [Finite H] (h : Good e up w n s) (hn : 0 < n)
    (six : Function.Injective (val u)) (hu : ∀ i, u i = (up i).toNat • z + ι (e i))
    (hz : n • z = ι s) (card : Nat.card A = n * Nat.card H)
    (gen : AddSubgroup.closure (Set.range u) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  classical
  let f : Fin n × H → A := fun a => a.1.1 • z + ι a.2
  have surj : Function.Surjective f := by
    have top : AddSubgroup.zmultiples z ⊔ ι.range = ⊤ := by
      rw [← top_le_iff, ← gen, AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [hu]
      exact add_mem (AddSubgroup.mem_sup_left (AddSubgroup.nsmul_mem_zmultiples _ _))
        (AddSubgroup.mem_sup_right ⟨_, rfl⟩)
    intro x
    obtain ⟨_, ⟨k, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top x)
    have n0 : (n : ℤ) ≠ 0 := by omega
    refine ⟨(⟨(k % n).toNat, by have := Int.emod_lt_of_pos k (b := n) (by omega); omega⟩,
      (k / n) • s + p), ?_⟩
    have e1 : ((k % n).toNat : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ n0)
    have e2 : k • z = (k % n) • z + (k / n) • (n • z) := by
      rw [← natCast_zsmul z n, smul_smul, ← add_smul, mul_comm, Int.emod_add_mul_ediv]
    simp only [f, map_add, map_zsmul]
    rw [← natCast_zsmul, e1, ← hz, e2, add_assoc]
  have bij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2
    ⟨surj, by rw [card, Nat.card_prod, Nat.card_fin]⟩
  let E := Equiv.ofBijective f bij
  let col : Fin 3 → A → Fin 3 := fun i x => w (E.symm x).1.1 i (E.symm x).2
  have colAt : ∀ {l} (_ : l < n) (i p), col i (l • z + ι p) = w l i p := fun {l} hl i p => by
    have : E.symm (l • z + ι p) = (⟨l, hl⟩, p) := E.symm_apply_eq.2 rfl
    simp [col, this]
  refine isHamiltonDecomposableInto_of_colours (col := col) six (fun x c => ?_) fun c => ?_
  · obtain ⟨⟨⟨l, hl⟩, q⟩, rfl⟩ := surj x
    rw [← h.1 l hl q c]
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    suffices k : hue u col (l • z + ι q) m = near e up (below w n s l) (w l) q m by
      simp only [f, k]
    obtain ⟨i, _ | _⟩ := m
    · simp only [hue, near, Bool.cond_false, hu]
      cases hi : up i
      · rw [← colAt hl i (q - e i)]
        congr 1
        simp [add_sub_assoc]
      · simp only [Bool.cond_true, below]
        split_ifs with h0
        · subst h0
          change _ = w (n - 1) i (q - e i - s)
          rw [← colAt (show n - 1 < n by omega) i]
          congr 1
          have : (n - 1) • z = ι s - z := by
            rw [← hz, eq_sub_iff_add_eq, ← succ_nsmul]; congr 1; omega
          rw [this]
          simp only [map_sub, Bool.toNat_true, one_smul, zero_smul]
          abel
        · rw [← colAt (show l - 1 < n by omega) i]
          congr 1
          have : l • z = (l - 1) • z + z := by rw [← succ_nsmul]; congr 1; omega
          rw [this]
          simp only [map_sub, Bool.toNat_true, one_smul]
          abel
    · exact colAt hl i q
  · have := h.2 c (fun l p => (graph u col c).connectedComponentMk (l • z + ι p) =
      (graph u col c).connectedComponentMk 0) (fun l hl i p hc => ?_) fun p => ?_
    · refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
      have all : ∀ x, (graph u col c).connectedComponentMk x =
          (graph u col c).connectedComponentMk 0 := fun x => by
        obtain ⟨⟨⟨l, hl⟩, q⟩, rfl⟩ := surj x
        have := this l hl q
        simpa [f] using this
      exact ConnectedComponent.exact ((all x).trans (all y).symm)
    · have a : (graph u col c).Adj (l • z + ι p) (l • z + ι p + u i) :=
        (graph_adj six).2 ⟨(i, true), rfl, (colAt hl i p).trans hc⟩
      have : (l + (up i).toNat) • z + ι (p + e i) = l • z + ι p + u i := by
        rw [hu, add_smul, map_add]; abel
      simp only [this, ConnectedComponent.sound a.reachable]
    · simp only [hz, zero_smul, zero_add, map_add, add_comm (ι s)]

/-- **One start and one block give infinitely many sizes**: the group has `n + k d` layers. -/
theorem isHamiltonDecomposableInto_of_block [Finite A] [Finite H] (h : Good e up w n s)
    (hn : 0 < n) (hw : ∀ i, up i = true → w (n - 1) i = κ i) (B : Block e up b d κ) (k : ℕ)
    (six : Function.Injective (val u)) (hu : ∀ i, u i = (up i).toNat • z + ι (e i))
    (hz : (n + k * d) • z = ι s) (card : Nat.card A = (n + k * d) * Nat.card H)
    (gen : AddSubgroup.closure (Set.range u) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 :=
  isHamiltonDecomposableInto_of_good (h.repeat hn hw B k).1 (by omega) six hu hz card gen

end group

end StepBlocks
