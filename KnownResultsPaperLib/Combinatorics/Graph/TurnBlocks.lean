module

public import KnownResultsPaperLib.Combinatorics.Graph.ColourSwitch
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Blocks of layers, when the steps permute a layer

`StepBlocks.lean` (in `MusicConjectures/Paths/`) inserts blocks of layers in a group, where each
step moves all the places of a layer in the same way. The insertion needs less: a step can be any permutation of the layer, and
so can the closing. This file states it so, with no group, for `ν` steps and `ν` colours. The
words (`Row`, block, start) are as in `StepBlocks.lean`, and the proof of the insertion is the
same.

It serves for steps equal to their own opposite: two of them, `a` and `b`, form cycles `0`, `a`,
`a + b`, `b`, and going round each cycle is a permutation, not a step of the group.

* **`TurnBlocks.isHamiltonDecomposableInto_of_block`**: a graph whose places are layers, with
  `ν` such steps, splits into `ν` Hamilton cycles for every number of layers `n + k d`.

The method is our own.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {ν : ℕ}

/-! ### Colours on permutations -/

section colours

variable {A : Type v} (P : Fin ν → Equiv.Perm A) (col : Fin ν → A → Fin ν)

/-- One move along a permutation or against it. -/
def move (x : A) (m : Fin ν × Bool) : A := bif m.2 then P m.1 x else (P m.1).symm x

/-- The colour of the edge from `x` along a move. -/
def hue (x : A) (m : Fin ν × Bool) : Fin ν := bif m.2 then col m.1 x else col m.1 ((P m.1).symm x)

/-- The edges of one colour. -/
def graph (c : Fin ν) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ i, (y = P i x ∧ col i x = c) ∨ (x = P i y ∧ col i y = c)
  symm := ⟨fun _ _ ⟨h, i, k⟩ => ⟨h.symm, i, k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {P col}

theorem graph_adj (ne : ∀ x m, move P x m ≠ x) {c : Fin ν} {x y : A} :
    (graph P col c).Adj x y ↔ ∃ m, y = move P x m ∧ hue P col x m = c := by
  constructor
  · rintro ⟨-, i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨(i, true), rfl, h⟩
    · exact ⟨(i, false), by simp [move], by simpa [hue] using h⟩
  · rintro ⟨m, rfl, h⟩
    refine ⟨(ne x m).symm, m.1, ?_⟩
    obtain ⟨i, _ | _⟩ := m
    · exact Or.inr ⟨by simp [move], by simpa [hue, move] using h⟩
    · exact Or.inl ⟨rfl, h⟩

/-- **`ν` colours on `ν` permutations**: two edges of each colour at each place, each colour in
one piece. -/
theorem isHamiltonDecomposableInto_of_colours [Finite A] [Nonempty A] {G : SimpleGraph A}
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move P x m) (inj : ∀ x, Function.Injective (move P x))
    (two : ∀ x c, (Finset.univ.filter fun m => hue P col x m = c).card = 2)
    (con : ∀ c, (graph P col c).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G ν := by
  have ne : ∀ x m, move P x m ≠ x := fun x m h => (G.ne_of_adj ((hG x _).2 ⟨m, rfl⟩)) h.symm
  have deg : ∀ c x, ((graph P col c).neighborSet x).encard = 2 := by
    intro c x
    have : (graph P col c).neighborSet x = move P x ''
        (Finset.univ.filter fun m => hue P col x m = c : Finset (Fin ν × Bool)) := by
      ext y
      rw [mem_neighborSet, graph_adj ne]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨m, h1, h2⟩ => ⟨m, h2, h1.symm⟩, fun ⟨m, h1, h2⟩ => ⟨m, h2.symm, h1⟩⟩
    rw [this, (inj x).encard_image, Set.encard_coe_eq_coe_finsetCard, two]
    rfl
  have dis : ∀ c c', c ≠ c' → Disjoint (graph P col c) (graph P col c') := by
    intro c c' hc
    rw [disjoint_left]
    intro x y h h'
    obtain ⟨m, h1, h2⟩ := (graph_adj ne).1 h
    obtain ⟨m', h1', h2'⟩ := (graph_adj ne).1 h'
    obtain rfl := inj x (h1.symm.trans h1')
    exact hc (h2.symm.trans h2')
  have le : ∀ c, graph P col c ≤ G := fun c x y h => by
    obtain ⟨m, h1, -⟩ := (graph_adj ne).1 h
    exact (hG x y).2 ⟨m, h1⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨graph P col,
    PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨fun c =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨inferInstance, inferInstance, ⟨le c, deg c⟩, con c⟩, fun c c' h => dis c c' h, ?_⟩⟩
  ext x y
  rw [hG]
  simp only [iSup_adj, graph_adj ne]
  constructor
  · rintro ⟨c, m, h, -⟩
    exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    exact ⟨_, m, h, rfl⟩

end colours

/-! ### Words of rows -/

/-- The colours of the edges that leave one layer: `r i p` for the step `i` from the place `p`. -/
abbrev Row (ν : ℕ) (H : Type*) := Fin ν → H → Fin ν

variable {H : Type*}

variable (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool)

/-- The colours at the place `q` of a layer: `r` leaves it, `κ` comes from the layer below. -/
def near (κ r : Row ν H) (q : H) (m : Fin ν × Bool) : Fin ν :=
  bif m.2 then r m.1 q else bif up m.1 then κ m.1 ((π m.1).symm q) else r m.1 ((π m.1).symm q)

/-- Two edges of each colour at each place of a layer. -/
def Two (κ r : Row ν H) : Prop :=
  ∀ q c, (Finset.univ.filter fun m => near π up κ r q m = c).card = 2

/-- `F` does not change along the edges of colour `c` that leave the first `n` layers. -/
def Keeps (w : ℕ → Row ν H) (n : ℕ) (c : Fin ν) (F : ℕ → H → Prop) : Prop :=
  ∀ l < n, ∀ i p, w l i p = c → F l p = F (l + (up i).toNat) (π i p)

/-- The colour `c` is in one piece, when the layer `n` is the first layer turned by `s`. -/
def One (o : H) (w : ℕ → Row ν H) (n : ℕ) (s : Equiv.Perm H) (c : Fin ν) : Prop :=
  ∀ F, Keeps π up w n c F → (∀ p, F n p = F 0 (s p)) → ∀ l < n, ∀ p, F l p = F 0 o

/-- Each strand of the colour `c` that enters the block `b` below leaves it above at the same place,
and each place of the block is on such a strand. `κ` gives the colours of the edges that enter. -/
def Passes (b : ℕ → Row ν H) (d : ℕ) (κ : Row ν H) (c : Fin ν) : Prop :=
  ∀ F, Keeps π up b d c F →
    (∀ i p, up i = true → κ i p = c → F 0 (π i p) = F d (π i p)) ∧
      ∀ l < d, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧ F l q = F 0 (π i p)

/-- The row below the row `l`, in a word that closes with `s`. -/
def below (w : ℕ → Row ν H) (n : ℕ) (s : Equiv.Perm H) (l : ℕ) : Row ν H :=
  if l = 0 then fun i p => w (n - 1) i ((π i).symm (s.symm (π i p))) else w (l - 1)

/-- The word gives three Hamilton cycles. -/
def Good (o : H) (w : ℕ → Row ν H) (n : ℕ) (s : Equiv.Perm H) : Prop :=
  (∀ l < n, Two π up (below π w n s l) (w l)) ∧ ∀ c, One π up o w n s c

/-- `b` can be inserted after a word that ends with the colours `κ`. -/
def Block (b : ℕ → Row ν H) (d : ℕ) (κ : Row ν H) : Prop :=
  0 < d ∧ (∀ i, up i = true → b (d - 1) i = κ i) ∧
    (∀ l < d, Two π up (if l = 0 then κ else b (l - 1)) (b l)) ∧ ∀ c, Passes π up b d κ c

/-- The word `w` of `n` rows, then `b`. -/
def app (w b : ℕ → Row ν H) (n l : ℕ) : Row ν H := if l < n then w l else b (l - n)

variable {π up} {w b : ℕ → Row ν H} {n d : ℕ} {s : Equiv.Perm H} {κ : Row ν H} {o : H}

theorem Two.congr {κ' r : Row ν H} (h : Two π up κ r) (hk : ∀ i, up i = true → κ i = κ' i) :
    Two π up κ' r := by
  have : near π up κ' r = near π up κ r := by
    funext q ⟨i, a⟩
    cases a <;> cases hi : up i <;> simp [near, hi]
    rw [hk i hi]
  unfold Two
  rw [this]
  exact h

/-- **A block added to a good word.** -/
theorem Good.insert (h : Good π up o w n s) (hn : 0 < n) (hw : ∀ i, up i = true → w (n - 1) i = κ i)
    (B : Block π up b d κ) : Good π up o (app w b n) (n + d) s ∧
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
        change w (n - 1) i _ = app w b n (n + d - 1) i _
        rw [last, hb i hi', hw i hi']
      · rw [lo (by omega)]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'
      rw [hi]
      refine (two l (by omega)).congr fun i hi' => ?_
      rw [show below π (app w b n) (n + d) s (n + l) = app w b n (n + l - 1) from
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
    · have base : ∀ l < n, ∀ p, F l p = F 0 o := fun l hl p => by simpa [hl, hn] using key l hl p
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
def rep (w b : ℕ → Row ν H) (n d : ℕ) : ℕ → ℕ → Row ν H
  | 0 => w
  | k + 1 => app (rep w b n d k) b (n + k * d)

theorem Good.repeat (h : Good π up o w n s) (hn : 0 < n)
    (hw : ∀ i, up i = true → w (n - 1) i = κ i) (B : Block π up b d κ) (k : ℕ) :
    Good π up o (rep w b n d k) (n + k * d) s ∧
      ∀ i, up i = true → rep w b n d k (n + k * d - 1) i = κ i := by
  induction k with
  | zero => simpa [rep] using ⟨h, hw⟩
  | succ k ih =>
    rw [show n + (k + 1) * d = n + k * d + d by ring]
    exact ih.1.insert (by omega) ih.2 B

/-! ### Back to the graph -/

/-- **A good word gives the cycles.** `f l p` is the place `p` of the layer `l`, and the layer `n`
is the first layer turned by `s`. -/
theorem isHamiltonDecomposableInto_of_good {A : Type v} [Finite A] {G : SimpleGraph A}
    {P : Fin ν → Equiv.Perm A} (h : Good π up o w n s) (hn : 0 < n) (f : ℕ → H → A)
    (bij : Function.Bijective fun a : Fin n × H => f a.1 a.2) (hs : ∀ p, f n p = f 0 (s p))
    (hP : ∀ l < n, ∀ i p, P i (f l p) = f (l + (up i).toNat) (π i p))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move P x m) (inj : ∀ x, Function.Injective (move P x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G ν := by
  classical
  let E := Equiv.ofBijective _ bij
  let col : Fin ν → A → Fin ν := fun i x => w (E.symm x).1.1 i (E.symm x).2
  have colAt : ∀ {l} (_ : l < n) (i p), col i (f l p) = w l i p := fun {l} hl i p => by
    have : E.symm (f l p) = (⟨l, hl⟩, p) := E.symm_apply_eq.2 rfl
    simp [col, this]
  have at_ : ∀ x, ∃ l < n, ∃ p, f l p = x := fun x => by
    obtain ⟨⟨⟨l, hl⟩, p⟩, h⟩ := bij.2 x
    exact ⟨l, hl, p, h⟩
  have : Nonempty A := ⟨f 0 o⟩
  have ne : ∀ x m, move P x m ≠ x := fun x m h => (G.ne_of_adj ((hG x _).2 ⟨m, rfl⟩)) h.symm
  refine isHamiltonDecomposableInto_of_colours (col := col) hG inj (fun x c => ?_) fun c => ?_
  · obtain ⟨l, hl, q, rfl⟩ := at_ x
    rw [← h.1 l hl q c]
    congr 1
    refine Finset.filter_congr fun m _ => ?_
    suffices k : hue P col (f l q) m = near π up (below π w n s l) (w l) q m by rw [k]
    obtain ⟨i, _ | _⟩ := m
    · simp only [hue, near, Bool.cond_false]
      cases hi : up i
      · rw [Bool.cond_false, ← colAt hl i]
        congr 1
        rw [Equiv.symm_apply_eq, hP l hl, hi]
        simp
      · simp only [Bool.cond_true, below]
        split_ifs with h0
        · subst h0
          change _ = w (n - 1) i ((π i).symm (s.symm (π i ((π i).symm q))))
          rw [← colAt (show n - 1 < n by omega) i]
          congr 1
          rw [Equiv.symm_apply_eq, hP _ (by omega), hi, Bool.toNat_true,
            show n - 1 + 1 = n by omega, hs]
          simp
        · rw [← colAt (show l - 1 < n by omega) i]
          congr 1
          rw [Equiv.symm_apply_eq, hP _ (by omega), hi, Bool.toNat_true,
            show l - 1 + 1 = l by omega]
          simp
    · exact colAt hl i q
  · have := h.2 c (fun l p => (graph P col c).connectedComponentMk (f l p) =
      (graph P col c).connectedComponentMk (f 0 o)) (fun l hl i p hc => ?_) fun p => by
        simp only [hs]
    · refine (connected_iff _).2 ⟨fun x y => ?_, ‹_›⟩
      have all : ∀ x, (graph P col c).connectedComponentMk x =
          (graph P col c).connectedComponentMk (f 0 o) := fun x => by
        obtain ⟨l, hl, q, rfl⟩ := at_ x
        simpa using this l hl q
      exact ConnectedComponent.exact ((all x).trans (all y).symm)
    · have a : (graph P col c).Adj (f l p) (P i (f l p)) :=
        (graph_adj ne).2 ⟨(i, true), rfl, (colAt hl i p).trans hc⟩
      rw [hP l hl] at a
      simp only [ConnectedComponent.sound a.reachable]

/-- **One start and one block give infinitely many sizes.** `f l p` is the place `p` of the layer
`l`, and the layer `n + k d` is the first layer turned by `s`. -/
theorem isHamiltonDecomposableInto_of_block {A : Type v} [Finite A] {G : SimpleGraph A}
    {P : Fin ν → Equiv.Perm A} (h : Good π up o w n s) (hn : 0 < n)
    (hw : ∀ i, up i = true → w (n - 1) i = κ i) (B : Block π up b d κ) (k : ℕ)
    (f : ℕ → H → A) (bij : Function.Bijective fun a : Fin (n + k * d) × H => f a.1 a.2)
    (hs : ∀ p, f (n + k * d) p = f 0 (s p))
    (hP : ∀ l < n + k * d, ∀ i p, P i (f l p) = f (l + (up i).toNat) (π i p))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move P x m) (inj : ∀ x, Function.Injective (move P x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G ν :=
  isHamiltonDecomposableInto_of_good (h.repeat hn hw B k).1 (by omega) f bij hs hP hG inj

end TurnBlocks
