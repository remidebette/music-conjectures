module

public import MusicConjectures.Paths.BackbiteLayersRing

/-!
# Notes in layers: the lists for the last layers

A block of full gaps that leaves `s` gaps free is folded (`BackbiteLayersRing`), and two kinds of
lists of cases, on the small ring of `s + 1` layers, finish the work:

* `Wound.near`: with the first note near the block, backbites give fewer rungs, the first note still
  near the same block, or one more full gap;
* `gathered`: with `s = 2`, all the rows with this block are linked to one of them.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Layers

open List SimpleGraph
open Backbite.Tree (Row Fits Con con con_spec force force_eq forceRow forceRow_eq)
open Backbite.Share (emb emb_spec con_append)
open Backbite.Thirds (dec every every_spec)

/-! ### The rules -/

/-- All rails up from the layer `c`. -/
noncomputable def fullUp (P : Net) (c : ℕ) (r : Row) : Bool :=
  every (fun v => con v (P.up v) r) P.k (Nat.mul P.k c)

/-- The first note is in the layer `c`. -/
def headAt (k c : ℕ) : Row → Bool
  | some x :: _ => Nat.beq (Nat.div x k) c
  | _ => false

/-- The rules for the small ring, for the case `i` of the book `B`. The reasons: `0`, fewer rungs,
the first note near the block; `1` and `2`, one more full gap, above the block or below it, the
first note near; `3` and `4`, the same with the first note anywhere, for `s = 3`; `100 + j`, the
case `j`, treated before. -/
noncomputable def last (k s t : ℕ) (B : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut z y := !isKept k z y
  stop n r a b := Bool.rec
    (Nat.ble a b && (Nat.blt (Nat.sub n 100) i &&
      emb (fun a => a) r false (dec (B.get (Nat.sub n 100)))))
    ((Nat.beq n 0 && (Nat.blt a b && ((headAt k 1 r || headAt k 2 r) ||
        (headAt k 0 r || headAt k s r)))) ||
      ((Nat.beq n 1 && (fullUp (ring k s t) 1 r && (headAt k 2 r || headAt k 3 r))) ||
      ((Nat.beq n 2 && (fullUp (ring k s t) s r && (headAt k s r || headAt k (Nat.pred s) r))) ||
      (Nat.beq s 3 && ((Nat.beq n 3 && fullUp (ring k s t) 1 r) ||
        (Nat.beq n 4 && fullUp (ring k s t) s r))))))
    (Nat.blt n 100)
  bad n r := cannot (ring k s t) 1 n r

/-- The rules for the smallest ring, for the case `i` of the book `B`. The reasons: `0`, the row is
`T`; `100 + j`, the case `j`, treated before. -/
noncomputable def whole (k s t : ℕ) (T : List ℕ) (B : Lean.RArray ℕ) (i : ℕ) : Kit where
  cut z y := !isKept k z y
  stop n r _ _ := Bool.rec
    (Nat.blt (Nat.sub n 100) i && emb (fun a => a) r false (dec (B.get (Nat.sub n 100))))
    (emb (fun a => a) r false (T.map some)) (Nat.blt n 100)
  bad n r := cannot (ring k s t) 1 n r

/-- Three lines on three layers, up and down in turn: the row that the others are linked to. -/
def row3 : List ℕ := [0, 3, 6, 7, 4, 1, 2, 5, 8]

/-! ### The rows of the small ring -/

variable {V : Type*} {G D : SimpleGraph V}

/-- The rows of the small ring that have the rails of the block. -/
def Held (k s t N : ℕ) (l : List (Fin N)) : Prop :=
  IsHamPath (cell (ring k s t) N) l ∧ Keeps (fun c d : Fin N => isKept k c d = true) l

/-- A row of the small ring with its block put back. -/
noncomputable def back (k b : ℕ) (f : ℤ → ℤ → V) {N : ℕ} (l : List (Fin N)) : List V :=
  unfold (fun c : Fin N => spot k b f c) (fun c d => isKept k c d = true)
    (fun c => inside k b f c) l

/-- All rails up from the layer `j` of the small ring. -/
def UpAt (k s t N : ℕ) [NeZero N] (j : ℕ) (l : List (Fin N)) : Prop :=
  ∀ z < k, Con (Fin.ofNat N (k * j + z)) (Fin.ofNat N ((ring k s t).up (k * j + z))) l

/-- The first note is in the layer `j` of the small ring. -/
def HeadAt (k N : ℕ) (j : ℕ) (l : List (Fin N)) : Prop :=
  ∃ c : Fin N, l.head? = some c ∧ (c : ℕ) / k = j

/-- What a list for `s` free gaps gives. -/
def Wound (k s t N b : ℕ) [NeZero N] (G : SimpleGraph V) (f : ℤ → ℤ → V) (l : List (Fin N)) :
    Prop :=
  ∃ l', Held k s t N l' ∧ Linked G (back k b f l) (back k b f l') ∧
    ((joints (cellRail (ring k s t) N) l' < joints (cellRail (ring k s t) N) l ∧
        ((HeadAt k N 1 l' ∨ HeadAt k N 2 l') ∨ (HeadAt k N 0 l' ∨ HeadAt k N s l'))) ∨
      (UpAt k s t N 1 l' ∧ (HeadAt k N 2 l' ∨ HeadAt k N 3 l')) ∨
      (UpAt k s t N s l' ∧ (HeadAt k N s l' ∨ HeadAt k N (s - 1) l')) ∨
      (s = 3 ∧ (UpAt k s t N 1 l' ∨ UpAt k s t N s l')))

section

variable {k m s t b N : ℕ} [NeZero N] {f : ℤ → ℤ → V} (h : Layered k m t G D f) (hbs : b + s = m)
  (hk : 0 < k) (hb : 2 ≤ b) (hs : 2 ≤ s) (hN : N = k * (s + 1)) (hc : Fine k s t N)

theorem headAt_spec {c : ℕ} {r : Row} (hr : headAt k c r = true)
    (hi : ∀ a, some a ∈ r → a < N) {l : List (Fin N)} (hf : Fits (Fin.ofNat N) r l) :
    HeadAt k N c l := by
  unfold headAt at hr
  split at hr
  · next x r =>
    refine ⟨_, hf.head? rfl, ?_⟩
    change x % N / k = c
    rw [Nat.mod_eq_of_lt (hi x (by simp))]
    exact Nat.eq_of_beq_eq_true hr
  · simp at hr

theorem fullUp_spec {c : ℕ} {r : Row} (hr : fullUp (ring k s t) c r = true) {l : List (Fin N)}
    (hf : Fits (Fin.ofNat N) r l) : UpAt k s t N c l := fun z hz =>
  (con_spec (every_spec hr (i := k * c + z) (Nat.le_add_right _ _)
    (by change _ < k * c + k; omega)) hf).2.2

include h hbs hk hb hs hN hc

/-- The backbites of the small ring that keep the rails of the block. -/
theorem rows_ring : Rows (ring k s t) (fun z y => !isKept k z y) (cell (ring k s t) N)
    (Fin.ofNat N) (Held k s t N) (fun l l' => Linked G (back k b f l) (back k b f l')) where
  ham h := h.1
  refl _ := .refl
  trans := Linked.trans
  reverse {l} hl := by
    refine ⟨⟨hl.1.reverse, fun c d hcd => Share.Con.reverse (hl.2 c d hcd)⟩, ?_⟩
    unfold back
    rw [(fold h hbs hk hb hs hN hc).unfold_reverse]
    exact .reverse _
  bite {x y z l₁ l₂} _ hy hz hcut h1 h0 h2 h3 h4 := by
    have val : ∀ {a}, In (ring k s t) a → ((Fin.ofNat N a : Fin N) : ℕ) = a := fun h =>
      Nat.mod_eq_of_lt ((in_ring hN hk).mp h)
    have hp : ¬isKept k (Fin.ofNat N z : Fin N) (Fin.ofNat N y : Fin N) = true := by
      rw [val hy, val hz]; simpa using hcut
    obtain ⟨h5, h6, h7⟩ := (fold h hbs hk hb hs hN hc).bite hp h1 h0 h2 h3 h4.1 h4.2
    exact ⟨⟨h5, h6⟩, h7⟩

omit h hbs hb in
/-- A shape without room for the rails of the block, or with two last notes, is no row. -/
theorem not_fits {n : ℕ} {r : Row} (hr : cannot (ring k s t) 1 n r = true)
    (hi : Inside (ring k s t) r) {l : List (Fin N)} (hl : Held k s t N l) :
    ¬Fits (Fin.ofNat N) r l := by
  intro hf
  have w := names_cell hN hk hc
  have val : ∀ {a}, In (ring k s t) a → ((Fin.ofNat N a : Fin N) : ℕ) = a := fun h =>
    Nat.mod_eq_of_lt ((in_ring hN hk).mp h)
  rcases cannot_spec hr with hr | ⟨v, hr⟩
  · exact dead_spec w hr hi hl.1 hf
  unfold missAt at hr
  change (Bool.rec (Nat.beq (v / k) 0 && miss _ v (v + k) r) (miss _ v (v - k) r)
    (Nat.beq (v / k) 1) : Bool) = true at hr
  have inw : ∀ {w}, miss (ring k s t) v w r = true → In (ring k s t) w := by
    intro w h
    simp only [miss, Bool.and_eq_true, inn_iff] at h
    exact h.1
  have inv : v / k ≤ 1 → In (ring k s t) v := fun h => by
    rw [in_ring hN hk, hN, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  cases h5 : Nat.beq (v / k) 1 <;> rw [h5] at hr <;> dsimp only at hr
  · obtain ⟨h6, h7⟩ := (Bool.and_eq_true _ _).mp hr
    have h6 := Nat.eq_of_beq_eq_true h6
    refine miss_spec w h7 hi hl.1.1 hf (hl.2 _ _ ?_)
    beta_reduce
    rw [val (inv (by omega)), val (inw h7), isKept_iff, Nat.add_div_right _ hk, Nat.add_mod_right]
    exact ⟨rfl, .inl ⟨h6, by omega⟩⟩
  · have h5 := Nat.eq_of_beq_eq_true h5
    have hv := inv (by omega)
    refine miss_spec w hr hi hl.1.1 hf (hl.2 _ _ ?_)
    beta_reduce
    rw [val hv, val (inw hr), isKept_iff]
    obtain ⟨a, rfl⟩ : ∃ a, v = a + k := Nat.exists_eq_add_of_le' (by
      by_contra hv
      rw [Nat.div_eq_of_lt (by omega)] at h5; omega)
    rw [Nat.add_sub_cancel, Nat.add_mod_right]
    rw [Nat.add_div_right _ hk] at h5 ⊢
    exact ⟨rfl, .inr ⟨h5, by omega⟩⟩

/-- **A list for `s` free gaps**: when every case passes, every case is right. -/
theorem wound {B : Lean.RArray ℕ} {n : ℕ}
    (hB : ∀ i < n, ∃ ops, passes (ring k s t) (last k s t B) B i ops = true) :
    ∀ i < n, ∀ l, Held k s t N l → Fits (Fin.ofNat N) (dec (B.get i)) l →
      Wound k s t N b G f l := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hin l hl hf
    obtain ⟨ops, hrun⟩ := hB i hin
    simp only [passes, forceRow_eq] at hrun
    obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
    refine run_spec (names_cell hN hk hc) (rows_ring h hbs hk hb hs hN hc)
      (fun n r a c l' hst hr hf hl' hL hj => ?_)
      (fun n r hbd hr => not_fits hk hs hN hc hbd hr hl) hl hrun (by simpa using insideB_spec hr) mem_cons_self hf
    have hd : ∀ {c}, headAt k c r = true → HeadAt k N c l' := fun hc =>
      headAt_spec hc (fun a ha => (in_ring hN hk).mp (hr a ha)) hf
    have hu : ∀ {c}, fullUp (ring k s t) c r = true → UpAt k s t N c l' := fun hc =>
      fullUp_spec hc hf
    dsimp only [last] at hst
    cases hk1 : Nat.blt n 100 <;> rw [hk1] at hst <;> dsimp only at hst
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hst
      obtain ⟨h4, h5, h6⟩ := hst
      obtain ⟨l₂, h7, h8, h9⟩ := ih _ h5 (h5.trans hin) l' hl'
        (emb_spec (free := false) h6 (fun _ _ _ => rfl) hf)
      exact ⟨l₂, h7, hL.trans h8, h9.imp (fun h => ⟨by omega, h.2⟩) id⟩
    · refine ⟨l', hl', hL, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hst
      rcases hst with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ | ⟨h4, h5⟩
      · exact .inl ⟨by omega, h5.imp (.imp hd hd) (.imp hd hd)⟩
      · exact .inr (.inl ⟨hu h4, h5.imp hd hd⟩)
      · exact .inr (.inr (.inl ⟨hu h4, h5.imp hd hd⟩))
      · exact .inr (.inr (.inr ⟨Nat.eq_of_beq_eq_true h4,
          h5.imp (fun h => hu h.2) fun h => hu h.2⟩))

/-- **The list for the smallest ring**: when every case passes, the rows are linked to one row. -/
theorem gathered {T : List ℕ} {B : Lean.RArray ℕ} {n : ℕ}
    (hB : ∀ i < n, ∃ ops, passes (ring k s t) (whole k s t T B) B i ops = true) :
    ∀ i < n, ∀ l, Held k s t N l → Fits (Fin.ofNat N) (dec (B.get i)) l →
      Linked G (back k b f l) (back k b f (T.map (Fin.ofNat N))) ∧
        Held k s t N (T.map (Fin.ofNat N)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hin l hl hf
    obtain ⟨ops, hrun⟩ := hB i hin
    simp only [passes, forceRow_eq] at hrun
    obtain ⟨hr, hrun⟩ := (Bool.and_eq_true _ _).mp hrun
    refine run_spec (names_cell hN hk hc) (rows_ring h hbs hk hb hs hN hc)
      (fun n r a c l' hst hr hf hl' hL hj => ?_)
      (fun n r hbd hr => not_fits hk hs hN hc hbd hr hl) hl hrun (by simpa using insideB_spec hr) mem_cons_self hf
    dsimp only [whole] at hst
    cases hk1 : Nat.blt n 100 <;> rw [hk1] at hst <;> dsimp only at hst
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hst
      obtain ⟨h7, h8⟩ := ih _ hst.1 (hst.1.trans hin) l' hl'
        (emb_spec (free := false) hst.2 (fun _ _ _ => rfl) hf)
      exact ⟨hL.trans h7, h8⟩
    · have h1 := emb_spec (free := false) hst (fun _ _ _ => rfl) hf
      have key : ∀ (T : List ℕ) (l : List (Fin N)), Fits (Fin.ofNat N) (T.map some) l →
          l = T.map (Fin.ofNat N) := by
        intro T
        induction T with
        | nil => exact fun l h => by simpa [Fits] using h
        | cons a T ih =>
          rintro l ⟨l', rfl, h⟩
          rw [ih l' h]; rfl
      rw [key T l' h1] at hL hl'
      exact ⟨hL, hl'⟩

end

end Backbite.Layers
