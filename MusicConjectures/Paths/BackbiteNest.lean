module

public import MusicConjectures.Paths.BackbiteNear
public import Mathlib.Data.List.Cycle

/-!
# Rail cycles glued one into the other

The notes `f i s` lie on **rail cycles**: `i` names the cycle, `s` the place on it, `N` places
round. Neighbours on a cycle are joined by a **rail**, and `f i s` is joined to `f (i + 1) s` by a
**rung** (`Weave`). A row that goes once through each cycle uses the fewest rungs (`rowOf`). This file links
all these rows by backbites.

* `Tied.bite`, `Tied.rot`: one backbite, and a **loop** (a row whose two ends are neighbours) opened
  at another place.
* `nest`: the loop got by gluing the cycles `c, c + 1, …` one into the other. The list gives, for
  each cycle, how far the next smaller one is glued from the place where the cycle is open.
* `nest_tied`: all these loops are linked: a gluing place slides by one with two backbites
  (`slide`).
* `fold`: a row with the fewest rungs folds, one backbite for each cycle, into such a loop.
* `switch`: when the cycles close up after `d` of them, the first cycle passes to the other side.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Moves both ways -/

/-- Joined by moves, in both directions. -/
def Tied (G : SimpleGraph V) (l l' : List V) : Prop :=
  Linked G l l' ∧ Linked G l' l

namespace Tied

theorem refl (l : List V) : Tied G l l :=
  ⟨.refl, .refl⟩

theorem symm {l l' : List V} (h : Tied G l l') : Tied G l' l :=
  ⟨h.2, h.1⟩

theorem trans {a b c : List V} (h : Tied G a b) (h' : Tied G b c) : Tied G a c :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem rev (l : List V) : Tied G l l.reverse :=
  ⟨.reverse l, by simpa using Linked.reverse (G := G) l.reverse⟩

/-- A backbite at the first note: the stretch `A` before `y` is turned round. -/
theorem bite {x y z : V} {A : List V} (B : List V) (hx : A.head? = some x)
    (hz : A.getLast? = some z) (hxy : G.Adj x y) (hzy : G.Adj z y) :
    Tied G (A ++ y :: B) (A.reverse ++ y :: B) := by
  have key : ∀ {A : List V} {x : V}, A.head? = some x → G.Adj x y → 2 ≤ A.length →
      Linked G (A ++ y :: B) (A.reverse ++ y :: B) := fun {A x} hx hxy h2 => by
    refine .single (.inl ⟨A.length, h2, by simp, ?_, by simp⟩)
    rcases A with _ | ⟨a, A⟩
    · simp at h2
    · obtain rfl : a = x := by simpa using hx
      simpa using hxy
  rcases Nat.lt_or_ge A.length 2 with h | h
  · rcases A with _ | ⟨a, _ | ⟨b, A⟩⟩
    · exact refl _
    · exact refl _
    · simp at h
  · refine ⟨key hx hxy h, ?_⟩
    have := key (A := A.reverse) (x := z) (by simpa using hz) hzy (by simpa using h)
    rwa [reverse_reverse] at this

/-- A loop opened at another place. -/
theorem rot {l l' : List V} (h : l ~r l') (hl : Cycle.Chain G.Adj (l : Cycle V)) :
    Tied G l l' := by
  have one : ∀ {l : List V}, Cycle.Chain G.Adj (l : Cycle V) → Tied G l (l.rotate 1) := by
    rintro (_ | ⟨a, _ | ⟨b, t⟩⟩) h
    · exact refl _
    · rw [rotate_singleton]; exact refl _
    · rw [Cycle.chain_coe_cons, cons_append, isChain_cons_cons] at h
      obtain ⟨z, hz⟩ : ∃ z, (b :: t).getLast? = some z :=
        ⟨_, getLast?_eq_getLast_of_ne_nil (by simp)⟩
      have h1 : G.Adj z a :=
        ((isChain_append (l₁ := b :: t) (l₂ := [a])).mp h.2).2.2 z hz a rfl
      have := bite (G := G) (A := (b :: t).reverse) (y := a) (x := z) (z := b) []
        (by rw [head?_reverse]; exact hz) (by simp) h1 h.1.symm
      rw [reverse_reverse] at this
      refine (rev _).trans ?_
      simpa using this
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rw [rotate_zero]; exact refl _
  | succ n ih =>
    refine ih.trans ?_
    rw [← rotate_rotate]
    refine one ?_
    have : ((l.rotate n : List V) : Cycle V) = l := Cycle.coe_eq_coe.mpr (IsRotated.forall l n)
    rwa [this]

end Tied

/-! ### Paths with given ends -/

/-- `l` is a path of `G` from `a` to `b`. -/
def Goes (G : SimpleGraph V) (a : V) (l : List V) (b : V) : Prop :=
  l.IsChain G.Adj ∧ l.head? = some a ∧ l.getLast? = some b

namespace Goes

theorem append {a b c d : V} {l l' : List V} (h : Goes G a l b) (h' : Goes G c l' d)
    (hbc : G.Adj b c) : Goes G a (l ++ l') d := by
  refine ⟨isChain_append.mpr ⟨h.1, h'.1, fun x hx y hy => ?_⟩, ?_, ?_⟩
  · rw [h.2.2] at hx; rw [h'.2.1] at hy
    cases hx; cases hy; exact hbc
  · rw [head?_append, h.2.1]; rfl
  · rw [getLast?_append, h'.2.2]; rfl

theorem reverse {a b : V} {l : List V} (h : Goes G a l b) : Goes G b l.reverse a :=
  ⟨isChain_reverse.mpr (h.1.imp fun _ _ hab => hab.symm), by simpa using h.2.2,
    by simpa using h.2.1⟩

theorem single (a : V) : Goes G a [a] a :=
  ⟨by simp, rfl, rfl⟩

/-- A path with a way back is a loop. -/
theorem loop {a b : V} {l C : List V} (h : Goes G a l b)
    (hC : (b :: (C ++ [a])).IsChain G.Adj) : Cycle.Chain G.Adj ((l ++ C : List V) : Cycle V) := by
  rcases l with _ | ⟨x, l⟩
  · simp [Goes] at h
  obtain rfl : x = a := by simpa using h.2.1
  rw [cons_append, Cycle.chain_coe_cons, append_assoc, ← cons_append]
  refine isChain_append.mpr ⟨h.1, hC.tail, fun u hu w hw => ?_⟩
  rw [h.2.2] at hu; cases hu
  rcases hCx : C ++ [x] with _ | ⟨c, C'⟩
  · simp at hCx
  · rw [hCx] at hw hC; cases hw
    exact (isChain_cons_cons.mp hC).1

theorem loop' {a b : V} {l : List V} (h : Goes G a l b) (hba : G.Adj b a) :
    Cycle.Chain G.Adj (l : Cycle V) := by
  simpa using h.loop (C := []) (by simpa using hba)

/-- Two loops are joined: a path `P` hangs on the loop `U ++ V` between `V` and `U`; it is turned
round, and the loop opened where it was. -/
theorem swap {p p' u u' v v' : V} {P U W : List V} (hP : Goes G p P p') (hU : Goes G u U u')
    (hW : Goes G v W v') (h1 : G.Adj p u) (h2 : G.Adj v' u) (h3 : G.Adj u' v) (h4 : G.Adj p' v) :
    Tied G (P ++ (W ++ U)) (P.reverse ++ (U ++ W)) := by
  obtain ⟨U', rfl⟩ : ∃ U', U = u :: U' := by
    rcases U with _ | ⟨x, U⟩
    · simp [Goes] at hU
    · exact ⟨U, by simpa using hU.2.1⟩
  obtain ⟨W', rfl⟩ : ∃ W', W = v :: W' := by
    rcases W with _ | ⟨x, W⟩
    · simp [Goes] at hW
    · exact ⟨W, by simpa using hW.2.1⟩
  have a1 := Tied.bite (G := G) (A := P ++ v :: W') U' (x := p) (z := v')
    (by rw [head?_append, hP.2.1]; rfl) (by rw [getLast?_append, hW.2.2]; rfl) h1 h2
  have a2 := Tied.bite (G := G) (A := (u :: U').reverse ++ P) W' (x := u') (z := p')
    (by rw [head?_append, hU.reverse.2.1]; rfl) (by rw [getLast?_append, hP.2.2]; rfl) h3 h4
  have e1 : P ++ (v :: W' ++ u :: U') = P ++ v :: W' ++ u :: U' := by simp
  have e2 : ((P ++ v :: W').reverse ++ u :: U').reverse = (u :: U').reverse ++ P ++ v :: W' := by
    simp
  have e3 : ((u :: U').reverse ++ P).reverse ++ v :: W' = P.reverse ++ (u :: U' ++ v :: W') := by
    simp
  rw [e1, ← e3]
  refine (a1.trans (.rev _)).trans ?_
  rw [e2]
  exact a2

end Goes

/-! ### The rail cycles -/

/-- Rail cycles of `N` places: the rails are edges of `G`. -/
structure Weave (N : ℕ) (G : SimpleGraph V) (f : ℤ → ℤ → V) : Prop where
  three : 3 ≤ N
  rail (i s : ℤ) : G.Adj (f i s) (f i (s + 1))
  turn (i s : ℤ) : f i (s + N) = f i s

/-- `n` notes of the cycle `i`, going up from the place `a`. -/
def up (f : ℤ → ℤ → V) (i a : ℤ) (n : ℕ) : List V :=
  (range n).map fun j : ℕ => f i (a + j)

section up

variable (f : ℤ → ℤ → V)

theorem up_add (i a : ℤ) (m n : ℕ) : up f i a (m + n) = up f i a m ++ up f i (a + m) n := by
  simp only [up, range_add, map_append, List.map_map]
  congr 1
  refine map_congr_left fun j _ => ?_
  simp [add_assoc]

theorem up_one (i a : ℤ) : up f i a 1 = [f i a] := by
  simp [up]

theorem up_cons (i a : ℤ) (n : ℕ) : up f i a (n + 1) = f i a :: up f i (a + 1) n := by
  rw [Nat.add_comm, up_add, up_one]; simp

theorem up_concat (i a : ℤ) (n : ℕ) : up f i a (n + 1) = up f i a n ++ [f i (a + n)] := by
  rw [up_add, up_one]

theorem length_up (i a : ℤ) (n : ℕ) : (up f i a n).length = n := by
  simp [up]

end up

/-- The loop of the cycles `c, …, c + ps.length`, opened on the last one between the places `s` and
`s + 1`: it goes from `s + 1` up, and `p` places further it goes round the smaller loop. -/
def nest (f : ℤ → ℤ → V) (N : ℕ) (c : ℤ) : List ℕ → ℤ → List V
  | [], s => up f c (s + 1) N
  | p :: ps, s => up f (c + ps.length + 1) (s + 1) p ++
      ((nest f N c ps (s + p)).reverse ++ up f (c + ps.length + 1) (s + p + 1) (N - p))

/-- Once round the cycle `i` from the place `b`, up or down. -/
def run (f : ℤ → ℤ → V) (N : ℕ) (i b : ℤ) : Bool → List V
  | true => up f i b N
  | false => (up f i (b + 1) N).reverse

/-- Where that run ends. -/
def exit (b : ℤ) : Bool → ℤ
  | true => b - 1
  | false => b + 1

/-- Runs round the cycles `i`, `i + 1`, …, each starting beside the end of the one before. -/
def rowOf (f : ℤ → ℤ → V) (N : ℕ) : ℤ → ℤ → List Bool → List V
  | _, _, [] => []
  | i, b, e :: es => run f N i b e ++ rowOf f N (i + 1) (exit b e) es

/-- A loop on the cycles `c, …`, as a row that ends at the place `b` of the last cycle. -/
def Piece (f : ℤ → ℤ → V) (N : ℕ) (c : ℤ) (ps : List ℕ) (b : ℤ) (Q : List V) : Prop :=
  Q = nest f N c ps b ∨ Q = (nest f N c ps (b - 1)).reverse

theorem cast_len (c : ℤ) (n : ℕ) : c + ((n + 1 : ℕ) : ℤ) = c + n + 1 := by
  push_cast; ring

/-- The gluing places are not the places where the cycles are open. -/
def Good (N : ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, 0 < p ∧ p < N

theorem good_nil (N : ℕ) : Good N [] := by
  simp [Good]

theorem good_cons {N p : ℕ} {ps : List ℕ} : Good N (p :: ps) ↔ (0 < p ∧ p < N) ∧ Good N ps := by
  simp [Good]

theorem good_ones {N : ℕ} (hN : 3 ≤ N) (n : ℕ) : Good N (replicate n 1) := fun p hp => by
  rw [(mem_replicate.mp hp).2]; omega

namespace Weave

variable {N : ℕ} {f : ℤ → ℤ → V} (w : Weave N G f)
include w

theorem turn_mul (i s k : ℤ) : f i (s + k * N) = f i s := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih, ← w.turn i (s + k * N)]; congr 1; ring
  | pred k ih => rw [← ih, ← w.turn i (s + (-k - 1) * N)]; congr 1; ring

theorem up_turn (i a k : ℤ) (n : ℕ) : up f i (a + k * N) n = up f i a n := by
  refine map_congr_left fun j _ => ?_
  rw [← w.turn_mul i (a + j) k]; congr 1; ring

theorem goes_up (i a : ℤ) {n : ℕ} (hn : 0 < n) : Goes G (f i a) (up f i a n) (f i (a + n - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n with
  | zero => simpa [up_one] using Goes.single _
  | succ n ih =>
    rw [up_concat]
    have := w.rail i (a + (n + 1 : ℕ) - 1)
    convert (ih (by omega)).append (.single _) this using 1
    · congr 2; congr 1; push_cast; ring
    · congr 1; push_cast; ring

theorem nest_turn (c : ℤ) (ps : List ℕ) (s k : ℤ) :
    nest f N c ps (s + k * N) = nest f N c ps s := by
  induction ps generalizing s with
  | nil => rw [nest, nest, ← w.up_turn c (s + 1) k]; congr 1; ring
  | cons p ps ih =>
    rw [nest, nest, ← ih (s + p), ← w.up_turn _ (s + 1) k, ← w.up_turn _ (s + p + 1) k]
    congr 2
    · ring
    · congr 2; ring
    · congr 1; ring

/-- A cycle opened at a place, for the next place. -/
theorem next_nil (c s : ℤ) : ∃ R, nest f N c [] s = f c (s + 1) :: R ∧
    nest f N c [] (s + 1) = R ++ [f c (s + 1)] := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := w.three; omega⟩
  refine ⟨up f c (s + 1 + 1) n, ?_, ?_⟩
  · rw [nest, hn, up_cons]
  · rw [nest]
    conv_lhs => rw [hn, up_concat]
    rw [← w.turn c (s + 1), hn]; congr 3; push_cast; ring

theorem next_cons (c s : ℤ) {q : ℕ} (hq : q + 1 < N) (r : List ℕ) :
    ∃ R, nest f N c ((q + 1) :: r) s = f (c + r.length + 1) (s + 1) :: R ∧
      nest f N c (q :: r) (s + 1) = R ++ [f (c + r.length + 1) (s + 1)] := by
  obtain ⟨n, hn⟩ : ∃ n, N - q = n + 1 := ⟨N - q - 1, by omega⟩
  refine ⟨up f (c + r.length + 1) (s + 1 + 1) q ++ ((nest f N c r (s + (q + 1 : ℕ))).reverse ++
    up f (c + r.length + 1) (s + (q + 1 : ℕ) + 1) n), ?_, ?_⟩
  · rw [nest, up_cons, show N - (q + 1) = n by omega]; rfl
  · rw [nest, hn, up_concat, ← w.turn _ (s + 1)]
    simp only [append_assoc]
    have e : s + 1 + (q : ℤ) = s + (q + 1 : ℕ) := by push_cast; ring
    rw [e]
    congr 5
    have : (N : ℤ) = q + n + 1 := by omega
    rw [this]; push_cast; ring

section rung

variable (hr : ∀ i s, G.Adj (f i s) (f (i + 1) s))
include hr

theorem goes_nest (c : ℤ) {ps : List ℕ} (h : Good N ps) (s : ℤ) :
    Goes G (f (c + ps.length) (s + 1)) (nest f N c ps s) (f (c + ps.length) s) := by
  have h3 := w.three
  induction ps generalizing s with
  | nil =>
    have := w.goes_up c (s + 1) (n := N) (by omega)
    rw [show s + 1 + (N : ℤ) - 1 = s + N by ring, w.turn] at this
    simpa [nest] using this
  | cons p ps ih =>
    obtain ⟨⟨h0, hp⟩, h⟩ := good_cons.mp h
    have a1 := w.goes_up (c + ps.length + 1) (s + 1) h0
    have a2 := (ih h (s + p)).reverse
    have a3 := w.goes_up (c + ps.length + 1) (s + p + 1) (n := N - p) (by omega)
    have := a1.append (a2.append a3 (hr _ _)) (by
      rw [show s + 1 + (p : ℤ) - 1 = s + p by ring]; exact (hr _ _).symm)
    rw [show s + p + 1 + ((N - p : ℕ) : ℤ) - 1 = s + N by rw [Nat.cast_sub hp.le]; ring,
      w.turn] at this
    simpa [nest, add_assoc] using this

/-- What lies outside the smaller loop, read backwards, leads from its last note to its first. -/
theorem outside (c s : ℤ) {p : ℕ} {r : List ℕ} (h0 : 0 < p) (hp : p < N) {C : List V}
    (hC : (f (c + r.length + 1) s :: (C ++ [f (c + r.length + 1) (s + 1)])).IsChain G.Adj) :
    (f (c + r.length) (s + p) :: ((up f (c + r.length + 1) (s + p + 1) (N - p) ++ C ++
      up f (c + r.length + 1) (s + 1) p).reverse ++ [f (c + r.length) (s + p + 1)])).IsChain
        G.Adj := by
  have a1 := w.goes_up (c + r.length + 1) (s + 1) h0
  have a3 := w.goes_up (c + r.length + 1) (s + p + 1) (n := N - p) (by omega)
  rw [show s + p + 1 + ((N - p : ℕ) : ℤ) - 1 = s + N by rw [Nat.cast_sub hp.le]; ring,
    w.turn] at a3
  rw [show s + 1 + (p : ℤ) - 1 = s + p by ring] at a1
  have a4 : Goes G (f (c + r.length + 1) (s + p + 1))
      (up f (c + r.length + 1) (s + p + 1) (N - p) ++
      C ++ up f (c + r.length + 1) (s + 1) p) (f (c + r.length + 1) (s + p)) := by
    rcases eq_or_ne C [] with rfl | hne
    · rw [append_nil]; exact a3.append a1 (w.rail _ _)
    · obtain ⟨x, hx⟩ := exists_head hne
      obtain ⟨y, hy⟩ := exists_last hne
      rw [isChain_cons] at hC
      have h1 := isChain_append.mp hC.2
      refine (a3.append ⟨h1.1, hx, hy⟩ (hC.1 x ?_)).append a1 (h1.2.2 y hy _ rfl)
      rw [head?_append, hx]; rfl
  have := ((Goes.single (G := G) _).append a4.reverse (hr _ (s + p))).append (.single _)
    (hr _ (s + p + 1)).symm
  simpa using this.1

/-- The loop, seen from the smaller loop inside. -/
theorem inside (c s : ℤ) {p : ℕ} {r : List ℕ} (h : Good N (p :: r)) {C : List V}
    (hC : (f (c + r.length + 1) s :: (C ++ [f (c + r.length + 1) (s + 1)])).IsChain G.Adj) :
    Tied G (nest f N c (p :: r) s ++ C) (nest f N c r (s + p) ++
      (up f (c + r.length + 1) (s + p + 1) (N - p) ++ C ++
        up f (c + r.length + 1) (s + 1) p).reverse) := by
  obtain ⟨⟨h0, hp⟩, h'⟩ := good_cons.mp h
  have l1 : Cycle.Chain G.Adj ((nest f N c (p :: r) s ++ C : List V) : Cycle V) :=
    (w.goes_nest hr c h s).loop (by rw [length_cons, cast_len]; exact hC)
  have l2 := (w.goes_nest hr c h' (s + p)).loop (w.outside hr c s h0 hp hC)
  refine (Tied.rot (l' := (nest f N c r (s + p)).reverse ++
    (up f (c + r.length + 1) (s + p + 1) (N - p) ++ C ++ up f (c + r.length + 1) (s + 1) p))
    ?_ l1).trans (((Tied.rot isRotated_append l2).trans (.rev _)).symm.trans (.refl _)
      |> fun h => by simpa using h)
  rw [nest, append_assoc]
  refine isRotated_append.trans ?_
  simp only [append_assoc]
  exact .refl _

/-- **A gluing place slides by one**, with two backbites. -/
theorem slide (c s : ℤ) {p : ℕ} {r r' : List ℕ} (h0 : 0 < p) (hp : p + 1 < N) (h : Good N r)
    (h' : Good N r') (hlen : r'.length = r.length)
    (hR : ∃ R, nest f N c r (s + p) = f (c + r.length) (s + p + 1) :: R ∧
      nest f N c r' (s + p + 1) = R ++ [f (c + r.length) (s + p + 1)]) {C : List V}
    (hC : (f (c + r.length + 1) s :: (C ++ [f (c + r.length + 1) (s + 1)])).IsChain G.Adj) :
    Tied G (nest f N c (p :: r) s ++ C) (nest f N c ((p + 1) :: r') s ++ C) := by
  obtain ⟨R, e1, e2⟩ := hR
  have g1 := w.goes_nest hr c h (s + p)
  have g2 := w.goes_nest hr c h' (s + p + 1)
  rw [hlen] at g2
  rw [e1] at g1
  rw [e2] at g2
  obtain ⟨n, hn⟩ : ∃ n, N - p = n + 1 + 1 := ⟨N - p - 2, by omega⟩
  have hR0 : R ≠ [] := by
    rintro rfl
    have := w.rail (c + r.length) (s + p + 1)
    have e : f (c + r.length) (s + p + 1) = f (c + r.length) (s + p + 1 + 1) := by
      simpa using g2.2.1
    rw [← e] at this
    exact G.irrefl this
  have hh : R.head? = some (f (c + r.length) (s + p + 1 + 1)) := by
    have := g2.2.1
    rwa [head?_append, Option.or_of_isSome (by simpa using hR0)] at this
  have hz : R.getLast? = some (f (c + r.length) (s + p)) := by
    have := g1.2.2
    rcases R with _ | ⟨x, R⟩
    · exact absurd rfl hR0
    · simpa using this
  set t := c + r.length + 1 with ht
  set X := up f t (s + 1) p with hX
  set Z := up f t (s + p + 1 + 1 + 1) n with hZ
  have b1 := Tied.bite (G := G) (A := R.reverse) (y := f (c + r.length) (s + p + 1))
    (f t (s + p + 1) :: f t (s + p + 1 + 1) :: (Z ++ C ++ X)) (by simpa using hz)
    (by simpa using hh) (w.rail _ _) (w.rail _ _).symm
  have b2 := Tied.bite (G := G) (A := R ++ [f (c + r.length) (s + p + 1), f t (s + p + 1)])
    (y := f t (s + p + 1 + 1)) (Z ++ C ++ X)
    (by rw [head?_append, hh]; rfl) (by rw [getLast?_append]; rfl) (hr _ _) (w.rail _ _)
  have s1 : nest f N c (p :: r) s ++ C = X ++ (R.reverse ++ f (c + r.length) (s + p + 1) ::
      f t (s + p + 1) :: f t (s + p + 1 + 1) :: (Z ++ C)) := by
    rw [nest, e1, hn, up_cons, up_cons]; simp [ht, hX, hZ]
  have s2 : nest f N c ((p + 1) :: r') s ++ C = X ++ (f t (s + p + 1) ::
      f (c + r.length) (s + p + 1) :: (R.reverse ++ f t (s + p + 1 + 1) :: (Z ++ C))) := by
    have hz : s + ((p + 1 : ℕ) : ℤ) = s + p + 1 := by push_cast; ring
    rw [nest, hlen, hz, e2, show N - (p + 1) = n + 1 by omega, up_concat f _ (s + 1) p,
      up_cons f _ (s + p + 1 + 1) n, show s + 1 + (p : ℤ) = s + p + 1 by ring]
    simp [ht, hX, hZ]
  have hg : Good N (p :: r) := good_cons.mpr ⟨⟨h0, by omega⟩, h⟩
  have hg' : Good N ((p + 1) :: r') := good_cons.mpr ⟨⟨by omega, hp⟩, h'⟩
  have l1 : Cycle.Chain G.Adj ((nest f N c (p :: r) s ++ C : List V) : Cycle V) :=
    (w.goes_nest hr c hg s).loop (by rw [length_cons, cast_len]; exact hC)
  have l2 : Cycle.Chain G.Adj ((nest f N c ((p + 1) :: r') s ++ C : List V) : Cycle V) :=
    (w.goes_nest hr c hg' s).loop (by rw [length_cons, cast_len, hlen]; exact hC)
  rw [s1] at l1 ⊢
  rw [s2] at l2 ⊢
  refine ((Tied.rot isRotated_append l1).trans ?_).trans (Tied.rot isRotated_append l2).symm
  have e : R.reverse.reverse ++ f (c + r.length) (s + p + 1) :: f t (s + p + 1) ::
      f t (s + p + 1 + 1) :: (Z ++ C ++ X) = R ++ [f (c + r.length) (s + p + 1), f t (s + p + 1)] ++
        f t (s + p + 1 + 1) :: (Z ++ C ++ X) := by simp
  rw [e] at b1
  simpa using b1.trans b2

/-- **All the loops on the same cycles, open at the same place, are linked**, whatever the rest `C`
of the row. -/
theorem nest_tied (c : ℤ) (n : ℕ) : ∀ {ps qs : List ℕ}, ps.length = n → qs.length = n →
    Good N ps → Good N qs → ∀ (s : ℤ) {C : List V},
      (f (c + n) s :: (C ++ [f (c + n) (s + 1)])).IsChain G.Adj →
        Tied G (nest f N c ps s ++ C) (nest f N c qs s ++ C) := by
  have h3 := w.three
  induction n with
  | zero =>
    intro ps qs h1 h2 _ _ s C _
    rw [length_eq_zero_iff.mp h1, length_eq_zero_iff.mp h2]
    exact .refl _
  | succ n ih =>
    intro ps qs h1 h2 gp gq s C hC
    rw [show c + ((n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring] at hC
    -- the loops inside may be changed
    have inner : ∀ {p : ℕ} {r r' : List ℕ}, 0 < p → p < N → r.length = n → r'.length = n →
        Good N r → Good N r' →
          Tied G (nest f N c (p :: r) s ++ C) (nest f N c (p :: r') s ++ C) := by
      intro p r r' h0 hp hl hl' hg hg'
      have a1 := w.inside hr c s (good_cons.mpr ⟨⟨h0, hp⟩, hg⟩) (by rw [hl]; exact hC)
      have a2 := w.inside hr c s (good_cons.mpr ⟨⟨h0, hp⟩, hg'⟩) (by rw [hl']; exact hC)
      have a3 := w.outside hr c s (r := r) h0 hp (by rw [hl]; exact hC)
      rw [hl] at a1 a3
      rw [hl'] at a2
      exact (a1.trans (ih hl hl' hg hg' _ a3)).trans a2.symm
    have step : ∀ p, 0 < p → p + 1 < N → Tied G (nest f N c (p :: replicate n 1) s ++ C)
        (nest f N c ((p + 1) :: replicate n 1) s ++ C) := by
      intro p h0 hp
      rcases n with _ | n
      · exact w.slide hr c s h0 hp (good_nil N) (good_nil N) rfl
          (by simpa using w.next_nil c (s + p)) (by simpa using hC)
      · have g1 := good_ones h3 n
        have g2 : Good N (2 :: replicate n 1) := good_cons.mpr ⟨by omega, g1⟩
        have g3 : Good N (1 :: replicate n 1) := good_cons.mpr ⟨by omega, g1⟩
        refine (inner (r' := 2 :: replicate n 1) h0 (by omega) (by simp) (by simp)
          (good_ones h3 _) g2).trans ?_
        rw [replicate_succ]
        refine w.slide hr c s h0 hp g2 g3 (by simp) ?_ (by simpa using hC)
        have := w.next_cons c (s + p) (q := 1) (by omega) (replicate n 1)
        simpa [add_assoc] using this
    have all : ∀ p, 0 < p → p < N → Tied G (nest f N c (1 :: replicate n 1) s ++ C)
        (nest f N c (p :: replicate n 1) s ++ C) := by
      intro p h0
      induction p, h0 using Nat.le_induction with
      | base => intro _; exact .refl _
      | succ p h0 ihp => intro hp; exact (ihp (by omega)).trans (step p h0 hp)
    have one : ∀ {ps : List ℕ}, ps.length = n + 1 → Good N ps →
        Tied G (nest f N c (1 :: replicate n 1) s ++ C) (nest f N c ps s ++ C) := by
      rintro (_ | ⟨p, r⟩) hl hg
      · simp at hl
      obtain ⟨⟨h0, hp⟩, hg⟩ := good_cons.mp hg
      exact (all p h0 hp).trans (inner h0 hp (by simp) (by simpa using hl) (good_ones h3 n) hg)
    exact (one h1 gp).symm.trans (one h2 gq)

/-- **All the loops on the same cycles are linked.** -/
theorem nest_all (c : ℤ) {ps qs : List ℕ} (h : qs.length = ps.length) (gp : Good N ps)
    (gq : Good N qs) (s s' : ℤ) : Tied G (nest f N c ps s) (nest f N c qs s') := by
  have h3 := w.three
  have same : ∀ {ps qs : List ℕ}, qs.length = ps.length → Good N ps → Good N qs → ∀ s,
      Tied G (nest f N c ps s) (nest f N c qs s) := fun {ps qs} h gp gq s => by
    simpa using w.nest_tied hr c ps.length rfl h gp gq s (C := []) (by simpa using w.rail _ _)
  have step : ∀ s, Tied G (nest f N c ps s) (nest f N c ps (s + 1)) := by
    intro s
    rcases hps : ps with _ | ⟨p, r⟩
    · obtain ⟨R, e1, e2⟩ := w.next_nil c s
      have l := (w.goes_nest hr c (good_nil N) s).loop' (w.rail _ _)
      rw [e1] at l ⊢
      rw [e2]
      exact Tied.rot (isRotated_append (l := [_])) l
    · subst hps
      have hg := (good_cons.mp gp).2
      have g2 : Good N (2 :: r) := good_cons.mpr ⟨by omega, hg⟩
      have g1 : Good N (1 :: r) := good_cons.mpr ⟨by omega, hg⟩
      obtain ⟨R, e1, e2⟩ := w.next_cons c s (q := 1) (by omega) r
      have l := (w.goes_nest hr c g2 s).loop' (w.rail _ _)
      refine ((same (by simp) gp g2 s).trans ?_).trans (same (by simp) g1 gp (s + 1))
      rw [show (2 : ℕ) = 1 + 1 from rfl, e1] at l ⊢
      rw [e2]
      exact Tied.rot (isRotated_append (l := [_])) l
  have all : ∀ k : ℤ, Tied G (nest f N c ps s) (nest f N c ps (s + k)) := by
    intro k
    induction k with
    | zero => rw [add_zero]; exact .refl _
    | succ k ih => rw [← add_assoc]; exact ih.trans (step _)
    | pred k ih =>
      refine ih.trans (.symm ?_)
      have := step (s + (-k - 1))
      rwa [show s + (-(k : ℤ) - 1) + 1 = s + -k by ring] at this
  have := all (s' - s)
  rw [add_sub_cancel] at this
  exact this.trans (same h gp gq s')

/-! ### Folding -/

omit w hr in
theorem run_piece (c b : ℤ) (e : Bool) : Piece f N c [] (exit b e) (run f N c b e) := by
  cases e
  · right; simp [run, exit, nest]
  · left; simp [run, exit, nest]

/-- **One backbite glues a loop to the run on the next cycle.** -/
theorem fold_step (c b : ℤ) {ps : List ℕ} (h : Good N ps) {Q : List V} (hQ : Piece f N c ps b Q)
    (e : Bool) (S : List V) : ∃ p Q', (0 < p ∧ p < N) ∧ Piece f N c (p :: ps) (exit b e) Q' ∧
      Tied G (Q ++ (run f N (c + ps.length + 1) b e ++ S)) (Q' ++ S) := by
  have h3 := w.three
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set t := c + ps.length + 1 with ht
  have g1 := w.goes_nest hr c h b
  have g2 := (w.goes_nest hr c h (b - 1)).reverse
  rw [sub_add_cancel] at g2
  have hN : (N : ℤ) = n + 1 := by omega
  cases e
  · have g3 := (w.goes_up t (b + 1) (n := N) (by omega)).reverse
    rw [show b + 1 + (N : ℤ) - 1 = b + N by ring, w.turn] at g3
    rcases hQ with rfl | rfl
    · -- up to `b`, then down from `b`
      refine ⟨n, _, by omega, .inl rfl, ?_⟩
      have e1 : run f N t b false = (up f t (b + 1 + 1) n).reverse ++ [f t (b + 1)] := by
        rw [run, hn, up_cons, reverse_cons]
      have g4 := (w.goes_up t (b + 1 + 1) (n := n) (by omega)).reverse
      rw [show b + 1 + 1 + (n : ℤ) - 1 = b + N by rw [hN]; ring, w.turn] at g4
      have := Tied.bite (G := G) (A := nest f N c ps b ++ (up f t (b + 1 + 1) n).reverse)
        (y := f t (b + 1)) S (by rw [head?_append, g1.2.1]; rfl)
        (by rw [getLast?_append, g4.2.2]; rfl) (hr _ _) (w.rail _ _).symm
      have e2 : nest f N c (n :: ps) (exit b false) = up f t (b + 1 + 1) n ++
          ((nest f N c ps b).reverse ++ [f t (b + 1)]) := by
        rw [nest, exit, show b + 1 + (n : ℤ) = b + 1 * N by rw [hN]; ring, w.nest_turn,
          show N - n = 1 by omega, up_one, show b + 1 * (N : ℤ) + 1 = b + 1 + N by ring, w.turn]
      rw [e1, e2]
      simpa using this
    · -- down to `b`, then down from `b`
      refine ⟨n, _, by omega, .inr rfl, ?_⟩
      have e1 : run f N t b false = f t b :: (up f t (b + 1) n).reverse := by
        rw [run, hn, up_concat, reverse_append, show b + 1 + (n : ℤ) = b + N by rw [hN]; ring,
          w.turn]; rfl
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e3 : (up f t (b + 1) n).reverse = f t (b - 1) :: (up f t (b + 1) m).reverse := by
        rw [hm, up_concat, reverse_append,
          show b + 1 + (m : ℤ) = b - 1 + N by rw [hN, hm]; push_cast; ring, w.turn]; rfl
      have := Tied.bite (G := G) (A := (nest f N c ps (b - 1)).reverse ++ [f t b])
        (y := f t (b - 1)) ((up f t (b + 1) m).reverse ++ S) (by rw [head?_append, g2.2.1]; rfl)
        (by rw [getLast?_append]; rfl) (hr _ _) (by
          have := w.rail t (b - 1); rw [sub_add_cancel] at this; exact this.symm)
      have e2 : (nest f N c (n :: ps) (exit b false - 1)).reverse = f t b ::
          (nest f N c ps (b - 1) ++ (up f t (b + 1) n).reverse) := by
        rw [nest, exit, add_sub_cancel_right, show b + (n : ℤ) = b - 1 + 1 * N by rw [hN]; ring,
          w.nest_turn, show N - n = 1 by omega, up_one,
          show b - 1 + 1 * (N : ℤ) + 1 = b + N by ring, w.turn]
        simp [ht]
      rw [e1, e2, e3]
      simpa using this
  · rcases hQ with rfl | rfl
    · -- up to `b`, then up from `b`
      refine ⟨1, _, by omega, .inl rfl, ?_⟩
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : run f N t b true = f t b :: f t (b + 1) :: up f t (b + 1 + 1) m := by
        rw [run, hn, hm, up_cons, up_cons]
      have := Tied.bite (G := G) (A := nest f N c ps b ++ [f t b]) (y := f t (b + 1))
        (up f t (b + 1 + 1) m ++ S) (by rw [head?_append, g1.2.1]; rfl)
        (by rw [getLast?_append]; rfl) (hr _ _) (w.rail _ _)
      have e2 : nest f N c (1 :: ps) (exit b true) = f t b :: ((nest f N c ps b).reverse ++
          f t (b + 1) :: up f t (b + 1 + 1) m) := by
        rw [nest, exit, Nat.cast_one, sub_add_cancel, up_one, show N - 1 = m + 1 by omega, up_cons]
        rfl
      rw [e1, e2]
      simpa using this
    · -- down to `b`, then up from `b`
      refine ⟨1, _, by omega, .inr rfl, ?_⟩
      have e1 : run f N t b true = up f t b n ++ [f t (b - 1)] := by
        rw [run, hn, up_concat, show b + (n : ℤ) = b - 1 + N by rw [hN]; ring, w.turn]
      have g4 := w.goes_up t b (n := n) (by omega)
      have := Tied.bite (G := G) (A := (nest f N c ps (b - 1)).reverse ++ up f t b n)
        (y := f t (b - 1)) S (by rw [head?_append, g2.2.1]; rfl)
        (by rw [getLast?_append, g4.2.2]; rfl) (hr _ _) (by
          have := w.rail t (b + n - 1)
          rwa [show b + (n : ℤ) - 1 + 1 = b - 1 + N by rw [hN]; ring, w.turn] at this)
      have e2 : (nest f N c (1 :: ps) (exit b true - 1)).reverse = (up f t b n).reverse ++
          (nest f N c ps (b - 1) ++ [f t (b - 1)]) := by
        rw [nest, exit, Nat.cast_one, sub_add_cancel, sub_add_cancel, up_one,
          show N - 1 = n by omega]
        simp [ht]
      rw [e1, e2]
      simpa using this

theorem fold_aux (c : ℤ) : ∀ (es : List Bool) (b : ℤ) {ps : List ℕ}, Good N ps → ∀ {Q : List V},
    Piece f N c ps b Q → ∃ qs b' Q', Good N qs ∧ qs.length = ps.length + es.length ∧
      Piece f N c qs b' Q' ∧ Tied G (Q ++ rowOf f N (c + ps.length + 1) b es) Q'
  | [], b, ps, h, Q, hQ => ⟨ps, b, Q, h, rfl, hQ, by simpa [rowOf] using .refl Q⟩
  | e :: es, b, ps, h, Q, hQ => by
    obtain ⟨p, Q₁, hp, hQ₁, h1⟩ := w.fold_step hr c b h hQ e
      (rowOf f N (c + ps.length + 1 + 1) (exit b e) es)
    obtain ⟨qs, b', Q', a1, a2, a3, a4⟩ := fold_aux c es (exit b e) (good_cons.mpr ⟨hp, h⟩) hQ₁
    refine ⟨qs, b', Q', a1, by rw [a2, length_cons, length_cons]; omega, a3, ?_⟩
    rw [length_cons, cast_len] at a4
    exact h1.trans a4

/-- **A row with one run on each cycle folds into a loop.** -/
theorem fold (c b : ℤ) (e : Bool) (es : List Bool) {ps : List ℕ} (h : Good N ps)
    (hl : ps.length = es.length) (s : ℤ) :
    Tied G (rowOf f N c b (e :: es)) (nest f N c ps s) := by
  obtain ⟨qs, b', Q', a1, a2, a3, a4⟩ := w.fold_aux hr c es (exit b e) (good_nil N)
    (run_piece c b e)
  have hq : ps.length = qs.length := by rw [a2, hl]; simp
  rw [rowOf]
  refine (by simpa using a4 : Tied G _ Q').trans ?_
  rcases a3 with rfl | rfl
  · exact w.nest_all hr c hq a1 h _ _
  · exact (Tied.rev _).symm.trans (w.nest_all hr c hq a1 h _ _)

/-! ### Changing the pair of cycles left open -/

/-- The loop on `c, c + 1, …` is the loop on `c + 1, …` with the cycle `c` hung on it. -/
theorem hang (c : ℤ) (p : ℕ) (h0 : 0 < p) (hp : p < N) : ∀ {ps : List ℕ}, Good N ps → ∀ s : ℤ,
    ∃ U W u v, nest f N (c + 1) ps s = U ++ W ∧
      Goes G (f (c + 1 + ps.length) (s + 1)) U (f (c + 1) (if Even ps.length then u else v)) ∧
      Goes G (f (c + 1) (if Even ps.length then v else u)) W (f (c + 1 + ps.length) s) ∧
      u = s + ps.sum + p ∧ v = u + 1 ∧
      nest f N c (ps ++ [p]) s = U ++ ((if Even ps.length then (up f c (u + 1) N).reverse
        else up f c (u + 1) N) ++ W)
  | [], _, s => by
    have a1 := w.goes_up (c + 1) (s + 1) h0
    have a2 := w.goes_up (c + 1) (s + p + 1) (n := N - p) (by omega)
    rw [show s + p + 1 + ((N - p : ℕ) : ℤ) - 1 = s + N by rw [Nat.cast_sub hp.le]; ring,
      w.turn] at a2
    rw [show s + 1 + (p : ℤ) - 1 = s + p by ring] at a1
    refine ⟨_, _, s + p, s + p + 1, ?_, by simpa using a1, by simpa using a2, by simp, rfl, ?_⟩
    · rw [nest]
      conv_lhs => rw [show N = p + (N - p) by omega]
      rw [up_add, show s + 1 + (p : ℤ) = s + p + 1 by ring]
    · simp [nest]
  | q :: ps, h, s => by
    obtain ⟨⟨h1, hq⟩, h⟩ := good_cons.mp h
    obtain ⟨U, W, u, v, e1, gU, gW, hu, hv, e2⟩ := hang c p h0 hp h (s + q)
    have a1 := w.goes_up (c + 1 + ps.length + 1) (s + 1) h1
    have a2 := w.goes_up (c + 1 + ps.length + 1) (s + q + 1) (n := N - q) (by omega)
    rw [show s + q + 1 + ((N - q : ℕ) : ℤ) - 1 = s + N by rw [Nat.cast_sub hq.le]; ring,
      w.turn] at a2
    rw [show s + 1 + (q : ℤ) - 1 = s + q by ring] at a1
    have hev : Even (ps.length + 1) ↔ ¬Even ps.length := Nat.even_add_one
    refine ⟨up f (c + 1 + ps.length + 1) (s + 1) q ++ W.reverse,
      U.reverse ++ up f (c + 1 + ps.length + 1) (s + q + 1) (N - q), u, v, ?_, ?_, ?_, ?_, hv, ?_⟩
    · rw [nest, e1]; simp
    · have := a1.append gW.reverse (hr _ _).symm
      rw [length_cons, cast_len]
      simp only [hev, ite_not]
      exact this
    · have := gU.reverse.append a2 (hr _ _)
      rw [length_cons, cast_len]
      simp only [hev, ite_not]
      exact this
    · rw [hu, sum_cons]; push_cast; ring
    · rw [cons_append, nest, e2]
      have : c + ((ps ++ [p]).length : ℤ) + 1 = c + 1 + ps.length + 1 := by
        rw [length_append]; push_cast; simp; ring
      rw [this]
      rw [length_cons]
      simp only [hev, ite_not]
      by_cases hE : Even ps.length <;> simp [hE]

omit w hr in
/-- Places that add up to a given one round the cycle. -/
theorem exists_places (h3 : 3 ≤ N) (n : ℕ) (x : ℤ) (hx : n = 0 → ¬(N : ℤ) ∣ x) :
    ∃ (ps : List ℕ) (p : ℕ) (k : ℤ), ps.length = n ∧ Good N ps ∧ 0 < p ∧ p < N ∧
      (ps.sum + p : ℤ) = x + k * N := by
  have hN : (0 : ℤ) < N := by omega
  have main : ∀ x : ℤ, ¬(N : ℤ) ∣ x → ∃ (p : ℕ) (k : ℤ), 0 < p ∧ p < N ∧ (p : ℤ) = x + k * N := by
    intro x hx
    have h1 := Int.emod_nonneg x hN.ne'
    have h2 := Int.emod_lt_of_pos x hN
    have h4 : x % N ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
    refine ⟨(x % N).toNat, -(x / N), by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1]
    have := Int.emod_add_mul_ediv x N
    linear_combination this
  rcases n with _ | n
  · obtain ⟨p, k, h0, hp, e⟩ := main x (hx rfl)
    exact ⟨[], p, k, rfl, good_nil N, h0, hp, by simpa using e⟩
  · -- one of the two values `1`, `2` for the first place leaves a good last one
    obtain ⟨q, hq, hd⟩ : ∃ q : ℕ, (0 < q ∧ q < N) ∧ ¬(N : ℤ) ∣ x - n - q := by
      by_cases h : (N : ℤ) ∣ x - n - (1 : ℕ)
      · refine ⟨2, by omega, fun h' => ?_⟩
        have : (N : ℤ) ≤ 1 := Int.le_of_dvd one_pos (by
          have := dvd_sub h h'
          rwa [show x - n - ((1 : ℕ) : ℤ) - (x - n - ((2 : ℕ) : ℤ)) = 1 by push_cast; ring] at this)
        omega
      · exact ⟨1, by omega, h⟩
    obtain ⟨p, k, h0, hp, e⟩ := main _ hd
    refine ⟨q :: replicate n 1, p, k, by simp, good_cons.mpr ⟨hq, good_ones h3 n⟩, h0, hp, ?_⟩
    rw [e]; simp; ring

/-- **The first cycle passes to the other side.** The cycles close up after `n + 2` of them, `h`
places further. -/
theorem switch {n : ℕ} {h : ℤ} (hw : ∀ i s, f (i + (n + 2 : ℕ)) s = f i (s + h))
    (hh : n = 0 → ¬(N : ℤ) ∣ h + 1) (c : ℤ) : ∃ ps qs, Good N ps ∧ Good N qs ∧
      ps.length = n + 1 ∧ qs.length = n + 1 ∧ Tied G (nest f N c ps 0) (nest f N (c + 1) qs 0) := by
  obtain ⟨ps, p, k, hl, hg, h0, hp, hs⟩ := exists_places w.three n
    (if Even n then h + 1 else h) (fun hn => by subst hn; simpa using hh rfl)
  obtain ⟨U, W, u, v, e1, gU, gW, hu, hv, e2⟩ := w.hang hr c p h0 hp hg 0
  have hg' : Good N (ps ++ [p]) := fun q hq => by
    rcases mem_append.mp hq with hq | hq
    · exact hg q hq
    · rw [mem_singleton.mp hq]; exact ⟨h0, hp⟩
  have g3 := w.goes_up c (u + 1) (n := N) (by have := w.three; omega)
  rw [show u + 1 + (N : ℤ) - 1 = u + N by ring, w.turn] at g3
  have l1 := (w.goes_nest hr c hg' 0).loop' (w.rail _ _)
  have hwrap : ∀ s, f (c + 1 + ps.length + 1) s = f c (s + h) := fun s => by
    rw [← hw, hl]; congr 1; push_cast; ring
  have hup : ∀ a, up f (c + 1 + n + 1) a N = up f c (a + h) N := fun a =>
    map_congr_left fun j _ => by rw [← hl, hwrap]; congr 1; ring
  have r1 : ∀ s, G.Adj (f c (s + h)) (f (c + 1 + ps.length) s) := fun s => by
    rw [← hwrap]; exact (hr _ _).symm
  -- the cycle `c` hangs on the loop: it is turned round, and is the last run of a row
  suffices H : ∃ (P : List V) (e : Bool), Tied G (nest f N c (ps ++ [p]) 0)
      (P.reverse ++ (U ++ W)) ∧ P = run f N (c + 1 + ps.length + 1) 1 e by
    obtain ⟨P, e, a1, a2⟩ := H
    rw [← e1] at a1
    obtain ⟨q, Q', hq, hQ', a3⟩ := w.fold_step hr (c + 1) 1 hg (.inr rfl) e []
    refine ⟨ps ++ [p], q :: ps, hg', good_cons.mpr ⟨hq, hg⟩, by simp [hl], by simp [hl], ?_⟩
    refine (a1.trans (.rev _)).trans ?_
    rw [reverse_append, reverse_reverse, a2]
    simp only [append_nil] at a3
    refine a3.trans ?_
    rcases hQ' with rfl | rfl
    · exact w.nest_all hr _ rfl (good_cons.mpr ⟨hq, hg⟩) (good_cons.mpr ⟨hq, hg⟩) _ _
    · exact (Tied.rev _).symm.trans
        (w.nest_all hr _ rfl (good_cons.mpr ⟨hq, hg⟩) (good_cons.mpr ⟨hq, hg⟩) _ _)
  rw [e2] at l1 ⊢
  have hrot : ∀ P : List V, (U ++ (P ++ W)) ~r (P ++ (W ++ U)) := fun P => by
    simpa using isRotated_append (l := U) (l' := P ++ W)
  by_cases hE : Even n
  · rw [hl] at e2 gU gW l1 ⊢
    simp only [hE, ite_true] at gU gW l1 hs ⊢
    have hu' : u = 0 + 1 + h + k * N := by rw [hu]; linear_combination hs
    refine ⟨(up f c (u + 1) N).reverse, false, (Tied.rot (hrot _) l1).trans
      (g3.reverse.swap gU gW ?_ ?_ ?_ ?_), ?_⟩
    · rw [hu', w.turn_mul, ← hl]; exact r1 _
    · exact w.rail _ _
    · rw [hv]; exact w.rail _ _
    · rw [hv]; exact hr _ _
    · rw [run]
      rw [hup, ← w.up_turn c (1 + 1 + h) k, hu']
      congr 2; ring
  · rw [hl] at e2 gU gW l1 ⊢
    simp only [hE, ite_false] at gU gW l1 hs ⊢
    have hu' : u = h + k * N := by rw [hu]; linear_combination hs
    refine ⟨up f c (u + 1) N, true, (Tied.rot (hrot _) l1).trans
      (g3.swap gU gW ?_ ?_ ?_ ?_), ?_⟩
    · rw [hu', show h + k * (N : ℤ) + 1 = 0 + 1 + h + k * N by ring, w.turn_mul, ← hl]; exact r1 _
    · exact w.rail _ _
    · rw [hv]; exact (w.rail _ _).symm
    · exact hr _ _
    · rw [run, hup, ← w.up_turn c (1 + h) k, hu']
      congr 1; ring

end rung

end Weave

end Backbite
