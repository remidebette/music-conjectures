module

public import MusicConjectures.Paths.BackbiteOneFour
public import MusicConjectures.Paths.BackbiteOneThree
public import MusicConjectures.Paths.BackbiteTwoThreeData
public import MusicConjectures.Paths.BackbiteTwoThreeLoop

/-!
# Steps 2 and 3, on any number of notes

**On a ring of `n` notes where a note moves by 2 or by 3, backbites link all rows, for every `n`**
(`backbiteLinked_two_three`); so do they for the steps `2 u` and `3 u` when `u` is coprime to `n`
(`backbiteLinked_mul_two_three`).

The joints of a row are its steps of 3. Four trees of cases (`BackbiteTree`, `BackbiteTwoThreeData`)
settle all the rows but some that are closed by a step of 3 and have a turn-back at the cut
(`Trees`, `Trees.turned`). A row that is not settled can be cut at any of its steps of 3, so that
each of them belongs to a turn-back (`Trees.exists_good`), and `BackbiteTwoThreeLoop` ends the
argument: there is one turn-back only, the row has two joints at most, and on an odd number of notes
it is settled after all; on an even number the cycles with one turn-back are linked.

The kernel checks the trees, on the integers for 27 notes or more and modulo `n` from 12 to 26. Up
to 8 notes Ore's condition is enough (`BackbiteOre`), but for 5, where the steps of 3 are steps of
2; 9, 10 and 11 notes come from the steps 1 and 3 or 1 and 4 (`BackbiteOneThree`,
`BackbiteOneFour`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph Backbite.Tree HamCycles

namespace TwoThree

/-! ### The four trees -/

/-- First step 3. -/
def parA : Par := ⟨80, 0, 32, 45, 40, 2, 3, 3, 2, false, 1, 2, 0⟩

/-- First step 2, up to a turn-back; the rows that begin with a step of 3 are settled. -/
def parB : Par := ⟨80, 0, 29, 48, 40, 2, 3, 2, 3, true, 1, 2, 2⟩

/-- First step 2 and last note 3 or -3, up to a turn-back of the row itself; no induction. -/
def parC : Par := ⟨80, 0, 32, 48, 40, 2, 3, 0, 3, true, 0, 0, 1⟩

/-- The same modulo `n`. -/
def modB (n e : ℕ) : Par := ⟨n, e, 0, n - 1, 0, 2, 3, 2, 3, true, 1, 2, 2⟩

@[inherit_doc modB]
def modC (n e : ℕ) : Par := ⟨n, e, 0, n - 1, 0, 2, 3, 0, 3, true, 0, 0, 1⟩

/-- The row that begins with a step of 2 and ends with the note `z`. -/
def rootC (P : Par) (z : ℤ) : Row :=
  [some P.c, some (up P 2 P.c), none, some (if 0 < z then up P 3 P.c else dn P 3 P.c)]

/-- The certificate `ops` passes modulo `n`, for the first step 3. -/
abbrev PassesA (n e : ℕ) (ops : List ℕ) : Prop :=
  run (.mod n e 2 3 3 2 false 1 2) ops [root (.mod n e 2 3 3 2 false 1 2)] = true

/-- The same for the first step 2. -/
abbrev PassesB (n e : ℕ) (ops : List ℕ) : Prop := run (modB n e) ops [root (modB n e)] = true

/-- The same for the first step 2 and the last note `z`. -/
abbrev PassesC (z : ℤ) (n e : ℕ) (ops : List ℕ) : Prop :=
  run (modC n e) ops [rootC (modC n e) z] = true

theorem run_a : run parA a [root parA] = true := by decide +kernel
theorem run_b : run parB b [root parB] = true := by decide +kernel
theorem run_c : run parC c [rootC parC 3] = true := by decide +kernel
theorem run_d : run parC d [rootC parC (-3)] = true := by decide +kernel

theorem run_a12 : PassesA 12 0 a12 := by decide +kernel
theorem run_b12 : PassesB 12 0 b12 := by decide +kernel
theorem run_c12 : PassesC 3 12 0 c12 := by decide +kernel
theorem run_d12 : PassesC (-3) 12 0 d12 := by decide +kernel
theorem run_a13 : PassesA 13 12 a := by decide +kernel
theorem run_b13 : PassesB 13 0 b13 := by decide +kernel
theorem run_c13 : PassesC 3 13 0 c13 := by decide +kernel
theorem run_d13 : PassesC (-3) 13 0 d13 := by decide +kernel
theorem run_a14 : PassesA 14 2 a := by decide +kernel
theorem run_b14 : PassesB 14 0 b14 := by decide +kernel
theorem run_c14 : PassesC 3 14 2 c := by decide +kernel
theorem run_d14 : PassesC (-3) 14 2 d := by decide +kernel
theorem run_a15 : PassesA 15 5 a := by decide +kernel
theorem run_b15 : PassesB 15 0 b15 := by decide +kernel
theorem run_c15 : PassesC 3 15 5 c := by decide +kernel
theorem run_d15 : PassesC (-3) 15 5 d := by decide +kernel
theorem run_a16 : PassesA 16 8 a := by decide +kernel
theorem run_b16 : PassesB 16 0 b16 := by decide +kernel
theorem run_c16 : PassesC 3 16 8 c := by decide +kernel
theorem run_d16 : PassesC (-3) 16 8 d := by decide +kernel
theorem run_a17 : PassesA 17 11 a := by decide +kernel
theorem run_b17 : PassesB 17 0 b17 := by decide +kernel
theorem run_c17 : PassesC 3 17 11 c := by decide +kernel
theorem run_d17 : PassesC (-3) 17 11 d := by decide +kernel
theorem run_a18 : PassesA 18 14 a := by decide +kernel
theorem run_b18 : PassesB 18 0 b18 := by decide +kernel
theorem run_c18 : PassesC 3 18 14 c := by decide +kernel
theorem run_d18 : PassesC (-3) 18 14 d := by decide +kernel
theorem run_a19 : PassesA 19 17 a := by decide +kernel
theorem run_b19 : PassesB 19 17 b := by decide +kernel
theorem run_c19 : PassesC 3 19 17 c := by decide +kernel
theorem run_d19 : PassesC (-3) 19 17 d := by decide +kernel
theorem run_a20 : PassesA 20 0 a := by decide +kernel
theorem run_b20 : PassesB 20 0 b := by decide +kernel
theorem run_c20 : PassesC 3 20 0 c := by decide +kernel
theorem run_d20 : PassesC (-3) 20 0 d := by decide +kernel
theorem run_a21 : PassesA 21 2 a := by decide +kernel
theorem run_b21 : PassesB 21 2 b := by decide +kernel
theorem run_c21 : PassesC 3 21 2 c := by decide +kernel
theorem run_d21 : PassesC (-3) 21 2 d := by decide +kernel
theorem run_a22 : PassesA 22 4 a := by decide +kernel
theorem run_b22 : PassesB 22 4 b := by decide +kernel
theorem run_c22 : PassesC 3 22 4 c := by decide +kernel
theorem run_d22 : PassesC (-3) 22 4 d := by decide +kernel
theorem run_a23 : PassesA 23 6 a := by decide +kernel
theorem run_b23 : PassesB 23 6 b := by decide +kernel
theorem run_c23 : PassesC 3 23 6 c := by decide +kernel
theorem run_d23 : PassesC (-3) 23 6 d := by decide +kernel
theorem run_a24 : PassesA 24 8 a := by decide +kernel
theorem run_b24 : PassesB 24 8 b := by decide +kernel
theorem run_c24 : PassesC 3 24 8 c := by decide +kernel
theorem run_d24 : PassesC (-3) 24 8 d := by decide +kernel
theorem run_a25 : PassesA 25 10 a := by decide +kernel
theorem run_b25 : PassesB 25 10 b := by decide +kernel
theorem run_c25 : PassesC 3 25 10 c := by decide +kernel
theorem run_d25 : PassesC (-3) 25 10 d := by decide +kernel
theorem run_a26 : PassesA 26 12 a := by decide +kernel
theorem run_b26 : PassesB 26 12 b := by decide +kernel
theorem run_c26 : PassesC 3 26 12 c := by decide +kernel
theorem run_d26 : PassesC (-3) 26 12 d := by decide +kernel

/-! ### What the trees say -/

/-- The row `l` is linked to one, with no more joints, that has a turn-back at the cut. -/
def ToTurn (n : ℕ) (l : List (ZMod n)) : Prop :=
  ∃ l', Linked (Tree.steps n 2 3) l l' ∧ joints (rails n 2) l' ≤ joints (rails n 2) l ∧
    ∃ f, Line n 2 3 (Tree.steps n 2 3) (rails n 2) f ∧ Turned f l'

/-- What the four trees prove. -/
structure Trees (n : ℕ) : Prop where
  three : Low n 2 3 3
  two f l : Line n 2 3 (Tree.steps n 2 3) (rails n 2) f → IsHamPath (Tree.steps n 2 3) l →
    Starts 2 f l → Lower (Tree.steps n 2 3) (rails n 2) l ∨ ToTurn n l
  ends f l (z : ℤ) : z = 3 ∨ z = -3 → Line n 2 3 (Tree.steps n 2 3) (rails n 2) f →
    IsHamPath (Tree.steps n 2 3) l → Starts 2 f l → l.getLast? = some (f z) →
    Lower (Tree.steps n 2 3) (rails n 2) l ∨
      ∃ f', Line n 2 3 (Tree.steps n 2 3) (rails n 2) f' ∧ Turned f' l

theorem goal (n : ℕ) : Goal (Tree.steps n 2 3) (rails n 2)
    fun l => Lower (Tree.steps n 2 3) (rails n 2) l ∨ ToTurn n l where
  lower := Or.inl
  back h h1 h2 := h.imp (fun h => h.of_linked h1 h2) fun ⟨l', h3, h4, h5⟩ =>
    ⟨l', h1.trans h3, h4.trans h2, h5⟩

/-- The tree for the last note `z`. -/
theorem ends_of_run {P : Par} {n : ℕ} (hp : P.p = 2 ∧ P.q = 3 ∧ P.k = 0 ∧ P.o = 3 ∧ P.tb = 1)
    (hR : Small P 7) (h1 : In P (up P 2 P.c)) (h2 : In P (up P 3 P.c)) (h3 : In P (dn P 3 P.c))
    (hn : 7 ≤ n) {f : ℤ → ZMod n} {l : List (ZMod n)} (w : Window P 7 f)
    (h : Line n 2 3 (Tree.steps n 2 3) (rails n 2) f) (hl : IsHamPath (Tree.steps n 2 3) l)
    (hA : Low n 2 3 3) {z : ℤ} (hz : z = 3 ∨ z = -3) {ops : List ℕ}
    (hrun : run P ops [rootC P z] = true) (hs : Starts 2 f l) (he : l.getLast? = some (f z)) :
    Lower (Tree.steps n 2 3) (rails n 2) l ∨
      ∃ f', Line n 2 3 (Tree.steps n 2 3) (rails n 2) f' ∧ Turned f' l := by
  obtain ⟨p, q, k, o, tb⟩ := hp
  by_contra hcon
  push Not at hcon
  refine hcon.1 (run_spec (P := P) (n := n) (R := 7) w (by rwa [p, q]) hR goal_lower ?_ ?_ ?_ hl
    hrun (fun x hx a ha => ?_) mem_cons_self ?_)
  · rintro f' l' - hl' ⟨t, rfl⟩ -
    rw [k] at hl'
    exact absurd hl'.1 (by simp)
  · intro _ f' l' h' hl' hs'
    rw [p, q] at h'; rw [o] at hs'
    exact hA f' l' h' hl' hs'
  · refine ⟨fun _ => ⟨le_rfl, fun f' h' ht => ?_⟩, fun h => by omega⟩
    rw [p, q] at h'
    exact absurd ht (hcon.2 f' h')
  · obtain rfl := by simpa using hx
    have : a = P.c ∨ a = up P 2 P.c ∨ a = up P 3 P.c ∨ a = dn P 3 P.c := by
      simp only [rootC, mem_cons, Option.some.injEq, not_mem_nil, reduceCtorEq, or_false,
        false_or] at ha
      split at ha <;> tauto
    rcases this with rfl | rfl | rfl | rfl
    exacts [hR.c, h1, h2, h3]
  · obtain ⟨t, rfl⟩ := hs
    have e0 : f 0 = note P f P.c := by simp [note]
    have e2 : f (2 : ℕ) = note P f (up P 2 P.c) := by simp [note, w.up hR.c (by omega) h1]
    have ez : f z = note P f (if 0 < z then up P 3 P.c else dn P 3 P.c) := by
      rcases hz with rfl | rfl
      · simp [note, w.up hR.c (by omega) h2]
      · simp [note, w.dn hR.c (by omega) h3]
    have ht : t ≠ [] := by
      rintro rfl
      have := (hl.2.1 (f 1))
      simp only [mem_cons, h.eq, not_mem_nil, or_false] at this
      push_cast at this
      rcases this with h | h
      · have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr (by omega)); omega
      · have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr (by omega)); omega
    have he' : t.getLast? = some (f z) := by
      rwa [getLast?_cons_of_ne_nil (by simp), getLast?_cons_of_ne_nil ht] at he
    obtain ⟨u, hu⟩ := getLast?_eq_some_iff.mp he'
    exact ⟨_, by rw [e0], _, by rw [e2], u, [f z], hu, [], by rw [ez], rfl⟩

theorem Trees.mod {n e₁ e₂ e₃ e₄ : ℕ} {a b c d : List ℕ} (ha : PassesA n e₁ a) (hb : PassesB n e₂ b)
    (hc : PassesC 3 n e₃ c) (hd : PassesC (-3) n e₄ d) (hn : 12 ≤ n := by omega) : Trees n := by
  have h3 : Low n 2 3 3 := low_mod ha (by omega) (by simp)
  have hin : ∀ x, x % n ≤ n - 1 := fun x => Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
  refine ⟨h3, fun f l h hl hs => ?_, fun f l z hz h hl hs he => ?_⟩
  · refine of_run (P := modB n e₂) (R := n) ⟨?_, ?_, ?_, ?_, ?_, ?_, le_rfl, Nat.zero_le _⟩ (goal n)
      (fun f h => h.window_mod rfl rfl (Nat.sub_add_cancel (by omega)) le_rfl)
      ⟨Nat.zero_le _, hin _⟩ (fun _ f l h hl hs => Or.inl (h3 f l h hl hs))
      (fun l => ⟨nofun, fun _ => ⟨by omega, fun f l h _ ht => Or.inr ⟨l, .refl, le_rfl, f, h, ht⟩⟩⟩)
      hb h hl hs
    all_goals simp only [modB]; omega
  · have w : ∀ e, Window (modC n e) 7 f := fun e =>
      h.window_mod (P := modC n e) rfl rfl (Nat.sub_add_cancel (by omega)) (by omega)
    have key := fun e ops hz h' => ends_of_run (P := modC n e) (z := z) (ops := ops)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (by constructor <;> simp [modC, In])
      ⟨Nat.zero_le _, hin _⟩ ⟨Nat.zero_le _, hin _⟩ ⟨Nat.zero_le _, hin _⟩ (by omega) (w e) h hl h3
      hz h' hs he
    rcases hz with rfl | rfl
    · exact key _ _ (.inl rfl) hc
    · exact key _ _ (.inr rfl) hd

theorem Trees.int {n : ℕ} (hn : 27 ≤ n) : Trees n := by
  have h3 : Low n 2 3 3 := low_int (R := 3) run_a (by constructor <;> decide) (by decide)
    (by decide) (by change 16 < n; omega) rfl (by simp [parA])
  refine ⟨h3, fun f l h hl hs => ?_, fun f l z hz h hl hs he => ?_⟩
  · exact of_run (P := parB) (R := 7) (by constructor <;> decide) (goal n)
      (fun f h => h.window_int (by decide) (by change 26 < n; omega)) (by decide)
      (fun _ f l h hl hs => Or.inl (h3 f l h hl hs))
      (fun l => ⟨nofun, fun _ => ⟨le_rfl, fun f l h _ ht => Or.inr ⟨l, .refl, le_rfl, f, h, ht⟩⟩⟩)
      run_b h hl hs
  · have key := fun ops hz h' => ends_of_run (P := parC) (z := z) (ops := ops)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (by constructor <;> decide) (by decide) (by decide) (by decide)
      (by omega) (h.window_int (P := parC) (by decide) (by change 23 < n; omega)) h hl h3 hz
      h' hs he
    rcases hz with rfl | rfl
    · exact key _ (.inl rfl) run_c
    · exact key _ (.inr rfl) run_d

/-! ### A row that is not settled -/

section

variable {V : Type*} {G C D : SimpleGraph V}

theorem _root_.Backbite.Tree.Con.adj {a b : V} {m : List V} (h : Con a b m)
    (hm : m.IsChain C.Adj) : C.Adj a b := by
  obtain ⟨s, t, rfl | rfl⟩ := h
  · exact (isChain_cons_cons.mp (isChain_append.mp hm).2.1).1
  · exact (isChain_cons_cons.mp (isChain_append.mp hm).2.1).1.symm

/-- An edge of the cycle of a path is a step of the path, or joins its ends. -/
theorem con_or_ends {m : List V} {a b : V} (h : s(a, b) ∈ cycleEdges m) : Con a b m ∨
    (m.head? = some a ∧ m.getLast? = some b) ∨ (m.head? = some b ∧ m.getLast? = some a) := by
  obtain ⟨⟨x, y⟩, hz, hxy⟩ := mem_map.mp h
  obtain ⟨i, hi, e⟩ := mem_iff_getElem.mp hz
  have hi' : i < m.length := by simp at hi; omega
  rw [getElem_zip, getElem_rotate, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have key : Con m[i] (m[(i + 1) % m.length]'(Nat.mod_lt _ (by omega))) m ∨
      (m.getLast? = some m[i] ∧
        m.head? = some (m[(i + 1) % m.length]'(Nat.mod_lt _ (by omega)))) := by
    rcases Nat.lt_or_ge (i + 1) m.length with h1 | h1
    · left
      simp only [Nat.mod_eq_of_lt h1]
      exact ⟨m.take i, m.drop (i + 2), Or.inl (by simp)⟩
    · right
      obtain rfl : i = m.length - 1 := by omega
      have : (m.length - 1 + 1) % m.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [this]
      rw [getLast?_eq_getElem?, head?_eq_getElem?, getElem?_eq_getElem hi',
        getElem?_eq_getElem (by omega)]
      exact ⟨rfl, rfl⟩
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;>
    rw [h1, h2] at key
  · exact key.elim .inl fun h => .inr (.inr ⟨h.2, h.1⟩)
  · exact key.elim (fun ⟨s, t, h⟩ => .inl ⟨s, t, h.symm⟩) fun h => .inr (.inl ⟨h.2, h.1⟩)

theorem ends_mem {m : List V} {x y : V} (hx : m.head? = some x) (hy : m.getLast? = some y) :
    s(y, x) ∈ cycleEdges m := by
  rcases m with _ | ⟨a, t⟩
  · simp at hx
  obtain rfl : a = x := by simpa using hx
  refine mem_map.mpr ⟨(y, a), mem_iff_getElem.mpr ⟨t.length, by simp, ?_⟩, rfl⟩
  rw [getLast?_eq_getElem?, getElem?_eq_getElem (by simp)] at hy
  rw [getElem_zip]
  simpa using hy

/-- **Another cut.** When the ends of a row that is not settled are joined by a joint, the cycle can
be cut at any of its joints: the new row is not settled either. -/
theorem cut (hC : IsLoop C) (hCG : C ≤ G) {m : List V} (hm : IsHamPath C m)
    (he : ∀ e, e ∈ C.edgeSet ↔ e ∈ cycleEdges m) (hL : ¬Lower G D m) {x y : V}
    (hx : m.head? = some x) (hy : m.getLast? = some y) (hxy : ¬D.Adj y x) {a b : V}
    (hab : C.Adj a b) (hD : ¬D.Adj a b) :
    ∃ r, IsHamPath C r ∧ r.head? = some a ∧ r.getLast? = some b ∧ ¬Lower G D r := by
  have low : ∀ r, IsHamPath C r → joints D r = joints D m → ¬Lower G D r := fun r hr hj h =>
    hL (h.of_linked (hC.linked_of_isHamPath hCG hm hr) hj.le)
  -- a step of the row
  have step : ∀ a b s t, ¬D.Adj a b → m = s ++ a :: b :: t →
      ∃ r, IsHamPath C r ∧ r.head? = some b ∧ r.getLast? = some a ∧ joints D r = joints D m := by
    rintro a b s t hD rfl
    have hc : C.Adj y x := (he _).mpr (ends_mem hx hy)
    have e : s ++ a :: b :: t = (s ++ [a]) ++ (b :: t) := by simp
    rw [e] at hm hx hy ⊢
    have h1 : (s ++ [a]).head? = some x := by
      rw [head?_append_of_ne_nil _ (by simp)] at hx; exact hx
    have h2 : (b :: t).getLast? = some y := by
      rw [getLast?_append_of_ne_nil _ (by simp)] at hy; exact hy
    have h3 : (s ++ [a]).getLast? = some a := getLast?_concat
    refine ⟨(b :: t) ++ (s ++ [a]), ⟨?_, fun v => ?_, ?_⟩, rfl, ?_, ?_⟩
    · exact nodup_append_comm.mp hm.1
    · have := hm.2.1 v
      rw [mem_append] at this ⊢; exact this.symm
    · obtain ⟨h3, h4, -⟩ := isChain_append.mp hm.2.2
      refine isChain_append.mpr ⟨h4, h3, fun u hu v hv => ?_⟩
      rw [Option.mem_def, h2] at hu; rw [Option.mem_def, h1] at hv
      cases hu; cases hv; exact hc
    · rw [getLast?_append_of_ne_nil _ (by simp), h3]
    · rw [joints_append h2 h1, joints_append (b := b) h3 rfl, off_eq_one hxy,
        off_eq_one hD]
      omega
  rcases con_or_ends ((he _).mp hab) with ⟨s, t, h | h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := step a b s t hD h
    exact ⟨r.reverse, h1.reverse, by simpa using h3, by simpa using h2,
      low _ h1.reverse (by rw [joints_reverse, h4])⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := step b a s t (fun h => hD h.symm) h
    exact ⟨r, h1, h2, h3, low _ h1 h4⟩
  · exact ⟨m, hm, h1, h2, hL⟩
  · exact ⟨m.reverse, hm.reverse, by simpa using h2, by simpa using h1,
      low _ hm.reverse (joints_reverse _)⟩

end

variable {n : ℕ} {C : SimpleGraph (ZMod n)}

theorem at_line (hn : 4 ≤ n) (a : ZMod n) :
    Line n 2 3 (Tree.steps n 2 3) (rails n 2) (at' a) :=
  line (by omega) (by omega) (by omega) (by omega) a

theorem turn_at {q : ZMod n} {i j : ℤ} : Turn C (at' q i) j ↔ Turn C q (i + j) := by
  have e : ∀ x : ℤ, at' (at' q i) x = at' q (i + x) := fun x => by simp [at', add_assoc]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> constructor <;>
    simp only [e, ← add_assoc, ← add_sub_assoc] at * <;> assumption

/-- A row that is not settled, closed by a step of 3 up, is cut at a turn-back. -/
theorem Trees.turned (T : Trees n) (hn : 12 ≤ n) (hC : C ≤ Tree.steps n 2 3) {a : ZMod n}
    (ha : C.Adj (at' a 0) (at' a 3)) {r : List (ZMod n)} (hr : IsHamPath C r)
    (h0 : r.head? = some (at' a 0)) (h3 : r.getLast? = some (at' a 3))
    (hL : ¬Lower (Tree.steps n 2 3) (rails n 2) r) : Turn C a (-2) ∨ Turn C a 0 := by
  have hr' : IsHamPath (Tree.steps n 2 3) r := ⟨hr.1, hr.2.1, hr.2.2.imp fun _ _ h => hC h⟩
  have L := at_line (n := n) (by omega) a
  have L' : Line n 2 3 (Tree.steps n 2 3) (rails n 2) fun x => at' a (-x) := by
    simpa using L.down 0
  -- the turn-back that the trees give
  obtain ⟨f, hf, ht⟩ : ∃ f, Line n 2 3 (Tree.steps n 2 3) (rails n 2) f ∧ Turned f r := by
    rcases r with _ | ⟨x, _ | ⟨c, t⟩⟩
    · simp at h0
    · simp only [head?_cons, getLast?_singleton] at h0 h3
      exact absurd (Option.some.inj (h0.symm.trans h3)) (at_ne (by omega))
    obtain rfl : x = at' a 0 := by simpa using h0
    rcases L.adj.mp (isChain_cons_cons.mp hr'.2.2).1 with e | e | e | e
    · exact (T.ends _ _ 3 (.inl rfl) L hr' ⟨t, by rw [e]; rfl⟩ h3).resolve_left hL
    · exact (T.ends _ _ (-3) (.inr rfl) L' hr' ⟨t, by rw [e]; rfl⟩ h3).resolve_left hL
    · exact absurd (T.three _ _ L hr' ⟨t, by rw [e]; rfl⟩) hL
    · exact absurd (T.three _ _ L' hr' ⟨t, by rw [e]; rfl⟩) hL
  obtain ⟨h1, h2, h4, h5⟩ := ht
  have c := fun {x y : ZMod n} (h : Con x y r) => h.adj hr.2.2
  obtain ⟨s, hs⟩ := hf.seen
  have e0 : f 0 = at' a 0 := Option.some.inj (h1.symm.trans h0)
  have hs' : (∀ x, f x = at' a x) ∨ ∀ x, f x = at' a (-x) := by
    rcases hs with hs | hs
    · obtain rfl : s = a := by simpa [hs, at'] using e0
      exact .inl hs
    · obtain rfl : s = a := by simpa [hs, at'] using e0
      exact .inr fun x => by simp [hs, at', sub_eq_add_neg]
  rcases hs' with hs | hs <;> simp only [hs] at h2 h4 h5
  · rcases h5 with ⟨h5, -⟩ | ⟨-, h5, h6, h7⟩
    · exact absurd (Option.some.inj (h5.symm.trans h3)) (at_ne (by omega))
    · exact .inl ⟨c h5, c h2, (c h6).symm, c h4, ha, c h7⟩
  · rcases h5 with ⟨-, h5, h6, h7⟩ | ⟨h5, -⟩
    · exact .inr ⟨c h7, c h4, (c h5).symm, c h2, c h6, ha⟩
    · exact absurd (Option.some.inj (h5.symm.trans h3)) (at_ne (by omega))

/-- **A row that is not settled** is linked to one that follows a cycle with one turn-back. -/
theorem Trees.exists_good (T : Trees n) (hn : 12 ≤ n) {l : List (ZMod n)}
    (hl : IsHamPath (Tree.steps n 2 3) l) (hL : ¬Lower (Tree.steps n 2 3) (rails n 2) l) :
    ∃ C q m, Good C q ∧ IsHamPath C m ∧ Linked (Tree.steps n 2 3) l m ∧
      ¬Lower (Tree.steps n 2 3) (rails n 2) m := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hlm, hj, f, hf, ht⟩ : ToTurn n l := by
    rcases l with _ | ⟨a, _ | ⟨c, t⟩⟩
    · exact absurd (hl.2.1 0) (by simp)
    · exact absurd (fun h => by simp [joints] at h) hL
    have L := at_line (n := n) (by omega) a
    have L' : Line n 2 3 (Tree.steps n 2 3) (rails n 2) fun x => at' a (-x) := by
      simpa using L.down 0
    have e0 : a = at' a 0 := by simp [at']
    have h1 := (isChain_cons_cons.mp hl.2.2).1
    nth_rw 1 [e0] at h1
    rcases L.adj.mp h1 with e | e | e | e
    · exact (T.two _ _ L hl ⟨t, by rw [e, ← e0]; rfl⟩).resolve_left hL
    · refine (T.two _ _ L' hl ⟨t, ?_⟩).resolve_left hL
      simp only [e, neg_zero, ← e0, zero_sub]
    · exact absurd (T.three _ _ L hl ⟨t, by rw [e, ← e0]; rfl⟩) hL
    · refine absurd (T.three _ _ L' hl ⟨t, ?_⟩) hL
      simp only [e, neg_zero, ← e0, zero_sub]
  have hm := hlm.isHamPath hl
  have hmL : ¬Lower (Tree.steps n 2 3) (rails n 2) m := fun h => hL (h.of_linked hlm hj)
  obtain ⟨z, hz, hy⟩ : ∃ z : ℤ, (z = 3 ∨ z = -3) ∧ m.getLast? = some (f z) :=
    ht.2.2.2.elim (fun h => ⟨-3, .inr rfl, h.1⟩) fun h => ⟨3, .inl rfl, h.1⟩
  have hadj : (Tree.steps n 2 3).Adj (f 0) (f z) := hf.adj.mpr (by
    rcases hz with rfl | rfl <;> simp)
  have hlen : 3 ≤ m.length := by
    have := List.toFinset_card_of_nodup hm.1
    have e : m.toFinset = Finset.univ := by ext v; simpa using hm.2.1 v
    rw [e, Finset.card_univ, ZMod.card] at this; omega
  obtain ⟨C, hCG, hC, hmC, he⟩ := exists_isLoop hm ⟨_, _, ht.1, hy, hadj⟩ hlen
  have rl : ∀ {q : ZMod n} {i : ℤ}, ¬(rails n 2).Adj (at' q i) (at' q (i + 3)) := fun {q i} h => by
    rcases (at_line (by omega) q).rail.mp h with h | h
    · exact at_ne (by push_cast; omega) h
    · exact at_ne (by push_cast; omega) h
  have hC0 : C.Adj (f z) (f 0) := (he _).mpr (ends_mem ht.1 hy)
  -- the ends of the row, from the lower one
  obtain ⟨x, hx⟩ : ∃ x, s(f z, f 0) = s(at' x 0, at' x 3) := by
    obtain ⟨s, hs⟩ := hf.seen
    rcases hs with hs | hs <;> rcases hz with rfl | rfl
    · exact ⟨s, by simp [hs, at', Sym2.eq_swap]⟩
    · exact ⟨s - 3, by simp [hs, at', sub_eq_add_neg]⟩
    · exact ⟨s - 3, by simp [hs, at']⟩
    · exact ⟨s, by simp [hs, at', Sym2.eq_swap]⟩
  have hxC : C.Adj (at' x 0) (at' x 3) := by rw [← mem_edgeSet, ← hx]; exact hC0
  have hxD : ¬(rails n 2).Adj (f z) (f 0) := by
    rw [← mem_edgeSet, hx]; exact rl (i := 0)
  have all : ∀ (q : ZMod n) (i : ℤ), C.Adj (at' q i) (at' q (i + 3)) →
      Turn C q (i - 2) ∨ Turn C q i := fun q i h => by
    obtain ⟨r, h1, h2, h3, h4⟩ := cut hC hCG hmC he hmL ht.1 hy hxD h rl
    have e : ∀ j : ℤ, at' q (i + j) = at' (at' q i) j := fun j => by simp [at', add_assoc]
    have e0 : at' q i = at' (at' q i) 0 := by simpa using e 0
    have := T.turned hn hCG (a := at' q i) (by rwa [← e0, ← e]) h1 (by rwa [← e0]) (by rwa [← e]) h4
    simpa only [turn_at, add_zero, ← sub_eq_add_neg] using this
  have good : ∀ q, Turn C q 0 → ∃ C q m, Good C q ∧ IsHamPath C m ∧
      Linked (Tree.steps n 2 3) l m ∧ ¬Lower (Tree.steps n 2 3) (rails n 2) m := fun q h =>
    ⟨C, q, m, ⟨hC, hCG, h, all q⟩, hmC, hlm, hmL⟩
  rcases all x 0 hxC with h | h
  · exact good (at' x (0 - 2)) (turn_at.mpr (by simpa using h))
  · exact good x h

/-! ### The theorem -/

/-- On an odd number of notes the steps of 2 make one ring. -/
theorem isLoop_rails_two (hn : 5 ≤ n) (h2 : n % 2 = 1) : IsLoop (rails n 2) := by
  have : NeZero n := ⟨by omega⟩
  have adj {v w : ZMod n} := adj_rails (n := n) (v := v) (w := w) two_pos (by omega)
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v => ?_⟩, fun v => ?_⟩
  · have key : ∀ k : ℕ, (rails n 2).Reachable 0 ((2 * k : ℕ) : ZMod n) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => exact ih.trans (adj.mpr (Or.inl (by push_cast; ring))).reachable
    have hv := v.val_lt
    rw [← ZMod.natCast_zmod_val v]
    rcases Nat.mod_two_eq_zero_or_one v.val with h | h
    · convert key (v.val / 2) using 2; omega
    · convert key ((v.val + n) / 2) using 1
      rw [show 2 * ((v.val + n) / 2) = v.val + n by omega]; simp
  · refine Set.ncard_eq_two.mpr ⟨v + (2 : ℕ), v - (2 : ℕ), fun h => ?_, by ext w; exact adj⟩
    have h2 : ((4 : ℕ) : ZMod n) = 0 := by push_cast at h ⊢; linear_combination h
    exact cast_ne_zero (by omega) (by omega) h2

/-- On an even number of notes the steps of 2 keep the parity: every row has joints. -/
theorem joints_pos (hn : 4 ≤ n) (h2 : 2 ∣ n) {l : List (ZMod n)}
    (hl : IsHamPath (Tree.steps n 2 3) l) : 0 < joints (rails n 2) l := by
  by_contra h
  have hc := joints_eq_zero.mp (Nat.eq_zero_of_not_pos h)
  let φ := ZMod.castHom h2 (ZMod 2)
  have h20 : φ (2 : ℕ) = 0 := by rw [map_natCast]; rfl
  have hp : (l.map φ).IsChain (· = ·) := by
    refine isChain_map_of_isChain (R := (rails n 2).Adj) φ (fun a b hab => ?_) hc
    rcases (adj_rails two_pos (by omega)).mp hab with rfl | rfl
    · rw [map_add, h20, add_zero]
    · rw [map_sub, h20, sub_zero]
  have hq := isChain_iff_pairwise.mp hp
  have := hq.forall_of_forall (fun _ _ => rfl) (mem_map_of_mem (hl.2.1 0))
    (mem_map_of_mem (f := φ) (hl.2.1 1))
  simp at this

/-- The four trees are enough. -/
theorem Trees.backbiteLinked (T : Trees n) (hn : 12 ≤ n) :
    BackbiteLinked (Tree.steps n 2 3) := by
  have hD : rails n 2 ≤ Tree.steps n 2 3 := fun v w h => by
    rw [adj_steps (p := 2) (q := 3) (by omega) (by omega) (by omega) (by omega)]
    exact ((adj_rails (by omega) (by omega)).mp h).elim .inl fun h => .inr (.inl h)
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have hn2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
    have key : ∀ l, IsHamPath (Tree.steps n 2 3) l → ∃ C q m, Good C q ∧ IsHamPath C m ∧
        Linked (Tree.steps n 2 3) l m := by
      intro l hl
      induction hj : joints (rails n 2) l using Nat.strong_induction_on generalizing l with
      | _ j ih =>
        subst hj
        by_cases hL : Lower (Tree.steps n 2 3) (rails n 2) l
        · obtain ⟨l', h1, h3⟩ := hL (joints_pos (by omega) hn2 hl)
          obtain ⟨C, q, m, h4, h5, h6⟩ := ih _ h3 l' (h1.isHamPath hl) rfl
          exact ⟨C, q, m, h4, h5, h1.trans h6⟩
        · obtain ⟨C, q, m, h4, h5, h6, -⟩ := T.exists_good hn hl hL
          exact ⟨C, q, m, h4, h5, h6⟩
    intro l l' hl hl'
    obtain ⟨C, q, m, h1, h3, h4⟩ := key l hl
    obtain ⟨C', q', m', h1', h3', h4'⟩ := key l' hl'
    exact (h4.trans (h1.linked hn (even_iff_two_dvd.mpr hn2) h1' h3 h3')).trans (h4'.symm hl')
  · refine (isLoop_rails_two (by omega) h2).backbiteLinked_of_lower hD fun l hl => ?_
    by_contra hL
    obtain ⟨C, q, m, h1, h3, h4, h5⟩ := T.exists_good hn hl hL
    exact h5 fun h0 => (isLoop_rails_two (by omega) h2).exists_linked_joints_lt hD
      (h4.isHamPath hl) h0 (h1.joints_le hn h3)

end TwoThree

open TwoThree in
/-- **Steps 2 and 3, on any number of notes**: backbites link all rows. (For `n = 0` the notes are
the integers, and there is no row.) -/
theorem backbiteLinked_two_three (n : ℕ) :
    BackbiteLinked (circulantGraph ({2, 3} : Set (ZMod n))) := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n
    · simpa [Tree.steps] using backbiteLinked_zero (p := 2) (q := 3)
    iterate 4 exact backbiteLinked_of_ore _ (by decide)
    · -- the steps of 2 alone
      have e : circulantGraph ({2, 3} : Set (ZMod 5)) = rails 5 2 := by
        ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
      rw [e]
      exact fun l m hl hm => (isLoop_rails_two le_rfl rfl).linked_of_isHamPath le_rfl hl hm
    iterate 3 exact backbiteLinked_of_ore _ (by decide)
    -- the same steps, up to the sign
    · have e : circulantGraph ({2, 2 * 3} : Set (ZMod 9)) = circulantGraph {2, 3} := by
        ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
      exact e ▸ backbiteLinked_mul_three (ZMod.unitOfCoprime 2 (by decide))
    · have e : circulantGraph ({3, 3 * 4} : Set (ZMod 10)) = circulantGraph {2, 3} := by
        ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
      exact e ▸ backbiteLinked_mul_four (ZMod.unitOfCoprime 3 (by decide))
    · have e : circulantGraph ({2, 2 * 4} : Set (ZMod 11)) = circulantGraph {2, 3} := by
        ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
      exact e ▸ backbiteLinked_mul_four (ZMod.unitOfCoprime 2 (by decide))
  suffices BackbiteLinked (Tree.steps n 2 3) by simpa [Tree.steps] using this
  have key : Trees n → BackbiteLinked (Tree.steps n 2 3) := fun T => T.backbiteLinked h
  rcases Nat.lt_or_ge n 27 with h27 | h27
  · interval_cases n
    · exact key (.mod run_a12 run_b12 run_c12 run_d12)
    · exact key (.mod run_a13 run_b13 run_c13 run_d13)
    · exact key (.mod run_a14 run_b14 run_c14 run_d14)
    · exact key (.mod run_a15 run_b15 run_c15 run_d15)
    · exact key (.mod run_a16 run_b16 run_c16 run_d16)
    · exact key (.mod run_a17 run_b17 run_c17 run_d17)
    · exact key (.mod run_a18 run_b18 run_c18 run_d18)
    · exact key (.mod run_a19 run_b19 run_c19 run_d19)
    · exact key (.mod run_a20 run_b20 run_c20 run_d20)
    · exact key (.mod run_a21 run_b21 run_c21 run_d21)
    · exact key (.mod run_a22 run_b22 run_c22 run_d22)
    · exact key (.mod run_a23 run_b23 run_c23 run_d23)
    · exact key (.mod run_a24 run_b24 run_c24 run_d24)
    · exact key (.mod run_a25 run_b25 run_c25 run_d25)
    · exact key (.mod run_a26 run_b26 run_c26 run_d26)
  · exact key (.int h27)

/-- **Steps `2 u` and `3 u`**, when `u` is coprime to the number of notes. -/
theorem backbiteLinked_mul_two_three {n : ℕ} (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val * 2, u.val * 3} : Set (ZMod n))) :=
  backbiteLinked_mul (backbiteLinked_two_three n) u

end Backbite
