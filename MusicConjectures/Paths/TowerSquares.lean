module

public import MusicConjectures.Paths.StackSquares

/-!
# Stacks of squares with gaps

`a`, `b = ν r a` and `c = ν r b` are places in three classes modulo the step `s`, as in
`StackSquares.lean`. There a stack has squares at heights in a row. Here some heights are left out,
two at a time: at each other height there is one square, which starts in the class of `a` or in that
of `b`.

* `tower s a b I h`: one square at each height of `I`.
* `Site`: no square touches the three classes at the heights of `I`.
* **`StepOne.exists_tower`**: the heights go two by two, and some of these pairs are left out. The
  other heights can all get a square so that `s` still makes one tour. Each run of pairs is a stack.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {ν : Fin 3 → Equiv.Perm A} {B : Fin 3 → Finset A}
  {r : Fin 3} {a b c : A}

/-- No square touches the three classes at the heights of `I`. -/
structure Site (s : A) (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A) (r : Fin 3) (a b c : A)
    (I : Finset ℕ) : Prop where
  comm : ∀ x, ν r (x + s) = ν r x + s
  ab : ν r a = b
  bc : ν r b = c
  nab : cls s a ≠ cls s b
  nac : cls s a ≠ cls s c
  nbc : cls s b ≠ cls s c
  lt : ∀ i ∈ I, i < addOrderOf s
  off : ∀ i ∈ I, Off ν B (a + i • s) ∧ Off ν B (b + i • s) ∧ Off ν B (c + i • s)

/-- One square at each height of `I`: in the class of `a` if `h i`, else in that of `b`. -/
def tower [DecidableEq A] (s a b : A) (I : Finset ℕ) (h : ℕ → Bool) : Finset A :=
  I.image fun i => (if h i then a else b) + i • s

variable {I : Finset ℕ} {h : ℕ → Bool}

theorem Site.next (W : Site s ν B r a b c I) (x : A) (i : ℕ) :
    ν r (x + i • s) = ν r x + i • s := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, ← add_assoc, W.comm, ih, add_assoc]

theorem Site.next_tower (W : Site s ν B r a b c I) (i : ℕ) :
    ν r ((if h i then a else b) + i • s) = (if h i then b else c) + i • s := by
  rw [W.next]; split_ifs <;> simp only [W.ab, W.bc]

theorem Site.mono {J : Finset ℕ} (W : Site s ν B r a b c I) (hJ : J ⊆ I) :
    Site s ν B r a b c J :=
  { W with lt := fun i hi => W.lt i (hJ hi), off := fun i hi => W.off i (hJ hi) }

variable [DecidableEq A]

theorem mem_tower {x : A} :
    x ∈ tower s a b I h ↔ ∃ i ∈ I, (if h i then a else b) + i • s = x := by simp [tower]

/-- What is off the squares and off the tower. -/
theorem Off.tower (W : Site s ν B r a b c I) {y : A} (o : Off ν B y)
    (far : ∀ i ∈ I, y ≠ a + i • s ∧ y ≠ b + i • s ∧ y ≠ c + i • s) :
    Off ν (put B r (tower s a b I h)) y := by
  intro r'
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rcases mem_put.1 h' with h5 | ⟨e5, h5⟩
  · exact (o r').1 h5
  · obtain ⟨i, hi, e⟩ := mem_tower.1 h5
    split_ifs at e
    exacts [(far i hi).1 e.symm, (far i hi).2.1 e.symm]
  · exact (o r').2 h5
  · obtain ⟨i, hi, e⟩ := mem_tower.1 h5
    rw [e5, Equiv.eq_symm_apply, W.next_tower] at e
    split_ifs at e
    exacts [(far i hi).2.1 e.symm, (far i hi).2.2 e.symm]

/-- The squares of a tower share no edge of `s` with others, nor with one another. -/
theorem Site.noShared (W : Site s ν B r a b c I) (ns : NoShared ν B) :
    NoShared ν (put B r (tower s a b I h)) := by
  have at1 : ∀ {x}, x ∈ tower s a b I h → Off ν B x ∧ Off ν B (ν r x) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_tower.1 hx
    obtain ⟨h1, h2, h3⟩ := W.off i hi
    rw [W.next_tower]
    split_ifs
    exacts [⟨h1, h2⟩, ⟨h2, h3⟩]
  intro r₁ r₂ x hx y hy
  rcases mem_put.1 hx with h1 | ⟨rfl, h1⟩ <;> rcases mem_put.1 hy with h2 | ⟨e2, h2⟩
  · exact ns r₁ r₂ x h1 y h2
  · obtain ⟨o1, o2⟩ := at1 h2
    refine ⟨fun e => absurd (e ▸ h1) (o1 r₁).1, fun e => ?_, fun e => ?_⟩
    · rw [e2] at e; exact (o2 r₁).1 (e ▸ h1)
    · rw [e2] at e
      exact absurd h1 (by have := (o2 r₁).2; rwa [← e, Equiv.symm_apply_apply] at this)
  · obtain ⟨o1, o2⟩ := at1 h1
    refine ⟨fun e => absurd (e ▸ h2) (o1 r₂).1, fun e => ?_, fun e => ?_⟩
    · have := (o1 r₂).2; rw [e, Equiv.symm_apply_apply] at this; exact this h2
    · exact absurd h2 (by have := (o2 r₂).2; rwa [e, Equiv.symm_apply_apply] at this)
  · subst e2
    refine ⟨fun _ => rfl, fun e => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_tower.1 h1
    obtain ⟨j, hj, rfl⟩ := mem_tower.1 h2
    rw [W.next_tower] at e
    have e' := congrArg (cls s) e
    simp only [cls_height] at e'
    by_cases k1 : h i <;> by_cases k2 : h j <;>
      simp only [k1, k2, ite_true, ite_false, Bool.false_eq_true] at e e'
    · exact W.nab e'
    · exact W.nac e'
    · have := height_inj (W.lt i hi) (W.lt j hj) e
      subst this; exact k1 k2
    · exact W.nbc e'

/-- The heights of the pairs before `n` that are not left out, from the height `δ`. -/
def twoByTwo (δ : ℕ) (φ : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range (δ + 2 * n)).filter fun i => δ ≤ i ∧ φ ((i - δ) / 2)

theorem mem_twoByTwo {δ n i : ℕ} {φ : ℕ → Bool} :
    i ∈ twoByTwo δ φ n ↔ i < δ + 2 * n ∧ δ ≤ i ∧ φ ((i - δ) / 2) := by simp [twoByTwo]

/-- **A stack with gaps leaves one tour of `s`.** -/
theorem StepOne.exists_tower [Finite A] (one : StepOne s ν B) (ns : NoShared ν B) {δ n : ℕ}
    {φ : ℕ → Bool} (lt : 2 * n < addOrderOf s) (W : Site s ν B r a b c (twoByTwo δ φ n)) :
    ∃ h : ℕ → Bool, StepOne s ν (put B r (tower s a b (twoByTwo δ φ n) h)) ∧
      ∀ i ∈ twoByTwo δ φ n, i + 1 ∈ twoByTwo δ φ n → h i ≠ h (i + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- the last run
    obtain ⟨u, un, run, start⟩ : ∃ u ≤ n, (∀ j, u ≤ j → j < n → φ j) ∧
        (u = 0 ∨ φ (u - 1) = false) := by
      have : ∃ u, u ≤ n ∧ ∀ j, u ≤ j → j < n → φ j := ⟨n, le_rfl, fun j h1 h2 => by omega⟩
      classical
      refine ⟨Nat.find this, (Nat.find_spec this).1, (Nat.find_spec this).2, ?_⟩
      by_contra hh
      rw [not_or, Bool.not_eq_false] at hh
      refine Nat.find_min this (m := Nat.find this - 1) (by omega)
        ⟨by have := (Nat.find_spec this).1; omega, fun j h1 h2 => ?_⟩
      by_cases e : j = Nat.find this - 1
      · rw [e]; exact hh.2
      · exact (Nat.find_spec this).2 j (by omega) h2
    have mono : ∀ {u'}, u' ≤ n → twoByTwo δ φ u' ⊆ twoByTwo δ φ n := fun h i hi => by
      rw [mem_twoByTwo] at hi ⊢; exact ⟨by omega, hi.2⟩
    by_cases u0 : u = n
    · rcases start with h0 | h0
      · -- no pair at all
        have e : twoByTwo δ φ n = ∅ := by
          ext i; rw [mem_twoByTwo]; simp only [Finset.notMem_empty, iff_false]; omega
        refine ⟨fun _ => false, ?_, by simp [e]⟩
        have : put B r (tower s a b (twoByTwo δ φ n) fun _ => false) = B := by
          funext r'; ext x; simp [mem_put, tower, e]
        rwa [this]
      · by_cases n0 : n = 0
        · subst n0
          have e : twoByTwo δ φ 0 = ∅ := by
            ext i; rw [mem_twoByTwo]; simp only [Finset.notMem_empty, iff_false]; omega
          refine ⟨fun _ => false, ?_, by simp [e]⟩
          have : put B r (tower s a b (twoByTwo δ φ 0) fun _ => false) = B := by
            funext r'; ext x; simp [mem_put, tower, e]
          rwa [this]
        · have e : twoByTwo δ φ n = twoByTwo δ φ (n - 1) := by
            ext i; rw [mem_twoByTwo, mem_twoByTwo]
            refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩
            by_contra hh
            rw [show (i - δ) / 2 = u - 1 by omega, h0] at h3
            exact absurd h3 (by decide)
          rw [e] at W ⊢
          exact ih (n - 1) (by omega) (by omega) W
    -- the pairs before the run, then the run
    obtain ⟨h, one1, alt⟩ := ih u (by omega) (by omega) (W.mono (mono un))
    have W1 := W.mono (mono un)
    have ns1 := W1.noShared (h := h) ns
    have inrun : ∀ i < 2 * (n - u), δ + 2 * u + i ∈ twoByTwo δ φ n := fun i hi =>
      mem_twoByTwo.2 ⟨by omega, by omega, run _ (by omega) (by omega)⟩
    have far : ∀ i < 2 * (n - u), ∀ j ∈ twoByTwo δ φ u, δ + 2 * u + i ≠ j := fun i hi j hj => by
      have := (mem_twoByTwo.1 hj).1; omega
    have ltm : ∀ i ∈ twoByTwo δ φ n, i < addOrderOf s := W.lt
    have sh : ∀ x : A, ∀ i : ℕ, x + (δ + 2 * u) • s + i • s = x + (δ + 2 * u + i) • s :=
      fun x i => by rw [add_smul _ i, add_assoc]
    have hij : ∀ {x y : A} {i j}, i < 2 * (n - u) → j ∈ twoByTwo δ φ u →
        (cls s x = cls s y → x = y) → x + (δ + 2 * u + i) • s ≠ y + j • s :=
      fun {x y i j} hi hj hc e => by
        have e' := hc (by simpa only [cls_height] using congrArg (cls s) e)
        subst e'
        exact far i hi j hj (height_inj (ltm _ (inrun i hi)) (ltm _ (mono un hj)) e)
    obtain ⟨ε, one2⟩ := one1.exists_stack ns1 (r := r) (a := a + (δ + 2 * u) • s)
      (b := b + (δ + 2 * u) • s) (c := c + (δ + 2 * u) • s) (k := 2 * (n - u)) (even_two_mul _)
      { comm := W.comm
        ab := by rw [W.next, W.ab]
        bc := by rw [W.next, W.bc]
        nab := by simpa only [cls_height] using W.nab
        nac := by simpa only [cls_height] using W.nac
        nbc := by simpa only [cls_height] using W.nbc
        lt := by omega
        off := fun i hi => by
          obtain ⟨o1, o2, o3⟩ := W.off _ (inrun i hi)
          simp only [sh]
          exact ⟨o1.tower W1 fun j hj => ⟨hij hi hj fun _ => rfl,
              hij hi hj fun e => absurd e W.nab, hij hi hj fun e => absurd e W.nac⟩,
            o2.tower W1 fun j hj => ⟨hij hi hj fun e => absurd e.symm W.nab,
              hij hi hj fun _ => rfl, hij hi hj fun e => absurd e W.nbc⟩,
            o3.tower W1 fun j hj => ⟨hij hi hj fun e => absurd e.symm W.nac,
              hij hi hj fun e => absurd e.symm W.nbc, hij hi hj fun _ => rfl⟩⟩ }
    let h' : ℕ → Bool := fun i => if i < δ + 2 * u then h i else decide (Even (i - (δ + 2 * u) + ε))
    refine ⟨h', ?_, fun i hi hi' => ?_⟩
    · convert one2 using 1
      funext r'
      ext x
      simp only [mem_put, mem_tower, mem_stack, level]
      rw [or_assoc, ← and_or_left]
      refine or_congr_right (and_congr_right fun _ => ⟨?_, ?_⟩)
      · rintro ⟨i, hi, rfl⟩
        by_cases hu : i < δ + 2 * u
        · exact Or.inl ⟨i, mem_twoByTwo.2 ⟨hu, (mem_twoByTwo.1 hi).2⟩, by simp [h', hu]⟩
        · have := (mem_twoByTwo.1 hi).1
          refine Or.inr ⟨i - (δ + 2 * u), by omega, ?_⟩
          simp only [h', hu, ite_false, decide_eq_true_eq]
          split_ifs <;> rw [sh, show δ + 2 * u + (i - (δ + 2 * u)) = i by omega]
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · have hu := (mem_twoByTwo.1 hi).1
          exact ⟨i, mono un hi, by simp [h', hu]⟩
        · refine ⟨δ + 2 * u + i, inrun i hi, ?_⟩
          have hu : ¬ δ + 2 * u + i < δ + 2 * u := by omega
          simp only [h', hu, ite_false, decide_eq_true_eq, show δ + 2 * u + i - (δ + 2 * u) = i by
            omega]
          split_ifs <;> rw [sh]
    · by_cases h1 : i + 1 < δ + 2 * u
      · have h2 : i < δ + 2 * u := by omega
        simp only [h', h1, h2, ite_true]
        exact alt i (mem_twoByTwo.2 ⟨h2, (mem_twoByTwo.1 hi).2⟩)
          (mem_twoByTwo.2 ⟨h1, (mem_twoByTwo.1 hi').2⟩)
      by_cases h2 : i < δ + 2 * u
      · obtain ⟨-, h3, h4⟩ := mem_twoByTwo.1 hi
        rcases start with h0 | h0
        · omega
        · rw [show (i - δ) / 2 = u - 1 by omega, h0] at h4
          exact absurd h4 (by decide)
      · simp only [h', h1, h2, ite_false, ne_eq, decide_eq_decide,
          show i + 1 - (δ + 2 * u) + ε = i - (δ + 2 * u) + ε + 1 by omega, Nat.even_add_one]
        tauto

end LiftedTours
