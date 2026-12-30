module

public import MusicConjectures.Paths.QuietSquares

/-!
# Squares that leave many quiet classes

A step `s` of a finite commutative group and a bundle of `g` closed tours through its classes. A
square exchanges two edges of the bundle for two edges of `s`. One square in each of `g - 1` classes
(`g` if `g` is odd), between different tours, leaves one tour of the bundle
(`Bundle.one_of_injOn`). The classes that are left are filled two at a time, with two squares that
have a place `b` in common, and this place can be chosen freely (`Strands.one_or_one`).

* `exists_fill_pair`: two more classes, with any place `b` between them.
* **`exists_many_quiet`**: in as many classes as one likes, all edges of `s` but the two at a chosen
  place `b` are in no square. `QuietSquares.lean` has two such classes, whatever the number of
  tours; here the number of classes grows with it, but `b` can be chosen.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {s : A} {ν : Equiv.Perm A}
  [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
  {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}

omit [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] in
theorem cls_sub_self (a : A) : cls s (a - s) = cls s a := by
  rw [← cls_add_self (s := s) (a - s), sub_add_cancel]

/-- **Two classes filled**: a square in the class `q` and one in the next, about the place `b`. -/
theorem exists_fill_pair [Finite A] (comm : ∀ x, ν (x + s) = ν x + s) (s0 : s ≠ 0) (s2 : s + s ≠ 0)
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (move : ∀ q, μ q ≠ q)
    {K : Finset (A ⧸ AddSubgroup.zmultiples s)} {x : A ⧸ AddSubgroup.zmultiples s → A}
    (hx : ∀ q, cls s (x q) = q) (one : One ν (sw s (K.image x))) {b : A}
    {q : A ⧸ AddSubgroup.zmultiples s} (hb : cls s b = μ q) (h1 : q ∉ K) (h2 : μ q ∉ K) :
    ∃ x' : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x' q) = q) ∧ (∀ q ∈ K, x' q = x q) ∧
      One ν (sw s ((insert q (insert (μ q) K)).image x')) ∧ (x' (μ q) = b ∨ x' (μ q) = b - s) ∧
      (ν (x' q) = b ∨ ν (x' q) = b - s) := by
  have out : ∀ {y}, cls s y ∉ K → y ∉ K.image x := fun {y} h h' => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h'
    rw [hx] at h; exact h hk
  obtain ⟨b₀, rfl⟩ := ν.surjective b
  have hb₀ : cls s b₀ = q := μ.injective (by rw [← hμ, hb])
  have sub : ∀ y, ν (y - s) = ν y - s := fun y => by
    rw [eq_sub_iff_add_eq, ← comm, sub_add_cancel]
  have wh : ∀ {y}, cls s y = q → Whole (sw s (K.image x)) y ∧ Whole (sw s (K.image x)) (ν y) :=
    fun {y} h => ⟨whole_of (out (by rwa [h])) (out (by rwa [cls_sub_self, h])),
      whole_of (out (by rwa [hμ, h])) (out (by rwa [cls_sub_self, hμ, h]))⟩
  have ca : cls s (b₀ - s) = q := by rw [cls_sub_self, hb₀]
  have cc : cls s (b₀ + s) = q := by rw [cls_add_self, hb₀]
  have ab : b₀ - s ≠ b₀ := fun h => s0 (sub_eq_self.1 h)
  have bc : b₀ ≠ b₀ + s := fun h => s0 (left_eq_add.1 h)
  have ac : b₀ - s ≠ b₀ + s := fun h => s2 (by
    rw [sub_eq_iff_eq_add, add_assoc] at h; exact left_eq_add.1 h)
  have free := free_image (E := K) s0 hx
  -- the places in the two classes
  have key : ∀ y y' : A, cls s y = q → cls s y' = μ q →
      One ν (exch (exch (sw s (K.image x)) y (y + s)) y' (y' + s)) →
      ∃ x' : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x' q) = q) ∧ (∀ q ∈ K, x' q = x q) ∧
        One ν (sw s ((insert q (insert (μ q) K)).image x')) ∧ x' (μ q) = y' ∧ x' q = y := by
    intro y y' hy hy' o
    let x' : A ⧸ AddSubgroup.zmultiples s → A := fun k => if k = q then y else
      if k = μ q then y' else x k
    have e1 : x' q = y := by simp [x']
    have e2 : x' (μ q) = y' := by simp [x', move]
    have e3 : ∀ k ∈ K, x' k = x k := fun k hk => by
      have : k ≠ q := fun h => h1 (h ▸ hk)
      have : k ≠ μ q := fun h => h2 (h ▸ hk)
      simp [x', *]
    have e4 : ∀ k, cls s (x' k) = k := fun k => by
      by_cases k1 : k = q
      · rw [k1, e1, hy]
      by_cases k2 : k = μ q
      · rw [k2, e2, hy']
      · simp [x', k1, k2, hx]
    refine ⟨x', e4, e3, ?_, e2, e1⟩
    have f := fun E => free_image (E := E) s0 e4
    have im : K.image x' = K.image x := Finset.image_congr e3
    have eq : (insert q (insert (μ q) K)).image x' = insert y' (insert y (K.image x)) := by
      rw [Finset.image_insert, Finset.image_insert, e1, e2, im, Finset.insert_comm]
    have f2 := f (insert q (insert (μ q) K))
    rw [eq] at f2 ⊢
    rwa [sw_insert f2, sw_insert (f2.mono (Finset.subset_insert _ _))]
  have swap : ∀ (σ : A × Bool → A × Bool) {u v : A}, u ≠ v → exch σ u v = exch σ v u := by
    intro σ u v h
    funext e
    unfold exch
    by_cases k1 : e.1 = u
    · have : e.1 ≠ v := fun h' => h (k1.symm.trans h')
      simp [k1, h]
    · simp [k1]
  rcases one_or_one (joining_sw free s0) one ab ac bc (wh ca) (wh hb₀) (wh cc)
    (fun y hy y' hy' h => by
      have c : ∀ {y}, y ∈ [b₀ - s, b₀, b₀ + s] → cls s y = q := fun {y} hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      exact move q (by have := congrArg (cls s) h; rwa [hμ, c hy, c hy'] at this)) with o | o
  · obtain ⟨x', x1, x2, x3, x4, x5⟩ := key (b₀ - s) (ν b₀) ca hb (by
      rw [sub_add_cancel, ← comm]; exact o)
    exact ⟨x', x1, x2, x3, Or.inl x4, Or.inr (by rw [x5, sub])⟩
  · obtain ⟨x', x1, x2, x3, x4, x5⟩ := key b₀ (ν b₀ - s) hb₀ (by rw [cls_sub_self, hb]) (by
      rw [sub_add_cancel, ← sub, swap _ bc, swap _ fun h => ab (ν.injective h)]; exact o)
    exact ⟨x', x1, x2, x3, Or.inr x4, Or.inl (by rw [x5])⟩

/-- **Many quiet classes.** A bundle of `g` tours through at least `2 n + g + 2` classes. There are
`n` classes such that for any choice of a place `b j` in each, there are squares that leave one tour
of the bundle and one of `s`, and no other edge of `s` in these classes than the two at `b j` is in
a square. -/
theorem exists_many_quiet [Finite A] [Fintype (A ⧸ AddSubgroup.zmultiples s)] {g : ℕ} [NeZero g]
    {L : A → ZMod g} (H : Bundle s ν g L) (hm : 3 ≤ addOrderOf s)
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (round : Round μ) (move : ∀ q, μ q ≠ q) {n : ℕ}
    (size : 2 * n + g + 2 ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s)) :
    ∃ q : Fin n → A ⧸ AddSubgroup.zmultiples s, Function.Injective q ∧
      ∀ b : Fin n → A, (∀ j, cls s (b j) = q j) → ∃ B : Finset A, Free s B ∧
        One ν (sw s B) ∧ NoShared (fun _ => ν) ![B, ∅, ∅] ∧ StepOne s (fun _ => ν) ![B, ∅, ∅] ∧
          ∀ j y, cls s y = q j → y ≠ b j → y + s ≠ b j → y ∉ B ∧ ν.symm y ∉ B := by
  classical
  have g0 := NeZero.pos g
  have s0 : s ≠ 0 := by rintro rfl; simp at hm
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2) (by rw [two_nsmul, h])
    have := Nat.le_of_dvd (by omega) this
    omega
  set D := Fintype.card (A ⧸ AddSubgroup.zmultiples s) with hD
  have q0 : A ⧸ AddSubgroup.zmultiples s := 0
  obtain ⟨idx, N⟩ := round.exists_numbered q0
  let e : ℕ → A ⧸ AddSubgroup.zmultiples s := fun j => μ^[j] q0
  have e1 : ∀ j, e (j + 1) = μ (e j) := fun j => Function.iterate_succ_apply' _ _ _
  have ie : ∀ j < D, idx (e j) = j := fun j => by
    induction j with
    | zero => exact fun _ => N.zero
    | succ j ih => intro h; rw [e1, N.succ _ (by rw [ih (by omega)]; exact h), ih (by omega)]
  have inj : ∀ {i j : ℕ}, i < D → j < D → e i = e j → i = j := fun {i j} h1 h2 h => by
    rw [← ie i h1, h, ie j h2]
  have ei : ∀ q, e (idx q) = q := fun q => N.inj (ie _ (N.lt q))
  -- `c` squares with different labels, and `R` pairs
  obtain ⟨c, hc, co⟩ : ∃ c, (c + 1 = g ∨ c = g ∧ Odd g) ∧ Odd c := by
    rcases Nat.even_or_odd g with h | h
    · exact ⟨g - 1, Or.inl (by omega), Nat.Even.sub_odd g0 h odd_one⟩
    · exact ⟨g, Or.inr ⟨rfl, h⟩, h⟩
  obtain ⟨R, hR⟩ : ∃ R, 2 * R + c + 1 = D ∧ Even D ∨ 2 * R + c = D ∧ Odd D := by
    rw [Nat.odd_iff] at co
    rcases Nat.even_or_odd D with h | h
    · have h' := Nat.even_iff.1 h
      exact ⟨(D - 1 - c) / 2, Or.inl ⟨by omega, h⟩⟩
    · have h' := Nat.odd_iff.1 h
      exact ⟨(D - c) / 2, Or.inr ⟨by omega, h⟩⟩
  have nR : n ≤ R := by omega
  let K : ℕ → Finset (A ⧸ AddSubgroup.zmultiples s) := fun i =>
    (Finset.range (2 * i) ∪ Finset.Ico (2 * R) (2 * R + c)).image e
  have mK : ∀ {i j}, i ≤ R → j < 2 * R → (e j ∈ K i ↔ j < 2 * i) := fun {i j} h1 h2 => by
    simp only [K, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨l, hl, h⟩
      have := inj (by omega) (by omega) h
      omega
    · exact fun h => ⟨j, Or.inl h, rfl⟩
  refine ⟨fun j => e (2 * j + 1), fun i j h => Fin.ext (by
    have := inj (by omega) (by omega) h; omega), fun b hb => ?_⟩
  let b' : ℕ → A := fun j => if h : j < n then b ⟨j, h⟩ else (e (2 * j + 1)).out
  have hb' : ∀ j, cls s (b' j) = μ (e (2 * j)) := fun j => by
    rw [← e1]
    simp only [b']
    split_ifs with h
    exacts [hb ⟨j, h⟩, Quotient.out_eq _]
  have main : ∀ i ≤ R, ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x q) = q) ∧
      One ν (sw s ((K i).image x)) ∧ ∀ j < i,
        (x (e (2 * j + 1)) = b' j ∨ x (e (2 * j + 1)) = b' j - s) ∧
          (ν (x (e (2 * j))) = b' j ∨ ν (x (e (2 * j))) = b' j - s) := by
    intro i
    induction i with
    | zero =>
      intro _
      choose x x1 x2 using fun q => exists_lift H q (idx q : ZMod g)
      have k0 : K 0 = (Finset.Ico (2 * R) (2 * R + c)).image e := by simp [K]
      have lab : Set.InjOn L ((K 0).image x : Finset A) := by
        intro u hu v hv h
        rw [Finset.mem_coe, k0, Finset.mem_image] at hu hv
        obtain ⟨_, hu, rfl⟩ := hu
        obtain ⟨_, hv, rfl⟩ := hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
        rw [Finset.mem_Ico] at hi hj
        rw [x2, x2, ie i (by omega), ie j (by omega), ZMod.natCast_eq_natCast_iff] at h
        have key : ∀ {i j : ℕ}, i ≤ j → j < i + g → i ≡ j [MOD g] → i = j := fun h1 h2 h => by
          have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h1).1 h) (by omega)
          omega
        rcases Nat.le_total i j with h1 | h1
        · rw [key h1 (by omega) h]
        · rw [key h1 (by omega) h.symm]
      have card : ((K 0).image x).card = c := by
        rw [Finset.card_image_of_injective _ fun q q' h => by rw [← x1 q, h, x1], k0,
          Finset.card_image_of_injOn, Nat.card_Ico]
        · omega
        · intro i hi j hj h
          rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
          exact inj (by omega) (by omega) h
      refine ⟨x, x1, ?_, fun j hj => by omega⟩
      rcases hc with hc | ⟨hc, odd⟩
      exacts [H.one_of_injOn s0 (free_image s0 x1) lab (by omega),
        H.one_of_full s0 (free_image s0 x1) lab (by omega) odd]
    | succ i ih =>
      intro hi
      obtain ⟨x, x1, one, old⟩ := ih (by omega)
      obtain ⟨x', y1, y2, y3, y4, y5⟩ := exists_fill_pair H.comm s0 s2 hμ move x1 one (hb' i)
        (fun h => by have := (mK (by omega) (by omega)).1 h; omega)
        (fun h => by rw [← e1] at h; have := (mK (by omega) (by omega)).1 h; omega)
      have eK : insert (e (2 * i)) (insert (μ (e (2 * i))) (K i)) = K (i + 1) := by
        rw [← e1]
        simp only [K]
        rw [← Finset.image_insert, ← Finset.image_insert]
        congr 1
        ext l
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [eK] at y3
      refine ⟨x', y1, y3, fun j hj => ?_⟩
      by_cases h : j = i
      · subst h; rw [e1]; exact ⟨y4, y5⟩
      · rw [y2 _ ((mK (by omega) (by omega)).2 (by omega)),
          y2 _ ((mK (by omega) (by omega)).2 (by omega))]
        exact old j (by omega)
  obtain ⟨x, x1, one, near⟩ := main R le_rfl
  have free := free_image (E := K R) s0 x1
  have far : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s := fun y z h =>
    move (cls s y) (by rw [← hμ, h, cls_shift])
  have touch : ∀ y ∈ (K R).image x, ν y ∉ (K R).image x := fun y hy hy' =>
    one.no_touch H.comm free far hy hy'
  have hK : K R = Finset.univ.erase (e (D - 1)) ∨ K R = Finset.univ ∧ Odd D := by
    rcases hR with ⟨h, -⟩ | ⟨h, odd⟩
    · left
      ext q
      rw [← ei q]
      have := N.lt q
      simp only [K, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_Ico,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨l, hl, h1⟩ h2
        have := inj (by omega) (by omega) (h1.trans h2)
        omega
      · intro h1
        have : idx q ≠ D - 1 := fun h' => h1 (by rw [h'])
        exact ⟨idx q, by omega, rfl⟩
    · refine Or.inr ⟨Finset.eq_univ_iff_forall.2 fun q => ?_, odd⟩
      have := N.lt q
      exact Finset.mem_image.2 ⟨idx q, by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega, ei q⟩
  refine ⟨(K R).image x, free, one, noShared_image touch,
    stepOne_image hμ round move x1 hK touch, fun j y hy n1 n2 => ?_⟩
  obtain ⟨h1, h2⟩ := near j (by omega)
  have bj : b' j = b j := by simp [b']
  rw [bj] at h1 h2
  have n3 : y ≠ b j - s := fun h => n2 (by rw [h, sub_add_cancel])
  constructor <;> intro h <;> obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
  · obtain rfl : q = e (2 * j + 1) := by rw [← x1 q, hq, hy]
    rcases h1 with h1 | h1 <;> rw [hq] at h1
    exacts [n1 h1, n3 h1]
  · obtain rfl : q = e (2 * j) := μ.injective (by
      have h3 : cls s y = e (2 * j + 1) := hy
      have h4 := hμ (x q)
      rw [x1, hq, Equiv.apply_symm_apply, h3, e1] at h4
      exact h4.symm)
    rcases h2 with h2 | h2 <;> rw [hq, Equiv.apply_symm_apply] at h2
    exacts [n1 h2, n3 h2]

end LiftedTours
