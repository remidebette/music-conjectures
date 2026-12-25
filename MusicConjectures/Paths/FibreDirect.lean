module

public import MusicConjectures.Paths.FibreIndexEven

/-!
# Two steps equal to their own opposite: one step on some classes, the other step elsewhere

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative group `A` of `4 n` elements. `M` is the subgroup that `s - r`, `a` and `b` generate, and
`t` is its index. `s` and `r` go from a class modulo `M` to the same next class.

**`isHamiltonDecomposableInto_of_direct`**: let `i + j = t`. When `i s + j r` generates `M` with
`a + b`, `j s + i r` generates `M` with `a` and `b`, `n` is even and `n ≥ 6`, the edges split into
three Hamilton cycles.

One tour takes the step `r` on `j` of the `t` classes and `s` on the others; the second tour takes
the other step each time. After `t` steps the first one has moved by `i s + j r` and the second one
by `j s + i r`, whatever the place (`exists_direct`). So no square of the quotient needs to be
switched. The first tour closes at `a` or at `b`, and `FibreEven.lean` finishes.

Such tours, with one of two steps at each place, are those of W. T. Trotter and P. Erdős, *When the
Cartesian product of directed cycles is Hamiltonian*, J. Graph Theory 2 (1978) 137–142. The use made
of them here is our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {h : Fin 4}

/-- The first `j` classes modulo `M`, counted by the step `q`. -/
def Early (M : AddSubgroup A) (q : A) (j : ℕ) (x : A) : Prop :=
  ∃ l < j, (x : A ⧸ M) = l • (q : A ⧸ M)

/-- **A tour with one of two steps at each place**: `s₀` on the first `j` classes modulo `M` and
`s₁` on the `i` others. -/
theorem exists_direct [Finite A] {K M : AddSubgroup A} (hK : Fibre K a b) (KM : K ≤ M)
    {q s₀ s₁ : A} (e₀ : (s₀ : A ⧸ M) = q) (e₁ : (s₁ : A ⧸ M) = q) {i j m : ℕ}
    (order : addOrderOf (q : A ⧸ M) = i + j)
    (all : ∀ x : A ⧸ M, x ∈ AddSubgroup.zmultiples (q : A ⧸ M))
    (gen : ∀ y ∈ M, ∃ k : ℕ, ∃ v, y = k • (j • s₀ + i • s₁) + spot a b v)
    (close : m • (j • s₀ + i • s₁) = spot a b h) (card : Nat.card A = 4 * ((i + j) * m)) :
    ∃ (P : Equiv.Perm A) (f : ℕ → Fin 4 → A), Wheel a b ((i + j) * m) P f h ∧
      ∀ x, (Early M q j x → P x = x + s₀) ∧ (¬ Early M q j x → P x = x + s₁) := by
  classical
  have ha := hK.ha
  have hb := hK.hb
  have pos : 0 < (i + j) * m := by
    have : 0 < Nat.card A := Nat.card_pos
    omega
  have posm : 0 < m := Nat.pos_of_mul_pos_left pos
  have same : ∀ {x y : A}, (x : A ⧸ M) = y → (Early M q j x ↔ Early M q j y) := fun h => by
    rw [Early, Early, h]
  -- the two steps
  let δ : A → A := fun x => if Early M q j x then s₀ else s₁
  have δc : ∀ x, (δ x : A ⧸ M) = q := fun x => by
    simp only [δ]
    split_ifs
    exacts [e₀, e₁]
  have δe : ∀ {x y : A}, (x : A ⧸ M) = y → δ x = δ y := fun h => by simp only [δ, same h]
  have injective : Function.Injective fun x => x + δ x := fun x y e => by
    have h1 : (x : A ⧸ M) = y := by
      have h2 := congrArg (fun z : A => (z : A ⧸ M)) e
      simp only [QuotientAddGroup.mk_add, δc] at h2
      exact add_right_cancel h2
    have h2 : x + δ x = y + δ y := e
    rw [δe h1] at h2
    exact add_right_cancel h2
  let P : Equiv.Perm A := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 injective)
  have hP : ∀ x, P x = x + δ x := fun _ => rfl
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ M) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 (KM ((hK.mem _).2 ⟨v, rfl⟩))
  have comm : ∀ (l : ℕ) (x : A) v, (P ^ l) (x + spot a b v) = (P ^ l) x + spot a b v := by
    intro l
    induction l with
    | zero => exact fun _ _ => rfl
    | succ l ih =>
      intro x v
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hP, hP, δe (y := (P ^ l) x)]
      · abel
      · rw [QuotientAddGroup.mk_add, mk0, add_zero]
  -- the walk from a place of `M`, through all classes
  have walk : ∀ x ∈ M, ∀ l ≤ i + j, (P ^ l) x = x + (min l j • s₀ + (l - j) • s₁) := by
    intro x hx l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      have h2 : (((P ^ l) x : A) : A ⧸ M) = l • (q : A ⧸ M) := by
        rw [h1, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff x).2 hx, zero_add,
          QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, e₀, e₁,
          ← add_smul]
        congr 1
        omega
      have h3 : Early M q j ((P ^ l) x) ↔ l < j := by
        constructor
        · rintro ⟨l', h4, h5⟩
          rw [h2] at h5
          have := nsmul_injOn_Iio_addOrderOf (x := (q : A ⧸ M))
            (by rw [order]; exact Set.mem_Iio.2 (by omega))
            (by rw [order]; exact Set.mem_Iio.2 (by omega)) h5
          omega
        · exact fun h4 => ⟨l, h4, h2⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hP]
      simp only [δ, h3]
      split_ifs with h4
      · rw [h1, show min (l + 1) j = min l j + 1 by omega, show l + 1 - j = 0 by omega,
          show l - j = 0 by omega, succ_nsmul]
        abel
      · rw [h1, show min (l + 1) j = min l j by omega, show l + 1 - j = l - j + 1 by omega,
            succ_nsmul]
        abel
  set p := j • s₀ + i • s₁ with hp
  have zero : ∀ l : ℕ, l • (q : A ⧸ M) = 0 → (i + j) ∣ l := fun l h1 => by
    rw [← order]; exact addOrderOf_dvd_of_nsmul_eq_zero h1
  have pM : p ∈ M := by
    rw [← QuotientAddGroup.eq_zero_iff, hp, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.mk_nsmul, e₀, e₁, ← add_smul, add_comm j i, ← order,
          addOrderOf_nsmul_eq_zero]
  have turn : ∀ x ∈ M, ∀ k : ℕ, (P ^ ((i + j) * k)) x = x + k • p := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, add_comm ((i + j) * k), pow_add, Equiv.Perm.mul_apply, ih,
        walk _ (add_mem hx (nsmul_mem pM k)) _ le_rfl, show min (i + j) j = j by omega,
        show i + j - j = i by omega, succ_nsmul, add_assoc]
  let f : ℕ → Fin 4 → A := fun l k => (P ^ l) 0 + spot a b k
  have fturn : ∀ l k, f (l + (i + j) * m) k = f l (plus h k) := fun l k => by
    simp only [f]
    rw [pow_add, Equiv.Perm.mul_apply, turn 0 (zero_mem _), close, comm, spot_plus ha hb]
    abel
  have sur : Function.Surjective fun z : Fin ((i + j) * m) × Fin 4 => f z.1 z.2 := by
    -- first with any number of steps
    have any : ∀ z : A, ∃ l k, f l k = z := by
      intro z
      obtain ⟨l, hl, h1⟩ : ∃ l < i + j, (z : A ⧸ M) = l • (q : A ⧸ M) := by
        obtain ⟨l, hl, h1⟩ := (mem_zmultiples_iff_mem_range_addOrderOf.1 (all (z : A ⧸ M))) |>
          Finset.mem_image.1
        rw [Finset.mem_range, order] at hl
        exact ⟨l, hl, h1.symm⟩
      obtain ⟨y, hy⟩ := (P ^ l).surjective z
      have yM : y ∈ M := by
        have stepc : ∀ (l : ℕ) (x : A), (((P ^ l) x : A) : A ⧸ M) = x + l • (q : A ⧸ M) := by
          intro l x
          induction l with
          | zero => simp
          | succ l ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, hP, QuotientAddGroup.mk_add, δc, ih, succ_nsmul,
              add_assoc]
        have h2 := stepc l y
        rw [hy, h1] at h2
        rw [← QuotientAddGroup.eq_zero_iff]
        exact (right_eq_add.1 h2)
      obtain ⟨k, v, rfl⟩ := gen y yM
      refine ⟨l + (i + j) * k, v, ?_⟩
      simp only [f]
      rw [pow_add, Equiv.Perm.mul_apply, turn 0 (zero_mem _), zero_add, ← comm, hy]
    have less : ∀ l k, ∃ l' < (i + j) * m, ∃ k', f l' k' = f l k := by
      intro l
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        intro k
        rcases Nat.lt_or_ge l ((i + j) * m) with h1 | h1
        · exact ⟨l, h1, k, rfl⟩
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h1
          rw [fturn]
          exact ih l (by omega) _
    intro z
    obtain ⟨l, k, rfl⟩ := any z
    obtain ⟨l', h1, k', h2⟩ := less l k
    exact ⟨(⟨l', h1⟩, k'), h2⟩
  refine ⟨P, f, ⟨pos, ?_, fturn, fun l k => ?_, fun l k v => ?_⟩, fun x => ⟨fun h1 => ?_, fun h1 =>
      ?_⟩⟩
  · refine (Nat.bijective_iff_surjective_and_card _).2 ⟨sur, ?_⟩
    rw [card, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
  · simp only [f]
    have := comm 1 ((P ^ l) 0) k
    rw [pow_one] at this
    rw [this, ← Equiv.Perm.mul_apply, ← pow_succ']
  · simp only [f, spot_plus ha hb]
    abel
  · rw [hP]; simp only [δ, h1, ite_true]
  · rw [hP]; simp only [δ, h1, ite_false]

/-- **One step on `j` classes, the other one on `i` classes**: three Hamilton cycles, in a group of
`4 n` elements, `n` even and from 6. -/
theorem isHamiltonDecomposableInto_of_direct [Finite A] {s r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 4 * n) (even : n % 2 = 0) (large : 6 ≤ n) {i j : ℕ}
    (index : (AddSubgroup.closure {s - r, a, b}).index = i + j)
    (one : AddSubgroup.closure {i • s + j • r, a + b} = AddSubgroup.closure {s - r, a, b})
    (two : AddSubgroup.closure {j • s + i • r, a, b} = AddSubgroup.closure {s - r, a, b}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  classical
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  set M := AddSubgroup.closure {s - r, a, b} with hM
  have aM : a ∈ M := AddSubgroup.subset_closure (by simp)
  have bM : b ∈ M := AddSubgroup.subset_closure (by simp)
  have KM : K ≤ M := fun x hx => by
    obtain ⟨v, rfl⟩ := (hK.mem x).1 hx
    fin_cases v
    exacts [zero_mem _, aM, bM, add_mem aM bM]
  have rs : (r : A ⧸ M) = s := by
    rw [QuotientAddGroup.eq, neg_add_eq_sub]
    exact AddSubgroup.subset_closure (by simp)
  have all : ∀ x : A ⧸ M, x ∈ AddSubgroup.zmultiples (s : A ⧸ M) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have : AddSubgroup.closure {s, r, a, b} ≤
        (AddSubgroup.zmultiples (s : A ⧸ M)).comap (QuotientAddGroup.mk' M) := by
      rw [AddSubgroup.closure_le]
      have z : ∀ y ∈ M, ((y : A) : A ⧸ M) ∈ AddSubgroup.zmultiples (s : A ⧸ M) := fun y hy => by
        rw [(QuotientAddGroup.eq_zero_iff y).2 hy]
        exact zero_mem _
      intro y hy
      change (y : A ⧸ M) ∈ AddSubgroup.zmultiples (s : A ⧸ M)
      rcases hy with h1 | h1 | h1 | h1 <;> rw [h1]
      · exact AddSubgroup.mem_zmultiples _
      · rw [rs]
        exact AddSubgroup.mem_zmultiples _
      · exact z _ aM
      · exact z _ bM
    exact this (gen ▸ AddSubgroup.mem_top x)
  have order : addOrderOf (s : A ⧸ M) = i + j := by
    rw [← index]
    exact addOrderOf_eq_card_of_forall_mem_zmultiples all
  have cB := card_quotient hK card
  -- the places of `M`, and the number of rounds
  have rounds : ∀ p : A, AddSubgroup.closure {p, a, b} = M →
      (i + j) * addOrderOf (p : A ⧸ K) = n ∧ ∀ y ∈ M, ∃ k : ℕ, ∃ v, y = k • p + spot a b v := by
    intro p hp
    have e1 : M.map (QuotientAddGroup.mk' K) = AddSubgroup.zmultiples (p : A ⧸ K) := by
      have mk0 : ∀ v, QuotientAddGroup.mk' K (spot a b v) = 0 := fun v =>
        (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
      have k1 : QuotientAddGroup.mk' K a = 0 := mk0 1
      have k2 : QuotientAddGroup.mk' K b = 0 := mk0 2
      rw [← hp, AddMonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, k1, k2,
        Set.pair_eq_singleton, Set.pair_comm, AddSubgroup.closure_insert_zero,
        ← AddSubgroup.zmultiples_eq_closure]
      rfl
    have e2 : (AddSubgroup.zmultiples (p : A ⧸ K)).index = i + j := by
      rw [← e1, AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective K)
        (by rwa [QuotientAddGroup.ker_mk']), index]
    refine ⟨?_, fun y hy => ?_⟩
    · have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (p : A ⧸ K))
      rwa [Nat.card_zmultiples, e2, cB, mul_comm] at this
    · have h1 : (y : A ⧸ K) ∈ AddSubgroup.zmultiples (p : A ⧸ K) := e1 ▸ ⟨y, hy, rfl⟩
      obtain ⟨k, -, h2⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 h1)
      have h3 : ((k • p : A) : A ⧸ K) = y := h2
      obtain ⟨v, hv⟩ := (hK.mem _).1 (QuotientAddGroup.eq.1 h3)
      exact ⟨k, v, by rw [← hv, add_neg_cancel_left]⟩
  have one' : AddSubgroup.closure {i • s + j • r, a, b} = M := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [one ▸ AddSubgroup.subset_closure (by simp), aM, bM]
    · rw [← one, AddSubgroup.closure_le]
      have m1 : a ∈ AddSubgroup.closure {i • s + j • r, a, b} := AddSubgroup.subset_closure (by
          simp)
      have m2 : b ∈ AddSubgroup.closure {i • s + j • r, a, b} := AddSubgroup.subset_closure (by
          simp)
      rintro x (rfl | rfl)
      exacts [AddSubgroup.subset_closure (by simp), add_mem m1 m2]
  obtain ⟨n1, g1⟩ := rounds _ one'
  obtain ⟨n2, g2⟩ := rounds _ two
  obtain ⟨v, hv, ov⟩ := order_smul_odd (s := i • s + j • r) hK (one ▸ aM)
  obtain ⟨v', hv'⟩ : ∃ v, addOrderOf ((j • s + i • r : A) : A ⧸ K) • (j • s + i • r) = spot a b v :=
    (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_nsmul, addOrderOf_nsmul_eq_zero]))
  obtain ⟨P, f, W, hP⟩ := exists_direct (i := i) (j := j) (s₀ := r) (s₁ := s) hK KM rs rfl order all
    (by rwa [add_comm (j • r)]) (by rw [add_comm (j • r)]; exact hv) (by rw [n1, card])
  obtain ⟨P', g, W', hP'⟩ := exists_direct (i := i) (j := j) (s₀ := s) (s₁ := r) hK KM rfl rs order
    all g2 hv' (by rw [n2, card])
  rw [n1] at W
  rw [n2] at W'
  obtain ⟨Q, -, turn⟩ := exists_round ha hb W.bij fun l p => by
    change f l p = f l 0 + spot a b p
    rw [← W.add, plus_right_zero]
  -- the moves
  have fwd : ∀ x, (P x = x + r ∧ P' x = x + s) ∨ (P x = x + s ∧ P' x = x + r) := fun x => by
    by_cases h1 : Early M s j x
    exacts [Or.inl ⟨(hP x).1 h1, (hP' x).1 h1⟩, Or.inr ⟨(hP x).2 h1, (hP' x).2 h1⟩]
  have bwd : ∀ x, (P.symm x = x - r ∧ P'.symm x = x - s) ∨
      (P.symm x = x - s ∧ P'.symm x = x - r) := fun x => by
    have h2 : Early M s j (x - r) ↔ Early M s j (x - s) := by
      rw [Early, Early, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, rs]
    by_cases h1 : Early M s j (x - s)
    · refine Or.inl ⟨?_, ?_⟩ <;> rw [Equiv.symm_apply_eq]
      exacts [by rw [(hP _).1 (h2.2 h1), sub_add_cancel], by rw [(hP' _).1 h1, sub_add_cancel]]
    · refine Or.inr ⟨?_, ?_⟩ <;> rw [Equiv.symm_apply_eq]
      exacts [by rw [(hP _).2 h1, sub_add_cancel],
        by rw [(hP' _).2 fun h3 => h1 (h2.1 h3), sub_add_cancel]]
  have hG : ∀ x y, (circulantGraph {s, r, a, b}).Adj x y ↔ ∃ m, y = move ![P, P', Q] x m := by
    intro x y
    rw [adj_iff ha hb six]
    have e1 : (∃ t ∈ ({s, -s, r, -r} : Set A), y = x + t) ↔
        y = P x ∨ y = P' x ∨ y = P.symm x ∨ y = P'.symm x := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left,
        ← sub_eq_add_neg]
      rcases fwd x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases bwd x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h2, h3, h4] <;> tauto
    have e2 : (y = x + a ∨ y = x + b) ↔ y = Q x ∨ y = Q.symm x := by
      rcases turn x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact or_comm
    rw [e1, e2]
    constructor
    · rintro ((h1 | h1 | h1 | h1) | h1 | h1)
      exacts [⟨(0, true), h1⟩, ⟨(1, true), h1⟩, ⟨(0, false), h1⟩, ⟨(1, false), h1⟩,
        ⟨(2, true), h1⟩, ⟨(2, false), h1⟩]
    · rintro ⟨⟨l, d⟩, h1⟩
      fin_cases l <;> cases d
      exacts [Or.inl (Or.inr (Or.inr (Or.inl h1))), Or.inl (Or.inl h1),
        Or.inl (Or.inr (Or.inr (Or.inr h1))), Or.inl (Or.inr (Or.inl h1)), Or.inr (Or.inr h1),
        Or.inr (Or.inl h1)]
  have inj : ∀ x, Function.Injective (move ![P, P', Q] x) := by
    intro x
    have six_ : ∀ {m m' : Fin 2 × Bool}, m ≠ m' →
        (bif m.2 then ![s, r] m.1 else -![s, r] m.1) ≠
          bif m'.2 then ![s, r] m'.1 else -![s, r] m'.1 := fun h e => h (six.steps e)
    have q1 : s ≠ -s := six_ (m := (0, true)) (m' := (0, false)) (by decide)
    have q2 : r ≠ -r := six_ (m := (1, true)) (m' := (1, false)) (by decide)
    have q3 : s ≠ r := six_ (m := (0, true)) (m' := (1, true)) (by decide)
    have q4 : s ≠ -r := six_ (m := (0, true)) (m' := (1, false)) (by decide)
    have q5 : -s ≠ r := six_ (m := (0, false)) (m' := (1, true)) (by decide)
    have q6 : -s ≠ -r := six_ (m := (0, false)) (m' := (1, false)) (by decide)
    have ⟨a1, a2⟩ : s ≠ a ∧ -s ≠ a := six.left 0
    have ⟨a3, a4⟩ : r ≠ a ∧ -r ≠ a := six.left 1
    have ⟨b1, b2⟩ : s ≠ b ∧ -s ≠ b := six.right 0
    have ⟨b3, b4⟩ : r ≠ b ∧ -r ≠ b := six.right 1
    have all6 : [s, -s, r, -r, a, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨q1, q3, q4, a1, b1⟩, ⟨q5, q6, a2, b2⟩, ⟨q2, a3, b3⟩, ⟨a4, b4⟩, six.ne⟩
    have moved : ∀ l : List A, l.Perm [s, -s, r, -r, a, b] → (l.map (x + ·)).Nodup := fun l hl =>
      (hl.nodup_iff.2 all6).map (add_right_injective x)
    have nd : [P x, P' x, Q x, P.symm x, P'.symm x, Q.symm x].Nodup := by
      rcases fwd x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases bwd x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases turn x with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
        rw [h1, h2, h3, h4, h5, h6, sub_eq_add_neg, sub_eq_add_neg] <;>
        refine moved [_, _, _, _, _, _] (List.perm_iff_count.2 fun z => ?_) <;>
        simp only [List.count_cons, List.count_nil] <;> omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd
    obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8, c9⟩, ⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := nd
    rintro ⟨l, d⟩ ⟨l', d'⟩ e
    fin_cases l <;> fin_cases l' <;> cases d <;> cases d' <;>
      first
        | rfl
        | exact absurd e c1
        | exact absurd e.symm c1
        | exact absurd e c2
        | exact absurd e.symm c2
        | exact absurd e c3
        | exact absurd e.symm c3
        | exact absurd e c4
        | exact absurd e.symm c4
        | exact absurd e c5
        | exact absurd e.symm c5
        | exact absurd e c6
        | exact absurd e.symm c6
        | exact absurd e c7
        | exact absurd e.symm c7
        | exact absurd e c8
        | exact absurd e.symm c8
        | exact absurd e c9
        | exact absurd e.symm c9
        | exact absurd e d1
        | exact absurd e.symm d1
        | exact absurd e d2
        | exact absurd e.symm d2
        | exact absurd e d3
        | exact absurd e.symm d3
        | exact absurd e d4
        | exact absurd e.symm d4
        | exact absurd e d5
        | exact absurd e.symm d5
        | exact absurd e d6
        | exact absurd e.symm d6
  exact isHamiltonDecomposableInto_of_odd_shift W W' even large ov ha hb six.ne turn hG inj

end FibreSwitches
