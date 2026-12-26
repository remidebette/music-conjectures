module

public import MusicConjectures.Paths.FibreOdd
public import MusicConjectures.Paths.LiftedOddStep

/-!
# Two steps equal to their own opposite: a step of odd index with `a + b`

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`. They generate a
finite commutative group `A` of `4 n` elements. `K` is `0`, `a`, `b`, `a + b`.

**`isHamiltonDecomposableInto_of_index_odd`**: when `s` and `a + b` generate a subgroup of odd
index, twice `s` and twice `r` are not in `K`, and `n ≥ 6`, the edges split into three Hamilton
cycles.

The method is that of `FibreOdd.lean`: two Hamilton cycles of the quotient by `K` are lifted, and
switches along the fibres join the lifts. For `n` even the run has an even number `m` of switches.

* `Wheel.Keeps.one_long_even`: such a run leaves the tour in one piece, for any labels, when the
  tour closes at `a` or at `b`.
* `odd_shift`: the first tour does close there. Label the group modulo 2 so that `a` and `b` change
  the label. If the tour closed at `0` or `a + b`, some labelling would be constant along it. Its
  changes along `s` would then come in equal pairs, two for each switched square of the quotient, and
  add up to 0. But they add up to 1 round each coset of the multiples of `s`, and the number of
  cosets is odd. This is the count of `LiftedOddStep.lean`.

The method is our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection Wheel ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n m : ℕ} {P : Equiv.Perm A}
  {f : ℕ → Fin 4 → A} {h : Fin 4}

/-- The ends of a run of an even number of switches, and the four places of the first fibre. -/
theorem even_table : ∀ (u : Fin 4 → Bool) (h : Fin 4) (x y : Bool),
    (label true h ^^ label false h) = true → u (cell true x) = u (cell false x) →
    (∀ z, u (plus h (cell (!y) z)) = u (cell (z ^^ x ^^ y) (!x))) →
    u (plus h (cell y true)) = u (plus h (cell y false)) → ∀ k, u k = u (cell false x) := by
  decide +kernel

variable {W : Wheel a b n P f h} {F : A → Bool}

/-- **A run of an even number of switches leaves the tour in one piece** when the tour closes at `a`
or at `b`, whatever the labels are. -/
theorem Wheel.Keeps.one_long_even {τ : ℕ → Bool} (K : W.Keeps (run m τ) F) (hm : m ≤ n) (m0 : 0 < m)
    (even : m % 2 = 0) (hh : (label true h ^^ label false h) = true) (z z' : A) : F z = F z' := by
  obtain ⟨h1, h2, h3⟩ := K.run_state hm (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega, show decide ((m - 1) % 2 = 1) = true by simp; omega] at h1 h2
  have far : ∀ i, m ≤ i → i ≤ n → ∀ k, F (f i k) = F (f m k) := fun i h4 h5 k =>
    K.walk h4 h5 fun l h6 _ t => by
      simp only [run, decide_eq_false_iff_not, not_and]
      omega
  have close : ∀ k, F (f m k) = F (f 0 (plus h k)) := fun k => by
    rw [← far n hm le_rfl, ← W.turn, Nat.zero_add]
  have cup : F (f 0 (cell true (τ 0))) = F (f 0 (cell false (τ 0))) := by
    have := K.low_at (i := 0) W.pos (t := false) (k := cell true (τ 0))
      (by simp [run, label_cell]; omega)
    rw [← this]
    congr 2
    cases τ 0 <;> decide
  have all := even_table (fun k => F (f 0 k)) h (τ 0) (τ (m - 1)) hh cup
    (fun z => (close _).symm.trans (h1 z))
    ((close _).symm.trans ((h2 true false).trans (close _)))
  have base : ∀ i ≤ n, ∀ k, F (f i k) = F (f 0 (cell false (τ 0))) := by
    intro i hi k
    rcases Nat.lt_or_ge (m - 1) i with h4 | h4
    · rw [far i (by omega) hi, close]
      exact all _
    · rcases h3 i h4 k with ⟨x, e⟩ | e
      exacts [e.trans (all _), e]
  obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
  obtain ⟨j, hj, l, rfl⟩ := W.exists_at z'
  rw [base i hi.le, base j hj.le]

/-- A tour that closes at `0` or `a + b` has a labelling modulo 2 that is constant along it and
changes with `a` and with `b`. -/
theorem Wheel.exists_mark (W : Wheel a b n P f h) (hh : (label true h ^^ label false h) = false) :
    ∃ u : A → Bool, (∀ z, u (P z) = u z) ∧
      ∀ z v, u (z + spot a b v) = (u z ^^ (label true v ^^ label false v)) := by
  let E := Equiv.ofBijective _ W.bij
  let u : A → Bool := fun z => label true (E.symm z).2 ^^ label false (E.symm z).2
  have at_ : ∀ i < n, ∀ k, u (f i k) = (label true k ^^ label false k) := fun i hi k => by
    have : E.symm (f i k) = (⟨i, hi⟩, k) := E.symm_apply_eq.2 rfl
    simp [u, this]
  refine ⟨u, fun z => ?_, fun z v => ?_⟩
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [W.step, at_ i hi]
    rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · exact at_ _ h1 k
    · rw [show i + 1 = 0 + n by omega, W.turn, at_ 0 W.pos, label_plus, label_plus]
      revert hh
      generalize label true h = x
      generalize label false h = y
      generalize label true k = x'
      generalize label false k = y'
      revert x y x' y'
      decide
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rw [← W.add, at_ i hi, at_ i hi, label_plus, label_plus]
    generalize label true v = x
    generalize label false v = y
    generalize label true k = x'
    generalize label false k = y'
    revert x y x' y'
    decide

/-- **The shift of the first tour**, for any switches in the quotient: `a` or `b`, when the
multiples of `s` modulo `K` have odd index and come back at `a` or `b`. -/
theorem odd_shift [Finite A] {K : AddSubgroup A} {s r : A} (hK : Fibre K a b)
    (st : Steps (s : A ⧸ K) (r : A ⧸ K)) {S : Set (A ⧸ K)} (V : Valid (s : A ⧸ K) (r : A ⧸ K) S)
    (W : Wheel a b n P f h)
    (all : ∀ z : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
      (switched (s : A ⧸ K) (r : A ⧸ K) S).Adj (z : A ⧸ K) ((z + t : A) : A ⧸ K) →
        z + t = P z ∨ z + t = P.symm z)
    (idx : (AddSubgroup.zmultiples (s : A ⧸ K)).index % 2 = 1) {v : Fin 4}
    (hv : addOrderOf (s : A ⧸ K) • s = spot a b v) (ov : (label true v ^^ label false v) = true) :
    (label true h ^^ label false h) = true := by
  classical
  by_contra hh
  obtain ⟨u, hu, hk⟩ := W.exists_mark (Bool.eq_false_iff.2 hh)
  have hu' : ∀ z, u (P.symm z) = u z := fun z => by
    rw [← hu (P.symm z), Equiv.apply_symm_apply]
  let φ : A → ZMod 2 := fun z => bif u z then 1 else 0
  have φK : ∀ z k, k ∈ K → ∀ t, φ (z + k + t) - φ (z + k) = φ (z + t) - φ z := by
    intro z k hk' t
    obtain ⟨w, rfl⟩ := (hK.mem k).1 hk'
    simp only [φ]
    rw [add_right_comm, hk, hk]
    generalize u (z + t) = x
    generalize u z = y
    generalize (label true w ^^ label false w) = c
    revert x y c
    decide
  let D : A ⧸ K → ZMod 2 := fun x => φ (x.out + s) - φ x.out
  have Dv : ∀ x : A, D (x : A ⧸ K) = φ (x + s) - φ x := by
    intro x
    have h1 : -x + ((x : A ⧸ K)).out ∈ K := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _).symm
    have := φK x _ h1 s
    rwa [add_neg_cancel_left] at this
  have const : ∀ x : A, ∀ t ∈ ({s, -s, r, -r} : Set A),
      (switched (s : A ⧸ K) (r : A ⧸ K) S).Adj (x : A ⧸ K) ((x + t : A) : A ⧸ K) →
        φ (x + t) = φ x := by
    intro x t ht h1
    simp only [φ]
    rcases all x t ht h1 with e | e <;> rw [e]
    · rw [hu]
    · rw [hu']
  have := Fintype.ofFinite (A ⧸ K)
  have s0 : ∑ x, D x = 0 := by
    refine LiftedTours.sum_eq_zero_of_switched V (fun x h1 h2 => ?_) fun x h1 => ?_
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [Dv, const x s (by simp) (adj_left st h1 h2), sub_self]
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      change D ((x + r : A) : A ⧸ K) = D (x : A ⧸ K)
      rw [Dv, Dv, const x r (by simp) (adj_right st (Or.inl h1)), add_right_comm,
        const (x + s) r (by simp)]
      exact adj_right st (Or.inr (by
        change (x : A ⧸ K) + (s : A ⧸ K) - (s : A ⧸ K) ∈ S; rwa [add_sub_cancel_right]))
  have s1 := LiftedTours.sum_eq_index (a := (s : A ⧸ K)) (F := D) fun x => ?_
  · rw [s0] at s1
    have h2 := (ZMod.natCast_eq_zero_iff _ 2).1 s1.symm
    omega
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have tele : ∀ k : ℕ, ∑ j ∈ Finset.range k, D ((x : A ⧸ K) + (j : ℤ) • (s : A ⧸ K)) =
        φ (x + k • s) - φ x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change _ + D ((x + (k : ℤ) • s : A) : A ⧸ K) = _
        rw [Dv, natCast_zsmul, add_assoc, ← succ_nsmul]
        ring
    refine (tele _).trans ?_
    rw [hv]
    simp only [φ, hk, ov]
    cases u x <;> decide

/-- When `a` is a sum of steps `±s` and `a + b`, the first multiple of `s` in `K` is `a` or `b`. -/
theorem order_smul_odd {K : AddSubgroup A} {s : A} (hK : Fibre K a b)
    (mem : a ∈ AddSubgroup.closure {s, a + b}) :
    ∃ v, addOrderOf (s : A ⧸ K) • s = spot a b v ∧ (label true v ^^ label false v) = true := by
  have ha := hK.ha
  have hb := hK.hb
  have a0 : a ≠ 0 := fun h => absurd (hK.inj (a₁ := 1) (a₂ := 0) h) (by decide)
  have b0 : b ≠ 0 := fun h => absurd (hK.inj (a₁ := 2) (a₂ := 0) h) (by decide)
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  obtain ⟨j, e, h1⟩ := AddSubgroup.mem_closure_pair.1 mem
  have two : (a + b) + (a + b) = 0 := by rw [add_add_add_comm, ha, hb, add_zero]
  have h2 : j • s = a ∨ j • s = b := by
    rcases Int.even_or_odd' e with ⟨q, rfl | rfl⟩
    · left
      rwa [mul_comm, mul_smul, two_smul, two, smul_zero, add_zero] at h1
    · right
      rw [add_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add, one_smul] at h1
      have h3 : j • s = a - (a + b) := eq_sub_of_add_eq h1
      rw [h3, sub_add_cancel_left]
      exact neg_eq_of_add_eq_zero_left hb
  -- so the first multiple of `s` in `K` is not `0` or `a + b`
  have h3 : ((addOrderOf (s : A ⧸ K) • s : A) : A ⧸ K) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, addOrderOf_nsmul_eq_zero]
  obtain ⟨v, hv⟩ := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff _).1 h3)
  refine ⟨v, hv, ?_⟩
  obtain ⟨q, rfl⟩ : (addOrderOf (s : A ⧸ K) : ℤ) ∣ j := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul]
    rcases h2 with h2 | h2 <;> rw [h2]
    exacts [mk0 1, mk0 2]
  rw [mul_comm, mul_smul, natCast_zsmul, hv] at h2
  have ab0 : a + b ≠ 0 := fun h => absurd (hK.inj (a₁ := 3) (a₂ := 0) h) (by decide)
  have aba : a + b ≠ a := fun h => b0 (by simpa using h)
  have abb : a + b ≠ b := fun h => a0 (by simpa using h)
  have mult : ∀ x : A, x + x = 0 → q • x = 0 ∨ q • x = x := by
    intro x hx
    rcases Int.even_or_odd' q with ⟨p, rfl | rfl⟩
    · exact Or.inl (by rw [mul_comm, mul_smul, two_smul, hx, smul_zero])
    · exact Or.inr (by rw [add_smul, mul_comm, mul_smul, two_smul, hx, smul_zero, zero_add,
        one_smul])
  fin_cases v
  · change q • (0 : A) = a ∨ q • (0 : A) = b at h2
    rw [smul_zero] at h2
    exact (h2.elim (fun h => a0 h.symm) fun h => b0 h.symm).elim
  · decide
  · decide
  · change q • (a + b) = a ∨ q • (a + b) = b at h2
    rcases mult _ two with h4 | h4 <;> rw [h4] at h2
    · exact (h2.elim (fun h => a0 h.symm) fun h => b0 h.symm).elim
    · exact (h2.elim aba abb).elim

/-- When `s` and `a + b` generate a subgroup of odd index, the multiples of `s` modulo `K` have odd
index, and come back at `a` or `b`. -/
theorem index_class [Finite A] {K : AddSubgroup A} {s : A} (hK : Fibre K a b)
    (idx : (AddSubgroup.closure {s, a + b}).index % 2 = 1) :
    (AddSubgroup.zmultiples (s : A ⧸ K)).index % 2 = 1 ∧
      ∃ v, addOrderOf (s : A ⧸ K) • s = spot a b v ∧ (label true v ^^ label false v) = true := by
  have ha := hK.ha
  have mk0 : ∀ v, ((spot a b v : A) : A ⧸ K) = 0 := fun v =>
    (QuotientAddGroup.eq_zero_iff _).2 ((hK.mem _).2 ⟨v, rfl⟩)
  constructor
  · have h1 := AddSubgroup.index_map_dvd (AddSubgroup.closure {s, a + b})
      (f := QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective _)
    rw [AddMonoidHom.map_closure, Set.image_pair] at h1
    have h2 : (QuotientAddGroup.mk' K) (a + b) = 0 := mk0 3
    rw [h2, Set.pair_comm, AddSubgroup.closure_insert_zero, ← AddSubgroup.zmultiples_eq_closure]
      at h1
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 idx).of_dvd_nat h1)
  -- `a` is `j s` or `j s + a + b`
  have mem : a ∈ AddSubgroup.closure {s, a + b} := by
    have h1 : addOrderOf (a : A ⧸ AddSubgroup.closure {s, a + b}) ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero (by
        rw [← QuotientAddGroup.mk_nsmul, two_nsmul, ha, QuotientAddGroup.mk_zero])
    have h2 : addOrderOf (a : A ⧸ AddSubgroup.closure {s, a + b}) ∣
        (AddSubgroup.closure {s, a + b}).index := addOrderOf_dvd_natCard _
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h3 | h3
    · exact (QuotientAddGroup.eq_zero_iff a).1 (AddMonoid.addOrderOf_eq_one_iff.1 h3)
    · rw [h3] at h2
      omega
  exact order_smul_odd hK mem

/-- **Two steps equal to their own opposite, and a step of odd index with `a + b`**: three Hamilton
cycles, in a group of `4 n` elements, `n` from 6. -/
theorem isHamiltonDecomposableInto_of_index_odd [Finite A] {s r : A} (ha : a + a = 0)
    (hb : b + b = 0) (six : Apart ![s, r] a b) (gen : AddSubgroup.closure {s, r, a, b} = ⊤)
    (card : Nat.card A = 4 * n) (large : 6 ≤ n) (hs : ∀ v, s + s ≠ spot a b v)
    (hr : ∀ v, r + r ≠ spot a b v) (idx : (AddSubgroup.closure {s, a + b}).index % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  swap
  · exact isHamiltonDecomposableInto_of_odd ha hb six gen card odd (by omega)
  let K := fibreGroup ha hb
  have hK : Fibre K a b := fibre_fibreGroup ha hb six.a0 six.b0 six.ne
  by_cases c1 : (s : A ⧸ K) = r
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inl c1)
  by_cases c2 : (s : A ⧸ K) + r = 0
  · exact isHamiltonDecomposableInto_of_class ha hb six gen (by omega) (Or.inr c2)
  have twice : ∀ t : A, (∀ v, t + t ≠ spot a b v) → (t : A ⧸ K) + t ≠ 0 := fun t ht h1 => by
    obtain ⟨v, hv⟩ := (hK.mem _).1 ((QuotientAddGroup.eq_zero_iff (t + t)).1 h1)
    exact ht v hv
  have st : Steps (s : A ⧸ K) (r : A ⧸ K) := ⟨twice s hs, twice r hr, c1, c2⟩
  obtain ⟨S, P, P', Q, f, g, h, h', V, W, W', add, add', turn, hG, inj, all⟩ :=
    exists_wheels hK six gen st card (by omega)
  obtain ⟨o, v, hv, ov⟩ := index_class hK idx
  have hh := odd_shift hK st V W all o hv ov
  by_cases c0 : h' = 0
  · obtain ⟨τ, D, B, -, second⟩ := exists_three W W' large c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb six.ne add add' turn hG inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second
  · obtain ⟨τ, D, B, -, second⟩ := exists_one W W' (by omega) c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb six.ne add add' turn hG inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second

end FibreSwitches
