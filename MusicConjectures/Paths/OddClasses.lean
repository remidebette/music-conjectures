module

public import MusicConjectures.Paths.PairJoins
public import MusicConjectures.Paths.StrandRound

/-!
# An odd number of classes

The colours 0 and 1 are one tour in each class of a subgroup `H`, and the colours 2 and 3 one tour
in each class of a subgroup `K`. The step of the colour 3 goes through all classes of `H`, and the
steps of the colours 0 and 1 generate the classes of `K`, whose number is odd. Then trades make one
tour of each colour.

The colour 3 comes first. It joins its classes two joins at a time (`PairJoins.lean`), by trades
with the colour 0 or 1. As long as this colour has two joins or more left, each trade joins two of
its classes too. When it is one tour, the two trades are made near each other, and it stays one
tour. For this the number of joins it has left must be even, and one trade with each of the two
colours comes before if it is not. Then the colour 3 is one tour and joins what is left of the
colours 0 and 1, and at last these join the classes of the colour 2.

* `Tame`: tours told by functions, with a bound that no trade changes.
* `Tame.cross`, `Tame.twice`: the two kinds of trades.
* **`exists_one_of_odd`**: the theorem.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A : Type*} [AddCommGroup A] {G : SimpleGraph A} {s : Fin 4 → A}
  {N : Fin 4 → AddSubgroup A → ℕ} {R : Fin 4 → Set (A → Bool)} {i j : Fin 4} {H K M : AddSubgroup A}

/-- `Can` with a bound that the trades do not change. -/
def Tame (G : SimpleGraph A) (s : Fin 4 → A) (N : Fin 4 → AddSubgroup A → ℕ)
    (R : Fin 4 → Set (A → Bool)) : Prop :=
  ∃ n, ∃ d : Fin 4 → ℕ, Can G s n R ∧ (∀ t, (R t).ncard ≤ 2 ^ d t) ∧
    ∀ t M, n t M + 2 * ∑ t, d t ≤ N t M

/-- One value on all classes. -/
theorem said_const {D : Set (A ⧸ M → Bool)} (h : ∀ Y ∈ D, ∀ x x', Y x = Y x') {Z : A → Bool}
    (hZ : Z ∈ said (· ∈ D)) (x y : A) : Z x = Z y := by
  obtain ⟨Y, hY, e⟩ := hZ
  rw [e, e]
  exact h Y hY _ _

theorem said_flat {D : Set (A ⧸ M → Bool)} {Z : A → Bool} (hZ : Z ∈ said (· ∈ D)) (x : A) {l : A}
    (hl : l ∈ M) : Z (x + l) = Z x := by
  obtain ⟨Y, -, e⟩ := hZ
  rw [e, e, QuotientAddGroup.mk_add_of_mem x hl]

variable [DecidableEq A]

/-- **A trade that joins two classes for each of two colours.** The places are chosen on their
own. -/
theorem Tame.cross [Finite A] (T : Tame G s N R) (hs : Apart s) (top : H ⊔ K = ⊤)
    (room : 2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A)) (hij : i ≠ j)
    {D : Set (A ⧸ H → Bool)} {D' : Set (A ⧸ K → Bool)} (ei : R i = said (· ∈ D))
    (ej : R j = said (· ∈ D')) {u : A ⧸ H} {v : A ⧸ K} (h1 : ∃ Y ∈ D, Y u ≠ Y (u + (s j : A)))
    (h2 : ∃ Y ∈ D', Y v ≠ Y (v + (s i : A))) :
    ∃ R', Tame G s N R' ∧ R' i = said (· ∈ {Y ∈ D | Y u = Y (u + (s j : A))}) ∧
      R' j = said (· ∈ {Y ∈ D' | Y v = Y (v + (s i : A))}) ∧ ∀ t, t ≠ i → t ≠ j → R' t = R t := by
  obtain ⟨x, rfl, rfl⟩ : ∃ x : A, (x : A ⧸ H) = u ∧ (x : A ⧸ K) = v := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨p, hp, q, hq, h⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top (v - u))
    refine ⟨u + p, QuotientAddGroup.mk_add_of_mem u hp, ?_⟩
    have : v = u + p + q := by rw [add_assoc, h]; abel
    rw [this]
    exact (QuotientAddGroup.mk_add_of_mem _ hq).symm
  obtain ⟨n, d, C, cd, hn⟩ := T
  have s1 : ∃ Z ∈ R i, Z x ≠ Z (x + s j) := by
    obtain ⟨Y, hY, h⟩ := h1
    exact ⟨fun z => Y z, by rw [ei]; exact ⟨Y, hY, fun _ => rfl⟩, h⟩
  have s2 : ∃ Z ∈ R j, Z x ≠ Z (x + s i) := by
    obtain ⟨Y, hY, h⟩ := h2
    exact ⟨fun z => Y z, by rw [ej]; exact ⟨Y, hY, fun _ => rfl⟩, h⟩
  have C' := C.join hs hij (H ⊓ K) (fun Z hZ x l hl => said_flat (ei ▸ hZ) x hl.1)
    (fun Z hZ x l hl => said_flat (ej ▸ hZ) x hl.2) (by
      have h1 := hn i (H ⊓ K)
      have h2 := hn j (H ⊓ K)
      omega) s1 s2
  have ri : joined s R i j x i = {Z ∈ R i | Z x = Z (x + s j)} := by simp [joined]
  have rj : joined s R i j x j = {Z ∈ R j | Z x = Z (x + s i)} := by simp [joined, hij.symm]
  have rt : ∀ t, t ≠ i → t ≠ j → joined s R i j x t = R t := fun t h h' => by simp [joined, h, h']
  obtain ⟨ei', hi, ci⟩ := exists_half (fun _ h _ h' => C.xor h h') s1 (cd i) (C.const true)
  obtain ⟨ej', hj, cj⟩ := exists_half (fun _ h _ h' => C.xor h h') s2 (cd j) (C.const true)
  refine ⟨_, ⟨_, Function.update (Function.update d i ei') j ej', C', fun t => ?_,
    fun t M => ?_⟩, ?_, ?_, rt⟩
  · by_cases h : t = j
    · subst h; rw [Function.update_self, rj]; exact cj
    rw [Function.update_of_ne h]
    by_cases h' : t = i
    · subst h'; rw [Function.update_self, ri]; exact ci
    rw [Function.update_of_ne h', rt t h' h]
    exact cd t
  · have e1 := Finset.sum_update_of_mem (Finset.mem_univ j) (Function.update d i ei') ej'
    have e2 := Finset.add_sum_erase Finset.univ (Function.update d i ei') (Finset.mem_univ j)
    have e3 := Finset.sum_update_of_mem (Finset.mem_univ i) d ei'
    have e4 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    rw [Finset.sdiff_singleton_eq_erase] at e1 e3
    rw [Function.update_of_ne hij.symm] at e2
    have := hn t M
    omega
  · rw [ri, ei, said_and]; rfl
  · rw [rj, ej, said_and]; rfl

/-- **Two trades with a colour that is one tour**, along its step. -/
theorem Tame.twice [Finite A] (T : Tame G s N R) (hs : Apart s) (hij : i ≠ j) (mj : s j ∈ M)
    (room : 9 * N i M + 8 * N j M < Nat.card M) (one : ∀ Z ∈ R i, ∀ x y, Z x = Z y)
    {D : Set (A ⧸ M → Bool)} (ej : R j = said (· ∈ D)) {x : A ⧸ M}
    (h1 : ∃ Y ∈ D, Y x ≠ Y (x + (s i : A)))
    (h2 : ∃ Y ∈ D, Y x = Y (x + (s i : A)) ∧ Y (x + (s i : A)) ≠ Y (x + (s i : A) + (s i : A))) :
    ∃ R', Tame G s N R' ∧ R' j = said (· ∈ {Y ∈ D | Y x = Y (x + (s i : A)) ∧
      Y (x + (s i : A)) = Y (x + (s i : A) + (s i : A))}) ∧ ∀ t, t ≠ j → R' t = R t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨n, d, C, cd, hn⟩ := T
  have o1 : s i ∉ M := fun h => by
    obtain ⟨Y, -, h1⟩ := h1
    rw [(QuotientAddGroup.eq_zero_iff _).2 h, add_zero] at h1
    exact h1 rfl
  have o2 : (1 + 1) • s i ∉ M := fun h => by
    obtain ⟨Y, -, h2, h3⟩ := h2
    have : (s i : A ⧸ M) + (s i : A ⧸ M) = 0 := by
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
      rwa [add_smul, one_smul] at h
    rw [add_assoc, this, add_zero] at h3
    exact h3 h2.symm
  have s1 : ∃ Z ∈ R j, Z x ≠ Z (x + s i) := by
    obtain ⟨Y, hY, h⟩ := h1
    exact ⟨fun z => Y z, by rw [ej]; exact ⟨Y, hY, fun _ => rfl⟩, h⟩
  have s2 : ∃ Z ∈ closed s R i j x j, Z (x + 1 • s i) ≠ Z (x + 1 • s i + s i) := by
    obtain ⟨Y, hY, h, h'⟩ := h2
    rw [closed_self, one_smul]
    exact ⟨fun z => Y z, ⟨by rw [ej]; exact ⟨Y, hY, fun _ => rfl⟩, h⟩, h'⟩
  have flat : ∀ Z ∈ R j, ∀ x, ∀ l ∈ M, Z (x + l) = Z x := fun Z hZ x l hl =>
    said_flat (ej ▸ hZ) x hl
  have C' := C.pair hs hij hij mj mj flat flat one le_rfl
    (fun q h1 h2 => by obtain rfl : q = 1 := by omega
                       rwa [one_smul]) (fun _ => o2) (by
      have h1 := hn i M
      have h2 := hn j M
      omega) s1 s2 s1 s2
  rw [or_self] at C'
  have x1 : ∀ Z ∈ closed s R i j x j, ∀ Z' ∈ closed s R i j x j,
      (fun x => Z x ^^ Z' x) ∈ closed s R i j x j := by
    simp only [closed_self]
    exact fun Z hZ Z' hZ' => ⟨C.xor hZ.1 hZ'.1, by simp only [hZ.2, hZ'.2]⟩
  obtain ⟨e1, h3, c1⟩ := exists_half (fun _ h _ h' => C.xor h h') s1 (cd j) (C.const true)
  rw [← closed_self] at c1
  obtain ⟨e2, rfl, c2⟩ := exists_half x1 s2 c1 (by rw [closed_self]; exact ⟨C.const true, rfl⟩)
  have rt : ∀ t, t ≠ j → closed s (closed s R i j x) i j (x + 1 • s i) t = R t := fun t h => by
    rw [closed_ne h, closed_ne h]
  refine ⟨_, ⟨_, Function.update d j e2, C', fun t => ?_, fun t M => ?_⟩, ?_, rt⟩
  · by_cases h : t = j
    · subst h; rw [Function.update_self, closed_self]; exact c2
    · rw [Function.update_of_ne h, rt t h]; exact cd t
  · have e3 := Finset.sum_update_of_mem (Finset.mem_univ j) d e2
    have e4 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)
    rw [Finset.sdiff_singleton_eq_erase] at e3
    have := hn t M
    omega
  · rw [closed_self, closed_self, ej, said_and, said_and, one_smul]
    exact said_congr fun Y => and_assoc

/-! ### A path of classes -/

/-- The first `e` joins along `δ`. -/
def path {U : Type*} [AddCommGroup U] (δ : U) (e : ℕ) : Set (U → Bool) :=
  {Y | ∀ i < e, Y (i • δ) = Y ((i + 1) • δ)}

section Path

variable {U : Type*} [AddCommGroup U] {δ : U} {e : ℕ}

omit [DecidableEq A] in
theorem path_succ : path δ (e + 1) = {Y ∈ path δ e | Y (e • δ) = Y (e • δ + δ)} := by
  ext Y
  have : e • δ + δ = (e + 1) • δ := by rw [add_smul, one_smul]
  simp only [path, Set.mem_ofPred_eq, this]
  refine ⟨fun h => ⟨fun i hi => h i (by omega), h e (by omega)⟩, fun h i hi => ?_⟩
  rcases (by omega : i < e ∨ i = e) with h' | rfl
  exacts [h.1 i h', h.2]

theorem path_sep (h : e + 1 < addOrderOf δ) : ∃ Y ∈ path δ e, Y (e • δ) ≠ Y (e • δ + δ) := by
  classical
  refine ⟨fun w => decide (∃ i ≤ e, w = i • δ), fun i hi => ?_, ?_⟩
  · have h1 : ∃ i' ≤ e, i • δ = i' • δ := ⟨i, by omega, rfl⟩
    have h2 : ∃ i' ≤ e, (i + 1) • δ = i' • δ := ⟨i + 1, by omega, rfl⟩
    simp only [h1, h2]
  · have h1 : ∃ i' ≤ e, e • δ = i' • δ := ⟨e, le_rfl, rfl⟩
    have h2 : ¬ ∃ i' ≤ e, e • δ + δ = i' • δ := by
      rintro ⟨i, hi, h'⟩
      rw [← succ_nsmul] at h'
      have := nsmul_injOn_Iio_addOrderOf (x := δ) h (by simp only [Set.mem_Iio]; omega) h'
      omega
    simp only [h1, h2]
    decide

theorem path_const (gen : ∀ x, x ∈ AddSubgroup.zmultiples δ) [Finite U]
    (h : e + 1 = addOrderOf δ) {Y : U → Bool} (hY : Y ∈ path δ e) (x x' : U) : Y x = Y x' := by
  classical
  have key : ∀ i ≤ e, Y (i • δ) = Y 0 := by
    intro i
    induction i with
    | zero => intro _; rw [zero_smul]
    | succ i ih => intro hi; rw [← hY i (by omega), ih (by omega)]
  have all : ∀ x, Y x = Y 0 := fun x => by
    have := gen x
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at this
    obtain ⟨i, hi, rfl⟩ := this
    exact key i (by have := Finset.mem_range.1 hi; omega)
  exact (all x).trans (all x').symm

end Path

/-! ### The theorem -/

/-- **One tour of each colour.** -/
theorem exists_one_of_odd [Finite A] (hs : Apart s) (top : H ⊔ K = ⊤)
    (T : Tame G s N fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅)
    (m0 : s 0 ∈ H) (m1 : s 1 ∈ H) (m2 : s 2 ∈ K) (m3 : s 3 ∈ K) (o0 : s 0 ∉ K) (o1 : s 1 ∉ K)
    (genU : ∀ x : A ⧸ H, x ∈ AddSubgroup.zmultiples (s 3 : A ⧸ H))
    (genT : AddSubgroup.closure {(s 0 : A ⧸ K), (s 1 : A ⧸ K)} = ⊤) (odd : Odd K.index)
    (room : ∀ i, i = 0 ∨ i = 1 →
      2 * N i (H ⊓ K) + 2 * N 3 (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    (rH : ∀ i, i = 0 ∨ i = 1 → 9 * N 3 H + 8 * N i H < Nat.card H)
    (rK : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → 9 * N i K + 8 * N j K < Nat.card K) :
    ∃ κ : Sym2 A → Fin 4, Fair G κ ∧ ∀ i, EdgeColours.One G κ i := by
  classical
  set δ : A ⧸ H := (s 3 : A ⧸ H) with hδ
  set h := addOrderOf δ with hh
  have hpos : 0 < h := addOrderOf_pos δ
  have a0 : (s 0 : A ⧸ K) ≠ 0 := fun h => o0 ((QuotientAddGroup.eq_zero_iff _).1 h)
  have b0 : (s 1 : A ⧸ K) ≠ 0 := fun h => o1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  have n3 : ∀ {i : Fin 4}, i = 0 ∨ i = 1 → i ≠ 3 ∧ i ≠ 2 := by decide +revert
  have mH : ∀ {i : Fin 4}, i = 0 ∨ i = 1 → s i ∈ H := by rintro i (rfl | rfl); exacts [m0, m1]
  -- the colour 3
  let C : Set (A ⧸ K → Bool) → Prop := fun D => ∃ (R : Fin 4 → Set (A → Bool)) (e : Fin 4 → ℕ),
    Tame G s N R ∧ (∀ i, i = 0 ∨ i = 1 → R i = said (· ∈ path δ (e i)) ∧ e i < h ∧
      Even (h - 1 - e i)) ∧ R 2 = said (· ∈ (Set.univ : Set (A ⧸ K → Bool))) ∧ R 3 = said (· ∈ D)
  have moves : ∀ i, i = 0 ∨ i = 1 → Moves C (s i : A ⧸ K) := by
    rintro i hi D ⟨R, e, T, h01, h2, h3⟩ x s1 s2
    obtain ⟨r, he, ev⟩ := h01 i hi
    obtain ⟨n1, n2⟩ := n3 hi
    by_cases full : e i + 1 = h
    · obtain ⟨R', T', r3, rt⟩ := T.twice hs n1 m3 (rK i 3 hi (Or.inr rfl))
        (fun Z hZ => said_const (fun Y hY => path_const genU full hY) (r ▸ hZ)) h3 s1 s2
      exact ⟨R', e, T', fun i' hi' => by rw [rt _ (n3 hi').1]; exact h01 i' hi',
        (rt 2 (by decide)).trans h2, r3⟩
    · have he2 : e i + 2 < h := by
        obtain ⟨c, hc⟩ := ev
        omega
      obtain ⟨R₁, T₁, r1, r3, rt⟩ := T.cross hs top (room i hi) n1 r h3
        (path_sep (δ := δ) (e := e i) (by omega)) s1
      rw [← path_succ] at r1
      obtain ⟨R₂, T₂, q1, q3, qt⟩ := T₁.cross hs top (room i hi) n1 r1 r3
        (path_sep (δ := δ) (e := e i + 1) (by omega)) (by
          obtain ⟨Y, hY, k1, k2⟩ := s2
          exact ⟨Y, ⟨hY, k1⟩, k2⟩)
      rw [← path_succ] at q1
      refine ⟨R₂, Function.update e i (e i + 2), T₂, fun i' hi' => ?_, ?_, ?_⟩
      · by_cases h' : i' = i
        · subst h'
          rw [Function.update_self]
          refine ⟨q1, he2, ?_⟩
          obtain ⟨c, hc⟩ := ev
          exact ⟨c - 1, by omega⟩
        · rw [Function.update_of_ne h', qt _ h' (n3 hi').1, rt _ h' (n3 hi').1]
          exact h01 i' hi'
      · rw [qt 2 n2.symm (by decide), rt 2 n2.symm (by decide)]
        exact h2
      · rw [q3]
        exact said_congr fun Y => and_assoc
  have told0 : ∀ M : AddSubgroup A, told M ∅ = said (· ∈ (Set.univ : Set (A ⧸ M → Bool))) :=
    fun M => told_eq_said.trans (said_congr fun Y => by simp)
  have p0 : path δ 0 = Set.univ := by ext Y; simp [path]
  have start : C {Y | ∀ x x', Y x = Y x'} := by
    rcases Nat.even_or_odd h with ev | od
    · -- one trade with each of the colours 0 and 1
      obtain ⟨y, y0, y1, go⟩ := exists_join_all genT odd a0 b0 (moves 0 (Or.inl rfl))
        (moves 1 (Or.inr rfl))
      refine go ?_
      have h1 : 0 + 1 < h := by obtain ⟨c, hc⟩ := ev; omega
      obtain ⟨R₁, T₁, r0, r3, rt⟩ := T.cross hs top (room 0 (Or.inl rfl)) (i := 0) (j := 3)
        (by decide) (D := path δ 0) (D' := Set.univ) (by simp only [true_or, ite_true, told0, p0])
        (by simp [told0]) (path_sep h1) (v := 0) (by
          refine ⟨fun w => decide (w = 0), trivial, ?_⟩
          simp [a0])
      obtain ⟨R₂, T₂, q0, q3, qt⟩ := T₁.cross hs top (room 1 (Or.inr rfl)) (i := 1) (j := 3)
        (by decide) (D := path δ 0) (D' := _)
        (by rw [rt 1 (by decide) (by decide), p0]; simp [told0])
        r3 (path_sep h1) (v := y) (by
          refine ⟨fun w => decide (w = y), ⟨trivial, ?_⟩, ?_⟩
          · simp [y0.symm, y1.symm]
          · simp [b0])
      rw [← path_succ] at r0 q0
      refine ⟨R₂, fun _ => 1, T₂, ?_, ?_, ?_⟩
      · have ev' : Even (h - 1 - 1) := by
          obtain ⟨c, hc⟩ := ev
          exact ⟨c - 1, by omega⟩
        rintro i (rfl | rfl)
        · rw [qt 0 (by decide) (by decide)]
          exact ⟨r0, h1, ev'⟩
        · exact ⟨q0, h1, ev'⟩
      · rw [qt 2 (by decide) (by decide), rt 2 (by decide) (by decide)]
        simp [told0]
      · rw [q3]
        exact said_congr fun Y => by simp
    · refine join_all genT odd a0 b0 (moves 0 (Or.inl rfl)) (moves 1 (Or.inr rfl)) ?_
      refine ⟨_, fun _ => 0, T, fun i hi => ?_, by simp [told0], by simp [told0]⟩
      simp only [hi, ite_true, told0, p0, Nat.sub_zero, true_and]
      obtain ⟨c, hc⟩ := od
      exact ⟨by omega, c, by omega⟩
  -- the colour 3 joins what is left of the colours 0 and 1
  obtain ⟨R, e, T₀, h01, h2, h3⟩ := start
  have fill : ∀ i, i = 0 ∨ i = 1 → ∀ (c e : ℕ) (R : Fin 4 → Set (A → Bool)), h - 1 - e = c + c →
      e < h → Tame G s N R → R i = said (· ∈ path δ e) → (∀ Z ∈ R 3, ∀ x y, Z x = Z y) →
      ∃ R', Tame G s N R' ∧ (∀ Z ∈ R' i, ∀ x y, Z x = Z y) ∧ ∀ t, t ≠ i → R' t = R t := by
    intro i hi c
    induction c with
    | zero =>
      intro e R hc he T r _
      exact ⟨R, T, fun Z hZ => said_const (fun Y hY => path_const genU (by omega) hY) (r ▸ hZ),
        fun _ _ => rfl⟩
    | succ c ih =>
      intro e R hc he T r one
      have next := path_sep (δ := δ) (e := e + 1) (by omega)
      rw [path_succ] at next
      have e1 : (e + 1) • δ = e • δ + δ := by rw [add_smul, one_smul]
      obtain ⟨R₁, T₁, r1, rt⟩ := T.twice hs (n3 hi).1.symm (mH hi) (rH i hi) one r
        (path_sep (δ := δ) (e := e) (by omega)) (by
          obtain ⟨Y, ⟨hY, k1⟩, k2⟩ := next
          exact ⟨Y, hY, k1, by rwa [e1] at k2⟩)
      obtain ⟨R₂, T₂, q1, qt⟩ := ih (e + 2) R₁ (by omega) (by omega) T₁ (by
          rw [r1, path_succ, path_succ, e1]
          exact said_congr fun Y => and_assoc.symm) (by rwa [rt 3 (n3 hi).1.symm])
      exact ⟨R₂, T₂, q1, fun t ht => (qt t ht).trans (rt t ht)⟩
  have one3 : ∀ Z ∈ R 3, ∀ x y, Z x = Z y := fun Z hZ => said_const (fun Y hY => hY) (h3 ▸ hZ)
  obtain ⟨r0, l0, c0, hc0⟩ := h01 0 (Or.inl rfl)
  obtain ⟨r1, l1, c1, hc1⟩ := h01 1 (Or.inr rfl)
  obtain ⟨R₁, T₁, u0, ut⟩ := fill 0 (Or.inl rfl) c0 _ R hc0 l0 T₀ r0 one3
  obtain ⟨R₂, T₂, v1, vt⟩ := fill 1 (Or.inr rfl) c1 _ R₁ hc1 l1 T₁
    ((ut 1 (by decide)).trans r1) (by rwa [ut 3 (by decide)])
  -- the colour 2
  let C' : Set (A ⧸ K → Bool) → Prop := fun D => ∃ R : Fin 4 → Set (A → Bool),
    Tame G s N R ∧ (∀ i, i ≠ 2 → ∀ Z ∈ R i, ∀ x y, Z x = Z y) ∧ R 2 = said (· ∈ D)
  have moves' : ∀ i, i = 0 ∨ i = 1 → Moves C' (s i : A ⧸ K) := by
    rintro i hi D ⟨R, T, one, r2⟩ x s1 s2
    obtain ⟨R', T', r2', rt⟩ := T.twice hs (n3 hi).2 m2 (rK i 2 hi (Or.inl rfl)) 
      (one i (n3 hi).2) r2 s1 s2
    exact ⟨R', T', fun i' hi' => by rw [rt i' hi']; exact one i' hi', r2'⟩
  obtain ⟨R₃, ⟨n, d, C₃, -⟩, one, r2⟩ := join_all (C := C') genT odd a0 b0 (moves' 0 (Or.inl rfl))
    (moves' 1 (Or.inr rfl)) ⟨R₂, T₂, by
      intro i hi
      fin_cases i
      · change ∀ Z ∈ R₂ 0, _
        rwa [vt 0 (by decide)]
      · exact v1
      · exact absurd rfl hi
      · change ∀ Z ∈ R₂ 3, _
        rwa [vt 3 (by decide), ut 3 (by decide)], by
      rw [vt 2 (by decide), ut 2 (by decide), h2]⟩
  refine C₃.one fun i => ?_
  by_cases hi : i = 2
  · subst hi
    exact fun Z hZ => said_const (fun Y hY => hY) (r2 ▸ hZ)
  · exact one i hi

end HostLayers
