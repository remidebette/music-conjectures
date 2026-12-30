module

public import MusicConjectures.Paths.StrandWeb
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Two colours join the classes of a line

Two colours, 2 and 3, stay in the classes of a subgroup `M`; two others, 0 and 1, are one tour each,
and their steps `s 0`, `s 1` go from class to class. With trades two at a time (`Can.pair`) the
colours 2 and 3 join the classes, and 0 and 1 stay one tour each.

The tours of a colour are told by the set `R` of the functions that take one value on each
(`Tours`). Each join halves the number of these functions, which bounds the number of trades
(`Within`).

* **`State.line`**: if the two colours give the same functions on a line `x`, `x + s i`,
  `x + 2 s i`, …, they join all its classes.
* **`State.all`**: if they give the same functions, and the steps and `M` generate the group, both
  become one tour.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {G : SimpleGraph A} {s : Fin 4 → A}
  {M : AddSubgroup A} {N : Fin 4 → AddSubgroup A → ℕ}
  {R : Fin 4 → Set (A → Bool)} {i j : Fin 4} {x y : A}

omit [AddCommGroup A] [DecidableEq A] in
/-- **A join halves the number of functions.** -/
theorem two_mul_ncard [Finite A] {S : Set (A → Bool)}
    (xor : ∀ Z ∈ S, ∀ Z' ∈ S, (fun x => Z x ^^ Z' x) ∈ S) (sep : ∃ Z ∈ S, Z x ≠ Z y) :
    2 * {Z ∈ S | Z x = Z y}.ncard ≤ S.ncard := by
  obtain ⟨Z₀, h0, ne⟩ := sep
  have h1 : {Z ∈ S | Z x = Z y}.ncard ≤ {Z ∈ S | Z x ≠ Z y}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun Z x => Z x ^^ Z₀ x) ?_ ?_
    · rintro Z ⟨h, e⟩
      refine ⟨xor Z h Z₀ h0, ?_⟩
      simp only [e, ne_eq, Bool.xor_right_inj]
      exact ne
    · intro Z _ Z' _ h
      funext v
      have := congrFun h v
      simpa using this
  have h2 : {Z ∈ S | Z x = Z y} ∪ {Z ∈ S | Z x ≠ Z y} = S := by
    ext Z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have h3 : Disjoint {Z ∈ S | Z x = Z y} {Z ∈ S | Z x ≠ Z y} :=
    Set.disjoint_left.2 fun Z h h' => h'.2 h.2
  have h4 := Set.ncard_union_eq h3
  rw [h2] at h4
  omega

/-- `Can` with a bound that the joins of the colours 2 and 3 do not change. -/
def Within (G : SimpleGraph A) (s : Fin 4 → A) (N : Fin 4 → AddSubgroup A → ℕ)
    (R : Fin 4 → Set (A → Bool)) : Prop :=
  ∃ n d d', Can G s n R ∧ (R 2).ncard ≤ 2 ^ d ∧ (R 3).ncard ≤ 2 ^ d' ∧
    ∀ t M, n t M + 2 * d + 2 * d' ≤ N t M

omit [DecidableEq A] in
theorem Can.xor {n : Fin 4 → AddSubgroup A → ℕ} (h : Can G s n R) {Z Z' : A → Bool}
    (hZ : Z ∈ R j) (hZ' : Z' ∈ R j) : (fun x => Z x ^^ Z' x) ∈ R j := by
  obtain ⟨κ, σ, F, -, -, T⟩ := h
  exact (T j).xor hZ hZ'

omit [DecidableEq A] in
theorem Can.const {n : Fin 4 → AddSubgroup A → ℕ} (h : Can G s n R) (b : Bool) :
    (fun _ => b) ∈ R j := by
  obtain ⟨κ, σ, F, -, -, T⟩ := h
  obtain ⟨Z, hZ, e⟩ := (T j).2 (fun _ => b) ⟨fun _ => rfl, fun _ => rfl⟩
  have : Z = fun _ => b := funext fun x => (e (x, false)).symm
  exact this ▸ hZ

omit [AddCommGroup A] [DecidableEq A] in
/-- One join lowers the exponent. -/
theorem exists_half [Finite A] {S : Set (A → Bool)}
    (xor : ∀ Z ∈ S, ∀ Z' ∈ S, (fun x => Z x ^^ Z' x) ∈ S) (sep : ∃ Z ∈ S, Z x ≠ Z y) {d : ℕ}
    (hd : S.ncard ≤ 2 ^ d) (c : (fun _ => true) ∈ S) :
    ∃ e, d = e + 1 ∧ {Z ∈ S | Z x = Z y}.ncard ≤ 2 ^ e := by
  have h := two_mul_ncard xor sep
  have h1 : 0 < {Z ∈ S | Z x = Z y}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨_, c, rfl⟩
  rcases d with _ | e
  · rw [pow_zero] at hd
    omega
  · exact ⟨e, rfl, by rw [pow_succ] at hd; omega⟩

/-- What the trades need: the steps, the subgroup, and room in it. -/
structure Ground (s : Fin 4 → A) (M : AddSubgroup A) (N : Fin 4 → AddSubgroup A → ℕ) : Prop where
  apart : Apart s
  mem : ∀ j, j = 2 ∨ j = 3 → s j ∈ M
  out : ∀ i, i = 0 ∨ i = 1 → s i ∉ M
  room : ∀ i, i = 0 ∨ i = 1 → ∀ j j', (j = 2 ∨ j = 3) → (j' = 2 ∨ j' = 3) →
    3 * (addOrderOf (s i : A ⧸ M) + 1) * N i M + 4 * N j M + 4 * N j' M < Nat.card M

/-- The colours 0 and 1 are one tour each, and 2 and 3 join whole classes of `M`. -/
structure State (G : SimpleGraph A) (s : Fin 4 → A) (M : AddSubgroup A)
    (N : Fin 4 → AddSubgroup A → ℕ) (R : Fin 4 → Set (A → Bool)) : Prop where
  can : Within G s N R
  one : ∀ i, i = 0 ∨ i = 1 → ∀ Z ∈ R i, ∀ x y, Z x = Z y
  flat : ∀ j, j = 2 ∨ j = 3 → ∀ Z ∈ R j, ∀ x, ∀ l ∈ M, Z (x + l) = Z x

omit [DecidableEq A] in
theorem State.xor (S : State G s M N R) {Z Z' : A → Bool} (hZ : Z ∈ R j) (hZ' : Z' ∈ R j) :
    (fun x => Z x ^^ Z' x) ∈ R j := by
  obtain ⟨n, d, d', C, -⟩ := S.can
  exact C.xor hZ hZ'

omit [DecidableEq A] in
theorem nsmul_mem_iff {a : A} {q : ℕ} : q • a ∈ M ↔ addOrderOf (a : A ⧸ M) ∣ q := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]

omit [DecidableEq A] in
theorem nsmul_notMem {a : A} {q : ℕ} (h1 : 1 ≤ q) (h2 : q < addOrderOf (a : A ⧸ M)) :
    q • a ∉ M := fun h =>
  absurd (Nat.le_of_dvd h1 (nsmul_mem_iff.1 h)) (by omega)

omit [DecidableEq A] in
/-- The room that two trades ask for. -/
theorem Ground.enough (B : Ground s M N) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) {j' : Fin 4}
    (hj' : j' = 2 ∨ j' = 3) {p : ℕ} (hp : p < addOrderOf (s i : A ⧸ M))
    {n : Fin 4 → AddSubgroup A → ℕ} (hn : ∀ t, n t M ≤ N t M) :
    3 * (p + 2) * n i M + 4 * n j M + 4 * n j' M < Nat.card M := by
  refine lt_of_le_of_lt ?_ (B.room i hi j j' hj hj')
  exact add_le_add (add_le_add (Nat.mul_le_mul (by omega) (hn i)) (Nat.mul_le_mul_left _ (hn j)))
    (Nat.mul_le_mul_left _ (hn j'))

/-- **Two joins of the same colour**, with a host `i`. -/
theorem State.same [Finite A] (S : State G s M N R) (B : Ground s M N) (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) {p : ℕ} (p1 : 1 ≤ p) (hp : p + 1 < addOrderOf (s i : A ⧸ M))
    (sep : ∃ Z ∈ R j, Z x ≠ Z (x + s i))
    (sep' : ∃ Z ∈ R j, Z x = Z (x + s i) ∧ Z (x + p • s i) ≠ Z (x + p • s i + s i)) :
    State G s M N (closed s (closed s R i j x) i j (x + p • s i)) := by
  have hij : i ≠ j := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  obtain ⟨n, d, d', C, h2, h3, hn⟩ := S.can
  have sep'' : ∃ Z ∈ closed s R i j x j, Z (x + p • s i) ≠ Z (x + p • s i + s i) := by
    obtain ⟨Z, hZ, e, z⟩ := sep'
    exact ⟨Z, by rw [closed_self]; exact ⟨hZ, e⟩, z⟩
  have C' := C.pair B.apart hij hij (B.mem j hj) (B.mem j hj) (S.flat j hj) (S.flat j hj)
    (S.one i hi) p1 (fun q h1 h2 => nsmul_notMem h1 (by omega))
    (fun _ => nsmul_notMem (by omega) hp)
    (B.enough hi hj hj (by omega) fun t => by have := hn t M; omega) sep sep'' sep sep''
  rw [or_self] at C'
  have x1 : ∀ Z ∈ closed s R i j x j, ∀ Z' ∈ closed s R i j x j,
      (fun x => Z x ^^ Z' x) ∈ closed s R i j x j := by
    simp only [closed_self]
    exact fun Z hZ Z' hZ' => ⟨C.xor hZ.1 hZ'.1, by simp only [hZ.2, hZ'.2]⟩
  have halves : ∀ e, (R j).ncard ≤ 2 ^ e → ∃ e', e = e' + 2 ∧
      (closed s (closed s R i j x) i j (x + p • s i) j).ncard ≤ 2 ^ e' := by
    intro e he
    obtain ⟨e1, rfl, h⟩ := exists_half (fun _ h _ h' => C.xor h h') sep he (C.const true)
    rw [← closed_self] at h
    obtain ⟨e2, rfl, h'⟩ := exists_half x1 sep'' h (by rw [closed_self]; exact ⟨C.const true, rfl⟩)
    exact ⟨e2, rfl, by rw [closed_self]; exact h'⟩
  refine ⟨?_, fun i' hi' Z hZ => S.one i' hi' Z (closed_subset _ (closed_subset _ hZ)),
    fun j' hj' Z hZ => S.flat j' hj' Z (closed_subset _ (closed_subset _ hZ))⟩
  rcases hj with rfl | rfl
  · obtain ⟨e, rfl, h⟩ := halves d h2
    exact ⟨_, e, d', C', h, by rwa [closed_ne (by decide), closed_ne (by decide)],
      fun t M => by have := hn t M; omega⟩
  · obtain ⟨e, rfl, h⟩ := halves d' h3
    exact ⟨_, d, e, C', by rwa [closed_ne (by decide), closed_ne (by decide)], h,
      fun t M => by have := hn t M; omega⟩

/-- **One join for each colour**, at two places, in one of the two ways. -/
theorem State.both [Finite A] (S : State G s M N R) (B : Ground s M N) (hi : i = 0 ∨ i = 1)
    {p : ℕ} (p1 : 1 ≤ p) (hp : p < addOrderOf (s i : A ⧸ M))
    (sep : ∀ j, j = 2 ∨ j = 3 → (∃ Z ∈ R j, Z x ≠ Z (x + s i)) ∧
      ∃ Z ∈ R j, Z (x + p • s i) ≠ Z (x + p • s i + s i)) :
    ∃ R', State G s M N R' ∧ (∀ t, t ≠ 2 → t ≠ 3 → R' t = R t) ∧ ∃ u v,
      ((u = x ∧ v = x + p • s i) ∨ (u = x + p • s i ∧ v = x)) ∧
      R' 2 = {Z ∈ R 2 | Z u = Z (u + s i)} ∧ R' 3 = {Z ∈ R 3 | Z v = Z (v + s i)} := by
  have hij : ∀ j, j = 2 ∨ j = 3 → i ≠ j := fun j hj => by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  have t2 : (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3 := Or.inl rfl
  have t3 : (3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  have n1 : (3 : Fin 4) ≠ 2 := by decide
  have n2 : (2 : Fin 4) ≠ 3 := by decide
  obtain ⟨n, d, d', C, h2, h3, hn⟩ := S.can
  have C' := C.pair (x := x) (p := p) B.apart (hij 2 t2) (hij 3 t3) (B.mem 2 t2) (B.mem 3 t3)
    (S.flat 2 t2) (S.flat 3 t3)
    (S.one i hi) p1 (fun q h1 h2 => nsmul_notMem h1 (by omega))
    (fun h => absurd h n2)
      (B.enough hi t2 t3 hp fun t => by have := hn t M; omega) (sep 2 t2).1
      (by rw [closed_ne n1]; exact (sep 3 t3).2) (sep 3 t3).1
      (by rw [closed_ne n2]; exact (sep 2 t2).2)
  have halves : ∀ j e, (R j).ncard ≤ 2 ^ e → ∀ y, (∃ Z ∈ R j, Z y ≠ Z (y + s i)) →
      ∃ e', e = e' + 1 ∧ {Z ∈ R j | Z y = Z (y + s i)}.ncard ≤ 2 ^ e' :=
    fun j e he y sep => exists_half (fun _ h _ h' => C.xor h h') sep he (C.const true)
  have key : ∀ R', Can G s (fun t M => n t M + 4) R' → (∀ t, R' t ⊆ R t) →
      (∀ t, t ≠ 2 → t ≠ 3 → R' t = R t) → ∀ u v,
      ((u = x ∧ v = x + p • s i) ∨ (u = x + p • s i ∧ v = x)) →
      R' 2 = {Z ∈ R 2 | Z u = Z (u + s i)} → R' 3 = {Z ∈ R 3 | Z v = Z (v + s i)} →
      ∃ R', State G s M N R' ∧ (∀ t, t ≠ 2 → t ≠ 3 → R' t = R t) ∧ ∃ u v,
      ((u = x ∧ v = x + p • s i) ∨ (u = x + p • s i ∧ v = x)) ∧
      R' 2 = {Z ∈ R 2 | Z u = Z (u + s i)} ∧ R' 3 = {Z ∈ R 3 | Z v = Z (v + s i)} := by
    intro R' C' sub off u v huv e2 e3
    obtain ⟨e, rfl, k⟩ := halves 2 d h2 u (by
      rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [(sep 2 t2).1, (sep 2 t2).2])
    obtain ⟨e', rfl, k'⟩ := halves 3 d' h3 v (by
      rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [(sep 3 t3).2, (sep 3 t3).1])
    exact ⟨R', ⟨⟨_, e, e', C', e2 ▸ k, e3 ▸ k', fun t M => by have := hn t M; omega⟩,
      fun i' hi' Z hZ => S.one i' hi' Z (sub _ hZ), fun j' hj' Z hZ => S.flat j' hj' Z (sub _ hZ)⟩,
      off, u, v, huv, e2, e3⟩
  rcases C' with C' | C'
  · exact key _ C' (fun t => (closed_subset t).trans (closed_subset t))
      (fun t h h' => by rw [closed_ne h', closed_ne h]) x _ (Or.inl ⟨rfl, rfl⟩)
      (by rw [closed_ne n2, closed_self]) (by rw [closed_self, closed_ne n1])
  · exact key _ C' (fun t => (closed_subset t).trans (closed_subset t))
      (fun t h h' => by rw [closed_ne h, closed_ne h']) _ x (Or.inr ⟨rfl, rfl⟩)
      (by rw [closed_self, closed_ne n2]) (by rw [closed_ne n1, closed_self])

/-- `Z` takes one value on the line from `x` along `a`. -/
def Level (a x : A) (Z : A → Bool) : Prop := ∀ t : ℕ, Z (x + t • a) = Z x

/-- **A whole line.** The colours 2 and 3 tell the same classes of a line apart: they join them
all. -/
theorem State.line [Finite A] (S : State G s M N R) (B : Ground s M N) (hi : i = 0 ∨ i = 1) (x : A)
    (h23 : ∀ Z ∈ R 2, ∃ Z' ∈ R 3, ∀ t : ℕ, Z (x + t • s i) = Z' (x + t • s i))
    (h32 : ∀ Z ∈ R 3, ∃ Z' ∈ R 2, ∀ t : ℕ, Z (x + t • s i) = Z' (x + t • s i)) :
    ∃ R', State G s M N R' ∧ R' 2 = {Z ∈ R 2 | Level (s i) x Z} ∧
      R' 3 = {Z ∈ R 3 | Level (s i) x Z} := by
  induction h : (R 2).ncard using Nat.strong_induction_on generalizing R with
  | _ c ih =>
  subst h
  set a := s i with ha
  set m := addOrderOf (a : A ⧸ M) with hm
  have t2 : (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3 := Or.inl rfl
  have t3 : (3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  have n1 : (3 : Fin 4) ≠ 2 := by decide
  have n2 : (2 : Fin 4) ≠ 3 := by decide
  by_cases all : ∀ Z ∈ R 2, Level a x Z
  · refine ⟨R, S, ?_, ?_⟩
    · ext Z; exact ⟨fun h => ⟨h, all Z h⟩, fun h => h.1⟩
    · ext Z
      refine ⟨fun h => ⟨h, fun t => ?_⟩, fun h => h.1⟩
      obtain ⟨Z', hZ', e⟩ := h32 Z h
      have := e 0
      rw [zero_smul, add_zero] at this
      rw [e, this]
      exact all Z' hZ' t
  -- going round
  have m1 : m ≠ 1 := by
    intro h
    have := nsmul_mem_iff (M := M) (a := a) (q := 1)
    rw [← hm, h, one_smul] at this
    exact B.out i hi (this.2 dvd_rfl)
  have m0 : 0 < m := addOrderOf_pos _
  have maM : m • a ∈ M := nsmul_mem_iff.2 dvd_rfl
  have step : ∀ (t : ℕ), x + t • a + a = x + (t + 1) • a := fun t => by
    rw [add_smul, one_smul, add_assoc]
  have plus : ∀ (t p : ℕ), x + t • a + p • a = x + (t + p) • a := fun t p => by
    rw [add_smul, add_assoc]
  have round : ∀ Z ∈ R 2, ∀ y, Z (y + m • a) = Z y := fun Z hZ y => S.flat 2 t2 Z hZ y _ maM
  -- a gap
  push Not at all
  obtain ⟨Z₀, hZ₀, nl⟩ := all
  have gap : ∀ Z : A → Bool, ¬ Level a x Z → ∃ t : ℕ, Z (x + t • a) ≠ Z (x + (t + 1) • a) := by
    intro Z h
    by_contra h'
    push Not at h'
    refine h fun t => ?_
    induction t with
    | zero => simp
    | succ t ih => rw [← h', ih]
  obtain ⟨t, z0⟩ := gap Z₀ nl
  set y := x + t • a with hy
  have y1 : y + a = x + (t + 1) • a := step t
  rw [← y1] at z0
  have h23' : ∀ Z ∈ R 2, ∃ Z' ∈ R 3, ∀ p : ℕ, Z (y + p • a) = Z' (y + p • a) := fun Z hZ => by
    obtain ⟨Z', hZ', e⟩ := h23 Z hZ
    exact ⟨Z', hZ', fun p => by rw [hy, plus]; exact e _⟩
  -- a function that changes on the way round from `y`
  have turn : ∀ Z ∈ R 2, ¬ (∀ p, 1 ≤ p → p < m → Z (y + p • a) = Z (y + p • a + a)) ∨
      ∀ p, 1 ≤ p → p ≤ m → Z (y + p • a) = Z y := by
    intro Z hZ
    by_cases h : ∀ p, 1 ≤ p → p < m → Z (y + p • a) = Z (y + p • a + a)
    · right
      have key : ∀ q, q < m → Z (y + (m - q) • a) = Z y := by
        intro q
        induction q with
        | zero => intro _; rw [Nat.sub_zero, round Z hZ]
        | succ q ih =>
          intro hq
          rw [h _ (by omega) (by omega), ← ih (by omega), show m - q = m - (q + 1) + 1 by omega,
            add_smul, one_smul, add_assoc]
      intro p h1 h2
      have := key (m - p) (by omega)
      rwa [show m - (m - p) = p by omega] at this
    · exact Or.inl h
  by_cases three : ∃ Z ∈ R 2, Z y = Z (y + a) ∧ ¬ Level a x Z
  · -- at least three classes: two joins of each colour
    obtain ⟨Z₁, hZ₁, e1, nl1⟩ := three
    obtain ⟨p, p1, pm, z1⟩ : ∃ p, 1 ≤ p ∧ p < m ∧ Z₁ (y + p • a) ≠ Z₁ (y + p • a + a) := by
      rcases turn Z₁ hZ₁ with h | h
      · push Not at h
        exact h
      · exfalso
        have all : ∀ p : ℕ, Z₁ (y + p • a) = Z₁ y := by
          intro p
          have e : p • a = (p % m) • a + (p / m) • (m • a) := by
            rw [smul_smul, ← add_smul, mul_comm, Nat.mod_add_div]
          rw [e, ← add_assoc, S.flat 2 t2 Z₁ hZ₁ _ _ (M.nsmul_mem maM _)]
          rcases Nat.eq_zero_or_pos (p % m) with h0 | h0
          · rw [h0, zero_smul, add_zero]
          · exact h _ h0 (Nat.mod_lt _ m0).le
        obtain ⟨t', z'⟩ := gap Z₁ nl1
        have shift : ∀ q : ℕ, Z₁ (x + q • a) = Z₁ y := by
          intro q
          have e : x + q • a + (t * m) • a = y + (q + (t * m - t)) • a := by
            have : t ≤ t * m := Nat.le_mul_of_pos_right t m0
            rw [hy, plus, plus]
            congr 2
            omega
          rw [← all (q + (t * m - t)), ← e, mul_smul, S.flat 2 t2 Z₁ hZ₁ _ _ (M.nsmul_mem maM _)]
        exact z' ((shift _).trans (shift _).symm)
    -- two places `u` and `u + p a`, with one more place on the line
    obtain ⟨u, q, q1, qm, hu, Y₀, Y₁, hY₀, hY₁, s0, f1, s1⟩ : ∃ u, ∃ q, 1 ≤ q ∧ q + 1 < m ∧
        (∃ t' : ℕ, u = x + t' • a) ∧ ∃ Y₀ Y₁, Y₀ ∈ R 2 ∧ Y₁ ∈ R 2 ∧ Y₀ u ≠ Y₀ (u + a) ∧
          Y₁ u = Y₁ (u + a) ∧ Y₁ (u + q • a) ≠ Y₁ (u + q • a + a) := by
      by_cases hp : p + 1 < m
      · exact ⟨y, p, p1, hp, ⟨t, rfl⟩, Z₀, Z₁, hZ₀, hZ₁, z0, e1, z1⟩
      · have pm' : p + 1 = m := by omega
        have up : y + p • a + a = y + m • a := by rw [← pm', add_smul, one_smul, add_assoc]
        have g0 : ∀ Z ∈ R 2, Z (y + p • a + a) = Z y := fun Z hZ => by rw [up, round Z hZ]
        have g1 : ∀ Z ∈ R 2, Z (y + p • a + 1 • a + a) = Z (y + a) := fun Z hZ => by
          rw [one_smul, up, add_right_comm, round Z hZ]
        have g0' : ∀ Z ∈ R 2, Z (y + p • a + 1 • a) = Z y := fun Z hZ => by
          rw [one_smul]; exact g0 Z hZ
        have p2 : p ≠ 1 := by
          rintro rfl
          have := g0 Z₁ hZ₁
          rw [this, one_smul, ← e1] at z1
          exact z1 rfl
        refine ⟨y + p • a, 1, le_rfl, by omega, ⟨t + p, by rw [hy, plus]⟩, Z₁, ?_⟩
        by_cases h : Z₀ (y + p • a) = Z₀ (y + p • a + a)
        · exact ⟨Z₀, hZ₁, hZ₀, z1, h, by rw [g1 Z₀ hZ₀, g0' Z₀ hZ₀]; exact z0⟩
        · refine ⟨fun v => Z₀ v ^^ Z₁ v, hZ₁, S.xor hZ₀ hZ₁, z1, ?_, ?_⟩
          · simp only
            revert h z1
            generalize Z₀ (y + p • a) = b1, Z₀ (y + p • a + a) = b2, Z₁ (y + p • a) = b3,
              Z₁ (y + p • a + a) = b4
            revert b1 b2 b3 b4
            decide
          · simp only [g1 Z₀ hZ₀, g0' Z₀ hZ₀, g1 Z₁ hZ₁, g0' Z₁ hZ₁, e1, ne_eq,
              Bool.xor_left_inj]
            exact z0
    obtain ⟨t', rfl⟩ := hu
    have S1 := S.same B hi t2 q1 qm ⟨Y₀, hY₀, s0⟩ ⟨Y₁, hY₁, f1, s1⟩
    set R₁ := closed s (closed s R i 2 (x + t' • a)) i 2 (x + t' • a + q • s i) with hR₁
    have r3 : R₁ 3 = R 3 := by rw [hR₁, closed_ne n1, closed_ne n1]
    have r2 : R₁ 2 = {Z ∈ R 2 | Z (x + t' • a) = Z (x + (t' + 1) • a) ∧
        Z (x + (t' + q) • a) = Z (x + (t' + q + 1) • a)} := by
      rw [hR₁, closed_self, closed_self, ← ha, plus, step, step]
      ext Z
      simp only [Set.mem_ofPred_eq, and_assoc]
    have S2 := S1.same B hi t3 q1 qm (x := x + t' • a) (by
        obtain ⟨Z', hZ', e⟩ := h23 Y₀ hY₀
        rw [step] at s0
        exact ⟨Z', r3 ▸ hZ', by rw [← ha, step, ← e, ← e]; exact s0⟩) (by
        obtain ⟨Z', hZ', e⟩ := h23 Y₁ hY₁
        rw [step] at f1
        rw [plus, step] at s1
        exact ⟨Z', r3 ▸ hZ', by rw [← ha, step, ← e, ← e]; exact f1,
          by rw [← ha, plus, step, ← e, ← e]; exact s1⟩)
    set R₂ := closed s (closed s R₁ i 3 (x + t' • a)) i 3 (x + t' • a + q • s i) with hR₂
    have r2' : R₂ 2 = R₁ 2 := by rw [hR₂, closed_ne n2, closed_ne n2]
    have r3' : R₂ 3 = {Z ∈ R 3 | Z (x + t' • a) = Z (x + (t' + 1) • a) ∧
        Z (x + (t' + q) • a) = Z (x + (t' + q + 1) • a)} := by
      rw [hR₂, closed_self, closed_self, ← ha, plus, step, step, r3]
      ext Z
      simp only [Set.mem_ofPred_eq, and_assoc]
    obtain ⟨R', S', e2, e3⟩ := ih (R₂ 2).ncard (by
        rw [r2', r2]
        refine Set.ncard_lt_ncard ⟨fun Z h => h.1, fun h => ?_⟩ (Set.toFinite _)
        have := (h hY₀).2.1
        rw [step] at s0
        exact s0 this) S2 (by
        intro Z hZ
        rw [r2', r2] at hZ
        obtain ⟨Z', hZ', e⟩ := h23 Z hZ.1
        refine ⟨Z', ?_, e⟩
        rw [r3']
        exact ⟨hZ', by rw [← e, ← e]; exact hZ.2.1, by rw [← e, ← e]; exact hZ.2.2⟩) (by
        intro Z hZ
        rw [r3'] at hZ
        obtain ⟨Z', hZ', e⟩ := h32 Z hZ.1
        refine ⟨Z', ?_, e⟩
        rw [r2', r2]
        exact ⟨hZ', by rw [← e, ← e]; exact hZ.2.1, by rw [← e, ← e]; exact hZ.2.2⟩) rfl
    refine ⟨R', S', ?_, ?_⟩
    · rw [e2, r2', r2]
      ext Z
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2, h.2], by rw [h.2, h.2]⟩, h.2⟩⟩
    · rw [e3, r3']
      ext Z
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2, h.2], by rw [h.2, h.2]⟩, h.2⟩⟩
  · -- two classes: one join of each colour
    push Not at three
    obtain ⟨p, p1, pm, z1⟩ : ∃ p, 1 ≤ p ∧ p < m ∧ Z₀ (y + p • a) ≠ Z₀ (y + p • a + a) := by
      rcases turn Z₀ hZ₀ with h | h
      · push Not at h
        exact h
      · exact absurd (h 1 le_rfl (by omega)).symm (by rwa [one_smul])
    -- a function that does not change at one of the two places does not change at all
    have same : ∀ Z ∈ R 2, Z (y + p • a) = Z (y + p • a + a) → Level a x Z := by
      intro Z hZ h
      by_cases h' : Z y = Z (y + a)
      · exact three Z hZ h'
      · have := three _ (S.xor hZ hZ₀) (by
          revert h' z0
          generalize Z y = b1, Z (y + a) = b2, Z₀ y = b3, Z₀ (y + a) = b4
          revert b1 b2 b3 b4
          decide)
        have k1 := this (t + p)
        have k2 := this (t + p + 1)
        rw [← plus, ← hy] at k1
        rw [← step, ← plus, ← hy] at k2
        exfalso
        have k := k1.trans k2.symm
        simp only [h, Bool.xor_right_inj] at k
        exact z1 k
    have level3 : ∀ q : ℕ, (∀ Z ∈ R 2, Z (y + q • a) = Z (y + q • a + a) → Level a x Z) →
        ∀ Z ∈ R 3, Z (y + q • a) = Z (y + q • a + a) → Level a x Z := by
      intro q h Z hZ e'
      obtain ⟨Z', hZ', e⟩ := h32 Z hZ
      rw [hy, plus, step, e, e, ← step, ← plus, ← hy] at e'
      have := h Z' hZ' e'
      intro r
      have e0 := e 0
      rw [zero_smul, add_zero] at e0
      rw [e, e0, this]
    obtain ⟨Z₀', hZ₀', e0⟩ := h23' Z₀ hZ₀
    have e00 := e0 0
    have e01 := e0 1
    have e0p := e0 (p + 1)
    rw [zero_smul, add_zero] at e00
    rw [one_smul] at e01
    rw [add_smul, one_smul, ← add_assoc] at e0p
    obtain ⟨R', S', -, u, v, huv, r2, r3⟩ := S.both B hi (x := y) p1 pm (by
      rintro j (rfl | rfl)
      · exact ⟨⟨Z₀, hZ₀, z0⟩, Z₀, hZ₀, z1⟩
      · exact ⟨⟨Z₀', hZ₀', by rw [← ha, ← e00, ← e01]; exact z0⟩, Z₀', hZ₀',
          by rw [← ha, ← e0 p, ← e0p]; exact z1⟩)
    have l0 : ∀ Z ∈ R 2, Z (y + 0 • a) = Z (y + 0 • a + a) → Level a x Z := by
      simpa using three
    have back : ∀ j, ∀ w q : ℕ, w = t + q → (∀ Z ∈ R j, Z (y + q • a) = Z (y + q • a + a) →
        Level a x Z) → {Z ∈ R j | Z (y + q • a) = Z (y + q • a + a)} = {Z ∈ R j | Level a x Z} := by
      intro j w q hw h
      ext Z
      refine ⟨fun h' => ⟨h'.1, h Z h'.1 h'.2⟩, fun h' => ⟨h'.1, ?_⟩⟩
      rw [hy, plus, step, h'.2, h'.2]
    refine ⟨R', S', ?_, ?_⟩
    · rw [r2, ← ha]
      rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simpa using back 2 _ 0 rfl l0
      · exact back 2 _ p rfl same
    · rw [r3, ← ha]
      rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact back 3 _ p rfl (level3 p same)
      · simpa using back 3 _ 0 rfl (level3 0 l0)

/-- **All the classes.** -/
theorem State.all [Finite A] (S : State G s M N R) (B : Ground s M N) (e : R 2 = R 3)
    (gen : ∀ K : AddSubgroup A, M ≤ K → s 0 ∈ K → s 1 ∈ K → K = ⊤) :
    ∃ κ : Sym2 A → Fin 4, Fair G κ ∧ ∀ i, EdgeColours.One G κ i := by
  induction h : (R 2).ncard using Nat.strong_induction_on generalizing R with
  | _ c ih =>
  subst h
  have t2 : (2 : Fin 4) = 2 ∨ (2 : Fin 4) = 3 := Or.inl rfl
  by_cases all : ∀ Z ∈ R 2, ∀ x, ∀ i, i = 0 ∨ i = 1 → Z (x + s i) = Z x
  · obtain ⟨n, d, d', C, -⟩ := S.can
    have c2 : ∀ Z ∈ R 2, ∀ x y, Z x = Z y := by
      intro Z hZ
      -- the elements that do not change `Z`
      let K : AddSubgroup A :=
        { carrier := {l | ∀ x, Z (x + l) = Z x}
          zero_mem' := fun x => by rw [add_zero]
          add_mem' := fun {u v} hu hv x => by rw [← add_assoc, hv, hu]
          neg_mem' := fun {u} hu x => by rw [← hu (x + -u), neg_add_cancel_right] }
      have top := gen K (fun l hl x => S.flat 2 t2 Z hZ x l hl)
        (fun x => all Z hZ x 0 (Or.inl rfl)) fun x => all Z hZ x 1 (Or.inr rfl)
      have k0 : ∀ l, Z l = Z 0 := fun l => by
        have : l ∈ K := top ▸ AddSubgroup.mem_top l
        simpa using this 0
      exact fun x y => (k0 x).trans (k0 y).symm
    refine C.one fun i => ?_
    fin_cases i
    exacts [S.one 0 (Or.inl rfl), S.one 1 (Or.inr rfl), c2, e ▸ c2]
  · push Not at all
    obtain ⟨Z, hZ, x, i, hi, z⟩ := all
    obtain ⟨R', S', e2, e3⟩ := S.line B hi x (fun Z h => ⟨Z, e ▸ h, fun _ => rfl⟩)
      (fun Z h => ⟨Z, e ▸ h, fun _ => rfl⟩)
    refine ih (R' 2).ncard ?_ S' (by rw [e2, e3, e]) rfl
    rw [e2]
    refine Set.ncard_lt_ncard ⟨fun Z h => h.1, fun h => z ?_⟩ (Set.toFinite _)
    have := (h hZ).2 1
    rwa [one_smul] at this

end HostLayers
