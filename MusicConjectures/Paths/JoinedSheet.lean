module

public import MusicConjectures.Paths.JoinedSquares

/-!
# Classes modulo a step as a sheet of rows, with squares

Four steps `s`, `a`, `b` and `c`, where `b - c` is a multiple of `s`. The classes modulo `s` make a
*sheet*: `g` rows of `q` places in a ring. The steps `b` and `c` go one place on in a row, and `a`
goes to the next row, in the same column; from the last row it goes to the first, `T` columns on.

* `LiftedTours.RowSheet`, `LiftedTours.exists_rowSheet`: the sheet, from the steps.
* `LiftedTours.RowSheet.isHamiltonDecomposableInto`: a set `P` of squares along `b` and a set `Q`
  along `c` on the sheet give four Hamilton cycles, if no two squares have a common edge
  (`RowSheet.Apart`), if `P` joins the rows and `Q` too (`RowSheet.JoinsRows`), and if the two
  together join the circles of `a` (`RowSheet.JoinsColumns`).
* `RowSheet.apart_of`, `RowSheet.joinsRows_of`, `RowSheet.joinsColumns_of`: these three conditions
  for squares given by numbers, in the first `h` columns, where `h` is the number of circles of `a`,
  the greatest common divisor of `T` and `q`.

The patterns of squares are in `JoinedSheetOdd.lean` and `JoinedSheetEven.lean`, and the theorem in
`DoubledSheet.lean`.
-/

@[expose] public section

namespace LiftedTours

variable {A : Type*} [AddCommGroup A] {s a b c : A} {g q : ℕ} {T : ℤ}

/-- **The group as a sheet**: `g` rows of `q` places in a ring. The steps `b` and `c` go one place
on in a row. The step `a` goes up to the next row, in the same column; from the last row it goes to
the first, `T` columns on. A row and a column are a class modulo `s`. -/
structure RowSheet (s a b c : A) (g q : ℕ) (T : ℤ) (row : A → ℕ) (col : A → ZMod q) : Prop where
  row_lt : ∀ x, row x < g
  row_s : ∀ x, row (x + s) = row x
  col_s : ∀ x, col (x + s) = col x
  up : ∀ x, row x + 1 < g → row (x + a) = row x + 1 ∧ col (x + a) = col x
  wrap : ∀ x, row x + 1 = g → row (x + a) = 0 ∧ col (x + a) = col x + T
  row_b : ∀ x, row (x + b) = row x
  col_b : ∀ x, col (x + b) = col x + 1
  row_c : ∀ x, row (x + c) = row x
  col_c : ∀ x, col (x + c) = col x + 1
  sep : ∀ x y, row x = row y → col x = col y → cls s x = cls s y
  place : ∀ j < g, ∀ K, ∃ x, row x = j ∧ col x = K

/-- **A sheet from the steps.** `s`, `a` and `b` generate the group, `b - c` is a multiple of `s`,
the multiples of `a` meet the subgroup of `s` and `b` once in `g` steps, those of `b` meet the
multiples of `s` once in `q` steps, and `g a` is `T b` up to a multiple of `s`. -/
theorem exists_rowSheet (g0 : 0 < g) (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (bc : b - c ∈ AddSubgroup.zmultiples s)
    (hg : ∀ n : ℤ, n • a ∈ AddSubgroup.closure {s, b} ↔ (g : ℤ) ∣ n)
    (hq : ∀ n : ℤ, n • b ∈ AddSubgroup.zmultiples s ↔ (q : ℤ) ∣ n)
    (wrap : g • a - T • b ∈ AddSubgroup.zmultiples s) :
    ∃ (row : A → ℕ) (col : A → ZMod q), RowSheet s a b c g q T row col := by
  have sb : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, b} := by
    rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
  have bb : b ∈ AddSubgroup.closure {s, b} := AddSubgroup.subset_closure (by simp)
  let N : A → ℕ → ℤ → Prop := fun x i k => i < g ∧ x - (i • a + k • b) ∈ AddSubgroup.zmultiples s
  have ex : ∀ x, ∃ i k, N x i k := fun x => by
    have hx : x ∈ AddSubgroup.closure {s, a, b} := gen ▸ AddSubgroup.mem_top x
    rw [Set.insert_eq, AddSubgroup.closure_union, AddSubgroup.mem_sup] at hx
    obtain ⟨_, hl, y, hy, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hl
    obtain ⟨n, k, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 wrap
    have h0 := Int.emod_nonneg n (by omega : (g : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < g)
    refine ⟨(n % g).toNat, k + n / g * T, by omega, l + n / g * z, ?_⟩
    have e : ((n % g).toNat) • a = (n % g) • a := by rw [← natCast_zsmul, Int.toNat_of_nonneg h0]
    have e2 : n • a = (n % g) • a + (n / g) • (g • a) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n g]
      rw [add_smul, mul_comm, mul_smul, natCast_zsmul]
    have e3 : g • a = z • s + T • b := by rw [hz]; abel
    simp only
    rw [e, e2, e3]; module
  have uni : ∀ {x i k i' k'}, N x i k → N x i' k' → i = i' ∧ (k : ZMod q) = k' := by
    rintro x i k i' k' ⟨h1, h2⟩ ⟨h3, h4⟩
    have h5 : ((i' : ℤ) - i) • a + (k' - k) • b ∈ AddSubgroup.zmultiples s := by
      convert sub_mem h2 h4 using 1
      rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_smul]; abel
    have h6 := (hg _).1 ((add_mem_cancel_right (zsmul_mem bb (k' - k))).1 (sb h5))
    have h7 : i = i' := by
      have := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; omega)
      omega
    subst h7
    rw [sub_self, zero_smul, zero_add, hq] at h5
    exact ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h5⟩
  choose i k hN using ex
  have rd : ∀ {x j l}, N x j l → i x = j ∧ (k x : ZMod q) = l := fun h => uni (hN _) h
  have Nb : ∀ {t : A}, b - t ∈ AddSubgroup.zmultiples s → ∀ x, N (x + t) (i x) (k x + 1) :=
    fun ht x => ⟨(hN x).1, by convert sub_mem (hN x).2 ht using 1; rw [add_smul, one_smul]; abel⟩
  have Ns : ∀ x, N (x + s) (i x) (k x) := fun x => ⟨(hN x).1, by
    convert add_mem (hN x).2 (AddSubgroup.mem_zmultiples s) using 1; abel⟩
  have b0 : b - b ∈ AddSubgroup.zmultiples s := by rw [sub_self]; exact zero_mem _
  refine ⟨i, fun x => k x, fun x => (hN x).1, fun x => (rd (Ns x)).1, fun x => (rd (Ns x)).2,
    fun x h => rd ⟨h, ?_⟩, fun x h => ?_, fun x => (rd (Nb b0 x)).1, fun x => ?_,
    fun x => (rd (Nb bc x)).1, fun x => ?_, fun x y h1 h2 => ?_, fun j hj K => ?_⟩
  · convert (hN x).2 using 1; rw [succ_nsmul]; abel
  · have := rd (x := x + a) (j := 0) (l := k x + T) ⟨g0, by
      have e : g • a = i x • a + a := by rw [← h, succ_nsmul]
      convert add_mem (hN x).2 wrap using 1
      rw [e, zero_nsmul, add_smul]; abel⟩
    exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩
  · rw [(rd (Nb b0 x)).2]; push_cast; rfl
  · rw [(rd (Nb bc x)).2]; push_cast; rfl
  · have h3 := (hq _).2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2)
    have h4 := sub_mem (add_mem (hN y).2 h3) (hN x).2
    rw [h1] at h4
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h4
    exact cls_eq.2 ⟨z, by rw [hz, sub_smul]; abel⟩
  · obtain ⟨l, rfl⟩ := ZMod.intCast_surjective K
    exact ⟨j • a + l • b, rd ⟨hj, by rw [sub_self]; exact zero_mem _⟩⟩

namespace RowSheet

/-- One step `a` up from a row and a column. -/
def next (g : ℕ) {q : ℕ} (T : ℤ) (u : ℕ × ZMod q) : ℕ × ZMod q :=
  if u.1 + 1 < g then (u.1 + 1, u.2) else (0, u.2 + T)

/-- One step `b` on. -/
def right {q : ℕ} (u : ℕ × ZMod q) : ℕ × ZMod q := (u.1, u.2 + 1)

theorem next_right (u : ℕ × ZMod q) : next g T (right u) = right (next g T u) := by
  unfold next right
  simp only
  split_ifs
  · rfl
  · simp only [Prod.mk.injEq, true_and]; ring

variable {row : A → ℕ} {col : A → ZMod q} (S : RowSheet s a b c g q T row col)

include S in
theorem at_add (x : A) : (row (x + a), col (x + a)) = next g T (row x, col x) ∧
    (row (x + b), col (x + b)) = right (row x, col x) ∧
    (row (x + c), col (x + c)) = right (row x, col x) := by
  refine ⟨?_, by rw [S.row_b, S.col_b]; rfl, by rw [S.row_c, S.col_c]; rfl⟩
  have := S.row_lt x
  unfold next
  split_ifs with h
  · rw [(S.up x h).1, (S.up x h).2]
  · rw [(S.wrap x (by simp only at h; omega)).1, (S.wrap x (by simp only at h; omega)).2]

/-- Two sets of squares `P` and `Q` without a common edge, given by their first corners. -/
structure Apart (g : ℕ) {q : ℕ} (T : ℤ) (P Q : ℕ × ZMod q → Prop) : Prop where
  right_self : ∀ u, u.1 < g → P u → ¬ P (right u)
  next_self : ∀ u, u.1 < g → P u → ¬ P (next g T u)
  same : ∀ u, u.1 < g → P u → ¬ Q u
  right_other : ∀ u, u.1 < g → P u → ¬ Q (right u)
  next_other : ∀ u, u.1 < g → P u → ¬ Q (next g T u)

/-- The squares `P` **join the rows**: a relation holds for all places if it holds along the rows,
but for the edges in the squares, and up the sides of the squares. -/
def JoinsRows (g : ℕ) {q : ℕ} (T : ℤ) (P : ℕ × ZMod q → Prop) : Prop :=
  ∀ R : ℕ × ZMod q → ℕ × ZMod q → Prop, Equivalence R →
    (∀ u, u.1 < g → ¬ P u → (∀ v, v.1 < g → next g T v = u → ¬ P v) → R u (right u)) →
    (∀ u, u.1 < g → P u → R u (next g T u) ∧ R (right u) (next g T (right u))) →
    ∀ u, u.1 < g → R (0, 0) u

/-- The squares `P` and `Q` **join the circles of `a`**: a relation holds for all places if it holds
up the columns, but for the sides of the squares, and along the two other edges of the squares. -/
def JoinsColumns (g : ℕ) {q : ℕ} (T : ℤ) (P Q : ℕ × ZMod q → Prop) : Prop :=
  ∀ R : ℕ × ZMod q → ℕ × ZMod q → Prop, Equivalence R →
    (∀ u, u.1 < g → ¬ P u → ¬ Q u → (∀ v, right v = u → ¬ P v ∧ ¬ Q v) → R u (next g T u)) →
    (∀ u, u.1 < g → P u ∨ Q u → R u (right u) ∧ R (next g T u) (right (next g T u))) →
    ∀ u, u.1 < g → R (0, 0) u

include S in
/-- **Four cycles from a sheet with squares.** -/
theorem isHamiltonDecomposableInto [Finite A] (order : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (ab : a - b ∉ AddSubgroup.zmultiples s)
    (ab' : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {P Q : ℕ × ZMod q → Prop} (apart : Apart g T P Q) (apart' : Apart g T Q P)
    (one : JoinsRows g T P) (two : JoinsRows g T Q) (three : JoinsColumns g T P Q) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (SimpleGraph.circulantGraph {s, a, b, c}) 4 := by
  let pt : A → ℕ × ZMod q := fun x => (row x, col x)
  have lt : ∀ x, (pt x).1 < g := S.row_lt
  have pa : ∀ x, pt (x + a) = next g T (pt x) := fun x => (S.at_add x).1
  have pb : ∀ x, pt (x + b) = right (pt x) := fun x => (S.at_add x).2.1
  have pc : ∀ x, pt (x + c) = right (pt x) := fun x => (S.at_add x).2.2
  have pa' : ∀ x, next g T (pt (x - a)) = pt x := fun x => by rw [← pa, sub_add_cancel]
  have pb' : ∀ x, right (pt (x - b)) = pt x := fun x => by rw [← pb, sub_add_cancel]
  have cl : ∀ x y, cls s x = cls s y → pt x = pt y := fun x y h =>
    Prod.ext (eq_of_cls_eq S.row_s h) (eq_of_cls_eq S.col_s h)
  have rinj : ∀ u v : ℕ × ZMod q, right u = right v → u = v := fun u v h => by
    simp only [right, Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have pts : ∀ E : A → A → Prop, Equivalence E → (∀ x y, cls s x = cls s y → E x y) →
      ∃ R : ℕ × ZMod q → ℕ × ZMod q → Prop, Equivalence R ∧ (∀ u, u.1 < g → ∃ x, pt x = u) ∧
        ∀ x y, E x y ↔ R (pt x) (pt y) := fun E eq hE => by
    obtain ⟨R, h1, h2, h3⟩ := exists_points S.row_lt S.sep S.place eq hE
    exact ⟨R, h1, fun u hu => (h2 _ hu u.2).imp fun x hx => Prod.ext hx.1 hx.2, h3⟩
  -- a colour of `b` or `c`
  have rows : ∀ {F : ℕ × ZMod q → Prop} {t : A}, (∀ x, pt (x + t) = right (pt x)) →
      JoinsRows g T F → ∀ E : A → A → Prop, Equivalence E → (∀ x y, cls s x = cls s y → E x y) →
      (∀ x, ¬ F (pt x) → ¬ F (pt (x - a)) → E x (x + t)) →
      (∀ x, F (pt x) ∨ F (pt (x - b)) → E x (x + a)) → ∀ x y, E x y := by
    intro F t ht join E eq hE on link
    obtain ⟨R, eqR, pl, hR⟩ := pts E eq hE
    have all := join R eqR (fun u hu h h' => ?_) fun u hu h => ?_
    · intro x y
      rw [hR]
      exact eqR.trans (eqR.symm (all _ (lt x))) (all _ (lt y))
    · obtain ⟨x, rfl⟩ := pl u hu
      rw [← ht, ← hR]
      exact on x h (h' _ (lt _) (pa' x))
    · obtain ⟨x, rfl⟩ := pl u hu
      rw [← pa, ← hR, ← pb, ← pa, ← hR]
      exact ⟨link x (.inl h), link _ (.inr (by rwa [add_sub_cancel_right]))⟩
  have ex : ∀ {F G : ℕ × ZMod q → Prop} (f : ℕ × ZMod q → ℕ × ZMod q) (t x : A),
      f (pt (x - t)) = pt x → (∀ u, u.1 < g → F u → ¬ G (f u)) → G (pt x) → ¬ F (pt (x - t)) :=
    fun f t x h ap hG hF => ap _ (lt _) hF (by rwa [h])
  refine isHamiltonDecomposableInto_of_joined_squares order index a2 b2 ab ab' bc ne
    (P := fun x => P (pt x)) (Q := fun x => Q (pt x))
    (fun x y h => by rw [cl x y h]) (fun x y h => by rw [cl x y h])
    (fun x => ex right b x (pb' x) apart.right_self) (fun x => ex _ a x (pa' x) apart.next_self)
    (fun x => ex right b x (pb' x) apart'.right_self) (fun x => ex _ a x (pa' x) apart'.next_self)
    (fun x => apart.same _ (lt x))
    (fun x => ex right b x (pb' x) apart'.right_other)
    (fun x => ex right b x (pb' x) apart.right_other)
    (fun x => ex _ a x (pa' x) apart'.next_other) (fun x => ex _ a x (pa' x) apart.next_other)
    (rows pb one) (rows pc two) fun E eq hE up linkP linkQ => ?_
  obtain ⟨R, eqR, pl, hR⟩ := pts E eq hE
  have all := three R eqR (fun u hu h1 h2 h3 => ?_) fun u hu h => ?_
  · intro x y
    rw [hR]
    exact eqR.trans (eqR.symm (all _ (lt x))) (all _ (lt y))
  · obtain ⟨x, rfl⟩ := pl u hu
    rw [← pa, ← hR]
    exact up x h1 (h3 _ (pb' x)).1 h2 (h3 _ (pb' x)).2
  · obtain ⟨x, rfl⟩ := pl u hu
    rcases h with h | h
    · rw [← pa, ← pb, ← pb, ← hR, ← hR]
      exact ⟨linkP x (.inl h), linkP _ (.inr (by rwa [add_sub_cancel_right]))⟩
    · rw [← pa, ← pc, ← pc, ← hR, ← hR]
      exact ⟨linkQ x (.inl h), linkQ _ (.inr (by rwa [add_sub_cancel_right]))⟩

/-! ### Places as numbers -/

/-- The set of squares given by numbers: `p j k` says that there is one in the row `j` and the
column `k`. -/
def On (p : ℕ → ℕ → Prop) (u : ℕ × ZMod q) : Prop := ∃ k : ℕ, p u.1 k ∧ u.2 = k

theorem eq_of_cast {k k' : ℕ} (h : k < q) (h' : k' < q) (e : (k : ZMod q) = k') : k = k' := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this

theorem on_cast {p : ℕ → ℕ → Prop} {h j k : ℕ} (small : ∀ j k, p j k → k + 1 < h) (hq : h ≤ q)
    (hk : k < q) : On p (j, (k : ZMod q)) ↔ p j k :=
  ⟨fun ⟨k', h1, h2⟩ => by
    have := small _ _ h1
    rw [eq_of_cast hk (by omega) h2]; exact h1, fun h => ⟨k, h, rfl⟩⟩

/-- The row after `j`. -/
def after (g j : ℕ) : ℕ := if j + 1 < g then j + 1 else 0

/-- Two sets of squares in the first `h` columns have no common edge if this holds as if the rows
closed without a shift: the shift is a multiple of `h`. -/
theorem apart_of {p r : ℕ → ℕ → Prop} {h t : ℕ} (sp : ∀ j k, p j k → k + 1 < h)
    (sr : ∀ j k, r j k → k + 1 < h) (hq : h ∣ q) (ht : h ∣ t) (q0 : 0 < q)
    (H : ∀ j < g, ∀ k, p j k → ¬ p j (k + 1) ∧ ¬ p (after g j) k ∧ ¬ r j k ∧ ¬ r j (k + 1) ∧
      ¬ r (after g j) k) : Apart g (q := q) t (On p) (On r) := by
  have hl := Nat.le_of_dvd q0 hq
  have rt : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < h) → ∀ u : ℕ × ZMod q, u.1 < g →
      (∀ k, p u.1 k → ¬ f u.1 (k + 1)) → On p u → ¬ On f (right u) := by
    rintro f sf ⟨j, K⟩ hj H ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
    have := sp _ _ h1
    have := sf _ _ h2
    have e : k + 1 = k' := eq_of_cast (q := q) (by omega) (by omega) (by
      simp only [right] at h3; push_cast; exact h3)
    exact H k h1 (e ▸ h2)
  have nx : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < h) → ∀ u : ℕ × ZMod q, u.1 < g →
      (∀ k, p u.1 k → ¬ f (after g u.1) k) → On p u → ¬ On f (next g t u) := by
    rintro f sf ⟨j, K⟩ hj H ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
    have := sp _ _ h1
    have := sf _ _ h2
    have e : k = k' ∧ (next g t (j, (k : ZMod q))).1 = after g j := by
      unfold next at h3 ⊢
      unfold after
      simp only at h3 ⊢
      split_ifs at h3 ⊢
      · exact ⟨eq_of_cast (q := q) (by omega) (by omega) h3, rfl⟩
      · refine ⟨?_, rfl⟩
        have h4 : ((k + t : ℕ) : ZMod q) = (k' : ℕ) := by push_cast; exact_mod_cast h3
        have h5 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h4).of_dvd hq
        have h6 : k ≡ k' [MOD h] := by
          simpa [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd ht] using h5
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h6
    obtain ⟨rfl, e⟩ := e
    exact H k h1 (by rw [← e]; exact h2)
  refine ⟨fun u hu => rt sp u hu fun k hk => (H _ hu k hk).1,
    fun u hu => nx sp u hu fun k hk => (H _ hu k hk).2.1, ?_,
    fun u hu => rt sr u hu fun k hk => (H _ hu k hk).2.2.2.1,
    fun u hu => nx sr u hu fun k hk => (H _ hu k hk).2.2.2.2⟩
  rintro ⟨j, K⟩ hj ⟨k, h1, rfl⟩ ⟨k', h2, h3⟩
  have := sp _ _ h1
  have := sr _ _ h2
  exact (H j hj k h1).2.2.1 (eq_of_cast (q := q) (by omega) (by omega) h3 ▸ h2)

/-- `JoinsRows` with numbers: the columns are counted from 0 to `q`, where `q` is 0 again, and the
shift `t` leaves room for the squares above the last row. -/
theorem joinsRows_of_last [NeZero q] {p : ℕ → ℕ → Prop} {h t : ℕ} (small : ∀ j k, p j k → k + 1 < h)
    (hl : h ≤ q) (hq : ∀ j k, j + 1 = g → p j k → t + k + 1 ≤ q)
    (H : ∀ R : ℕ × ℕ → ℕ × ℕ → Prop, Equivalence R → (∀ j, R (j, q) (j, 0)) →
      (∀ j < g, ∀ k < q, ¬ p j k → (∀ i, j = i + 1 → ¬ p i k) →
        (j = 0 → ∀ i, i + 1 = g → ∀ k', p i k' → k ≠ t + k') → R (j, k) (j, k + 1)) →
      (∀ j k, j + 1 < g → p j k → R (j, k) (j + 1, k) ∧ R (j, k + 1) (j + 1, k + 1)) →
      (∀ j k, j + 1 = g → p j k → R (j, k) (0, t + k) ∧ R (j, k + 1) (0, t + k + 1)) →
      ∀ j < g, ∀ k < q, R (0, 0) (j, k)) : JoinsRows g (q := q) t (On p) := by
  intro R eq along link
  let f : ℕ × ℕ → ℕ × ZMod q := fun u => (u.1, u.2)
  have all := H (fun u v => R (f u) (f v)) ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩
    (fun j => by simpa [f] using eq.refl _) (fun j hj k hk h1 h2 h3 => ?_) (fun j k hj hp => ?_)
    fun j k hj hp => ?_
  · rintro ⟨j, K⟩ hj
    have := all j hj K.val (ZMod.val_lt K)
    simpa [f] using this
  · have := along (j, k) hj (by rwa [on_cast small (by omega) hk]) ?_
    · simpa [f, right] using this
    · rintro ⟨i, K⟩ hi e ⟨k', h4, rfl⟩
      have := small _ _ h4
      unfold next at e
      simp only at e h4
      split_ifs at e with h5
      · simp only [Prod.mk.injEq] at e
        exact h2 i e.1.symm (eq_of_cast (q := q) (by omega) hk e.2 ▸ h4)
      · simp only [Prod.mk.injEq] at e
        have hi' : i + 1 = g := by simp only at hi; omega
        have := hq i k' hi' h4
        refine h3 e.1.symm i hi' k' h4 ?_
        refine eq_of_cast (q := q) hk (by omega) ?_
        rw [← e.2]; push_cast; ring
  · have := link (j, k) (by simp only; omega) ⟨k, hp, rfl⟩
    simpa [f, right, next, hj] using this
  · have := link (j, k) (by simp only; omega) ⟨k, hp, rfl⟩
    have e : ¬ j + 1 < g := by omega
    simp only [right, next, e, ite_false] at this
    simp only [f]
    push_cast
    refine ⟨?_, ?_⟩
    · convert this.1 using 2; push_cast; ring
    · convert this.2 using 2; push_cast; ring

/-- `joinsRows_of_last` when the shift leaves room for all the `h` columns of the squares. -/
theorem joinsRows_of [NeZero q] {p : ℕ → ℕ → Prop} {h t : ℕ} (small : ∀ j k, p j k → k + 1 < h)
    (hq : t + h ≤ q)
    (H : ∀ R : ℕ × ℕ → ℕ × ℕ → Prop, Equivalence R → (∀ j, R (j, q) (j, 0)) →
      (∀ j < g, ∀ k < q, ¬ p j k → (∀ i, j = i + 1 → ¬ p i k) →
        (j = 0 → ∀ i, i + 1 = g → ∀ k', p i k' → k ≠ t + k') → R (j, k) (j, k + 1)) →
      (∀ j k, j + 1 < g → p j k → R (j, k) (j + 1, k) ∧ R (j, k + 1) (j + 1, k + 1)) →
      (∀ j k, j + 1 = g → p j k → R (j, k) (0, t + k) ∧ R (j, k + 1) (0, t + k + 1)) →
      ∀ j < g, ∀ k < q, R (0, 0) (j, k)) : JoinsRows g (q := q) t (On p) :=
  joinsRows_of_last small (by omega) (fun j k _ hp => by have := small j k hp; omega) H

/-- Going on by `T` from `C`, with one step missing, reaches all of the circle. -/
theorem turn_joined {R : ZMod q → ZMod q → Prop} (eq : Equivalence R) {C T : ZMod q} [NeZero q]
    (on : ∀ K, K ≠ C → K - C ∈ AddSubgroup.zmultiples T → R K (K + T)) {K : ZMod q}
    (hK : K - C ∈ AddSubgroup.zmultiples T) : R C K := by
  classical
  obtain ⟨n, hn⟩ := (mem_multiples_iff_mem_zmultiples.2 hK :)
  simp only at hn
  -- from any place of the circle on to `C`
  have go : ∀ (m : ℕ) (K : ZMod q), K + m • T = C → R K C := by
    intro m
    induction m with
    | zero => intro K h; rw [zero_smul, add_zero] at h; rw [h]; exact eq.refl _
    | succ m ih =>
      intro K h
      by_cases e : K = C
      · rw [e]; exact eq.refl _
      · refine eq.trans (on K e ?_) (ih (K + T) (by rw [← h, succ_nsmul']; abel))
        rw [← h]
        exact ⟨-((m + 1 : ℕ) : ℤ), by simp only [neg_smul, natCast_zsmul]; abel⟩
  have fin := addOrderOf_pos T
  refine eq.symm (go (n * (addOrderOf T - 1)) K ?_)
  have h1 : (n * (addOrderOf T - 1)) • T + n • T = 0 := by
    rw [← add_smul, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel fin, mul_smul,
      addOrderOf_nsmul_eq_zero, smul_zero]
  rw [hn] at h1
  linear_combination h1

/-- `JoinsColumns` with numbers. The squares are in the first `h` columns, and there are `h` circles
of `a`, one through each of these columns. So it is enough to look at `h` columns that close without
a shift. -/
theorem joinsColumns_of [NeZero q] {p r : ℕ → ℕ → Prop} {h t : ℕ}
    (sp : ∀ j k, p j k → k + 1 < h) (sr : ∀ j k, r j k → k + 1 < h) (hh : h = Nat.gcd t q)
    (H : ∀ R : ℕ × ℕ → ℕ × ℕ → Prop, Equivalence R →
      (∀ j k, j < g → k < h → ¬ p j k → ¬ r j k → (∀ i, k = i + 1 → ¬ p j i ∧ ¬ r j i) →
        R (j, k) (after g j, k)) →
      (∀ j k, j < g → p j k ∨ r j k →
        R (j, k) (j, k + 1) ∧ R (after g j, k) (after g j, k + 1)) →
      ∀ j < g, ∀ k < h, R (0, 0) (j, k)) : JoinsColumns g (q := q) t (On p) (On r) := by
  intro R eq up link
  have q0 : 0 < q := NeZero.pos q
  have hd : h ∣ q := hh ▸ Nat.gcd_dvd_right _ _
  have ht : h ∣ t := hh ▸ Nat.gcd_dvd_left _ _
  have hl := Nat.le_of_dvd q0 hd
  have h0 := Nat.pos_of_dvd_of_pos hd q0
  -- nothing changes in the other columns
  have no : ∀ {f : ℕ → ℕ → Prop}, (∀ j k, f j k → k + 1 < h) → ∀ (j : ℕ) (K : ZMod q),
      h ≤ K.val → ¬ On f (j, K) ∧ ∀ v, right v = (j, K) → ¬ On f v := by
    rintro f sf j K hK
    constructor
    · rintro ⟨k, h1, h2⟩
      have := sf _ _ h1
      simp only at h2
      rw [h2, ZMod.val_natCast_of_lt (by omega)] at hK
      omega
    · rintro ⟨i, _⟩ e ⟨k, h1, rfl⟩
      have := sf _ _ h1
      simp only [right, Prod.mk.injEq] at e
      rw [← e.2, ← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega)] at hK
      omega
  have far : ∀ (j : ℕ) (K : ZMod q), j < g → h ≤ K.val → R (j, K) (next g t (j, K)) :=
    fun j K hj hK => up _ hj (no sp j K hK).1 (no sr j K hK).1 fun v hv =>
      ⟨(no sp j K hK).2 v hv, (no sr j K hK).2 v hv⟩
  have col : ∀ (K : ZMod q), h ≤ K.val → ∀ j < g, R (0, K) (j, K) := by
    intro K hK j
    induction j with
    | zero => exact fun _ => eq.refl _
    | succ j ih =>
      intro hj
      have := far j K (by omega) hK
      simp only [next, hj, ite_true] at this
      exact eq.trans (ih (by omega)) this
  -- the circle through a column
  have circle : ∀ k < h, ∀ K : ZMod q, K - k ∈ AddSubgroup.zmultiples ((t : ℕ) : ZMod q) → 0 < g →
      R (0, (k : ZMod q)) (0, K) := by
    intro k hk K hK g0
    refine turn_joined (R := fun K K' => R (0, K) (0, K'))
      ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩ (fun K h1 h2 => ?_) hK
    have hK : h ≤ K.val := by
      by_contra h3
      refine h1 ?_
      have : NeZero h := ⟨h0.ne'⟩
      obtain ⟨z, hz⟩ := h2
      have e := congrArg (ZMod.castHom hd (ZMod h)) hz
      rw [← ZMod.natCast_zmod_val K] at e
      simp only [map_zsmul, map_natCast, map_sub, (ZMod.natCast_eq_zero_iff t h).2 ht,
        smul_zero] at e
      rw [← ZMod.natCast_zmod_val K, eq_of_cast (by omega) hk (sub_eq_zero.1 e.symm)]
    have := far (g - 1) K (by omega) hK
    simp only [next, show ¬ g - 1 + 1 < g by omega, ite_false] at this
    have c := col K hK (g - 1) (by omega)
    exact eq.trans c (by exact_mod_cast this)
  have back : ∀ k < h, 0 < g → R (0, (k : ZMod q)) (0, (k : ZMod q) + ((t : ℕ) : ℤ)) :=
    fun k hk g0 => circle k hk _ ⟨1, by simp⟩ g0
  let f : ℕ × ℕ → ℕ × ZMod q := fun u => (u.1, u.2)
  have nx : ∀ j k, j < g → k < h → ∀ u, R u (next g t (j, (k : ZMod q))) →
      R u (f (after g j, k)) := by
    intro j k hj hk u hu
    unfold next at hu
    unfold after
    simp only at hu
    split_ifs at hu ⊢
    · exact hu
    · exact eq.trans hu (by simpa [f] using eq.symm (back k hk (by omega)))
  have all := H (fun u v => R (f u) (f v)) ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩
    (fun j k hj hk h1 h2 h3 => nx j k hj hk _ (up _ hj (by rwa [on_cast sp hl (by omega)])
      (by rwa [on_cast sr hl (by omega)]) ?_)) fun j k hj hp => ?_
  · -- every place
    rintro ⟨j, K⟩ hj
    rcases Nat.lt_or_ge K.val h with hK | hK
    · have := all j hj _ hK
      simpa [f] using this
    · have hm := Nat.mod_lt K.val h0
      have h1 := all 0 (by omega) _ hm
      refine eq.trans (by simpa [f] using h1) (eq.trans (circle _ hm K ?_ (by omega))
        (col K hK j hj))
      have e : (K - ((K.val % h : ℕ) : ZMod q)) = ((K.val / h * h : ℕ) : ZMod q) := by
        rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
      have b : ((Nat.gcd t q : ℕ) : ZMod q) = t * Nat.gcdA t q := by
        have := congrArg (Int.cast : ℤ → ZMod q) (Nat.gcd_eq_gcd_ab t q)
        simpa using this
      rw [e]
      generalize K.val / h = m
      refine ⟨(m : ℤ) * Nat.gcdA t q, ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      rw [hh, b]; ring
  · rintro ⟨i, _⟩ e
    constructor <;> rintro ⟨k', h4, rfl⟩ <;> simp only [f, right, Prod.mk.injEq] at e
    · have := sp _ _ h4
      have e2 : k' + 1 = k :=
        eq_of_cast (q := q) (by omega) (by omega) (by push_cast; exact e.2)
      exact (h3 k' e2.symm).1 (e.1 ▸ h4)
    · have := sr _ _ h4
      have e2 : k' + 1 = k :=
        eq_of_cast (q := q) (by omega) (by omega) (by push_cast; exact e.2)
      exact (h3 k' e2.symm).2 (e.1 ▸ h4)
  · have hk : k + 1 < h := hp.elim (sp _ _) (sr _ _)
    have l := link (j, k) hj (hp.imp (fun h => ⟨k, h, rfl⟩) fun h => ⟨k, h, rfl⟩)
    refine ⟨by simpa [f, right] using l.1, ?_⟩
    have l2 := l.2
    rw [← next_right] at l2
    have l3 := nx j (k + 1) hj hk (next g t (j, (k : ZMod q)))
      (by simpa [right] using l2)
    exact eq.symm (nx j k hj (by omega) _ (eq.symm l3))

end RowSheet

end LiftedTours
