module

public import MusicConjectures.Paths.EdgeColours

/-!
# Two families of layers joined at once

The points of a finite graph have a row `Y` and a column `X`. Two colours `p`, `p'` are one tour in
each row, and two colours `q`, `q'` one tour in each column. A trade on a square between `p` and `q`
joins two rows for `p` and two columns for `q` at the same time (`Square.merge`). When there are as
many rows as columns, two trades for each new row and column make each colour one tour.

* `Upto`: one colour is one tour in each layer, and the layers up to `k` are joined.
* `Upto.trade`: a trade joins one more layer.
* `Corner`: a square that goes from the layers up to `k` to the layers `k + 1`, both ways.
* `exists_one_of_squares`: two layers for each colour, which may differ from one colour to another,
  and one square for each colour.
* **`exists_one_of_corners`**: with two such squares for each `k`, each colour becomes one tour.
-/

@[expose] public section

namespace EdgeColours

open SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V} {κ κ₀ : Sym2 V → ι} {p q p' q' i : ι} {x y z w : V}
  {L X Y : V → ℕ} {k : ℕ}

/-- The colour `i` is one tour in each layer, and the layers up to `k` are joined. -/
structure Upto (G : SimpleGraph V) (κ : Sym2 V → ι) (i : ι) (L : V → ℕ) (k : ℕ) : Prop where
  keep : ∀ v u, (part G κ i).Adj v u → L v = L u ∨ (L v ≤ k ∧ L u ≤ k)
  one : ∀ β : V → Bool, (∀ v u, (part G κ i).Adj v u → β v = β u) →
    ∀ v u, L v = L u ∨ (L v ≤ k ∧ L u ≤ k) → β v = β u

theorem Upto.congr {κ' : Sym2 V → ι} (h : Upto G κ i L k) (e : part G κ' i = part G κ i) :
    Upto G κ' i L k :=
  ⟨by rw [e]; exact h.keep, by rw [e]; exact h.one⟩

theorem Upto.all (h : Upto G κ i L k) (le : ∀ v, L v ≤ k) : One G κ i :=
  fun β hβ v u => h.one β hβ v u (Or.inr ⟨le v, le u⟩)

/-- **One more layer.** The edge `x y` is in the layers joined, and `z w` in the next layer. -/
theorem Upto.trade [Finite V] [DecidableEq V] (h : Upto G κ p L k) (f : Fair G κ) (hpq : p ≠ q)
    (S : Square G κ p q x y z w) (hx : L x ≤ k) (hz : L z = k + 1) :
    Upto G (trade κ p q x y z w) p L (k + 1) := by
  have hy : L y ≤ k := by rcases h.keep _ _ S.xy with e | e <;> omega
  have hw : L w = k + 1 := by rcases h.keep _ _ S.zw with e | e <;> omega
  constructor
  · intro v u a
    rcases (S.part_trade hpq).1 a with ⟨a, -⟩ | a | a
    · rcases h.keep _ _ a with e | e
      · exact Or.inl e
      · exact Or.inr (by omega)
    all_goals
      rcases Sym2.eq_iff.1 a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inr (by omega)
  · intro β hβ
    have old := S.symm.merge hpq.symm f (Z := fun v => decide (L v ≤ k))
      (fun v u a => decide_eq_decide.2 (by rcases h.keep _ _ a with e | e <;> omega))
      (by simp [hx, hz]) (β := β) (by rw [← S.trade_symm]; exact hβ)
    have xz : β x = β z := hβ _ _ ((S.part_trade hpq).2 (Or.inr (Or.inl rfl)))
    have near : ∀ v, L v ≤ k + 1 → β v = β x := fun v hv => by
      by_cases a : L v ≤ k
      · exact h.one β old _ _ (Or.inr ⟨a, hx⟩)
      · exact (h.one β old _ _ (Or.inl (by omega))).trans xz.symm
    rintro v u (e | e)
    · exact h.one β old _ _ (Or.inl e)
    · exact (near v e.1).trans (near u e.2).symm

/-- A square whose edges of colour `p` go from the columns up to `k` to the column `k + 1`, and
those of colour `q` from the rows up to `k` to the row `k + 1`. -/
def Corner (G : SimpleGraph V) (κ : Sym2 V → ι) (X Y : V → ℕ) (k : ℕ) (p q : ι) : Prop :=
  ∃ x y z w, Square G κ p q x y z w ∧ X x ≤ k ∧ X y = k + 1 ∧ Y x ≤ k ∧ Y z = k + 1

/-- The colouring after some trades in the rows and columns up to `k`. -/
structure Grown (G : SimpleGraph V) (κ₀ κ : Sym2 V → ι) (X Y : V → ℕ) (k : ℕ) (p p' q q' : ι) :
    Prop where
  fair : Fair G κ
  rows : Upto G κ p Y k ∧ Upto G κ p' Y k
  cols : Upto G κ q X k ∧ Upto G κ q' X k
  far : ∀ v u, k < X v ∨ k < Y v → κ s(v, u) = κ₀ s(v, u)

theorem Grown.symm (h : Grown G κ₀ κ X Y k p p' q q') : Grown G κ₀ κ X Y k p p' q' q :=
  ⟨h.fair, h.rows, h.cols.symm, h.far⟩

/-- **One more row and one more column**, with two trades. -/
theorem Grown.succ [Finite V] [DecidableEq V] (h : Grown G κ₀ κ X Y k p p' q q')
    (ne : p ≠ p' ∧ q ≠ q' ∧ p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q')
    (c : Corner G κ₀ X Y k p q) (c' : Corner G κ₀ X Y k p' q') :
    ∃ κ', Grown G κ₀ κ' X Y (k + 1) p p' q q' := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne
  -- the corners of a square, and its edges before the step
  have get : ∀ {r s : ι}, Upto G κ r Y k → Upto G κ s X k → Corner G κ₀ X Y k r s →
      ∃ x y z w, Square G κ r s x y z w ∧ X x ≤ k ∧ X y = k + 1 ∧ Y x ≤ k ∧ Y z = k + 1 ∧
        ∀ v ∈ ({x, y, z, w} : Set V), X v ≤ k + 1 ∧ Y v ≤ k + 1 := by
    rintro r s hr hs ⟨x, y, z, w, S, h1, h2, h3, h4⟩
    have xy : (part G κ r).Adj x y := by
      refine ⟨S.xy.1, ?_⟩
      rw [Sym2.eq_swap, h.far y x (Or.inl (by omega)), Sym2.eq_swap]; exact S.xy.2
    have xz : (part G κ s).Adj x z := by
      refine ⟨S.xz.1, ?_⟩
      rw [Sym2.eq_swap, h.far z x (Or.inr (by omega)), Sym2.eq_swap]; exact S.xz.2
    have zw : (part G κ r).Adj z w :=
      ⟨S.zw.1, by rw [h.far z w (Or.inr (by omega))]; exact S.zw.2⟩
    have yw : (part G κ s).Adj y w :=
      ⟨S.yw.1, by rw [h.far y w (Or.inl (by omega))]; exact S.yw.2⟩
    refine ⟨x, y, z, w, ⟨xy, zw, xz, yw, S.xw, S.yz⟩, h1, h2, h3, h4, ?_⟩
    have a1 := hr.keep _ _ xy; have a2 := hr.keep _ _ zw
    have a3 := hs.keep _ _ xz; have a4 := hs.keep _ _ yw
    rintro v (rfl | rfl | rfl | rfl) <;> omega
  obtain ⟨x, y, z, w, S, h1, h2, h3, h4, h5⟩ := get h.rows.1 h.cols.1 c
  obtain ⟨x', y', z', w', S', h1', h2', h3', h4', h5'⟩ := get h.rows.2 h.cols.2 c'
  -- the first trade leaves the second square as it is
  have e1 := part_trade_other n1.symm n5 S
  have e2 := part_trade_other n4.symm n2.symm S
  have T : Square G (trade κ p q x y z w) p' q' x' y' z' w' :=
    ⟨by rw [e1]; exact S'.xy, by rw [e1]; exact S'.zw, by rw [e2]; exact S'.xz,
      by rw [e2]; exact S'.yw, S'.xw, S'.yz⟩
  have f := h.fair.trade S n3
  have g1 := h.rows.1.trade h.fair n3 S h3 h4
  have g2 := h.cols.1.trade h.fair n3.symm S.symm h1 h2
  rw [← S.trade_symm] at g2
  have g3 := (h.rows.2.congr e1).trade f n6 T h3' h4'
  have g4 := (h.cols.2.congr e2).trade f n6.symm T.symm h1' h2'
  rw [← T.trade_symm] at g4
  refine ⟨_, f.trade T n6, ⟨g1.congr (part_trade_other n1 n4 T), g3⟩,
    ⟨g2.congr (part_trade_other n5.symm n2 T), g4⟩, fun v u hv => ?_⟩
  have out : ∀ {a b c d : V}, (∀ v ∈ ({a, b, c, d} : Set V), X v ≤ k + 1 ∧ Y v ≤ k + 1) →
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := fun H => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> have := H v (by simp) <;> omega
  obtain ⟨o1, o2, o3, o4⟩ := out h5
  obtain ⟨o1', o2', o3', o4'⟩ := out h5'
  rw [← h.far v u (by omega)]
  simp [EdgeColours.trade, o1, o2, o3, o4, o1', o2', o3', o4']

/-- **As many rows as columns.** Each colour becomes one tour, with two squares for each new row and
column. -/
theorem exists_one_of_corners [Finite V] (f : Fair G κ₀)
    (ne : p ≠ p' ∧ q ≠ q' ∧ p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q')
    (rows : Upto G κ₀ p Y 0 ∧ Upto G κ₀ p' Y 0) (cols : Upto G κ₀ q X 0 ∧ Upto G κ₀ q' X 0)
    {M : ℕ} (hX : ∀ v, X v ≤ M) (hY : ∀ v, Y v ≤ M)
    (corner : ∀ k < M, (Corner G κ₀ X Y k p q ∧ Corner G κ₀ X Y k p' q') ∨
      (Corner G κ₀ X Y k p q' ∧ Corner G κ₀ X Y k p' q)) :
    ∃ κ, Fair G κ ∧ One G κ p ∧ One G κ p' ∧ One G κ q ∧ One G κ q' := by
  classical
  have key : ∀ k ≤ M, ∃ κ, Grown G κ₀ κ X Y k p p' q q' := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨κ₀, f, rows, cols, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨κ, h⟩ := ih (by omega)
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne
      rcases corner k (by omega) with ⟨c, c'⟩ | ⟨c, c'⟩
      · exact h.succ ⟨n1, n2, n3, n4, n5, n6⟩ c c'
      · obtain ⟨κ', h'⟩ := h.symm.succ ⟨n1, n2.symm, n4, n3, n6, n5⟩ c c'
        exact ⟨κ', h'.symm⟩
  obtain ⟨κ, h⟩ := key M le_rfl
  exact ⟨κ, h.fair, h.rows.1.all hY, h.rows.2.all hY, h.cols.1.all hX, h.cols.2.all hX⟩

/-- **Two layers.** One trade between the layers makes the colour one tour. -/
theorem Upto.one_trade [Finite V] [DecidableEq V] (h : Upto G κ p L 0) (f : Fair G κ) (hpq : p ≠ q)
    (S : Square G κ p q x y z w) (le : ∀ v, L v ≤ 1) (ne : L x ≠ L z) :
    One G (EdgeColours.trade κ p q x y z w) p := by
  have hx := le x
  have hz := le z
  rcases Nat.eq_zero_or_pos (L x) with h0 | h0
  · exact (h.trade f hpq S h0.le (by omega)).all le
  · rw [trade_turn]
    exact (h.trade f hpq S.turn (by omega) (by omega)).all le

/-- **Two layers for each colour.** One trade between `p` and `q`, and one between `p'` and `q'`. -/
theorem exists_one_of_squares [Finite V] (f : Fair G κ)
    (ne : p ≠ p' ∧ q ≠ q' ∧ p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q') {Y' X' : V → ℕ}
    (hp : Upto G κ p Y 0) (hp' : Upto G κ p' Y' 0) (hq : Upto G κ q X 0) (hq' : Upto G κ q' X' 0)
    (le : ∀ v, (Y v ≤ 1 ∧ Y' v ≤ 1) ∧ X v ≤ 1 ∧ X' v ≤ 1)
    (s : ∃ x y z w, Square G κ p q x y z w ∧ Y x ≠ Y z ∧ X x ≠ X y)
    (s' : ∃ x y z w, Square G κ p' q' x y z w ∧ Y' x ≠ Y' z ∧ X' x ≠ X' y) :
    ∃ κ', Fair G κ' ∧ One G κ' p ∧ One G κ' p' ∧ One G κ' q ∧ One G κ' q' := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne
  obtain ⟨x, y, z, w, S, h1, h2⟩ := s
  obtain ⟨x', y', z', w', S', h1', h2'⟩ := s'
  have e1 := part_trade_other n1.symm n5 S
  have e2 := part_trade_other n4.symm n2.symm S
  have T : Square G (trade κ p q x y z w) p' q' x' y' z' w' :=
    ⟨by rw [e1]; exact S'.xy, by rw [e1]; exact S'.zw, by rw [e2]; exact S'.xz,
      by rw [e2]; exact S'.yw, S'.xw, S'.yz⟩
  have g := f.trade S n3
  have o1 := hp.one_trade f n3 S (fun v => (le v).1.1) h1
  have o2 := hq.one_trade f n3.symm S.symm (fun v => (le v).2.1) h2
  rw [← S.trade_symm] at o2
  have o3 := (hp'.congr e1).one_trade g n6 T (fun v => (le v).1.2) h1'
  have o4 := (hq'.congr e2).one_trade g n6.symm T.symm (fun v => (le v).2.2) h2'
  rw [← T.trade_symm] at o4
  refine ⟨_, g.trade T n6, ?_, o3, ?_, o4⟩
  · unfold One; rw [part_trade_other n1 n4 T]; exact o1
  · unfold One; rw [part_trade_other n5.symm n2 T]; exact o2

end EdgeColours
