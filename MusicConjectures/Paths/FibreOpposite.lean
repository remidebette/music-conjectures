module

public import MusicConjectures.Paths.FibreSquare

/-!
# Three Hamilton cycles from one alternating square, the other way round

`FibreSquare.lean` exchanges the edges of a square `x`, `y`, `y'`, `x'` between two tours, when its
two edges on the second tour point the same way, from `x'` to `x` and from `y'` to `y`. Here they
point opposite ways, from `x'` to `x` and from `y` to `y'`.

**`isHamiltonDecomposableInto_of_opposite`**: such a square serves as well, under the same
conditions on the directions `u`, `u'` along the two tours.

The switch that leaves the fibre of `y` must keep the edge `y — y'`. Its label is then given, and
`exists_labels_opposite` chooses the others. When the second tour closes at `a + b`, this works for
one of the two orders of `a`, `b`, so the names are exchanged when necessary (`Wheel.swap`). The
method is our own.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks Wheel

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n j q : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {x y x' y' w : A} {d : Bool} {κ : Fin 4}

/-! ### The labels -/

theorem label_moved : ∀ (d : Bool) (k : Fin 4), label d (plus (turnBy d) k) = label d k ∧
    label (!d) (plus (turnBy d) k) = !label (!d) k := by decide

/-- **The labels.** The second switch leaves the place `k` moved along `d`, whose edge it has to
keep, and arrives at one end of the gap `q`. The first one arrives elsewhere. -/
theorem exists_labels_opposite {m : ℕ} (hm : 5 ≤ m) (mo : m % 2 = 1) {i₁ i₂ : ℕ} (hq : q < m)
    (h1 : i₁ ≠ q) (h1' : i₁ ≠ q + 1) (h2 : i₂ = q ∨ i₂ = q + 1) (κ₁ κ₂ κ k : Fin 4) (d c : Bool)
    (hh : h = 0 ∨ h = 3 ∧ odd q = d) :
    ∃ (τ : ℕ → Bool) (t₁ l₁ t₂ l₂ : Bool) (v : Fin 4), Cut h d t₁ l₁ t₂ l₂ (plus v k) ∧
      (!τ (m - 1)) = (c ^^ τ 0) ∧ Free m τ i₁ κ₁ t₁ l₁ ∧ Free m τ i₂ κ₂ t₂ l₂ ∧
      label (odd q) (plus v κ) ≠ τ q ∧ (t₁ = t₂ → l₁ ≠ l₂ ∧ h = 0) ∧
      label t₂ (plus (turnBy d) (plus v k)) ≠ l₂ := by
  have nn : ∀ x : Bool, (!x) ≠ x := by decide
  have ends := exists_run (m := m) (by omega) c
  by_cases dq : odd q = d
  swap
  · -- along the direction of the gap for the first switch, along the other one for the second
    obtain rfl : h = 0 := hh.resolve_right fun e => dq e.2
    have dq : odd q = !d := by revert dq; cases odd q <;> cases d <;> decide
    obtain ⟨τ, -, -, e⟩ := ends false false m m (fun h => absurd h (lt_irrefl _))
    obtain ⟨l₁, f1⟩ := exists_free m i₁ τ κ₁ (!d)
    obtain ⟨l₂, f2⟩ := exists_free m i₂ τ κ₂ d
    obtain ⟨v, h3, h4⟩ := move_table d (!l₂) (!τ q) k κ
    exact ⟨τ, !d, l₁, d, l₂, v, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, by rw [h3, Bool.not_not]⟩)⟩,
      e, f1, f2, by rw [dq, h4]; exact nn _, fun h => absurd h (nn d), by
      rw [(label_moved _ _).1, h3]; exact nn _⟩
  rcases hh with rfl | ⟨rfl, -⟩
  swap
  · obtain ⟨τ, -, -, e⟩ := ends false false m m (fun h => absurd h (lt_irrefl _))
    obtain ⟨l₁, f1⟩ := exists_free m i₁ τ κ₁ d
    obtain ⟨l₂, f2⟩ := exists_free m i₂ τ κ₂ (!d)
    obtain ⟨v, h3, h4⟩ := move_table d (!τ q) l₂ κ k
    exact ⟨τ, d, l₁, !d, l₂, v, Or.inr ⟨rfl, rfl, rfl⟩, e, f1, f2, by rw [dq, h3]; exact nn _,
      fun h => absurd h.symm (nn d), by rw [(label_moved _ _).2, h4]; exact nn _⟩
  obtain ⟨p₁, u1, u1'⟩ := exists_place m i₁ d
  by_cases ok : p₁ < m → ¬ (p₁ = 0 ∧ q = m - 1) ∧ ¬ (q = 0 ∧ p₁ = m - 1)
  · -- along `d`, then along the other direction
    obtain ⟨τ, t1, t2, e⟩ := ends (!label d κ₁) (!(true ^^ label d k ^^ label d κ)) p₁ q
      fun h3 _ => ⟨fun h4 => by have := (u1' h3).1; omega, ok h3⟩
    obtain ⟨l₂, f2⟩ := exists_free m i₂ τ κ₂ (!d)
    obtain ⟨v, h3, h4⟩ := move_table d true l₂ k k
    refine ⟨τ, d, false, !d, l₂, v, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, by rw [h3]; rfl⟩⟩, e,
      fun p h5 h6 h7 => ?_, f2, ?_, fun h => absurd h.symm (nn d), by
        rw [(label_moved _ _).2, h4]; exact nn _⟩
    · obtain rfl := u1 p h5 h6 h7
      rw [t1 h5, Bool.xor_false]
      exact nn _
    · rw [dq, t2 hq, ← h3, label_plus, label_plus]
      cases label d v <;> cases label d k <;> cases label d κ <;> decide
  -- twice along the other direction
  obtain ⟨m1, ok⟩ := Classical.not_imp.1 ok
  obtain ⟨a1, b1⟩ := u1' m1
  obtain ⟨r₁, w1, w1'⟩ := exists_place m i₁ (!d)
  obtain ⟨r₂, w2, w2'⟩ := exists_place m i₂ (!d)
  have par : ∀ {p : ℕ}, (!d) = odd p → p % 2 ≠ q % 2 := by
    intro p h1 h2
    refine nn d (h1.trans (Eq.trans ?_ dq))
    simp only [odd, h2]
  obtain ⟨τ, t1, t2, e⟩ := ends (!(label (!d) κ₁ ^^ false)) (!(label (!d) κ₂ ^^ true)) r₁ r₂
    fun h1 h2 => by
      obtain ⟨a3, b3⟩ := w1' h1
      obtain ⟨a4, b4⟩ := w2' h2
      have c1 := par b3
      have c2 := par b4
      omega
  obtain ⟨v, h3, h4⟩ := move_table d (!τ q) true κ k
  refine ⟨τ, !d, false, !d, true, v, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, e,
    fun p h4 h5 h6 => ?_, fun p h4 h5 h6 => ?_, by rw [dq, h3]; exact nn _,
    fun _ => ⟨by decide, rfl⟩, by rw [(label_moved _ _).2, h4]; decide⟩
  · obtain rfl := w1 p h4 h5 h6
    rw [t1 h4]
    exact nn _
  · obtain rfl := w2 p h4 h5 h6
    rw [t2 h4]
    exact nn _

/-! ### The names of `a` and `b` exchanged -/

/-- `a` and `b` exchanged, among the four places of a fibre. -/
def other : Fin 4 → Fin 4 := ![0, 2, 1, 3]

theorem other_facts : (∀ k, other (other k) = k) ∧ (∀ k l, other (plus k l) =
    plus (other k) (other l)) ∧ (∀ d, other (turnBy d) = turnBy (!d)) := by decide

theorem spot_other (k : Fin 4) : spot a b (other k) = spot b a k := by
  fin_cases k
  exacts [rfl, rfl, rfl, add_comm a b]

theorem Wheel.swap (W : Wheel a b n P f h) :
    Wheel b a n P (fun i k => f i (other k)) (other h) where
  pos := W.pos
  bij := by
    have h1 : Function.Bijective fun z : Fin n × Fin 4 => (z.1, other z.2) :=
      ⟨fun p q e => by
        simp only [Prod.mk.injEq] at e
        exact Prod.ext e.1 (by rw [← other_facts.1 p.2, e.2, other_facts.1]),
        fun q => ⟨(q.1, other q.2), by simp only [other_facts.1]⟩⟩
    exact W.bij.comp h1
  turn i k := by rw [W.turn, other_facts.2.1, other_facts.1]
  step i k := W.step _ _
  add i k v := by rw [other_facts.2.1, W.add, spot_other]

theorem Wheel.Side.swap {u : A → Bool} (s : Side a b P u) : Side b a P u :=
  ⟨s.go, fun z t => by cases t; exacts [s.along z true, s.along z false]⟩

/-! ### The square -/

/-- The theorem, for two tours counted from `x`. -/
theorem of_frame [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A} {k₀ : Fin 4}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh : h' = 0 ∨ h' = 3 ∧ odd q = d) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (fx : f (n - 2) 0 = x) (ys : ∀ v, f (n - 1) v = y + spot a b v)
    (gx : g 0 0 = x) (gy : y = g j (turnBy d)) (j0 : j ≠ 0) (jn : j < n) (hy : P x = y)
    (hx' : P' x' = x) (hy' : P' y = y')
    (hw : (w = x' ∧ P w = y' ∧ u w = u x) ∨ (w = y' ∧ P w = x' ∧ u w ≠ u x)) (hq : q < n)
    (ew : w = f q k₀) (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have back0 : ∀ v, g (n - 1) (plus h' v) = x' + spot a b v := fun v => by
    apply P'.injective
    rw [W'.step, W'.comm, hx', show n - 1 + 1 = 0 + n by omega, W'.turn, plus_twice, ← gx, ← W'.add,
      plus_right_zero]
  have forj : ∀ v, g (j + 1) (plus v (turnBy d)) = y' + spot a b v := fun v => by
    rw [W'.add, ← W'.step, ← gy, hy']
  have j1 : j ≠ 1 := by
    rintro rfl
    refine c3 (turnBy d) ?_
    rw [gy, ← W'.add, plus_self, ← gx, W'.step]
  have jl : j ≠ n - 1 := by
    rintro rfl
    refine c1 (plus h' (turnBy d)) ?_
    rw [← hy', gy, W'.step, show n - 1 + 1 = 0 + n by omega, W'.turn, ← gx, ← W'.add,
      plus_right_zero]
  -- the fibres where the two switches arrive
  obtain ⟨i₁, hi₁, κ₁, e₁⟩ := W.exists_at (g 1 0)
  obtain ⟨i₂, hi₂, κ₂, e₂⟩ := W.exists_at (g (j + 1) 0)
  have xs : ∀ v, f (n - 2) v = x + spot a b v := fun v => by rw [← fx, ← W.add, plus_right_zero]
  have x'x : ∀ v, x' ≠ x + spot a b v := fun v e => by
    have h1 := back0 v
    rw [e, add_assoc, ← spot_plus ha hb, plus_self, show x + spot a b 0 = x from add_zero x, ← gx]
      at h1
    have := (fibre_eq W' (by omega) W'.pos h1).1
    omega
  have y'y : ∀ v, y' ≠ y + spot a b v := fun v e => by
    have h1 := forj v
    rw [e, add_assoc, ← spot_plus ha hb, plus_self, show y + spot a b 0 = y from add_zero y, gy]
      at h1
    have := (fibre_eq W' (by omega) jn h1).1
    omega
  have qm : q < n - 3 := by
    have w1 : ∀ v, w ≠ x + spot a b v := by
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [x'x, c1]
    have w2 : ∀ v, w ≠ y + spot a b v := by
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [c2, y'y]
    have w3 : ∀ v, P w ≠ x + spot a b v := by
      rcases hw with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1]
      exacts [c1, x'x]
    have h1 : q ≠ n - 2 := by rintro rfl; exact w1 k₀ (ew.trans (xs k₀))
    have h2 : q ≠ n - 1 := by rintro rfl; exact w2 k₀ (ew.trans (ys k₀))
    have h3 : q ≠ n - 3 := by
      rintro rfl
      refine w3 k₀ ?_
      rw [ew, W.step, ← xs]
      congr 1
      omega
    omega
  -- `x'` and `y'` are in the fibres `q` and `q + 1` of the first tour
  have ew' : P w = f (q + 1) k₀ := by rw [ew, W.step]
  have at1 : ∀ i ≤ q + 1, ∀ k, x' ≠ y' ∧ ((i = q ∨ i = q + 1) → (∃ v, f i k = x' + spot a b v) ∨
      ∃ v, f i k = y' + spot a b v) := by
    intro i _ k
    refine ⟨fun e => ?_, ?_⟩
    · have h1 : f q k₀ = f (q + 1) k₀ := by
        rw [← ew, ← ew']
        rcases hw with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
        exacts [by rw [h1, e], by rw [h1, e]]
      have := (fibre_eq W (by omega) (by omega) h1).1
      omega
    · have go : ∀ i, f i k = f i k₀ + spot a b (plus k k₀) := fun i => by
        rw [← W.add, plus_comm k, plus_comm, plus_twice]
      rintro (rfl | rfl) <;> rw [go]
      · rw [← ew]
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
      · rw [← ew']
        rcases hw with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1]
        exacts [Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
  have i1q : ¬ (i₁ = q ∨ i₁ = q + 1) := by
    intro h1
    rcases (at1 i₁ (by omega) κ₁).2 h1 with ⟨v, h2⟩ | ⟨v, h2⟩
    · rw [← e₁, ← back0] at h2
      have := (fibre_eq W' (by omega) (by omega) h2).1
      omega
    · rw [← e₁, ← forj] at h2
      have := (fibre_eq W' (by omega) (by omega) h2).1
      omega
  have i2q : i₂ = q ∨ i₂ = q + 1 := by
    have h1 : f i₂ (plus (turnBy d) κ₂) = y' := by
      rw [W.add, ← e₂, ← hy', gy, W'.step, ← W'.add, plus_right_zero]
    rcases hw with ⟨-, h2, -⟩ | ⟨h2, -⟩
    · rw [← h2, ew'] at h1
      exact Or.inr (fibre_eq W hi₂ (by omega) h1).1
    · rw [← h2, ew] at h1
      exact Or.inl (fibre_eq W hi₂ hq h1).1
  obtain ⟨τ, t₁, l₁, t₂, l₂, v, C, last, f1, f2, free, diff, keep⟩ := exists_labels_opposite
    (m := n - 3) (h := h') (by omega) (by omega) qm (fun h => i1q (Or.inl h))
    (fun h => i1q (Or.inr h)) i2q κ₁ κ₂ k₀ 0 d (label false h) hh
  rw [plus_right_zero] at C keep
  have B := beside_two W W' large gx fx ys gy j0 jn hi₁ e₁ hi₂ e₂ f1 f2 diff
  have uv : ∀ z z', u z = u z' → u (z + spot a b v) = u (z' + spot a b v) := fun z z' e => by
    rw [s.spot, s.spot, e]
  have uv' : ∀ z z', u z ≠ u z' → u (z + spot a b v) ≠ u (z' + spot a b v) := fun z z' e e' => by
    rw [s.spot, s.spot] at e'
    exact e (Bool.xor_left_inj.1 e')
  have cancel : ∀ {z z' : A}, z ≠ z' → z + spot a b v ≠ z' + spot a b v := fun e e' =>
    e (add_right_cancel e')
  have zero : ∀ z : A, z + spot a b 0 = z := fun z => add_zero z
  have xy : x ≠ y := fun e => by
    have := (fibre_eq W (k := 0) (l := 0) (by omega) (by omega)
      ((fx.trans e).trans ((ys 0).trans (zero y)).symm)).1
    omega
  refine of_labels (x := x + spot a b v) (y := y + spot a b v) (x' := x' + spot a b v)
    (y' := y' + spot a b v) (w := w + spot a b v) (w' := y + spot a b v) B W W' (by omega)
    (by omega) (by omega) last (by omega) jn C ha hb ab turn hG inj s s' ?_ ?_ (cancel xy)
    (cancel fun e => x'x 0 ?_) (cancel fun e => c1 0 ?_) (cancel fun e => c2 0 ?_)
    (cancel fun e => y'y 0 ?_) (cancel (at1 q (by omega) 0).1) ?_ ?_ ?_ ?_ (fun t => ?_)
    (fun t => ?_) (fun t => ?_) fun t => ?_
  · rw [← gx, ← W'.add, plus_right_zero]
  · rw [gy, ← W'.add, plus_comm]
  · rw [zero, e]
  · rw [zero, e]
  · rw [zero, e]
  · rw [zero, e]
  · rw [W.comm, hy]
  · rw [W'.comm, hx']
  · exact Or.inr ⟨rfl, by rw [W'.comm, hy']⟩
  · rcases hw with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨rfl, by rw [W.comm, h1], uv _ _ h2⟩
    · exact Or.inr ⟨rfl, by rw [W.comm, h1], uv' _ _ h2⟩
  · rw [← xs, W.mark_at _ (by omega)]
    simp only [run, decide_eq_false_iff_not, not_and]
    omega
  · rw [ew, ← W.add, W.mark_at _ hq]
    simp only [run, decide_eq_false_iff_not, not_and]
    rintro - rfl
    exact free
  · rw [← back0, W'.mark_at _ (by omega)]
    simp only [both, decide_eq_false_iff_not]
    omega
  · rw [gy, ← W'.add, W'.mark_at _ jn, plus_comm]
    simp only [both, decide_eq_false_iff_not, not_or, not_and]
    refine ⟨fun h1 => absurd h1 j0, ?_⟩
    rintro - rfl
    exact keep

/-- **Three tours from one alternating square, the other way round.** `x — y` and `x' — y'` are on
the first tour, `x' — x` and `y — y'` on the second one, in opposite directions. The two other
conditions are on the directions `u`, `u'` along the two tours. -/
theorem isHamiltonDecomposableInto_of_opposite [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh' : h' = 0 ∨ h' = 3) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (hy : P x = y) (hx' : P' x' = x) (hy' : P' y = y')
    (hw : (P x' = y' ∧ u x' = u x) ∨ (P y' = x' ∧ u y' ≠ u x)) (ne : u' x ≠ u' y)
    (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  obtain ⟨w, hw⟩ : ∃ w, (w = x' ∧ P w = y' ∧ u w = u x) ∨ (w = y' ∧ P w = x' ∧ u w ≠ u x) := by
    rcases hw with h1 | h1
    exacts [⟨x', Or.inl ⟨rfl, h1⟩⟩, ⟨y', Or.inr ⟨rfl, h1⟩⟩]
  obtain ⟨f, g, j, d, W, W', fx, ys, gx, gy, j0, jn⟩ := exists_frame W W' (by omega) s' hy ne
  obtain ⟨q, hq, κ, ew⟩ := W.exists_at w
  by_cases dq : h' = 0 ∨ h' = 3 ∧ odd q = d
  · exact of_frame W W' even large dq ha hb ab turn hG inj s s' fx ys gx gy j0 jn hy hx' hy' hw hq
      ew c1 c2 c3
  -- the same with the names of `a` and `b` exchanged
  obtain rfl : h' = 3 := hh'.resolve_left fun e => dq (Or.inl e)
  have dq : odd q = !d := by
    have : odd q ≠ d := fun e => dq (Or.inr ⟨rfl, e⟩)
    revert this
    cases odd q <;> cases d <;> decide
  refine of_frame W.swap W'.swap even large (Or.inr ⟨rfl, dq⟩) hb ha ab.symm
    (fun y => (turn y).symm) hG inj s.swap s'.swap fx (fun v => ?_) gx ?_ j0 jn hy hx' hy' hw hq
    (k₀ := other κ) ?_ (fun v => ?_) (fun v => ?_) fun v => ?_
  · rw [ys, spot_other]
  · rw [gy, other_facts.2.2, Bool.not_not]
  · rw [ew, other_facts.1]
  · rw [← spot_other]
    exact c1 _
  · rw [← spot_other]
    exact c2 _
  · rw [← spot_other]
    exact c3 _

/-! ### A tour the other way round -/

/-- The tour `P` run backwards. -/
theorem Wheel.reverse (W : Wheel a b n P f h) :
    Wheel a b n P.symm (fun i k => (P.symm ^ i) (f 0 k)) h := by
  have at_ : ∀ i ≤ n, ∀ k, (P.symm ^ i) (f 0 k) = f (n - i) (plus h k) := by
    intro i hi k
    have h1 := W.iterate i (n - i) (plus h k)
    rw [Nat.sub_add_cancel hi, ← Nat.zero_add n, W.turn, plus_twice, Nat.zero_add] at h1
    rw [← h1, ← Equiv.Perm.mul_apply, show P.symm = P⁻¹ from rfl, inv_pow, inv_mul_cancel]
    rfl
  have com : ∀ (z : A) (v : Fin 4), P.symm (z + spot a b v) = P.symm z + spot a b v := fun z v => by
    rw [Equiv.symm_apply_eq, W.comm, Equiv.apply_symm_apply]
  refine ⟨W.pos, ⟨?_, fun z => ?_⟩, fun i k => ?_, fun i k => ?_, fun i k v => ?_⟩
  · rintro ⟨⟨i, hi⟩, k⟩ ⟨⟨j, hj⟩, l⟩ e
    change (P.symm ^ i) (f 0 k) = (P.symm ^ j) (f 0 l) at e
    rw [at_ i hi.le, at_ j hj.le] at e
    have zero : ∀ k, f (n - 0) (plus h k) = f 0 k := fun k => by
      rw [← at_ 0 (Nat.zero_le _)]; rfl
    have key : i = j ∧ k = l := by
      rcases Nat.eq_zero_or_pos i with rfl | i0 <;> rcases Nat.eq_zero_or_pos j with rfl | j0
      · rw [zero, zero] at e
        exact fibre_eq W W.pos W.pos e
      · rw [zero] at e
        have := (fibre_eq W W.pos (by omega) e).1
        omega
      · rw [zero] at e
        have := (fibre_eq W (by omega) W.pos e).1
        omega
      · obtain ⟨h1, h2⟩ := fibre_eq W (by omega) (by omega) e
        exact ⟨by omega, by rw [← plus_twice h k, h2, plus_twice]⟩
    obtain ⟨rfl, rfl⟩ := key
    rfl
  · obtain ⟨i, hi, k, rfl⟩ := W.exists_at z
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact ⟨(⟨0, hi⟩, k), rfl⟩
    · refine ⟨(⟨n - i, by omega⟩, plus h k), ?_⟩
      change (P.symm ^ (n - i)) (f 0 (plus h k)) = _
      rw [at_ _ (by omega), plus_twice, Nat.sub_sub_self hi.le]
  · rw [pow_add, Equiv.Perm.mul_apply, at_ n le_rfl, Nat.sub_self]
  · change P.symm ((P.symm ^ i) (f 0 k)) = (P.symm ^ (i + 1)) (f 0 k)
    rw [pow_succ', Equiv.Perm.mul_apply]
  · induction i with
    | zero => exact W.add 0 k v
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, com]

theorem Wheel.Side.reverse {u : A → Bool} (s : Side a b P u) : Side a b P.symm u :=
  ⟨fun z => by rw [← s.go, P.apply_symm_apply], s.along⟩

omit [AddCommGroup A] in
/-- The moves with the first tour run backwards. -/
theorem move_reverse {Q : Equiv.Perm A} (x : A) : move ![P.symm, P', Q] x =
    move ![P, P', Q] x ∘ fun m => (m.1, if m.1 = 0 then !m.2 else m.2) := by
  funext ⟨i, d⟩
  fin_cases i <;> cases d <;> rfl

theorem flip_involutive : Function.Involutive fun m : Fin 3 × Bool =>
    (m.1, if m.1 = 0 then !m.2 else m.2) := by
  rintro ⟨i, d⟩
  fin_cases i <;> cases d <;> rfl

/-- The same square, when the first tour goes round its two edges the same way: from `x` to `y` and
from `y'` to `x'`, or from `y` to `x` and from `x'` to `y'`. -/
theorem isHamiltonDecomposableInto_of_round [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh' : h' = 0 ∨ h' = 3) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (hy : (P x = y ∧ P y' = x') ∨ (P y = x ∧ P x' = y')) (hu : u y' ≠ u x)
    (hx' : P' x' = x) (hy' : P' y = y') (ne : u' x ≠ u' y)
    (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact isHamiltonDecomposableInto_of_opposite W W' even large hh' ha hb ab turn hG inj s s' h1
      hx' hy' (Or.inr ⟨h2, hu⟩) ne c1 c2 c3
  · refine isHamiltonDecomposableInto_of_opposite W.reverse W' even large hh' ha hb ab turn
      (fun x y => (hG x y).trans ?_) (fun x => ?_) s.reverse s' (P.symm_apply_eq.2 h1.symm) hx' hy'
      (Or.inr ⟨P.symm_apply_eq.2 h2.symm, hu⟩) ne c1 c2 c3
    · rw [move_reverse]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨_, congrArg _ (flip_involutive m).symm⟩
      · rintro ⟨m, rfl⟩
        exact ⟨_, rfl⟩
    · rw [move_reverse]
      exact (inj x).comp flip_involutive.injective

end FibreSwitches
