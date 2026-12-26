module

public import MusicConjectures.Paths.WindowTours
public import KnownResultsPaperLib.Combinatorics.Graph.DeanSix

/-!
# All layouts of a small note clock from a few certificates

* **`isHamiltonDecomposableInto_of_unit`**: multiplying all steps by a unit renames the notes, so it
  keeps Hamilton decompositions, for any number of steps.
* `Settled N (a, b, c)`: the note graph of the steps `a`, `b`, `c` on `N` notes splits into three
  Hamilton cycles; `Settled.of_multiple` moves this along a unit.
* `SixSteps a b c`: the six neighbours `±a`, `±b`, `±c` are different.
* **`all_layouts`**: if a list of layouts is settled and every other choice of steps that reaches
  all notes has a step going all round (Dean's theorem, `DeanSix.lean`) or is a multiple of one in
  the list (`table`, checked by the kernel), then every connected layout with six neighbours is
  settled.
* `of_certificate`: a layout settled by three explicit tours.

`Layouts1.lean` to `Layouts6.lean` apply this to 7 to 36 notes, `AllLayouts.lean` puts them
together.
-/

@[expose] public section

namespace WindowTours

open SimpleGraph

/-- **Multiplying every step by a unit** does not change the note graph, up to renaming the notes;
nor does replacing a step by its opposite. -/
theorem isHamiltonDecomposableInto_of_unit {N k : ℕ} {S T : Set (ZMod N)} (u : (ZMod N)ˣ)
    (hS : 0 ∉ S) (hT : 0 ∉ T) (h1 : ∀ s ∈ S, (u : ZMod N) * s ∈ T ∨ -((u : ZMod N) * s) ∈ T)
    (h2 : ∀ t ∈ T, ∃ s ∈ S, (u : ZMod N) * s = t ∨ (u : ZMod N) * s = -t)
    (h : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph T) k) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph S) k := by
  have cancel : ∀ {x y : ZMod N}, (u : ZMod N) * x = u * y → x = y :=
    fun h => (Units.mul_right_inj u).1 h
  have key : ∀ d : ZMod N, ((u : ZMod N) * d ∈ T ∨ -((u : ZMod N) * d) ∈ T) ↔ (d ∈ S ∨ -d ∈ S) := by
    intro d
    constructor
    · rintro (h | h) <;> obtain ⟨s, hs, e | e⟩ := h2 _ h
      · exact .inl (cancel e ▸ hs)
      · exact .inr (cancel (e.trans (mul_neg _ _).symm) ▸ hs)
      · exact .inr (cancel (e.trans (mul_neg _ _).symm) ▸ hs)
      · rw [neg_neg] at e; exact .inl (cancel e ▸ hs)
    · rintro (h | h)
      · exact h1 _ h
      · have := h1 _ h
        rw [mul_neg, neg_neg] at this
        exact this.symm
  let e : circulantGraph S ≃g circulantGraph T :=
    { toEquiv := Units.mulLeft u
      map_rel_iff' := by
        intro x y
        have := key (x - y)
        rw [mul_sub, neg_sub, neg_sub] at this
        change (circulantGraph T).Adj ((u : ZMod N) * x) ((u : ZMod N) * y) ↔ _
        rw [ColourSwitch.circulantGraph_adj' hS, ColourSwitch.circulantGraph_adj' hT]
        exact this }
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff e).2 h

/-- `±a`, `±b`, `±c` are six different notes, none of them 0: every note has six neighbours. -/
structure SixSteps {A : Type*} [AddCommGroup A] (a b c : A) : Prop where
  a2 : a + a ≠ 0
  b2 : b + b ≠ 0
  c2 : c + c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ab' : a + b ≠ 0
  ac' : a + c ≠ 0
  bc' : b + c ≠ 0

/-- `u` times the steps `x` are, up to sign, the steps `t`. -/
def sameSteps (N u : ℕ) (x t : List ℕ) : Bool :=
  x.all (fun s => t.any fun r => (u * s) % N == r || (u * s + r) % N == 0) &&
    t.all (fun r => x.any fun s => (u * s) % N == r || (u * s + r) % N == 0)

/-- Every choice `0 < a < b < c < N / 2` that generates has a step going all round, or is a
multiple of one in the list. -/
def table (N : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range N).all fun c => decide (N ≤ 2 * c) || (List.range c).all fun b =>
    (List.range b).all fun a => a == 0 || Nat.gcd (Nat.gcd a b) (Nat.gcd c N) != 1 ||
      Nat.gcd a N == 1 || Nat.gcd b N == 1 || Nat.gcd c N == 1 ||
        L.any fun t => (List.range N).any fun u =>
          Nat.gcd u N == 1 && sameSteps N u [a, b, c] [t.1, t.2.1, t.2.2]

/-- Three steps, as a set of notes. -/
def three (N : ℕ) (a b c : ℕ) : Set (ZMod N) := {(a : ZMod N), (b : ZMod N), (c : ZMod N)}

/-- The layout with steps `t` on `N` notes splits into three Hamilton cycles. -/
def Settled (N : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N ∧
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (three N t.1 t.2.1 t.2.2)) 3

theorem small {N : ℕ} [NeZero N] {x : ZMod N} (h : x + x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ 2 * m < N ∧ (x = m ∨ x = -(m : ZMod N)) := by
  have hx := ZMod.val_lt x
  have e : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
  have h0 : x.val ≠ 0 := fun h' => h (by rw [← e, h']; simp)
  have h1 : 2 * x.val ≠ N := fun h' => h (by
    have := congrArg (Nat.cast : ℕ → ZMod N) h'
    push_cast at this
    rw [e, ZMod.natCast_self] at this
    rw [← two_mul, this])
  by_cases h2 : 2 * x.val < N
  · exact ⟨x.val, by omega, h2, .inl e.symm⟩
  · refine ⟨N - x.val, by omega, by omega, .inr ?_⟩
    rw [Nat.cast_sub hx.le, e]; simp

theorem cast_add_ne {N a b : ℕ} (h : 0 < a + b) (h' : a + b < N) : (a : ZMod N) + b ≠ 0 := by
  have := cast_ne (N := N) h h'
  push_cast at this; exact this

/-- If multiplying the steps by `u`, without a common factor with `N`, gives a settled layout, the
layout is settled. -/
theorem Settled.of_multiple {N : ℕ} {t : ℕ × ℕ × ℕ} (h : Settled N t) {u a b c : ℕ}
    (hu1 : Nat.gcd u N = 1) (hs : sameSteps N u [a, b, c] [t.1, t.2.1, t.2.2] = true)
    (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < c) (k1 : a < N) (k2 : b < N) (k3 : c < N) :
    Settled N (a, b, c) := by
  obtain ⟨p1, p2, p3, l1, l2, l3, hd⟩ := h
  simp only [sameSteps, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.or_false, Bool.and_true] at hs
  let v : (ZMod N)ˣ := ZMod.unitOfCoprime u hu1
  have hv : (v : ZMod N) = u := ZMod.coe_unitOfCoprime u hu1
  have e1 : ∀ {s r : ℕ}, (u * s) % N = r ∨ (u * s + r) % N = 0 →
      (v : ZMod N) * s = r ∨ (v : ZMod N) * s = -(r : ZMod N) := by
    rintro s r (h | h)
    · left; rw [hv, ← h]; simp
    · right
      have := (ZMod.natCast_eq_zero_iff (u * s + r) N).2 (Nat.dvd_of_mod_eq_zero h)
      push_cast at this
      rw [hv]; exact eq_neg_of_add_eq_zero_left this
  have z : ∀ {x : ℕ}, 0 < x → x < N → (x : ZMod N) ≠ 0 := fun h h' => cast_ne h h'
  refine ⟨h1, h2, h3, k1, k2, k3, isHamiltonDecomposableInto_of_unit v ?_ ?_ ?_ ?_ hd⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(z (by omega) (by omega)).symm, (z (by omega) (by omega)).symm,
      (z (by omega) (by omega)).symm⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(z p1 l1).symm, (z p2 l2).symm, (z p3 l3).symm⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    have f : ∀ {s : ℕ}, (((u * s) % N = t.1 ∨ (u * s + t.1) % N = 0) ∨
        ((u * s) % N = t.2.1 ∨ (u * s + t.2.1) % N = 0) ∨
        ((u * s) % N = t.2.2 ∨ (u * s + t.2.2) % N = 0)) →
        ((v : ZMod N) * s = t.1 ∨ (v : ZMod N) * s = t.2.1 ∨ (v : ZMod N) * s = t.2.2) ∨
        (-((v : ZMod N) * s) = t.1 ∨ -((v : ZMod N) * s) = t.2.1 ∨
          -((v : ZMod N) * s) = t.2.2) := by
      rintro s (h | h | h) <;> rcases e1 h with h | h <;> simp [h]
    exact ⟨f hs.1.1, f hs.1.2.1, f hs.1.2.2⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left]
    exact ⟨hs.2.1.imp e1 (Or.imp e1 e1), hs.2.2.1.imp e1 (Or.imp e1 e1),
      hs.2.2.2.imp e1 (Or.imp e1 e1)⟩

/-- The layouts with sorted steps. -/
theorem sorted {N : ℕ} [NeZero N] {L : List (ℕ × ℕ × ℕ)} (ht : table N L = true)
    (hL : ∀ t ∈ L, Settled N t)
    {a b c : ℕ} (h0 : 0 < a) (hab : a < b) (hbc : b < c) (hc : 2 * c < N)
    (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c N) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (three N a b c)) 3 := by
  simp only [table, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, List.any_eq_true, Bool.and_eq_true] at ht
  have ne : ∀ {x y : ℕ}, x < y → y < N → (x : ZMod N) ≠ y := fun h1 h2 h => by
    have := cast_inj (by omega) h2 h; omega
  have dean : ∀ {x y z : ℕ}, 0 < x → 0 < y → 0 < z → 2 * x < N → 2 * y < N → 2 * z < N →
      x ≠ y → x ≠ z → y ≠ z → Nat.gcd z N = 1 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (circulantGraph {(z : ZMod N), (x : ZMod N), (y : ZMod N)}) 3 := by
    intro x y z hx hy hz hx2 hy2 hz2 hxy hxz hyz h
    have ne : ∀ {x y : ℕ}, x ≠ y → x < N → y < N → (x : ZMod N) ≠ y := fun h0 h1 h2 h =>
      h0 (cast_inj h1 h2 h)
    exact ColourSwitch.isHamiltonDecomposableInto_of_generator
      (ColourSwitch.zmultiples_natCast_eq_top h)
      ⟨cast_add_ne (by omega) (by omega), cast_add_ne (by omega) (by omega),
        ne hxy (by omega) (by omega), cast_add_ne (by omega) (by omega)⟩
      (ne hxz.symm (by omega) (by omega)) (ne hyz.symm (by omega) (by omega))
      (cast_add_ne (by omega) (by omega)) (cast_add_ne (by omega) (by omega))
  rcases ht c (by omega) with h | h
  · omega
  rcases h b hbc a hab with ((((h | h) | h) | h) | h) | ⟨t, htL, u, hu, hu1, hs⟩
  · omega
  · exact absurd hg h
  · have := dean (x := b) (y := c) (z := a) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) h
    exact this
  · have := dean (x := a) (y := c) (z := b) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) h
    rwa [three, Set.insert_comm]
  · have := dean (x := a) (y := b) (z := c) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) h
    rwa [three, Set.pair_comm (b : ZMod N), Set.insert_comm]
  · exact ((hL t htL).of_multiple hu1 (by simpa [sameSteps] using hs) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2

/-- From steps below half of `N` to six different elements that generate. -/
theorem of_natCast {N : ℕ} [NeZero N]
    (H : ∀ {a b c : ℕ}, 0 < a → 0 < b → 0 < c → 2 * a < N → 2 * b < N → 2 * c < N → a ≠ b → a ≠ c →
      b ≠ c → Nat.gcd (Nat.gcd a b) (Nat.gcd c N) = 1 →
        PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (three N a b c)) 3)
    {a b c : ZMod N} (h : SixSteps a b c) (hg : AddSubgroup.closure {a, b, c} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨x, x0, x2, hx⟩ := small h.a2
  obtain ⟨y, y0, y2, hy⟩ := small h.b2
  obtain ⟨z, z0, z2, hz⟩ := small h.c2
  have xy : x ≠ y := by
    rintro rfl
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h.ab (hx.trans hy.symm)
    · exact h.ab' (by rw [hx, hy]; simp)
    · exact h.ab' (by rw [hx, hy]; simp)
    · exact h.ab (hx.trans hy.symm)
  have xz : x ≠ z := by
    rintro rfl
    rcases hx with hx | hx <;> rcases hz with hz | hz
    · exact h.ac (hx.trans hz.symm)
    · exact h.ac' (by rw [hx, hz]; simp)
    · exact h.ac' (by rw [hx, hz]; simp)
    · exact h.ac (hx.trans hz.symm)
  have yz : y ≠ z := by
    rintro rfl
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact h.bc (hy.trans hz.symm)
    · exact h.bc' (by rw [hy, hz]; simp)
    · exact h.bc' (by rw [hy, hz]; simp)
    · exact h.bc (hy.trans hz.symm)
  -- the greatest common divisor is 1
  have gcd1 : Nat.gcd (Nat.gcd x y) (Nat.gcd z N) = 1 := by
    set d := Nat.gcd (Nat.gcd x y) (Nat.gcd z N) with hd
    have dx : d ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have dy : d ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have dz : d ∣ z := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have dN : d ∣ N := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    let f : ZMod N →+ ZMod d := (ZMod.castHom dN (ZMod d)).toAddMonoidHom
    have f0 : ∀ m : ℕ, d ∣ m → f (m : ZMod N) = 0 := fun m hm => by
      change (ZMod.castHom dN (ZMod d)) (m : ZMod N) = 0
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff m d).2 hm
    have le : AddSubgroup.closure {a, b, c} ≤ f.ker := by
      rw [AddSubgroup.closure_le]
      rintro w (rfl | rfl | rfl)
      · rcases hx with hx | hx <;> simp [hx, AddMonoidHom.mem_ker, f0 x dx]
      · rcases hy with hy | hy <;> simp [hy, AddMonoidHom.mem_ker, f0 y dy]
      · rcases hz with hz | hz <;> simp [hz, AddMonoidHom.mem_ker, f0 z dz]
    have : f 1 = 0 := le (hg ▸ AddSubgroup.mem_top _)
    have h1 : f 1 = 1 := map_one (ZMod.castHom dN (ZMod d))
    have : ((1 : ℕ) : ZMod d) = 0 := by rw [Nat.cast_one, ← h1, this]
    exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 d).1 this)
  have main := H x0 y0 z0 x2 y2 z2 xy xz yz gcd1
  have nz : ∀ {w : ZMod N}, w + w ≠ 0 → (0 : ZMod N) ≠ w := by rintro w h rfl; simp at h
  refine isHamiltonDecomposableInto_of_unit 1 ?_ ?_ ?_ ?_ main
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨nz h.a2, nz h.b2, nz h.c2⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(cast_ne x0 (by omega)).symm, (cast_ne y0 (by omega)).symm,
      (cast_ne z0 (by omega)).symm⟩
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      Units.val_one, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rcases hx with hx | hx <;> simp [hx]
    · rcases hy with hy | hy <;> simp [hy]
    · rcases hz with hz | hz <;> simp [hz]
  · simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      Units.val_one, one_mul, exists_eq_or_imp, exists_eq_left]
    exact ⟨.inl hx, .inr (.inl hy), .inr (.inr hz)⟩

/-- **All layouts on `N` notes**, from a table: a list of layouts that are settled, such that
every other one has a step going all round (Dean's theorem) or is a multiple of one in the list. -/
theorem all_layouts {N : ℕ} [NeZero N] {L : List (ℕ × ℕ × ℕ)} (ht : table N L = true)
    (hL : ∀ t ∈ L, Settled N t)
    {a b c : ZMod N} (h : SixSteps a b c) (hg : AddSubgroup.closure {a, b, c} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  refine of_natCast (fun {x y z} x0 y0 z0 x2 y2 z2 xy xz yz gcd1 => ?_) h hg
  -- sort the steps
  have perm : ∀ p q r : ℕ, three N p q r = three N x y z → 0 < p → p < q → q < r → 2 * r < N →
      Nat.gcd (Nat.gcd p q) (Nat.gcd r N) = Nat.gcd (Nat.gcd x y) (Nat.gcd z N) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (three N x y z)) 3 :=
    fun p q r e h1 h2 h3 h4 h5 => e ▸ sorted ht hL h1 h2 h3 h4 (h5.trans gcd1)
  have s1 : ∀ p q r, three N p q r = three N q p r := fun p q r => Set.insert_comm _ _ _
  have s2 : ∀ p q r, three N p q r = three N p r q := fun p q r => by
    rw [three, Set.pair_comm]; rfl
  have g1 : ∀ p q r, Nat.gcd (Nat.gcd p q) (Nat.gcd r N) = Nat.gcd (Nat.gcd q p) (Nat.gcd r N) :=
    fun p q r => by rw [Nat.gcd_comm p q]
  have g2 : ∀ p q r, Nat.gcd (Nat.gcd p q) (Nat.gcd r N) = Nat.gcd (Nat.gcd p r) (Nat.gcd q N) :=
    fun p q r => by
      rw [Nat.gcd_assoc, Nat.gcd_assoc, ← Nat.gcd_assoc q, Nat.gcd_comm q r, Nat.gcd_assoc]
  rcases lt_or_gt_of_ne xy with h1 | h1 <;> rcases lt_or_gt_of_ne xz with h2 | h2 <;>
    rcases lt_or_gt_of_ne yz with h3 | h3
  · exact perm x y z rfl x0 h1 h3 z2 rfl
  · exact perm x z y (s2 _ _ _) x0 h2 h3 y2 (g2 _ _ _)
  · omega
  · exact perm z x y ((s1 _ _ _).trans (s2 _ _ _)) z0 h2 h1 y2 ((g1 _ _ _).trans (g2 _ _ _))
  · exact perm y x z (s1 _ _ _) y0 h1 h2 z2 (g1 _ _ _)
  · omega
  · exact perm y z x ((s2 _ _ _).trans (s1 _ _ _)) y0 h3 h2 x2 ((g2 _ _ _).trans (g1 _ _ _))
  · exact perm z y x ((s1 _ _ _).trans ((s2 _ _ _).trans (s1 _ _ _))) z0 h3 h1 x2
      ((g1 _ _ _).trans ((g2 _ _ _).trans (g1 _ _ _)))

/-- A colouring for three steps, checked on one note clock only: the changed edges may come
round from the end. -/
theorem of_certificate {a b c n : ℕ} (ch : List (Fin 3 × ℕ × Fin 3)) (t : Fin 3 → List ℕ)
    (h : (0 < a ∧ a < b ∧ b < c ∧ 2 * c < n) ∧
      (∀ c', ∀ v < n, (Finset.univ.filter fun i => recolour ch i v = c').card +
        (Finset.univ.filter fun i => recolour ch i (before ![a, b, c] n i v) = c').card = 2) ∧
      (∀ c', (t c').IsChain (Near ![a, b, c] n (recolour ch) c')) ∧ ∀ c', ∀ v < n, v ∈ t c') :
    Settled n (a, b, c) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, two, chain, all⟩ := h
  have P : Share ![a, b, c] n (recolour ch) := by
    refine ⟨?_, ?_, ?_, two, fun c => path_of_tour (chain c) (all c)⟩
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  have l : c < n := by omega
  refine ⟨h1, h1.trans h2, (h1.trans h2).trans h3, h2.trans (h3.trans l), h3.trans l, l, ?_⟩
  have := P.isHamiltonDecomposableInto
  convert this using 2
  ext x; simp [three, Fin.exists_fin_succ, eq_comm]

end WindowTours
