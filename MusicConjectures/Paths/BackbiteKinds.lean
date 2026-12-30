module

public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Two steps on a ring: a few pairs stand for all

On `n` notes, multiplying the notes by a unit of `ZMod n`, or turning a step round, changes nothing
to the question whether backbites link all rows; and when the two steps and `n` have a common
divisor, some notes are never reached and there is no row. So a few pairs of steps stand for all
(`backbiteLinked_of_known`), and a computation on numbers says which (`stands`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Kinds

open List SimpleGraph

variable {n : ℕ}

/-- `a` and `b` are the same step on `n` notes, up to its direction. -/
def same (n a b : ℕ) : Bool := Nat.beq (a % n) (b % n) || Nat.beq ((a + b) % n) 0

/-- One of the pairs of `L`, multiplied by a unit, is the pair of steps `a` and `b`; or `a`, `b` and
`n` have a common divisor. -/
def stands (n : ℕ) (L : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !Nat.beq (Nat.gcd (Nat.gcd a b) n) 1 ||
    (List.range n).any fun u => Nat.beq (Nat.gcd u n) 1 && L.any fun x =>
      (same n (u * x.1) a && same n (u * x.2) b) || (same n (u * x.1) b && same n (u * x.2) a)

/-- The pairs of `L` stand for all pairs of steps on `n` notes. -/
def covers (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => stands n L a b

theorem same_spec {a b : ℕ} (h : same n a b = true) :
    (a : ZMod n) = b ∨ (a : ZMod n) = -b := by
  simp only [same, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h
  · exact .inl ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h)
  · right
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h

/-- The direction of a step does not matter. -/
theorem circulantGraph_eq {a b c d : ZMod n} (h : a = c ∨ a = -c) (h' : b = d ∨ b = -d) :
    circulantGraph ({a, b} : Set (ZMod n)) = circulantGraph {c, d} := by
  have key : ∀ {a c : ZMod n}, (a = c ∨ a = -c) → ∀ v w : ZMod n,
      (v - w = a ∨ w - v = a) ↔ (v - w = c ∨ w - v = c) := by
    rintro a c (rfl | rfl) v w
    · rfl
    · rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, or_comm,
        show w - v + c = 0 ↔ v - w = c by rw [← neg_sub, neg_add_eq_zero],
        show v - w + c = 0 ↔ w - v = c by rw [← neg_sub, neg_add_eq_zero]]
  have adj : ∀ a b v w : ZMod n, (circulantGraph ({a, b} : Set (ZMod n))).Adj v w ↔
      v ≠ w ∧ ((v - w = a ∨ w - v = a) ∨ (v - w = b ∨ w - v = b)) := fun a b v w => by
    simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact and_congr_right fun _ => or_or_or_comm
  ext v w
  rw [adj, adj, key h, key h']

/-- When the two steps and `n` have a common divisor, there is no row. -/
theorem backbiteLinked_of_gcd {a b : ℕ} (h : Nat.gcd (Nat.gcd a b) n ≠ 1) :
    BackbiteLinked (circulantGraph ({(a : ZMod n), (b : ZMod n)} : Set (ZMod n))) := by
  intro l _ hl
  exfalso
  set d := Nat.gcd (Nat.gcd a b) n with hd
  have hn : d ∣ n := Nat.gcd_dvd_right _ _
  have ha : ((a : ℕ) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hb : ((b : ℕ) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  let φ := ZMod.castHom hn (ZMod d)
  have step : ∀ v w, (circulantGraph ({(a : ZMod n), (b : ZMod n)} : Set (ZMod n))).Adj v w →
      φ v = φ w := by
    intro v w hvw
    simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hvw
    rcases hvw.2 with (h | h) | (h | h) <;> have h := congrArg φ h <;>
      simp only [map_sub, map_natCast, ha, hb] at h
    · exact sub_eq_zero.mp h
    · exact sub_eq_zero.mp h
    · exact (sub_eq_zero.mp h).symm
    · exact (sub_eq_zero.mp h).symm
  have all : ∀ l : List (ZMod n),
      l.IsChain (circulantGraph ({(a : ZMod n), (b : ZMod n)} : Set (ZMod n))).Adj →
      ∀ v ∈ l, ∀ w ∈ l, φ v = φ w := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have h1 : ∀ v ∈ l, φ x = φ v := by
        rcases l with _ | ⟨y, l⟩
        · simp
        · obtain ⟨h2, h3⟩ := isChain_cons_cons.mp hl
          exact fun v hv => (step x y h2).trans (ih h3 y (by simp) v hv)
      intro v hv w hw
      have h2 : ∀ v ∈ x :: l, φ x = φ v := by
        intro v hv
        rcases mem_cons.mp hv with rfl | hv
        · rfl
        · exact h1 v hv
      exact (h2 v hv).symm.trans (h2 w hw)
  have h01 := all l hl.2.2 0 (hl.2.1 0) 1 (hl.2.1 1)
  rw [map_zero, map_one] at h01
  have := (ZMod.natCast_eq_zero_iff 1 d).mp (by rw [Nat.cast_one]; exact h01.symm)
  exact h (Nat.dvd_one.mp this)

/-- **A few pairs stand for all.** -/
theorem backbiteLinked_of_known {L : List (ℕ × ℕ)} (hc : covers n L = true)
    (hL : ∀ x ∈ L, BackbiteLinked (Tree.steps n x.1 x.2)) (hn : 0 < n) (a b : ZMod n) :
    BackbiteLinked (circulantGraph ({a, b} : Set (ZMod n))) := by
  have : NeZero n := ⟨hn.ne'⟩
  simp only [covers, List.all_eq_true, List.mem_range] at hc
  have h := hc a.val a.val_lt b.val b.val_lt
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  generalize a.val = a at h ⊢
  generalize b.val = b at h ⊢
  simp only [stands, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.any_eq_true,
    List.mem_range, Nat.beq_eq] at h
  rcases h with h | ⟨u, -, hu, x, hx, h⟩
  · exact backbiteLinked_of_gcd fun h' => by simp [h'] at h
  have key := Tree.backbiteLinked_mul (hL x hx) (ZMod.unitOfCoprime u hu)
  simp only [ZMod.coe_unitOfCoprime, ← Nat.cast_mul] at key
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [circulantGraph_eq (same_spec h1) (same_spec h2)] at key
  · rwa [circulantGraph_eq (same_spec h1) (same_spec h2), Set.pair_comm] at key

/-- The steps of 1 alone. -/
theorem linked_one_zero (hn : 3 ≤ n) : BackbiteLinked (Tree.steps n 1 0) := by
  have e : Tree.steps n 1 0 = Tree.rails n 1 := by
    ext v w
    simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Nat.cast_zero, sub_eq_zero, ne_eq]
    grind
  rw [e]
  exact fun l m hl hm => (Tree.isLoop_rails_one hn).linked_of_isHamPath le_rfl hl hm

/-- The steps of 1 alone, written twice. -/
theorem linked_one_one (hn : 3 ≤ n) : BackbiteLinked (Tree.steps n 1 1) := by
  have e : Tree.steps n 1 1 = Tree.rails n 1 := by simp [Tree.steps, Tree.rails]
  rw [e]
  exact fun l m hl hm => (Tree.isLoop_rails_one hn).linked_of_isHamPath le_rfl hl hm

end Backbite.Kinds
