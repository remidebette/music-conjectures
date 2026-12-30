module

public import MusicConjectures.Paths.OrderFourStep

/-!
# A tree on the classes, given by columns, and one more square

Three cycles `μ 0`, `μ 1` and `μ 2` go round the same classes. A tree is made of a path along the
cycle 1, some classes reached from it along the cycle 2, and the arcs of the cycle 0 between all
these. Each arc hangs at one of its ends (`BundleTree.lean` has the same tree, with a rank).

* `Stem`: the path `R` along the cycle 1, and the classes `N` reached from it along the cycle 2.
* `Dir`: a direction `up` for each arc of the cycle 0: which of its ends it hangs from.
* `Dir.isTree`: the columns `colSet` make a tree.
* **`Stem.exists_same_ends`**: the number of classes is odd. There is a class `z` of `R` or `N` such
  that the class before it has the same colour, whatever the directions of the other arcs, when the
  tree is coloured with two colours. So one more square goes there.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A path `R` of `k` classes from `o` along the cycle 1, and classes `N` reached from it along the
cycle 2. -/
structure Stem (μ : Fin 3 → Equiv.Perm Q) (R N : Finset Q) (o : Q) (idx' : Q → ℕ) (k : ℕ) :
    Prop where
  round : Round (μ 2)
  num' : Numbered (μ 1) o idx'
  k0 : 0 < k
  mR : ∀ q, q ∈ R ↔ idx' q < k
  dis : Disjoint R N
  cl : ∀ q ∈ N, (μ 2).symm q ∈ R ∪ N

/-- Directions for the arcs of the cycle `f` between the places of `S`: a place that is `up` hangs
from the next one, another one from the one before. The arc that closes the cycle is not `up`. -/
structure Dir (f : Equiv.Perm Q) (S : Finset Q) (z : Q) (idx : Q → ℕ) (up : Q → Bool) : Prop where
  num : Numbered f z idx
  hz : z ∈ S
  next : ∀ q ∉ S, up q → idx q + 1 < Fintype.card Q ∧ (f q ∉ S → up (f q))
  prev : ∀ q ∉ S, up q = false → f.symm q ∉ S → up (f.symm q) = false

/-- The columns of the cycle 0. -/
def arcCols (f : Equiv.Perm Q) (S : Finset Q) (up : Q → Bool) : Finset Q :=
  Finset.univ.filter fun c => c ∉ S ∧ up c ∨ f c ∉ S ∧ up (f c) = false

/-- The columns of the tree. -/
def colSet (μ : Fin 3 → Equiv.Perm Q) (R N : Finset Q) (o : Q) (up : Q → Bool) :
    Fin 3 → Finset Q :=
  ![arcCols (μ 0) (R ∪ N) up, (R.erase o).image (μ 1).symm, N.image (μ 2).symm]

theorem mem_arcCols {f : Equiv.Perm Q} {S : Finset Q} {up : Q → Bool} {c : Q} :
    c ∈ arcCols f S up ↔ c ∉ S ∧ up c ∨ f c ∉ S ∧ up (f c) = false := by simp [arcCols]

namespace Dir

variable {f : Equiv.Perm Q} {S : Finset Q} {z : Q} {idx : Q → ℕ} {up : Q → Bool}
  (D : Dir f S z idx up)
include D

/-- From a place that is not `up` one comes back to `S`. -/
theorem exists_down {r : Q → Q → Prop} (trans : ∀ {a b c}, r a b → r b c → r a c)
    (h : ∀ q ∉ S, up q = false → r (f.symm q) q) {q : Q} (hq : q ∉ S) (hu : up q = false) :
    ∃ p ∈ S, r p q := by
  obtain ⟨n, hn⟩ : ∃ n, idx q = n := ⟨_, rfl⟩
  induction n generalizing q with
  | zero => exact absurd (D.num.inj (hn.trans D.num.zero.symm) ▸ D.hz) hq
  | succ n ih =>
    have e := D.num.pred (q := q) (by rintro rfl; exact hq D.hz)
    by_cases h' : f.symm q ∈ S
    · exact ⟨_, h', h q hq hu⟩
    · obtain ⟨p, hp, k⟩ := ih h' (D.prev q hq hu h') (by omega)
      exact ⟨p, hp, trans k (h q hq hu)⟩

theorem exists_up {r : Q → Q → Prop} (trans : ∀ {a b c}, r a b → r b c → r a c)
    (h : ∀ q ∉ S, up q → r (f q) q) {q : Q} (hq : q ∉ S) (hu : up q) : ∃ p ∈ S, r p q := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Q - idx q = n := ⟨_, rfl⟩
  induction n generalizing q with
  | zero => have := D.num.lt q; omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := D.next q hq hu
    by_cases h' : f q ∈ S
    · exact ⟨_, h', h q hq hu⟩
    · obtain ⟨p, hp, k⟩ := ih h' (h2 h') (by have := D.num.succ q h1; omega)
      exact ⟨p, hp, trans k (h q hq hu)⟩

/-- One column for each place that is not in `S`. -/
theorem card_arcCols : (arcCols f S up).card + S.card = Fintype.card Q := by
  have e : arcCols f S up = Sᶜ.image fun q => if up q then q else f.symm q := by
    ext c
    rw [mem_arcCols, Finset.mem_image]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨c, Finset.mem_compl.2 h, by simp [h']⟩
      · exact ⟨f c, Finset.mem_compl.2 h, by simp [h']⟩
    · rintro ⟨q, hq, rfl⟩
      rw [Finset.mem_compl] at hq
      cases h : up q
      · right; simp [hq, h]
      · left; simp [hq, h]
  have key : ∀ {q q'}, q ∉ S → q' ∉ S → up q → up q' = false → q ≠ f.symm q' := by
    rintro q q' h1 h2 h3 h4 rfl
    have := (D.next _ h1 h3).2 (by simpa using h2)
    rw [Equiv.apply_symm_apply, h4] at this
    exact absurd this (by decide)
  rw [e, Finset.card_image_of_injOn, Finset.card_compl]
  · have := Finset.card_le_univ S; omega
  · intro q hq q' hq' h
    rw [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hq hq'
    cases h1 : up q <;> cases h2 : up q' <;>
      simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true] at h
    · exact f.symm.injective h
    · exact absurd h.symm (key hq' hq h2 h1)
    · exact absurd h (key hq hq' h1 h2)
    · exact h

end Dir

namespace Stem

variable {μ : Fin 3 → Equiv.Perm Q} {R N : Finset Q} {o : Q} {idx' : Q → ℕ} {k : ℕ}
  (T : Stem μ R N o idx' k)
include T

theorem mem_o : o ∈ R := (T.mR o).2 (by rw [T.num'.zero]; exact T.k0)

theorem symm_mem {q : Q} (h : q ∈ R) (h' : q ≠ o) : (μ 1).symm q ∈ R := by
  have := T.num'.pred h'
  rw [T.mR] at h ⊢; omega

/-- The path and the classes reached from it hang together. -/
theorem connect {r : Q → Q → Prop} (refl : ∀ q, r q q) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (h1 : ∀ q ∈ R, q ≠ o → r ((μ 1).symm q) q) (h2 : ∀ q ∈ N, r ((μ 2).symm q) q) {q : Q}
    (hq : q ∈ R ∪ N) : r o q := by
  have onR : ∀ n q, q ∈ R → idx' q = n → r o q := by
    intro n
    induction n with
    | zero => intro q _ e; rw [T.num'.inj (e.trans T.num'.zero.symm)]; exact refl o
    | succ n ih =>
      intro q hq e
      have ne : q ≠ o := by rintro rfl; rw [T.num'.zero] at e; omega
      have := T.num'.pred ne
      exact trans (ih _ (T.symm_mem hq ne) (by omega)) (h1 q hq ne)
  have onN : ∀ n q, (μ 2)^[n] o = q → q ∈ R ∪ N → r o q := by
    intro n
    induction n with
    | zero => rintro q rfl -; exact refl o
    | succ n ih =>
      intro q e hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact onR _ q hq rfl
      · rw [Function.iterate_succ_apply'] at e
        exact trans (ih _ (by rw [← e, Equiv.symm_apply_apply]) (T.cl q hq)) (h2 q hq)
  obtain ⟨n, hn⟩ := T.round o q
  exact onN n q hn hq

variable {z : Q} {idx : Q → ℕ} {up : Q → Bool}

omit T in
theorem symm_mem_colSet_one {q : Q} (hq : q ∈ R) (h : q ≠ o) :
    (μ 1).symm q ∈ colSet μ R N o up 1 :=
  Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, hq⟩)

omit T in
theorem symm_mem_colSet_two {q : Q} (hq : q ∈ N) : (μ 2).symm q ∈ colSet μ R N o up 2 :=
  Finset.mem_image_of_mem _ hq

theorem card_colSet (D : Dir (μ 0) (R ∪ N) z idx up) (hk : k ≤ Fintype.card Q) :
    (colSet μ R N o up 0).card + k + N.card = Fintype.card Q ∧
      (colSet μ R N o up 1).card + 1 = k ∧ (colSet μ R N o up 2).card = N.card := by
  have cR : R.card = k := by
    rw [← T.num'.card_lt hk]; congr 1; ext q; simp [T.mR]
  have h0 := D.card_arcCols
  rw [Finset.card_union_of_disjoint T.dis, cR] at h0
  refine ⟨?_, ?_, ?_⟩
  · change (arcCols (μ 0) (R ∪ N) up).card + k + N.card = _; omega
  · change ((R.erase o).image (μ 1).symm).card + 1 = k
    rw [Finset.card_image_of_injective _ (Equiv.injective _), Finset.card_erase_of_mem T.mem_o, cR]
    have := T.k0; omega
  · exact Finset.card_image_of_injective _ (Equiv.injective _)

/-- **The columns make a tree.** -/
theorem isTree (D : Dir (μ 0) (R ∪ N) z idx up) (hk : k ≤ Fintype.card Q)
    (move : ∀ r q, μ r q ≠ q) : (⨆ r, cols (μ r) (colSet μ R N o up r)).IsTree ∧
      ∑ r, (colSet μ R N o up r).card + 1 = Fintype.card Q := by
  set G := ⨆ r, cols (μ r) (colSet μ R N o up r) with hG
  obtain ⟨c0, c1, c2⟩ := T.card_colSet D hk
  have sum : ∑ r, (colSet μ R N o up r).card + 1 = Fintype.card Q := by
    rw [Fin.sum_univ_three]; omega
  refine ⟨?_, sum⟩
  have adj : ∀ r c, c ∈ colSet μ R N o up r → G.Adj c (μ r c) := fun r c hc =>
    iSup_adj.2 ⟨r, cols_adj.2 ⟨(move r c).symm, Or.inl ⟨hc, rfl⟩⟩⟩
  have onS : ∀ q ∈ R ∪ N, G.Reachable o q := fun q hq =>
    T.connect (r := G.Reachable) (fun q => Reachable.refl q) (fun h h' => h.trans h')
      (fun q hq h => by
        have := adj 1 _ (symm_mem_colSet_one (N := N) (up := up) hq h)
        rw [Equiv.apply_symm_apply] at this; exact this.reachable)
      (fun q hq => by
        have := adj 2 _ (symm_mem_colSet_two (R := R) (o := o) (up := up) hq)
        rw [Equiv.apply_symm_apply] at this; exact this.reachable) hq
  have all : ∀ q, G.Reachable o q := fun q => by
    by_cases hq : q ∈ R ∪ N
    · exact onS q hq
    obtain ⟨p, hp, h⟩ : ∃ p ∈ R ∪ N, G.Reachable p q := by
      cases hu : up q
      · exact D.exists_down (r := G.Reachable) (fun h h' => h.trans h') (fun q hq hu => by
            have := adj 0 ((μ 0).symm q) (mem_arcCols.2 (Or.inr (by simp [hu] at hq ⊢; exact hq)))
            rw [Equiv.apply_symm_apply] at this; exact this.reachable) hq hu
      · exact D.exists_up (r := G.Reachable) (fun h h' => h.trans h')
          (fun q hq hu => (adj 0 q (mem_arcCols.2 (Or.inl ⟨hq, hu⟩))).symm.reachable) hq hu
    exact (onS p hp).trans h
  have con : G.Connected := (connected_iff _).2 ⟨fun a b => (all a).symm.trans (all b), ⟨o⟩⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨con, le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  let I : Finset (Σ _ : Fin 3, Q) := Finset.univ.sigma (colSet μ R N o up)
  have sub : G.edgeSet ⊆ (I.image fun i => s(i.2, μ i.1 i.2) : Finset (Sym2 Q)) := by
    intro e
    induction e with
    | _ a b =>
      intro h
      rw [mem_edgeSet, hG, iSup_adj] at h
      obtain ⟨r, h⟩ := h
      rw [Finset.mem_coe, Finset.mem_image]
      rcases (cols_adj.1 h).2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨⟨r, a⟩, by simp [I, h1], rfl⟩
      · exact ⟨⟨r, b⟩, by simp [I, h1], Sym2.eq_swap⟩
  have h1 := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 : (I.image fun i => s(i.2, μ i.1 i.2)).card ≤ I.card := Finset.card_image_le
  rw [Finset.card_sigma] at h2
  rw [Nat.card_eq_fintype_card (α := Q), ← sum, Nat.card_coe_set_eq]
  omega

/-- **Room for one more square.** The number of classes is odd. The class before `z` has the colour
of `z`, for all directions of the arcs, when the tree is coloured with two colours. -/
theorem exists_same_ends (round : Round (μ 0)) (odd : Odd (Fintype.card Q))
    (hk : k ≤ Fintype.card Q) (move : ∀ r q, μ r q ≠ q) : ∃ z ∈ R ∪ N, ∀ (idx : Q → ℕ)
      (up : Q → Bool), Dir (μ 0) (R ∪ N) z idx up →
      (μ 0).symm z ∉ colSet μ R N o up 0 ∧ ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ colSet μ R N o up r, κ q ≠ κ (μ r q)) ∧ κ ((μ 0).symm z) = κ z := by
  -- a tree and its two colours
  have colour : ∀ {z idx up}, Dir (μ 0) (R ∪ N) z idx up → ∃ κ : Q → Bool,
      ∀ r, ∀ q ∈ colSet μ R N o up r, κ q ≠ κ (μ r q) := by
    intro z idx up D
    obtain ⟨κ⟩ := (T.isTree D hk move).1.isAcyclic.colorable_two
    have ne2 : ∀ {u v : Fin 2}, u ≠ v → (u == 0) ≠ (v == 0) := by decide
    exact ⟨fun q => κ q == 0, fun r q hq => ne2 (κ.valid (iSup_adj.2
      ⟨r, cols_adj.2 ⟨(move r q).symm, Or.inl ⟨hq, rfl⟩⟩⟩))⟩
  have mo : o ∈ R ∪ N := Finset.mem_union_left _ T.mem_o
  -- all arcs in the same direction first
  obtain ⟨idx₀, num₀⟩ := round.exists_numbered o
  have D₀ : Dir (μ 0) (R ∪ N) o idx₀ fun _ => false :=
    ⟨num₀, mo, fun _ _ h => absurd h (by decide), fun _ _ _ _ => rfl⟩
  obtain ⟨κ₀, h₀⟩ := colour D₀
  obtain ⟨q, hq⟩ := exists_same round odd κ₀
  have hz : μ 0 q ∈ R ∪ N := by
    by_contra h
    exact h₀ 0 q (mem_arcCols.2 (Or.inr ⟨h, rfl⟩)) hq
  refine ⟨μ 0 q, hz, fun idx up D => ?_⟩
  have last : idx q + 1 = Fintype.card Q := by
    by_contra h
    have := D.num.succ q (by have := D.num.lt q; omega)
    rw [D.num.zero] at this; omega
  have down : q ∉ R ∪ N → up q = false := fun h => by
    cases hu : up q
    · rfl
    · have := (D.next q h hu).1; omega
  obtain ⟨κ, h⟩ := colour D
  rw [Equiv.symm_apply_apply]
  refine ⟨fun hq' => ?_, κ, h, ?_⟩
  · rcases mem_arcCols.1 hq' with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [down h1] at h2; exact absurd h2 (by decide)
    · exact h1 hz
  -- the two colourings are the same or opposite where the trees agree
  have flip : ∀ {a b a' b' : Bool}, a ≠ a' → b ≠ b' → xor a b = xor a' b' := by decide
  have two : ∀ {a b a' b' : Bool}, xor a b = xor a' b' → b = b' → a = a' := by decide
  let r : Q → Q → Prop := fun a b => xor (κ a) (κ₀ a) = xor (κ b) (κ₀ b)
  have onS : ∀ p ∈ R ∪ N, r o p := fun p hp =>
    T.connect (r := r) (fun _ => rfl) (fun h h' => h.trans h')
      (fun q hq ne => by
        have a := h 1 _ (symm_mem_colSet_one hq ne)
        have b := h₀ 1 _ (symm_mem_colSet_one hq ne)
        rw [Equiv.apply_symm_apply] at a b; exact flip a b)
      (fun q hq => by
        have a := h 2 _ (symm_mem_colSet_two hq)
        have b := h₀ 2 _ (symm_mem_colSet_two hq)
        rw [Equiv.apply_symm_apply] at a b; exact flip a b) hp
  have oq : r o q := by
    by_cases hS : q ∈ R ∪ N
    · exact onS q hS
    obtain ⟨p, hp, k⟩ := D.exists_down (r := r) (fun h h' => h.trans h')
      (fun q hq hu => by
        have a := h 0 ((μ 0).symm q) (mem_arcCols.2 (Or.inr (by
          rw [Equiv.apply_symm_apply]; exact ⟨hq, hu⟩)))
        have b := h₀ 0 ((μ 0).symm q) (mem_arcCols.2 (Or.inr (by
          rw [Equiv.apply_symm_apply]; exact ⟨hq, rfl⟩)))
        rw [Equiv.apply_symm_apply] at a b; exact flip a b) hS (down hS)
    exact (onS p hp).trans k
  exact two (oq.symm.trans (onS _ hz)) hq

end Stem

end LiftedTours
