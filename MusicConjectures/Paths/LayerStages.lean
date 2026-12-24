module

public import KnownResultsPaperLib.Combinatorics.Graph.Layers
public import MusicConjectures.Paths.Strands

/-!
# Exchanges between layers, one after the other

Take two Hamilton cycles `C false`, `C true` on the same places `T`, `m + 1` layers of them, and
the steps up from layer to layer, that come back to the first layer moved by `s`
(`Layers.lean`). To make three Hamilton cycles, each of the two has to be exchanged once with the
steep colour in each of the `m` gaps. Here the exchanges are made one after the other.

* `Stage k l c δ`: the first cycle is exchanged in the gaps below `k`, the second in the gaps from
  `l` on. Two places are on the same steep tour when `c` gives them the same label, and `δ` tells
  in which direction the tour passes them. `Stage.merge` joins two tours, `Stage.neutral` makes an
  exchange that leaves one tour.
* `Ready k l`: the same, with one steep tour. `Ready.isHamiltonDecomposableInto`: with 17 places or
  more, what is left is filled two gaps at a time (`Strands.one_or_one`).
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ}

/-- The place `t` in the gap `g`, between the layers `g` and `g + 1`. -/
def pt (m g : ℕ) (t : T) : Fin (m + 1) × T := (Fin.ofNat (m + 1) g, t)

omit [AddCommGroup T] in
theorem pt_inj {g g' : ℕ} (h : g ≤ m) (h' : g' ≤ m) {t t' : T} :
    pt m g t = pt m g' t' ↔ g = g' ∧ t = t' := by
  simp only [pt, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le h')]

omit [AddCommGroup T] in
theorem exists_pt (a : Fin (m + 1) × T) : ∃ g ≤ m, ∃ t, a = pt m g t :=
  ⟨a.1.1, by omega, a.2, by simp [pt]⟩

/-- One layer up. -/
def up (m : ℕ) (s : T) : Equiv.Perm (Fin (m + 1) × T) where
  toFun a := if a.1.1 < m then pt m (a.1 + 1) a.2 else pt m 0 (a.2 + s)
  invFun a := if a.1.1 = 0 then pt m m (a.2 - s) else pt m (a.1 - 1) a.2
  left_inv a := by
    obtain ⟨⟨g, hg⟩, t⟩ := a
    by_cases h : g < m
    · simpa [pt, h, Nat.mod_eq_of_lt] using Fin.ext (by simp [Nat.mod_eq_of_lt hg])
    · obtain rfl : g = m := by omega
      simp [pt]
      rfl
  right_inv a := by
    obtain ⟨⟨g, hg⟩, t⟩ := a
    by_cases h : g = 0
    · subst h; simp [pt]
    · have h1 : g - 1 < m := by omega
      have h2 : g - 1 + 1 = g := by omega
      simpa [pt, h, Nat.mod_eq_of_lt (show g - 1 < m + 1 by omega), h1, h2] using
        Fin.ext (by simp [Nat.mod_eq_of_lt hg])

theorem up_pt {g : ℕ} (h : g < m) (s t : T) : up m s (pt m g t) = pt m (g + 1) t := by
  simp [up, pt, Nat.mod_eq_of_lt (show g < m + 1 by omega), h]

theorem up_last (s t : T) : up m s (pt m m t) = pt m 0 (t + s) := by
  simp [up, pt]

/-- The exchanges made so far: `e r g` is the edge of the cycle `r` exchanged in the gap `g`. -/
structure State (C : Bool → SimpleGraph T) (m : ℕ) (e : Bool → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  joining : Joining σ
  small : ∀ {r g p q}, e r g = some (p, q) → g < m
  done : ∀ {r g p q}, e r g = some (p, q) → ∀ β, σ (pt m g p, β) = (pt m g q, β) ∧
    σ (pt m g q, β) = (pt m g p, β)
  whole : ∀ {g t}, g ≤ m → (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) → Whole σ (pt m g t)
  adj : ∀ {r g p q}, e r g = some (p, q) → (C r).Adj p q
  apart : ∀ {r g p q p' q'}, e r g = some (p, q) → e (!r) g = some (p', q') →
    p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q'
  turn : ∀ {r g p q p' q'}, e r g = some (p, q) → e r (g + 1) = some (p', q') →
    s(p, q) ≠ s(p', q')

/-- One more edge. -/
def put (e : Bool → ℕ → Option (T × T)) (r : Bool) (g : ℕ) (p q : T) :
    Bool → ℕ → Option (T × T) :=
  fun r' g' => if r' = r ∧ g' = g then some (p, q) else e r' g'

variable {C : Bool → SimpleGraph T} {e : Bool → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T}

omit [AddCommGroup T] in
theorem put_eq {r r' : Bool} {g g' : ℕ} {p q p' q' : T} (h : put e r g p q r' g' = some (p', q')) :
    (r' = r ∧ g' = g ∧ p' = p ∧ q' = q) ∨ (¬ (r' = r ∧ g' = g) ∧ e r' g' = some (p', q')) := by
  unfold put at h
  split_ifs at h with h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h1.1, h1.2, h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨h1, h⟩

omit [AddCommGroup T] in
/-- At the start every strand is whole. -/
theorem State.start : State C m (fun _ _ => none) fun a => (a.1, !a.2) where
  joining := ⟨fun a => by simp, fun a h => by simpa using congrArg Prod.snd h⟩
  small h := by simp at h
  done h := by simp at h
  whole _ _ := fun _ => rfl
  adj h := by simp at h
  apart h := by simp at h
  turn h := by simp at h

section put

variable (S : State C m e σ) {r : Bool} {g : ℕ} {p q : T} (hg : g < m) (h0 : e r g = none)
  (ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
include S h0 ha

omit [AddCommGroup T] in
/-- The two strands to be exchanged are still whole. -/
theorem State.whole_pair (hg : g < m) : Whole σ (pt m g p) ∧ Whole σ (pt m g q) := by
  constructor <;> refine S.whole hg.le fun r' p' q' h => ?_
  all_goals
    obtain rfl | rfl : r' = r ∨ r' = !r := by cases r <;> cases r' <;> simp
    · rw [h0] at h; cases h
    · have := ha p' q' h; tauto

omit [AddCommGroup T] in
theorem State.put [DecidableEq T] (hg : g < m) (hC : (C r).Adj p q)
    (ht : ∀ g' p' q', g' = g + 1 ∨ g = g' + 1 → e r g' = some (p', q') → s(p, q) ≠ s(p', q')) :
    State C m (put e r g p q) (exch σ (pt m g p) (pt m g q)) := by
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hg
  have ne : pt m g p ≠ pt m g q := fun h => hC.ne ((pt_inj hg.le hg.le).1 h).2
  constructor
  · exact S.joining.exch ne w1 w2
  · intro r' g' p' q' h
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩
    exacts [hg, S.small h]
  · intro r' g' p' q' h β
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h1, k⟩
    · exact ⟨exch_left β, exch_right ne β⟩
    · clear h
      have h := k
      clear k
      have hg' := S.small h
      have out : pt m g' p' ≠ pt m g p ∧ pt m g' p' ≠ pt m g q ∧ pt m g' q' ≠ pt m g p ∧
          pt m g' q' ≠ pt m g q := by
        simp only [ne_eq, pt_inj hg'.le hg.le, not_and]
        by_cases h2 : g' = g
        · subst h2
          obtain rfl : r' = !r := by cases r <;> cases r' <;> simp at h1 ⊢
          have := ha p' q' h
          grind
        · tauto
      rw [exch_of_ne out.1 out.2.1, exch_of_ne out.2.2.1 out.2.2.2]
      exact S.done h β
  · intro g' t hg' h
    have old : ∀ r' p' q', e r' g' = some (p', q') → t ≠ p' ∧ t ≠ q' := fun r' p' q' h' => by
      refine h r' p' q' ?_
      have : ¬ (r' = r ∧ g' = g) := by rintro ⟨rfl, rfl⟩; rw [h0] at h'; cases h'
      simp [LayerStages.put, this, h']
    refine (S.whole hg' old).exch ?_ ?_ <;> rw [ne_eq, pt_inj hg' hg.le] <;> rintro ⟨rfl, rfl⟩
    · exact (h r t q (by simp [LayerStages.put])).1 rfl
    · exact (h r p t (by simp [LayerStages.put])).2 rfl
  · intro r' g' p' q' h
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩
    exacts [hC, S.adj h]
  · intro r' g' p₁ q₁ p₂ q₂ h h'
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, k⟩ <;>
      rcases put_eq h' with ⟨h1, h2, rfl, rfl⟩ | ⟨-, k'⟩
    · simp at h1
    · exact ha _ _ k'
    · subst h2
      obtain rfl : r' = !r := by cases r <;> cases r' <;> simp at h1 ⊢
      have := ha _ _ k
      grind
    · exact S.apart k k'
  · intro r' g' p₁ q₁ p₂ q₂ h h'
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, k⟩ <;>
      rcases put_eq h' with ⟨h1, h2, rfl, rfl⟩ | ⟨-, k'⟩
    · omega
    · exact ht _ _ _ (Or.inl rfl) k'
    · subst h1 h2
      exact (ht _ _ _ (Or.inr rfl) k).symm
    · exact S.turn k k'

end put

/-! ### The end: all exchanges made -/

/-- After the last gap, the last two in turn. -/
def fold (m g : ℕ) : ℕ := if g < m then g else if (g - m) % 2 = 0 then m - 2 else m - 1

theorem fold_lt (hm : 2 ≤ m) (g : ℕ) : fold m g < m := by unfold fold; split_ifs <;> omega

theorem fold_succ (hm : 2 ≤ m) (g : ℕ) :
    fold m (g + 1) = fold m g + 1 ∨ fold m g = fold m (g + 1) + 1 := by
  unfold fold; split_ifs <;> omega

theorem inv_of_up {A : Type*} {π : Equiv.Perm A} {P : A × Bool → Bool}
    (h : ∀ a, P (π a, false) = P (a, true)) (e : A × Bool) : P (tie π e) = P e := by
  rcases e with ⟨a, _ | _⟩
  · have := h (π.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · exact h a

/-- **All exchanges made, one steep tour**: three Hamilton cycles. -/
theorem State.isHamiltonDecomposableInto [Finite T] {G : SimpleGraph T} (S : State C m e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hm : 2 ≤ m) (full : ∀ r, ∀ g < m, e r g ≠ none)
    (h1 : One (up m s) σ) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  classical
  have ex : ∀ r g, ∃ p q, e r (fold m g) = some (p, q) := fun r g => by
    obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (full r _ (fold_lt hm g))
    exact ⟨p, q, h⟩
  choose p q hpq using ex
  have turn : ∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1)) := fun r g => by
    have h := hpq r g
    have h' := hpq r (g + 1)
    rcases fold_succ hm g with k | k
    · rw [k] at h'; exact S.turn h h'
    · rw [k] at h; exact (S.turn h' h).symm
  refine Layers.isHamiltonDecomposableInto (hC false) (hC true) hd (by omega) (Or.inr (by omega))
    (p₁ := p false) (q₁ := q false) (p₂ := p true) (q₂ := q true) (fun g => S.adj (hpq _ g))
    (fun g => S.adj (hpq _ g)) (turn _) (turn _)
    (fun g => S.apart (hpq false g) (hpq true g)) ?_
  intro α F J
  have at' : ∀ {g} r, g < m → e r g = some (p r g, q r g) := fun {g} r h => by
    have := hpq r g; rwa [fold, ite_eq_left h] at this
  let val : (Fin (m + 1) × T) × Bool → α := fun a =>
    if a.2 then (if a.1.1.1 < m then F (a.1.1 + 1) a.1.2 else F 0 (a.1.2 + s)) else F a.1.1 a.1.2
  have low : ∀ {g t}, g ≤ m → val (pt m g t, false) = F g t := fun {g t} h => by
    simp [val, pt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]
  have high : ∀ {g t}, g < m → val (pt m g t, true) = F (g + 1) t := fun {g t} h => by
    simp [val, pt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h.le), h]
  have last : ∀ {t}, val (pt m m t, true) = F 0 (t + s) := by simp [val, pt]
  have key : ∀ M, Inv (up m s) σ fun a => decide (val a = M) := by
    intro M
    refine ⟨inv_of_up (P := fun a => decide (val a = M)) fun a => ?_, fun ⟨a, β⟩ => ?_⟩
    · obtain ⟨g, hg, t, rfl⟩ := exists_pt a
      rcases Nat.lt_or_ge g m with h | h
      · rw [up_pt h, low (by omega), high h]
      · obtain rfl : g = m := by omega
        rw [up_last, low (by omega), last]
    · obtain ⟨g, hg, t, rfl⟩ := exists_pt a
      suffices h : val (σ (pt m g t, β)) = val (pt m g t, β) by simp only [h]
      rcases Nat.lt_or_ge g m with h | h
      · by_cases ht : ∃ r, t = p r g ∨ t = q r g
        · obtain ⟨r, ht⟩ := ht
          have d := S.done (at' r h) β
          have v : val (pt m g (p r g), β) = val (pt m g (q r g), β) := by
            cases β
            · rw [low hg, low hg]; cases r
              exacts [J.one g (by omega), J.two g (by omega)]
            · rw [high h, high h]; cases r
              exacts [J.one' g (by omega), J.two' g (by omega)]
          rcases ht with rfl | rfl
          · rw [d.1, v]
          · rw [d.2, v]
        · simp only [not_exists, not_or] at ht
          have w := S.whole (t := t) hg fun r p' q' h' => by
            rw [at' r h] at h'
            simp only [Option.some.injEq, Prod.mk.injEq] at h'
            rw [← h'.1, ← h'.2]; exact ht r
          have v := J.vert g (by omega) t (ht _).1 (ht _).2 (ht _).1 (ht _).2
          rw [w]
          cases β
          · exact (high h).trans (v.symm.trans (low hg).symm)
          · exact (low hg).trans (v.trans (high h).symm)
      · obtain rfl : g = m := by omega
        have w := S.whole (t := t) hg fun r p' q' h' => absurd (S.small h') (by omega)
        have v := J.wrap t
        simp only [Nat.add_sub_cancel] at v
        rw [w]
        cases β
        · exact last.trans (v.symm.trans (low hg).symm)
        · exact (low hg).trans (v.trans last.symm)
  refine ⟨F 0 0, fun i hi t => ?_⟩
  have := h1 _ (key (F 0 0)) (pt m i t, false) (pt m 0 0, false)
  rw [low (by omega), low (by omega)] at this
  simpa using this

/-! ### Filling two gaps at a time -/

/-- The ends of an edge that may be missing. -/
def ends [DecidableEq T] : Option (T × T) → Finset T
  | none => ∅
  | some a => {a.1, a.2}

omit [AddCommGroup T] in
theorem card_ends [DecidableEq T] (o : Option (T × T)) : (ends o).card ≤ 2 := by
  rcases o with _ | a
  · simp [ends]
  · exact Finset.card_le_two

omit [AddCommGroup T] in
/-- Three places in a row on a cycle, away from four places, the middle one away from four more. -/
theorem exists_three [Fintype T] [DecidableEq T] {D : SimpleGraph T}
    (hD : ∀ v, (D.neighborSet v).encard = 2) (hT : 17 ≤ Fintype.card T) (F E : Finset T)
    (hF : F.card ≤ 4) (hE : E.card ≤ 4) :
    ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ a ≠ c ∧ a ∉ F ∧ b ∉ F ∧ c ∉ F ∧ b ∉ E := by
  have h : ∀ v, ∃ x y, x ≠ y ∧ D.neighborSet v = {x, y} := fun v => Set.encard_eq_two.1 (hD v)
  choose x y hxy hv using h
  have ax : ∀ v, D.Adj v (x v) := fun v => by rw [← mem_neighborSet, hv]; simp
  have ay : ∀ v, D.Adj v (y v) := fun v => by rw [← mem_neighborSet, hv]; simp
  have back : ∀ {v w}, D.Adj v w → v = x w ∨ v = y w := fun {v w} h => by
    have : v ∈ D.neighborSet w := h.symm
    rw [hv] at this; simpa using this
  obtain ⟨b, -, hb⟩ : ∃ b ∈ Finset.univ, b ∉ F ∪ F.image x ∪ F.image y ∪ E := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    have h1 := Finset.card_union_le (F ∪ F.image x ∪ F.image y) E
    have h2 := Finset.card_union_le (F ∪ F.image x) (F.image y)
    have h3 := Finset.card_union_le F (F.image x)
    have h4 := Finset.card_image_le (s := F) (f := x)
    have h5 := Finset.card_image_le (s := F) (f := y)
    rw [Finset.card_univ]
    omega
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hb
  have out : ∀ w, D.Adj b w → w ∉ F := fun w h h' => by
    rcases back h with k | k
    · exact b2 w h' k.symm
    · exact b3 w h' k.symm
  exact ⟨x b, b, y b, (ax b).symm, ay b, hxy b, out _ (ax b), b1, out _ (ay b), b4⟩

/-- **Two gaps in a row** are filled for one of the two cycles, and one steep tour stays one. -/
theorem State.pair [Fintype T] [DecidableEq T] (S : State C m e σ) (h1 : One (up m s) σ)
    {r : Bool} (hD : ∀ v, ((C r).neighborSet v).encard = 2) (hT : 17 ≤ Fintype.card T) {g : ℕ}
    (hg : g + 1 < m) (h0 : e r g = none) (h0' : e r (g + 1) = none) :
    ∃ p q p' q' σ', State C m (LayerStages.put (LayerStages.put e r g p q) r (g + 1) p' q') σ' ∧
      One (up m s) σ' := by
  obtain ⟨a, b, c, hab, hbc, hac, fa, fb, fc, eb⟩ := exists_three hD hT
    (ends (e (!r) g) ∪ ends (e (!r) (g + 1)))
    ((if g = 0 then ∅ else ends (e r (g - 1))) ∪ ends (e r (g + 2)))
    ((Finset.card_union_le _ _).trans (by
      have := card_ends (e (!r) g); have := card_ends (e (!r) (g + 1)); omega))
    ((Finset.card_union_le _ _).trans (by
      have := card_ends (e r (g + 2))
      have := card_ends (e r (g - 1))
      split_ifs <;> simp <;> omega))
  simp only [Finset.mem_union, not_or] at fa fb fc eb
  have mem : ∀ {x : T} {o : Option (T × T)}, x ∉ ends o → ∀ p q, o = some (p, q) →
      x ≠ p ∧ x ≠ q := by
    rintro x _ hx p q rfl
    simpa [ends] using hx
  have wh : ∀ {x}, x ∉ ends (e (!r) g) → x ∉ ends (e (!r) (g + 1)) →
      Whole σ (pt m g x) ∧ Whole σ (up m s (pt m g x)) := by
    intro x h2 h3
    rw [up_pt (by omega)]
    constructor
    · refine S.whole (by omega) fun r' p q h => ?_
      obtain rfl | rfl : r' = r ∨ r' = !r := by cases r <;> cases r' <;> simp
      · rw [h0] at h; cases h
      · exact mem h2 p q h
    · refine S.whole (by omega) fun r' p q h => ?_
      obtain rfl | rfl : r' = r ∨ r' = !r := by cases r <;> cases r' <;> simp
      · rw [h0'] at h; cases h
      · exact mem h3 p q h
  have ne : ∀ {x y : T}, x ≠ y → pt m g x ≠ pt m g y := fun h h' =>
    h ((pt_inj (by omega) (by omega)).1 h').2
  -- either order of the two exchanges is allowed
  have go : ∀ {u w : T}, (C r).Adj u b → (C r).Adj b w → u ≠ w → u ∉ ends (e (!r) g) →
      w ∉ ends (e (!r) (g + 1)) →
      State C m (LayerStages.put (LayerStages.put e r g u b) r (g + 1) b w)
        (exch (exch σ (pt m g u) (pt m g b)) (pt m (g + 1) b) (pt m (g + 1) w)) := by
    intro u w hu hw huw f1 f2
    have S1 := S.put (g := g) h0 (fun p q h => ⟨(mem f1 p q h).1, (mem f1 p q h).2,
      (mem fb.1 p q h).1, (mem fb.1 p q h).2⟩) (by omega) hu (by
        rintro g' p q (rfl | rfl) h
        · rw [h0'] at h; cases h
        · have := mem (by simpa using eb.1) p q h
          intro h'
          have : b ∈ s(p, q) := h' ▸ Sym2.mem_mk_right u b
          simp at this; tauto)
    refine S1.put (g := g + 1) (by simp [LayerStages.put, h0']) (fun p q h => ?_) (by omega) hw ?_
    · have h : e (!r) (g + 1) = some (p, q) := by simpa [LayerStages.put] using h
      exact ⟨(mem fb.2 p q h).1, (mem fb.2 p q h).2, (mem f2 p q h).1, (mem f2 p q h).2⟩
    · rintro g' p q (rfl | h2) h
      · have h : e r (g + 2) = some (p, q) := by
          simpa [LayerStages.put, show g + 1 + 1 ≠ g by omega] using h
        have := mem eb.2 p q h
        intro h'
        have : b ∈ s(p, q) := h' ▸ Sym2.mem_mk_left b w
        simp at this; tauto
      · obtain rfl : g' = g := by omega
        have h : u = p ∧ b = q := by simpa [LayerStages.put] using h
        rw [← h.1, ← h.2, Sym2.eq_swap]
        intro h'
        exact huw (Sym2.congr_left.1 h').symm
  have key := one_or_one S.joining h1 (ne hab.ne) (ne hac) (ne hbc.ne) (wh fa.1 fa.2)
    (wh fb.1 fb.2) (wh fc.1 fc.2) (by
      have : ∀ x y : T, up m s (pt m g x) ≠ pt m g y := fun x y h => by
        rw [up_pt (by omega), pt_inj (by omega) (by omega)] at h; omega
      simp [this])
  simp only [up_pt (show g < m by omega)] at key
  rcases key with k | k
  · exact ⟨_, _, _, _, _, go hab hbc hac fa.1 fc.2, k⟩
  · exact ⟨_, _, _, _, _, go hbc.symm hab.symm hac.symm fc.1 fa.2, k⟩

/-- An even number of gaps in a row is filled. -/
theorem State.fill [Fintype T] [DecidableEq T] {r : Bool}
    (hD : ∀ v, ((C r).neighborSet v).encard = 2) (hT : 17 ≤ Fintype.card T) (n a : ℕ)
    (S : State C m e σ) (h1 : One (up m s) σ) (ha : a + 2 * n ≤ m)
    (h0 : ∀ g, a ≤ g → g < a + 2 * n → e r g = none) :
    ∃ e' σ', State C m e' σ' ∧ One (up m s) σ' ∧
      (∀ g, a ≤ g → g < a + 2 * n → e' r g ≠ none) ∧
      ∀ r' g, ¬ (r' = r ∧ a ≤ g ∧ g < a + 2 * n) → e' r' g = e r' g := by
  induction n generalizing a e σ with
  | zero => exact ⟨e, σ, S, h1, by omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨p, q, p', q', σ', S', h1'⟩ := S.pair h1 hD hT (g := a) (by omega)
      (h0 _ (by omega) (by omega)) (h0 _ (by omega) (by omega))
    have old : ∀ r' g, ¬ (r' = r ∧ (g = a ∨ g = a + 1)) →
        LayerStages.put (LayerStages.put e r a p q) r (a + 1) p' q' r' g = e r' g := by
      intro r' g h
      unfold LayerStages.put
      grind
    obtain ⟨e₂, σ₂, S₂, h₂, f₂, o₂⟩ := ih (a + 2) S' h1' (by omega) fun g h2 h3 => by
      rw [old _ _ (by omega)]; exact h0 g (by omega) (by omega)
    refine ⟨e₂, σ₂, S₂, h₂, fun g h2 h3 => ?_, fun r' g h => ?_⟩
    · rcases Nat.lt_or_ge g (a + 2) with h | h
      · rw [o₂ _ _ (by omega)]
        unfold LayerStages.put
        split_ifs with h4 h5
        · simp
        · simp
        · simp only [true_and] at h4 h5; omega
      · exact f₂ g h (by omega)
    · rw [o₂ _ _ (by grind), old _ _ (by grind)]

/-- One steep tour; the first cycle is exchanged in the gaps below `k`, the second in the gaps from
`l` on. -/
def Ready (C : Bool → SimpleGraph T) (m : ℕ) (s : T) (k l : ℕ) : Prop :=
  ∃ e σ, State C m e σ ∧ One (up m s) σ ∧
    ∀ r g, e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)

theorem Ready.isHamiltonDecomposableInto [Fintype T] [DecidableEq T] {G : SimpleGraph T} {k l : ℕ}
    (R : Ready C m s k l) (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hT : 17 ≤ Fintype.card T) (hm : 2 ≤ m) (hk : k ≤ m)
    (hl : l ≤ m) (hk2 : (m - k) % 2 = 0) (hl2 : l % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  obtain ⟨e, σ, S, h1, hp⟩ := R
  have hD : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v
  have none' : ∀ r g, ¬ ((r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)) → e r g = none :=
    fun r g h => by by_contra h'; exact h ((hp r g).1 h')
  obtain ⟨e₁, σ₁, S₁, h₁, f₁, o₁⟩ := S.fill (hD false) hT ((m - k) / 2) k h1 (by omega)
    fun g h2 h3 => none' _ _ (by simp; omega)
  obtain ⟨e₂, σ₂, S₂, h₂, f₂, o₂⟩ := S₁.fill (hD true) hT (l / 2) 0 h₁ (by omega)
    fun g h2 h3 => by rw [o₁ _ _ (by simp)]; exact none' _ _ (by simp; omega)
  refine S₂.isHamiltonDecomposableInto hC hd hm (fun r g hg => ?_) h₂
  cases r
  · rw [o₂ _ _ (by simp)]
    rcases Nat.lt_or_ge g k with h | h
    · rw [o₁ _ _ (by omega)]; exact (hp _ _).2 (Or.inl ⟨rfl, h⟩)
    · exact f₁ g h (by omega)
  · rcases Nat.lt_or_ge g l with h | h
    · exact f₂ g (by omega) (by omega)
    · rw [o₂ _ _ (by omega), o₁ _ _ (by simp)]; exact (hp _ _).2 (Or.inr ⟨rfl, h, hg⟩)

/-! ### One steep tour less, or the same number -/

/-- `c` gives the same label to two places on the same steep tour, and `δ` tells in which direction
the tour passes them. -/
structure Level (m : ℕ) (s : T) (e : Bool → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) (c : T → T) (δ : T → Bool) :
    Prop where
  label : ∀ t, c (t + s) = c t
  dir : ∀ t, δ (t + s) = δ t
  entry : ∀ {r g p q}, e r g = some (p, q) → c p = c q ∧ δ p ≠ δ q
  same : ∀ {P}, Inv (up m s) σ P → ∀ {g g' t t'} (β β' : Bool), g ≤ m → g' ≤ m → c t = c t' →
    P (pt m g t, β) = P (pt m g' t', β')

theorem up_snd {X : Type*} {f : T → X} (hf : ∀ t, f (t + s) = f t) (a : Fin (m + 1) × T) :
    f (up m s a).2 = f a.2 := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt a
  rcases Nat.lt_or_ge g m with h | h
  · rw [up_pt h]; rfl
  · obtain rfl : g = m := by omega
    rw [up_last]; exact hf t

omit [AddCommGroup T] in
/-- Each strand is whole or in an exchange. -/
theorem State.or (S : State C m e σ) {g : ℕ} (hg : g ≤ m) (t : T) : Whole σ (pt m g t) ∨
    ∃ r p q, e r g = some (p, q) ∧ ((t = p ∧ ∀ β, σ (pt m g t, β) = (pt m g q, β)) ∨
      (t = q ∧ ∀ β, σ (pt m g t, β) = (pt m g p, β))) := by
  by_cases h : ∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q
  · exact Or.inl (S.whole hg h)
  · push Not at h
    obtain ⟨r, p, q, h1, h2⟩ := h
    refine Or.inr ⟨r, p, q, h1, ?_⟩
    by_cases h3 : t = p
    · exact Or.inl ⟨h3, fun β => h3 ▸ (S.done h1 β).1⟩
    · exact Or.inr ⟨h2 h3, fun β => h2 h3 ▸ (S.done h1 β).2⟩

variable {c : T → T} {δ : T → Bool}

theorem Level.orient (S : State C m e σ) (L : Level m s e σ c δ) :
    Orient (up m s) σ fun a => a.2 ^^ δ a.1.2 := by
  constructor
  · rintro ⟨a, _ | _⟩
    · have := up_snd (m := m) L.dir ((up m s).symm a)
      rw [Equiv.apply_symm_apply] at this
      simp [tie, this]
    · simp [tie, up_snd L.dir]
  · rintro ⟨a, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases S.or hg t with w | ⟨r, p, q, h, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩
    · rw [w]; simp
    · rw [k]
      have := (L.entry h).2
      revert this
      change _ → (β ^^ δ q) = !(β ^^ δ t)
      cases δ t <;> cases δ q <;> cases β <;> simp
    · rw [k]
      have := (L.entry h).2
      revert this
      change _ → (β ^^ δ p) = !(β ^^ δ t)
      cases δ t <;> cases δ p <;> cases β <;> simp

theorem Level.inv [DecidableEq T] (S : State C m e σ) (L : Level m s e σ c δ) (k : T) :
    Inv (up m s) σ fun a => decide (c a.1.2 = k) := by
  refine ⟨inv_of_up (P := fun a : (Fin (m + 1) × T) × Bool => decide (c a.1.2 = k)) fun a => ?_, ?_⟩
  · simp only [up_snd L.label]
  · rintro ⟨a, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases S.or hg t with w | ⟨r, p, q, h, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩
    · rw [w]
    · rw [k]; exact decide_eq_decide.2 (Eq.congr_left (L.entry h).1.symm)
    · rw [k]; exact decide_eq_decide.2 (Eq.congr_left (L.entry h).1)

/-- At the start: the places are joined by the steps `s`. -/
theorem Level.start (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) :
    Level m s (fun _ _ => none) (fun a => (a.1, !a.2)) c fun _ => false where
  label := h1
  dir _ := rfl
  entry h := by simp at h
  same {P} hP {g g' t t'} β β' hg hg' h := by
    have flip : ∀ a β, P (a, β) = P (a, false) := fun a β => by
      cases β
      · rfl
      · exact hP.2 (a, false)
    have down : ∀ g ≤ m, ∀ t, P (pt m g t, false) = P (pt m 0 t, false) := by
      intro g
      induction g with
      | zero => exact fun _ _ => rfl
      | succ g ih =>
        intro hg t
        rw [← ih (by omega), ← flip _ true, ← flip (pt m g t) true, ← up_pt (by omega) s,
          flip, flip (pt m g t)]
        exact (hP.1 (pt m g t, true)).trans (flip _ _)
    have round : ∀ k : ℕ, P (pt m 0 (t + k • s), false) = P (pt m 0 t, false) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← down m le_rfl (t + k • s), succ_nsmul, ← add_assoc, ← up_last,
          ← flip (pt m m _) true]
        exact hP.1 (pt m m _, true)
    obtain ⟨k, rfl⟩ := h2 t t' h
    rw [flip, flip _ β', down g hg, down g' hg', round]

/-- The labels of `p` and `q` become one. -/
def glue [DecidableEq T] (c : T → T) (p q t : T) : T := if c t = c q then c p else c t

/-- The tour of `q` is turned round where needed, so that `p` and `q` are passed in opposite
directions. -/
def turned [DecidableEq T] (c : T → T) (δ : T → Bool) (p q t : T) : Bool :=
  if c t = c q then δ t ^^ !(δ p ^^ δ q) else δ t

section step

variable [DecidableEq T] {r : Bool} {g : ℕ} {p q : T}

theorem Level.merge [Finite T] (S : State C m e σ) (L : Level m s e σ c δ) (hg : g < m)
    (w1 : Whole σ (pt m g p)) (w2 : Whole σ (pt m g q)) (hpq : c p ≠ c q) :
    Level m s (put e r g p q) (exch σ (pt m g p) (pt m g q)) (glue c p q) (turned c δ p q) where
  label t := by simp only [glue, L.label]
  dir t := by simp only [turned, L.label, L.dir]
  entry {r' g' p' q'} h := by
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩
    · refine ⟨by simp [glue], ?_⟩
      simp only [turned, ite_true, hpq, ite_false]
      cases δ p' <;> cases δ q' <;> simp
    · obtain ⟨h1, h2⟩ := L.entry h
      refine ⟨by simp only [glue, h1], ?_⟩
      simp only [turned, h1]
      split_ifs
      · simpa using h2
      · exact h2
  same {P} hP {g₁ g₂ t t'} β β' h1 h2 h := by
    have hne : pt m g p ≠ pt m g q := fun h => hpq (by rw [((pt_inj hg.le hg.le).1 h).2])
    have old := Inv.of_merge S.joining (L.orient S) w1 w2 (L.inv S (c p))
      (by simp [pt, Ne.symm hpq]) hP
    have link : P (pt m g p, false) = P (pt m g q, false) := by
      rw [← hP.2 (pt m g p, false), exch_left]
    have a := fun {g t t'} (β β' : Bool) (h : g ≤ m) (h' : c t = c t') =>
      L.same old (g := g) (t := t) (t' := t') β β' h hg.le h'
    simp only [glue] at h
    split_ifs at h with h3 h4 h4
    · exact L.same old _ _ h1 h2 (h3.trans h4.symm)
    · rw [a β false h1 h3, a β' false h2 h.symm, link]
    · rw [a β false h1 h, a β' false h2 h4, link]
    · exact L.same old _ _ h1 h2 h

/-- With one label, an edge passed twice in the same direction can be exchanged. -/
theorem Level.neutral [Finite T] (S : State C m e σ) (L : Level m s e σ c δ) (hg : g < m)
    (w1 : Whole σ (pt m g p)) (w2 : Whole σ (pt m g q)) (hpq : p ≠ q) (hd : δ p = δ q)
    (hc : ∀ t t', c t = c t') : One (up m s) (exch σ (pt m g p) (pt m g q)) := by
  intro P hP ⟨a, β⟩ ⟨a', β'⟩
  have hne : pt m g p ≠ pt m g q := fun h => hpq ((pt_inj hg.le hg.le).1 h).2
  have old := hP.of_same S.joining (L.orient S) w1 w2 hne (by simp [pt, hd])
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact L.same old _ _ h1 h2 (hc _ _)

/-- The first cycle is exchanged in the gaps below `k`, the second in those from `l` on; the steep
tours have the labels `c`, and are passed in the directions `δ`. -/
def Stage (C : Bool → SimpleGraph T) (m : ℕ) (s : T) (k l : ℕ) (c : T → T) (δ : T → Bool) : Prop :=
  ∃ e σ, State C m e σ ∧ Level m s e σ c δ ∧
    ∀ r g, e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)

variable {k l : ℕ}

omit [AddCommGroup T] in
/-- The next gap of the cycle `r`: from the bottom for the first, from the top for the second. -/
theorem next_gap (hkl : k < l) (hl : l ≤ m)
    (hp : ∀ r g, e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m))
    (S : State C m e σ) (r : Bool) (hC : (C r).Adj p q)
    (ht : ∀ {g p' q'}, e r g = some (p', q') → s(p, q) ≠ s(p', q')) :
    ∃ g < m, Whole σ (pt m g p) ∧ Whole σ (pt m g q) ∧
      State C m (put e r g p q) (exch σ (pt m g p) (pt m g q)) ∧
      ∀ r' g', put e r g p q r' g' ≠ none ↔ (r' = false ∧ g' < bif r then k else k + 1) ∨
        (r' = true ∧ (bif r then l - 1 else l) ≤ g' ∧ g' < m) := by
  have no : ∀ r g, ¬ ((r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)) → e r g = none :=
    fun r g h => by by_contra h'; exact h ((hp r g).1 h')
  obtain ⟨g, hg⟩ : ∃ g, g = bif r then l - 1 else k := ⟨_, rfl⟩
  have hgm : g < m := by cases r <;> simp at hg <;> omega
  have h0 : e r g = none := no _ _ (by cases r <;> simp at hg ⊢ <;> omega)
  have h0' : e (!r) g = none := no _ _ (by cases r <;> simp at hg ⊢ <;> omega)
  have ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' :=
    fun p' q' h => by rw [h0'] at h; cases h
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hgm
  refine ⟨g, hgm, w1, w2, S.put h0 ha hgm hC fun g' p' q' _ h => ht h, fun r' g' => ?_⟩
  unfold LayerStages.put
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    cases r' <;> simp at hg ⊢ <;> omega
  · rw [hp]
    cases r <;> cases r' <;> simp at hg h ⊢ <;> omega

theorem Stage.merge [Finite T] (H : Stage C m s k l c δ) (hkl : k < l) (hl : l ≤ m) (r : Bool)
    (hC : (C r).Adj p q) (hpq : c p ≠ c q) :
    Stage C m s (bif r then k else k + 1) (bif r then l - 1 else l) (glue c p q)
      (turned c δ p q) := by
  obtain ⟨e, σ, S, L, hp⟩ := H
  obtain ⟨g, hg, w1, w2, S', hp'⟩ := next_gap hkl hl hp S r hC fun {g p' q'} h h' => by
    have := (L.entry h).1
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hpq this, hpq this.symm]
  exact ⟨_, _, S', L.merge S hg w1 w2 hpq, hp'⟩

theorem Stage.neutral [Finite T] (H : Stage C m s k l c δ) (hkl : k < l) (hl : l ≤ m) (r : Bool)
    (hC : (C r).Adj p q) (hd : δ p = δ q) (hc : ∀ t t', c t = c t') :
    Ready C m s (bif r then k else k + 1) (bif r then l - 1 else l) := by
  obtain ⟨e, σ, S, L, hp⟩ := H
  obtain ⟨g, hg, w1, w2, S', hp'⟩ := next_gap hkl hl hp S r hC fun {g p' q'} h h' => by
    have := (L.entry h).2
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this hd, this hd.symm]
  exact ⟨_, _, S', L.neutral S hg w1 w2 hC.ne hd hc, hp'⟩

omit [DecidableEq T] in
theorem Stage.ready (H : Stage C m s k l c δ) (hc : ∀ t t', c t = c t') : Ready C m s k l := by
  obtain ⟨e, σ, S, L, hp⟩ := H
  refine ⟨e, σ, S, fun P hP ⟨a, β⟩ ⟨a', β'⟩ => ?_, hp⟩
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact L.same hP _ _ h1 h2 (hc _ _)

omit [DecidableEq T] in
theorem Stage.start (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) :
    Stage C m s 0 m c fun _ => false :=
  ⟨_, _, State.start, Level.start h1 h2, fun r g => by simp⟩

end step

end LayerStages
