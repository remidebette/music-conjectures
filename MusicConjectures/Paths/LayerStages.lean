module

public import KnownResultsPaperLib.Combinatorics.Graph.Layers
public import MusicConjectures.Paths.Strands

/-!
# Exchanges between layers, one after the other

Take two Hamilton cycles `C false`, `C true` on the same places `T`, `m + 1` layers of them, and
the steps up from layer to layer, that come back to the first layer moved by `s`
(`Layers.lean`). To make three Hamilton cycles, each of the two has to be exchanged once with the
steep colour in each of the `m` gaps. Here the exchanges are made one after the other.

* `State`: the exchanges made so far, for any number of cycles (`ManyTours.lean` uses it for three).
  `State.pair_at` fills two gaps in a row for one cycle. What follows is for two cycles.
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

/-- The exchanges made so far: `e r g` is the edge of the cycle `r` exchanged in the gap `g`. The
gap `m` leads from the last layer back to the first. In the gap 0, no edge has both ends in `B`:
it holds the ends of an edge of the first layer already exchanged in the gap `m`. -/
structure State {ι : Type*} (C : ι → SimpleGraph T) (m : ℕ) (B : Finset T) (e : ι → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  joining : Joining σ
  small : ∀ {r g p q}, e r g = some (p, q) → g ≤ m
  done : ∀ {r g p q}, e r g = some (p, q) → ∀ β, σ (pt m g p, β) = (pt m g q, β) ∧
    σ (pt m g q, β) = (pt m g p, β)
  whole : ∀ {g t}, g ≤ m → (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) → Whole σ (pt m g t)
  adj : ∀ {r g p q}, e r g = some (p, q) → (C r).Adj p q
  apart : ∀ {r r' g p q p' q'}, r ≠ r' → e r g = some (p, q) → e r' g = some (p', q') →
    p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q'
  turn : ∀ {r g p q p' q'}, e r g = some (p, q) → e r (g + 1) = some (p', q') →
    s(p, q) ≠ s(p', q')
  first : ∀ {r p q}, e r 0 = some (p, q) → p ∈ B → q ∉ B

/-- One more edge. -/
def put {ι : Type*} [DecidableEq ι] (e : ι → ℕ → Option (T × T)) (r : ι) (g : ℕ) (p q : T) :
    ι → ℕ → Option (T × T) :=
  fun r' g' => if r' = r ∧ g' = g then some (p, q) else e r' g'

section any

variable {ι : Type*} {C : ι → SimpleGraph T} {B : Finset T} {e : ι → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T}

omit [AddCommGroup T] in
theorem put_eq [DecidableEq ι] {r r' : ι} {g g' : ℕ} {p q p' q' : T} (h : put e r g p q r' g' = some (p', q')) :
    (r' = r ∧ g' = g ∧ p' = p ∧ q' = q) ∨ (¬ (r' = r ∧ g' = g) ∧ e r' g' = some (p', q')) := by
  unfold put at h
  split_ifs at h with h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h1.1, h1.2, h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨h1, h⟩

omit [AddCommGroup T] in
/-- At the start every strand is whole. -/
theorem State.start : State C m B (fun _ _ => none) fun a => (a.1, !a.2) where
  joining := ⟨fun a => by simp, fun a h => by simpa using congrArg Prod.snd h⟩
  small h := by simp at h
  done h := by simp at h
  whole _ _ := fun _ => rfl
  adj h := by simp at h
  apart _ h := by simp at h
  turn h := by simp at h
  first h := by simp at h

omit [AddCommGroup T] in
theorem State.change (S : State C m B e σ) {B' : Finset T} (h : ∀ r, e r 0 = none) :
    State C m B' e σ :=
  { S with first := fun {r p q} h' => by rw [h] at h'; cases h' }

section put

variable (S : State C m B e σ) {r : ι} {g : ℕ} {p q : T} (h0 : e r g = none)
  (ha : ∀ r', r' ≠ r → ∀ p' q', e r' g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
include S h0 ha

omit [AddCommGroup T] in
/-- The two strands to be exchanged are still whole. -/
theorem State.whole_pair_of (hg : g ≤ m) : Whole σ (pt m g p) ∧ Whole σ (pt m g q) := by
  constructor <;> refine S.whole hg fun r' p' q' h => ?_
  all_goals
    by_cases k : r' = r
    · rw [k, h0] at h; cases h
    · have := ha r' k p' q' h; tauto

omit [AddCommGroup T] in
theorem State.put_of [DecidableEq ι] [DecidableEq T] (hg : g ≤ m) (hC : (C r).Adj p q)
    (hB : g = 0 → p ∈ B → q ∉ B)
    (ht : ∀ g' p' q', g' = g + 1 ∨ g = g' + 1 → e r g' = some (p', q') → s(p, q) ≠ s(p', q')) :
    State C m B (put e r g p q) (exch σ (pt m g p) (pt m g q)) := by
  obtain ⟨w1, w2⟩ := S.whole_pair_of h0 ha hg
  have ne : pt m g p ≠ pt m g q := fun h => hC.ne ((pt_inj hg hg).1 h).2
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
        simp only [ne_eq, pt_inj hg' hg, not_and]
        by_cases h2 : g' = g
        · subst h2
          have := ha r' (fun k => h1 ⟨k, rfl⟩) p' q' h
          grind
        · tauto
      rw [exch_of_ne out.1 out.2.1, exch_of_ne out.2.2.1 out.2.2.2]
      exact S.done h β
  · intro g' t hg' h
    have old : ∀ r' p' q', e r' g' = some (p', q') → t ≠ p' ∧ t ≠ q' := fun r' p' q' h' => by
      refine h r' p' q' ?_
      have : ¬ (r' = r ∧ g' = g) := by rintro ⟨rfl, rfl⟩; rw [h0] at h'; cases h'
      simp [LayerStages.put, this, h']
    refine (S.whole hg' old).exch ?_ ?_ <;> rw [ne_eq, pt_inj hg' hg] <;> rintro ⟨rfl, rfl⟩
    · exact (h r t q (by simp [LayerStages.put])).1 rfl
    · exact (h r p t (by simp [LayerStages.put])).2 rfl
  · intro r' g' p' q' h
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩
    exacts [hC, S.adj h]
  · intro r₁ r₂ g' p₁ q₁ p₂ q₂ hr h h'
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, k⟩ <;>
      rcases put_eq h' with ⟨h1, h2, rfl, rfl⟩ | ⟨-, k'⟩
    · exact absurd h1.symm hr
    · exact ha _ hr.symm _ _ k'
    · subst h1 h2
      have := ha _ hr _ _ k
      grind
    · exact S.apart hr k k'
  · intro r' g' p₁ q₁ p₂ q₂ h h'
    rcases put_eq h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, k⟩ <;>
      rcases put_eq h' with ⟨h1, h2, rfl, rfl⟩ | ⟨-, k'⟩
    · omega
    · exact ht _ _ _ (Or.inl rfl) k'
    · subst h1 h2
      exact (ht _ _ _ (Or.inr rfl) k).symm
    · exact S.turn k k'
  · intro r' p₁ q₁ h
    rcases put_eq h with ⟨rfl, h0, rfl, rfl⟩ | ⟨-, k⟩
    exacts [hB h0.symm, S.first k]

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

omit [AddCommGroup T] in
/-- Each strand is whole or in an exchange. -/
theorem State.or (S : State C m B e σ) {g : ℕ} (hg : g ≤ m) (t : T) : Whole σ (pt m g t) ∨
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

/-- With one steep tour, whatever does not change along the steep steps that are left, nor along the
exchanged edges, is the same everywhere. -/
theorem State.const (S : State C m B e σ) (h1 : One (up m s) σ) {α : Type*} (F : ℕ → T → α)
    (vert : ∀ g < m, ∀ t, (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) → F g t = F (g + 1) t)
    (pair : ∀ r, ∀ g < m, ∀ p q, e r g = some (p, q) → F g p = F g q ∧ F (g + 1) p = F (g + 1) q)
    (wrap : ∀ t, (∀ r p q, e r m = some (p, q) → t ≠ p ∧ t ≠ q) → F m t = F 0 (t + s))
    (wpair : ∀ r p q, e r m = some (p, q) → F m p = F m q ∧ F 0 (p + s) = F 0 (q + s))
    {i : ℕ} (hi : i ≤ m) (t : T) : F i t = F 0 0 := by
  classical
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
      have ends : ∀ r p q, e r g = some (p, q) → val (pt m g p, β) = val (pt m g q, β) := by
        intro r p q h'
        rcases Nat.lt_or_ge g m with h | h
        · cases β
          · rw [low hg, low hg]; exact (pair r g h p q h').1
          · rw [high h, high h]; exact (pair r g h p q h').2
        · obtain rfl : g = m := by omega
          cases β
          · rw [low hg, low hg]; exact (wpair r p q h').1
          · rw [last, last]; exact (wpair r p q h').2
      by_cases ht : ∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q
      · rw [S.whole hg ht]
        rcases Nat.lt_or_ge g m with h | h
        · have v := vert g h t ht
          cases β
          · exact (high h).trans (v.symm.trans (low hg).symm)
          · exact (low hg).trans (v.trans (high h).symm)
        · obtain rfl : g = m := by omega
          have v := wrap t ht
          cases β
          · exact last.trans (v.symm.trans (low hg).symm)
          · exact (low hg).trans (v.trans last.symm)
      · push Not at ht
        obtain ⟨r, p, q, h', h2⟩ := ht
        by_cases h3 : t = p
        · rw [h3, (S.done h' β).1, ends r p q h']
        · rw [h2 h3, (S.done h' β).2, ends r p q h']
  have := h1 _ (key (F 0 0)) (pt m i t, false) (pt m 0 0, false)
  rw [low (by omega), low (by omega)] at this
  simpa using this

omit [AddCommGroup T] in
/-- The edges exchanged, as functions of the gap; after the last gap, the last two in turn. -/
theorem State.exists_edges_of_two_le (S : State C m B e σ) (hm : 2 ≤ m)
    (full : ∀ r, ∀ g < m, e r g ≠ none) :
    ∃ p q : ι → ℕ → T, (∀ r, ∀ g < m, e r g = some (p r g, q r g)) ∧
      (∀ r g, (C r).Adj (p r g) (q r g)) ∧
      (∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1))) ∧
      ∀ r r', r ≠ r' → ∀ g, p r g ≠ p r' g ∧ p r g ≠ q r' g ∧ q r g ≠ p r' g ∧ q r g ≠ q r' g := by
  have ex : ∀ r g, ∃ p q, e r (fold m g) = some (p, q) := fun r g => by
    obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (full r _ (fold_lt hm g))
    exact ⟨p, q, h⟩
  choose p q hpq using ex
  refine ⟨p, q, fun r g h => ?_, fun r g => S.adj (hpq r g), fun r g => ?_,
    fun r r' hr g => S.apart hr (hpq r g) (hpq r' g)⟩
  · have := hpq r g; rwa [fold, ite_eq_left h] at this
  · have h := hpq r g
    have h' := hpq r (g + 1)
    rcases fold_succ hm g with k | k
    · rw [k] at h'; exact S.turn h h'
    · rw [k] at h; exact (S.turn h' h).symm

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
/-- Three places in a row on a cycle, away from the places `F`, the middle one away from `E` too:
each place of `F` rules out three middles at most. -/
theorem exists_three [Fintype T] [DecidableEq T] {D : SimpleGraph T}
    (hD : ∀ v, (D.neighborSet v).encard = 2) (F E : Finset T)
    (hT : 3 * F.card + E.card < Fintype.card T) :
    ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ a ≠ c ∧ a ∉ F ∧ b ∉ F ∧ c ∉ F ∧ b ∉ E ∧
      ∀ w, D.Adj b w → w = a ∨ w = c := by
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
  exact ⟨x b, b, y b, (ax b).symm, ay b, hxy b, out _ (ax b), b1, out _ (ay b), b4, fun w hw => by
    rw [← mem_neighborSet, hv] at hw; simpa using hw⟩

/-- **Two gaps filled**, at two edges `a b` and `b c` of the cycle `r` that keep away from what is
there already: one of the two orders leaves one tour. -/
theorem State.pair_at [DecidableEq ι] [Finite T] [DecidableEq T] (S : State C m B e σ) (h1 : One (up m s) σ)
    {r : ι} {g : ℕ} (hg : g + 1 < m) (h0 : e r g = none) (h0' : e r (g + 1) = none) {a b c : T}
    (hab : (C r).Adj a b) (hbc : (C r).Adj b c) (hac : a ≠ c)
    (off : ∀ x ∈ [a, b, c], ∀ g', g' = g ∨ g' = g + 1 → ∀ r', r' ≠ r → ∀ p q,
      e r' g' = some (p, q) → x ≠ p ∧ x ≠ q)
    (turn : ∀ g' p q, g' = g + 2 ∨ g = g' + 1 → e r g' = some (p, q) →
      s(a, b) ≠ s(p, q) ∧ s(b, c) ≠ s(p, q)) (hB : g = 0 → b ∉ B) :
    ∃ u w, ((u = a ∧ w = c) ∨ (u = c ∧ w = a)) ∧ ∃ σ',
      State C m B (LayerStages.put (LayerStages.put e r g u b) r (g + 1) b w) σ' ∧
        One (up m s) σ' := by
  have fa := off a (by simp)
  have fb := off b (by simp)
  have fc := off c (by simp)
  have wh : ∀ {x}, (∀ g', g' = g ∨ g' = g + 1 → ∀ r', r' ≠ r → ∀ p q, e r' g' = some (p, q) →
      x ≠ p ∧ x ≠ q) →
      Whole σ (pt m g x) ∧ Whole σ (up m s (pt m g x)) := by
    intro x hx
    rw [up_pt (by omega)]
    constructor
    · refine S.whole (by omega) fun r' p q h => ?_
      by_cases k : r' = r
      · rw [k, h0] at h; cases h
      · exact hx g (Or.inl rfl) r' k p q h
    · refine S.whole (by omega) fun r' p q h => ?_
      by_cases k : r' = r
      · rw [k, h0'] at h; cases h
      · exact hx (g + 1) (Or.inr rfl) r' k p q h
  have ne : ∀ {x y : T}, x ≠ y → pt m g x ≠ pt m g y := fun h h' =>
    h ((pt_inj (by omega) (by omega)).1 h').2
  -- either order of the two exchanges is allowed
  have go : ∀ {u w : T}, (C r).Adj u b → (C r).Adj b w → u ≠ w →
      (∀ r', r' ≠ r → ∀ p q, e r' g = some (p, q) → u ≠ p ∧ u ≠ q) →
      (∀ r', r' ≠ r → ∀ p q, e r' (g + 1) = some (p, q) → w ≠ p ∧ w ≠ q) →
      (∀ g' p q, g' = g + 2 ∨ g = g' + 1 → e r g' = some (p, q) →
        s(u, b) ≠ s(p, q) ∧ s(b, w) ≠ s(p, q)) →
      State C m B (LayerStages.put (LayerStages.put e r g u b) r (g + 1) b w)
        (exch (exch σ (pt m g u) (pt m g b)) (pt m (g + 1) b) (pt m (g + 1) w)) := by
    intro u w hu hw huw f1 f2 ht
    have S1 := S.put_of (g := g) h0 (fun r' k p q h => ⟨(f1 r' k p q h).1, (f1 r' k p q h).2,
      (fb g (Or.inl rfl) r' k p q h).1, (fb g (Or.inl rfl) r' k p q h).2⟩) (by omega) hu
      (fun h _ => hB h) (by
        rintro g' p q (rfl | h2) h
        · rw [h0'] at h; cases h
        · exact (ht g' p q (Or.inr h2) h).1)
    refine S1.put_of (g := g + 1) (by simp [LayerStages.put, h0']) (fun r' k p q h => ?_) (by omega) hw
      (by omega) ?_
    · have h : e r' (g + 1) = some (p, q) := by simpa [LayerStages.put, k] using h
      exact ⟨(fb _ (Or.inr rfl) r' k p q h).1, (fb _ (Or.inr rfl) r' k p q h).2,
        (f2 r' k p q h).1, (f2 r' k p q h).2⟩
    · rintro g' p q (rfl | h2) h
      · have h : e r (g + 2) = some (p, q) := by
          simpa [LayerStages.put, show g + 1 + 1 ≠ g by omega] using h
        exact (ht _ p q (Or.inl rfl) h).2
      · obtain rfl : g' = g := by omega
        have h : u = p ∧ b = q := by simpa [LayerStages.put] using h
        rw [← h.1, ← h.2, Sym2.eq_swap]
        intro h'
        exact huw (Sym2.congr_left.1 h').symm
  have key := one_or_one S.joining h1 (ne hab.ne) (ne hac) (ne hbc.ne) (wh fa) (wh fb) (wh fc) (by
      have : ∀ x y : T, up m s (pt m g x) ≠ pt m g y := fun x y h => by
        rw [up_pt (by omega), pt_inj (by omega) (by omega)] at h; omega
      simp [this])
  simp only [up_pt (show g < m by omega)] at key
  rcases key with k | k
  · exact ⟨a, c, Or.inl ⟨rfl, rfl⟩, _, go hab hbc hac (fa g (Or.inl rfl)) (fc _ (Or.inr rfl)) turn,
      k⟩
  · refine ⟨c, a, Or.inr ⟨rfl, rfl⟩, _, go hbc.symm hab.symm hac.symm (fc g (Or.inl rfl))
      (fa _ (Or.inr rfl)) (fun g' p q h h' => ?_), k⟩
    rw [Sym2.eq_swap (a := c), Sym2.eq_swap (a := b) (b := a)]
    exact (turn g' p q h h').symm

end any

/-! ### Two tours -/

variable {C : Bool → SimpleGraph T} {B : Finset T} {W : Option (T × T)}
  {e : Bool → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool} {s : T}

/-- What holds for the other of two holds for all but one. -/
theorem forall_ne_bool {r : Bool} {P : Bool → Prop} (h : P !r) (r' : Bool) (h' : r' ≠ r) : P r' :=
  Bool.eq_not.2 h' ▸ h

section put

variable (S : State C m B e σ) {r : Bool} {g : ℕ} {p q : T} (h0 : e r g = none)
  (ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
include S h0 ha

omit [AddCommGroup T] in
theorem State.whole_pair (hg : g ≤ m) : Whole σ (pt m g p) ∧ Whole σ (pt m g q) :=
  S.whole_pair_of h0 (forall_ne_bool ha) hg

omit [AddCommGroup T] in
theorem State.put [DecidableEq T] (hg : g ≤ m) (hC : (C r).Adj p q)
    (hB : g = 0 → p ∈ B → q ∉ B)
    (ht : ∀ g' p' q', g' = g + 1 ∨ g = g' + 1 → e r g' = some (p', q') → s(p, q) ≠ s(p', q')) :
    State C m B (put e r g p q) (exch σ (pt m g p) (pt m g q)) :=
  S.put_of h0 (forall_ne_bool ha) hg hC hB ht

end put

omit [AddCommGroup T] in
/-- With 8 notes or more, two other edges with four different ends. -/
theorem exists_spare [Finite T] (hD : ∀ r v, ((C r).neighborSet v).encard = 2) (hT : 8 ≤ Nat.card T)
    (p q : Bool → T) : ∃ p' q' : Bool → T, (∀ r, (C r).Adj (p' r) (q' r)) ∧
      (∀ r, s(p r, q r) ≠ s(p' r, q' r)) ∧ p' false ≠ p' true ∧ p' false ≠ q' true ∧
        q' false ≠ p' true ∧ q' false ≠ q' true := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at hT
  have nb : ∀ r v, ∃ x y, x ≠ y ∧ ∀ w, (C r).Adj v w ↔ w = x ∨ w = y := fun r v => by
    obtain ⟨x, y, hxy, h⟩ := Set.encard_eq_two.1 (hD r v)
    exact ⟨x, y, hxy, fun w => by rw [← mem_neighborSet, h]; simp⟩
  have pick : ∀ F : Finset T, F.card ≤ 6 → ∃ x, x ∉ F := fun F hF => by
    by_contra h
    push Not at h
    have : F = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ] at hF
    omega
  obtain ⟨x, hx⟩ := pick {p false, q false} (Finset.card_le_two.trans (by omega))
  obtain ⟨y, _, -, hy⟩ := nb false x
  have hxy := (hy y).2 (Or.inl rfl)
  obtain ⟨x₁, x₂, -, h1⟩ := nb true x
  obtain ⟨z, hz⟩ := pick {p true, q true, x, y, x₁, x₂} Finset.card_le_six
  obtain ⟨w₁, w₂, h2, h3⟩ := nb true z
  obtain ⟨w, hw, hwy⟩ : ∃ w, (C true).Adj z w ∧ w ≠ y := by
    by_cases h : w₁ = y
    exacts [⟨w₂, (h3 _).2 (Or.inr rfl), fun k => h2 (h.trans k.symm)⟩,
      ⟨w₁, (h3 _).2 (Or.inl rfl), h⟩]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hz
  have hwx : w ≠ x := by
    rintro rfl
    rcases (h1 z).1 hw.symm with h | h
    exacts [hz.2.2.2.2.1 h, hz.2.2.2.2.2 h]
  refine ⟨fun r => bif r then z else x, fun r => bif r then w else y, ?_, ?_, Ne.symm hz.2.2.1,
    hwx.symm, Ne.symm hz.2.2.2.1, hwy.symm⟩
  · rintro (_ | _)
    exacts [hxy, hw]
  · rintro (_ | _) h <;> rcases Sym2.eq_iff.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      simp only [Bool.cond_true, Bool.cond_false] at h4 h5 <;> tauto

/-- Three layers or more, or two layers of 8 notes or more that `s` moves. -/
def Room (m : ℕ) (s : T) : Prop := 2 ≤ m ∨ m = 1 ∧ s ≠ 0 ∧ 8 ≤ Nat.card T

theorem Room.pos (h : Room m s) : 1 ≤ m := by rcases h with h | h <;> omega

theorem Room.moves (h : Room m s) : s ≠ 0 ∨ 3 ≤ m + 1 := by
  rcases h with h | h
  exacts [Or.inr (by omega), Or.inl h.2.1]

/-- The edges exchanged, as functions of the gap; after the last gap, the last two in turn. -/
theorem State.exists_edges [Finite T] (S : State C m B e σ) (hm : Room m s)
    (hD : ∀ r v, ((C r).neighborSet v).encard = 2) (full : ∀ r, ∀ g < m, e r g ≠ none) :
    ∃ p q : Bool → ℕ → T, (∀ r, ∀ g < m, e r g = some (p r g, q r g)) ∧
      (∀ r g, (C r).Adj (p r g) (q r g)) ∧
      (∀ r g, s(p r g, q r g) ≠ s(p r (g + 1), q r (g + 1))) ∧
      ∀ g, p false g ≠ p true g ∧ p false g ≠ q true g ∧ q false g ≠ p true g ∧
        q false g ≠ q true g := by
  rcases hm with hm | ⟨rfl, -, hT⟩
  swap
  · have ex : ∀ r, ∃ p q, e r 0 = some (p, q) := fun r => by
      obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (full r 0 one_pos)
      exact ⟨p, q, h⟩
    choose p q hpq using ex
    obtain ⟨p', q', h1, h2, h3⟩ := exists_spare hD hT p q
    refine ⟨fun r g => if g % 2 = 0 then p r else p' r, fun r g => if g % 2 = 0 then q r else q' r,
      fun r g h => ?_, fun r g => ?_, fun r g => ?_, fun g => ?_⟩
    · obtain rfl : g = 0 := by omega
      exact hpq r
    · dsimp only
      split_ifs
      exacts [S.adj (hpq r), h1 r]
    · rcases Nat.mod_two_eq_zero_or_one g with h | h
      · simpa [h, Nat.add_mod] using h2 r
      · simpa [h, Nat.add_mod] using (h2 r).symm
    · dsimp only
      split_ifs
      exacts [S.apart (by decide) (hpq false) (hpq true), h3]
  obtain ⟨p, q, h1, h2, h3, h4⟩ := S.exists_edges_of_two_le hm full
  exact ⟨p, q, h1, h2, h3, h4 _ _ (by decide)⟩

/-- **All exchanges made, one steep tour**: three Hamilton cycles. -/
theorem State.isHamiltonDecomposableInto [Finite T] {G : SimpleGraph T} (S : State C m B e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hm : Room m s) (full : ∀ r, ∀ g < m, e r g ≠ none)
    (hw : ∀ r, e r m = none) (h1 : One (up m s) σ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  have m1 := hm.pos
  obtain ⟨p, q, at', adj, turn, apart⟩ := S.exists_edges hm (fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v) full
  refine Layers.isHamiltonDecomposableInto (hC false) (hC true) hd (by omega) hm.moves
    (p₁ := p false) (q₁ := q false) (p₂ := p true) (q₂ := q true) (adj _) (adj _) (turn _) (turn _)
    apart ?_
  intro α F J
  refine ⟨F 0 0, fun i hi t => S.const h1 F (fun g hg t ht => ?_) (fun r g hg p' q' h => ?_)
    (fun t _ => by simpa using J.wrap t) (fun r p' q' h => by rw [hw] at h; cases h) (by omega) t⟩
  · have h1 := ht false _ _ (at' _ g hg)
    have h2 := ht true _ _ (at' _ g hg)
    exact J.vert g (by omega) t h1.1 h1.2 h2.1 h2.2
  · rw [at' r g hg] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases r
    exacts [⟨J.one g (by omega), J.one' g (by omega)⟩, ⟨J.two g (by omega), J.two' g (by omega)⟩]

/-! ### Filling the gaps -/

/-- **Two gaps in a row** are filled for one of the two cycles, and one steep tour stays one. -/
theorem State.pair [Fintype T] [DecidableEq T] (S : State C m B e σ) (h1 : One (up m s) σ)
    {r : Bool} (hD : ∀ v, ((C r).neighborSet v).encard = 2) (hT : 17 ≤ Fintype.card T)
    (hB : B.card ≤ 2) {g : ℕ} (hg : g + 1 < m) (h0 : e r g = none) (h0' : e r (g + 1) = none) :
    ∃ p q p' q' σ', State C m B (LayerStages.put (LayerStages.put e r g p q) r (g + 1) p' q') σ' ∧
      One (up m s) σ' := by
  obtain ⟨a, b, c, hab, hbc, hac, fa, fb, fc, eb, -⟩ := exists_three hD
    (ends (e (!r) g) ∪ ends (e (!r) (g + 1)))
    ((if g = 0 then B else ends (e r (g - 1))) ∪ ends (e r (g + 2)))
    (by
      have := Finset.card_union_le (ends (e (!r) g)) (ends (e (!r) (g + 1)))
      have := Finset.card_union_le (if g = 0 then B else ends (e r (g - 1))) (ends (e r (g + 2)))
      have := card_ends (e (!r) g)
      have := card_ends (e (!r) (g + 1))
      have := card_ends (e r (g + 2))
      have := card_ends (e r (g - 1))
      split_ifs at * <;> omega)
  simp only [Finset.mem_union, not_or] at fa fb fc eb
  have mem : ∀ {x : T} {o : Option (T × T)}, x ∉ ends o → ∀ p q, o = some (p, q) →
      x ≠ p ∧ x ≠ q := by
    rintro x _ hx p q rfl
    simpa [ends] using hx
  have off : ∀ x ∈ [a, b, c], ∀ g', g' = g ∨ g' = g + 1 → ∀ p q, e (!r) g' = some (p, q) →
      x ≠ p ∧ x ≠ q := by
    intro x hx g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rcases hg' with rfl | rfl
    exacts [mem fa.1, mem fa.2, mem fb.1, mem fb.2, mem fc.1, mem fc.2]
  obtain ⟨u, w, -, σ', S', h1'⟩ := S.pair_at h1 hg h0 h0' hab hbc hac
    (fun x hx g' hg' => forall_ne_bool (off x hx g' hg')) (fun g' p q hg' h => by
    have hb : b ≠ p ∧ b ≠ q := by
      rcases hg' with rfl | rfl
      · exact mem eb.2 p q h
      · exact mem (by simpa using eb.1) p q h
    constructor <;> intro h' <;> rcases Sym2.eq_iff.1 h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> tauto)
    (fun h => by simpa [h] using eb.1)
  exact ⟨u, b, b, w, σ', S', h1'⟩

/-- An even number of gaps in a row is filled. -/
theorem State.fill [Fintype T] [DecidableEq T] {r : Bool}
    (hD : ∀ v, ((C r).neighborSet v).encard = 2) (hT : 17 ≤ Fintype.card T)
    (hB : B.card ≤ 2) (n a : ℕ)
    (S : State C m B e σ) (h1 : One (up m s) σ) (ha : a + 2 * n ≤ m)
    (h0 : ∀ g, a ≤ g → g < a + 2 * n → e r g = none) :
    ∃ e' σ', State C m B e' σ' ∧ One (up m s) σ' ∧
      (∀ g, a ≤ g → g < a + 2 * n → e' r g ≠ none) ∧
      ∀ r' g, ¬ (r' = r ∧ a ≤ g ∧ g < a + 2 * n) → e' r' g = e r' g := by
  induction n generalizing a e σ with
  | zero => exact ⟨e, σ, S, h1, by omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨p, q, p', q', σ', S', h1'⟩ := S.pair h1 hD hT hB (g := a) (by omega)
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
`l` on, and the first also at `W` in the gap `m`. -/
def Ready (C : Bool → SimpleGraph T) (m : ℕ) (B : Finset T) (W : Option (T × T)) (s : T)
    (k l : ℕ) : Prop :=
  ∃ e σ, State C m B e σ ∧ One (up m s) σ ∧
    (∀ r g, g ≠ m → (e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m))) ∧
    e false m = W ∧ e true m = none

theorem Ready.full [Fintype T] [DecidableEq T] {G : SimpleGraph T} {k l : ℕ}
    (R : Ready C m B W s k l) (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hT : 17 ≤ Fintype.card T) (hB : B.card ≤ 2) (hk : k ≤ m)
    (hl : l ≤ m) (hk2 : (m - k) % 2 = 0) (hl2 : l % 2 = 0) :
    ∃ e σ, State C m B e σ ∧ One (up m s) σ ∧ (∀ r, ∀ g < m, e r g ≠ none) ∧ e false m = W ∧
      e true m = none := by
  obtain ⟨e, σ, S, h1, hp, w1, w2⟩ := R
  have hD : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r v =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 v
  have none' : ∀ r g, g ≠ m → ¬ ((r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)) →
      e r g = none := fun r g h0 h => by by_contra h'; exact h ((hp r g h0).1 h')
  obtain ⟨e₁, σ₁, S₁, h₁, f₁, o₁⟩ := S.fill (hD false) hT hB ((m - k) / 2) k h1 (by omega)
    fun g h2 h3 => none' _ _ (by omega) (by simp; omega)
  obtain ⟨e₂, σ₂, S₂, h₂, f₂, o₂⟩ := S₁.fill (hD true) hT hB (l / 2) 0 h₁ (by omega)
    fun g h2 h3 => by rw [o₁ _ _ (by simp)]; exact none' _ _ (by omega) (by simp; omega)
  refine ⟨e₂, σ₂, S₂, h₂, fun r g hg => ?_, ?_, ?_⟩
  · cases r
    · rw [o₂ _ _ (by simp)]
      rcases Nat.lt_or_ge g k with h | h
      · rw [o₁ _ _ (by omega)]; exact (hp _ _ hg.ne).2 (Or.inl ⟨rfl, h⟩)
      · exact f₁ g h (by omega)
    · rcases Nat.lt_or_ge g l with h | h
      · exact f₂ g (by omega) (by omega)
      · rw [o₂ _ _ (by omega), o₁ _ _ (by simp)]; exact (hp _ _ hg.ne).2 (Or.inr ⟨rfl, h, hg⟩)
  · rw [o₂ _ _ (by simp), o₁ _ _ (by omega), w1]
  · rw [o₂ _ _ (by omega), o₁ _ _ (by simp), w2]

theorem Ready.isHamiltonDecomposableInto [Fintype T] [DecidableEq T] {G : SimpleGraph T} {k l : ℕ}
    (R : Ready C m ∅ none s k l)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hT : 17 ≤ Fintype.card T) (hm : 2 ≤ m) (hk : k ≤ m)
    (hl : l ≤ m) (hk2 : (m - k) % 2 = 0) (hl2 : l % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  obtain ⟨e, σ, S, h1, full, w1, w2⟩ := R.full hC hT (by simp) hk hl hk2 hl2
  exact S.isHamiltonDecomposableInto hC hd (Or.inl hm) full (by rintro (_ | _) <;> assumption) h1

/-! ### One steep tour less, or the same number -/

section level

variable {ι : Type*} {C : ι → SimpleGraph T} {e : ι → ℕ → Option (T × T)}

/-- `c` gives the same label to two places on the same steep tour, and `δ` tells in which direction
the tour passes them. -/
structure Level (m : ℕ) (B : Finset T) (s : T) (e : ι → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) (c : T → T) (δ : T → Bool) :
    Prop where
  label : ∀ t, c (t + s) = c t
  dir : ∀ t, δ (t + s) = δ t
  entry : ∀ {r g p q}, e r g = some (p, q) → c p = c q ∧ δ p ≠ δ q
  same : ∀ {P}, Inv (up m s) σ P → ∀ {g g' t t'} (β β' : Bool), g ≤ m → g' ≤ m → c t = c t' →
    P (pt m g t, β) = P (pt m g' t', β')
  base : ∀ x ∈ B, ∀ y ∈ B, c x = c y

theorem up_snd {X : Type*} {f : T → X} (hf : ∀ t, f (t + s) = f t) (a : Fin (m + 1) × T) :
    f (up m s a).2 = f a.2 := by
  obtain ⟨g, hg, t, rfl⟩ := exists_pt a
  rcases Nat.lt_or_ge g m with h | h
  · rw [up_pt h]; rfl
  · obtain rfl : g = m := by omega
    rw [up_last]; exact hf t

variable {c : T → T} {δ : T → Bool}

theorem Level.orient (S : State C m B e σ) (L : Level m B s e σ c δ) :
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

theorem Level.inv [DecidableEq T] (S : State C m B e σ) (L : Level m B s e σ c δ) (k : T) :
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
    Level m ∅ s (fun (_ : ι) _ => none) (fun a => (a.1, !a.2)) c fun _ => false where
  base := by simp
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

section glue

variable [DecidableEq T] {r : ι} {g : ℕ} {p q : T}

theorem Level.merge [DecidableEq ι] [Finite T]
    (S : State C m B e σ) (L : Level m B s e σ c δ) (hg : g ≤ m)
    (w1 : Whole σ (pt m g p)) (w2 : Whole σ (pt m g q)) (hpq : c p ≠ c q) :
    Level m B s (put e r g p q) (exch σ (pt m g p) (pt m g q)) (glue c p q) (turned c δ p q) where
  label t := by simp only [glue, L.label]
  base x hx y hy := by simp only [glue, L.base x hx y hy]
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
    have hne : pt m g p ≠ pt m g q := fun h => hpq (by rw [((pt_inj hg hg).1 h).2])
    have old := Inv.of_merge S.joining (L.orient S) w1 w2 (L.inv S (c p))
      (by simp [pt, Ne.symm hpq]) hP
    have link : P (pt m g p, false) = P (pt m g q, false) := by
      rw [← hP.2 (pt m g p, false), exch_left]
    have a := fun {g t t'} (β β' : Bool) (h : g ≤ m) (h' : c t = c t') =>
      L.same old (g := g) (t := t) (t' := t') β β' h hg h'
    simp only [glue] at h
    split_ifs at h with h3 h4 h4
    · exact L.same old _ _ h1 h2 (h3.trans h4.symm)
    · rw [a β false h1 h3, a β' false h2 h.symm, link]
    · rw [a β false h1 h, a β' false h2 h4, link]
    · exact L.same old _ _ h1 h2 h

/-- With one label, an edge passed twice in the same direction can be exchanged. -/
theorem Level.neutral [Finite T] (S : State C m B e σ) (L : Level m B s e σ c δ) (hg : g ≤ m)
    (w1 : Whole σ (pt m g p)) (w2 : Whole σ (pt m g q)) (hpq : p ≠ q) (hd : δ p = δ q)
    (hc : ∀ t t', c t = c t') : One (up m s) (exch σ (pt m g p) (pt m g q)) := by
  intro P hP ⟨a, β⟩ ⟨a', β'⟩
  have hne : pt m g p ≠ pt m g q := fun h => hpq ((pt_inj hg hg).1 h).2
  have old := hP.of_same S.joining (L.orient S) w1 w2 hne (by simp [pt, hd])
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact L.same old _ _ h1 h2 (hc _ _)

end glue

end level

section step

variable {c : T → T} {δ : T → Bool} [DecidableEq T] {r : Bool} {g : ℕ} {p q : T}

/-- The first cycle is exchanged in the gaps below `k`, the second in those from `l` on; the steep
tours have the labels `c`, and are passed in the directions `δ`. In the gap `m` the first cycle is
exchanged at `W`. -/
def Stage (C : Bool → SimpleGraph T) (m : ℕ) (B : Finset T) (W : Option (T × T)) (s : T) (k l : ℕ)
    (c : T → T) (δ : T → Bool) : Prop :=
  ∃ e σ, State C m B e σ ∧ Level m B s e σ c δ ∧
    (∀ r g, g ≠ m → (e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m))) ∧
    e false m = W ∧ e true m = none

variable {k l : ℕ}

omit [AddCommGroup T] in
/-- The next gap of the cycle `r`: from the bottom for the first, from the top for the second. -/
theorem next_gap (hkl : k < l) (hl : l ≤ m)
    (hp : ∀ r g, g ≠ m → (e r g ≠ none ↔ (r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)))
    (S : State C m B e σ) (r : Bool) (hC : (C r).Adj p q) (hB : p ∈ B → q ∉ B)
    (ht : ∀ {g p' q'}, e r g = some (p', q') → s(p, q) ≠ s(p', q')) :
    ∃ g < m, Whole σ (pt m g p) ∧ Whole σ (pt m g q) ∧
      State C m B (put e r g p q) (exch σ (pt m g p) (pt m g q)) ∧
      (∀ r' g', g' ≠ m → (put e r g p q r' g' ≠ none ↔
        (r' = false ∧ g' < bif r then k else k + 1) ∨
        (r' = true ∧ (bif r then l - 1 else l) ≤ g' ∧ g' < m))) ∧
      ∀ r', put e r g p q r' m = e r' m := by
  have no : ∀ r g, g ≠ m → ¬ ((r = false ∧ g < k) ∨ (r = true ∧ l ≤ g ∧ g < m)) → e r g = none :=
    fun r g h0 h => by by_contra h'; exact h ((hp r g h0).1 h')
  obtain ⟨g, hg⟩ : ∃ g, g = bif r then l - 1 else k := ⟨_, rfl⟩
  have hgm : g < m := by cases r <;> simp at hg <;> omega
  have h0 : e r g = none := no _ _ hgm.ne (by cases r <;> simp at hg ⊢ <;> omega)
  have h0' : e (!r) g = none := no _ _ hgm.ne (by cases r <;> simp at hg ⊢ <;> omega)
  have ha : ∀ p' q', e (!r) g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' :=
    fun p' q' h => by rw [h0'] at h; cases h
  obtain ⟨w1, w2⟩ := S.whole_pair h0 ha hgm.le
  refine ⟨g, hgm, w1, w2, S.put h0 ha hgm.le hC (fun _ => hB) fun g' p' q' _ h => ht h,
    fun r' g' hg' => ?_, fun r' => ?_⟩
  · unfold LayerStages.put
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      cases r' <;> simp at hg ⊢ <;> omega
    · rw [hp _ _ hg']
      cases r <;> cases r' <;> simp at hg h ⊢ <;> omega
  · unfold LayerStages.put
    rw [ite_eq_right (by omega)]

theorem Stage.merge [Finite T] (H : Stage C m B W s k l c δ) (hkl : k < l) (hl : l ≤ m) (r : Bool)
    (hC : (C r).Adj p q) (hpq : c p ≠ c q) :
    Stage C m B W s (bif r then k else k + 1) (bif r then l - 1 else l) (glue c p q)
      (turned c δ p q) := by
  obtain ⟨e, σ, S, L, hp, u1, u2⟩ := H
  obtain ⟨g, hg, w1, w2, S', hp', hm⟩ := next_gap hkl hl hp S r hC
    (fun h1 h2 => hpq (L.base _ h1 _ h2)) fun {g p' q'} h h' => by
      have := (L.entry h).1
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hpq this, hpq this.symm]
  exact ⟨_, _, S', L.merge S hg.le w1 w2 hpq, hp', (hm _).trans u1, (hm _).trans u2⟩

theorem Stage.neutral [Finite T] (H : Stage C m ∅ W s k l c δ) (hkl : k < l) (hl : l ≤ m) (r : Bool)
    (hC : (C r).Adj p q) (hd : δ p = δ q) (hc : ∀ t t', c t = c t') :
    Ready C m ∅ W s (bif r then k else k + 1) (bif r then l - 1 else l) := by
  obtain ⟨e, σ, S, L, hp, u1, u2⟩ := H
  obtain ⟨g, hg, w1, w2, S', hp', hm⟩ := next_gap hkl hl hp S r hC (by simp)
    fun {g p' q'} h h' => by
    have := (L.entry h).2
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this hd, this hd.symm]
  exact ⟨_, _, S', L.neutral S hg.le w1 w2 hC.ne hd hc, hp', (hm _).trans u1, (hm _).trans u2⟩

omit [DecidableEq T] in
theorem Stage.ready (H : Stage C m B W s k l c δ) (hc : ∀ t t', c t = c t') :
    Ready C m B W s k l := by
  obtain ⟨e, σ, S, L, hp⟩ := H
  refine ⟨e, σ, S, fun P hP ⟨a, β⟩ ⟨a', β'⟩ => ?_, hp⟩
  obtain ⟨g₁, h1, t, rfl⟩ := exists_pt a
  obtain ⟨g₂, h2, t', rfl⟩ := exists_pt a'
  exact L.same hP _ _ h1 h2 (hc _ _)

omit [DecidableEq T] in
theorem Stage.start (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) :
    Stage C m ∅ none s 0 m c fun _ => false :=
  ⟨_, _, State.start, Level.start h1 h2, fun r g _ => by simp, rfl, rfl⟩

/-- The first exchange in the gap from the last layer back to the first. -/
theorem Stage.start_wrap [Finite T] (hm : 0 < m) (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) (hC : (C false).Adj p q)
    (hpq : c p ≠ c q) :
    Stage C m {p + s, q + s} (some (p, q)) s 0 m (glue c p q) (turned c (fun _ => false) p q) := by
  have S : State C m ∅ _ _ := State.start
  have L := Level.start (ι := Bool) (m := m) h1 h2
  have w : ∀ x, Whole (fun a : (Fin (m + 1) × T) × Bool => (a.1, !a.2)) x := fun _ _ => rfl
  have S' := S.put (r := false) (g := m) rfl (by simp) le_rfl hC (by simp) (by simp)
  have L' := L.merge (r := false) S le_rfl (w _) (w _) hpq
  refine ⟨_, _, S'.change fun r => ?_, { L' with base := ?_ }, fun r g hg => ?_, ?_, ?_⟩
  · simp [LayerStages.put, hm.ne]
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [glue, h1]
  · simp [LayerStages.put, hg]
  · simp [LayerStages.put]
  · simp [LayerStages.put]

end step

end LayerStages
