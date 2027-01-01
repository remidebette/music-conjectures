module

public import MusicConjectures.Paths.BackbiteTileRows

/-!
# Turning two tiles together

Take a settled closed row on a board of tiles, with its functions `S` (`Sides`), and two tiles `e`,
`f` that alternate, neither of them free. Turning one of them breaks the row in two; turning both
leaves one closed row (`Sides.one_pair`). This file is about this **pair turn**.

* `Sides.pair`: the functions `S` after a pair turn (`pairS`): those of `e` and `f` change places.
  A tile that is not free stays so (`Sides.alt_pair_self`).
* `Sides.region`: three tiles. The notes are cut by `e` and `f` in four regions `S e = a, S f = b`;
  a tile `x` with an edge in one of them cuts it in two parts, and one of these is a region of `e`
  and `x`.
* `Sides.exists_through`: if `e` and `f` share no note and no two notes cut the board (`NoGap`),
  such a tile `x` exists in each region.
* `Sides.pairTurns`: so **a pair turn is a chain of turns of free tiles and of pair turns of tiles
  that share a note**. If `x` is free, turn `x`, `e`, `f` and `x` back (`Sides.round`); if not, turn
  `e` and `x`, then `x` and `f`: both pairs have a smaller region.

The pair turn is the operation of R. Arratia, B. Bollobás, G. B. Sorkin, "The interlace polynomial
of a graph", J. Combin. Theory Ser. B 92 (2004), 199-233, arXiv:math/0209045, Lemma 4, p. 3, on the
graph of the tiles that alternate; see also L. Traldi, arXiv:1101.1246, Definition 10, p. 4. The
chain, and its use for rows, are ours.
-/

@[expose] public section

namespace Backbite.Tiles

variable {V T : Type*} [DecidableEq T] {C : T → Bool → Bool → V} {S : T → V → ZMod 2}
  {t u e f x : T}

/-- Turn two tiles. -/
abbrev both (e f : T) : T → Bool := fun u => decide (u = e) ^^ decide (u = f)

theorem act_both_left (hne : e ≠ f) (m k : Bool) : act (both e f) C e m k = C e k m := by
  simp [act, both, hne]

theorem act_both_right (hne : e ≠ f) (m k : Bool) : act (both e f) C f m k = C f k m := by
  simp [act, both, hne.symm]

theorem act_both_of_ne (he : u ≠ e) (hf : u ≠ f) (m k : Bool) :
    act (both e f) C u m k = C u m k := by
  simp [act, both, he, hf]

theorem both_comm (e f : T) : both e f = both f e := funext fun _ => Bool.xor_comm _ _

/-- The functions `S` after the tiles `e` and `f`, which alternate and are not free, are turned
together. -/
def pairS (C : T → Bool → Bool → V) (S : T → V → ZMod 2) (e f : T) : T → V → ZMod 2 := fun u v =>
  if u = e then S f v else if u = f then S e v
  else S u v + alt C S u f * S e v + alt C S u e * S f v

/-! ### The functions `S` after a pair turn -/

/-- The change of `S t` between the two notes of the tile `u` with the same first index. -/
theorem Sides.across (h : Sides C S) (t u : T) (k : Bool) :
    S t (C u k false) + S t (C u k true) = alt C S t u := by
  cases k
  · rfl
  · exact h.alt_true t u

/-- After a pair turn the edges make one closed row, with the functions `pairS`. -/
theorem Sides.pair (h : Sides C S) (he : alt C S e e = 0) (hf : alt C S f f = 0)
    (hef : alt C S e f = 1) (hfe : alt C S f e = 1) :
    Sides (act (both e f) C) (pairS C S e f) := by
  have hne : e ≠ f := by rintro rfl; rw [he] at hef; exact zero_ne_one hef
  refine ⟨h.one_pair he hf hef hfe, fun t u k => ?_⟩
  -- the change of the old `S y` along the new edges
  have key : ∀ y, S y (act (both e f) C u false k) + S y (act (both e f) C u true k) =
      if u = e then alt C S y e else if u = f then alt C S y f else if u = y then 1 else 0 := by
    intro y
    by_cases hue : u = e
    · rw [ite_eq_left hue, hue, act_both_left hne, act_both_left hne]
      exact h.across y e k
    · rw [ite_eq_right hue]
      by_cases huf : u = f
      · rw [ite_eq_left huf, huf, act_both_right hne, act_both_right hne]
        exact h.across y f k
      · rw [ite_eq_right huf, act_both_of_ne hue huf, act_both_of_ne hue huf]
        exact h.side y u k
  have ke := key e
  have kf := key f
  have kt := key t
  unfold pairS
  by_cases hte : t = e
  · simp only [ite_eq_left hte]
    rw [kf, hf, hfe, hte]
    by_cases hue : u = e
    · simp only [ite_eq_left hue]
    · by_cases huf : u = f
      · simp only [ite_eq_right hue, ite_eq_left huf]
      · simp only [ite_eq_right hue, ite_eq_right huf]
  by_cases htf : t = f
  · simp only [ite_eq_right hte, ite_eq_left htf]
    rw [ke, he, hef, htf]
    by_cases hue : u = e
    · have huf : u ≠ f := fun h => hne (hue.symm.trans h)
      simp only [ite_eq_left hue, ite_eq_right huf]
    · by_cases huf : u = f
      · simp only [ite_eq_right hue, ite_eq_left huf]
      · simp only [ite_eq_right hue, ite_eq_right huf]
  simp only [ite_eq_right hte, ite_eq_right htf]
  by_cases hue : u = e
  · have hut : u ≠ t := fun h => hte (h.symm.trans hue)
    rw [ite_eq_left hue] at ke kf kt
    rw [he] at ke
    rw [hfe] at kf
    rw [ite_eq_right hut]
    linear_combination kt + alt C S t f * ke + alt C S t e * kf + alt C S t e * two_eq_zero
  · rw [ite_eq_right hue] at ke kf kt
    by_cases huf : u = f
    · have hut : u ≠ t := fun h => htf (h.symm.trans huf)
      rw [ite_eq_left huf] at ke kf kt
      rw [hef] at ke
      rw [hf] at kf
      rw [ite_eq_right hut]
      linear_combination kt + alt C S t f * ke + alt C S t e * kf + alt C S t f * two_eq_zero
    · rw [ite_eq_right huf] at ke kf kt
      rw [ite_eq_right hue] at ke
      rw [ite_eq_right huf] at kf
      linear_combination kt + alt C S t f * ke + alt C S t e * kf

/-- A tile that is not free is not free after a pair turn. -/
theorem Sides.alt_pair_self [Fintype T] (h : Sides C S) (hC : Paired C) (hne : e ≠ f)
    (h1 : alt C S u u = 0) : alt (act (both e f) C) (pairS C S e f) u u = 0 := by
  by_cases hue : u = e
  · subst hue
    simp only [alt, pairS, ite_true, act_both_left hne]
    exact (h.side _ _ _).trans (ite_eq_right hne)
  by_cases huf : u = f
  · subst huf
    simp only [alt, pairS, ite_eq_right hue, ite_true, act_both_right hne]
    exact (h.side _ _ _).trans (ite_eq_right hue)
  have h2 : alt C S e u = alt C S u e := h.alt_comm hC _ _
  have h3 : alt C S f u = alt C S u f := h.alt_comm hC _ _
  have e1 : alt (act (both e f) C) (pairS C S e f) u u =
      alt C S u u + alt C S u f * alt C S e u + alt C S u e * alt C S f u := by
    simp only [alt, pairS, ite_eq_right hue, ite_eq_right huf, act_both_of_ne hue huf]
    ring
  rw [e1, h1, h2, h3]
  linear_combination alt C S u f * alt C S u e * two_eq_zero

/-- After the pair turn of `e` and `f`, the tile `f` alternates with those that `e` alternated
with. -/
theorem alt_pair_right (hne : e ≠ f) {w : T} (hwe : w ≠ e) (hwf : w ≠ f) :
    alt (act (both e f) C) (pairS C S e f) f w = alt C S e w := by
  simp only [alt, pairS, ite_eq_right hne.symm, ite_true, act_both_of_ne hwe hwf]

/-! ### Three tiles -/

omit [DecidableEq T] in
theorem Paired.sum_jumps [Fintype T] (hC : Paired C) (P : V → ZMod 2) :
    ∑ u, ((P (C u false false) + P (C u true false)) +
      (P (C u false true) + P (C u true true))) = 0 := by
  rw [← hC P]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **Three tiles.** `x` and `f` each have one edge on the side `a` of `e`. Past the edge of `x`,
seen from the edge of `f`, one stays on the side `b` of `f`. -/
theorem Sides.region [Fintype T] (h : Sides C S) (hC : Paired C) (hef : e ≠ f) (hex : e ≠ x)
    (hfx : f ≠ x) (h1 : alt C S e f = 1) (h2 : alt C S e x = 1) {a b c : ZMod 2} {k₀ k₁ : Bool}
    (hx : S e (C x false k₀) = a) (hx' : S f (C x false k₀) = b)
    (hf : S e (C f false k₁) = a) (hf' : S x (C f false k₁) = c + 1)
    {v : V} (hv : S e v = a) (hv' : S x v = c) : S f v = b := by
  have hfe : alt C S f e = 1 := (h.alt_comm hC _ _).trans h1
  -- the indicator of the region `S e = a`, `S f = b + 1`, `S x = c`
  obtain ⟨Q, hQ⟩ : ∃ Q : V → ZMod 2, ∀ v, Q v =
      (S e v + a + 1) * (S f v + b) * (S x v + c + 1) :=
    ⟨fun v => (S e v + a + 1) * (S f v + b) * (S x v + c + 1), fun _ => rfl⟩
  -- the edge of a tile on the other side of `e`
  have far : ∀ y k k', alt C S e y = 1 → S e (C y false k') = a → k ≠ k' →
      S e (C y false k) + a + 1 = 0 := by
    intro y k k' hy hk' hk
    have g : S e (C y false k) + S e (C y false k') = 1 := by
      rw [← hy, Bool.eq_not_of_ne hk]
      cases k'
      · exact add_comm _ _
      · rfl
    linear_combination g - hk' + two_eq_zero
  have off : ∀ u ≠ e, ∀ k, Q (C u false k) = Q (C u true k) := by
    intro u hu k
    rw [hQ, hQ, ← h.eq_of_ne hu k]
    by_cases huf : u = f
    · rw [huf, ← h.eq_of_ne hfx k]
      have z : (S e (C f false k) + a + 1) * (S x (C f false k) + c + 1) = 0 := by
        by_cases hk : k = k₁
        · rw [hk, hf']
          linear_combination (S e (C f false k₁) + a + 1) * (c + 1) * two_eq_zero
        · rw [far f k k₁ h1 hf hk, zero_mul]
      linear_combination (S f (C f false k) - S f (C f true k)) * z
    by_cases hux : u = x
    · rw [hux, ← h.eq_of_ne hfx.symm k]
      have z : (S e (C x false k) + a + 1) * (S f (C x false k) + b) = 0 := by
        by_cases hk : k = k₀
        · rw [hk, hx', add_self, mul_zero]
        · rw [far x k k₀ h2 hx hk, zero_mul]
      linear_combination (S x (C x false k) - S x (C x true k)) * z
    rw [h.eq_of_ne huf k, h.eq_of_ne hux k]
  -- at the edges of `e` the number of jumps is even, and one edge has none
  have on : ∀ k, Q (C e false k) = Q (C e true k) := by
    have jump : ∀ k, Q (C e false k) + Q (C e true k) =
        (S f (C e false k) + b) * (S x (C e false k) + c + 1) := by
      intro k
      rw [hQ, hQ, ← h.eq_of_ne hef k, ← h.eq_of_ne hex k]
      have g := h.side e e k
      rw [ite_eq_left rfl] at g
      linear_combination (S f (C e false k) + b) * (S x (C e false k) + c + 1) *
        (g + (a + 1) * two_eq_zero)
    have sum : (Q (C e false false) + Q (C e true false)) +
        (Q (C e false true) + Q (C e true true)) = 0 := by
      rw [← hC.sum_jumps Q]
      symm
      refine Finset.sum_eq_single e (fun u _ hu => ?_)
        fun hn => (hn (Finset.mem_univ e)).elim
      rw [off u hu false, off u hu true, add_self, add_self, add_zero]
    rw [jump false, jump true] at sum
    have g : S f (C e false false) + S f (C e false true) = 1 := hfe
    have z : (S f (C e false false) + b) * (S x (C e false false) + c + 1) = 0 ∧
        (S f (C e false true) + b) * (S x (C e false true) + c + 1) = 0 := by
      rcases zero_or_one (S f (C e false false) + b) with p | p
      · rw [p, zero_mul, zero_add] at sum
        exact ⟨by rw [p, zero_mul], sum⟩
      · have p' : S f (C e false true) + b = 0 := by linear_combination g - p + b * two_eq_zero
        rw [p', zero_mul, add_zero] at sum
        exact ⟨sum, by rw [p', zero_mul]⟩
    intro k
    refine eq_of_add ((jump k).trans ?_)
    cases k
    · exact z.1
    · exact z.2
  have all := h.one Q (fun u k => by
    by_cases hu : u = e
    · rw [hu]; exact on k
    · exact off u hu k) v (C x false k₀)
  rw [hQ, hQ, hv, hv', hx', add_self b, mul_zero, zero_mul] at all
  refine eq_of_add ?_
  linear_combination all - (S f v + b) * (a + c + 2 * a * c) * two_eq_zero

/-! ### A tile through each region -/

omit [DecidableEq T] in
/-- No two notes cut the tiles: a set of tiles, not empty and not all, has a note in common with the
others that is none of two given ones. -/
def NoGap (C : T → Bool → Bool → V) : Prop :=
  ∀ Q : T → Prop, (∃ t, Q t) → (∃ t, ¬Q t) → ∀ g h : V,
    ∃ t t' m k m' k', C t m k = C t' m' k' ∧ Q t ∧ ¬Q t' ∧ C t m k ≠ g ∧ C t m k ≠ h

omit [DecidableEq T] in
/-- Where a corner of a tile goes. -/
theorem act_corner (M : T → Bool) (t : T) (m k : Bool) :
    act M C t (bif M t then k else m) (bif M t then m else k) = C t m k := by
  cases h : M t <;> simp [act, h]

omit [DecidableEq T] in
theorem NoGap.act (h : NoGap C) (M : T → Bool) : NoGap (Tiles.act M C) := by
  intro Q h1 h2 g g'
  obtain ⟨t, t', m, k, m', k', e, hQ, hQ', hg, hg'⟩ := h Q h1 h2 g g'
  refine ⟨t, t', bif M t then k else m, bif M t then m else k, bif M t' then k' else m',
    bif M t' then m' else k', ?_, hQ, hQ', ?_, ?_⟩
  · rw [act_corner, act_corner, e]
  · rwa [act_corner]
  · rwa [act_corner]

omit [DecidableEq T] in
/-- The other tile at a corner. -/
theorem IsBoard.exists_other (hB : IsBoard C) (t : T) (m k : Bool) :
    ∃ u i j, u ≠ t ∧ C u i j = C t m k := by
  obtain ⟨t₁, t₂, m₁, k₁, m₂, k₂, hne, e₁, e₂, -⟩ := hB.two (C t m k)
  by_cases h : t₁ = t
  · exact ⟨t₂, m₂, k₂, fun h' => hne (h.trans h'.symm), e₂⟩
  · exact ⟨t₁, m₁, k₁, h, e₁⟩

/-- `S t` is the same at both ends of the edges of another tile. -/
theorem Sides.eq_false (h : Sides C S) (hu : u ≠ t) (m k : Bool) :
    S t (C u m k) = S t (C u false k) := by
  cases m
  · rfl
  · exact (h.eq_of_ne hu k).symm

/-- If `f` alternates with `e`, the four corners of `e` lie in the four regions between them. -/
theorem Sides.exists_corner (h : Sides C S) (hne : e ≠ f) (hfe : alt C S f e = 1) (a b : ZMod 2) :
    ∃ m k, ∀ m' k', (S e (C e m' k') = a ∧ S f (C e m' k') = b) ↔ (m' = m ∧ k' = k) := by
  have shift : ∀ (p q : ZMod 2) (m : Bool),
      (p + (if m then 1 else 0) = q) ↔ m = decide (p ≠ q) := by decide
  have v1 : ∀ m k, S e (C e m k) = S e (C e false k) + (if m then 1 else 0) := by
    intro m k
    have g := h.side e e k
    rw [ite_eq_left rfl] at g
    cases m
    · simp
    · simp only [ite_true]
      linear_combination g - S e (C e false k) * two_eq_zero
  have v2 : ∀ m k, S f (C e m k) = S f (C e false false) + (if k then 1 else 0) := by
    intro m k
    rw [h.eq_false hne]
    have g : S f (C e false false) + S f (C e false true) = 1 := hfe
    cases k
    · simp
    · simp only [ite_true]
      linear_combination g - S f (C e false false) * two_eq_zero
  refine ⟨decide (S e (C e false (decide (S f (C e false false) ≠ b))) ≠ a),
    decide (S f (C e false false) ≠ b), fun m' k' => ?_⟩
  rw [v1 m' k', v2 m' k', shift, shift]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h2]
    exact ⟨h1, rfl⟩

/-- Two tiles that alternate and share no note: in each of the four regions between them a third
tile has an edge, and alternates with one of the two. -/
theorem Sides.exists_through (h : Sides C S) (hB : IsBoard C) (hgap : NoGap C) (hne : e ≠ f)
    (hef : alt C S e f = 1) (hfe : alt C S f e = 1)
    (hsh : ∀ m k m' k', C e m k ≠ C f m' k') (a b : ZMod 2) :
    ∃ x k, x ≠ e ∧ x ≠ f ∧ S e (C x false k) = a ∧ S f (C x false k) = b ∧
      (alt C S e x = 1 ∨ alt C S f x = 1) := by
  by_contra hc
  obtain ⟨m₀, k₀, he₀⟩ := h.exists_corner hne hfe a b
  obtain ⟨m₁, k₁, hf₀⟩ := h.exists_corner hne.symm hef b a
  obtain ⟨hea, heb⟩ := (he₀ m₀ k₀).mpr ⟨rfl, rfl⟩
  -- the tiles with an edge in the region
  let Q : T → Prop := fun t => t ≠ e ∧ t ≠ f ∧ ∃ k, S e (C t false k) = a ∧ S f (C t false k) = b
  have hQ : ∃ t, Q t := by
    obtain ⟨u, i, j, hu, e'⟩ := hB.exists_other e m₀ k₀
    have huf : u ≠ f := fun h' => hsh m₀ k₀ i j (by rw [← e', h'])
    refine ⟨u, hu, huf, j, ?_, ?_⟩
    · rw [← h.eq_false hu i j, e', hea]
    · rw [← h.eq_false huf i j, e', heb]
  obtain ⟨t, t', m, k, m', k', ev, ⟨hte, htf, j, ha, hb⟩, hQ', hg, hg'⟩ :=
    hgap Q hQ ⟨e, fun h' => h'.1 rfl⟩ (C e m₀ k₀) (C f m₁ k₁)
  -- a tile of `Q` has all its corners in the region
  have flat : ∀ y, t ≠ y → alt C S y t ≠ 1 → S y (C t m k) = S y (C t false j) := by
    intro y hy h1
    have h2 := eq_of_add ((zero_or_one _).resolve_right h1)
    rw [h.eq_false hy]
    cases k <;> cases j
    exacts [rfl, h2, h2.symm, rfl]
  have va : S e (C t' m' k') = a := by
    rw [← ev, flat e hte fun h1 => hc ⟨t, j, hte, htf, ha, hb, Or.inl h1⟩, ha]
  have vb : S f (C t' m' k') = b := by
    rw [← ev, flat f htf fun h1 => hc ⟨t, j, hte, htf, ha, hb, Or.inr h1⟩, hb]
  by_cases h1 : t' = e
  · rw [h1] at va vb ev
    obtain ⟨h2, h3⟩ := (he₀ m' k').mp ⟨va, vb⟩
    exact hg (by rw [ev, h2, h3])
  by_cases h2 : t' = f
  · rw [h2] at va vb ev
    obtain ⟨h3, h4⟩ := (hf₀ m' k').mp ⟨vb, va⟩
    exact hg' (by rw [ev, h3, h4])
  exact hQ' ⟨h1, h2, k', by rw [← h.eq_false h1 m' k', va], by rw [← h.eq_false h2 m' k', vb]⟩

/-! ### A pair turn as a chain of smaller turns -/

/-- One free tile is turned, or two tiles that share a note and alternate, neither of them free. -/
def PairTurn (C C' : T → Bool → Bool → V) : Prop :=
  Turn C C' ∨ ∃ S e f, Sides C S ∧ alt C S e e = 0 ∧ alt C S f f = 0 ∧ alt C S e f = 1 ∧
    (∃ m k m' k', C e m k = C f m' k') ∧ C' = act (both e f) C

omit [DecidableEq T] in
/-- One of the edges of a tile that alternates with `t` lies on a given side of `t`. -/
theorem exists_edge (h : alt C S t u = 1) (a : ZMod 2) : ∃ k, S t (C u false k) = a := by
  have key : ∀ p q a : ZMod 2, p + q = 1 → p = a ∨ q = a := by decide
  rcases key (S t (C u false false)) (S t (C u false true)) a h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- One of the ends of an edge of `t` lies on a given side of `t`. -/
theorem Sides.exists_end (h : Sides C S) (t : T) (k : Bool) (a : ZMod 2) :
    ∃ m, S t (C t m k) = a := by
  have key : ∀ p q a : ZMod 2, p + q = 1 → p = a ∨ q = a := by decide
  rcases key _ _ a ((h.side t t k).trans (ite_eq_left rfl)) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- **A pair turn is a chain of turns of free tiles and of pair turns of tiles that share a note**,
if no two notes cut the board. By induction on the number of notes in a region between the two
tiles. -/
theorem Sides.pairTurns [Fintype T] [Fintype V] (hB : IsBoard C) (hgap : NoGap C) (h : Sides C S)
    (he : alt C S e e = 0) (hf : alt C S f f = 0) (hef : alt C S e f = 1) :
    Relation.ReflTransGen PairTurn C (act (both e f) C) := by
  suffices key : ∀ (n : ℕ) {C : T → Bool → Bool → V} {S : T → V → ZMod 2} {e f : T} (a b : ZMod 2),
      IsBoard C → NoGap C → Sides C S → alt C S e e = 0 → alt C S f f = 0 → alt C S e f = 1 →
      (Finset.univ.filter fun v => S e v = a ∧ S f v = b).card = n →
      Relation.ReflTransGen PairTurn C (act (both e f) C) from
    key _ 0 0 hB hgap h he hf hef rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C S e f a b hB hgap h he hf hef hn
  have hP := hB.paired
  have hfe : alt C S f e = 1 := (h.alt_comm hP _ _).trans hef
  have hne : e ≠ f := by rintro rfl; rw [he] at hef; exact zero_ne_one hef
  by_cases hsh : ∃ m k m' k', C e m k = C f m' k'
  · exact .single (.inr ⟨S, e, f, h, he, hf, hef, hsh, rfl⟩)
  push Not at hsh
  -- a third tile `x` in the region, that alternates with `e`
  have go : ∀ (e f x : T) (a b : ZMod 2) (k₀ : Bool), e ≠ f →
      alt C S e e = 0 → alt C S f f = 0 → alt C S e f = 1 →
      (Finset.univ.filter fun v => S e v = a ∧ S f v = b).card = n → x ≠ e → x ≠ f →
      S e (C x false k₀) = a → S f (C x false k₀) = b → alt C S e x = 1 →
      Relation.ReflTransGen PairTurn C (act (both e f) C) := by
    intro e f x a b k₀ hne he hf hef hn hxe hxf hx hx' hex
    rcases zero_or_one (alt C S x x) with hxx | hxx
    swap
    · exact Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ (h.round hP he hf hef hxx hex)
    have hfe : alt C S f e = 1 := (h.alt_comm hP _ _).trans hef
    have hxe' : alt C S x e = 1 := (h.alt_comm hP _ _).trans hex
    obtain ⟨k₁, hk₁⟩ := exists_edge hef a
    obtain ⟨c, hc⟩ : ∃ c, S x (C f false k₁) = c + 1 :=
      ⟨S x (C f false k₁) + 1, by linear_combination -two_eq_zero⟩
    have reg : ∀ v, S e v = a → S x v = c → S f v = b := fun v hv hv' =>
      h.region hP hne hxe.symm hxf.symm hef hex hx hx' hk₁ hc hv hv'
    -- both ends of the edge of `x` are in the region, one on each side of `x`
    have ends : ∀ m, S e (C x m k₀) = a ∧ S f (C x m k₀) = b := fun m =>
      ⟨by rw [h.eq_false hxe, hx], by rw [h.eq_false hxf, hx']⟩
    -- first turn `e` and `x`
    have r1 : Relation.ReflTransGen PairTurn C (act (both e x) C) := by
      refine ih _ ?_ a c hB hgap h he hxx hex rfl
      rw [← hn]
      obtain ⟨m, hm⟩ := h.exists_end x k₀ (c + 1)
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv => ?_).mpr
        ⟨C x m k₀, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.1, reg v hv.1 hv.2⟩
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ends m
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨-, h2⟩
        rw [hm] at h2
        exact one_ne_zero (left_eq_add.mp h2.symm)
    -- then `x` and `f`
    have h' := h.pair he hxx hex hxe'
    have hx0 := h.alt_pair_self hP hxe.symm hxx
    have hf0 := h.alt_pair_self hP hxe.symm hf
    have hxf' : alt (act (both e x) C) (pairS C S e x) x f = 1 :=
      (alt_pair_right hxe.symm hne.symm hxf.symm).trans hef
    have s1 : ∀ v, pairS C S e x x v = S e v := fun v => by
      simp only [pairS, ite_eq_right hxe, ite_true]
    have s2 : ∀ v, pairS C S e x f v = S f v + alt C S f x * S e v + S x v := fun v => by
      simp only [pairS, ite_eq_right hne.symm, ite_eq_right hxf.symm, hfe, one_mul]
    have r2 : Relation.ReflTransGen PairTurn (act (both e x) C)
        (act (both x f) (act (both e x) C)) := by
      refine ih _ ?_ a (b + alt C S f x * a + (c + 1)) (hB.act _) (hgap.act _) h' hx0
        hf0 hxf' rfl
      rw [← hn]
      obtain ⟨m, hm⟩ := h.exists_end x k₀ c
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv => ?_).mpr
        ⟨C x m k₀, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1, s2] at hv ⊢
        obtain ⟨hv1, hv2⟩ := hv
        refine ⟨hv1, ?_⟩
        rw [hv1] at hv2
        rcases zero_or_one (S x v + c) with h3 | h3
        · exact reg v hv1 (eq_of_add h3)
        · linear_combination hv2 - h3 + c * two_eq_zero
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ends m
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1, s2]
        rintro ⟨-, h2⟩
        rw [(ends m).1, (ends m).2, hm] at h2
        exact one_ne_zero (left_eq_add.mp (add_left_cancel h2))
    have e1 : act (both x f) (act (both e x) C) = act (both e f) C := by
      rw [act_act]
      congr 1
      funext t
      change ((decide (t = x) ^^ decide (t = f)) ^^ (decide (t = e) ^^ decide (t = x))) =
        (decide (t = e) ^^ decide (t = f))
      cases decide (t = x) <;> cases decide (t = e) <;> cases decide (t = f) <;> rfl
    rw [e1] at r2
    exact r1.trans r2
  obtain ⟨x, k₀, hxe, hxf, hx, hx', h1 | h1⟩ := h.exists_through hB hgap hne hef hfe hsh a b
  · exact go e f x a b k₀ hne he hf hef hn hxe hxf hx hx' h1
  · rw [both_comm e f]
    exact go f e x b a k₀ hne.symm hf he hfe
      ((congrArg Finset.card (Finset.filter_congr fun v _ => and_comm)).trans hn) hxf hxe hx' hx h1

end Backbite.Tiles
