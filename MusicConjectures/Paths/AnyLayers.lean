module

public import KnownResultsPaperLib.Combinatorics.Graph.DeanSix
public import MusicConjectures.Paths.LayerStages
public import MusicConjectures.Paths.SixLayers

/-!
# Six neighbours, layers of any size

**`isHamiltonDecomposableInto_of_layers`**: `a`, `b`, `c` generate a finite commutative group. `b`
and `c` alone reach a subgroup of 17 elements or more, whose classes are `x ≥ 3` layers, and `a`
leads from each layer to the next. No step needs to go all round. Alone, the steps `a` make some
number of tours. If it is odd and at most `x`, or below `x` and nothing is in the way, the graph of
the six neighbours splits into three Hamilton cycles. What can be in the way is a homomorphism from
the subgroup to `ZMod 2` that sends `b` and `c` to 1 and `x a` to 0.
**`isHamiltonDecomposableInto_clock`** is the case of a note clock.

Layers joined by exchanges between two tours of a layer and the third step are the construction of
M. Dean, *On Hamilton cycle decomposition of 6-regular circulant graphs*, Graphs Combin. 22 (2006)
331–340, Lemmas 3.1 and 3.2 pp. 336–340. There one step goes all round and the exchanges follow a
path found in the layer. Here any two tours of a layer serve (`isHamiltonDecomposableInto_two`, the
theorem of J.-C. Bermond, O. Favaron and M. Maheo), and the choice of the exchanges is our own:

* `exists_ready`: the first exchanges merge the tours of `a` into one. Each needs a gap of its own,
  so there must be enough layers. If their number is even, one exchange more must be made that
  changes nothing, so that an even number of gaps is left for each of the two tours.
* `Ready.isHamiltonDecomposableInto` (`LayerStages.lean`): the other gaps are filled two at a time.

These are cases of Alspach's conjecture (B. Alspach, Research problem 59, Discrete Math. 50 (1984),
p. 115), some of them not covered by the refereed theorems compared in
`notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`. The preprint of Q. Peng and P.
Wu, *Hamilton decompositions of six-regular abelian Cayley graphs* (December 2026), Theorem 1,
claims every case with six neighbours. It is not refereed and we know of no confirmation. Nothing
here uses it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} {m : ℕ} {C : Bool → SimpleGraph T} {s : T} {c : T → T} {δ : T → Bool}
  {B : Finset T} {W : Option (T × T)}

/-! ### Labels and directions -/

theorem const_of_adj {X : Type*} {D : SimpleGraph T} (hD : D.Connected) {f : T → X}
    (h : ∀ p q, D.Adj p q → f p = f q) (u v : T) : f u = f v := by
  obtain ⟨w⟩ := hD.preconnected u v
  induction w with
  | nil => rfl
  | cons h' _ ih => exact (h _ _ h').trans ih

theorem exists_cross {D : SimpleGraph T} (hD : D.Connected) (h : ¬ ∀ t t', c t = c t') :
    ∃ p q, D.Adj p q ∧ c p ≠ c q := by
  by_contra h'
  push Not at h'
  exact h (const_of_adj hD h')

/-- Every edge joins two places passed in opposite directions. -/
def Alternates (D : SimpleGraph T) (δ : T → Bool) : Prop := ∀ p q, D.Adj p q → δ p ≠ δ q

theorem Alternates.unique {D : SimpleGraph T} (hD : D.Connected) {α β : T → Bool}
    (h1 : Alternates D α) (h2 : Alternates D β) (u v : T) : (α u ^^ β u) = (α v ^^ β v) :=
  const_of_adj hD (f := fun t => α t ^^ β t) (fun p q h => by
    have := h1 p q h
    have := h2 p q h
    revert this ‹α p ≠ α q›
    cases α p <;> cases α q <;> cases β p <;> cases β q <;> simp) u v

variable [Fintype T] [DecidableEq T]

/-- The number of steep tours. -/
def count (c : T → T) : ℕ := (Finset.univ.image c).card

theorem count_le_one : count c ≤ 1 ↔ ∀ t t', c t = c t' := by
  simp [count, Finset.card_le_one]

theorem count_glue {p q : T} (h : c p ≠ c q) : count (glue c p q) + 1 = count c := by
  have : Finset.univ.image (glue c p q) = (Finset.univ.image c).erase (c q) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, glue]
    constructor
    · rintro ⟨t, rfl⟩
      split_ifs with h1
      exacts [⟨h, p, rfl⟩, ⟨h1, t, rfl⟩]
    · rintro ⟨h1, t, rfl⟩
      exact ⟨t, by simp [h1]⟩
  rw [count, count, this, Finset.card_erase_of_mem (by simp)]
  have : 0 < (Finset.univ.image c).card := Finset.card_pos.2 ⟨c q, by simp⟩
  omega

variable [AddCommGroup T]

/-- The first cycle merges tours in the lowest gaps. -/
theorem Stage.merges (hC : (C false).Connected) {k l : ℕ} (hl : l ≤ m) (j : ℕ)
    (H : Stage C m B W s k l c δ) (h1 : j < count c) (h2 : k + j ≤ l) :
    ∃ c' δ', Stage C m B W s (k + j) l c' δ' ∧ count c' + j = count c := by
  induction j with
  | zero => exact ⟨c, δ, H, rfl⟩
  | succ j ih =>
    obtain ⟨c', δ', H', h3⟩ := ih (by omega) (by omega)
    obtain ⟨p, q, hpq, hc⟩ := exists_cross (c := c') hC fun h => by
      have := count_le_one.2 h; omega
    exact ⟨_, _, H'.merge (by omega) hl false hpq hc, by have := count_glue hc; omega⟩

omit [Fintype T] [DecidableEq T] in
theorem Stage.dir {k l : ℕ} (H : Stage C m B W s k l c δ) (t : T) : δ (t + s) = δ t :=
  let ⟨_, _, _, L, _, _⟩ := H; L.dir t

omit [AddCommGroup T] in
theorem two_labels (h : count c = 2) {p q : T} (hpq : c p ≠ c q) (t : T) :
    c t = c p ∨ c t = c q := by
  by_contra h'
  push Not at h'
  have : ({c t, c p, c q} : Finset T) ⊆ Finset.univ.image c := by
    intro y; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> simp
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨_, _, _, h'.1, h'.2, hpq, rfl⟩] at this
  unfold count at h
  omega

omit [AddCommGroup T] in
/-- With two tours, all labels are told by whether they are that of `q`. -/
theorem turned_two (h : count c = 2) {p q : T} (hpq : c p ≠ c q) (p' q' t : T) :
    turned c δ p' q' t = if decide (c t = c q) = decide (c q' = c q) then
      δ t ^^ !(δ p' ^^ δ q') else δ t := by
  have h1 := two_labels h hpq t
  have h2 := two_labels h hpq q'
  have : c t = c q' ↔ decide (c t = c q) = decide (c q' = c q) := by grind
  simp only [turned, this]

/-- Two edges that ask for the same turn. -/
theorem turn_table (xu xv xp xq du dv dp dq dp' dq' : Bool) (hx : xp ≠ xq)
    (hf : (dp = dq) ↔ (dp' = dq'))
    (h : (if xu = xq then du ^^ !(dp' ^^ dq') else du) ≠
      if xv = xq then dv ^^ !(dp' ^^ dq') else dv) :
    (if xu = true then du ^^ !(dp ^^ dq) else du) ≠
      if xv = true then dv ^^ !(dp ^^ dq) else dv := by
  revert xu xv xp xq du dv dp dq dp' dq'
  decide +kernel

omit [AddCommGroup T] in
theorem glue_two (h : count c = 2) {p q : T} (hpq : c p ≠ c q) (t t' : T) :
    glue c p q t = glue c p q t' :=
  count_le_one.1 (by have := count_glue hpq; omega) t t'

/-- What stands in the way: the directions could be opposite along every edge of both cycles. -/
def Blocked (C : Bool → SimpleGraph T) (s : T) : Prop :=
  ∃ δ : T → Bool, (∀ t, δ (t + s) = δ t) ∧ ∀ r, Alternates (C r) δ

/-- One exchange that merges and one that is neutral. -/
theorem Stage.last {k l : ℕ} (H : Stage C m ∅ none s k l c δ) (h2 : count c = 2) (hkl : k + 1 < l)
    (hl : l ≤ m) {r r' : Bool} {p q : T} (hC : (C r).Adj p q) (hpq : c p ≠ c q)
    (hn : ¬ Alternates (C r') (turned c δ p q)) :
    Ready C m ∅ none s (bif r' then (bif r then k else k + 1) else (bif r then k else k + 1) + 1)
      (bif r' then (bif r then l - 1 else l) - 1 else (bif r then l - 1 else l)) := by
  unfold Alternates at hn
  push Not at hn
  obtain ⟨u, v, h, hd⟩ := hn
  exact (H.merge (by omega) hl r hC hpq).neutral (by cases r <;> simp <;> omega)
    (by cases r <;> simp <;> omega) r' h hd (glue_two h2 hpq)

/-- **An even number of tours, an odd number of gaps.** -/
theorem ready_even_odd (hC : ∀ r, (C r).Connected) (hB : ¬ Blocked C s) {k : ℕ}
    (H : Stage C m ∅ none s k m c δ) (h2 : count c = 2) (hk : k + 1 < m) :
    Ready C m ∅ none s (k + 1) (m - 1) := by
  have h2' : ¬ ∀ t t', c t = c t' := fun h => by have := count_le_one.2 h; omega
  obtain ⟨p, q, hpq, hc⟩ := exists_cross (hC false) h2'
  obtain ⟨p', q', hpq', hc'⟩ := exists_cross (hC true) h2'
  by_cases h : Alternates (C true) (turned c δ p q)
  · by_cases h' : Alternates (C false) (turned c δ p' q')
    · refine absurd ⟨turned c δ p q, (H.merge (by omega) le_rfl false hpq hc).dir, ?_⟩ hB
      rintro (_ | _)
      · intro u v huv
        have a := h p' q' hpq'
        have b := h' u v huv
        have ne : decide (c p' = c q) ≠ decide (c q' = c q) := fun k => hc' (by
          have := two_labels h2 hc p'
          have := two_labels h2 hc q'
          grind)
        rw [turned_two h2 hc, turned_two h2 hc p' q'] at b
        rw [turned_two h2 hc, turned_two h2 hc] at a ⊢
        simp only [decide_true] at a ⊢
        refine turn_table _ _ _ _ _ _ _ _ _ _ ne ?_ b
        revert a ne
        generalize decide (c p' = c q) = x, decide (c q' = c q) = y, δ p = z, δ q = w,
          δ p' = z', δ q' = w'
        revert x y z w z' w'
        decide
      · exact h
    · exact H.last (r := true) (r' := false) h2 hk le_rfl hpq' hc' h'
  · exact H.last (r := false) (r' := true) h2 hk le_rfl hpq hc h

/-- **An even number of tours, an even number of gaps**: both exchanges with the same cycle, unless
the two cycles ask for directions that differ on one of the two tours. -/
theorem ready_even_even (hC : ∀ r, (C r).Connected) (hB : ¬ Blocked C s) {k : ℕ}
    (H : Stage C m ∅ none s k m c δ) (h2 : count c = 2) (hk : k + 1 < m) :
    Ready C m ∅ none s (k + 2) m ∨ Ready C m ∅ none s k (m - 2) ∨ ((∃ u v, δ u ≠ δ v) ∧
      ∃ α β, Alternates (C false) α ∧ Alternates (C true) β ∧
        ∀ u v, (α u ^^ β u) = (α v ^^ β v) ↔ c u = c v) := by
  have h2' : ¬ ∀ t t', c t = c t' := fun h => by have := count_le_one.2 h; omega
  obtain ⟨p, q, hpq, hc⟩ := exists_cross (hC false) h2'
  obtain ⟨p', q', hpq', hc'⟩ := exists_cross (hC true) h2'
  by_cases h : Alternates (C false) (turned c δ p q)
  swap
  · exact Or.inl (H.last (r := false) (r' := false) h2 hk le_rfl hpq hc h)
  by_cases h' : Alternates (C true) (turned c δ p' q')
  swap
  · exact Or.inr (Or.inl (H.last (r := true) (r' := true) h2 hk le_rfl hpq' hc' h'))
  have e := two_labels h2 hc
  by_cases hf : (δ p = δ q) ↔ (δ p' = δ q')
  · refine absurd ⟨turned c δ p q, (H.merge (by omega) le_rfl false hpq hc).dir, ?_⟩ hB
    rintro (_ | _)
    · exact h
    · intro u v huv
      have b := h' u v huv
      have ne : decide (c p' = c q) ≠ decide (c q' = c q) := fun k => hc' (by
        have := e p'
        have := e q'
        grind)
      rw [turned_two h2 hc, turned_two h2 hc p' q'] at b
      rw [turned_two h2 hc, turned_two h2 hc]
      simp only [decide_true]
      exact turn_table _ _ _ _ _ _ _ _ _ _ ne hf b
  · refine Or.inr (Or.inr ⟨?_, _, _, h, h', fun u v => ?_⟩)
    · by_contra k
      push Not at k
      exact hf ⟨fun _ => k _ _, fun _ => k _ _⟩
    · have lab : c u = c v ↔ decide (c u = c q) = decide (c v = c q) := by
        have := e u
        have := e v
        grind
      rw [turned_two h2 hc, turned_two h2 hc p' q', turned_two h2 hc _ _ v,
        turned_two h2 hc p' q' v, lab]
      simp only [decide_true]
      revert hf
      generalize decide (c u = c q) = x, decide (c v = c q) = y, decide (c q' = c q) = o,
        δ p = z, δ q = w, δ p' = z', δ q' = w', δ u = a, δ v = b
      revert x y o z w z' w' a b
      decide +kernel

/-- **All first exchanges.** `n` steep tours at the start: for `n` odd, `n - 1` gaps are enough; for
`n` even it takes `n` gaps, and nothing in the way. -/
theorem exists_ready (hC : ∀ r, (C r).Connected) (h1 : ∀ t, c (t + s) = c t)
    (h2 : ∀ t t', c t = c t' → ∃ k : ℕ, t' = t + k • s) (hm : 2 ≤ m) (hn : 2 ≤ count c)
    (h : (count c % 2 = 1 ∧ count c ≤ m + 1) ∨ (count c ≤ m ∧ ¬ Blocked C s)) :
    ∃ k l, Ready C m ∅ none s k l ∧ k ≤ m ∧ l ≤ m ∧ (m - k) % 2 = 0 ∧ l % 2 = 0 := by
  have H : Stage C m ∅ none s 0 m c fun _ => false := Stage.start h1 h2
  rcases Nat.mod_two_eq_zero_or_one (count c) with ho | ho
  · obtain ⟨h3, hB⟩ := h.resolve_left (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · rcases Nat.lt_or_ge 2 (count c) with h4 | h4
      · -- three tours left, and two different ways to go on
        obtain ⟨c₀, δ₀, H₀, e₀⟩ := H.merges (hC false) le_rfl (count c - 3) (by omega) (by omega)
        rw [Nat.zero_add] at H₀
        obtain ⟨p, q, hpq, hc⟩ := exists_cross (c := c₀) (hC false) fun h => by
          have := count_le_one.2 h; omega
        have H₁ := H₀.merge (by omega) le_rfl false hpq hc
        simp only [Bool.cond_false] at H₁
        have e₁ := count_glue hc
        have done : ∀ k, k + 2 = count c → ∀ {c' δ'}, Stage C m ∅ none s k m c' δ' → count c' = 2 →
            (∃ k l, Ready C m ∅ none s k l ∧ k ≤ m ∧ l ≤ m ∧ (m - k) % 2 = 0 ∧ l % 2 = 0) ∨
              ∃ α β, Alternates (C false) α ∧ Alternates (C true) β ∧
                ∀ u v, (α u ^^ β u) = (α v ^^ β v) ↔ c' u = c' v := by
          intro k hk c' δ' H' e'
          rcases ready_even_even hC hB H' e' (by omega) with R | R | R
          · exact Or.inl ⟨_, _, R, by omega, by omega, by omega, by omega⟩
          · exact Or.inl ⟨_, _, R, by omega, by omega, by omega, by omega⟩
          · exact Or.inr R.2
        rcases done _ (by omega) H₁ (by omega) with R | ⟨α, β, a1, a2, a3⟩
        · exact R
        obtain ⟨p', q', hpq', hc'⟩ := exists_cross (c := glue c₀ p q) (hC false) fun h => by
          have := count_le_one.2 h; omega
        have hc₀ : c₀ p' ≠ c₀ q' := fun h => hc' (by simp only [glue, h])
        have H₂ := H₀.merge (by omega) le_rfl false hpq' hc₀
        simp only [Bool.cond_false] at H₂
        have e₂ := count_glue hc₀
        rcases done _ (by omega) H₂ (by omega) with R | ⟨α', β', b1, b2, b3⟩
        · exact R
        refine absurd ((a3 p' q').1 ?_) hc'
        have g1 := (b3 p' q').2 (by simp [glue])
        have g2 := a1.unique (hC _) b1 p' q'
        have g3 := a2.unique (hC _) b2 p' q'
        clear a3 b3 done hB
        revert g1 g2 g3
        cases α p' <;> cases α q' <;> cases α' p' <;> cases α' q' <;> cases β p' <;> cases β q' <;>
          cases β' p' <;> cases β' q' <;> simp
      · rcases ready_even_even hC hB H (by omega) (by omega) with R | R | ⟨⟨u, v, h⟩, -⟩
        · exact ⟨_, _, R, by omega, by omega, by omega, by omega⟩
        · exact ⟨_, _, R, by omega, by omega, by omega, by omega⟩
        · exact absurd rfl h
    · obtain ⟨c₀, δ₀, H₀, e₀⟩ := H.merges (hC false) le_rfl (count c - 2) (by omega) (by omega)
      rw [Nat.zero_add] at H₀
      exact ⟨_, _, ready_even_odd hC hB H₀ (by omega) (by omega), by omega, by omega, by omega,
        by omega⟩
  · have h3 : count c ≤ m + 1 := by
      rcases h with h | h
      exacts [h.2, h.1.trans (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · obtain ⟨c₀, δ₀, H₀, e₀⟩ := H.merges (hC false) le_rfl (count c - 1) (by omega) (by omega)
      rw [Nat.zero_add] at H₀
      exact ⟨_, _, H₀.ready (count_le_one.1 (by omega)), by omega, by omega, by omega, by omega⟩
    · obtain ⟨c₀, δ₀, H₀, e₀⟩ := H.merges (hC false) le_rfl (count c - 2) (by omega) (by omega)
      rw [Nat.zero_add] at H₀
      obtain ⟨p, q, hpq, hc⟩ := exists_cross (c := c₀) (hC true) fun h => by
        have := count_le_one.2 h; omega
      have e₁ := count_glue hc
      exact ⟨_, _, (H₀.merge (by omega) le_rfl true hpq hc).ready (count_le_one.1 (by omega)),
        by simp; omega, by simp, by simp; omega, by simp; omega⟩

/-! ### Groups -/

section group

variable {A : Type u} [AddCommGroup A]

/-- Directions that are opposite along every edge come from a homomorphism to `ZMod 2`. -/
theorem exists_hom {p q s : A} (hpq : AddSubgroup.closure {p, q} = ⊤) {δ : A → Bool}
    (hs : ∀ t, δ (t + s) = δ t) (hp : ∀ t, δ (t + p) ≠ δ t) (hq : ∀ t, δ (t + q) ≠ δ t) :
    ∃ φ : A →+ ZMod 2, φ p = 1 ∧ φ q = 1 ∧ φ s = 0 := by
  have key : ∀ t u, (δ (u + t) ^^ δ u) = (δ t ^^ δ 0) := by
    intro t
    have ht : t ∈ AddSubgroup.closure {p, q} := hpq ▸ AddSubgroup.mem_top t
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      intro u
      have h : ∀ u, δ (u + t) ≠ δ u := by
        rcases ht with rfl | rfl
        exacts [hp, hq]
      have h1 := h u
      have h2 := h 0
      rw [zero_add] at h2
      revert h1 h2
      cases δ (u + t) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> simp
    | zero => intro u; simp
    | add t t' _ _ h1 h2 =>
      intro u
      have g1 := h1 u
      have g2 := h2 (u + t)
      have g3 := h2 t
      rw [← add_assoc]
      revert g1 g2 g3
      cases δ (u + t + t') <;> cases δ u <;> cases δ t <;> cases δ 0 <;> cases δ t' <;>
        cases δ (u + t) <;> cases δ (t + t') <;> simp
    | neg t _ h1 =>
      intro u
      have g1 := h1 (u + -t)
      have g2 := h1 (-t)
      rw [neg_add_cancel_right] at g1
      rw [neg_add_cancel] at g2
      revert g1 g2
      cases δ (u + -t) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> cases δ (-t) <;> simp
  refine ⟨AddMonoidHom.mk' (fun t => if (δ t ^^ δ 0) then 1 else 0) fun t u => ?_, ?_, ?_, ?_⟩
  · have := key u t
    revert this
    cases δ (t + u) <;> cases δ u <;> cases δ t <;> cases δ 0 <;> simp <;> decide
  · have := hp 0
    rw [zero_add] at this
    revert this
    simp only [AddMonoidHom.mk'_apply]
    cases δ p <;> cases δ 0 <;> simp
  · have := hq 0
    rw [zero_add] at this
    revert this
    simp only [AddMonoidHom.mk'_apply]
    cases δ q <;> cases δ 0 <;> simp
  · have := hs 0
    rw [zero_add] at this
    simp [this]

theorem exists_nsmul_neg [Finite A] (t s : A) : ∃ k : ℕ, t = t + s + k • s := by
  obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 (mem_multiples_iff_mem_zmultiples.2
    ((AddSubgroup.zmultiples s).neg_mem (AddSubgroup.mem_zmultiples s)))
  exact ⟨k, by rw [hk]; abel⟩

/-- Labels for the steep tours at the start: the classes of the multiples of `s`. -/
theorem exists_labels [Fintype A] [DecidableEq A] (s : A) :
    ∃ c : A → A, count c = (AddSubgroup.zmultiples s).index ∧
      ∀ t t', c t = c t' ↔ ∃ k : ℕ, t' = t + k • s := by
  let c : A → A := fun t => (QuotientAddGroup.mk t : A ⧸ AddSubgroup.zmultiples s).out
  refine ⟨c, ?_, fun t t' => ?_⟩
  · have : Finset.univ.image c = Finset.univ.image
        (Quotient.out : A ⧸ AddSubgroup.zmultiples s → A) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, c]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
        exact ⟨t, rfl⟩
    rw [count, this, Finset.card_image_of_injective _ Quotient.out_injective, Finset.card_univ,
      AddSubgroup.index, ← Nat.card_eq_fintype_card]
    rfl
  · have h : c t = c t' ↔ (QuotientAddGroup.mk t : A ⧸ AddSubgroup.zmultiples s) =
        QuotientAddGroup.mk t' := Quotient.out_injective.eq_iff
    rw [h, QuotientAddGroup.eq, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; abel⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by abel⟩

open ColourSwitch in
/-- Two Hamilton cycles on a layer that share out its edges. -/
theorem exists_two_cycles [Finite A] {p q : A} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) : ∃ C : Bool → SimpleGraph A,
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {p, q}) (C r)) ∧
        Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {p, q} := by
  obtain ⟨D, hD⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1
    (isHamiltonDecomposableInto_two st hpq)
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hD
  refine ⟨fun r => D (bif r then 1 else 0), fun r => h1 _, h2 (by decide), ?_⟩
  rw [← h3]
  ext v w
  simp [Fin.exists_fin_two]

open ColourSwitch in
theorem exists_hom_of_blocked [Finite A] {p q s : A} {C : Bool → SimpleGraph A} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) (hsup : C false ⊔ C true = circulantGraph {p, q})
    (h : Blocked C s) : ∃ φ : A →+ ZMod 2, φ p = 1 ∧ φ q = 1 ∧ φ s = 0 := by
  obtain ⟨δ, d1, d2⟩ := h
  have alt' : ∀ t u, (circulantGraph {p, q}).Adj t u → δ u ≠ δ t := fun t u htu => by
    rw [← hsup, sup_adj] at htu
    rcases htu with k | k
    exacts [(d2 _ _ _ k).symm, (d2 _ _ _ k).symm]
  exact exists_hom hpq d1 (fun t => alt' _ _ (by simp [circulantGraph_adj, st.left_ne]))
    (fun t => alt' _ _ (by simp [circulantGraph_adj, st.symm.left_ne]))

open ColourSwitch in
/-- **Layers of any size.** `x ≥ 3` layers of 17 places or more, each with the steps `p` and `q`,
that lead back to the first layer moved by `s`. The steep steps alone make as many tours as `s` has
classes. If they are an odd number, `x` at most, or any number below `x` and no homomorphism to
`ZMod 2` sends `p` and `q` to 1 and `s` to 0, there are three Hamilton cycles. -/
theorem layered_any [Finite A] {p q s : A} (st : Steps p q)
    (hpq : AddSubgroup.closure {p, q} = ⊤) {x : ℕ} (hx : 3 ≤ x) (hA : 17 ≤ Nat.card A)
    (hn : 2 ≤ (AddSubgroup.zmultiples s).index)
    (h : (Odd (AddSubgroup.zmultiples s).index ∧ (AddSubgroup.zmultiples s).index ≤ x) ∨
      ((AddSubgroup.zmultiples s).index < x ∧
        ¬ ∃ φ : A →+ ZMod 2, φ p = 1 ∧ φ q = 1 ∧ φ s = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {p, q}) x ⊔ steep (Equiv.addRight s) x) 3 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨C, hC, hd, hsup⟩ := exists_two_cycles st hpq
  obtain ⟨c, hcount, hc⟩ := exists_labels s
  have way : (count c % 2 = 1 ∧ count c ≤ m + 1) ∨ (count c ≤ m ∧ ¬ Blocked C s) := by
    rw [hcount]
    rcases h with h | ⟨h, hφ⟩
    · exact Or.inl ⟨Nat.odd_iff.1 h.1, h.2⟩
    exact Or.inr ⟨by omega, fun h => hφ (exists_hom_of_blocked st hpq hsup h)⟩
  obtain ⟨k, l, R, k1, l1, k2, l2⟩ := exists_ready (s := s) (fun r => (hC r).connected)
    (fun t => (hc _ _).2 (exists_nsmul_neg t s)) (fun t t' => (hc t t').1)
    (show 2 ≤ m by omega) (by omega) way
  rw [← hsup]
  exact R.isHamiltonDecomposableInto hC hd (by rwa [← Nat.card_eq_fintype_card]) (by omega) k1 l1
    k2 l2

open ColourSwitch in
/-- The classes of the subgroup `H` are layers, and `a` leads from each to the next. -/
theorem exists_iso_of_subgroup [Finite A] {a b c : A} {H : AddSubgroup A}
    (hH : AddSubgroup.closure {b, c} = H) (hg : AddSubgroup.closure {a, b, c} = ⊤)
    (hx : 2 ≤ H.index) (b' c' s : H) (hb : (b' : A) = b) (hc : (c' : A) = c)
    (hs : (s : A) = H.index • a) (b0 : b ≠ 0) (c0 : c ≠ 0) :
    Nonempty ((flat (circulantGraph {b', c'}) H.index ⊔ steep (Equiv.addRight s) H.index) ≃g
      circulantGraph {a, b, c}) := by
  obtain ⟨x, hxx⟩ : ∃ x, x = H.index := ⟨_, rfl⟩
  rw [← hxx] at hx hs ⊢
  have x0 : 0 < x := by omega
  let f : Fin x × H → A := fun v => v.1.val • a + v.2
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).2 ⟨fun y => ?_, ?_⟩
    · have hy : y ∈ AddSubgroup.zmultiples a ⊔ H := by
        rw [← hH, AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union,
          Set.singleton_union, hg]
        exact AddSubgroup.mem_top y
      obtain ⟨_, ⟨k, rfl⟩, h, hh, rfl⟩ := AddSubgroup.mem_sup.1 hy
      have h1 := Int.emod_nonneg k (show (x : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < x by omega)
      refine ⟨(⟨(k % x).toNat, by omega⟩, (k / x) • s + ⟨h, hh⟩), ?_⟩
      have h3 : k • a = (k % x).toNat • a + (k / x) • (x • a) := by
        rw [← natCast_zsmul a (k % x).toNat, Int.toNat_of_nonneg h1, ← natCast_zsmul a x, smul_smul,
          ← add_smul, mul_comm, Int.emod_add_mul_ediv]
      simp only [f, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hs]
      rw [← add_assoc, ← h3]
    · rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, hxx, H.index_mul_card]
  have a0 : a ≠ 0 := by
    rintro rfl
    have : (AddSubgroup.closure {0, b, c} : AddSubgroup A) = H := by
      rw [AddSubgroup.closure_insert_zero, hH]
    rw [hg] at this
    rw [← this, AddSubgroup.index_top] at hxx
    omega
  have up' : ∀ {v w}, Up (x := x) (Equiv.addRight s) v w → f w = f v + a := by
    rintro ⟨i, t⟩ ⟨j, u⟩ (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2
      simp only [f, ← h1, ← h2, add_nsmul, one_nsmul]; abel
    · simp only [Equiv.coe_addRight] at h1 h2 h3
      rw [← h1, add_nsmul, one_nsmul] at hs
      simp only [f, h2, h3, AddSubgroup.coe_add, hs, zero_nsmul]; abel
  have move : ∀ (v : Fin x × H) (m : H), f (v.1, v.2 + m) = f v + m := fun v m => by
    simp only [f, AddSubgroup.coe_add]; abel
  have s0 : (0 : H) ∉ ({b', c'} : Set H) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => b0 (by rw [← hb, ← h]; rfl), fun h => c0 (by rw [← hc, ← h]; rfl)⟩
  have s1 : (0 : A) ∉ ({a, b, c} : Set A) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨a0.symm, b0.symm, c0.symm⟩
  have fwd : ∀ v w, f w - f v ∈ ({a, b, c} : Set A) →
      (flat (circulantGraph {b', c'}) x ⊔ steep (Equiv.addRight s) x).Adj v w := by
    intro v w hm
    have fl : ∀ m ∈ ({b', c'} : Set H), f w - f v = m →
        (flat (circulantGraph {b', c'}) x ⊔ steep (Equiv.addRight s) x).Adj v w := by
      intro m hm e
      have : w = (v.1, v.2 + m) := hf.1 (by rw [move, ← e]; abel)
      rw [this]
      exact Or.inl ⟨rfl, (circulantGraph_adj' s0).2 (Or.inr (by simpa using hm))⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with e | e | e
    · obtain ⟨w', hw'⟩ : ∃ w', Up (x := x) (Equiv.addRight s) v w' := by
        by_cases hi : v.1.val + 1 < x
        · exact ⟨(⟨v.1.val + 1, hi⟩, v.2), Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(⟨0, by omega⟩, v.2 + s), Or.inr ⟨by omega, rfl, rfl⟩⟩
      have : w = w' := hf.1 (by rw [up' hw', ← e]; abel)
      rw [this]
      exact Or.inr (steep_adj_of_up hx hw')
    · exact fl b' (by simp) (by rw [e, hb])
    · exact fl c' (by simp) (by rw [e, hc])
  refine ⟨⟨Equiv.ofBijective f hf, fun {v w} => ?_⟩⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, circulantGraph_adj' s1]
  constructor
  · rintro (h | h)
    · exact (fwd w v h).symm
    · exact fwd v w h
  · rintro (⟨h1, h2⟩ | h2)
    · have fl : ∀ {v w : Fin x × H}, v.1 = w.1 → w.2 - v.2 ∈ ({b', c'} : Set H) →
          f w - f v ∈ ({a, b, c} : Set A) := fun {v w} e hm => by
        have : f w - f v = (w.2 - v.2 : H) := by
          simp only [f, e, AddSubgroup.coe_sub]; abel
        rw [this]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        rcases hm with h | h
        · exact Or.inr (Or.inl (by rw [h, hb]))
        · exact Or.inr (Or.inr (by rw [h, hc]))
      rcases (circulantGraph_adj' s0).1 h2 with h | h
      · exact Or.inl (fl h1.symm h)
      · exact Or.inr (fl h1 h)
    · rw [steep, fromRel_adj] at h2
      rcases h2.2 with h | h
      · exact Or.inr (by rw [up' h]; simp)
      · exact Or.inl (by rw [up' h]; simp)

open ColourSwitch in
/-- The passage from the group to the layers, with the steps `b`, `c` and the shift `x a` seen in
the subgroup. -/
theorem exists_layers [Finite A] {a b c : A} {H : AddSubgroup A} (st : Steps b c)
    (hH : AddSubgroup.closure {b, c} = H) (hg : AddSubgroup.closure {a, b, c} = ⊤)
    (hx : 2 ≤ H.index) : ∃ b' c' s : H, (b' : A) = b ∧ (c' : A) = c ∧ (s : A) = H.index • a ∧
      Steps b' c' ∧ AddSubgroup.closure {b', c'} = ⊤ ∧
      (∀ t : H, (AddSubgroup.zmultiples (t : A)).relIndex H = (AddSubgroup.zmultiples t).index) ∧
      Nonempty ((flat (circulantGraph {b', c'}) H.index ⊔ steep (Equiv.addRight s) H.index) ≃g
        circulantGraph {a, b, c}) := by
  have hbH : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have hcH : c ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have inj : ∀ {t t' : H}, t = t' ↔ (t : A) = t' := Subtype.ext_iff
  refine ⟨⟨b, hbH⟩, ⟨c, hcH⟩, ⟨_, H.nsmul_index_mem a⟩, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_,
    fun t => ?_, exists_iso_of_subgroup hH hg hx _ _ _ rfl rfl rfl st.left_ne st.symm.left_ne⟩
  · exact fun h => st.left (inj.1 h)
  · exact fun h => st.right (inj.1 h)
  · exact fun h => st.ne (inj.1 h)
  · exact fun h => st.ne_neg (inj.1 h)
  · rw [eq_top_iff]
    rintro ⟨t, ht⟩ -
    have : (AddSubgroup.closure {(⟨b, hbH⟩ : H), ⟨c, hcH⟩}).map H.subtype = H := by
      rw [AddMonoidHom.map_closure, Set.image_pair]; exact hH
    obtain ⟨t', h1, h2⟩ := this.symm ▸ ht
    rwa [show (⟨t, ht⟩ : H) = t' from Subtype.ext h2.symm]
  · rw [AddSubgroup.relIndex]
    congr 1
    ext t
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_zmultiples_iff, Subtype.ext_iff,
      AddSubgroup.coe_zsmul]

open ColourSwitch in
/-- **Six neighbours, layers of any size.** `a`, `b`, `c` generate a finite commutative group, `b`
and `c` reach a subgroup `H` of 17 elements or more, and there are `x ≥ 3` classes of `H`. Alone,
the step `a` makes as many tours as `x a` has classes in `H`. If they are an odd number, `x` at
most, or any number below `x` and no homomorphism from `H` to `ZMod 2` sends `b` and `c` to 1 and
`x a` to 0, the graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers [Finite A] {a b c : A} {H : AddSubgroup A}
    (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index) (hN : 17 ≤ Nat.card H)
    (h : (Odd ((AddSubgroup.zmultiples (H.index • a)).relIndex H) ∧
        (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ H.index) ∨
      ((AddSubgroup.zmultiples (H.index • a)).relIndex H < H.index ∧
        ¬ ∃ φ : H →+ ZMod 2, (∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1) ∧
          ∀ t : H, (t : A) = H.index • a → φ t = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have hbH : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have hcH : c ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  obtain ⟨b', c', s, hb, hc, hs, st', cl, hi, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  have hidx := hi s
  rw [hs] at hidx
  have haH : a ∉ H := fun h => by
    have : AddSubgroup.closure {a, b, c} ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [h, hbH, hcH]
    rw [hg, top_le_iff] at this
    rw [this, AddSubgroup.index_top] at hx
    omega
  rcases Nat.lt_or_ge 1 ((AddSubgroup.zmultiples s).index) with hn | hn
  · refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
    rw [hidx] at h
    refine layered_any st' cl hx hN hn (h.imp_right fun ⟨h1, h2⟩ =>
      ⟨h1, fun ⟨φ, f1, f2, f3⟩ => h2 ⟨φ, ?_, ?_⟩⟩)
    · rintro t (ht | ht)
      · rw [show t = b' from Subtype.ext (ht.trans hb.symm), f1]
      · rw [show t = c' from Subtype.ext (ht.trans hc.symm), f2]
    · intro t ht
      rw [show t = s from Subtype.ext (ht.trans hs.symm), f3]
  · -- `a` goes all round: Dean's theorem
    have hn1 : (AddSubgroup.zmultiples s).index = 1 := by
      have := AddSubgroup.index_ne_zero_of_finite (H := AddSubgroup.zmultiples s)
      omega
    have hle : H ≤ AddSubgroup.zmultiples a := fun t ht => by
      have : (⟨t, ht⟩ : H) ∈ AddSubgroup.zmultiples s := by
        rw [AddSubgroup.index_eq_one.1 hn1]; trivial
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
      have := congrArg Subtype.val hk
      simp only [AddSubgroup.coe_zsmul, hs] at this
      rw [← this]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _) _
    have top : AddSubgroup.zmultiples a = ⊤ := by
      rw [← top_le_iff, ← hg, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [AddSubgroup.mem_zmultiples _, hle hbH, hle hcH]
    refine isHamiltonDecomposableInto_of_generator top st ?_ ?_ ?_ ?_
    · rintro rfl; exact haH hbH
    · rintro rfl; exact haH hcH
    · exact fun h => haH (by rw [eq_neg_of_add_eq_zero_left h]; exact H.neg_mem hbH)
    · exact fun h => haH (by rw [eq_neg_of_add_eq_zero_left h]; exact H.neg_mem hcH)

/-! ### Note clocks -/

open ColourSwitch in
theorem steps_natCast {N p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N) :
    Steps (p : ZMod N) (q : ZMod N) := by
  have nz : ∀ m : ℕ, 0 < m → m < N → (m : ZMod N) ≠ 0 := fun m h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m N).1 h)) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  · intro h
    refine nz (q - p) (by omega) (by omega) ?_
    rw [Nat.cast_sub hpq.le, h, sub_self]
  · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)

theorem index_zmultiples_natCast {a N : ℕ} (hN : 0 < N) :
    (AddSubgroup.zmultiples (a : ZMod N)).index = Nat.gcd a N := by
  have h1 := (AddSubgroup.zmultiples (a : ZMod N)).index_mul_card
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe a (by omega), Nat.card_zmod, Nat.gcd_comm] at h1
  have h3 : 0 < N / Nat.gcd a N :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a N)) (Nat.gcd_pos_of_pos_right a hN)
  refine Nat.eq_of_mul_eq_mul_right h3 ?_
  rw [h1, Nat.mul_div_cancel' (Nat.gcd_dvd_right a N)]

theorem map_natCast_even {N : ℕ} (φ : ZMod N →+ ZMod 2) {k : ℕ} (hk : Even k) :
    φ (k : ZMod N) = 0 := by
  obtain ⟨k, rfl⟩ := hk
  rw [Nat.cast_add, map_add]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

open ColourSwitch in
theorem closure_natCast {N p q : ℕ} (hN : 0 < N) (hg : Nat.gcd (Nat.gcd p q) N = 1) :
    AddSubgroup.closure {(p : ZMod N), (q : ZMod N)} = ⊤ := by
  have : NeZero N := ⟨by omega⟩
  have := closure_eq_top (A := ZMod N) (c := 1) (M := N) (p := p) (q := q) ?_ (by simp) hg
  · simpa using this
  · simpa using zmultiples_natCast_eq_top (n := N) (m := 1) (Nat.coprime_one_left N)

open ColourSwitch in
/-- The layers of a note clock of `x N` notes with the steps `a`, `x p`, `x q`. -/
theorem exists_iso_clock {a x N p q : ℕ} (hx : 3 ≤ x) (hN : 0 < N) (hax : Nat.gcd a x = 1)
    (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N) :
    Nonempty ((flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
      steep (Equiv.addRight (a : ZMod N)) x) ≃g circulantGraph {(a : ZMod (x * N)),
        ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) := by
  have : NeZero N := ⟨by omega⟩
  have hpos : 0 < x * N := Nat.mul_pos (by omega) (by omega)
  have : NeZero (x * N) := ⟨hpos.ne'⟩
  have hb : addOrderOf (x : ZMod (x * N)) = N := by
    rw [ZMod.addOrderOf_coe x hpos.ne', Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by
      omega)]
  have hcl : AddSubgroup.closure {(a : ZMod (x * N)), (x : ZMod (x * N))} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : (1 : ZMod (x * N)) ∈
        AddSubgroup.closure {(a : ZMod (x * N)), (x : ZMod (x * N))} := by
      refine AddSubgroup.mem_closure_pair.2 ⟨Nat.gcdA a x, Nat.gcdB a x, ?_⟩
      have := Nat.gcd_eq_gcd_ab a x
      rw [hax] at this
      have := congrArg (Int.cast : ℤ → ZMod (x * N)) this
      push_cast at this
      rw [this]; simp only [zsmul_eq_mul]; ring
    have := AddSubgroup.nsmul_mem _ h1 y.val
    rwa [nsmul_one, ZMod.natCast_zmod_val] at this
  have a0 : (a : ZMod (x * N)) ≠ 0 := fun h0 => by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have := Nat.dvd_gcd ((dvd_mul_right x N).trans h1) dvd_rfl
    rw [hax] at this
    have := Nat.le_of_dvd one_pos this
    omega
  obtain ⟨φ⟩ := exists_iso_of_order (p := p) (q := q) (r := a) hb (Nat.card_zmod _) hcl
    (by simp only [nsmul_eq_mul]; ring) hp hpq hq (by omega) a0
  have e : ∀ m : ℕ, m • (x : ZMod (x * N)) = ((x * m : ℕ) : ZMod (x * N)) := fun m => by
    rw [nsmul_eq_mul, Nat.cast_mul]; exact mul_comm _ _
  rw [e, e] at φ
  exact ⟨φ⟩

open ColourSwitch in
/-- **The same on a note clock of `x N` notes**, `x ≥ 3` and `N ≥ 17`: steps `a`, `x p` and `x q`,
where `a` and `x` have no common factor, nor have `p`, `q` and `N`. Alone, `a` makes `gcd a N`
tours. If `gcd a N` is odd and at most `x`, or below `x` and `p` or `q` is even, there are three
Hamilton cycles. (If `gcd a N = 1` the step `a` goes all round, and Dean's theorem applies.) -/
theorem isHamiltonDecomposableInto_clock {a x N p q : ℕ} (hx : 3 ≤ x) (hN : 17 ≤ N)
    (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (h2 : 2 ≤ Nat.gcd a N)
    (h : (Odd (Nat.gcd a N) ∧ Nat.gcd a N ≤ x) ∨ (Nat.gcd a N < x ∧ (Even p ∨ Even q))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  obtain ⟨φ⟩ := exists_iso_clock hx (by omega) hax hp hpq hq
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff φ).1 ?_
  have : NeZero N := ⟨by omega⟩
  have hidx := index_zmultiples_natCast (a := a) (N := N) (by omega)
  refine layered_any (steps_natCast hp hpq hq) (closure_natCast (by omega) hg) hx
    (by rwa [Nat.card_zmod]) (by rwa [hidx]) ?_
  rw [hidx]
  refine h.imp_right fun ⟨h1, h3⟩ => ⟨h1, fun ⟨φ, f1, f2, _⟩ => ?_⟩
  rcases h3 with h3 | h3
  · rw [map_natCast_even φ h3] at f1; exact absurd f1 (by decide)
  · rw [map_natCast_even φ h3] at f2; exact absurd f2 (by decide)

/-- For example steps 2, 9 and 12 on 54 notes: `x = 3`, `N = 18`, two tours. -/
example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(2 : ZMod 54), 9, 12}) 3 := by
  have := isHamiltonDecomposableInto_clock (a := 2) (x := 3) (N := 18) (p := 3) (q := 4) (by omega)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by decide)
    (Or.inr ⟨by decide, Or.inr (by decide)⟩)
  exact_mod_cast this

end group

end LayerStages
