module

public import MusicConjectures.Paths.BackbiteNear
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic

/-!
# Backbites on closed ladders, and steps of half an octave

A closed ladder (`Backbite.IsLadder`) has two rails at each vertex `v` and one rung, from `v` to
`ρ v`; the map `ρ` keeps the rails. The rails form one ring, and the ladder closes with a twist (a
Möbius ladder), or two rings (a prism). **Backbites link all its Hamiltonian paths**, for every
length (`IsLadder.backbiteLinked`). So they link all rows of notes that move by a step `a` or by
half the octave (`backbiteLinked_circulantGraph_half`, `backbiteLinked_zmod_half`).

A backbite and the question come from A. Kazazi, *Connectivity of the reconfiguration graph of
Hamiltonian paths*, arXiv:2610.05068, p. 1. The proof is ours, in two steps.

* **Fewer rungs** (`IsLadder.cases`, `IsLadder.step`). Inside a row each vertex misses one of its
  three edges. So the first vertex decides much of the row, and one or two backbites, or a turn of a
  closed row, take a rung away, until all rungs left start at one vertex (at most one rung).
* **One rung.** If the rails form one ring, such a row is one step from that ring
  (`loopsLinked_two`). If they form two, cut a rail and its image, and join the rings by the two
  rungs there (`IsLadder.joined`): the row is within two steps of such a ring, and the rings cut at
  neighbouring rails differ by three edges (`IsLadder.linked_joined`).

PaperLib (AI-written, agent-reviewed) defines the Möbius ladder on `2 n` vertices,
`SimpleGraph.mobiusLadderGraph`, as the circulant graph with steps `1` and `n`: the case `a = 1`.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G R : SimpleGraph V} {ρ : V → V}

/-- A **ladder** `G`: rails `R`, two at each vertex, and one rung from each vertex `v` to `ρ v`; the
rungs keep the rails. -/
structure IsLadder (G R : SimpleGraph V) (ρ : V → V) : Prop where
  two (v : V) : (R.neighborSet v).ncard = 2
  invol (v : V) : ρ (ρ v) = v
  rail {v w : V} : R.Adj v w → R.Adj (ρ v) (ρ w)
  not_rail (v : V) : ¬R.Adj v (ρ v)
  ne (v : V) : ρ v ≠ v
  adj (v w : V) : G.Adj v w ↔ R.Adj v w ∨ w = ρ v

namespace IsLadder

theorem exists_other (h : IsLadder G R ρ) {v x : V} (hx : R.Adj v x) :
    ∃ y, y ≠ x ∧ R.Adj v y ∧ ∀ k, G.Adj v k → k = x ∨ k = y ∨ k = ρ v := by
  classical
  obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.mp (h.two v)
  have hi : ∀ w, R.Adj v w ↔ w = a ∨ w = b := fun w => by simpa using Set.ext_iff.mp e w
  have := (hi x).mp hx
  refine ⟨if x = a then b else a, ?_, ?_, fun k hk => ?_⟩
  · split <;> grind
  · rw [hi]; split <;> simp
  · rcases (h.adj v k).mp hk with hk | hk
    · have := (hi k).mp hk
      split <;> grind
    · exact Or.inr (Or.inr hk)

/-- Vertices put in a row: `pos` is the place of a vertex, neighbouring places are joined. -/
structure IsRow (G : SimpleGraph V) (pos : V → ℕ) (n : ℕ) : Prop where
  inj {a b : V} : pos a = pos b → a = b
  lt (a : V) : pos a < n
  surj {i : ℕ} : i < n → ∃ a, pos a = i
  adj {a b : V} : pos b = pos a + 1 → G.Adj a b

/-- Inside a row, two of the three neighbours are next to a vertex. -/
theorem around (h : IsLadder G R ρ) {pos : V → ℕ} {n : ℕ} (hp : IsRow G pos n) {v x y : V}
    (hx : R.Adj v x) (hy : R.Adj v y) (hxy : x ≠ y) (h0 : pos v ≠ 0) (h1 : pos v + 1 ≠ n) :
    (pos v = pos x + 1 ∧ pos y = pos v + 1) ∨ (pos v = pos y + 1 ∧ pos x = pos v + 1) ∨
    (pos v = pos x + 1 ∧ pos (ρ v) = pos v + 1) ∨ (pos v = pos (ρ v) + 1 ∧ pos x = pos v + 1) ∨
    (pos v = pos y + 1 ∧ pos (ρ v) = pos v + 1) ∨ (pos v = pos (ρ v) + 1 ∧ pos y = pos v + 1) := by
  have hlt := hp.lt v
  obtain ⟨p, hp1⟩ := hp.surj (show pos v - 1 < n by omega)
  obtain ⟨q, hq1⟩ := hp.surj (show pos v + 1 < n by omega)
  obtain ⟨z, hz, hz', hall⟩ := h.exists_other hx
  obtain rfl : y = z := by
    rcases hall y ((h.adj _ _).mpr (Or.inl hy)) with e | e | e
    · exact absurd e hxy.symm
    · exact e
    · exact absurd (e ▸ hy) (h.not_rail v)
  have a1 := hall p (hp.adj (show pos v = pos p + 1 by omega)).symm
  have a2 := hall q (hp.adj hq1)
  rcases a1 with rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl <;> omega

/-- **What a row of a ladder looks like near its first vertex.** Either the ends are joined by a
rail, or the first vertex is joined by a rail to the end of a rung, or one of these holds after one
backbite, or the rungs of the row all start at one vertex. -/
theorem cases (h : IsLadder G R ρ) {pos : V → ℕ} {n : ℕ} (hp : IsRow G pos n) (hn : 3 ≤ n)
    {s t : V} (hs : pos s = 0) (ht : pos t + 1 = n) :
    R.Adj s t ∨ (∃ w, R.Adj s w ∧ pos w = pos (ρ w) + 1) ∨
    (∃ w x, R.Adj s w ∧ R.Adj x w ∧ pos w = pos x + 1 ∧ R.Adj x t) ∨
    (∃ w x y, R.Adj s w ∧ R.Adj x w ∧ pos w = pos x + 1 ∧ R.Adj x y ∧ pos x = pos (ρ x) + 1 ∧
      pos (ρ x) = pos (ρ y) + 1 ∧ pos (ρ y) = pos y + 1) ∨
    ∃ y, ∀ a b, pos b = pos a + 1 → ¬R.Adj a b → a = y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hC, hW, hC2, hM, hone⟩ := hcon
  have pne : ∀ {a b : V}, a ≠ b → pos a ≠ pos b := fun hab e => hab (hp.inj e)
  have rne : ∀ {a b : V}, R.Adj a b → pos a ≠ pos b := fun hab => pne hab.ne
  have rrne : ∀ {a b : V}, R.Adj a b → pos (ρ a) ≠ pos b := fun {a b} hab =>
    pne fun e => h.not_rail a (e ▸ hab)
  have ine : ∀ {a b : V}, a ≠ b → pos (ρ a) ≠ pos (ρ b) := fun {a b} hab =>
    pne fun e => hab (by rw [← h.invol a, e, h.invol])
  have rung : ∀ {a b : V}, pos b = pos a + 1 → ¬R.Adj a b → b = ρ a := fun hab hn =>
    ((h.adj _ _).mp (hp.adj hab)).resolve_left hn
  have lt := hp.lt
  obtain ⟨u, hu⟩ := hp.surj (show 1 < n by omega)
  by_cases hsu : R.Adj s u
  swap
  · -- the row starts with a rung
    obtain rfl := rung (by omega) hsu
    obtain ⟨x, hx⟩ := hp.surj (show 2 < n by omega)
    have hρx : R.Adj (ρ s) x := by
      by_contra hc
      have e := rung (by omega) hc
      rw [h.invol] at e
      subst e; omega
    have hv : R.Adj s (ρ x) := by simpa [h.invol] using h.rail hρx
    obtain ⟨z, hz, hvz, -⟩ := h.exists_other hv.symm
    have h1 := h.around hp hv.symm hvz hz.symm (by have := rne hv; omega)
      (by have := pne (fun e : ρ x = t => hC (e ▸ hv)); omega)
    have h2 := hW _ hv
    rw [h.invol] at h1 h2
    have h3 := rrne hv
    omega
  -- it starts with a rail
  obtain ⟨w, hwu, hsw, hsall⟩ := h.exists_other hsu
  obtain ⟨x, hxs, hwx, -⟩ := h.exists_other hsw.symm
  have hwt : pos w ≠ pos t := pne fun e => hC (e ▸ hsw)
  have hw1 : pos w = pos x + 1 ∧ pos (ρ w) = pos w + 1 := by
    have h1 := h.around hp hsw.symm hwx hxs.symm (by have := rne hsw; omega) (by omega)
    have h2 := hW w hsw
    have h3 := pne hwu
    omega
  obtain ⟨hw1, hw2⟩ := hw1
  -- the first rung
  obtain ⟨y, hy1, hy2, hymin⟩ : ∃ y, pos (ρ y) = pos y + 1 ∧ 1 ≤ pos y ∧
      ∀ a b, pos b = pos a + 1 → pos a < pos y → R.Adj a b := by
    classical
    have hex : ∃ i a b, pos a = i ∧ pos b = pos a + 1 ∧ ¬R.Adj a b := by
      obtain ⟨a, b, h1, h2, -⟩ := hone s
      exact ⟨_, a, b, rfl, h1, h2⟩
    obtain ⟨a, b, h1, h2, h3⟩ := Nat.find_spec hex
    have hmin := fun i => Nat.find_min hex (m := i)
    refine ⟨a, by rw [← rung h2 h3, h2], ?_, fun c d h4 h5 => ?_⟩
    · by_contra h0
      obtain rfl := hp.inj (show pos a = pos s by omega)
      obtain rfl := hp.inj (show pos b = pos u by omega)
      exact h3 hsu
    · by_contra h6
      exact hmin _ (h1 ▸ h5) ⟨c, d, rfl, h4, h6⟩
  obtain ⟨c, hc⟩ := hp.surj (show pos y - 1 < n by have := lt y; omega)
  have hcy : R.Adj c y := hymin _ _ (by omega) (by omega)
  have hone' := hone y
  have hyt : pos (ρ y) ≠ pos t := by
    intro e
    obtain ⟨a, b, h1, h2, h3⟩ := hone'
    have h4 := pne h3
    have := lt b
    exact h2 (hymin a b h1 (by omega))
  by_cases hE : ρ c = t
  swap
  · -- the rung is followed by the way back
    have back : ∀ i, ∀ a, pos a + i = pos y → pos (ρ a) = pos y + 1 + i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro a ha
        rcases i with _ | i
        · obtain rfl := hp.inj (show pos a = pos y by omega)
          omega
        obtain ⟨b, hb⟩ := hp.surj (show pos a + 1 < n by have := lt y; omega)
        have hab := hymin a b hb (by omega)
        have hb1 := ih i (by omega) b (by omega)
        rcases i with _ | i
        · obtain rfl := hp.inj (show pos b = pos y by omega)
          obtain rfl := hp.inj (show pos c = pos a by omega)
          have h1 := h.rail hcy
          obtain ⟨z, hz, hcz, -⟩ := h.exists_other h1
          have h0 : pos (ρ c) ≠ 0 := by
            intro h0
            obtain e := hp.inj (h0.trans hs.symm)
            rw [e] at h1
            rcases hsall _ ((h.adj _ _).mpr (Or.inl h1)) with e | e | e
            · have := congrArg pos e; omega
            · have := congrArg pos e
              have e' := congrArg (fun v => pos (ρ v)) e
              simp only [h.invol] at e'
              omega
            · exact h.not_rail s (e ▸ h1)
          have h2 := h.around hp h1 hcz hz.symm h0 (by have := pne hE; omega)
          have h3 := rrne hcy
          rw [h.invol] at h2
          have h4 : pos c ≠ pos (ρ c) + 1 := fun e => by
            have := hymin _ _ e (by omega)
            exact h.not_rail c this.symm
          omega
        · obtain ⟨d, hd⟩ := hp.surj (show pos b + 1 < n by have := lt y; omega)
          have hbd := hymin b d hd (by omega)
          have hd1 := ih i (by omega) d (by omega)
          have had : a ≠ d := by rintro rfl; omega
          have hbt : pos (ρ b) + 1 ≠ n := by
            intro e
            obtain ⟨a', b', h1, h2, h3⟩ := hone'
            have h4 := pne h3
            have h5 := lt b'
            rcases Nat.lt_or_ge (pos a') (pos y) with h6 | h6
            · exact h2 (hymin _ _ h1 h6)
            obtain ⟨a₁, ha₁⟩ := hp.surj (show 2 * pos y + 1 - pos a' < n by have := lt y; omega)
            obtain ⟨b₁, hb₁⟩ := hp.surj (show 2 * pos y + 1 - pos b' < n by have := lt y; omega)
            have h7 := ih (pos y - pos a₁) (by omega) a₁ (by omega)
            have h8 := ih (pos y - pos b₁) (by omega) b₁ (by omega)
            obtain rfl := hp.inj (show pos (ρ a₁) = pos a' by omega)
            obtain rfl := hp.inj (show pos (ρ b₁) = pos b' by omega)
            exact h2 (h.rail (hymin b₁ a₁ (by omega) (by omega)).symm)
          have h2 := h.around hp (h.rail hab.symm) (h.rail hbd)
            (fun e => had (by rw [← h.invol a, e, h.invol])) (by omega) hbt
          rw [h.invol] at h2
          omega
    have h1 := back (pos y) s (by omega)
    have h2 := back (pos y - 1) u (by omega)
    have hst : pos (ρ s) + 1 ≠ n := by
      intro e
      obtain ⟨a', b', h1, h2, h3⟩ := hone'
      have h4 := pne h3
      have h5 := lt b'
      rcases Nat.lt_or_ge (pos a') (pos y) with h6 | h6
      · exact h2 (hymin _ _ h1 h6)
      obtain ⟨a₁, ha₁⟩ := hp.surj (show 2 * pos y + 1 - pos a' < n by have := lt y; omega)
      obtain ⟨b₁, hb₁⟩ := hp.surj (show 2 * pos y + 1 - pos b' < n by have := lt y; omega)
      have h7 := back (pos y - pos a₁) a₁ (by omega)
      have h8 := back (pos y - pos b₁) b₁ (by omega)
      obtain rfl := hp.inj (show pos (ρ a₁) = pos a' by omega)
      obtain rfl := hp.inj (show pos (ρ b₁) = pos b' by omega)
      exact h2 (h.rail (hymin b₁ a₁ (by omega) (by omega)).symm)
    have h3 := h.around hp (h.rail hsu) (h.rail hsw)
      (fun e => hwu (by rw [← h.invol w, ← e, h.invol])) (by omega) hst
    rw [h.invol] at h3
    have h4 := rrne hsw
    omega
  -- the last vertex is the other end of the rung not taken before the first one
  have hcw : c ≠ w := by
    rintro rfl
    have := rrne hcy
    have := lt (ρ c)
    omega
  have hwt' : pos (ρ w) ≠ pos t := pne fun e => hcw (by rw [← h.invol c, hE, ← e, h.invol])
  have hρsw := h.rail hsw
  have hsw' : pos (ρ s) = pos (ρ w) + 1 := by
    have h1 := h.around hp hρsw.symm (h.rail hwx) (fun e => hxs (by
      rw [← h.invol x, ← e, h.invol])) (by omega) (by omega)
    rw [h.invol] at h1
    by_contra hcon
    have h2 : pos (ρ x) = pos (ρ w) + 1 := by omega
    have h3 := rrne hsw
    have h4 := ine hxs
    have h5 := rrne hsu
    by_cases h6 : pos (ρ s) + 1 = n
    · obtain ⟨p, hp1⟩ := hp.surj (show pos (ρ s) - 1 < n by omega)
      have hsc : pos c = pos s := by
        by_contra hsc
        exact ine (fun e : c = s => hsc (congrArg pos e)) (by rw [hE]; omega)
      have h7 : pos (ρ u) = 2 := by
        obtain rfl := hp.inj (show pos u = pos y by omega)
        omega
      obtain ⟨z, hz, hsz, hzall⟩ := h.exists_other (h.rail hsu)
      have h8 : p = ρ u ∨ p = ρ w ∨ p = s := by
        rcases (h.adj _ _).mp (hp.adj (show pos (ρ s) = pos p + 1 by omega)).symm with h9 | h9
        · have h10 := h.rail h9
          rw [h.invol] at h10
          rcases hsall _ ((h.adj _ _).mpr (Or.inl h10)) with e | e | e
          · exact Or.inl (by rw [← e, h.invol])
          · exact Or.inr (Or.inl (by rw [← e, h.invol]))
          · exact absurd (e ▸ h10) (h.not_rail s)
        · exact Or.inr (Or.inr (by rw [h9, h.invol]))
      rcases h8 with rfl | rfl | rfl
      · have := lt (ρ x); omega
      · omega
      · omega
    · have h7 := h.around hp (h.rail hsu) hρsw (fun e => hwu (by
        rw [← h.invol w, ← e, h.invol])) (by have := pne (h.ne s); omega) h6
      rw [h.invol] at h7
      omega
  have hxt := hC2 w x hsw hwx.symm hw1
  have hxt' : ρ x ≠ t := by
    intro e
    obtain rfl : x = c := by rw [← h.invol x, e, ← hE, h.invol]
    obtain rfl := hp.inj (show pos w = pos y by omega)
    -- the rails close before the first rung
    have clo : ∀ a b, pos a ≤ pos w → R.Adj a b → pos b ≤ pos w := by
      intro a b ha hab
      by_cases h0 : pos a = 0
      · obtain rfl := hp.inj (h0.trans hs.symm)
        rcases hsall _ ((h.adj _ _).mpr (Or.inl hab)) with rfl | rfl | rfl
        · omega
        · omega
        · exact absurd hab (h.not_rail _)
      by_cases h1 : pos a = pos w
      · obtain rfl := hp.inj h1
        by_contra hb
        have hxb : x ≠ b := by rintro rfl; omega
        obtain ⟨z, -, -, hz⟩ := h.exists_other hwx
        have e1 := hz s ((h.adj _ _).mpr (Or.inl hsw.symm))
        have e2 := hz b ((h.adj _ _).mpr (Or.inl hab))
        have n1 : s ≠ ρ a := fun e => h.not_rail a (e ▸ hsw.symm)
        have n2 : b ≠ ρ a := fun e => h.not_rail a (e ▸ hab)
        have : b = s := by grind
        subst this; omega
      · obtain ⟨p, hp1⟩ := hp.surj (show pos a - 1 < n by have := lt a; omega)
        obtain ⟨q, hq1⟩ := hp.surj (show pos a + 1 < n by have := lt w; omega)
        have h2 := (hymin p a (by omega) (by omega)).symm
        have h3 := hymin a q (by omega) (by omega)
        obtain ⟨z, -, -, hz⟩ := h.exists_other h2
        have e1 := hz q ((h.adj _ _).mpr (Or.inl h3))
        have e2 := hz b ((h.adj _ _).mpr (Or.inl hab))
        have n1 : q ≠ ρ a := fun e => h.not_rail a (e ▸ h3)
        have n2 : b ≠ ρ a := fun e => h.not_rail a (e ▸ hab)
        have n3 : p ≠ q := by rintro rfl; omega
        have : b = p ∨ b = q := by grind
        rcases this with rfl | rfl <;> omega
    have low : ∀ i, ∀ a, pos a = pos w + 1 + i → pos (ρ a) ≤ pos w := by
      intro i
      induction i with
      | zero =>
        intro a ha
        obtain rfl := hp.inj (show pos a = pos (ρ w) by omega)
        rw [h.invol]
      | succ i ih =>
        intro a ha
        obtain ⟨b, hb⟩ := hp.surj (show pos w + 1 + i < n by have := lt a; omega)
        have h1 := ih b hb
        rcases (h.adj _ _).mp (hp.adj (show pos a = pos b + 1 by omega)) with h2 | h2
        · exact clo _ _ h1 (h.rail h2)
        · rw [← h2] at h1; omega
    obtain ⟨a, b, h1, h2, h3⟩ := hone'
    have h4 := pne h3
    rcases Nat.lt_or_ge (pos a) (pos w) with h5 | h5
    · exact h2 (hymin _ _ h1 h5)
    · have h6 := low (pos a - pos w - 1) a (by omega)
      rw [← rung h1 h2] at h6
      omega
  -- the next column
  obtain ⟨z, hzw, hxz, -⟩ := h.exists_other hwx.symm
  have h1 := h.around hp (h.rail hwx.symm) (h.rail hxz)
    (fun e => hzw (by rw [← h.invol z, ← e, h.invol]))
    (by
      have : pos (ρ x) ≠ pos s := pne fun e => by
        have e' : pos x = pos (ρ s) := by rw [← e, h.invol]
        omega
      omega) (by have := pne hxt'; omega)
  rw [h.invol] at h1
  have h2 := rrne hwx.symm
  have h3 := ine hxs
  have h4 : pos x = pos (ρ x) + 1 ∧ pos (ρ x) = pos (ρ z) + 1 := by omega
  have hzt : pos z ≠ pos t := pne fun e => hxt (e ▸ hxz)
  have hzs : pos z ≠ pos s := pne fun e => by
    subst e
    rcases hsall _ ((h.adj _ _).mpr (Or.inl hxz.symm)) with e | e | e
    · have e' := congrArg pos e
      have := pne (h.ne z)
      have e2 := rrne hsu.symm
      rw [e] at h4
      omega
    · have := congrArg pos e; omega
    · exact h.not_rail _ (e ▸ hxz.symm)
  obtain ⟨z', hz', hzz', -⟩ := h.exists_other hxz.symm
  have h5 := h.around hp hxz.symm hzz' hz'.symm (by omega) (by omega)
  have h6 := rrne hxz
  have h7 := pne hzw
  exact hM w x z hsw hwx.symm hw1 hxz h4.1 h4.2 (by omega)

/-! ### From places to rows -/

theorem three_le (h : IsLadder G R ρ) {l : List V} (hl : IsHamPath G l) (hne : l ≠ []) :
    3 ≤ l.length := by
  obtain ⟨v, -⟩ := exists_head hne
  obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.mp (h.two v)
  have hi : ∀ w, R.Adj v w ↔ w = a ∨ w = b := fun w => by simpa using Set.ext_iff.mp e w
  have hn : [v, a, b].Nodup := by
    have h1 := ((hi a).mpr (Or.inl rfl)).ne
    have h2 := ((hi b).mpr (Or.inr rfl)).ne
    simp [h1, h2, hab]
  exact (hn.subperm fun x _ => hl.2.1 x).length_le

/-- A backbite along a rail that ends a rung takes the rung away. -/
theorem front_lt {U W : List V} {s w x : V} (hU : U.head? = some s) (hx : U.getLast? = some x)
    (hW : W.head? = some w) (hG : R ≤ G) (hsw : R.Adj s w) (hxw : ¬R.Adj x w) :
    Linked G (U ++ W) (U.reverse ++ W) ∧ joints R (U.reverse ++ W) < joints R (U ++ W) := by
  refine ⟨linked_front hU hW (hG hsw), ?_⟩
  rw [joints_append hx hW, joints_append (a := s) (by simpa using hU) hW, joints_reverse,
    off_eq_one hxw, off_eq_zero.mpr hsw]
  omega

/-- Cut a list between two neighbouring places. -/
theorem _root_.Backbite.cut [DecidableEq V] {l : List V} {a b : V} (hb : b ∈ l)
    (h : l.idxOf b = l.idxOf a + 1) : ∃ U W, l = U ++ W ∧ U.getLast? = some a ∧
      W.head? = some b ∧ U.length = l.idxOf b := by
  have h1 := idxOf_lt_length_iff.mpr hb
  refine ⟨l.take (l.idxOf b), l.drop (l.idxOf b), (take_append_drop _ _).symm, ?_, ?_, ?_⟩
  · rw [getLast?_take, ite_eq_right (by omega), h, Nat.add_sub_cancel,
      getElem?_eq_getElem (by omega), getElem_idxOf]
    rfl
  · rw [head?_drop, getElem?_eq_getElem h1, getElem_idxOf]
  · rw [length_take]; omega

/-- A row whose rungs all start at `y`. -/
def OneRung (R : SimpleGraph V) (ρ : V → V) (y : V) (l : List V) : Prop :=
  l.IsChain fun a b => R.Adj a b ∨ a = y ∧ b = ρ y

/-- **Fewer rungs.** Backbites lead from a row of a ladder to one with fewer rungs, unless its rungs
all start at one vertex. -/
theorem step (h : IsLadder G R ρ) {l : List V} (hl : IsHamPath G l) (hne : l ≠ []) :
    (∃ y, OneRung R ρ y l) ∨ ∃ l', Linked G l l' ∧ joints R l' < joints R l := by
  classical
  have h3 := h.three_le hl hne
  have hG : R ≤ G := fun v w hvw => (h.adj v w).mpr (Or.inl hvw)
  have hin := hl.2.1
  obtain ⟨s, hs⟩ := exists_head hne
  obtain ⟨t, ht⟩ := exists_last hne
  have hs0 : l.idxOf s = 0 := by
    cases l with
    | nil => simp at hne
    | cons c l => obtain rfl : c = s := by simpa using hs
                  simp
  have ht0 : l.idxOf t + 1 = l.length := by
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at ht
    have := hl.1.idxOf_getElem (l.length - 1) (by omega)
    rw [Option.some.inj ht] at this
    omega
  have hp : IsRow G (fun v => l.idxOf v) l.length :=
    { inj := fun {a b} e => (idxOf_inj (hin a)).mp e
      lt := fun a => idxOf_lt_length_iff.mpr (hin a)
      surj := fun {i} hi => ⟨l[i], hl.1.idxOf_getElem i hi⟩
      adj := fun {a b} e => by
        have hb := idxOf_lt_length_iff.mpr (hin b)
        have := isChain_iff_getElem.mp hl.2.2 (l.idxOf a) (by omega)
        simpa only [← e, getElem_idxOf] using this }
  have zero : joints R l = 0 → OneRung R ρ s l := fun h0 =>
    (joints_eq_zero.mp h0).imp fun _ _ => Or.inl
  rcases h.cases hp h3 hs0 ht0 with hst | ⟨w, hsw, hw⟩ | ⟨w, x, hsw, hxw, hw, hxt⟩ |
    ⟨w, x, y, hsw, hxw, hw, hxy, h1, h2, h4⟩ | ⟨y, hy⟩
  · rcases Nat.eq_zero_or_pos (joints R l) with h0 | h0
    · exact Or.inl ⟨s, zero h0⟩
    obtain ⟨l', hl', hj⟩ := exists_linked_turn hl hs ht (hG hst) h0
    rw [off_eq_zero.mpr hst.symm] at hj
    exact Or.inr ⟨l', hl', by omega⟩
  · obtain ⟨U, W, e, hU, hW, hlen⟩ := cut (hin w) hw
    have hUs : U.head? = some s := by
      cases U with
      | nil => simp at hU
      | cons => simpa [e] using hs
    exact Or.inr ⟨_, e ▸ front_lt hUs hU hW hG hsw fun e' => h.not_rail w e'.symm⟩
  · rcases Nat.eq_zero_or_pos (joints R l) with h0 | h0
    · exact Or.inl ⟨s, zero h0⟩
    obtain ⟨U, W, rfl, hU, hW, hlen⟩ := cut (hin w) hw
    have hUs : U.head? = some s := by
      cases U with
      | nil => simp at hU
      | cons => simpa using hs
    have hWt : W.getLast? = some t := by
      obtain ⟨t', ht'⟩ := exists_last (l := W) (by rintro rfl; simp at hW)
      simpa [getLast?_append, ht'] using ht
    have hL := linked_front (G := G) hUs hW (hG hsw)
    have hj : joints R (U.reverse ++ W) = joints R (U ++ W) := by
      rw [joints_append hU hW, joints_append (a := s) (by simpa using hUs) hW, joints_reverse,
        off_eq_zero.mpr hxw, off_eq_zero.mpr hsw]
    obtain ⟨l', hl', hj'⟩ := exists_linked_turn (D := R) (a := x) (b := t) (hL.isHamPath hl)
      (by rw [head?_append, head?_reverse, hU]; rfl) (by simp [getLast?_append, hWt]) (hG hxt)
      (by omega)
    rw [off_eq_zero.mpr hxt.symm] at hj'
    exact Or.inr ⟨l', hL.trans hl', by omega⟩
  · obtain ⟨U, W, e, hU, hW, hlen⟩ := cut (hin w) hw
    have hUs : U.head? = some s := by
      cases U with
      | nil => simp at hU
      | cons => simpa [e] using hs
    have get : ∀ v, l.idxOf v < U.length → U[l.idxOf v]? = some v := fun v hv => by
      have := getElem?_append_left (l₂ := W) hv
      rw [← e, getElem?_eq_getElem (idxOf_lt_length_iff.mpr (hin v)), getElem_idxOf] at this
      exact this.symm
    have hdrop : U.drop (l.idxOf y) = [y, ρ y, ρ x, x] := by
      apply ext_getElem?
      intro i
      rw [getElem?_drop]
      rcases i with _ | _ | _ | _ | i
      · simpa using get y (by omega)
      · rw [show l.idxOf y + (0 + 1) = l.idxOf (ρ y) by omega, get _ (by omega)]; rfl
      · rw [show l.idxOf y + (0 + 1 + 1) = l.idxOf (ρ x) by omega, get _ (by omega)]; rfl
      · rw [show l.idxOf y + (0 + 1 + 1 + 1) = l.idxOf x by omega, get _ (by omega)]; rfl
      · rw [getElem?_eq_none (by omega)]; simp
    have hUe : U.reverse = [x, ρ x, ρ y] ++ y :: (U.take (l.idxOf y)).reverse := by
      conv_lhs => rw [← take_append_drop (l.idxOf y) U, hdrop]
      simp
    have hL := linked_front (G := G) hUs hW (hG hsw)
    have hj : joints R (U.reverse ++ W) = joints R (U ++ W) := by
      rw [joints_append hU hW, joints_append (a := s) (by simpa using hUs) hW, joints_reverse,
        off_eq_zero.mpr hxw, off_eq_zero.mpr hsw]
    have h5 := front_lt (G := G) (R := R) (U := [x, ρ x, ρ y])
      (W := y :: (U.take (l.idxOf y)).reverse ++ W) rfl rfl rfl hG hxy
      fun e' => h.not_rail y e'.symm
    rw [← append_assoc, ← hUe, hj, ← e] at h5
    exact Or.inr ⟨_, (e ▸ hL).trans h5.1, h5.2⟩
  · refine Or.inl ⟨y, isChain_iff_getElem.mpr fun i hi => ?_⟩
    have h1 := hl.1.idxOf_getElem i (by omega)
    have h2 := hl.1.idxOf_getElem (i + 1) hi
    by_cases h5 : R.Adj l[i] l[i + 1]
    · exact Or.inl h5
    · have h6 := hy l[i] l[i + 1] (by simp only [h1, h2]) h5
      have h7 := ((h.adj _ _).mp (isChain_iff_getElem.mp hl.2.2 i hi)).resolve_left h5
      exact Or.inr ⟨h6, h6 ▸ h7⟩

/-- Backbites lead from every row of a ladder to a row whose rungs all start at one vertex. -/
theorem exists_oneRung (h : IsLadder G R ρ) {l : List V} (hl : IsHamPath G l) (hne : l ≠ []) :
    ∃ l' y, Linked G l l' ∧ OneRung R ρ y l' := by
  induction hn : joints R l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    subst hn
    rcases h.step hl hne with ⟨y, hy⟩ | ⟨l', h1, h2⟩
    · exact ⟨l, y, Relation.ReflTransGen.refl, hy⟩
    · have hl' := h1.isHamPath hl
      have := hl.length_eq hl'
      obtain ⟨m, y, h3, h4⟩ := ih _ h2 hl' (by rintro rfl; simp at this; exact hne this) rfl
      exact ⟨m, y, h1.trans h3, h4⟩

end IsLadder

/-! ### Counting joints by edges -/

/-- The joints of a row are at most the edges it may use outside `D`. -/
theorem joints_le_card [DecidableEq V] {D : SimpleGraph V} {r : V → V → Prop} {l : List V}
    (hc : l.IsChain r) (hnd : l.Nodup) {S : Finset (Sym2 V)}
    (hS : ∀ a ∈ l, ∀ b ∈ l, r a b → ¬D.Adj a b → s(a, b) ∈ S) : joints D l ≤ S.card := by
  induction l generalizing S with
  | nil => simp [joints]
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [joints]
    obtain ⟨hab, hc⟩ := isChain_cons_cons.mp hc
    have hnd' := nodup_cons.mp hnd
    simp only [joints]
    by_cases h : D.Adj a b
    · rw [off_eq_zero.mpr h, zero_add]
      exact ih hc hnd'.2 fun x hx y hy => hS x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy)
    · have h1 := hS a (by simp) b (by simp) hab h
      have h2 := ih hc hnd'.2 (S := S.erase s(a, b)) fun x hx y hy hr hn =>
        Finset.mem_erase.mpr ⟨fun e => by
          rcases Sym2.eq_iff.mp e with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact hnd'.1 hx
          · exact hnd'.1 hy, hS x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy) hr hn⟩
      rw [Finset.card_erase_of_mem h1] at h2
      have := Finset.card_pos.mpr ⟨_, h1⟩
      rw [off_eq_one h]
      omega

/-- A loop on finitely many vertices has a Hamiltonian path. -/
theorem IsLoop.exists_isHamPath [Finite V] {D : SimpleGraph V} (hD : IsLoop D) :
    ∃ l, IsHamPath D l := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  have key : ∀ n, ∃ T : List V, T.IsChain D.Adj ∧ T.Nodup ∧ T.length = n + 1 := by
    intro n
    induction n with
    | zero => obtain ⟨v⟩ := hD.connected.nonempty
              exact ⟨[v], by simp, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨T, hc, hnd, hlen⟩ := ih
      obtain ⟨v, hv⟩ : ∃ v, v ∉ T := by
        by_contra hall
        push Not at hall
        exact hcon T ⟨hnd, hall, hc⟩
      obtain ⟨y, hy⟩ := exists_last (l := T) (by rintro rfl; simp at hlen)
      obtain ⟨w, hw, hyw⟩ := hD.exists_next hc hnd hy hv
      refine ⟨T ++ [w], isChain_append.mpr ⟨hc, by simp, ?_⟩, ?_, by simp [hlen]⟩
      · simpa [hy] using hyw
      · simpa [nodup_append] using ⟨hnd, fun a ha e => hw (e ▸ ha)⟩
  obtain ⟨T, -, hnd, hlen⟩ := key (Fintype.card V)
  have := hnd.length_le_card
  omega

/-- Two loops, one with at most three edges outside the other: their paths are linked. -/
theorem IsLoop.linked_of_loops [DecidableEq V] {D E : SimpleGraph V} (hD : IsLoop D)
    (hE : IsLoop E) (hDG : D ≤ G) (hEG : E ≤ G) {l m : List V} (hl : IsHamPath D l)
    (hm : IsHamPath E m) {S : Finset (Sym2 V)} (h3 : S.card ≤ 3)
    (hS : ∀ e ∈ D.edgeSet, e ∉ E.edgeSet → e ∈ S) : Linked G l m := by
  classical
  have hlG : IsHamPath G l := ⟨hl.1, hl.2.1, hl.2.2.imp fun _ _ h => hDG h⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hD.endsJoined hl
  obtain ⟨F, hFD, -, -, hFe⟩ := exists_isLoop hl ⟨a, b, ha, hb, hab⟩ (hD.three_le hl)
  have hcount : joints E l + off E b a ≤ 3 := by
    rw [← countP_cycleEdges ha hb, countP_eq_length_filter, ← toFinset_card_of_nodup
      ((nodup_cycleEdges hl ⟨a, b, ha, hb, hab⟩ (hD.three_le hl)).filter _)]
    refine (Finset.card_le_card fun e he => ?_).trans h3
    simp only [mem_toFinset, mem_filter, ← hFe] at he
    exact hS e (edgeSet_mono hFD he.1) (by simpa using he.2)
  rcases Nat.eq_zero_or_pos (joints E l) with h0 | h0
  · exact loopsLinked_two.linked hE hEG hlG (by omega) hm
  · obtain ⟨l', h1, h2⟩ := exists_linked_turn hlG ha hb (hDG hab) h0
    exact h1.trans (loopsLinked_two.linked hE hEG (h1.isHamPath hlG) (by omega) hm)

namespace IsLadder

/-! ### Rails that form one ring, or two -/

theorem reachable_map (h : IsLadder G R ρ) {v w : V} (hvw : R.Reachable v w) :
    R.Reachable (ρ v) (ρ w) := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact Reachable.refl _
  | cons hab _ ih => exact (h.rail hab).reachable.trans ih

theorem cover (h : IsLadder G R ρ) (hG : G.Connected) (a v : V) :
    R.Reachable a v ∨ R.Reachable (ρ a) v := by
  obtain ⟨p⟩ := hG.preconnected v a
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons u v a hab _ ih =>
    rcases (h.adj _ _).mp hab with h1 | rfl
    · exact ih.imp (·.trans h1.symm.reachable) (·.trans h1.symm.reachable)
    · rcases ih with h2 | h2
      · have := h.reachable_map h2
        rw [h.invol] at this
        exact Or.inr this
      · have := h.reachable_map h2
        rw [h.invol, h.invol] at this
        exact Or.inl this

/-- Both rings of rails joined into one: without the rail `a b` and its image, with the rungs at
their ends. -/
def joined (h : IsLadder G R ρ) (a b : V) : SimpleGraph V where
  Adj v w := (R.Adj v w ∧ s(v, w) ≠ s(a, b) ∧ s(v, w) ≠ s(ρ a, ρ b)) ∨
    (w = ρ v ∧ (v = a ∨ v = b ∨ v = ρ a ∨ v = ρ b))
  symm := ⟨fun v w => by
    rintro (⟨h1, h2, h3⟩ | ⟨rfl, h1⟩)
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    · refine Or.inr ⟨(h.invol v).symm, ?_⟩
      rcases h1 with rfl | rfl | rfl | rfl <;> simp [h.invol]⟩
  loopless := ⟨fun v => by
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h1.ne rfl
    · exact h.ne v h1.symm⟩

theorem joined_comm (h : IsLadder G R ρ) (a b : V) : h.joined a b = h.joined b a := by
  ext v w
  simp only [joined, Sym2.eq_swap (a := a), Sym2.eq_swap (a := ρ a)]
  tauto

theorem joined_map (h : IsLadder G R ρ) (a b : V) : h.joined (ρ a) (ρ b) = h.joined a b := by
  ext v w
  simp only [joined, h.invol]
  tauto

theorem joined_le (h : IsLadder G R ρ) (a b : V) : h.joined a b ≤ G := by
  rintro v w (h1 | h1)
  · exact (h.adj _ _).mpr (Or.inl h1.1)
  · exact (h.adj _ _).mpr (Or.inr h1.1)

theorem isLoop_joined [Finite V] (h : IsLadder G R ρ) (hG : G.Connected)
    (hd : ∀ v, ¬R.Reachable v (ρ v)) {a b : V} (hab : R.Adj a b) : IsLoop (h.joined a b) := by
  have side : ∀ {a b : V}, R.Adj a b → (h.joined a b).Reachable a b := by
    intro a b hab
    have h1 := IsCycles.reachable_deleteEdges hab fun v _ => h.two v
    have h2 : ∀ {u v : V}, (R.deleteEdges {s(a, b)}).Walk u v → R.Reachable a u →
        (h.joined a b).Reachable u v := by
      intro u v p
      induction p with
      | nil => exact fun _ => Reachable.refl _
      | @cons u v w huv _ ih =>
        intro hu
        rw [deleteEdges_adj] at huv
        refine Reachable.trans (Adj.reachable (Or.inl ⟨huv.1, by simpa using huv.2, fun e => ?_⟩))
          (ih (hu.trans huv.1.reachable))
        rcases Sym2.eq_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hd a hu
        · exact hd b (hab.symm.reachable.trans hu)
    obtain ⟨p⟩ := h1
    exact h2 p (Reachable.refl _)
  have side' : (h.joined a b).Reachable (ρ a) (ρ b) := by
    have := side (h.rail hab)
    rwa [h.joined_map] at this
  have rails : ∀ {v w : V}, R.Reachable v w → (h.joined a b).Reachable v w := by
    rintro v w ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons u v w huv _ ih =>
      refine Reachable.trans ?_ ih
      by_cases h1 : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact side hab
        · exact (side hab).symm
      by_cases h2 : s(u, v) = s(ρ a, ρ b)
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact side'
        · exact side'.symm
      · exact Adj.reachable (Or.inl ⟨huv, h1, h2⟩)
  have rung : (h.joined a b).Reachable a (ρ a) := Adj.reachable (Or.inr ⟨rfl, Or.inl rfl⟩)
  have all : ∀ v, (h.joined a b).Reachable a v := fun v =>
    (h.cover hG a v).elim rails fun hv => rung.trans (rails hv)
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨a, all⟩, fun v => ?_⟩
  have corner : ∀ {a b : V}, R.Adj a b → ((h.joined a b).neighborSet a).ncard = 2 := by
    intro a b hab
    obtain ⟨z, hz, haz, hall⟩ := h.exists_other hab
    refine Set.ncard_eq_two.mpr ⟨z, ρ a, fun e => h.not_rail a (e ▸ haz), ?_⟩
    ext k
    simp only [mem_neighborSet, joined, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, -⟩)
      · rcases hall k ((h.adj _ _).mpr (Or.inl h1)) with rfl | e | e
        · exact absurd rfl h2
        · exact Or.inl e
        · exact Or.inr e
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · refine Or.inl ⟨haz, fun e => hz (Sym2.congr_right.mp e), fun e => ?_⟩
        rcases Sym2.eq_iff.mp e with ⟨e, -⟩ | ⟨e, -⟩
        · exact h.ne a e.symm
        · exact h.not_rail b (e ▸ hab.symm)
      · simp
  by_cases hv : v = a ∨ v = b ∨ v = ρ a ∨ v = ρ b
  · rcases hv with rfl | rfl | rfl | rfl
    · exact corner hab
    · rw [h.joined_comm]; exact corner hab.symm
    · rw [← h.joined_map]; exact corner (h.rail hab)
    · rw [← h.joined_map, h.joined_comm]; exact corner (h.rail hab.symm)
  · rw [← h.two v]
    congr 1
    ext k
    simp only [mem_neighborSet, joined, hv, and_false, or_false, and_iff_left_iff_imp]
    push Not at hv
    intro _
    constructor <;> intro e <;> rcases Sym2.eq_iff.mp e with ⟨e, -⟩ | ⟨e, -⟩ <;> tauto

/-- The rings joined at two rails that meet: their paths are linked. -/
theorem linked_joined [Finite V] (h : IsLadder G R ρ) (hG : G.Connected)
    (hd : ∀ v, ¬R.Reachable v (ρ v)) {y b c : V} (hb : R.Adj y b) (hc : R.Adj y c) {l m : List V}
    (hl : IsHamPath (h.joined y b) l) (hm : IsHamPath (h.joined y c) m) : Linked G l m := by
  classical
  refine IsLoop.linked_of_loops (h.isLoop_joined hG hd hb) (h.isLoop_joined hG hd hc)
    (h.joined_le _ _) (h.joined_le _ _) hl hm
    (S := {s(y, c), s(ρ y, ρ c), s(b, ρ b)}) Finset.card_le_three ?_
  intro e
  induction e using Sym2.ind with | _ u v => ?_
  simp only [mem_edgeSet, joined, Finset.mem_insert, Finset.mem_singleton]
  rintro (⟨h1, h2, h3⟩ | ⟨rfl, h1⟩) hn
  · tauto
  · rcases h1 with rfl | rfl | rfl | rfl
    · exact absurd (Or.inr ⟨rfl, Or.inl rfl⟩) hn
    · simp
    · exact absurd (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩) hn
    · rw [h.invol]; simp [Sym2.eq_swap]

/-- **Ladders.** Backbites link all rows of a ladder, whether its rails form one ring or two. -/
theorem backbiteLinked (h : IsLadder G R ρ) : BackbiteLinked G := by
  classical
  intro l m hl hm
  rcases eq_or_ne l [] with rfl | hne
  · have := hl.length_eq hm
    rw [length_nil] at this
    rw [length_eq_zero_iff.mp this.symm]
    exact Relation.ReflTransGen.refl
  have hne' : m ≠ [] := by
    rintro rfl
    exact hne (length_eq_zero_iff.mp (hl.length_eq hm))
  have : Finite V := (Fintype.ofList l hl.2.1).finite
  have hRG : R ≤ G := fun v w hvw => (h.adj v w).mpr (Or.inl hvw)
  have hG : G.Connected := by
    have key : ∀ {t : List V} {a : V}, (a :: t).IsChain G.Adj → ∀ v ∈ a :: t, G.Reachable a v := by
      intro t
      induction t with
      | nil => intro a _ v hv; rw [mem_singleton.mp hv]
      | cons b t ih =>
        intro a hc v hv
        obtain ⟨h1, h2⟩ := isChain_cons_cons.mp hc
        rcases mem_cons.mp hv with rfl | hv
        · exact Reachable.refl _
        · exact h1.reachable.trans (ih h2 v hv)
    obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil hne
    exact connected_iff_exists_forall_reachable _ |>.mpr ⟨a, fun v => key hl.2.2 v (hl.2.1 v)⟩
  by_cases hd : ∀ v, ¬R.Reachable v (ρ v)
  · -- two rings
    have hE : ∀ {a b : V}, R.Adj a b → ∃ p, IsHamPath (h.joined a b) p := fun hab =>
      (h.isLoop_joined hG hd hab).exists_isHamPath
    have nbr : ∀ v, ∃ w, R.Adj v w := fun v =>
      Set.nonempty_of_ncard_ne_zero (s := R.neighborSet v) (by rw [h.two v]; decide)
    have one : ∀ {l : List V}, IsHamPath G l → l ≠ [] → ∃ y, ∀ b, R.Adj y b →
        ∀ p, IsHamPath (h.joined y b) p → Linked G l p := by
      intro l hl hne
      obtain ⟨l', y, h1, h2⟩ := h.exists_oneRung hl hne
      refine ⟨y, fun b hb p hp => h1.trans ?_⟩
      have hl' := h1.isHamPath hl
      refine loopsLinked_two.linked (h.isLoop_joined hG hd hb) (h.joined_le _ _) hl' ?_ hp
      refine (joints_le_card h2 hl'.1 (S := {s(y, b), s(ρ y, ρ b)}) ?_).trans Finset.card_le_two
      rintro u - v - (h3 | ⟨rfl, rfl⟩) hn
      · simp only [joined] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · exact absurd (Or.inr ⟨rfl, Or.inl rfl⟩) hn
    obtain ⟨y, hy⟩ := one hl hne
    obtain ⟨z, hz⟩ := one hm hne'
    obtain ⟨b, hb⟩ := nbr y
    obtain ⟨p, hp⟩ := hE hb
    have all : ∀ {u v : V}, G.Reachable u v →
        (∀ c, R.Adj u c → ∀ q, IsHamPath (h.joined u c) q → Linked G p q) →
        ∀ c, R.Adj v c → ∀ q, IsHamPath (h.joined v c) q → Linked G p q := by
      rintro u v ⟨w⟩
      induction w with
      | nil => exact id
      | @cons u v w huv _ ih =>
        refine fun hu => ih fun c hc q hq => ?_
        rcases (h.adj _ _).mp huv with h1 | rfl
        · obtain ⟨r, hr⟩ := hE h1
          exact (hu v h1 r hr).trans
            (h.linked_joined hG hd h1.symm hc (by rwa [h.joined_comm]) hq)
        · refine hu (ρ c) (by simpa [h.invol] using h.rail hc) q ?_
          rwa [← h.joined_map, h.invol]
    obtain ⟨c, hc⟩ := nbr z
    obtain ⟨q, hq⟩ := hE hc
    have h1 := all (hG.preconnected y z)
      (fun c hc q hq => h.linked_joined hG hd hb hc hp hq) c hc q hq
    exact ((hy b hb p hp).trans h1).trans ((hz c hc q hq).symm hm)
  · -- one ring
    push Not at hd
    obtain ⟨a, ha⟩ := hd
    have all : ∀ v, R.Reachable a v := fun v => (h.cover hG a v).elim id ha.trans
    have hR : IsLoop R := ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨a, all⟩, h.two⟩
    obtain ⟨p, hp⟩ := hR.exists_isHamPath
    have one : ∀ {l : List V}, IsHamPath G l → l ≠ [] → Linked G l p := by
      intro l hl hne
      obtain ⟨l', y, h1, h2⟩ := h.exists_oneRung hl hne
      have hl' := h1.isHamPath hl
      refine h1.trans (loopsLinked_two.linked hR hRG hl' ?_ hp)
      refine (joints_le_card h2 hl'.1 (S := {s(y, ρ y)}) ?_).trans (by simp)
      rintro u - v - (h3 | ⟨rfl, rfl⟩) hn
      · exact absurd h3 hn
      · simp
    exact (one hl hne).trans ((one hm hne').symm hm)

end IsLadder

/-- **One step is half the octave.** Let notes move by a step `a` or by a half octave `m`, with
`2 m = 0`, `m ≠ 0` and `2 a ≠ 0`, in any commutative group: then backbites link all rows. -/
theorem backbiteLinked_circulantGraph_half {A : Type*} [AddCommGroup A] {a m : A}
    (ha : a + a ≠ 0) (hm : m + m = 0) (hm0 : m ≠ 0) :
    BackbiteLinked (circulantGraph ({a, m} : Set A)) := by
  have hneg : -m = m := neg_eq_of_add_eq_zero_left hm
  have hR : ∀ v w : A, (circulantGraph ({a} : Set A)).Adj v w ↔ w = v + a ∨ w = v - a := by
    intro v w
    simp only [circulantGraph, fromRel_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · right; rw [← h]; abel
      · left; rw [← h]; abel
    · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      rintro (rfl | rfl) <;> simp [ha0, eq_sub_iff_add_eq]
  refine IsLadder.backbiteLinked (R := circulantGraph ({a} : Set A)) (ρ := fun v => v + m)
    ⟨fun v => ?_, fun v => by rw [add_assoc, hm, add_zero], fun {v w} h => ?_, fun v h => ?_,
      fun v => by simpa using hm0, fun v w => ?_⟩
  · refine Set.ncard_eq_two.mpr ⟨v + a, v - a, fun h => ha ?_, by ext w; exact hR v w⟩
    have : a = -a := by simpa [sub_eq_add_neg] using h
    nth_rw 1 [this]
    simp
  · rw [hR] at h ⊢
    rcases h with rfl | rfl
    · left; abel
    · right; abel
  · rw [hR] at h
    rcases h with h | h
    · rw [add_left_cancel h] at hm; exact ha hm
    · rw [sub_eq_add_neg] at h
      rw [add_left_cancel h] at hm
      exact ha (neg_eq_zero.mp (by rw [neg_add, hm]))
  · rw [hR]
    simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e1 : v - w = m ↔ w = v + m := by
      rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, sub_eq_add_neg, hneg, eq_comm]
    have e2 : w - v = m ↔ w = v + m := sub_eq_iff_eq_add'
    have e3 : v - w = a ↔ w = v - a := by rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
    have e4 : w - v = a ↔ w = v + a := sub_eq_iff_eq_add'
    rw [e1, e2, e3, e4]
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    constructor
    · tauto
    · intro h
      refine ⟨?_, by tauto⟩
      rintro rfl
      simp [ha0, hm0, eq_sub_iff_add_eq] at h

/-- On `2 m` notes, `m ≥ 1`: every step `a` that is neither `0` nor the half octave. -/
theorem backbiteLinked_zmod_half {m : ℕ} (hm : 1 ≤ m) {a : ZMod (2 * m)} (ha : a + a ≠ 0) :
    BackbiteLinked (circulantGraph ({a, (m : ZMod (2 * m))} : Set (ZMod (2 * m)))) := by
  refine backbiteLinked_circulantGraph_half ha ?_ ?_
  · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

end Backbite
