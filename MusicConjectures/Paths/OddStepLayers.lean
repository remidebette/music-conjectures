module

public import MusicConjectures.Paths.ThreeLayers
public import MusicConjectures.Paths.OneEvenStep

/-!
# Layers with six neighbours at odd steps: one exchange more

`x` layers of `N` places, `N` even. In a layer each place has the six neighbours `±a`, `±b`, `±c`,
where `a`, `b` and `c` are odd numbers. A steep step goes up from each layer to the next, and from
the last one to the first with a shift of `s` places, `s` even. The steep steps alone make
`k = gcd s N` tours.

As in `ThreeLayers.lean`, a layer splits into three tours, and in each gap between two layers each
tour exchanges one pair of edges with the steep tours, so that all are joined. But if `x` is odd,
the parity of the places forbids that the steep steps end as one tour. The remedy is one exchange
more, for the first tour, from the last layer back to the first: it is at an edge that this tour
runs the same way in both places, and it joins the two steep tours that are left.

* **`LayerStages.Stock.OpenIn.isHamiltonDecomposableInto_wrap`**: exchanges in the gaps that leave
  two steep tours, and one more in the last gap that joins them, give four Hamilton cycles.
* `LayerStages.SettlesOdd N`: this for all odd `a`, `b`, `c` that reach the whole layer, all even
  `s` and all odd `x` with `k ≤ 3 x - 2`.
* `LayerStages.settlesOdd_of`: it follows from a list that the kernel checks. For `N` from 12 to 28
  the lists are in `OddStepLayers12To24.lean` and `OddStepLayers26To28.lean`. A search found them
  (`scripts/alspach_odd_step_layers.py`): one certificate for each choice of steps up to a unit and
  each `k`, whatever the shift is.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers TourDirection

/-! ### One exchange more, in the last gap -/

namespace Stock

variable {T : Type*} [AddCommGroup T] {c : ℕ → T} {k : ℕ} {K : Stock (k + 1)} {add : ℕ → ℕ → ℕ}

/-- The exchange `x` can be made from the last layer to the first, and leaves one steep tour. The
first tour of the layer passes `x` and its copy moved by the shift the same way round. -/
def wrapOk (K : Stock (k + 1)) (add : ℕ → ℕ → ℕ) (x : ℕ × ℕ) : Bool :=
  (turns (K.list 0)).any (fun y => Nat.beq x.1 y.1 && Nat.beq x.2 y.2) &&
  (turns (K.list 0)).any (fun y => Nat.beq (add x.1 K.s) y.1 && Nat.beq (add x.2 K.s) y.2) &&
  !alike ((K.base.getLastD []).getD 0 (0, 0)) x && !alike ((K.block.getLastD []).getD 0 (0, 0)) x &&
  !alike (add x.1 K.s, add x.2 K.s) ((K.base.getD 0 []).getD 0 (0, 0)) &&
  (capFast (2 * K.N) K.M (K.N + x.1) (K.N + x.2)).any (closesAll K.N add K.s)

/-- The exchanges of the gaps, and `x` in the last one. -/
def wrapTable (K : Stock (k + 1)) (c : ℕ → T) (j : ℕ) (x : ℕ × ℕ) (r : Fin (k + 1)) (g : ℕ) :
    Option (T × T) :=
  if g = (K.gaps j).length then if r = 0 then some (note c x) else none
  else table c (K.gaps j) r g

omit [AddCommGroup T] in
theorem dir_of_turn (h : K.OpenIn add) {x : ℕ × ℕ} {r : ℕ} (hr : r < k + 1)
    (hx : (turns (K.list r)).any (fun y => Nat.beq x.1 y.1 && Nat.beq x.2 y.2) = true) :
    Dir (K.run c r) K.N (c x.1) (c x.2) ∧ among (K.list r) x = true := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.1 hx
  simp only [Bool.and_eq_true, nat_beq] at e
  obtain rfl : x = y := Prod.ext e.1 e.2
  refine ⟨?_, List.any_eq_true.2 ⟨x, hy, by simp [alike]⟩⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_turns.1 hy
  rw [h.length_list hr] at hi h2
  exact ⟨i, hi, by rw [run, Nat.mod_eq_of_lt hi, h1], by rw [run, h2]⟩

omit [AddCommGroup T] in
theorem gaps_ends (h : K.OpenIn add) (j : ℕ) : (K.gaps j)[0]? = K.base[0]? ∧
    ((K.gaps j).getLast? = K.base.getLast? ∨ (K.gaps j).getLast? = K.block.getLast?) := by
  have b := h.2.1
  have l := h.2.2.1
  induction j with
  | zero => exact ⟨rfl, Or.inl rfl⟩
  | succ j ih =>
    have : 0 < (K.gaps j).length := by rw [h.length_gaps j]; omega
    refine ⟨by rw [gaps, List.getElem?_append_left this, ih.1], Or.inr ?_⟩
    rw [gaps, List.getLast?_append]
    obtain ⟨y, z, e⟩ := List.length_eq_two.1 l
    simp [e]

/-- **A certificate with one exchange more in the last gap** gives one Hamilton cycle more than the
layers have, on an odd number of layers. -/
theorem OpenIn.isHamiltonDecomposableInto_wrap (h : K.OpenIn add) (hc : Coding T K.N add c) (j : ℕ)
    (even : K.base.length % 2 = 0) {x : ℕ × ℕ} (hx : K.wrapOk add x = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {t | ∃ d ∈ K.steps, t = c d}) (K.base.length + 2 * j + 1) ⊔
        steep (Equiv.addRight (c K.s)) (K.base.length + 2 * j + 1)) (k + 1 + 1) := by
  classical
  have : NeZero K.N := ⟨by have := h.three_le; omega⟩
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; exact NeZero.ne _)
  have len := h.length_gaps j
  have b1 := h.2.1
  simp only [wrapOk, Bool.and_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := hx
  obtain ⟨d1, a1⟩ := dir_of_turn (c := c) h (Nat.succ_pos k) x1
  obtain ⟨d2, a2⟩ := dir_of_turn (c := c) (x := (add x.1 K.s, add x.2 K.s)) h (Nat.succ_pos k) x2
  simp only [hc.map_add] at d2
  have low : ∀ {y : ℕ × ℕ}, among (K.list 0) y = true → y.1 < K.N ∧ y.2 < K.N := fun {y} hy => by
    rw [← Prod.mk.eta (p := y), among_iff, h.length_list (Nat.succ_pos k)] at hy
    obtain ⟨i, hi, hy⟩ := hy
    have b1 := (h.run_spec hc (Nat.succ_pos k) hi).2.1
    have b2 := (h.run_spec hc (Nat.succ_pos k) (Nat.mod_lt (i + 1) (by omega : 0 < K.N))).2.1
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at b1 <;> rw [h2] at b2
    exacts [⟨b1, b2⟩, ⟨b2, b1⟩]
  have lx := low a1
  have F := h.fit hc j
  have tab : ∀ r g, g ≠ (K.gaps j).length → K.wrapTable c j x r g = table c (K.gaps j) r g :=
    fun r g hg => ite_eq_right hg
  have top : ∀ r, K.wrapTable c j x r (K.gaps j).length = if r = 0 then some (note c x) else none :=
    fun r => ite_eq_left rfl
  have top' : ∀ {r p q}, K.wrapTable c j x r (K.gaps j).length = some (p, q) →
      r = 0 ∧ p = c x.1 ∧ q = c x.2 := fun {r p q} e => by
    rw [top] at e
    split_ifs at e with hr
    exact ⟨hr, (Prod.mk.inj (Option.some.inj e)).1.symm, (Prod.mk.inj (Option.some.inj e)).2.symm⟩
  obtain ⟨start, last⟩ := gaps_ends h j
  have fit : Fit (K.tour c) (K.gaps j).length ∅ (K.wrapTable c j x) := by
    refine ⟨fun {r g p q} e => ?_, fun {r g p q} e => ?_, fun {r r' g p q p' q'} hr e e' => ?_,
      fun {r g p q p' q'} e e' => ?_, by simp⟩
    · by_cases hg : g = (K.gaps j).length
      · exact hg.le
      · exact F.small ((tab _ _ hg).symm.trans e)
    · by_cases hg : g = (K.gaps j).length
      · subst hg
        obtain ⟨rfl, rfl, rfl⟩ := top' e
        exact h.adj_of_among hc a1
      · exact F.adj ((tab _ _ hg).symm.trans e)
    · by_cases hg : g = (K.gaps j).length
      · subst hg
        exact absurd ((top' e).1.trans (top' e').1.symm) hr
      · exact F.apart hr ((tab _ _ hg).symm.trans e) ((tab _ _ hg).symm.trans e')
    · by_cases hg : g + 1 = (K.gaps j).length
      · rw [hg] at e'
        obtain ⟨rfl, rfl, rfl⟩ := top' e'
        rw [tab _ _ (by omega)] at e
        obtain ⟨hg', rfl, rfl⟩ := table_some e
        intro e3
        have l1 := (h.gap hc (List.getElem_mem hg')).2.1 0 (Nat.succ_pos k)
        have e4 := sameEdge_of hc l1.1 lx e3
        rw [← alike_eq] at e4
        have e5 : (K.gaps j).getLast? = some (K.gaps j)[g] := by
          rw [List.getLast?_eq_getElem?, show (K.gaps j).length - 1 = g by omega]
          simp [hg']
        rw [e5] at last
        rcases last with last | last
        · rw [List.getLastD_eq_getLast?, ← last] at x3
          exact absurd (e4.symm.trans x3) (by simp)
        · rw [List.getLastD_eq_getLast?, ← last] at x4
          exact absurd (e4.symm.trans x4) (by simp)
      · by_cases hg' : g = (K.gaps j).length
        · obtain ⟨h5, -⟩ := table_some ((tab _ _ hg).symm.trans e')
          omega
        · exact F.turn ((tab _ _ hg').symm.trans e) ((tab _ _ hg).symm.trans e')
  have tied : Tied (K.gaps j).length (c K.s) (K.wrapTable c j x) := by
    intro F' L
    -- the first layer once more, above the last
    let F₂ : ℕ → T → Bool := fun g t =>
      if g = (K.gaps j).length + 1 then F' 0 (t + c K.s) else F' g t
    have f0 : ∀ g ≤ (K.gaps j).length, F₂ g = F' g := fun g hg => by
      funext t; exact ite_eq_right (by omega)
    have f1 : ∀ t, F₂ ((K.gaps j).length + 1) t = F' 0 (t + c K.s) := fun t => ite_eq_left rfl
    have E := h.ends hc j (F' := F₂) (fun g hg t ht => by
        rw [f0 g hg.le, f0 (g + 1) hg]
        exact L.vert g hg t fun r p q e => ht r p q (by rwa [tab _ _ hg.ne] at e))
      fun r g hg p q e => by
        rw [f0 g hg.le, f0 (g + 1) hg]
        exact L.pair r g hg p q (by rwa [tab _ _ hg.ne])
    obtain ⟨M', hM, cl⟩ := (Option.any_eq_true _ _).1 x6
    have w := L.wpair 0 _ _ ((top 0).trans (ite_eq_left rfl))
    have E' := E.gapAll (y := [x]) (M' := M') ⟨fun t ht hx' => ?_, fun y hy => ?_, fun y hy => ?_⟩
      (by
        have : x.1 ≠ x.2 := fun e =>
          (h.adj_of_among hc (r := (0 : Fin (k + 1))) (u := x.1) (v := x.2) a1).ne (congrArg c e)
        simp [spots, this]) (by simp [capAll, force_eq, hM])
    · have all := E'.closesAll hc.lt cl fun t ht => by
        rw [f1, f0 0 (Nat.zero_le _), hc.map_add]
      intro g hg t
      obtain ⟨a, ha, rfl⟩ := hc.surj t
      obtain ⟨z, hz, ez⟩ := hc.surj 0
      have e1 := all g (by omega) a ha
      have e2 := all 0 (by omega) z hz
      rw [f0 g hg] at e1
      rw [f0 0 (Nat.zero_le _)] at e2
      rw [e1, ← ez, f0 0 (Nat.zero_le _)]
      exact e2.symm
    · simp only [spots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hx'
      rw [f1, f0 _ le_rfl]
      refine L.wrap (c t) fun r p q e => ?_
      obtain ⟨-, rfl, rfl⟩ := top' e
      exact ⟨fun e => hx'.1 (hc.inj ht lx.1 e), fun e => hx'.2 (hc.inj ht lx.2 e)⟩
    · obtain rfl := List.mem_singleton.1 hy
      rw [f0 _ le_rfl]
      exact w.1
    · obtain rfl := List.mem_singleton.1 hy
      rw [f1, f1]
      exact w.2
  have := fit.state.isHamiltonDecomposableInto_many_wrap (h.isHamiltonianCycleSubgraph hc)
    (fun r r' hr => h.disjoint hc hr) (by omega) (by omega)
    (fun r g hg => by rw [tab _ _ hg.ne]; simp [table, hg]) (r₀ := 0) (u := c x.1) (v := c x.2)
    ((top 0).trans (ite_eq_left rfl)) (fun r hr => (top r).trans (ite_eq_right hr))
    (fun p q e e3 => by
      rw [tab _ _ (by omega)] at e
      obtain ⟨hg', rfl, rfl⟩ := table_some e
      have l1 := (h.gap hc (List.getElem_mem hg')).2.1 0 (Nat.succ_pos k)
      rw [← hc.map_add, ← hc.map_add] at e3
      have e4 := sameEdge_of hc (low a2) l1.1 e3
      have e5 : K.base.getD 0 [] = (K.gaps j)[0] := by
        rw [List.getD_eq_getElem?_getD, ← start]
        simp [hg']
      rw [← alike_eq] at e4
      change alike _ ((K.gaps j)[0].getD 0 (0, 0)) = true at e4
      rw [← e5] at e4
      exact absurd (e4.symm.trans x5) (by simp))
    (fit.state.one tied) (h.isRun hc 0) d1 d2
  rwa [h.sup hc, len] at this

end Stock

/-! ### Certificates -/

/-- The exchanges that join `k` steep tours, `k` even: the edges of the gaps of a base, those of a
block of two gaps, the ends of the strands after them, and edges for one exchange more in the last
gap: one of them serves for each shift. -/
structure EvenJoins where
  (k : ℕ)
  (base block : List (List (ℕ × ℕ)))
  (M : List ℕ)
  (last : List (ℕ × ℕ))

/-- Three odd steps, the three tours of a layer, and the exchanges for each number of tours. -/
structure OddStepLayer where
  (steps : List ℕ)
  (tours : List (List ℕ))
  (joins : List EvenJoins)

namespace OddStepLayer

/-- The certificate for the shift `s`. -/
def stock (G : OddStepLayer) (N : ℕ) (J : EvenJoins) (s : ℕ) : Stock 3 :=
  ⟨N, G.steps, s, G.tours, J.base, J.block, J.M⟩

/-- **What the kernel checks** of a choice of three steps: each even number of tours has its
exchanges, in as few layers as can be, and one more for each shift. -/
def ok (G : OddStepLayer) (N : ℕ) : Bool :=
  G.joins.all (fun J => decide ((G.stock N J 0).OpenIn fun a b => (a + b) % N) &&
    Nat.beq (J.base.length % 2) 0 &&
    (Nat.ble J.base.length 2 || Nat.blt (3 * J.base.length) (J.k + 4)) &&
    (List.range N).all fun s => !Nat.beq (Nat.gcd s N) J.k ||
      J.last.any ((G.stock N J s).wrapOk fun a b => (a + b) % N)) &&
  (List.range (N + 1)).all fun k => Nat.beq (k % 2) 1 || !Nat.beq (Nat.gcd k N) k ||
    G.joins.any fun J => Nat.beq J.k k

end OddStepLayer

/-- Every layer of `N` notes with six neighbours `±a`, `±b`, `±c` that reach all of it, `a`, `b` and
`c` odd, in an odd number `x ≥ 3` of layers with an even shift `s`. The steep steps alone make
`gcd s N` tours, at most `3 x - 2`. -/
def SettlesOdd (N : ℕ) : Prop :=
  ∀ a b c s x : ℕ, 3 ≤ x → Odd x → 0 < a → a < b → b < c → 2 * c < N →
    Nat.gcd (Nat.gcd (Nat.gcd a b) c) N = 1 → Odd a → Odd b → Odd c → Even s →
    Nat.gcd s N ≤ 3 * x - 2 →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 4

/-- Every choice of three odd steps is a multiple of one of the list. -/
def coveredOdd (N : ℕ) (L : List OddStepLayer) : Bool :=
  (List.range N).all fun c => Nat.ble N (2 * c) || Nat.beq (c % 2) 0 || (List.range c).all fun b =>
    Nat.beq (b % 2) 0 || (List.range b).all fun a => Nat.beq (a % 2) 0 ||
      !Nat.beq (Nat.gcd (Nat.gcd (Nat.gcd a b) c) N) 1 ||
      L.any fun G => (List.range N).any fun u =>
        Nat.beq (Nat.gcd u N) 1 && WindowTours.sameSteps N u [a, b, c] G.steps

theorem settlesOdd_of {N : ℕ} {L : List OddStepLayer} (hL : (L.all fun G => G.ok N) = true)
    (h : (Nat.beq (N % 2) 0 && coveredOdd N L) = true) : SettlesOdd N := by
  intro a b c s x hx ox ha hab hbc hc hg oa ob oc es few
  rw [Nat.odd_iff] at oa ob oc ox
  rw [Bool.and_eq_true, nat_beq] at h
  obtain ⟨eN, h⟩ := h
  have h := List.all_eq_true.1 h c (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq, nat_beq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) b (List.mem_range.2 hbc)
  simp only [Bool.or_eq_true, nat_beq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) a (List.mem_range.2 hab)
  simp only [hg, Nat.beq_refl, Bool.not_true, Bool.or_false, Bool.or_eq_true, nat_beq] at h
  obtain ⟨G, hG, h⟩ := List.any_eq_true.1 (h.resolve_left (by omega))
  obtain ⟨u, -, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, nat_beq] at h
  obtain ⟨cop, same⟩ := h
  have hN : 0 < N := by omega
  have ok := List.all_eq_true.1 hL G hG
  simp only [OddStepLayer.ok, Bool.and_eq_true] at ok
  obtain ⟨ok, full⟩ := ok
  have dv := Nat.gcd_dvd_right s N
  have ek : Nat.gcd s N % 2 = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_gcd es.two_dvd (Nat.dvd_of_mod_eq_zero eN))
  have full := List.all_eq_true.1 full (Nat.gcd s N)
    (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN dv)))
  simp only [Nat.gcd_eq_left dv, Nat.beq_refl, Bool.not_true, Bool.or_false, Bool.or_eq_true,
    nat_beq] at full
  obtain ⟨J, hJ, k⟩ := List.any_eq_true.1 (full.resolve_left (by omega))
  rw [nat_beq] at k
  have ok := List.all_eq_true.1 ok J hJ
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq, Bool.or_eq_true, Nat.ble_eq,
    Nat.blt] at ok
  obtain ⟨⟨⟨opn, even⟩, short⟩, shifts⟩ := ok
  have gu : Nat.gcd ((u * s) % N) N = Nat.gcd s N := by
    rw [(Nat.mod_modEq _ N).gcd_eq]
    exact Nat.Coprime.gcd_mul_left_cancel s cop
  have last := List.all_eq_true.1 shifts ((u * s) % N) (List.mem_range.2 (Nat.mod_lt _ hN))
  rw [gu, k, Nat.beq_refl, Bool.not_true, Bool.false_or] at last
  obtain ⟨y, -, wrap⟩ := List.any_eq_true.1 last
  have b1 := opn.2.1
  simp only [OddStepLayer.stock] at b1
  obtain ⟨j, rfl⟩ : ∃ j, x = J.base.length + 2 * j + 1 :=
    ⟨(x - (J.base.length + 1)) / 2, by omega⟩
  have : NeZero N := ⟨by omega⟩
  exact isHamiltonDecomposableInto_of_sameSteps cop same rfl
    (Stock.OpenIn.isHamiltonDecomposableInto_wrap (K := G.stock N J ((u * s) % N)) opn
      (coding_zmod N) j even wrap)

end LayerStages
