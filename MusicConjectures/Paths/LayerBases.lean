module

public import MusicConjectures.Paths.DoubleLayers

/-!
# Layers with few places: a pattern that repeats

`AnyLayers.lean`, `WrapLayers.lean` and `DoubleLayers.lean` need layers of 17 places to fill the
gaps that are left. For a layer with fewer places, this file starts from exchanges found by a
search and checked by the kernel.

Cut the steep tours along a strip of gaps. What is left are strands, and each has its two ends on
the first or on the last layer of the strip. A block of two gaps put on top of the strip may leave
the ends joined in the same pairs as before. Then it can be put on top again, as often as we like,
and the steep tours close in the same way.

* `Fit.state`, `State.one`: from a list of exchanged edges to the strands of `LayerStages.lean`.
* `Ends`, `Ends.grow`: how the ends of a strip are joined, and a strip put on top of another.
* `Cert`: a layer, its two tours, a base, a block of two gaps. `Cert.good`: what the kernel checks.
* `Cert.isHamiltonDecomposableInto`: three Hamilton cycles, for the layers of the base and any even
  number more.

`SmallLayers.lean` applies this to the layers of 5 to 16 places. The method is our own (see
`LayerStages.lean` for the construction it comes from).
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [DecidableEq T] {m : ℕ} {ι : Type*} {C : ι → SimpleGraph T} {B : Finset T}
  {e : ι → ℕ → Option (T × T)}

/-! ### From the exchanged edges to the state -/

omit [DecidableEq T] in
/-- What the edges exchanged must satisfy, without the strands (`State`). -/
structure Fit {ι : Type*} (C : ι → SimpleGraph T) (m : ℕ) (B : Finset T)
    (e : ι → ℕ → Option (T × T)) : Prop where
  small : ∀ {r g p q}, e r g = some (p, q) → g ≤ m
  adj : ∀ {r g p q}, e r g = some (p, q) → (C r).Adj p q
  apart : ∀ {r r' g p q p' q'}, r ≠ r' → e r g = some (p, q) → e r' g = some (p', q') →
    p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q'
  turn : ∀ {r g p q p' q'}, e r g = some (p, q) → e r (g + 1) = some (p', q') →
    s(p, q) ≠ s(p', q')
  first : ∀ {r p q}, e r 0 = some (p, q) → p ∈ B → q ∉ B

omit [DecidableEq T] in
theorem State.fit {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}
    (S : State C m B e σ) : Fit C m B e :=
  ⟨S.small, S.adj, S.apart, S.turn, S.first⟩

/-- The other end of an exchanged edge. -/
def mate (o : Option (T × T)) (t : T) : Option T :=
  o.bind fun x => if t = x.1 then some x.2 else if t = x.2 then some x.1 else none

theorem mate_left (p q : T) : mate (some (p, q)) p = some q := by simp [mate]

theorem mate_right (p q : T) : mate (some (p, q)) q = some p := by
  by_cases h : q = p <;> simp [mate, h]

theorem mate_none {o : Option (T × T)} {t : T} (h : ∀ p q, o = some (p, q) → t ≠ p ∧ t ≠ q) :
    mate o t = none := by
  rcases o with _ | ⟨p, q⟩
  · rfl
  · simp [mate, h p q rfl]

open Classical in
/-- The place joined to `t` in the gap `g`, if there is one. -/
noncomputable def mates (e : ι → ℕ → Option (T × T)) (g : ℕ) (t : T) : Option T :=
  if h : ∃ r, mate (e r g) t ≠ none then mate (e h.choose g) t else none

theorem Fit.mates_eq (H : Fit C m B e) {r : ι} {g : ℕ} {p q : T} (h : e r g = some (p, q)) :
    mates e g p = some q ∧ mates e g q = some p := by
  have key : ∀ t t', (t = p ∨ t = q) → mate (e r g) t = some t' → mates e g t = some t' := by
    intro t t' ht h1
    have ex : ∃ r, mate (e r g) t ≠ none := ⟨r, by simp [h1]⟩
    rw [mates, dite_eq_left ex]
    by_cases h2 : r = ex.choose
    · rw [← h2, h1]
    · exact absurd (mate_none fun p' q' h' => by
        have := H.apart h2 h h'
        rcases ht with rfl | rfl <;> tauto) ex.choose_spec
  exact ⟨key _ _ (Or.inl rfl) (by rw [h, mate_left]), key _ _ (Or.inr rfl) (by rw [h, mate_right])⟩

omit [DecidableEq T] in
theorem mates_none [DecidableEq T] {g : ℕ} {t : T}
    (h : ∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) : mates e g t = none :=
  dite_eq_right fun ⟨r, hr⟩ => hr (mate_none (h r))

/-- The strands after the exchanges at the edges `e`. -/
noncomputable def ofEdges (m : ℕ) (e : ι → ℕ → Option (T × T)) (a : (Fin (m + 1) × T) × Bool) :
    (Fin (m + 1) × T) × Bool :=
  (mates e a.1.1.val a.1.2).elim (a.1, !a.2) fun t => ((a.1.1, t), a.2)

theorem ofEdges_pt {g : ℕ} (hg : g ≤ m) (t : T) (β : Bool) : ofEdges m e (pt m g t, β) =
    (mates e g t).elim (pt m g t, !β) fun t' => (pt m g t', β) := by
  simp [ofEdges, pt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hg)]

theorem Fit.state (H : Fit C m B e) : State C m B e (ofEdges m e) := by
  have done : ∀ {r g p q}, e r g = some (p, q) → ∀ β,
      ofEdges m e (pt m g p, β) = (pt m g q, β) ∧ ofEdges m e (pt m g q, β) = (pt m g p, β) := by
    intro r g p q h β
    obtain ⟨h1, h2⟩ := H.mates_eq h
    rw [ofEdges_pt (H.small h), ofEdges_pt (H.small h), h1, h2]
    exact ⟨rfl, rfl⟩
  have whole : ∀ {g t}, g ≤ m → (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) →
      Whole (ofEdges m e) (pt m g t) := fun hg h β => by
    rw [ofEdges_pt hg, mates_none h]; rfl
  have or' : ∀ {g t}, g ≤ m → Whole (ofEdges m e) (pt m g t) ∨ ∃ t', t ≠ t' ∧ ∀ β,
      ofEdges m e (pt m g t, β) = (pt m g t', β) ∧
        ofEdges m e (pt m g t', β) = (pt m g t, β) := by
    intro g t hg
    by_cases h : ∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q
    · exact Or.inl (whole hg h)
    · push Not at h
      obtain ⟨r, p, q, h1, h2⟩ := h
      by_cases h3 : t = p
      · subst h3; exact Or.inr ⟨q, (H.adj h1).ne, done h1⟩
      · obtain rfl := h2 h3; exact Or.inr ⟨p, h3, fun β => (done h1 β).symm⟩
  refine ⟨⟨?_, ?_⟩, H.small, done, whole, H.adj,
    H.apart, H.turn, H.first⟩
  · rintro ⟨a, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases or' (t := t) hg with h | ⟨t', -, h⟩
    · rw [h, h, Bool.not_not]
    · rw [(h β).1, (h β).2]
  · rintro ⟨a, β⟩
    obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases or' (t := t) hg with h | ⟨t', ne, h⟩
    · rw [h]; simp
    · rw [(h β).1]
      intro h'
      exact ne ((pt_inj hg hg).1 (Prod.mk.inj h').1).2.symm

/-! ### One steep tour -/

variable [AddCommGroup T] {s : T}

omit [DecidableEq T] in
/-- `F` does not change along the steep tours. -/
structure Links (m : ℕ) (s : T) (e : ι → ℕ → Option (T × T)) (F : ℕ → T → Bool) : Prop where
  vert : ∀ g < m, ∀ t, (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) → F g t = F (g + 1) t
  pair : ∀ r, ∀ g < m, ∀ p q, e r g = some (p, q) → F g p = F g q ∧ F (g + 1) p = F (g + 1) q
  wrap : ∀ t, (∀ r p q, e r m = some (p, q) → t ≠ p ∧ t ≠ q) → F m t = F 0 (t + s)
  wpair : ∀ r p q, e r m = some (p, q) → F m p = F m q ∧ F 0 (p + s) = F 0 (q + s)

omit [DecidableEq T] in
/-- There is one steep tour. -/
def Tied (m : ℕ) (s : T) (e : ι → ℕ → Option (T × T)) : Prop :=
  ∀ F, Links m s e F → ∀ i ≤ m, ∀ t, F i t = F 0 0

variable {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}

omit [DecidableEq T] in
theorem State.tied (S : State C m B e σ) (h1 : One (up m s) σ) : Tied m s e := fun F L _ hi t =>
  S.const h1 F L.vert L.pair L.wrap L.wpair hi t

omit [DecidableEq T] in
theorem State.one (S : State C m B e σ) (ht : Tied m s e) : One (up m s) σ := by
  intro P hP
  have t1 : ∀ g < m, ∀ t, P (pt m (g + 1) t, false) = P (pt m g t, true) := fun g hg t => by
    rw [← up_pt hg s]; exact hP.1 (pt m g t, true)
  have t2 : ∀ t, P (pt m 0 (t + s), false) = P (pt m m t, true) := fun t => by
    rw [← up_last s]; exact hP.1 (pt m m t, true)
  have w : ∀ {g t}, g ≤ m → (∀ r p q, e r g = some (p, q) → t ≠ p ∧ t ≠ q) →
      P (pt m g t, true) = P (pt m g t, false) := fun {g t} hg h => by
    rw [← hP.2 (pt m g t, false), S.whole hg h]; rfl
  have d : ∀ {r g p q}, e r g = some (p, q) → ∀ β, P (pt m g p, β) = P (pt m g q, β) :=
    fun {r g p q} h β => by rw [← hP.2 (pt m g p, β), (S.done h β).1]
  have k := ht (fun g t => P (pt m g t, false)) ⟨fun g hg t h => by rw [t1 g hg, w hg.le h],
    fun r g hg p q h => ⟨d h _, by rw [t1 g hg, t1 g hg, d h]⟩,
    fun t h => by rw [t2, w le_rfl h],
    fun r p q h => ⟨d h _, by rw [t2, t2, d h]⟩⟩
  have k' : ∀ a : (Fin (m + 1) × T) × Bool, P a = P (pt m 0 0, false) := by
    rintro ⟨a, _ | _⟩ <;> obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    · exact k g hg t
    · rcases Nat.lt_or_ge g m with h | h
      · rw [← t1 g h]; exact k _ h t
      · obtain rfl : g = m := by omega
        rw [← t2]; exact k 0 (Nat.zero_le _) _
  exact fun a b => (k' a).trans (k' b).symm

/-! ### Three tours -/

variable {C : Bool → SimpleGraph T} {W : Option (T × T)} {e : Bool → ℕ → Option (T × T)}

omit [DecidableEq T] in
/-- Exchanges in all the gaps, and at `W` in the last one, that leave one steep tour. -/
structure Good (C : Bool → SimpleGraph T) (m : ℕ) (B : Finset T) (W : Option (T × T)) (s : T)
    (e : Bool → ℕ → Option (T × T)) : Prop where
  fit : Fit C m B e
  tied : Tied m s e
  full : ∀ r, ∀ g < m, e r g ≠ none
  last : e false m = W
  last' : e true m = none

omit [DecidableEq T] in
theorem Good.isHamiltonDecomposableInto [Finite T] {G : SimpleGraph T} (H : Good C m ∅ none s e)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hm : 2 ≤ m) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 := by
  classical
  exact H.fit.state.isHamiltonDecomposableInto hC hd (Or.inl hm) H.full
    (by rintro (_ | _); exacts [H.last, H.last']) (H.fit.state.one H.tied)

theorem Good.isHamiltonDecomposableInto_wrap [Finite T] {G : SimpleGraph T} {u v : T}
    {f : ℕ → T} {N : ℕ} (H : Good C m {u + s, v + s} (some (u, v)) s e)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : Disjoint (C false) (C true)) (hm : 2 ≤ m) (R : IsRun (C false) f N) (d1 : Dir f N u v)
    (d2 : m % 2 = 0 ∧ Dir f N (u + s) (v + s) ∨ m % 2 = 1 ∧ Dir f N (v + s) (u + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (C false ⊔ C true) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 3 :=
  H.fit.state.isHamiltonDecomposableInto_wrap hC hd (Or.inl hm) H.full H.last H.last'
    (H.fit.state.one H.tied) R d1 d2

end LayerStages

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

/-! ### Closed runs written as lists -/

/-- The graph of the steps of a closed run. -/
def runGraph {T : Type u} (f : ℕ → T) (N : ℕ) : SimpleGraph T where
  Adj t t' := t ≠ t' ∧ ∃ i < N, (t = f i ∧ t' = f (i + 1)) ∨ (t = f (i + 1) ∧ t' = f i)
  symm := ⟨fun _ _ ⟨h, i, hi, h'⟩ => ⟨h.symm, i, hi, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section run

variable {T : Type u} {f : ℕ → T} {N : ℕ} (hN : 3 ≤ N) (hf : ∀ i, f (i % N) = f i)
  (hs : ∀ t, ∃ i < N, f i = t) (hT : Nat.card T = N)
include hN hf hs hT

theorem run_inj {i j : ℕ} (h : f i = f j) : i % N = j % N := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite T
  have b : Function.Bijective fun i : Fin N => f i :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun t => by
      obtain ⟨i, hi, h⟩ := hs t; exact ⟨⟨i, hi⟩, h⟩, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hT]⟩
  have := b.1 (a₁ := ⟨i % N, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j % N, Nat.mod_lt _ (by omega)⟩)
    (by simpa only [hf] using h)
  exact congrArg Fin.val this

theorem run_ne (i : ℕ) : f i ≠ f (i + 1) := fun h => by
  have h := run_inj hN hf hs hT h
  have : (i + 1) % N = (i % N + 1) % N := by simp [Nat.add_mod]
  have h1 := Nat.mod_lt i (show 0 < N by omega)
  rcases Nat.lt_or_ge (i % N + 1) N with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at this; omega
  · rw [show i % N + 1 = N by omega, Nat.mod_self] at this; omega

theorem isRun_runGraph : IsRun (runGraph f N) f N := by
  have ne := run_ne hN hf hs hT
  refine ⟨by rw [← hf N, Nat.mod_self], ?_, ?_, ?_, ?_⟩
  · intro i j h1 h2 h3 h4 h
    have h := run_inj hN hf hs hT h
    rcases h2.eq_or_lt with rfl | h2 <;> rcases h4.eq_or_lt with rfl | h4
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h4] at h; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4] at h
  · intro t
    obtain ⟨i, hi, h⟩ := hs t
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨N, by omega, le_rfl, by rw [← hf N, Nat.mod_self, h]⟩
    · exact ⟨i, h0, hi.le, h⟩
  · intro i j hi hj h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
    · have := run_inj hN hf hs hT h
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    · have h1 := run_inj hN hf hs hT h1
      have h2 := run_inj hN hf hs hT h2
      rw [Nat.mod_eq_of_lt hi] at h1
      rw [Nat.mod_eq_of_lt hj] at h2
      rcases Nat.lt_or_ge (i + 1) N with h3 | h3 <;> rcases Nat.lt_or_ge (j + 1) N with h4 | h4
      · rw [Nat.mod_eq_of_lt h3] at h2; rw [Nat.mod_eq_of_lt h4] at h1; omega
      · rw [show j + 1 = N by omega, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt h3] at h2; omega
      · rw [show i + 1 = N by omega, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt h4] at h1; omega
      · omega
  · intro t t'
    constructor
    · rintro ⟨-, i, hi, h⟩
      exact ⟨i, hi, Sym2.eq_iff.2 h⟩
    · rintro ⟨i, hi, h⟩
      have h := Sym2.eq_iff.1 h
      refine ⟨?_, i, hi, h⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ne i, (ne i).symm]

theorem isHamiltonianCycleSubgraph_runGraph {G : SimpleGraph T}
    (hG : ∀ i < N, G.Adj (f i) (f (i + 1))) :
    PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (runGraph f N) := by
  have ne := run_ne hN hf hs hT
  have R := isRun_runGraph hN hf hs hT
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have step : ∀ i, (runGraph f N).Adj (f i) (f (i + 1)) := fun i => by
    refine ⟨ne i, i % N, Nat.mod_lt _ (by omega), Or.inl ⟨(hf i).symm, ?_⟩⟩
    rw [← hf (i + 1), ← hf (i % N + 1)]; simp [Nat.add_mod]
  have reach : ∀ i, (runGraph f N).Reachable (f 0) (f i) := by
    intro i
    induction i with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (step i).reachable
  have : Nonempty T := ⟨f 0⟩
  have conn : (runGraph f N).Connected := (connected_iff _).2 ⟨fun t t' => by
    obtain ⟨i, -, rfl⟩ := hs t
    obtain ⟨j, -, rfl⟩ := hs t'
    exact (reach i).symm.trans (reach j), this⟩
  refine PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
    ⟨‹_›, ‹_›, ⟨?_, fun t => ?_⟩, conn⟩
  · rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hG i hi, (hG i hi).symm]
  · obtain ⟨i, h1, h2, rfl⟩ := R.surj t
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : (runGraph f N).neighborSet (f (k + 1)) = {f k, f (k + 2)} := by
      ext t'
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, j, hj, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
        · have h := run_inj hN hf hs hT h
          right
          rw [← hf (j + 1), ← hf (k + 2), Nat.add_mod, ← h, ← Nat.add_mod]
        · have h := run_inj hN hf hs hT h
          left
          rw [← hf j, ← hf k]
          have h' : k ≡ j [MOD N] := Nat.ModEq.add_right_cancel' 1 h
          rw [h']
      · rintro (rfl | rfl)
        exacts [(step k).symm, step (k + 1)]
    rw [this, Set.encard_pair]
    · rfl
    intro h
    have h' : k + 0 ≡ k + 2 [MOD N] := run_inj hN hf hs hT h
    have := Nat.ModEq.add_left_cancel' k h'
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega

end run

/-! ### The ends of a strip -/

/-- The edges exchanged in one gap: one of the first tour, one of the second. -/
abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

/-- `t` is one of the four places of the gap. -/
def Gap.has (y : Gap) (t : ℕ) : Bool :=
  t == y.1.1 || t == y.1.2 || t == y.2.1 || t == y.2.2

section strip

variable (N : ℕ) [NeZero N] (F : ℕ → ℕ → Bool)

/-- `F` does not change along what is left of the steep steps in the gap `g`. -/
structure Along (g : ℕ) (y : Gap) : Prop where
  vert : ∀ t < N, y.has t = false → F g t = F (g + 1) t
  low : F g y.1.1 = F g y.1.2
  high : F (g + 1) y.1.1 = F (g + 1) y.1.2
  low' : F g y.2.1 = F g y.2.2
  high' : F (g + 1) y.2.1 = F (g + 1) y.2.2

/-- The ends of the strip of layers `0` to `m`: `N` below, `N` above. -/
def tip (N : ℕ) (F : ℕ → ℕ → Bool) (m i : ℕ) : Bool :=
  if i < N then F 0 i else F m (i - N)

/-- The end `i` is joined to the end `M i`, and every strand has an end. -/
structure Ends (m : ℕ) (M : List ℕ) : Prop where
  lt : ∀ i < 2 * N, M.getD i 0 < 2 * N
  pair : ∀ i < 2 * N, tip N F m i = tip N F m (M.getD i 0)
  cover : ∀ g ≤ m, ∀ t < N, ∃ i < 2 * N, F g t = tip N F m i

/-- The ends of a strip without gaps. -/
def straight (N : ℕ) : List ℕ := (List.range (2 * N)).map fun i => (i + N) % (2 * N)

theorem ends_straight : Ends N F 0 (straight N) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have get : ∀ i < 2 * N, (straight N).getD i 0 = (i + N) % (2 * N) := fun i hi => by
    simp [straight, hi]
  refine ⟨fun i hi => by rw [get i hi]; exact Nat.mod_lt _ (by omega), ?_, ?_⟩
  · intro i hi
    rw [get i hi]
    unfold tip
    rcases Nat.lt_or_ge i N with h | h
    · rw [Nat.mod_eq_of_lt (by omega), ite_eq_left h, ite_eq_right (by omega),
        Nat.add_sub_cancel]
    · rw [show i + N = (i - N) + 2 * N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro g hg t ht
    obtain rfl : g = 0 := by omega
    exact ⟨t, by omega, by simp [tip, ht]⟩

/-! ### Labels, and the ends joined gap by gap -/

/-- Give the same label to the two nodes of each pair in turn. -/
def merge : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], l => l
  | (u, v) :: E, l => merge E (l.map fun z => if z = l.getD u 0 then l.getD v 0 else z)

theorem merge_sound {n : ℕ} {f : ℕ → Bool} : ∀ (E : List (ℕ × ℕ)) (l : List ℕ), l.length = n →
    (∀ y ∈ E, y.1 < n ∧ y.2 < n) → (∀ y ∈ E, f y.1 = f y.2) →
    (∀ i < n, ∀ j < n, l.getD i 0 = l.getD j 0 → f i = f j) →
    ∀ i < n, ∀ j < n, (merge E l).getD i 0 = (merge E l).getD j 0 → f i = f j
  | [], _, _, _, _, h => h
  | (u, v) :: E, l, hl, hb, hf, h => by
    have hu := hb (u, v) (by simp)
    have hv := hf (u, v) (by simp)
    dsimp only at hu hv
    refine merge_sound E _ (by simpa using hl) (fun y hy => hb y (by simp [hy]))
      (fun y hy => hf y (by simp [hy])) ?_
    have get : ∀ i < n, (l.map fun z => if z = l.getD u 0 then l.getD v 0 else z).getD i 0 =
        if l.getD i 0 = l.getD u 0 then l.getD v 0 else l.getD i 0 := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi)]
    intro i hi j hj hij
    rw [get i hi, get j hj] at hij
    split_ifs at hij with h1 h2 h2
    · exact (h i hi u hu.1 h1).trans (h j hj u hu.1 h2).symm
    · exact (h i hi u hu.1 h1).trans (hv.trans (h v hu.2 j hj hij))
    · exact (h i hi v hu.2 hij).trans (hv.symm.trans (h j hj u hu.1 h2).symm)
    · exact h i hi j hj hij

theorem merge_range {n : ℕ} {f : ℕ → Bool} {E : List (ℕ × ℕ)}
    (hb : ∀ y ∈ E, y.1 < n ∧ y.2 < n) (hf : ∀ y ∈ E, f y.1 = f y.2) {i j : ℕ} (hi : i < n)
    (hj : j < n) (h : (merge E (List.range n)).getD i 0 = (merge E (List.range n)).getD j 0) :
    f i = f j :=
  merge_sound E _ (by simp) hb hf (fun i hi j hj h => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj,
      Option.getD_some] at h
    rw [h]) i hi j hj h

/-- The pairs of ends. -/
def endPairs (N : ℕ) (M : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * N)).map fun i => (i, M.getD i 0)

/-- All pairs are below `n`. -/
def below (n : ℕ) (E : List (ℕ × ℕ)) : Bool := E.all fun y => decide (y.1 < n) && decide (y.2 < n)

theorem below_iff {n : ℕ} {E : List (ℕ × ℕ)} :
    below n E = true ↔ ∀ y ∈ E, y.1 < n ∧ y.2 < n := by
  simp [below]

/-- The ends after an exchange at `a b` above: what was joined to `a` and to `b` is joined
together, and the new ends `a` and `b` too. -/
def capOne (n : ℕ) (M : List ℕ) (a b : ℕ) : List ℕ :=
  (List.range n).map fun i => if i = a then b else if i = b then a else
    if M.getD i 0 = a then M.getD b 0 else if M.getD i 0 = b then M.getD a 0 else M.getD i 0

/-- `a` and `b` are two ends, not joined to each other. -/
def capOk (n : ℕ) (M : List ℕ) (a b : ℕ) : Bool :=
  decide (a < n) && decide (b < n) && M.getD a 0 != a && M.getD a 0 != b && M.getD b 0 != a &&
    M.getD b 0 != b

theorem cap_sound {n a b : ℕ} {M : List ℕ} {G G' : ℕ → Bool} (h : capOk n M a b = true)
    (lt : ∀ i < n, M.getD i 0 < n) (pair : ∀ i < n, G i = G (M.getD i 0)) (hG : G a = G b)
    (hG' : G' a = G' b) (same : ∀ i < n, i ≠ a → i ≠ b → G' i = G i) :
    (∀ i < n, (capOne n M a b).getD i 0 < n) ∧
      (∀ i < n, G' i = G' ((capOne n M a b).getD i 0)) ∧ ∀ i < n, ∃ j < n, G i = G' j := by
  simp only [capOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have get : ∀ i < n, (capOne n M a b).getD i 0 = if i = a then b else if i = b then a else
      if M.getD i 0 = a then M.getD b 0 else if M.getD i 0 = b then M.getD a 0 else
        M.getD i 0 := fun i hi => by simp [capOne, hi]
  have sa := same _ (lt a ha) h1 h2
  have sb := same _ (lt b hb) h3 h4
  have pa := pair a ha
  have pb := pair b hb
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [get i hi]
    split_ifs
    exacts [hb, ha, lt b hb, lt a ha, lt i hi]
  · rw [get i hi]
    split_ifs with c1 c2 c3 c4
    · rw [c1, hG']
    · rw [c2, hG']
    · rw [same i hi c1 c2, pair i hi, c3, sb, ← pb, hG]
    · rw [same i hi c1 c2, pair i hi, c4, sa, ← pa, hG]
    · rw [same i hi c1 c2, same _ (lt i hi) c3 c4, pair i hi]
  · by_cases c1 : i = a
    · exact ⟨_, lt a ha, by rw [c1, sa, ← pa]⟩
    · by_cases c2 : i = b
      · exact ⟨_, lt b hb, by rw [c2, sb, ← pb]⟩
      · exact ⟨i, hi, (same i hi c1 c2).symm⟩

/-- The gaps `L` on top of ends joined as in `M` give ends joined as in `M'`. -/
def grows (N : ℕ) : List ℕ → List Gap → List ℕ → Bool
  | M, [], M' => M == M'
  | M, y :: L, M' => capOk (2 * N) M (N + y.1.1) (N + y.1.2) &&
      capOk (2 * N) (capOne (2 * N) M (N + y.1.1) (N + y.1.2)) (N + y.2.1) (N + y.2.2) &&
      grows N (capOne (2 * N) (capOne (2 * N) M (N + y.1.1) (N + y.1.2)) (N + y.2.1) (N + y.2.2))
        L M'

variable {N F}

/-- **One gap more.** -/
theorem Ends.gap {m : ℕ} {M : List ℕ} {y : Gap} (H : Ends N F m M) (A : Along N F m y)
    (ha : y.1.1 ≠ y.2.1 ∧ y.1.1 ≠ y.2.2 ∧ y.1.2 ≠ y.2.1 ∧ y.1.2 ≠ y.2.2)
    (h1 : capOk (2 * N) M (N + y.1.1) (N + y.1.2) = true)
    (h2 : capOk (2 * N) (capOne (2 * N) M (N + y.1.1) (N + y.1.2)) (N + y.2.1) (N + y.2.2)
      = true) :
    Ends N F (m + 1) (capOne (2 * N) (capOne (2 * N) M (N + y.1.1) (N + y.1.2)) (N + y.2.1)
      (N + y.2.2)) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have top : ∀ m t, tip N F m (N + t) = F m t := fun m t => by simp [tip]
  -- between the two exchanges
  let G : ℕ → Bool := fun i => if i = N + y.1.1 ∨ i = N + y.1.2 then tip N F (m + 1) i else
    tip N F m i
  have g1 : G (N + y.1.1) = F (m + 1) y.1.1 := by simp only [G, true_or, ite_true, top]
  have g2 : G (N + y.1.2) = F (m + 1) y.1.2 := by simp only [G, or_true, ite_true, top]
  have g0 : ∀ i, i ≠ N + y.1.1 → i ≠ N + y.1.2 → G i = tip N F m i := fun i n1 n2 => by
    simp only [G, n1, n2, or_self, ite_false]
  obtain ⟨l1, p1, c1⟩ := cap_sound (G := tip N F m) (G' := G) h1 H.lt H.pair
    (by rw [top, top]; exact A.low) (by rw [g1, g2]; exact A.high) fun i _ => g0 i
  obtain ⟨l2, p2, c2⟩ := cap_sound (G := G) (G' := tip N F (m + 1)) h2 l1 p1
    (by rw [g0 _ (by omega) (by omega), g0 _ (by omega) (by omega), top, top]; exact A.low')
    (by rw [top, top]; exact A.high') fun i hi n1 n2 => by
      by_cases n3 : i = N + y.1.1
      · rw [n3, g1, top]
      by_cases n4 : i = N + y.1.2
      · rw [n4, g2, top]
      rw [g0 i n3 n4]
      unfold tip
      split_ifs with h
      · rfl
      · refine (A.vert (i - N) (by omega) ?_).symm
        simp only [Gap.has, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
  refine ⟨l2, p2, fun g hg t ht => ?_⟩
  rcases Nat.lt_or_ge m g with h | h
  · obtain rfl : g = m + 1 := by omega
    exact ⟨N + t, by omega, by simp [top]⟩
  · obtain ⟨i, hi, e⟩ := H.cover g h t ht
    obtain ⟨i', hi', e'⟩ := c1 i hi
    obtain ⟨i'', hi'', e''⟩ := c2 i' hi'
    exact ⟨i'', hi'', by rw [e, e', e'']⟩

/-- **A strip on top of a strip.** -/
theorem Ends.grow {M' : List ℕ} : ∀ {L : List Gap} {m : ℕ} {M : List ℕ}, Ends N F m M →
    (∀ j (h : j < L.length), Along N F (m + j) L[j]) →
    (∀ y ∈ L, y.1.1 ≠ y.2.1 ∧ y.1.1 ≠ y.2.2 ∧ y.1.2 ≠ y.2.1 ∧ y.1.2 ≠ y.2.2) →
    grows N M L M' = true → Ends N F (m + L.length) M'
  | [], m, M, H, _, _, h => by
    obtain rfl : M = M' := by simpa [grows] using h
    exact H
  | y :: L, m, M, H, hL, ha, h => by
    simp only [grows, Bool.and_eq_true] at h
    have := Ends.grow (H.gap (hL 0 (by simp)) (ha y (by simp)) h.1.1 h.1.2)
      (fun j hj => by
        have := hL (j + 1) (by simpa using hj)
        rwa [show m + (j + 1) = m + 1 + j by omega] at this)
      (fun z hz => ha z (by simp [hz])) h.2
    rwa [List.length_cons, show m + (L.length + 1) = m + 1 + L.length by omega]

/-- The pairs of ends joined by the steps `a` from the last layer to the first, with an exchange at
`w` if there is one. -/
def wrapPairs (N : ℕ) (add : ℕ → ℕ → ℕ) (s : ℕ) : Option (ℕ × ℕ) → List (ℕ × ℕ)
  | none => (List.range N).map fun t => (N + t, add t s)
  | some (u, v) => ((List.range N).filter fun t => t != u && t != v).map
      (fun t => (N + t, add t s)) ++ [(N + u, N + v), (add u s, add v s)]

/-- The steep tours close to one. -/
def closes (N : ℕ) (add : ℕ → ℕ → ℕ) (s : ℕ) (M : List ℕ) (w : Option (ℕ × ℕ)) : Bool :=
  below (2 * N) (endPairs N M ++ wrapPairs N add s w) &&
    (List.range (2 * N)).all fun i =>
      (merge (endPairs N M ++ wrapPairs N add s w) (List.range (2 * N))).getD i 0 ==
        (merge (endPairs N M ++ wrapPairs N add s w) (List.range (2 * N))).getD 0 0

theorem Ends.closes {add : ℕ → ℕ → ℕ} (add_lt : ∀ a b, add a b < N)
    {m s : ℕ} {M : List ℕ} {w : Option (ℕ × ℕ)} (H : Ends N F m M)
    (h : closes N add s M w = true)
    (hw : ∀ t < N, (∀ u v, w = some (u, v) → t ≠ u ∧ t ≠ v) → F m t = F 0 (add t s))
    (hw' : ∀ u v, w = some (u, v) → u < N ∧ v < N ∧ F m u = F m v ∧
      F 0 (add u s) = F 0 (add v s)) :
    ∀ g ≤ m, ∀ t < N, F g t = F 0 0 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [LayerStages.closes, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨hb, h⟩ := h
  have hb := below_iff.1 hb
  have top : ∀ t < N, tip N F m (N + t) = F m t := fun t _ => by simp [tip]
  have bot : ∀ a b, tip N F m (add a b) = F 0 (add a b) := fun a b => by simp [tip, add_lt]
  have hf : ∀ y ∈ endPairs N M ++ wrapPairs N add s w, tip N F m y.1 = tip N F m y.2 := by
    intro y hy
    rcases List.mem_append.1 hy with h' | h'
    · simp only [endPairs, List.mem_map, List.mem_range] at h'
      obtain ⟨i, hi, rfl⟩ := h'
      exact H.pair i hi
    · rcases w with _ | ⟨u, v⟩
      · simp only [wrapPairs, List.mem_map, List.mem_range] at h'
        obtain ⟨t, ht, rfl⟩ := h'
        dsimp only; rw [top t ht, bot]; exact hw t ht (by simp)
      · obtain ⟨hu, hv, e1, e2⟩ := hw' u v rfl
        simp only [wrapPairs, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          Bool.and_eq_true, bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with ⟨t, ⟨ht, n1, n2⟩, rfl⟩ | rfl | rfl <;> dsimp only
        · rw [top t ht, bot]
          refine hw t ht fun u' v' h' => ?_
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
          exact ⟨n1, n2⟩
        · rwa [top u hu, top v hv]
        · rwa [bot, bot]
  have all : ∀ i < 2 * N, tip N F m i = F 0 0 := fun i hi => by
    rw [merge_range hb hf hi (by omega : 0 < 2 * N) (h i hi)]; simp [tip, hN]
  intro g hg t ht
  obtain ⟨i, hi, e⟩ := H.cover g hg t ht
  rw [e, all i hi]

end strip

/-! ### What the kernel checks -/

/-- `u v` is a step of the closed run `r`, in this direction. -/
def runs (N : ℕ) (r : List ℕ) (u v : ℕ) : Bool :=
  (List.range N).any fun i => r.getD i 0 == u && r.getD ((i + 1) % N) 0 == v

/-- `u v` is an edge of the closed run `r`. -/
def onRun (N : ℕ) (r : List ℕ) (u v : ℕ) : Bool := runs N r u v || runs N r v u

/-- The same edge of notes. -/
def sameEdge (x y : ℕ × ℕ) : Bool := x.1 == y.1 && x.2 == y.2 || x.1 == y.2 && x.2 == y.1

/-- The edges of the gap are on the two runs and do not touch. -/
def gapOk (N : ℕ) (r0 r1 : List ℕ) (y : Gap) : Bool :=
  decide (y.1.1 < N ∧ y.1.2 < N ∧ y.2.1 < N ∧ y.2.2 < N) && onRun N r0 y.1.1 y.1.2 &&
    onRun N r1 y.2.1 y.2.2 && y.1.1 != y.2.1 && y.1.1 != y.2.2 && y.1.2 != y.2.1 && y.1.2 != y.2.2

/-- Two gaps in a row: different edges for each run. -/
def Follows (y z : Gap) : Prop := (!sameEdge y.1 z.1 && !sameEdge y.2 z.2) = true

instance : DecidableRel Follows := fun _ _ => inferInstanceAs (Decidable (_ = true))

/-- **The notes of a layer as numbers below `N`**: `c` reads a number as a note, and `add` adds. -/
structure Coding (T : Type*) [AddCommGroup T] (N : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ → T) : Prop where
  lt : ∀ a b, add a b < N
  map_add : ∀ a b, c (add a b) = c a + c b
  inj : ∀ {a b}, a < N → b < N → c a = c b → a = b
  surj : ∀ t, ∃ a < N, c a = t

theorem Coding.card {T : Type*} [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ → T}
    (hc : Coding T N add c) : Nat.card T = N := by
  have b : Function.Bijective fun i : Fin N => c i :=
    ⟨fun i j h => Fin.ext (hc.inj i.2 j.2 h), fun t => by
      obtain ⟨a, ha, h⟩ := hc.surj t; exact ⟨⟨a, ha⟩, h⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The notes of a note clock. -/
theorem coding_zmod (N : ℕ) [NeZero N] :
    Coding (ZMod N) N (fun a b => (a + b) % N) Nat.cast where
  lt _ _ := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))
  map_add a b := by simp
  inj ha hb h := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ N).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  surj t := ⟨t.val, ZMod.val_lt t, ZMod.natCast_zmod_val t⟩

/-- Exchanges on layers of `N` notes with the steps `p`, `q` and the shift `s`: the two tours of a
layer, the edges exchanged in the gaps of the base, those of a block to put on top of it any number
of times, the edge exchanged in the last gap if there is one, and how the ends are joined. -/
structure Cert where
  (N p q s : ℕ)
  (r0 r1 : List ℕ)
  (base block : List Gap)
  (w : Option (ℕ × ℕ))
  (M : List ℕ)

namespace Cert

variable (K : Cert) (add : ℕ → ℕ → ℕ)

/-- The edge exchanged in the last gap is run in the same direction on both sides when the number of
layers is odd, in opposite ones when it is even, and is not exchanged in the gap next to it. -/
def wrapOk : Bool :=
  match K.w with
  | none => true
  | some (u, v) => decide (u < K.N ∧ v < K.N) && runs K.N K.r0 u v &&
      (bif K.base.length % 2 == 0 then runs K.N K.r0 (add u K.s) (add v K.s) else
        runs K.N K.r0 (add v K.s) (add u K.s)) &&
      (K.base.getLast?.all fun y => !sameEdge y.1 (u, v)) &&
      (K.block.getLast?.all fun y => !sameEdge y.1 (u, v)) &&
      (K.base.head?.all fun y => [y.1, y.2].all fun z =>
        !(z.1 == add u K.s || z.1 == add v K.s) ||
          !(z.2 == add u K.s || z.2 == add v K.s))

/-- The two runs are closed tours of the layer, without a common edge, and use all its edges. -/
def runsOk : Bool :=
  decide (3 ≤ K.N) && [K.r0, K.r1].all (fun r => (List.range K.N).all fun t =>
      ((List.range K.N).any fun i => r.getD i 0 == t) && decide (r.getD t 0 < K.N) &&
        [K.p, K.q].any fun d => add (r.getD t 0) d == r.getD ((t + 1) % K.N) 0 ||
          add (r.getD ((t + 1) % K.N) 0) d == r.getD t 0) &&
    (List.range K.N).all fun t => !onRun K.N K.r1 (K.r0.getD t 0) (K.r0.getD ((t + 1) % K.N) 0) &&
      [K.p, K.q].all fun d =>
        onRun K.N K.r0 t (add t d) || onRun K.N K.r1 t (add t d)

/-- **What the kernel checks.** -/
def OkIn : Prop :=
  K.runsOk add = true ∧ 2 ≤ K.base.length ∧ K.block.length = 2 ∧
    (K.base ++ K.block).all (gapOk K.N K.r0 K.r1) = true ∧
    (K.base ++ K.block ++ K.block.take 1).IsChain Follows ∧ K.wrapOk add = true ∧
    grows K.N (straight K.N) K.base K.M = true ∧ grows K.N K.M K.block K.M = true ∧
    closes K.N add K.s K.M K.w = true

instance : Decidable (K.OkIn add) := by unfold OkIn; infer_instance

/-- The same for the notes of a note clock. -/
abbrev Ok : Prop := K.OkIn fun a b => (a + b) % K.N

end Cert

/-! ### Soundness -/

variable {T : Type*} {c : ℕ → T}

/-- The edge as two notes. -/
def note (c : ℕ → T) (x : ℕ × ℕ) : T × T := (c x.1, c x.2)

/-- The edges exchanged in the gaps `L`, and at `w` in the last gap. -/
def table (c : ℕ → T) (L : List Gap) (w : Option (ℕ × ℕ)) (r : Bool) (g : ℕ) :
    Option (T × T) :=
  if g = L.length then (bif r then none else w.map (note c))
  else L[g]?.map fun y => note c (bif r then y.2 else y.1)

theorem table_some {L : List Gap} {w : Option (ℕ × ℕ)} {r : Bool} {g : ℕ}
    {p q : T} (h : table c L w r g = some (p, q)) :
    (∃ hg : g < L.length, (p, q) = note c (bif r then L[g].2 else L[g].1)) ∨
      (g = L.length ∧ r = false ∧ ∃ u v, w = some (u, v) ∧ p = c u ∧ q = c v) := by
  unfold table at h
  split_ifs at h with h1
  · cases r
    · right
      obtain ⟨⟨u, v⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact ⟨h1, rfl, u, v, h2, rfl, rfl⟩
    · simp at h
  · left
    obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.1 h2
    exact ⟨hg, h3.symm⟩

theorem table_lt {L : List Gap} {w : Option (ℕ × ℕ)} (r : Bool) {g : ℕ}
    (h : g < L.length) : table c L w r g = some (note c (bif r then L[g].2 else L[g].1)) := by
  simp [table, h.ne, h]

theorem sameEdge_of [AddCommGroup T] {N : ℕ} {add : ℕ → ℕ → ℕ} (hc : Coding T N add c)
    {x y : ℕ × ℕ} (hx : x.1 < N ∧ x.2 < N) (hy : y.1 < N ∧ y.2 < N)
    (h : s(c x.1, c x.2) = s(c y.1, c y.2)) :
    sameEdge x y = true := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [sameEdge, hc.inj hx.1 hy.1 h1, hc.inj hx.2 hy.2 h2]
  · simp [sameEdge, hc.inj hx.1 hy.2 h1, hc.inj hx.2 hy.1 h2]

namespace Cert

variable [AddCommGroup T] {K : Cert} {add : ℕ → ℕ → ℕ}

/-- The base and `j` blocks on top of it. -/
def gaps (K : Cert) : ℕ → List Gap
  | 0 => K.base
  | j + 1 => gaps K j ++ K.block

/-- The run of the first or of the second tour. -/
def run (K : Cert) (c : ℕ → T) (r : Bool) (i : ℕ) : T :=
  c ((bif r then K.r1 else K.r0).getD (i % K.N) 0)

/-- The two tours of a layer. -/
def tour (K : Cert) (c : ℕ → T) (r : Bool) : SimpleGraph T := runGraph (K.run c r) K.N

omit [AddCommGroup T] in
theorem run_mod (r : Bool) (i : ℕ) : K.run c r (i % K.N) = K.run c r i := by simp [run]

theorem OkIn.three_le (h : K.OkIn add) : 3 ≤ K.N := by
  have := h.1
  simp only [runsOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

theorem OkIn.run_spec (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) {t : ℕ} (ht : t < K.N) :
    (∃ i < K.N, (bif r then K.r1 else K.r0).getD i 0 = t) ∧
      (bif r then K.r1 else K.r0).getD t 0 < K.N ∧
      ∃ d ∈ [K.p, K.q], K.run c r t + c d = K.run c r (t + 1) ∨
        K.run c r (t + 1) + c d = K.run c r t := by
  have := h.1
  simp only [runsOk, Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.2 (bif r then K.r1 else K.r0) (by cases r <;> simp)
  have := List.all_eq_true.1 this t (List.mem_range.2 ht)
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at this
  obtain ⟨⟨h1, h2⟩, d, hd, h3⟩ := this
  refine ⟨h1, h2, d, hd, ?_⟩
  simp only [run, Nat.mod_eq_of_lt ht]
  rcases h3 with h3 | h3
  · left; rw [← h3, hc.map_add]
  · right; rw [← hc.map_add, h3]

theorem OkIn.surj (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) (t : T) :
    ∃ i < K.N, K.run c r i = t := by
  obtain ⟨a, ha, rfl⟩ := hc.surj t
  obtain ⟨⟨i, hi, e⟩, -⟩ := h.run_spec hc r ha
  exact ⟨i, hi, by rw [run, Nat.mod_eq_of_lt hi, e]⟩

theorem OkIn.isRun (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) :
    IsRun (K.tour c r) (K.run c r) K.N :=
  isRun_runGraph h.three_le (run_mod r) (h.surj hc r) hc.card

theorem OkIn.run_ne (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) (i : ℕ) :
    K.run c r i ≠ K.run c r (i + 1) :=
  LayerStages.run_ne h.three_le (run_mod r) (h.surj hc r) hc.card i

theorem OkIn.tour_adj (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) {i : ℕ} (hi : i < K.N) :
    (circulantGraph {c K.p, c K.q}).Adj (K.run c r i) (K.run c r (i + 1)) := by
  obtain ⟨-, -, d, hd, h1⟩ := h.run_spec hc r hi
  have hd : c d ∈ ({c K.p, c K.q} : Set T) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp
  simp only [circulantGraph, fromRel_adj]
  refine ⟨h.run_ne hc r i, ?_⟩
  rcases h1 with h1 | h1
  · right; rw [← h1]; simpa using hd
  · left; rw [← h1]; simpa using hd

theorem OkIn.isHamiltonianCycleSubgraph (h : K.OkIn add) (hc : Coding T K.N add c) (r : Bool) :
    PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {c K.p, c K.q}) (K.tour c r) :=
  isHamiltonianCycleSubgraph_runGraph h.three_le (run_mod r) (h.surj hc r) hc.card
    fun _ hi => h.tour_adj hc r hi

omit [AddCommGroup T] in
theorem dir_of_runs {r : Bool} {u v : ℕ}
    (h : runs K.N (bif r then K.r1 else K.r0) u v = true) : Dir (K.run c r) K.N (c u) (c v) := by
  simp only [runs, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨i, hi, h1, h2⟩ := h
  exact ⟨i, hi, by rw [run, Nat.mod_eq_of_lt hi, h1], by rw [run, h2]⟩

theorem OkIn.adj_of_onRun (h : K.OkIn add) (hc : Coding T K.N add c) {r : Bool} {u v : ℕ}
    (h' : onRun K.N (bif r then K.r1 else K.r0) u v = true) : (K.tour c r).Adj (c u) (c v) := by
  rcases Bool.or_eq_true_iff.1 h' with h' | h'
  · exact (h.isRun hc r).adj_of_dir (dir_of_runs h')
  · exact ((h.isRun hc r).adj_of_dir (dir_of_runs h')).symm

theorem OkIn.disjoint (h : K.OkIn add) (hc : Coding T K.N add c) :
    Disjoint (K.tour c false) (K.tour c true) := by
  have h0 := h.1
  simp only [runsOk, Bool.and_eq_true] at h0
  have key : ∀ i < K.N, ¬ (K.tour c true).Adj (K.run c false i) (K.run c false (i + 1)) := by
    intro i hi h1
    have h2 := List.all_eq_true.1 h0.2 i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    have b : ∀ j, K.r0.getD (j % K.N) 0 < K.N := fun j =>
      (h.run_spec hc false (Nat.mod_lt j (by have := h.three_le; omega))).2.1
    have b' : ∀ j, K.r1.getD (j % K.N) 0 < K.N := fun j =>
      (h.run_spec hc true (Nat.mod_lt j (by have := h.three_le; omega))).2.1
    have bi := b i
    rw [Nat.mod_eq_of_lt hi] at bi
    have : onRun K.N K.r1 (K.r0.getD i 0) (K.r0.getD ((i + 1) % K.N) 0) = true := by
      obtain ⟨-, j, hj, h3⟩ := h1
      have bj := b' j
      rw [Nat.mod_eq_of_lt hj] at bj
      simp only [run, Bool.cond_true, Bool.cond_false, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt hj] at h3
      simp only [onRun, runs, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, beq_iff_eq]
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨j, hj, (hc.inj bi bj h3).symm, (hc.inj (b _) (b' _) h4).symm⟩
      · exact Or.inr ⟨j, hj, (hc.inj (b _) bj h4).symm, (hc.inj bi (b' _) h3).symm⟩
    rw [this] at h2
    exact absurd h2.1 (by simp)
  rw [disjoint_left]
  rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h1
  exacts [key i hi h1, key i hi h1.symm]

theorem OkIn.sup (h : K.OkIn add) (hc : Coding T K.N add c) : K.tour c false ⊔ K.tour c true =
    circulantGraph {c K.p, c K.q} := by
  have : NeZero K.N := ⟨by have := h.three_le; omega⟩
  have h0 := h.1
  simp only [runsOk, Bool.and_eq_true] at h0
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [h.tour_adj hc _ hi, (h.tour_adj hc _ hi).symm]
  · rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [h.tour_adj hc _ hi, (h.tour_adj hc _ hi).symm]
  · have key : ∀ t : T, ∀ d ∈ ({c K.p, c K.q} : Set T),
        (K.tour c false ⊔ K.tour c true).Adj t (t + d) := by
      intro t d hd
      obtain ⟨a, ha, rfl⟩ := hc.surj t
      have h2 := List.all_eq_true.1 h0.2 a (List.mem_range.2 ha)
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
        Bool.or_eq_true] at h2
      rcases hd with rfl | rfl
      · rcases h2.2.1 with h3 | h3
        · left; simpa only [hc.map_add] using h.adj_of_onRun hc (r := false) h3
        · right; simpa only [hc.map_add] using h.adj_of_onRun hc (r := true) h3
      · rcases h2.2.2 with h3 | h3
        · left; simpa only [hc.map_add] using h.adj_of_onRun hc (r := false) h3
        · right; simpa only [hc.map_add] using h.adj_of_onRun hc (r := true) h3
    intro t t' h1
    simp only [circulantGraph, fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · have := key t' _ h2
      rw [add_sub_cancel] at this
      exact this.symm
    · have := key t _ h2
      rwa [add_sub_cancel] at this

/-! ### The gaps of the base and of the blocks -/

theorem OkIn.length_gaps (h : K.OkIn add) : ∀ j, (K.gaps j).length = K.base.length + 2 * j
  | 0 => rfl
  | j + 1 => by rw [gaps, List.length_append, h.length_gaps j, h.2.2.1]; ring

theorem OkIn.gapOk (h : K.OkIn add) : ∀ j, ∀ y ∈ K.gaps j, gapOk K.N K.r0 K.r1 y = true
  | 0, y, hy => List.all_eq_true.1 h.2.2.2.1 y (List.mem_append_left _ hy)
  | j + 1, y, hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact h.gapOk j y hy
    · exact List.all_eq_true.1 h.2.2.2.1 y (List.mem_append_right _ hy)

theorem OkIn.last_gaps (h : K.OkIn add) : ∀ j, (K.gaps j).getLast? = K.base.getLast? ∨
    (K.gaps j).getLast? = K.block.getLast?
  | 0 => Or.inl rfl
  | j + 1 => Or.inr (by
      have : K.block ≠ [] := fun h' => by have := h.2.2.1; rw [h'] at this; simp at this
      rw [gaps, List.getLast?_append_of_ne_nil _ this])

theorem OkIn.head_gaps (h : K.OkIn add) : ∀ j, (K.gaps j).head? = K.base.head?
  | 0 => rfl
  | j + 1 => by
      have : K.gaps j ≠ [] := fun h' => by
        have := h.length_gaps j; have := h.2.1; rw [h'] at *; simp at *; omega
      rw [gaps, List.head?_append_of_ne_nil _ this, h.head_gaps j]

theorem OkIn.isChain (h : K.OkIn add) (j : ℕ) : (K.gaps j).IsChain Follows := by
  obtain ⟨-, -, h2, -, hc, -⟩ := h
  obtain ⟨b, c, hb⟩ := List.length_eq_two.1 h2
  rw [hb] at hc
  simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  obtain ⟨c1, c2, c3⟩ := List.isChain_append.1 hc
  have bc : Follows b c := by simp_all
  have cb : Follows c b := by simp_all
  have : (K.gaps j).IsChain Follows ∧ ∀ y ∈ (K.gaps j).getLast?, Follows y b := by
    induction j with
    | zero => exact ⟨c1, fun y hy => c3 y hy b (by simp)⟩
    | succ j ih =>
      rw [gaps, hb]
      refine ⟨List.isChain_append.2 ⟨ih.1, by simpa using bc, fun y hy z hz => ?_⟩, ?_⟩
      · obtain rfl : b = z := by simpa using hz
        exact ih.2 y hy
      · intro y hy
        obtain rfl : c = y := by simpa using hy
        exact cb
  exact this.1

/-! ### Three tours -/

/-- The places above the edge exchanged in the last gap. -/
def above [DecidableEq T] (K : Cert) (c : ℕ → T) : Finset T :=
  match K.w with
  | none => ∅
  | some (u, v) => {c u + c K.s, c v + c K.s}

theorem OkIn.fit [DecidableEq T] (h : K.OkIn add) (hc : Coding T K.N add c) (j : ℕ) :
    Fit (K.tour c) (K.gaps j).length (K.above c) (table c (K.gaps j) K.w) := by
  have hN := h.three_le
  have ok : ∀ g (hg : g < (K.gaps j).length),
      LayerStages.gapOk K.N K.r0 K.r1 (K.gaps j)[g] = true :=
    fun g hg => h.gapOk j _ (List.getElem_mem hg)
  simp only [LayerStages.gapOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok
  have hw := h.2.2.2.2.2.1
  constructor
  · intro r g p q h1
    rcases table_some h1 with ⟨hg, -⟩ | ⟨rfl, -⟩
    exacts [hg.le, le_rfl]
  · intro r g p q h1
    rcases table_some h1 with ⟨hg, e⟩ | ⟨rfl, rfl, u, v, h2, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      cases r
      · exact h.adj_of_onRun hc (r := false) (ok g hg).1.1.1.1.1.2
      · exact h.adj_of_onRun hc (r := true) (ok g hg).1.1.1.1.2
    · simp only [wrapOk, h2, Bool.and_eq_true] at hw
      exact (h.isRun hc false).adj_of_dir (dir_of_runs (r := false) hw.1.1.1.1.2)
  · intro r r' g p q p' q' hr h1 h2
    obtain rfl := Bool.eq_not.2 hr.symm
    rcases table_some h1 with ⟨hg, e⟩ | ⟨rfl, rfl, -⟩
    · rcases table_some h2 with ⟨hg', e'⟩ | ⟨rfl, -⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        obtain ⟨⟨⟨⟨⟨⟨b, -⟩, -⟩, n1⟩, n2⟩, n3⟩, n4⟩ := ok g hg
        have ne : ∀ {a b : ℕ}, a < K.N → b < K.N → a ≠ b → c a ≠ c b :=
          fun ha hb hab h' => hab (hc.inj ha hb h')
        cases r
        · exact ⟨ne b.1 b.2.2.1 n1, ne b.1 b.2.2.2 n2, ne b.2.1 b.2.2.1 n3, ne b.2.1 b.2.2.2 n4⟩
        · exact ⟨(ne b.1 b.2.2.1 n1).symm, (ne b.2.1 b.2.2.1 n3).symm, (ne b.1 b.2.2.2 n2).symm,
            (ne b.2.1 b.2.2.2 n4).symm⟩
      · exact absurd hg (lt_irrefl _)
    · rcases table_some h2 with ⟨hg', -⟩ | ⟨-, h3, -⟩
      · exact absurd hg' (lt_irrefl _)
      · simp at h3
  · intro r g p q p' q' h1 h2 e
    rcases table_some h1 with ⟨hg, e1⟩ | ⟨rfl, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have b := (ok g hg).1.1.1.1.1.1
      rcases table_some h2 with ⟨hg', e2⟩ | ⟨hg', rfl, u, v, h3, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
        have b' := (ok (g + 1) hg').1.1.1.1.1.1
        have f := List.isChain_iff_getElem.1 (h.isChain j) g hg'
        simp only [Follows, Bool.and_eq_true, Bool.not_eq_true'] at f
        cases r
        · have := sameEdge_of hc ⟨b.1, b.2.1⟩ ⟨b'.1, b'.2.1⟩ e
          rw [f.1] at this; cases this
        · have := sameEdge_of hc b.2.2 b'.2.2 e
          rw [f.2] at this; cases this
      · simp only [wrapOk, h3, Bool.and_eq_true, decide_eq_true_eq] at hw
        have l : (K.gaps j).getLast? = some (K.gaps j)[g] := by
          rw [List.getLast?_eq_getElem?, ← hg', Nat.add_sub_cancel, List.getElem?_eq_getElem hg]
        have := sameEdge_of hc ⟨b.1, b.2.1⟩ (y := (u, v)) hw.1.1.1.1.1 e
        rcases h.last_gaps j with h4 | h4 <;> rw [l] at h4
        · have h5 := hw.1.1.2
          rw [← h4] at h5; simp [this] at h5
        · have h5 := hw.1.2
          rw [← h4] at h5; simp [this] at h5
    · rcases table_some h2 with ⟨hg', -⟩ | ⟨h3, -⟩ <;> omega
  · intro r p q h1 hp hq
    have hl := h.length_gaps j
    have h2 := h.2.1
    rcases table_some h1 with ⟨hg, e⟩ | ⟨h3, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have b := (ok 0 hg).1.1.1.1.1.1
      rcases hw' : K.w with _ | ⟨u, v⟩
      · simp [above, hw'] at hp
      · simp only [wrapOk, hw', Bool.and_eq_true] at hw
        have hd : K.base.head? = some (K.gaps j)[0] := by
          rw [← h.head_gaps j, List.head?_eq_getElem?, List.getElem?_eq_getElem hg]
        have h5 := hw.2
        rw [hd] at h5
        simp only [Option.all_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h5
        have conv : ∀ a : ℕ, a < K.N → c a ∈ K.above c →
            a = add u K.s ∨ a = add v K.s := by
          intro a ha h'
          simp only [above, hw', Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h' | h'
          · exact Or.inl (hc.inj ha (hc.lt _ _) (by rw [h', hc.map_add]))
          · exact Or.inr (hc.inj ha (hc.lt _ _) (by rw [h', hc.map_add]))
        cases r
        · have c1 := conv _ b.1 hp
          have c2 := conv _ b.2.1 hq
          have := h5.1
          tauto
        · have c1 := conv _ b.2.2.1 hp
          have c2 := conv _ b.2.2.2 hq
          have := h5.2
          tauto
    · omega

theorem OkIn.good [DecidableEq T] (h : K.OkIn add) (hc : Coding T K.N add c) (j : ℕ) :
    Good (K.tour c) (K.gaps j).length (K.above c)
    (K.w.map (note c)) (c K.s) (table c (K.gaps j) K.w) := by
  have : NeZero K.N := ⟨by have := h.three_le; omega⟩
  refine ⟨h.fit hc j, ?_, fun r g hg => by rw [table_lt r hg]; simp, by simp [table],
    by simp [table]⟩
  intro F' L
  let F : ℕ → ℕ → Bool := fun g t => F' g (c t)
  have along : ∀ g (hg : g < (K.gaps j).length), Along K.N F g (K.gaps j)[g] := by
    intro g hg
    have b := h.gapOk j _ (List.getElem_mem hg)
    simp only [LayerStages.gapOk, Bool.and_eq_true, decide_eq_true_eq] at b
    have b := b.1.1.1.1.1.1
    have p0 := L.pair false g hg _ _ (table_lt false hg)
    have p1 := L.pair true g hg _ _ (table_lt true hg)
    refine ⟨fun t ht h1 => L.vert g hg (c t) fun r p q h2 => ?_, p0.1, p0.2, p1.1, p1.2⟩
    rw [table_lt r hg] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    simp only [Gap.has, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h1
    cases r
    · exact ⟨fun h' => n1 (hc.inj ht b.1 h'), fun h' => n2 (hc.inj ht b.2.1 h')⟩
    · exact ⟨fun h' => n3 (hc.inj ht b.2.2.1 h'), fun h' => n4 (hc.inj ht b.2.2.2 h')⟩
  obtain ⟨-, -, -, -, -, hw, g1, g2, hcl⟩ := id h
  have ha : ∀ k, ∀ y ∈ K.gaps k, y.1.1 ≠ y.2.1 ∧ y.1.1 ≠ y.2.2 ∧ y.1.2 ≠ y.2.1 ∧
      y.1.2 ≠ y.2.2 := fun k y hy => by
    have b := h.gapOk k y hy
    simp only [LayerStages.gapOk, Bool.and_eq_true, bne_iff_ne] at b
    exact ⟨b.1.1.1.2, b.1.1.2, b.1.2, b.2⟩
  have ends : ∀ k ≤ j, Ends K.N F (K.gaps k).length K.M := by
    intro k
    induction k with
    | zero =>
      intro hk
      have pre : ∀ k, K.base <+: K.gaps k := fun k => by
        induction k with
        | zero => exact List.prefix_rfl
        | succ k ih => exact ih.trans (List.prefix_append _ _)
      have := (ends_straight K.N F).grow (L := K.base) (fun i hi => by
        have hl := (pre j).length_le
        have := along i (by omega)
        rw [← (pre j).getElem hi] at this
        rwa [Nat.zero_add]) (ha 0) g1
      rwa [Nat.zero_add] at this
    | succ k ih =>
      intro hk
      have pre : ∀ i, K.gaps (k + 1) <+: K.gaps (k + 1 + i) := fun i => by
        induction i with
        | zero => exact List.prefix_rfl
        | succ i ih => exact ih.trans (List.prefix_append _ _)
      have pj := pre (j - (k + 1))
      rw [show k + 1 + (j - (k + 1)) = j by omega] at pj
      have := (ih (by omega)).grow (L := K.block) (fun i hi => by
        have hl := pj.length_le
        have hi' : (K.gaps k).length + i < (K.gaps (k + 1)).length := by
          rw [gaps, List.length_append]; omega
        have := along _ (hi'.trans_le hl)
        rw [← pj.getElem hi'] at this
        simpa [gaps] using this) (fun y hy => ha (k + 1) y (List.mem_append_right _ hy)) g2
      rwa [gaps, List.length_append]
  suffices ∀ g ≤ (K.gaps j).length, ∀ t < K.N, F g t = F 0 0 by
    have all : ∀ g ≤ (K.gaps j).length, ∀ t, F' g t = F' 0 (c 0) := fun g hg t => by
      obtain ⟨a, ha, rfl⟩ := hc.surj t
      exact this g hg a ha
    exact fun g hg t => (all g hg t).trans (all 0 (Nat.zero_le _) 0).symm
  refine (ends j le_rfl).closes hc.lt hcl (fun t ht h1 => ?_) fun u v h1 => ?_
  · simp only [F]
    rw [L.wrap (c t) fun r p q h2 => ?_]
    · rw [hc.map_add]
    · rcases table_some h2 with ⟨hg, -⟩ | ⟨-, rfl, u, v, h3, rfl, rfl⟩
      · exact absurd hg (lt_irrefl _)
      · simp only [wrapOk, h3, Bool.and_eq_true, decide_eq_true_eq] at hw
        have b := hw.1.1.1.1.1
        have n := h1 u v h3
        exact ⟨fun h' => n.1 (hc.inj ht b.1 h'), fun h' => n.2 (hc.inj ht b.2 h')⟩
  · simp only [wrapOk, h1, Bool.and_eq_true, decide_eq_true_eq] at hw
    have := L.wpair false (c u) (c v) (by simp [table, h1, note])
    exact ⟨hw.1.1.1.1.1.1, hw.1.1.1.1.1.2, this.1, by simp only [F, hc.map_add]; exact this.2⟩

/-- **A certificate gives three Hamilton cycles**, on the layers of its base and any even number of
layers more. -/
theorem OkIn.isHamiltonDecomposableInto (h : K.OkIn add) (hc : Coding T K.N add c) (j : ℕ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {c K.p, c K.q}) (K.base.length + 2 * j + 1) ⊔
        steep (Equiv.addRight (c K.s)) (K.base.length + 2 * j + 1)) 3 := by
  classical
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc.card]; have := h.three_le; omega)
  have H := h.good hc j
  have h2 := h.2.1
  rw [h.length_gaps j] at H
  rw [← h.sup hc]
  rcases hw : K.w with _ | ⟨u, v⟩
  · rw [hw] at H
    have ha : K.above c = ∅ := by simp [above, hw]
    rw [ha] at H
    exact H.isHamiltonDecomposableInto (h.isHamiltonianCycleSubgraph hc) (h.disjoint hc) (by omega)
  · have ha : K.above c = {c u + c K.s, c v + c K.s} := by
      simp [above, hw]
    rw [ha, hw] at H
    have hw' := h.2.2.2.2.2.1
    simp only [wrapOk, hw, Bool.and_eq_true] at hw'
    refine H.isHamiltonDecomposableInto_wrap (h.isHamiltonianCycleSubgraph hc) (h.disjoint hc)
      (by omega) (h.isRun hc false) (dir_of_runs (r := false) hw'.1.1.1.1.2) ?_
    have hr := hw'.1.1.1.2
    rcases Nat.mod_two_eq_zero_or_one K.base.length with h3 | h3
    · rw [h3] at hr
      exact Or.inl ⟨by omega, by
        simpa only [hc.map_add] using dir_of_runs (c := c) (r := false) hr⟩
    · rw [h3] at hr
      exact Or.inr ⟨by omega, by
        simpa only [hc.map_add] using dir_of_runs (c := c) (r := false) hr⟩

/-- The case of a note clock. -/
theorem Ok.isHamiltonDecomposableInto (h : K.Ok) (j : ℕ) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(K.p : ZMod K.N), (K.q : ZMod K.N)}) (K.base.length + 2 * j + 1) ⊔
        steep (Equiv.addRight (K.s : ZMod K.N)) (K.base.length + 2 * j + 1)) 3 := by
  have : NeZero K.N := ⟨by have := OkIn.three_le h; omega⟩
  exact OkIn.isHamiltonDecomposableInto h (coding_zmod K.N) j

end Cert

end LayerStages
