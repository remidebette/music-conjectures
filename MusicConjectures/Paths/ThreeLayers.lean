module

public import MusicConjectures.Paths.LayerBasesMany
public import MusicConjectures.Paths.LayerTable

/-!
# Layers of few notes with six neighbours each

* `SettlesThree N`: every layer of `N` notes with six neighbours, in `x ≥ 2` layers where the steep
  steps alone make at most `3 x - 2` tours, gives four Hamilton cycles, unless parity forbids it.
* `settlesThree_of`: a list of certificates (`LayerBasesMany.lean`) settles `N` if every choice of
  the three steps and the shift is a multiple of one of them. The kernel checks this
  (`coveredThree`).

There are three exchanges in each of the `x - 1` gaps, and each joins two tours at best: more than
`3 x - 2` tours cannot become one. If `N`, the shift and the number of gaps are even and the three
steps odd, then each exchange changes the parity of the number of tours, which starts even: the
exchanges of this kind never end with one tour.

`ThreeLayers1.lean` and the files after it are the lists, for 7 to 18 notes.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- Every layer of `N` notes with six neighbours `±a`, `±b`, `±c` that reach all of it, in `x ≥ 2`
layers with the shift `s`. The steep steps alone make `gcd s N` tours, at most `3 x - 2`. Left out:
`N` even, `a`, `b` and `c` odd, `s` even and `x` odd. -/
def SettlesThree (N : ℕ) : Prop :=
  ∀ a b c s x : ℕ, 2 ≤ x → 0 < a → a < b → b < c → 2 * c < N →
    Nat.gcd (Nat.gcd (Nat.gcd a b) c) N = 1 → Nat.gcd s N ≤ 3 * x - 2 →
    ¬ (Even N ∧ Odd a ∧ Odd b ∧ Odd c ∧ Even s ∧ Odd x) →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 4

/-- The certificates `G`, all with the steps `S`, serve the steps `a`, `b`, `c` and the shift `s`,
for all numbers of layers of the parity `p` that are large enough. -/
def servesThree (N a b c s p : ℕ) (G : List ℕ × List (Stock 3)) : Bool :=
  (List.range N).any fun u => Nat.gcd u N == 1 && WindowTours.sameSteps N u [a, b, c] G.1 &&
    G.2.any fun K => K.s == (u * s) % N && (K.base.length + 1) % 2 == p && K.N == N &&
      K.steps == G.1 && (K.s != 0 || decide (2 ≤ K.base.length)) &&
      (decide (K.base.length ≤ 2) || decide (3 * K.base.length < Nat.gcd s N + 5))

/-- Every choice of steps and shift is served, for both parities. -/
def coveredThree (N : ℕ) (L : List (List ℕ × List (Stock 3))) : Bool :=
  (List.range N).all fun c => decide (N ≤ 2 * c) || (List.range c).all fun b =>
    (List.range b).all fun a => a == 0 || Nat.gcd (Nat.gcd (Nat.gcd a b) c) N != 1 ||
      (List.range N).all fun s => (List.range 2).all fun p =>
        (N % 2 == 0 && a % 2 == 1 && b % 2 == 1 && c % 2 == 1 && s % 2 == 0 && p == 1) ||
          L.any (servesThree N a b c s p)

/-- **A certificate that serves** the steps and the shift gives four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_servesThree {N a b c s x : ℕ}
    {L : List (List ℕ × List (Stock 3))} (hN : 0 < N) (hx : 2 ≤ x)
    (hsx : Nat.gcd s N ≤ 3 * x - 2) (hL : ∀ G ∈ L, ∀ K ∈ G.2, K.Ok)
    (h : L.any (servesThree N a b c (s % N) (x % 2)) = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 4 := by
  have : NeZero N := ⟨hN.ne'⟩
  have gs : Nat.gcd (s % N) N = Nat.gcd s N := (Nat.mod_modEq s N).gcd_eq
  obtain ⟨G, hG, h⟩ := List.any_eq_true.1 h
  simp only [servesThree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, gs, bne_iff_ne] at h
  obtain ⟨u, -, ⟨hu, hd⟩, K, hK, ⟨⟨⟨⟨hus, hpar⟩, rfl⟩, hst⟩, hz⟩, hlen⟩ := h
  have ok := hL G hG K hK
  have l1 := ok.2.1
  obtain ⟨j, rfl⟩ : ∃ j, x = K.base.length + 2 * j + 1 :=
    ⟨(x - (K.base.length + 1)) / 2, by omega⟩
  let v : (ZMod K.N)ˣ := ZMod.unitOfCoprime u hu
  have hv : (v : ZMod K.N) = u := ZMod.coe_unitOfCoprime u hu
  have e1 : ∀ {c d : ℕ}, (u * c) % K.N = d ∨ (u * c + d) % K.N = 0 →
      (v : ZMod K.N) * c = d ∨ (v : ZMod K.N) * c = -(d : ZMod K.N) := by
    rintro c d (h | h)
    · left; rw [hv, ← h]; simp
    · right
      have := (ZMod.natCast_eq_zero_iff (u * c + d) K.N).2 (Nat.dvd_of_mod_eq_zero h)
      push_cast at this
      rw [hv]; exact eq_neg_of_add_eq_zero_left this
  rw [← hst] at hd
  simp only [WindowTours.sameSteps, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hd
  have mem : ∀ {d : ℕ}, d ∈ [a, b, c] →
      (d : ZMod K.N) ∈ ({(a : ZMod K.N), (b : ZMod K.N), (c : ZMod K.N)} : Set (ZMod K.N)) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp
  obtain ⟨ψ⟩ := exists_iso_unit (x := K.base.length + 2 * j + 1) v
    (S := {(a : ZMod K.N), (b : ZMod K.N), (c : ZMod K.N)})
    (S' := {t : ZMod K.N | ∃ d ∈ K.steps, t = d}) (s := (s : ZMod K.N)) (s' := (K.s : ZMod K.N))
    (by
      have : ∀ d ∈ [a, b, c], (v : ZMod K.N) * d ∈ {t : ZMod K.N | ∃ d ∈ K.steps, t = d} ∨
          -((v : ZMod K.N) * d) ∈ {t : ZMod K.N | ∃ d ∈ K.steps, t = d} := by
        intro d hd'
        obtain ⟨r, hr, h⟩ := hd.1 d hd'
        exact (e1 h).imp (fun h => ⟨r, hr, h⟩) fun h => ⟨r, hr, by rw [h, neg_neg]⟩
      rintro d (rfl | rfl | rfl)
      exacts [this a (by simp), this b (by simp), this c (by simp)])
    (by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨d, hd', h⟩ := hd.2 r hr
      exact ⟨d, mem hd', e1 h⟩)
    (by rw [hv, hus]; simp)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2
    (ok.isHamiltonDecomposableInto j ?_)
  refine hz.imp (fun h1 h2 => h1 ?_) (by omega)
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  exact this (hus ▸ Nat.mod_lt _ hN)

theorem settlesThree_of {N : ℕ} {L : List (List ℕ × List (Stock 3))}
    (hL : ∀ G ∈ L, ∀ K ∈ G.2, K.Ok) (h : coveredThree N L = true) : SettlesThree N := by
  intro a b c s x hx ha hab hbc hc hg hsx hb
  have hN : 0 < N := by omega
  have h := List.all_eq_true.1 h c (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) b (List.mem_range.2 hbc)
  have h := List.all_eq_true.1 h a (List.mem_range.2 hab)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) (s % N)
    (List.mem_range.2 (Nat.mod_lt _ hN))
  have h := List.all_eq_true.1 h (x % 2) (List.mem_range.2 (Nat.mod_lt _ (by omega)))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have h := h.resolve_left fun ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ => hb ⟨Nat.even_iff.2 n1,
    Nat.odd_iff.2 n2, Nat.odd_iff.2 n3, Nat.odd_iff.2 n4, Nat.even_iff.2 (by
      rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero n1)] at n5), Nat.odd_iff.2 n6⟩
  exact isHamiltonDecomposableInto_of_servesThree hN hx hsx hL h

end LayerStages
