module

public import MusicConjectures.Paths.LayerBases
public import MusicConjectures.Paths.SmallLayouts

/-!
# From one layer to its multiples

* `exists_iso_unit`: multiplying the places of every layer by a unit renames the notes.
* `Settles N`: every layer of `N` notes with four neighbours, in `x ≥ 3` layers where the steep
  steps alone make at most `2 x - 1` tours, gives three Hamilton cycles, unless parity forbids it.
* `settles_of`: a list of certificates (`LayerBases.lean`) settles `N` if every choice of the two
  steps and the shift is a multiple of one of them. The kernel checks this (`covered`).

* `SettlesEven N`, `settlesEven_of`: the same for the case that parity forbids there, with an even
  number of layers and one exchange more; only a shift by a multiple of `N` is left out.

`SmallLayers1.lean` and the files after it are the lists for 5 to 16 notes, and
`SmallLayersEven.lean` those of the second kind.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- **Multiplying by a unit** the two steps, up to sign, and the shift, renames the notes of the
layers. -/
theorem exists_iso_unit {N x : ℕ} (u : (ZMod N)ˣ) {S S' : Set (ZMod N)} {s s' : ZMod N}
    (h1 : ∀ d ∈ S, (u : ZMod N) * d ∈ S' ∨ -((u : ZMod N) * d) ∈ S')
    (h2 : ∀ d ∈ S', ∃ c ∈ S, (u : ZMod N) * c = d ∨ (u : ZMod N) * c = -d)
    (hs : (u : ZMod N) * s = s') :
    Nonempty ((flat (circulantGraph S) x ⊔ steep (Equiv.addRight s) x) ≃g
      (flat (circulantGraph S') x ⊔ steep (Equiv.addRight s') x)) := by
  have cancel : ∀ {a b : ZMod N}, (u : ZMod N) * a = u * b ↔ a = b := Units.mul_right_inj u
  have key : ∀ d, ((u : ZMod N) * d ∈ S' ∨ -((u : ZMod N) * d) ∈ S') ↔ (d ∈ S ∨ -d ∈ S) := by
    intro d
    constructor
    · rintro (h | h) <;> obtain ⟨c, hc, e | e⟩ := h2 _ h
      · exact .inl (cancel.1 e ▸ hc)
      · exact .inr (cancel.1 (e.trans (mul_neg _ _).symm) ▸ hc)
      · exact .inr (cancel.1 (e.trans (mul_neg _ _).symm) ▸ hc)
      · exact .inl (cancel.1 (e.trans (neg_neg _)) ▸ hc)
    · rintro (h | h)
      · exact h1 d h
      · have := h1 _ h
        rw [mul_neg, neg_neg] at this
        exact this.symm
  refine ⟨⟨(Equiv.refl (Fin x)).prodCongr (Units.mulLeft u), ?_⟩⟩
  rintro ⟨i, t⟩ ⟨j, t'⟩
  have e : ∀ a b : ZMod N, (u : ZMod N) * a = u * b + s' ↔ a = b + s := fun a b => by
    rw [← hs, ← mul_add, cancel]
  have c : (circulantGraph S').Adj ((u : ZMod N) * t) (u * t') ↔ (circulantGraph S).Adj t t' := by
    have k := key (t - t')
    rw [mul_sub, neg_sub, neg_sub] at k
    simp only [circulantGraph, fromRel_adj, ne_eq, cancel, k]
  simp only [sup_adj, flat, steep, fromRel_adj, Up, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Units.mulLeft_apply, Equiv.coe_addRight, ne_eq, Prod.mk.injEq, c, cancel, e]

/-- Every layer of `N` notes with four neighbours `±p`, `±q` that reach all of it, in `x ≥ 3`
layers with the shift `s`. The steep steps alone make `gcd s N` tours, from 2 to `2 x - 1`. Left
out: `N` even, `p` and `q` odd, `s` and `x` even, where the number of tours stays even. -/
def Settles (N : ℕ) : Prop :=
  ∀ p q s x : ℕ, 3 ≤ x → 0 < p → p < q → 2 * q < N → Nat.gcd (Nat.gcd p q) N = 1 →
    2 ≤ Nat.gcd s N → Nat.gcd s N ≤ 2 * x - 1 →
    ¬ (Even N ∧ Odd p ∧ Odd q ∧ Even s ∧ Even x) →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 3

/-- The certificate `K` serves the steps `p`, `q` and the shift `s`, for all numbers of layers of
the parity `b` that are large enough. -/
def serves (N p q s b : ℕ) (K : Cert) : Bool :=
  K.N == N && (K.base.length + 1) % 2 == b &&
    (decide (K.base.length ≤ 3) || decide (2 * K.base.length ≤ Nat.gcd s N + 2)) &&
    (List.range N).any fun u => (u * s) % N == K.s && Nat.gcd u N == 1 &&
      WindowTours.sameSteps N u [p, q] [K.p, K.q]

/-- Every choice of steps and shift is served, for both parities. -/
def covered (N : ℕ) (L : List Cert) : Bool :=
  (List.range N).all fun q => decide (N ≤ 2 * q) || (List.range q).all fun p =>
    p == 0 || Nat.gcd (Nat.gcd p q) N != 1 || (List.range N).all fun s =>
      decide (Nat.gcd s N < 2) || (List.range 2).all fun b =>
        (N % 2 == 0 && p % 2 == 1 && q % 2 == 1 && s % 2 == 0 && b == 0) ||
          L.any (serves N p q s b)

/-- **A certificate that serves** the steps and the shift gives three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_serves {N p q s x : ℕ} {L : List Cert} (hN : 0 < N)
    (hx : 3 ≤ x) (hsx : Nat.gcd s N ≤ 2 * x - 1) (hL : ∀ K ∈ L, K.Ok)
    (h : L.any (serves N p q (s % N) (x % 2)) = true) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 3 := by
  have : NeZero N := ⟨hN.ne'⟩
  have gs : Nat.gcd (s % N) N = Nat.gcd s N :=
    (Nat.mod_modEq s N).gcd_eq
  obtain ⟨K, hK, h⟩ := List.any_eq_true.1 h
  simp only [serves, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, gs] at h
  obtain ⟨⟨⟨rfl, hpar⟩, hlen⟩, u, -, ⟨hus, hu⟩, hd⟩ := h
  have ok := hL K hK
  have l2 := ok.2.1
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
  simp only [WindowTours.sameSteps, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.or_false, Bool.and_true] at hd
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hd
  obtain ⟨ψ⟩ := exists_iso_unit (x := K.base.length + 2 * j + 1) v
    (S := {(p : ZMod K.N), (q : ZMod K.N)}) (S' := {(K.p : ZMod K.N), (K.q : ZMod K.N)})
    (s := (s : ZMod K.N)) (s' := (K.s : ZMod K.N))
    (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        neg_eq_iff_eq_neg]
      constructor
      · rcases d1 with h | h <;> rcases e1 h with h | h <;> simp [h]
      · rcases d2 with h | h <;> rcases e1 h with h | h <;> simp [h])
    (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        exists_eq_or_imp, exists_eq_left]
      constructor
      · exact d3.imp e1 e1
      · exact d4.imp e1 e1)
    (by rw [hv, ← hus]; simp)
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2
    (ok.isHamiltonDecomposableInto j)

theorem settles_of {N : ℕ} {L : List Cert} (hL : ∀ K ∈ L, K.Ok) (h : covered N L = true) :
    Settles N := by
  intro p q s x hx hp hpq hq hg h2 hsx hb
  have hN : 0 < N := by omega
  have gs : Nat.gcd (s % N) N = Nat.gcd s N :=
    (Nat.mod_modEq s N).gcd_eq
  have h := List.all_eq_true.1 h q (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) p (List.mem_range.2 hpq)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) (s % N)
    (List.mem_range.2 (Nat.mod_lt _ hN))
  simp only [Bool.or_eq_true, decide_eq_true_eq, gs] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) (x % 2)
    (List.mem_range.2 (Nat.mod_lt _ (by omega)))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have h := h.resolve_left fun ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ => hb ⟨Nat.even_iff.2 n1,
    Nat.odd_iff.2 n2, Nat.odd_iff.2 n3, Nat.even_iff.2 (by
      rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero n1)] at n4), Nat.even_iff.2 n5⟩
  exact isHamiltonDecomposableInto_of_serves hN hx hsx hL h

/-- The case left out of `Settles`, but for a shift by a multiple of `N`: `N` even, `p` and `q` odd,
an even shift `s` and an even number of layers. -/
def SettlesEven (N : ℕ) : Prop :=
  ∀ p q s x : ℕ, 3 ≤ x → Even x → 0 < p → p < q → 2 * q < N → Nat.gcd (Nat.gcd p q) N = 1 →
    Odd p → Odd q → Even s → ¬ N ∣ s → Nat.gcd s N ≤ 2 * x - 1 →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 3

/-- Every such choice is served. -/
def coveredEven (N : ℕ) (L : List Cert) : Bool :=
  (List.range N).all fun q => decide (N ≤ 2 * q) || q % 2 == 0 || (List.range q).all fun p =>
    p % 2 == 0 || Nat.gcd (Nat.gcd p q) N != 1 || (List.range N).all fun s =>
      s % 2 == 1 || s == 0 || L.any (serves N p q s 0)

theorem settlesEven_of {N : ℕ} {L : List Cert} (hN2 : Even N) (hL : ∀ K ∈ L, K.Ok)
    (h : coveredEven N L = true) : SettlesEven N := by
  intro p q s x hx hx2 hp hpq hq hg op oq es ns hsx
  have hN : 0 < N := by omega
  rw [Nat.odd_iff] at op oq
  have es' : s % N % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hN2.two_dvd]; exact Nat.even_iff.1 es
  have ns' : s % N ≠ 0 := fun h => ns (Nat.dvd_of_mod_eq_zero h)
  have h := List.all_eq_true.1 h q (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) p (List.mem_range.2 hpq)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) (s % N)
    (List.mem_range.2 (Nat.mod_lt _ hN))
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  have h := h.resolve_left (by omega)
  rw [← Nat.even_iff.1 hx2] at h
  exact isHamiltonDecomposableInto_of_serves hN hx hsx hL h

end LayerStages
