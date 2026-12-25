module

public import MusicConjectures.Paths.GridQuads
public import MusicConjectures.Paths.BesideNoteClock

/-!
# Three note clocks, two of any even length

`s`, `r` and `t` go round three note clocks of `k`, `n` and `m` notes that are independent: the
group is `ZMod k × ZMod n × ZMod m`. For `k` from 3 to 6, and `n`, `m` even, 4 or more, the graph
splits into three Hamilton cycles. Both `n` and `m` grow, by insertions in two directions
(`GridBlocks.lean`).

This is known in print. It is a case of J. Aubert and B. Schneider, Discrete Math. 38 (1982) 7–16,
Théorème Principal B, pp. 8–9: the product of a cycle with a graph that splits into two Hamilton
cycles splits into three. The proof here is our own, and it is an example of the method.
-/

@[expose] public section

namespace GridBlocks

open SimpleGraph StepBlocks

universe v

/-- From four checked pieces with the first step round `ZMod (T.k + 1)`, the second up, the third to
the side. -/
theorem Quad.Good.isHamiltonDecomposableInto_basis {T : Quad} (h : T.Good)
    (he : T.e = ![1, 0, 0]) (hu : T.up = ![false, true, false])
    (hs : T.side = ![false, false, true])
    (a b : ℕ) {A : Type v} [AddCommGroup A] {s r t : A} (ks : (T.k + 1) • s = 0)
    (nr : (T.r + 1 + a * T.d') • r = 0) (mt : (T.m + 1 + b * T.d) • t = 0)
    (card : Nat.card A = (T.k + 1) * (T.r + 1 + a * T.d') * (T.m + 1 + b * T.d))
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t)
    (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  have lift : ∀ (m : ℕ) (x : A), m • x = 0 → ∃ f : ZMod m →+ A, f 1 = x := fun m x h =>
    ⟨ZMod.lift m ⟨zmultiplesHom A x, by rw [zmultiplesHom_apply, natCast_zsmul, h]⟩, by
      simpa using ZMod.lift_coe m ⟨zmultiplesHom A x, by
        rw [zmultiplesHom_apply, natCast_zsmul, h]⟩ 1⟩
  obtain ⟨f, hf⟩ := lift _ t mt
  obtain ⟨g, hg⟩ := lift _ s ks
  have e : ({s, r, t} : Set A) = Set.range ![s, r, t] := by
    ext x
    simp [eq_comm]
    tauto
  rw [e] at gen ⊢
  refine h.pieces.isHamiltonDecomposableInto (z := r) (ι := f.coprod g) a b
    (val_injective s2 r2 t2 sr st rt sr' st' rt') (fun i => ?_) nr
    (by rw [card, Nat.card_zmod]; ring) gen
  fin_cases i <;> simp [along, Quad.step, he, hu, hs, hf, hg]

/-- **`ZMod k × ZMod n × ZMod m`, `k` from 3 to 6, `n` and `m` even, 4 or more**, with one step
round each note clock: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_three_note_clocks {A : Type v} [AddCommGroup A] {s r t : A}
    {k n m : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6) (hn : 4 ≤ n) (en : Even n) (hm : 4 ≤ m) (em : Even m)
    (ks : k • s = 0) (nr : n • r = 0) (mt : m • t = 0) (card : Nat.card A = k * n * m)
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t)
    (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 3 + 1 + a * 2 := by
    obtain ⟨j, rfl⟩ := en
    exact ⟨j - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = 3 + 1 + b * 2 := by
    obtain ⟨j, rfl⟩ := em
    exact ⟨j - 2, by omega⟩
  interval_cases k
  · exact Quad.quad3_good.isHamiltonDecomposableInto_basis rfl rfl rfl a b ks nr mt card gen
      s2 r2 t2 sr st rt sr' st' rt'
  · exact Quad.quad4_good.isHamiltonDecomposableInto_basis rfl rfl rfl a b ks nr mt card gen
      s2 r2 t2 sr st rt sr' st' rt'
  · exact Quad.quad5_good.isHamiltonDecomposableInto_basis rfl rfl rfl a b ks nr mt card gen
      s2 r2 t2 sr st rt sr' st' rt'
  · exact Quad.quad6_good.isHamiltonDecomposableInto_basis rfl rfl rfl a b ks nr mt card gen
      s2 r2 t2 sr st rt sr' st' rt'

end GridBlocks
