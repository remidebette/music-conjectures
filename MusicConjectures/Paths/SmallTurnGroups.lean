module

public import MusicConjectures.Paths.SmallTurnStocks1
public import MusicConjectures.Paths.SmallTurnStocks2
public import MusicConjectures.Paths.SmallTurnStocks3
public import MusicConjectures.Paths.SmallTurnStocks4
public import MusicConjectures.Paths.SmallTurnStocks7
public import MusicConjectures.Paths.SmallTurnStocks10

/-!
# Two steps equal to their own opposite: every group cut into small layers

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, in a finite
commutative group that they generate. Take `x = r` or `x = r - s`, and let `H` be the part that
`x`, `a` and `b` reach.

**`isHamiltonDecomposableInto_of_small_layers`**: when `H` has 8, 12 or 16 elements and index 3
or more, the edges split into three Hamilton cycles. The number of layers, the index of `H`, has
no bound.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

theorem stock (both : Bool) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) : Stock both k := by
  rcases hk with rfl | rfl | rfl <;> cases both
  exacts [Small.stock02, Small.stock12, Small.stock03, Small.stock13, Small.stock04, Small.stock14]

/-- Exchanging `a` and `b`. -/
def other : Fin 4 → Fin 4 := ![0, 2, 1, 3]

theorem spot_other (a b : A) (v : Fin 4) : spot b a (other v) = spot a b v := by
  fin_cases v
  exacts [rfl, rfl, rfl, add_comm b a]

theorem Apart.exchange {ν : ℕ} {u : Fin ν → A} {a b : A} (h : Apart u a b) : Apart u b a :=
  ⟨h.steps, h.zero, h.right, h.left, h.b0, h.a0, h.ne.symm⟩

variable {s r x a b : A} {k : ℕ}

/-- The layers, with the places named. -/
theorem of_layers [Finite A] (ha : a + a = 0) (hb : b + b = 0) (six : Apart ![s, r] a b)
    {both : Bool} (hr : r = both.toNat • s + x) (hk : k = 1 ∨ k = 2 ∨ k = 3) {w : Fin 4}
    (hx : (k + 1) • x = spot a b w) {n : ℕ} (hn : 3 ≤ n)
    (hs : ∀ m : ℕ, ∃ (j : Fin (k + 1)) (v : Fin 4), n • s + m • x = j.val • x + spot a b v)
    (card : Nat.card A = n * ((k + 1) * 4)) (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  obtain ⟨m, odd, rfl⟩ : ∃ (m : ℕ) (odd : Bool), n = (bif odd then 3 else 4) + m * 2 := by
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
    exacts [⟨c - 2, false, by simp; omega⟩, ⟨c - 1, true, by simp; omega⟩]
  obtain ⟨j, v, h⟩ := hs (both.toNat * m)
  by_cases al : Allowed w v
  · obtain ⟨T, h1, h2, good⟩ := stock both hk w v j odd al (not_small six hr hx)
    rw [← h1, ← h2] at h card
    exact isHamiltonDecomposableInto_of_turn ha hb six hr hk hx good m h card gen
  · have al' := (by decide : ∀ w v, ¬ Allowed w v → Allowed (other w) (other v)) w v al
    have hx' := hx.trans (spot_other a b w).symm
    rw [← spot_other] at h
    obtain ⟨T, h1, h2, good⟩ := stock both hk _ _ j odd al' (not_small six.exchange hr hx')
    rw [← h1, ← h2] at h card
    have e : ({s, r, a, b} : Set A) = {s, r, b, a} := by rw [Set.pair_comm a b]
    rw [e] at gen ⊢
    exact isHamiltonDecomposableInto_of_turn hb ha six.exchange hr hk hx' good m h card gen

/-- **Two steps equal to their own opposite, layers of 8, 12 or 16 places, any number of them from
3.** `x` is `r` or `r - s`, and the layers are the copies of the part `H` that `x`, `a` and `b`
reach. -/
theorem isHamiltonDecomposableInto_of_small_layers [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) (hr : x = r ∨ x = r - s) {H : AddSubgroup A}
    (hH : AddSubgroup.closure {x, a, b} = H)
    (small : Nat.card H = 8 ∨ Nat.card H = 12 ∨ Nat.card H = 16) (three : 3 ≤ H.index)
    (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have mem : ∀ y ∈ ({x, a, b} : Set A), y ∈ H := fun y hy => hH ▸ AddSubgroup.subset_closure hy
  let x' : H := ⟨x, mem x (by simp)⟩
  let a' : H := ⟨a, mem a (by simp)⟩
  let b' : H := ⟨b, mem b (by simp)⟩
  have gen' : AddSubgroup.closure {x', a', b'} = ⊤ := by
    have e : ({x', a', b'} : Set H) = ((↑) : H → A) ⁻¹' {x, a, b} := by
      ext y
      simp [x', a', b', Subtype.ext_iff]
    rw [e]
    subst hH
    exact AddSubgroup.closure_closure_coe_preimage
  have at' : ∀ v, ((spot a' b' v : H) : A) = spot a b v := by
    intro v
    fin_cases v <;> rfl
  obtain ⟨n, cH, ⟨w, hw⟩, bij⟩ := layers (s := x') (a := a') (b := b') (Subtype.ext ha)
    (Subtype.ext hb) (fun h => six.a0 (congrArg Subtype.val h))
    (fun h => six.b0 (congrArg Subtype.val h)) (fun h => six.ne (congrArg Subtype.val h)) gen'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hx : (k + 1) • x = spot a b w := by
    rw [← at', ← hw]
    rfl
  obtain ⟨both, hr'⟩ : ∃ both : Bool, r = both.toNat • s + x := by
    rcases hr with h | h
    exacts [⟨false, by simp [h]⟩, ⟨true, by simp [h]⟩]
  refine of_layers ha hb six hr' (by omega) hx three (fun m => ?_) ?_ gen
  · have h1 : H.index • s + m • x ∈ H :=
      H.add_mem (H.nsmul_index_mem s) (H.nsmul_mem (mem x (by simp)) m)
    obtain ⟨⟨j, v⟩, h2⟩ := bij.2 ⟨_, h1⟩
    refine ⟨j, v, ?_⟩
    rw [← at']
    exact (congrArg Subtype.val h2).symm
  · rw [← cH, H.index_mul_card]

end TurnBlocks
