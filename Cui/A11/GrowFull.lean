module

public import Cui.A11.GrowLegal
public import Cui.A11.PrefixUniform

/-! Branching is simultaneous. A split on one side forces equal
counts on the other side in K. The legal area is nonzero in K, so
each digit really occurs, including in characteristic two. -/

@[expose] public section

namespace A11.Grow
open Prefix Sync Finset

variable {K : Type*} [Field K] {N p q h u t v r s : ℕ}
    {A B : Finset (ZMod N)} {x : A} {y : B}

open TriplePriority Classical

def Full (U : Finset A) (p h : ℕ) : Prop :=
  ∀ i : Fin p, (slice U p h i.val).Nonempty

theorem Full.changes (hp : p.Prime) (f : Full (box x p q h u) p h) :
    box x p q h u ≠ box x p q (h+1) u := by
  intro e
  have eq (i : Fin p) : digit p h x.val = i.val := by
    obtain ⟨z,hz⟩ := f i
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hz).1
    rw [e, ← slice_center hp] at h₂
    exact (mem_filter.mp h₂).2.symm.trans h₁
  exact Nat.zero_ne_one ((eq ⟨0,hp.pos⟩).symm.trans (eq ⟨1,hp.one_lt⟩))

theorem other_child (hp : p.Prime)
    (ne : box x p q h u ≠ box x p q (h+1) u) :
    ∃ w ∈ box x p q h u, Prefix.label A w % p^(h+1) ≠ Prefix.label A x % p^(h+1) := by
  by_contra no
  refine ne (Subset.antisymm (fun w hw ↦ ?_) (box_sub hp _ _ _ _))
  exact mem_box.mpr ⟨Classical.byContradiction fun nw ↦ no ⟨w,hw,nw⟩, (mem_box.mp hw).2⟩

theorem slice_size (K : Type*) [Field K] (y : B) (p t q v i : ℕ) :
    total {j ∈ piece (Prefix.label B) p t y | Prefix.label B j / p^t % p = i}
      (fun j ↦ if j ∈ piece (Prefix.label B) q v y then (1:K) else 0) =
    Sync.size K (slice (box y p q t v) p t i : Set B) := by
  unfold Sync.size total
  refine sum_congr rfl fun j _ ↦ ?_
  have mem : j ∈ (slice (box y p q t v) p t i : Set B) ↔
      (j.val.val % p^t = y.val.val % p^t ∧ j.val.val % q^v = y.val.val % q^v) ∧
      j.val.val / p^t % p = i :=
    Finset.mem_filter.trans (and_congr mem_box Iff.rfl)
  simp only [Set.mem_ofPred, mem_piece, Prefix.label, mem]
  split_ifs <;> first | rfl | tauto

theorem opposite_full (d : Data K (Prefix.label A) (Prefix.label B) p r q s)
    (nz : (Fintype.card A : K) ≠ 0) (ht : h+t+1=r) (uv : u+v=s)
    (c : Clear K (Prefix.label A) (Prefix.label B) x y p r q s h u (t+1) v)
    (c' : Clear K (Prefix.label A) (Prefix.label B) x y p r q s (h+1) u t v)
    (ne : box x p q h u ≠ box x p q (h+1) u) :
    Full (box y p q t v) p t := by
  obtain ⟨w,hw,diff⟩ := other_child d.hp ne
  obtain ⟨a,ha⟩ := d.rp
  have same := mem_box.mp hw
  let f : B → K := fun j ↦ if j ∈ piece (Prefix.label B) q v y then 1 else 0
  have hz (b : K) (hb : IsPrimitiveRoot b (p^r)) :
      total (piece (Prefix.label B) p t y)
        (fun j ↦ Sync.pure (Prefix.label A) (Prefix.label B) x y b w j * f j) = 0 := by
    have z : total (piece (Prefix.label B) p t y ∩ piece (Prefix.label B) q v y)
        (Sync.pure (Prefix.label A) (Prefix.label B) x y b w) = 0 :=
      Classical.byContradiction fun e ↦ c'.1 ⟨w,same.2,diff,b,hb,e⟩
    refine Eq.trans ?_ z
    unfold total
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hh : j ∈ piece (Prefix.label B) q v y <;> simp [hh,f]
  have uni := (uniform_iff (X:=Prefix.label A) (Y:=Prefix.label B) (x:=x) (w:=w)
    (y:=y) (h:=h) (t:=t) d.hp d.np ha (by omega) same.1 diff f).mp hz
  intro i
  have eq := uni i.val i.isLt (digit p t y.val) (Nat.mod_lt _ d.hp.pos)
  unfold f at eq
  rw [slice_size, slice_size, slice_center d.hp, box_set] at eq
  have area := d.area (by omega) uv c
  by_contra no
  rw [not_nonempty_iff_eq_empty.mp no] at eq
  have z : Sync.size K (↑(∅ : Finset B) : Set B) = 0 := by simp [Sync.size,total]
  rw [← eq, z, zero_mul] at area
  exact nz area.symm

end A11.Grow
