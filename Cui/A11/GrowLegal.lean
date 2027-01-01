module

public import Cui.A11.Trichotomy
public import Cui.A11.GrowArena
public import Cui.A11.Transport
public import Cui.A11.PrefixEdge

/-! A predicate on pairs of actual pieces. Changing the depths without
changing either piece cannot change legality. -/

@[expose] public section

namespace A11.Grow
open Prefix Sync Finset

variable {K : Type*} [Field K] {N p q h u t v r s : ℕ}
    {A B : Finset (ZMod N)} {x : A} {y : B}

theorem box_set (x : A) (p q h u : ℕ) :
    (box x p q h u : Set A) =
      piece (Prefix.label A) p h x ∩ piece (Prefix.label A) q u x :=
  Set.ext fun _ ↦ mem_box

def Valid (K : Type*) [Field K] (p r q s : ℕ) (U : Finset A) (V : Finset B) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ a b : K, IsPrimitiveRoot a (p^r) → IsPrimitiveRoot b (q^s) →
    ∀ w ∉ U, total (V : Set B) (kernel (Prefix.label A) (Prefix.label B) x y a b w) = 0

theorem valid_swap : Valid (A:=A) (B:=B) K p r q s = Valid K q s p r := by
  have one {p r q s : ℕ} {U : Finset A} {V : Finset B} (e : Valid K p r q s U V) :
      Valid K q s p r U V := by
    intro x hx y hy b a hb ha w hw
    refine Eq.trans (agree ?_) (e x hx y hy a b ha hb w hw)
    intro j _
    exact mul_comm _ _
  funext U V
  exact propext ⟨one,one⟩

private theorem recenter {I J : Type*} {X : I → ℕ} {Y : J → ℕ}
    {x x' w : I} {y y' j : J} {a : K} (hp : p.Prime)
    (ht : h+t=r) (ha : IsPrimitiveRoot a (p^r))
    (hx : x' ∈ piece X p h x) (hj : j ∈ piece Y p t y) :
    Sync.pure X Y x' y' a w j =
      Sync.pure X Y x y a w j * Sync.pure X Y x' y' a w y := by
  have hn := ha.ne_zero (pow_pos hp.pos _).ne'
  rw [← mul_one (Sync.pure X Y x' y' a w j), ← flat ht ha hx hj]
  unfold Sync.pure
  rw [← zpow_add₀ hn, ← zpow_add₀ hn]
  congr 1
  unfold delta
  ring

variable (d : Data K (Prefix.label A) (Prefix.label B) p r q s)
include d

theorem valid_iff (ht : h+t=r) (uv : u+v=s) :
    Valid K p r q s (box x p q h u) (box y p q t v) ↔
    Clear K (Prefix.label A) (Prefix.label B) x y p r q s h u t v := by
  constructor
  · intro val
    have e := val x (center _ _ _ _ _) y (center _ _ _ _ _)
    rw [box_set] at e
    constructor
    · rintro ⟨w,hw,nw,a,ha,ne⟩
      obtain ⟨b,hb⟩ := d.rq
      apply ne
      refine Eq.trans (agree ?_) (e a b ha hb w (fun h ↦ nw (mem_box.mp h).1))
      intro j hj
      rw [kernel,flat uv hb hw hj.2,mul_one]
    · rintro ⟨w,hw,nw,b,hb,ne⟩
      obtain ⟨a,ha⟩ := d.rp
      apply ne
      rw [Set.inter_comm]
      refine Eq.trans (agree ?_) (e a b ha hb w (fun h ↦ nw (mem_box.mp h).2))
      intro j hj
      rw [kernel,flat ht ha hw hj.1,one_mul]
  · intro c x' hx y' _ a b ha hb w hw
    have hh : x' ∈ piece (Prefix.label A) p h x ∩ piece (Prefix.label A) q u x :=
      mem_box.mp hx
    have eq := d.outside ht uv c.1 c.2 ha hb w (fun e ↦ hw (mem_box.mpr e))
    rw [box_set]
    refine Eq.trans (agree ?_) ((times _ _ (kernel (Prefix.label A) (Prefix.label B)
      x' y' a b w y)).trans ((congrArg (· * _) eq).trans (zero_mul _)))
    intro j hj
    rw [kernel, recenter (x:=x) (y:=y) d.hp ht ha hh.1 hj.1,
      recenter (x:=x) (y:=y) d.hq uv hb hh.2 hj.2, mul_mul_mul_comm]
    rfl

end A11.Grow
