module

public import Cui.A11.Centered
public import Cui.A11.PrefixCuts
public import Cui.A11.Axes

/-! Actual same-axis exclusion and the three-state law at each site. -/

@[expose] public section

namespace A11.Sync

open Prefix Cubic Classical
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {X : I → ℕ} {Y : J → ℕ} {p q h t u v r s : ℕ}
  {a b : K} {x : I} {y : J}

structure Data (K : Type*) [Field K] [Fintype I] [Fintype J]
    (X : I → ℕ) (Y : J → ℕ) (p r q s : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  np : (p : K) ≠ 0
  nq : (q : K) ≠ 0
  rp : ∃ a : K, IsPrimitiveRoot a (p^r)
  rq : ∃ b : K, IsPrimitiveRoot b (q^s)
  rows : Rows K X Y p r q s
  cols : Rows K Y X p r q s

theorem Data.swap (d : Data K X Y p r q s) : Data K X Y q s p r :=
  ⟨d.hq,d.hp,d.nq,d.np,d.rq,d.rp,d.rows.swap,d.cols.swap⟩

theorem Data.dual (d : Data K X Y p r q s) : Data K Y X p r q s :=
  ⟨d.hp,d.hq,d.np,d.nq,d.rp,d.rq,d.cols,d.rows⟩

/-- Exterior row with the same q prefix. The second factor drops
only because its exponent is a multiple of q^s on this exact slice. -/
def Edge (K : Type*) [Field K] (X : I → ℕ) (Y : J → ℕ)
    (x : I) (y : J) (p r q h u t v : ℕ) : Prop :=
  ∃ w ∈ piece X q u x, w ∉ piece X p h x ∧ ∃ a : K, IsPrimitiveRoot a (p^r) ∧
    total (piece Y p t y ∩ piece Y q v y) (pure X Y x y a w) ≠ 0

abbrev Row (K : Type*) [Field K] (X : I → ℕ) (Y : J → ℕ)
    (x : I) (y : J) (p r q s h u : ℕ) :=
  Edge K X Y x y p r q h u (r-h) (s-u)

theorem Data.exclude (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s) :
    Edge K X Y x y p r q h u t v → ¬ Edge K Y X y x p r q t v h u := by
  rintro ⟨w,hw,nw,a,ha,ra⟩ ⟨z,hz,nz,c,hc,cz⟩
  obtain ⟨b,hb⟩ := d.rq
  let P := piece X p h x
  let Q := piece X q u x
  let R := piece Y p t y
  let S := piece Y q v y
  have ex : total (R ∩ S) (kernel X Y x y a b w) = 0 ∨
      total (P ∩ Q) (fun i => kernel X Y x y c b i z) = 0 := by
    apply mixed (P := P)
    · exact Set.inter_subset_left
    · intro i hi j hj
      rw [kernel,kernel,flat ht ha hi hj.1,flat ht hc hi hj.1]
    · intro i hi j hj
      rw [kernel,flat ht ha hi.1 hj.1,flat uv hb hi.2 hj.2,one_mul]
    · intro j hj
      have e : Y z % p^t ≠ Y j % p^t :=
        fun e => nz (e.trans hj.1)
      simp_rw [flip X Y x y c b]
      exact centered Y X y x (hc.ne_zero (pow_pos d.hp.pos r).ne')
        (hb.ne_zero (pow_pos d.hq.pos s).ne') z j P
        (d.cols.single d.hp d.np hc hb z j x e (by omega))
    · intro i hi hn
      have e : X w % p^h ≠ X i % p^h := fun e => nw (e.trans hi)
      have f : X w % q^u ≠ X i % q^u :=
        fun e => hn ⟨hi,e.symm.trans hw⟩
      exact centered X Y x y (ha.ne_zero (pow_pos d.hp.pos r).ne')
        (hb.ne_zero (pow_pos d.hq.pos s).ne') w i (R ∩ S)
        (d.rows.double d.hp d.hq d.np d.nq ha hb w i y e f ht.le uv.le)
  rcases ex with he | he
  · apply ra
    refine Eq.trans (agree ?_) he
    intro j hj
    rw [kernel,flat uv hb hw hj.2,mul_one]
  apply cz
  refine Eq.trans (agree ?_) he
  intro i hi
  rw [flip X Y, kernel,flat (show v+u=s by omega) hb hz hi.2,mul_one]

theorem Data.outside (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (noP : ¬ Edge K X Y x y p r q h u t v)
    (noQ : ¬ Edge K X Y x y q s p u h v t)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s)) :
    ∀ w, w ∉ piece X p h x ∩ piece X q u x →
      total (piece Y p t y ∩ piece Y q v y) (kernel X Y x y a b w) = 0 := by
  intro w out
  by_cases pw : w ∈ piece X p h x
  · have z : total (piece Y q v y ∩ piece Y p t y) (pure X Y x y b w) = 0 :=
      Classical.byContradiction fun e => noQ ⟨w,pw,fun f => out ⟨pw,f⟩,b,hb,e⟩
    rw [Set.inter_comm] at z
    refine Eq.trans (agree ?_) z
    intro j hj
    rw [kernel,flat ht ha pw hj.1,one_mul]
  by_cases qw : w ∈ piece X q u x
  · have z : total (piece Y p t y ∩ piece Y q v y) (pure X Y x y a w) = 0 :=
      Classical.byContradiction fun e => noP ⟨w,qw,pw,a,ha,e⟩
    refine Eq.trans (agree ?_) z
    intro j hj
    rw [kernel,flat uv hb qw hj.2,mul_one]
  have H := centered X Y x y (ha.ne_zero (pow_pos d.hp.pos r).ne')
    (hb.ne_zero (pow_pos d.hq.pos s).ne') w x _
    (d.rows.double d.hp d.hq d.np d.nq ha hb w x y
      (show X w % p^h ≠ X x % p^h from pw) (show X w % q^u ≠ X x % q^u from qw)
      ht.le uv.le)
  refine Eq.trans (agree ?_) H
  intro j _
  simp [kernel,pure,delta]

end A11.Sync
