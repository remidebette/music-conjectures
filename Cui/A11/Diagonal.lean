module

public import Cui.A11.Grid
public import Cui.A11.Isolated
public import Cui.A11.PrefixRefine

/-!
# Excluding a diagonal jump

Use the vertical adjacent exclusion *before* examining the tables.
It puts all four witnesses at the precise boundary. Both child profiles
of one mother are then nonuniform. In the other mother the centre
must be isolated. In characteristic zero this is impossible, and for
two odd axes the remaining rectangle supplies a forbidden corner.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x : I} {y : J}

def AddTable (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v : ℕ) : Prop :=
  ∀ i i' j j' : ℕ, i < p → i' < p → j < q → j' < q →
    table K Y y p q t v i j - table K Y y p q t v i' j =
    table K Y y p q t v i j' - table K Y y p q t v i' j'

theorem AddTable.swap (a : AddTable K Y y p q t v) : AddTable K Y y q p v t := by
  intro j j' i i' hj hj' hi hi'
  rw [table_swap K Y y q p v t j i, table_swap K Y y q p v t j' i,
    table_swap K Y y q p v t j i', table_swap K Y y q p v t j' i']
  have e : ∀ (m n c d : K), m-n = c-d → m-c = n-d := by
    intro m n c d he
    calc
      m-c = (m-n)+(n-c) := by ring
      _ = n-d := by rw [he]; ring
  exact e _ _ _ _ (a i i' j j' hi hi' hj hj')

theorem Data.makeTable (d : Data K X Y p r q s) (ht : h+t+1=r) (uv : u+v+1=s)
    (e : Boundary K X Y x y p r q h u t (v+1))
    (f : Boundary K X Y x y q s p u h v (t+1)) :
    AddTable K Y y p q t v := by
  obtain ⟨w,hw,nw⟩ := e.branch d
  obtain ⟨z,hz,nz⟩ := f.branch d.swap
  have produce {i j : I} (hp : i ∈ piece X p h j) (hq : i ∈ piece X q u j)
      (np : dig X p h i ≠ dig X p h j) (nq : dig X q u i ≠ dig X q u j) :
      AddTable K Y y p q t v :=
    d.additive ht uv (show i ∈ piece X p h j ∩ piece X q u j from ⟨hp,hq⟩)
      (fun n => np ((next_iff d.hp).mp n).2) (fun n => nq ((next_iff d.hq).mp n).2) y
  by_cases eq : dig X q u w = dig X q u x
  · by_cases ep : dig X p h z = dig X p h x
    · exact produce (rebased hw.1 hz.2) (rebased hw.2 hz.1)
        (fun h => nw (h.trans ep)) (fun h => nz (h.symm.trans eq))
    exact produce hz.2 hz.1 ep nz
  exact produce hw.1 hw.2 nw eq

theorem Data.isolate (d : Data K X Y p r q s) (ht : h+t+1=r)
    (off : ¬Edge K X Y x y p r q (h+1) (u+1) t v)
    (vary : ¬Uniform K Y y p q t v)
    (i : ℕ) (hi : i ≠ dig X p h x) :
    table K X x p q h u i (dig X q u x) = 0 := by
  rw [table_part,part_center X x q u d.hq]
  apply zero
  intro w hw
  exact False.elim (off (d.force ht hw.1.1 (part_ne d.hp hi hw.1) hw.2 vary))

theorem System.diagonal (d : System K X Y p r q s)
    (field : CharZero K ∨ (2 < p ∧ 2 < q))
    (ht : h+t+1=r) (uv : u+v+1=s)
    (e : Edge K X Y x y p r q (h+1) u t (v+1))
    (f : Edge K Y X y x p r q (t+1) v h (u+1)) : False := by
  have eq := (d.turn (show h+1+t=r by omega) (show u+(v+1)=s by omega)).mp e
  have fq := (d.dual.turn (show t+1+h=r by omega) (show v+(u+1)=s by omega)).mp f
  have rp := d.boundary ht uv e f
  have cp := d.dual.boundary (by omega) (by omega) f e
  have rq := d.swap.boundary uv ht fq eq
  have cq := d.swap.dual.boundary (by omega) (by omega) eq fq
  have ay := d.toData.makeTable ht uv rp rq
  have ax := d.toData.dual.makeTable (by omega) (by omega) cp cq
  have bp : ¬Uniform K X x p q h u :=
    fun hu => cp.varies d.toData.dual (by omega) (uniform_refine d.hq d.nq ax hu)
  have bq : ¬Uniform K X x q p u h :=
    fun hu => cq.varies d.toData.swap.dual (by omega) (uniform_refine d.hp d.np ax.swap hu)
  have legal : Clear K Y X y x p r q s (t+1) (v+1) h u :=
    ⟨d.toData.adjacent d.gp ht (by omega) e, d.toData.swap.adjacent d.gq uv (by omega) fq⟩
  have nz : table K Y y p q t v (dig Y p t y) (dig Y q v y) ≠ 0 := by
    rw [center_table K Y y p q t v d.hp d.hq]
    intro hn
    have area := d.toData.dual.area (by omega) (by omega) legal
    rw [hn,mul_zero] at area
    exact d.dual.nz area.symm
  obtain ⟨z,hz,w,hw,l,hl,nw,qw,pl,nl⟩ := isolatedCorner d.hp d.hq field ay nz
    (fun i _ hi => d.toData.dual.isolate (by omega) legal.1 bp i hi)
    (fun j _ hj => by
      rw [table_swap]
      exact d.toData.swap.dual.isolate (by omega) legal.2 bq j hj)
  have pe := d.toData.dual.force (show t+h+1=r by omega) (x:=z) (w:=w)
    (rebased hw.1 hz.1) nw qw bp
  have qe := d.toData.swap.dual.force (show v+u+1=s by omega) (x:=z) (w:=l)
    (rebased hl.2 hz.2) nl pl bq
  exact d.toData.dual.exclude (show t+1+h=r by omega) (show v+1+u=s by omega) pe
    ((d.dual.swap.turn (by omega) (by omega)).mp qe)

theorem System.noSkip (d : System K X Y p r q s)
    (field : CharZero K ∨ (2 < p ∧ 2 < q)) (x : I) (y : J) :
    Axes.NoSkip r s (fun h u => Edge K Y X y x p r q (r-h) (s-u) h u)
      (fun h u => Edge K X Y x y p r q h u (r-h) (s-u)) := by
  intro h u hr us e f
  rw [show s-u=s-(u+1)+1 by omega] at e
  rw [show r-h=r-(h+1)+1 by omega] at f
  exact d.diagonal field (by omega) (by omega) e f

end A11.Sync
