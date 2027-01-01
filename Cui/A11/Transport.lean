module

public import Cui.A11.Boundary

/-! Move the endpoint within a mother, retaining the exact order of
the witness. The new witness may be the old endpoint. -/

@[expose] public section

namespace A11.Sync
open Prefix Classical
variable {K I J : Type*} [Field K] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x w x' : I} {y : J} {a : K}

theorem lower {i : ℕ} (le : i ≤ h) (hw : w ∈ piece X p h x) :
    w ∈ piece X p i x := by
  change X w % p^h = X x % p^h at hw
  change X w % p^i = X x % p^i
  rw [← Nat.mod_mod_of_dvd (X w) (pow_dvd_pow p le),hw,Nat.mod_mod_of_dvd _ (pow_dvd_pow p le)]

theorem rebased {w' : I} (hw : w ∈ piece X p h x) (hw' : w' ∈ piece X p h x) :
    w ∈ piece X p h w' :=
  (show X w % p^h = X x % p^h from hw).trans (Eq.symm hw')

theorem ratio_equal {z : I} {c : K} (an : a ≠ 0) (cn : c ≠ 0)
    (e : ratio a (X w) (X x) = ratio c (X z) (X x')) :
    pure X Y x y a w = pure X Y x' y c z := by
  have h (b : K) (bn : b ≠ 0) (i j : I) :
      b ^ delta X i j = ratio b (X i) (X j) := by
    rw [delta, zpow_sub₀ bn,zpow_natCast,zpow_natCast,div_eq_mul_inv,ratio,inv_pow]
  funext j
  rw [pure,pure,zpow_mul,zpow_mul,h a an,h c cn,e]

theorem sameOrder (hp : p.Prime) (ha : IsPrimitiveRoot a (p^r))
    (hr : h+1 ≤ r) (nw : w ∉ piece X p (h+1) x)
    (pw : x' ∈ piece X p h x) (qw : x' ∈ piece X q u x)
    (qz : w ∈ piece X q u x) :
    ∃ z ∈ piece X q u x', z ∉ piece X p (h+1) x' ∧
      ∃ c : K, IsPrimitiveRoot c (p^r) ∧ ratio a (X w) (X x) = ratio c (X z) (X x') := by
  by_cases same : w ∈ piece X p h x
  · have f := ratio_first hp ha hr same nw
    have find (z : I) (q' : z ∈ piece X q u x) (p' : z ∈ piece X p h x)
        (n : z ∉ piece X p (h+1) x') :
        ∃ z ∈ piece X q u x', z ∉ piece X p (h+1) x' ∧
          ∃ c : K, IsPrimitiveRoot c (p^r) ∧ ratio a (X w) (X x) = ratio c (X z) (X x') := by
      have g := ratio_first hp ha hr (rebased p' pw) n
      obtain ⟨c,hc,e⟩ := ratio_orbit hp ha g f
      exact ⟨z,rebased q' qw,n,c,hc,e.symm⟩
    by_cases ne : w ∈ piece X p (h+1) x'
    · exact find x rfl rfl fun e => nw (rebased ne e)
    exact find w qz same ne
  have nz : w ∉ piece X p h x' :=
    fun e => same ((show X w % p^h = X x' % p^h from e).trans pw)
  have n : w ∉ piece X p (h+1) x' := fun e => nz (lower (by omega) e)
  obtain ⟨d,hd,fd,od⟩ := ratio_order hp ha (X w) (X x)
  obtain ⟨e,he,fe,oe⟩ := ratio_order hp ha (X w) (X x')
  have high : r-h < d := Nat.lt_of_not_ge fun l => same ((od h (by omega)).mpr l)
  have high' : r-h < e := Nat.lt_of_not_ge fun l => nz ((oe h (by omega)).mpr l)
  have eq : d = e := by
    have p1 := (od (r-d) (by omega)).mpr (by omega)
    have p2 := (oe (r-e) (by omega)).mpr (by omega)
    have l1 := (oe (r-d) (by omega)).mp
      (rebased (p := p) (h := r-d) (X := X) (x := x) (w := w) p1 (lower (by omega) pw))
    have l2 := (od (r-e) (by omega)).mp
      (p2.trans (show X x' % p^(r-e) = X x % p^(r-e) from lower (by omega) pw))
    omega
  subst e
  obtain ⟨c,hc,ec⟩ := ratio_orbit hp ha fe fd
  exact ⟨w,rebased qz qw,n,c,hc,ec.symm⟩

variable [Fintype I] [Fintype J]

theorem Edge.move (d : Data K X Y p r q s) (ht : h+t+1=r)
    (e : Edge K X Y x y p r q (h+1) u t v)
    (pw : x' ∈ piece X p h x) (qw : x' ∈ piece X q u x) :
    Edge K X Y x' y p r q (h+1) u t v := by
  obtain ⟨w,qz,nw,a,ha,ne⟩ := e
  obtain ⟨z,hz,nz,c,hc,eq⟩ := sameOrder d.hp ha (by omega) nw pw qw qz
  refine ⟨z,hz,nz,c,hc,?_⟩
  rwa [← ratio_equal (ha.ne_zero (pow_pos d.hp.pos r).ne')
    (hc.ne_zero (pow_pos d.hp.pos r).ne') eq]

end A11.Sync
