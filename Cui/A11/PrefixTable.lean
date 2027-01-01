module

public import Cui.A11.Trichotomy
public import Cui.A11.PrefixUniform

/-!
# The two-child count table is additive

A row pair with simultaneous exact first differences suffices. First
invert in p with the entire q phase left inside the weight. Invert again
in q with the difference of the two p-child indicators as weight.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical Finset

variable {I J K : Type*} [Field K] [Fintype I] [Fintype J]
    {X : I → ℕ} {Y : J → ℕ} {p q h t u v r s : ℕ} {x w : I}

noncomputable def table (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i j : ℕ) : K :=
  size K {z ∈ piece Y p t y ∩ piece Y q v y | Y z / p^t % p = i ∧ Y z / q^v % q = j}

noncomputable def marginal (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i : ℕ) : K :=
  size K {z ∈ piece Y p t y ∩ piece Y q v y | Y z / p^t % p = i}

private theorem total_sub (S : Set J) (f g : J → K) :
    total S (fun z => f z - g z) = total S f - total S g := by
  unfold total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S <;> simp [hz]

private theorem supported_product (P Q : Set J) (f g : J → K) :
    total P (fun z => f z * (if z ∈ Q then g z else 0)) =
      total (P ∩ Q) (fun z => f z * g z) := by
  unfold total
  refine sum_congr rfl fun z _ => ?_
  by_cases hp : z ∈ P <;> by_cases hq : z ∈ Q <;> simp [hp, hq]

private noncomputable def ind (K : Type*) [Field K] (P : Set J) (z : J) : K :=
  if z ∈ P then 1 else 0

private theorem interchange (P Q : Set J) (f : J → K) :
    total Q (fun z => f z * ind K P z) =
      total P (fun z => if z ∈ Q then f z else 0) := by
  unfold total ind
  refine sum_congr rfl fun z _ => ?_
  by_cases hp : z ∈ P <;> by_cases hq : z ∈ Q <;> simp [hp, hq]

private theorem table_entry (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i j : ℕ) :
    total {z ∈ piece Y q v y | Y z / q^v % q = j}
      (ind K {z ∈ piece Y p t y | Y z / p^t % p = i}) =
      table K Y y p q t v i j := by
  unfold table size total ind
  refine sum_congr rfl fun z _ => ?_
  by_cases hp : z ∈ piece Y p t y <;> by_cases hq : z ∈ piece Y q v y <;>
    by_cases hi : Y z / p^t % p = i <;> by_cases hj : Y z / q^v % q = j <;>
    simp [hp, hq, hi, hj]

/-- Every mixed second difference of the mother table vanishes.
The conclusion is in K, hence in characteristic two it concerns parity. -/
theorem Data.additive (d : Data K X Y p r q s) (ht : h+t+1=r) (uv : u+v+1=s)
    (hw : w ∈ piece X p h x ∩ piece X q u x) (np : w ∉ piece X p (h+1) x)
    (nq : w ∉ piece X q (u+1) x) (y : J) (i i' j j' : ℕ)
    (hi : i < p) (hi' : i' < p) (hj : j < q) (hj' : j' < q) :
    table K Y y p q t v i j - table K Y y p q t v i' j =
    table K Y y p q t v i j' - table K Y y p q t v i' j' := by
  obtain ⟨a₀, ha₀⟩ := d.rp
  obtain ⟨b₀, hb₀⟩ := d.rq
  let P := piece Y p t y
  let Q := piece Y q v y
  let child := fun k => {z ∈ P | Y z / p^t % p = k}
  let f := fun k => ind K (child k)
  have px : X w % p^h = X x % p^h := hw.1
  have qx : X w % q^u = X x % q^u := hw.2
  have p1 : X w % p^(h+1) ≠ X x % p^(h+1) := np
  have q1 : X w % q^(u+1) ≠ X x % q^(u+1) := nq
  have step (b : K) (hb : IsPrimitiveRoot b (q^s)) :
      total Q (fun z => pure X Y x y b w z * (f i z - f i' z)) = 0 := by
    let g := fun z => if z ∈ Q then pure X Y x y b w z else 0
    have ha : ∀ a : K, IsPrimitiveRoot a (p^r) →
        total P (fun z => pure X Y x y a w z * g z) = 0 := by
      intro a ha
      have hpair := centered X Y x y (ha.ne_zero (pow_pos d.hp.pos r).ne')
        (hb.ne_zero (pow_pos d.hq.pos s).ne') w x (P ∩ Q)
        (d.rows.double d.hp d.hq d.np d.nq ha hb w x y p1 q1
          (by omega : h+1+t ≤ r) (by omega : u+1+v ≤ s))
      rw [show g = (fun z => if z ∈ Q then pure X Y x y b w z else 0) by rfl,
        supported_product]
      refine Eq.trans (agree ?_) hpair
      intro z _
      simp [kernel, pure, delta]
    have hchild := (uniform_iff (y := y) d.hp d.np ha₀ (by omega : h+1+t=r)
      px p1 g).mp ha i hi i' hi'
    simp_rw [mul_sub]
    rw [total_sub]
    apply sub_eq_zero.mpr
    unfold f
    rw [interchange, interchange]
    exact hchild
  have eq := (uniform_iff (y := y) d.hq d.nq hb₀ (by omega : u+1+v=s)
    qx q1 (fun z => f i z - f i' z)).mp step j hj j' hj'
  rw [total_sub, total_sub] at eq
  rw [← table_entry, ← table_entry, ← table_entry, ← table_entry]
  exact eq

end A11.Sync
