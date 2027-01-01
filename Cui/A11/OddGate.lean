module

public import Cui.A11.DigitTest

/-!
# Odd gates by weighted differences

Keep the q phase, including outside the q row prefix. A difference of
two noncentral column-child sums is zero on the exterior part of a
noncentral row child, by double restriction. On its interior this
difference is the difference of two masses. A single restriction in
the opposite direction shows that its total is independent of the
row child. Thus two varying off-centre profiles are impossible.
No modification of a Fourier table is used.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x w : I} {y z : J} {a b : K}

theorem Data.weigh (d : Data K X Y p r q s) (ht : h+t+1=r)
    (hw : w ∈ piece X p h x) (nw : w ∉ piece X p (h+1) x)
    (hb : IsPrimitiveRoot b (q^s)) {V : Set J}
    (off : V = Set.univ ∨ ∃ u v, u+v=s ∧ w ∉ piece X q u x ∧ V = piece Y q v y) :
    ∀ i : ℕ, i < p → ∀ k : ℕ, k < p →
      total (part Y y p t i ∩ V) (pure X Y x y b w) =
      total (part Y y p t k ∩ V) (pure X Y x y b w) := by
  obtain ⟨a,ha⟩ := d.rp
  apply (gate_test d.hp d.np ha (show h+1+t=r by omega) hw nw y Y V (pure X Y x y b w)).mp
  intro c hc
  have h0 : Cubic.pairing (matrix X Y c b) (matrix Y X c⁻¹ b⁻¹)
      (piece Y p t y ∩ V) w x = 0 := by
    have e : X w % p^(h+1) ≠ X x % p^(h+1) := nw
    rcases off with rfl | ⟨u,v,uv,noq,rfl⟩
    · rw [Set.inter_univ]
      exact d.rows.single d.hp d.np hc hb w x y e (by omega)
    exact d.rows.double d.hp d.hq d.np d.nq hc hb w x y e
      (show X w % q^u ≠ X x % q^u from noq) (by omega) uv.le
  refine Eq.trans (agree ?_) (centered X Y x y
    (hc.ne_zero (pow_pos d.hp.pos r).ne') (hb.ne_zero (pow_pos d.hq.pos s).ne') w x _ h0)
  intro j _
  simp [kernel,pure,delta]

omit [Fintype J] in
private theorem total_sub (P : Set I) (f g : I → K) :
    total P (fun i => f i - g i) = total P f - total P g := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ P <;> simp [hi]

/-- A general difference argument over four digit classes. -/
theorem difference (P P' U : Set I) (V V' : Set J) (F : I → J → K)
    (left : ∀ i, i ∈ P ∨ i ∈ P' → i ∉ U → total V (F i) = total V' (F i))
    (right : ∀ j, j ∈ V ∨ j ∈ V' →
      total P (fun i => F i j) = total P' (fun i => F i j))
    (one : ∀ i ∈ U, ∀ j, j ∈ V ∨ j ∈ V' → F i j = 1) :
    (size K (P ∩ U) - size K (P' ∩ U)) * (size K V - size K V') = 0 := by
  let G i := total V (F i) - total V' (F i)
  have eval (T : Set I) (sub : ∀ i ∈ T, i ∈ P ∨ i ∈ P') :
      total T G = size K (T ∩ U) * (size K V - size K V') := by
    have hz := restrict (f := G) (show T ∩ U ⊆ T from Set.inter_subset_left)
      (fun i hi out => sub_eq_zero.mpr (left i (sub i hi) (fun hu => out ⟨hi,hu⟩)))
    rw [hz, size, ← times]
    apply agree
    intro i hi
    rw [one_mul]
    unfold G
    exact congrArg₂ (· - ·) (agree fun j hj => one i hi.2 j (.inl hj))
      (agree fun j hj => one i hi.2 j (.inr hj))
  rw [sub_mul, ← eval P (fun _ h => .inl h), ← eval P' (fun _ h => .inr h), sub_eq_zero]
  unfold G
  rw [total_sub, total_sub, exchange P V F, exchange P V' F, exchange P' V F, exchange P' V' F]
  exact congrArg₂ (· - ·) (agree fun j hj => right j (.inl hj))
    (agree fun j hj => right j (.inr hj))

def OffCenter (K : Type*) [Field K] (X : I → ℕ) (x : I) (p q h u : ℕ) :=
  ∃ i k, i < p ∧ k < p ∧ i ≠ dig X p h x ∧ k ≠ dig X p h x ∧
    size K (part X x p h i ∩ piece X q u x) ≠ size K (part X x p h k ∩ piece X q u x)

theorem Data.incompatible (d : Data K X Y p r q s) (ht : h+t+1=r) (uv : u+v=s)
    (ox : OffCenter K X x p q h u) (oy : OffCenter K Y y p q t v) : False := by
  obtain ⟨i,k,hi,hk,ni,nk,ix⟩ := ox
  obtain ⟨j,l,hj,hl,nj,nl,jy⟩ := oy
  obtain ⟨b,hb⟩ := d.rq
  apply mul_ne_zero (sub_ne_zero.mpr ix) (sub_ne_zero.mpr jy)
  apply difference _ _ _ _ _ (pure X Y x y b)
  · intro w hw out
    have f : w ∈ piece X p h x ∧ w ∉ piece X p (h+1) x := by
      rcases hw with he | he
      · exact ⟨he.1,part_ne d.hp ni he⟩
      exact ⟨he.1,part_ne d.hp nk he⟩
    exact d.weigh ht f.1 f.2 hb (.inr ⟨u,v,uv,out,rfl⟩) j hj l hl
  · intro z hz
    have f : z ∈ piece Y p t y ∧ z ∉ piece Y p (t+1) y := by
      rcases hz with he | he
      · exact ⟨he.1.1,part_ne d.hp nj he.1⟩
      exact ⟨he.1.1,part_ne d.hp nl he.1⟩
    have e := d.dual.weigh (y := x) (show t+h+1=r by omega) f.1 f.2 hb
      (V := Set.univ) (.inl rfl) i hi k hk
    rw [Set.inter_univ,Set.inter_univ] at e
    have eq : (fun i => pure X Y x y b i z) = pure Y X y x b z := by
      funext w
      rw [pure,pure,mul_comm]
    rw [eq]
    exact e
  intro w hw z hz
  exact flat uv hb hw (hz.elim (fun h => h.2) (fun h => h.2))

end A11.Sync
