module

public import MusicConjectures.Paths.BundleTree
public import MusicConjectures.Paths.ThreeBundles
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# A step of odd order and six steps in different classes

* **`LiftedTours.isHamiltonDecomposableInto_of_odd_step`**: `s` is an element of odd order `m ≥ 5`
  of a finite commutative group, and there are at least `3 m - 2` classes modulo its multiples. Six
  elements, with the opposite of each, are in six different classes, none in the class of 0; with
  `s` they generate the group. The graph splits into four Hamilton cycles.

The six steps make three bundles of tours (`ThreeBundles.lean`), with `gcd c m` tours each, and the
edges of `s` one tour in each class. Squares join them all: each class but one has one, towards its
parent in a tree (`BundleTree.lean`), at a height chosen for it (`BundleHeights.lean`). The order 3
is in `OrderThreeStep.lean`.

* `isHamiltonDecomposableInto_of_odd_bundles`: the same for any three bundles.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle. The tree and the
heights are ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ}

/-- The way along a bundle, on the classes: it goes all round. -/
theorem Along.exists_round [Finite A] {p : ℤ → A} {c : ℤ} (T : Tour s m d p c) (hd : 0 < d)
    {ν : Equiv.Perm A} (hν : Along s p ν) :
    ∃ μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s), Round μ ∧
      ∀ a, cls s (ν a) = μ (cls s a) := by
  have go : ∀ (z : ℤ) a, ν (a + z • s) = ν a + z • s := fun z a => by
    obtain ⟨i, y, rfl⟩ := T.surj a
    have e : ∀ j, pt s p j y + z • s = pt s p j (y + z) := fun j => by simp only [pt]; module
    rw [e, hν, hν, e]
  let f : A ⧸ AddSubgroup.zmultiples s → A ⧸ AddSubgroup.zmultiples s :=
    Quotient.lift (fun a => cls s (ν a)) fun a b h => by
      obtain ⟨z, rfl⟩ := cls_eq.1 (Quotient.sound h : cls s a = cls s b)
      exact cls_eq.2 ⟨z, go z a⟩
  have hf : ∀ a, f (cls s a) = cls s (ν a) := fun a => rfl
  have sur : Function.Surjective f := fun q => by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨cls s (ν.symm b), by rw [hf, Equiv.apply_symm_apply]⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 sur, sur⟩, fun q q' => ?_,
    fun a => rfl⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q'
  obtain ⟨i, y, rfl⟩ := T.surj a
  obtain ⟨j, z, rfl⟩ := T.surj b
  have it : ∀ n : ℕ, f^[n] (cls s (pt s p i y)) = cls s (pt s p (i + n) y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hf, hν]; congr 2; push_cast; ring
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨((j - i) % d).toNat, (it _).trans (cls_eq.2 ⟨(j - i) / d * c + z - y, ?_⟩)⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hd')]
  have e : j = i + (j - i) % d + (j - i) / d * d := by
    have := Int.emod_add_ediv_mul (j - i) d; linarith
  conv_lhs => rw [e, T.pt_shift]
  simp only [pt]; module

/-- **Three bundles modulo a step of odd order `m ≥ 5`**, with at least `3 m - 2` classes. -/
theorem isHamiltonDecomposableInto_of_odd_bundles [Finite A] {G : SimpleGraph A} (odd : Odd m)
    (h5 : 5 ≤ m) (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 3 * m ≤ d + 2)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  -- the bundle with the most tours first
  let σ := Tuple.sort fun r => Int.gcd (c r) m
  have mono : Monotone fun r => Int.gcd (c (σ r)) m := Tuple.monotone_sort fun r => Int.gcd (c r) m
  let e : Fin 3 → Fin 3 := fun r => σ r.rev
  have einj : Function.Injective e := σ.injective.comp Fin.rev_injective
  have esur : Function.Surjective e := σ.surjective.comp Fin.rev_surjective
  let g : Fin 3 → ℕ := fun r => Int.gcd (c (e r)) m
  have dvd : ∀ r, g r ∣ m := fun r => by exact_mod_cast Int.gcd_dvd_right (c (e r)) (m : ℤ)
  have pos : ∀ r, 0 < g r := fun r => Nat.pos_of_dvd_of_pos (dvd r) (by omega)
  have nz : ∀ r, NeZero (g r) := fun r => ⟨(pos r).ne'⟩
  have dich : ∀ r, g r = m ∨ 3 * g r ≤ m := fun r => by
    obtain ⟨t, ht⟩ := dvd r
    have ot : Odd t := by rw [ht] at odd; exact (Nat.odd_mul.1 odd).2
    obtain ⟨j, rfl⟩ := ot
    rcases j with _ | j
    · left; omega
    · right; rw [ht, mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)
  choose ν hν using fun r => (T (e r)).exists_along
  choose μ round hμ using fun r => (hν r).exists_round (T (e r)) (by omega)
  choose L H using fun r => (hν r).exists_bundle (T (e r))
  obtain ⟨o, col, up, ρ, E, dec, hE, c0, c1, c2, h1, h2⟩ := exists_tree round (g := g) h5
    (by rw [← Nat.card_eq_fintype_card, hN]; exact hd) pos (Nat.le_of_dvd (by omega) (dvd 0))
    (mono (show Fin.rev 1 ≤ Fin.rev 0 by decide)) (mono (show Fin.rev 2 ≤ Fin.rev 1 by decide))
    dich
  have R : Frame s ν μ o col up ρ := ⟨fun r => (hν r).comm (T (e r)), hμ, dec⟩
  obtain ⟨x, hx, ap, one⟩ := R.exists_heights (g := g) H (T 0).order odd h5 hE c0 c1 c2 h1 h2
  refine isHamiltonDecomposableInto_of_parents (p := fun r => p (e r)) (c := fun r => c (e r))
    (by omega) (by omega) (fun r => T (e r)) (fun r r' h => dis _ _ (einj.ne h)) (fun v w => ?_)
    hν hx (ρ := ρ) (fun q hq => ?_) ap fun r => ?_
  · rw [hG, esur.exists]
  · rw [R.cls_step, hx]; exact dec q hq
  · have : bases ν col up x o r = (E r).image (base ν col up x) := by
      ext a
      simp only [mem_bases, Finset.mem_image, hE, and_assoc]
    rw [this]; exact one r

/-- **A step of odd order.** The six steps `L` are in six different classes modulo `s`, none of them
the class of 0. With `s`, of odd order `m ≥ 5`, they generate the group, and the multiples of `s`
have index `3 m - 2` or more. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_odd_step [Finite A] {L : Finset A} (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (odd : Odd (addOrderOf s)) (h5 : 5 ≤ addOrderOf s)
    (index : 3 * addOrderOf s ≤ (AddSubgroup.zmultiples s).index + 2)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  obtain ⟨-, C, p, c, T, apart, hC, hG⟩ := exists_three_bundles six neg
    (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) zero sep gen
  refine isHamiltonDecomposableInto_of_odd_bundles odd h5 rfl index T (fun r r' hr => ?_) hG
  rw [disjoint_left]
  exact fun v w a b => apart r r' hr (hC r v w a) (hC r' v w b)

end LiftedTours
