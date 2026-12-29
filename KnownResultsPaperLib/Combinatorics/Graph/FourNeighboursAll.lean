module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import KnownResultsPaperLib.Combinatorics.Graph.MoebiusLadder
public import KnownResultsPaperLib.Combinatorics.Graph.SymmetricSteps

/-!
# Four neighbours in a finite commutative group: two Hamilton cycles, always

**`FourSteps.isHamiltonDecomposableInto`**: take a set of four elements of a finite commutative
group, without 0, that holds the opposite of each of its elements and generates the group. The graph
that joins `x` with `x + s` for each `s` of the set splits into two Hamilton cycles. Some of the
four may be their own opposites.

This is Theorem 3.6, p. 56, of C. Fan, D. R. Lick and J. Liu, *Pseudo-Cartesian product and
hamiltonian decompositions of Cayley graphs on abelian groups*, Discrete Math. 158 (1996) 49–62.
When no step is its own opposite it is the theorem of J.-C. Bermond, O. Favaron and M. Maheo, J.
Combin. Theory Ser. B 46 (1989) 142–153, proved in `FourNeighbours.lean`.

* **Two steps `a`, `b` that are their own opposites, outside the group `M` of the other steps**
  (`exists_iso`). The places `x`, `x + a`, `x + a + b`, `x + b` form a circle. Take one step `e`
  round it in place of `a` and `b`: the graph is that of `M` and `e` in another group, where `2 e`
  stands for `a + b` and `e` is not its own opposite. This is the idea of the paper (`C' × C''`,
  Case 2, p. 56).
* **One of them in `M`**: `MoebiusLadder.lean`, when `M` is the multiples of an ordinary step.
* **Four steps that are their own opposites**: the first item leaves two such steps beside `e`. The
  two steps that `e` replaces are chosen so that neither is the sum of the two others. The paper
  (Case 3, p. 56) treats the case of 16 elements; the group can also have 8.
-/

@[expose] public section

namespace FourSteps

open SimpleGraph ColourSwitch SymmetricSteps

universe u

variable {A : Type u} [AddCommGroup A]

/-! ### One step round a circle of four in place of two -/

/-- The places of the circle `0`, `a`, `a + b`, `b`, at every height. -/
def circle (a b : A) (y : ℤ) : A := (y / 2) • (a + b) + (y % 2) • a

section circle

variable {a b : A} (ha : a + a = 0) (hb : b + b = 0)

theorem circle_even (k : ℤ) : circle a b (2 * k) = k • (a + b) := by
  rw [circle, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, zero_smul, add_zero]

theorem circle_odd (k : ℤ) : circle a b (2 * k + 1) = k • (a + b) + a := by
  rw [circle, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, one_smul]

theorem circle_add_even (y k : ℤ) : circle a b (y + 2 * k) = circle a b y + k • (a + b) := by
  rw [circle, circle, show (y + 2 * k) / 2 = y / 2 + k by omega,
    show (y + 2 * k) % 2 = y % 2 by omega, add_smul]
  abel

include ha hb in
theorem circle_step (y : ℤ) :
    (circle a b (y + 1) = circle a b y + a ∧ circle a b (y - 1) = circle a b y + b) ∨
      (circle a b (y + 1) = circle a b y + b ∧ circle a b (y - 1) = circle a b y + a) := by
  rcases Int.even_or_odd' y with ⟨k, rfl | rfl⟩
  · refine Or.inl ⟨by rw [circle_odd, circle_even], ?_⟩
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring, circle_odd, circle_even, sub_smul, one_smul]
    calc k • (a + b) - (a + b) + a = k • (a + b) - b := by abel
      _ = k • (a + b) + b := by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left hb]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, circle_odd, circle_even, add_smul, one_smul,
        add_assoc]
    · rw [show 2 * k + 1 - 1 = 2 * k by ring, circle_odd, circle_even, add_assoc, ha, add_zero]

end circle

/-- **One ordinary step in place of two that are their own opposites.** The subgroup `M` generates
the group with `a` and `b`, and holds neither. In another group, `M` and one step `e` give the same
graph, whatever the steps taken in `M`. -/
theorem exists_iso {A : Type u} [AddCommGroup A] {a b : A} (ha : a + a = 0) (hb : b + b = 0)
    {M : AddSubgroup A} (na : a ∉ M) (nb : b ∉ M) (ab : a ≠ b)
    (gen : M ⊔ AddSubgroup.closure {a, b} = ⊤) :
    ∃ (B : Type u) (_ : AddCommGroup B) (i : M →+ B) (e : B), Nonempty (B ≃ A) ∧
      Function.Injective i ∧ e + e ≠ 0 ∧ (∀ m, i m ≠ e ∧ i m + e ≠ 0) ∧
      (∀ T : Set M, AddSubgroup.closure T = ⊤ →
        AddSubgroup.closure (insert e (i '' T)) = ⊤) ∧
      ∀ T : Set M, Nonempty (circulantGraph (insert e (i '' T)) ≃g
        circulantGraph (insert a (insert b ((↑) '' T)))) := by
  have dbl : a + b + (a + b) = 0 := by
    rw [show a + b + (a + b) = (a + a) + (b + b) by abel, ha, hb, add_zero]
  have times : ∀ k : ℤ, k • (a + b) = 0 ∨ k • (a + b) = a + b := fun k => by
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact Or.inl (by
        rw [show (2 * l) • (a + b) = l • (a + b + (a + b)) by module, dbl, smul_zero])
    · exact Or.inr (by
        rw [show (2 * l + 1) • (a + b) = l • (a + b + (a + b)) + (a + b) by module, dbl, smul_zero,
          zero_add])
  -- the places that go to 0
  let N : AddSubgroup (M × ℤ) :=
    { carrier := {u | ∃ k : ℤ, u.2 = 2 * k ∧ (u.1 : A) + k • (a + b) = 0}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro u v ⟨k, h1, h2⟩ ⟨l, h3, h4⟩
        refine ⟨k + l, by rw [Prod.snd_add, h1, h3]; ring, ?_⟩
        rw [Prod.fst_add, AddSubgroup.coe_add, add_smul, add_add_add_comm, h2, h4, add_zero]
      neg_mem' := by
        rintro u ⟨k, h1, h2⟩
        refine ⟨-k, by rw [Prod.snd_neg, h1]; ring, ?_⟩
        rw [Prod.fst_neg, AddSubgroup.coe_neg, neg_smul, ← neg_add, h2, neg_zero] }
  have memN : ∀ u : M × ℤ, u ∈ N ↔ ∃ k : ℤ, u.2 = 2 * k ∧ (u.1 : A) + k • (a + b) = 0 :=
    fun u => Iff.rfl
  let g : M × ℤ → A := fun u => u.1 + circle a b u.2
  have same : ∀ u v : M × ℤ, g u = g v ↔ -u + v ∈ N := by
    rintro ⟨m, y⟩ ⟨m', y'⟩
    change (m : A) + circle a b y = m' + circle a b y' ↔ _
    rw [memN]
    change _ ↔ ∃ k : ℤ, -y + y' = 2 * k ∧ (-(m : A) + m') + k • (a + b) = 0
    constructor
    · intro h
      rcases Int.even_or_odd' (y' - y) with ⟨k, hk | hk⟩
      · refine ⟨k, by omega, ?_⟩
        rw [show y' = y + 2 * k by omega, circle_add_even] at h
        rw [show -(m : A) + m' + k • (a + b) =
          (m' + (circle a b y + k • (a + b))) - (m + circle a b y) by abel, h, sub_self]
      · exfalso
        rw [show y' = y + 1 + 2 * k by omega, circle_add_even] at h
        have mem : (m : A) - m' ∈ M := sub_mem m.2 m'.2
        have e : (m : A) - m' = circle a b (y + 1) - circle a b y + k • (a + b) := by
          rw [sub_eq_iff_eq_add]
          calc (m : A) = m + circle a b y - circle a b y := by abel
            _ = _ := by rw [h]; abel
        rcases circle_step ha hb y with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases times k with h2 | h2 <;>
          rw [h1, h2, add_sub_cancel_left] at e
        · exact na (by rwa [e, add_zero] at mem)
        · exact nb (by rwa [e, ← add_assoc, ha, zero_add] at mem)
        · exact nb (by rwa [e, add_zero] at mem)
        · exact na (by rwa [e, add_comm a, ← add_assoc, hb, zero_add] at mem)
    · rintro ⟨k, h1, h2⟩
      rw [show y' = y + 2 * k by omega, circle_add_even]
      calc (m : A) + circle a b y = m + circle a b y + (-(m : A) + m' + k • (a + b)) := by
            rw [h2, add_zero]
        _ = _ := by abel
  let q := QuotientAddGroup.mk' N
  have q_eq : ∀ {u v}, q u = q v ↔ g u = g v := fun {u v} => by
    rw [same]; exact QuotientAddGroup.eq
  have q0 : ∀ {u}, q u = 0 ↔ u ∈ N := fun {u} => QuotientAddGroup.eq_zero_iff u
  have qs : Function.Surjective q := QuotientAddGroup.mk'_surjective N
  have gs : Function.Surjective g := by
    intro x
    obtain ⟨m, hm, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (gen ▸ AddSubgroup.mem_top x)
    obtain ⟨u, v, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
    have own : ∀ {c : A}, c + c = 0 → ∀ k : ℤ, k • c = 0 ∨ k • c = c := fun {c} hc k => by
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · exact Or.inl (by rw [show (2 * l) • c = l • (c + c) by module, hc, smul_zero])
      · exact Or.inr (by
          rw [show (2 * l + 1) • c = l • (c + c) + c by module, hc, smul_zero, zero_add])
    suffices ∃ y, circle a b y = u • a + v • b by
      obtain ⟨y, hy⟩ := this
      exact ⟨(⟨m, hm⟩, y), by rw [← hy]⟩
    have c0 := circle_even (a := a) (b := b) 0
    have c1 := circle_odd (a := a) (b := b) 0
    have c2 := circle_even (a := a) (b := b) 1
    have c3 := circle_odd (a := a) (b := b) 1
    rcases own ha u with h | h <;> rcases own hb v with h' | h' <;> rw [h, h']
    · exact ⟨_, by rw [c0]; simp⟩
    · exact ⟨_, by rw [c3, one_smul, add_right_comm, ha]⟩
    · exact ⟨_, by rw [c1]; simp⟩
    · exact ⟨_, by rw [c2, one_smul]⟩
  let φ : (M × ℤ) ⧸ N ≃ A := Equiv.ofBijective (Quotient.lift g fun u v h =>
      (same u v).2 (QuotientAddGroup.leftRel_apply.1 h)) (by
    constructor
    · intro x y h
      obtain ⟨u, rfl⟩ := qs x
      obtain ⟨v, rfl⟩ := qs y
      exact q_eq.2 h
    · intro x
      obtain ⟨u, rfl⟩ := gs x
      exact ⟨q u, rfl⟩)
  have φq : ∀ u, φ (q u) = g u := fun _ => rfl
  let i : M →+ (M × ℤ) ⧸ N := q.comp (AddMonoidHom.inl M ℤ)
  let e : (M × ℤ) ⧸ N := q (0, 1)
  have φi : ∀ x m, φ (x + i m) = φ x + m := by
    intro x m
    obtain ⟨u, rfl⟩ := qs x
    change φ (q u + q (m, 0)) = _
    rw [← map_add, φq, φq]
    change ((u.1 + m : M) : A) + circle a b (u.2 + 0) = u.1 + circle a b u.2 + m
    rw [add_zero, AddSubgroup.coe_add]; abel
  have φe : ∀ x, (φ (x + e) = φ x + a ∧ φ (x - e) = φ x + b) ∨
      (φ (x + e) = φ x + b ∧ φ (x - e) = φ x + a) := by
    intro x
    obtain ⟨u, rfl⟩ := qs x
    have h1 : φ (q u + e) = u.1 + circle a b (u.2 + 1) := by
      change φ (q u + q (0, 1)) = _
      rw [← map_add, φq]
      change ((u.1 + 0 : M) : A) + circle a b (u.2 + 1) = _
      rw [add_zero]
    have h2 : φ (q u - e) = u.1 + circle a b (u.2 - 1) := by
      change φ (q u - q (0, 1)) = _
      rw [← map_sub, φq]
      change ((u.1 - 0 : M) : A) + circle a b (u.2 - 1) = _
      rw [sub_zero]
    rw [h1, h2, φq]
    change (_ = (u.1 : A) + circle a b u.2 + a ∧ _ = (u.1 : A) + circle a b u.2 + b) ∨
      (_ = (u.1 : A) + circle a b u.2 + b ∧ _ = (u.1 : A) + circle a b u.2 + a)
    simp only [add_assoc, add_right_inj]
    exact circle_step ha hb u.2
  refine ⟨(M × ℤ) ⧸ N, inferInstance, i, e, ⟨φ⟩, ?_, ?_, fun m => ⟨?_, ?_⟩, fun T hT => ?_,
    fun T => ⟨φ, ?_⟩⟩
  · refine (injective_iff_map_eq_zero i).2 fun m h => ?_
    obtain ⟨k, h1, h2⟩ := (memN _).1 (q0.1 h)
    have h1 : (0 : ℤ) = 2 * k := h1
    have h2 : (m : A) + k • (a + b) = 0 := h2
    obtain rfl : k = 0 := by omega
    exact Subtype.ext (by simpa using h2)
  · intro h
    change q (0, 1) + q (0, 1) = 0 at h
    rw [← map_add] at h
    obtain ⟨k, h1, h2⟩ := (memN _).1 (q0.1 h)
    have h1 : (1 + 1 : ℤ) = 2 * k := h1
    obtain rfl : k = 1 := by omega
    have h2 : ((0 + 0 : M) : A) + (1 : ℤ) • (a + b) = 0 := h2
    rw [add_zero, one_smul, AddSubgroup.coe_zero, zero_add] at h2
    exact ab (by rw [eq_neg_of_add_eq_zero_left h2, neg_eq_of_add_eq_zero_left hb])
  · intro h
    change q (m, 0) = q (0, 1) at h
    rw [← sub_eq_zero, ← map_sub] at h
    obtain ⟨k, h1, -⟩ := (memN _).1 (q0.1 h)
    have h1 : (0 - 1 : ℤ) = 2 * k := h1
    omega
  · intro h
    change q (m, 0) + q (0, 1) = 0 at h
    rw [← map_add] at h
    obtain ⟨k, h1, -⟩ := (memN _).1 (q0.1 h)
    have h1 : (0 + 1 : ℤ) = 2 * k := h1
    omega
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨m, y⟩, rfl⟩ := qs x
    have h1 : q (m, y) = i m + y • e := by
      change q (m, y) = q (m, 0) + y • q (0, 1)
      rw [← map_zsmul, ← map_add]
      congr 1
      ext <;> simp
    rw [h1]
    refine add_mem ?_ (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
    have h2 : i m ∈ (AddSubgroup.closure T).map i := ⟨m, by rw [hT]; trivial, rfl⟩
    rw [AddMonoidHom.map_closure] at h2
    exact AddSubgroup.closure_mono (Set.subset_insert _ _) h2
  · intro x y
    have na' : -a = a := neg_eq_of_add_eq_zero_left ha
    have nb' : -b = b := neg_eq_of_add_eq_zero_left hb
    -- the step `e` and its opposite are the steps `a` and `b`
    have he : (y = x + e ∨ y = x - e) ↔ (φ y = φ x + a ∨ φ y = φ x + b) := by
      rw [← φ.injective.eq_iff, ← φ.injective.eq_iff (a := y) (b := x - e)]
      rcases φe x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact or_comm
    have hi : ∀ x y, y - x ∈ i '' T ↔ φ y - φ x ∈ ((↑) '' T : Set A) := by
      intro x y
      constructor
      · rintro ⟨m, hm, h⟩
        refine ⟨m, hm, ?_⟩
        rw [show y = x + i m by rw [h]; abel, φi]; abel
      · rintro ⟨m, hm, h⟩
        refine ⟨m, hm, ?_⟩
        rw [eq_sub_iff_add_eq, add_comm, ← φ.injective.eq_iff, φi, h]; abel
    have flip : ∀ {G : Type u} [AddCommGroup G] (x y z : G), x = y + z ↔ y = x - z :=
      fun x y z => by rw [eq_sub_iff_add_eq, eq_comm]
    change (circulantGraph _).Adj (φ x) (φ y) ↔ _
    rw [circulantGraph_adj, circulantGraph_adj]
    simp only [Set.mem_insert_iff, hi, sub_eq_iff_eq_add', φ.injective.ne_iff]
    rw [flip x, flip (φ x) _ a, flip (φ x) _ b, sub_eq_add_neg _ a, sub_eq_add_neg _ b, na', nb']
    tauto

/-! ### Steps that are their own opposites -/

/-- **Two steps that are their own opposites** beside one that is not. -/
theorem isHamiltonDecomposableInto_of_two_own_opposites [Finite A] {s a b : A}
    (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b) (s2 : s + s ≠ 0)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 2 := by
  by_cases h1 : a ∈ AddSubgroup.zmultiples s
  · exact TurnBlocks.isHamiltonDecomposableInto_of_mem gen s2 ha hb a0 b0 ab h1
  by_cases h2 : b ∈ AddSubgroup.zmultiples s
  · rw [Set.pair_comm a b] at gen ⊢
    exact TurnBlocks.isHamiltonDecomposableInto_of_mem gen s2 hb ha b0 a0 ab.symm h2
  have gen' : AddSubgroup.zmultiples s ⊔ AddSubgroup.closure {a, b} = ⊤ := by
    rw [AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union, Set.singleton_union, gen]
  obtain ⟨B, _, i, e, ⟨φ⟩, inj, e2, ne, top, iso⟩ := exists_iso ha hb h1 h2 ab gen'
  have : Finite B := Finite.of_equiv A φ.symm
  let t : AddSubgroup.zmultiples s := ⟨s, AddSubgroup.mem_zmultiples s⟩
  have ht : AddSubgroup.closure {t} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, k, rfl⟩ -
    exact AddSubgroup.mem_closure_singleton.2 ⟨k, Subtype.ext rfl⟩
  have top := top _ ht
  obtain ⟨ψ⟩ := iso {t}
  rw [Set.image_singleton] at top ψ
  rw [Set.image_singleton] at ψ
  have set : ({s, a, b} : Set A) = insert a (insert b {(t : A)}) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, t]; tauto
  rw [set]
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1
    (isHamiltonDecomposableInto_two ⟨e2, fun h => s2 ?_, (ne t).1.symm, ?_⟩ top)
  · rw [← map_add, ← map_zero i] at h
    exact congrArg Subtype.val (inj h)
  · rw [add_comm]; exact (ne t).2

/-- Four steps that are their own opposites, when neither `a` nor `b` is `c + d`. -/
theorem isHamiltonDecomposableInto_of_ne_sum [Finite A] {a b c d : A} (ha : a + a = 0)
    (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0) (four : [0, a, b, c, d].Nodup)
    (h1 : a ≠ c + d) (h2 : b ≠ c + d) (gen : AddSubgroup.closure {a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at four
  obtain ⟨⟨a0, b0, c0, d0⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := four
  -- the group of `c` and `d`
  have own : ∀ {x : A}, x + x = 0 → ∀ k : ℤ, k • x = 0 ∨ k • x = x := fun {x} hx k => by
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact Or.inl (by rw [show (2 * l) • x = l • (x + x) by module, hx, smul_zero])
    · exact Or.inr (by
        rw [show (2 * l + 1) • x = l • (x + x) + x by module, hx, smul_zero, zero_add])
  have out : ∀ {x : A}, 0 ≠ x → x ≠ c → x ≠ d → x ≠ c + d → x ∉ AddSubgroup.closure {c, d} := by
    intro x x0 xc xd xs h
    obtain ⟨k, l, h⟩ := AddSubgroup.mem_closure_pair.1 h
    rcases own hc k with h3 | h3 <;> rcases own hd l with h4 | h4 <;> rw [h3, h4] at h
    · exact x0 (by rw [← h, add_zero])
    · exact xd (by rw [← h, zero_add])
    · exact xc (by rw [← h, add_zero])
    · exact xs h.symm
  have gen' : AddSubgroup.closure {c, d} ⊔ AddSubgroup.closure {a, b} = ⊤ := by
    rw [← AddSubgroup.closure_union, Set.union_comm, Set.insert_union, Set.singleton_union, gen]
  obtain ⟨B, _, i, e, ⟨φ⟩, inj, e2, -, top, iso⟩ :=
    exists_iso ha hb (out a0 ac ad h1) (out b0 bc bd h2) ab gen'
  have : Finite B := Finite.of_equiv A φ.symm
  let c' : AddSubgroup.closure {c, d} := ⟨c, AddSubgroup.subset_closure (by simp)⟩
  let d' : AddSubgroup.closure {c, d} := ⟨d, AddSubgroup.subset_closure (by simp)⟩
  have hT : AddSubgroup.closure {c', d'} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨k, l, h⟩ := AddSubgroup.mem_closure_pair.1 hx
    exact AddSubgroup.mem_closure_pair.2 ⟨k, l, Subtype.ext h⟩
  have top := top _ hT
  obtain ⟨ψ⟩ := iso {c', d'}
  rw [Set.image_pair] at top ψ
  rw [Set.image_pair] at ψ
  have zero : ∀ {x}, i x = 0 → x = 0 := fun h => inj (h.trans (map_zero i).symm)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1
    (isHamiltonDecomposableInto_of_two_own_opposites ?_ ?_ (fun h => c0 ?_) (fun h => d0 ?_)
      (fun h => cd ?_) e2 top)
  · rw [← map_add, ← map_zero i]; exact congrArg i (Subtype.ext hc)
  · rw [← map_add, ← map_zero i]; exact congrArg i (Subtype.ext hd)
  · exact (congrArg Subtype.val (zero h)).symm
  · exact (congrArg Subtype.val (zero h)).symm
  · exact congrArg Subtype.val (inj h)

/-- **Four steps that are their own opposites.** -/
theorem isHamiltonDecomposableInto_of_four_own_opposites [Finite A] {a b c d : A}
    (ha : a + a = 0) (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0)
    (four : [0, a, b, c, d].Nodup) (gen : AddSubgroup.closure {a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 2 := by
  have four' := four
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at four'
  obtain ⟨-, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := four'
  by_cases h1 : a = c + d
  · have e : ({a, b, c, d} : Set A) = {a, c, b, d} := by rw [Set.insert_comm b c]
    rw [e] at gen ⊢
    refine isHamiltonDecomposableInto_of_ne_sum ha hc hb hd
      ((((List.Perm.swap _ _ _).cons _).cons _).nodup_iff.1 four)
      (fun h => bc (add_right_cancel (h.symm.trans h1))) (fun h => ab ?_) gen
    rw [h1, h, add_assoc, hd, add_zero]
  by_cases h2 : b = c + d
  · have e : ({a, b, c, d} : Set A) = {b, c, a, d} := by
      rw [Set.insert_comm a b, Set.insert_comm a c]
    rw [e] at gen ⊢
    refine isHamiltonDecomposableInto_of_ne_sum hb hc ha hd
      ((((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).cons _).nodup_iff.1 four)
      (fun h => ac (add_right_cancel (h.symm.trans h2))) (fun h => ab ?_) gen
    rw [h2, h, add_assoc, hd, add_zero]
  exact isHamiltonDecomposableInto_of_ne_sum ha hb hc hd four h1 h2 gen

/-- **Four neighbours in a finite commutative group**: a set of four elements, without 0, that holds
the opposite of each of its elements and generates the group. The graph that joins `x` with `x + s`
for each `s` of the set splits into two Hamilton cycles. -/
theorem isHamiltonDecomposableInto [Finite A] {S : Finset A} (four : S.card = 4) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 2 := by
  classical
  have move := fun T => half (S := (S : Set A)) (T := T) neg gen
  rcases exists_pair neg with own | ⟨s, T, s2, sT, sT', rfl, neg, card⟩
  · obtain ⟨l, nd, len, rfl⟩ := exists_list four
    match l, len with
    | [a, b, c, d], _ =>
      obtain ⟨h1, h2⟩ := move {a, b, c, d} (by simp) (by simp)
      rw [h1]
      have h3 : [0, a, b, c, d].Nodup := List.nodup_cons.2 ⟨by simpa using zero, nd⟩
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at own
      exact isHamiltonDecomposableInto_of_four_own_opposites own.1 own.2.1 own.2.2.1 own.2.2.2 h3 h2
  rcases exists_pair neg with own | ⟨r, T, r2, rT, rT', rfl, neg, card'⟩
  · obtain ⟨l, nd, len, rfl⟩ := exists_list (T := T) (n := 2) (by omega)
    match l, len with
    | [a, b], _ =>
      obtain ⟨h1, h2⟩ := move {s, a, b} (by rintro x (rfl | rfl | rfl) <;> simp) (by simp)
      rw [h1]
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_cons, List.not_mem_nil, or_false,
        not_or, forall_eq_or_imp, forall_eq] at own zero
      exact isHamiltonDecomposableInto_of_two_own_opposites own.1 own.2 (Ne.symm zero.2.2.1)
        (Ne.symm zero.2.2.2) (by simpa using nd) s2 h2
  · obtain rfl : T = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨h1, h2⟩ := move {s, r} (by rintro x (rfl | rfl) <;> simp) (by simp)
    rw [h1]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or] at sT
    exact isHamiltonDecomposableInto_two
      ⟨s2, r2, sT.1, fun h => sT.2 (eq_neg_of_add_eq_zero_left h)⟩ h2

end FourSteps
