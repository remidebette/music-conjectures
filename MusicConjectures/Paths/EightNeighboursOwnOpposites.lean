module

public import Mathlib.Algebra.Group.MinimalAxioms
public import MusicConjectures.Paths.EightNeighbours

/-!
# Eight neighbours, two of them their own opposites, outside the subgroup of the six others

The theorems of `EightNeighbours.lean` choose one step `y` that is not its own opposite and ask
nothing of that kind of the six others, so they hold as they are when some of the six are their
own opposites. Here two such steps `a`, `b` are traded for one ordinary step.

* `Paths.Root c`: a commutative group `E` with one more element `e`, whose double is `c`.
* `Paths.Root.iso`: `E` is a subgroup that holds `a + b` and not `a`, and reaches everything with
  `a`; `a` and `b` are their own opposites. Steps taken in `E`, with `a` and `b`, give the graph of
  the same steps with `e` in `Root (a + b)`: the places `x`, `x + a`, `x + a + b`, `x + b` form a
  circle, and `e` goes once round it.
* **`EightSteps.isHamiltonDecomposableInto_of_two_own_opposites`**: eight neighbours in a group of
  52 elements or more; `a` and `b` are their own opposites and neither is in the subgroup that the
  six others generate; `a + b` is not one of the six, nor the difference of two of them. The graph
  splits into four Hamilton cycles. In `Root (a + b)` the step `e` has order 4, and
  `EightSteps.isHamiltonDecomposableInto_of_order_four` applies.

The circle of four is the idea of C. Fan, D. R. Lick and J. Liu, *Pseudo-Cartesian product and
hamiltonian decompositions of Cayley graphs on abelian groups*, Discrete Math. 158 (1996) 49–62
(Case 2, p. 56), used for four neighbours in `FourNeighboursAll.lean` (`FourSteps.exists_iso`,
which gives the other group without the order of its new step; `OwnOpposites.lean` compares the
two graphs for six neighbours when the other group is given). The statement for eight neighbours
and the proofs are our own.
-/

@[expose] public section

namespace Paths

open SimpleGraph

/-- The group `E` with one more element, whose double is `c`: `val` is the part in `E`, and `odd`
says whether the new element is added. -/
@[ext] structure Root {E : Type*} [AddCommGroup E] (c : E) where
  /-- The part in `E`. -/
  val : E
  /-- Whether the new element is added. -/
  odd : Bool

namespace Root

variable {E : Type*} [AddCommGroup E] {c : E}

instance : Zero (Root c) := ⟨⟨0, false⟩⟩

instance : Add (Root c) :=
  ⟨fun x y => ⟨x.val + y.val + (if x.odd && y.odd then c else 0), xor x.odd y.odd⟩⟩

instance : Neg (Root c) := ⟨fun x => ⟨-x.val - (if x.odd then c else 0), x.odd⟩⟩

theorem zero_def : (0 : Root c) = ⟨0, false⟩ := rfl

theorem add_def (x y : Root c) :
    x + y = ⟨x.val + y.val + (if x.odd && y.odd then c else 0), xor x.odd y.odd⟩ := rfl

theorem neg_def (x : Root c) : -x = ⟨-x.val - (if x.odd then c else 0), x.odd⟩ := rfl

instance : AddCommGroup (Root c) :=
  { AddGroup.ofLeftAxioms (G := Root c)
      (fun x y z => by
        rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> rcases z with ⟨z, _ | _⟩ <;>
          simp [add_def] <;> abel)
      (fun x => by rcases x with ⟨x, _ | _⟩ <;> simp [add_def, zero_def])
      (fun x => by
        rcases x with ⟨x, _ | _⟩
        · simp [add_def, neg_def, zero_def]
        · simp only [add_def, neg_def, zero_def, Bool.and_self, ite_true, Bool.xor_self]
          congr 1
          abel) with
    add_comm := fun x y => by
      rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp [add_def] <;> abel }

@[simp] theorem zero_val : (0 : Root c).val = 0 := rfl

@[simp] theorem zero_odd : (0 : Root c).odd = false := rfl

@[simp] theorem add_val (x y : Root c) :
    (x + y).val = x.val + y.val + (if x.odd && y.odd then c else 0) := rfl

@[simp] theorem add_odd (x y : Root c) : (x + y).odd = xor x.odd y.odd := rfl

@[simp] theorem neg_val (x : Root c) : (-x).val = -x.val - (if x.odd then c else 0) := rfl

@[simp] theorem neg_odd (x : Root c) : (-x).odd = x.odd := rfl

variable (c) in
/-- `E` in the larger group. -/
def of : E →+ Root c where
  toFun x := ⟨x, false⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

variable (c) in
/-- The new element. -/
def new : Root c := ⟨0, true⟩

@[simp] theorem of_val (x : E) : (of c x).val = x := rfl

@[simp] theorem of_odd (x : E) : (of c x).odd = false := rfl

@[simp] theorem new_val : (new c).val = 0 := rfl

@[simp] theorem new_odd : (new c).odd = true := rfl

theorem of_injective : Function.Injective (of c) := fun x y h => by simpa using congrArg val h

theorem new_add_new : new c + new c = of c c := by ext <;> simp

theorem eq_of (x : Root c) (h : x.odd = false) : x = of c x.val := by ext <;> simp [h]

theorem eq_of_add_new (x : Root c) (h : x.odd = true) : x = of c x.val + new c := by
  ext <;> simp [h]

/-- With `2 c = 0`, a multiple of `c` is 0 or `c`. -/
theorem zsmul_eq (hc : c + c = 0) (k : ℤ) : k • c = 0 ∨ k • c = c := by
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · exact Or.inl (by rw [show (2 * l) • c = l • (c + c) by module, hc, smul_zero])
  · exact Or.inr (by
      rw [show (2 * l + 1) • c = l • (c + c) + c by module, hc, smul_zero, zero_add])

/-- The multiples of the new element: `0`, `e`, `c` and `c + e`. -/
theorem val_of_mem_zmultiples (hc : c + c = 0) {x : Root c}
    (h : x ∈ AddSubgroup.zmultiples (new c)) : x.val = 0 ∨ x.val = c := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rw [show (2 * l) • new c = l • (new c + new c) by module, new_add_new, ← map_zsmul]
    exact zsmul_eq hc l
  · rw [show (2 * l + 1) • new c = l • (new c + new c) + new c by module, new_add_new,
      show l • of c c = of c (l • c) from (map_zsmul _ _ _).symm]
    simpa [-map_zsmul] using zsmul_eq hc l

theorem addOrderOf_new (hc : c + c = 0) (c0 : c ≠ 0) : addOrderOf (new c) = 4 := by
  refine addOrderOf_eq_prime_pow (p := 2) (n := 1) (fun h => c0 ?_) ?_
  · have := congrArg val h
    rw [pow_one, two_nsmul, new_add_new] at this
    simpa using this
  · rw [show (2 ^ (1 + 1) : ℕ) • new c = (new c + new c) + (new c + new c) by
      rw [show (2 ^ (1 + 1) : ℕ) = 4 by norm_num]; abel, new_add_new, ← map_add, hc, map_zero]

/-! ### The same graph in the first group -/

section place

variable {A : Type*} [AddCommGroup A] {a b : A} {E : AddSubgroup A} {c : E}

/-- The place that an element of the larger group stands for: the new element stands for `a`. -/
def place (a : A) (x : Root c) : A := x.val + (if x.odd then a else 0)

theorem place_bijective (ha : a + a = 0) (na : a ∉ E) (top : ∀ x, x ∈ E ∨ x + a ∈ E) :
    Function.Bijective (place a (c := c)) := by
  constructor
  · rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ h <;> simp only [place, Bool.false_eq_true, ite_false, ite_true,
      add_zero, add_left_inj] at h
    · exact Root.ext (Subtype.ext h) rfl
    · exact absurd (by rw [show a = x - y by rw [h]; abel]; exact sub_mem x.2 y.2) na
    · exact absurd (by rw [show a = y - x by rw [← h]; abel]; exact sub_mem y.2 x.2) na
    · exact Root.ext (Subtype.ext h) rfl
  · intro x
    rcases top x with h | h
    · exact ⟨⟨⟨x, h⟩, false⟩, by simp [place]⟩
    · exact ⟨⟨⟨x + a, h⟩, true⟩, by simp [place, add_assoc, ha]⟩

/-- One step in the larger group, seen in the first one: the new element is the step `a` from a
place of `E` and the step `b` from the others. -/
theorem place_add (hc : (c : A) = a + b) (ha : a + a = 0) (x d : Root c) :
    place a (x + d) =
      place a x + (d.val + if d.odd then (if x.odd then b else a) else 0) := by
  rcases x with ⟨x, _ | _⟩ <;> rcases d with ⟨d, _ | _⟩ <;>
    simp only [place, add_val, add_odd, Bool.false_and, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, Bool.xor_false, Bool.false_xor, Bool.xor_self,
      AddSubgroup.coe_add, add_zero, hc]
  · abel
  · abel
  · calc (x : A) + d + (a + b) = x + d + (a + b) + (a + a) - (a + a) := by abel
      _ = _ := by rw [ha]; abel

/-- **One step round the circle of four in place of `a` and `b`.** -/
theorem iso (ha : a + a = 0) (hb : b + b = 0) (na : a ∉ E) (hc : (c : A) = a + b)
    (top : ∀ x, x ∈ E ∨ x + a ∈ E) (T : Set E) :
    Nonempty (circulantGraph (insert (new c) (of c '' T)) ≃g
      circulantGraph (insert a (insert b ((↑) '' T : Set A)))) := by
  have nb : b ∉ E := fun h => na (by
    rw [show a = c - b by rw [hc]; abel]; exact sub_mem c.2 h)
  have na' : -a = a := neg_eq_of_add_eq_zero_left ha
  have nb' : -b = b := neg_eq_of_add_eq_zero_left hb
  have cc : (c : A) + c = 0 := by rw [hc, show a + b + (a + b) = (a + a) + (b + b) by abel, ha, hb,
    add_zero]
  have nc : -c = c := neg_eq_of_add_eq_zero_left (Subtype.ext cc)
  have out : ∀ (v : E) {w : A}, (w = a ∨ w = b) → (v : A) + w ∉ E := fun v w hw h => by
    have : w ∈ E := by rw [show w = v + w - v by abel]; exact sub_mem h v.2
    rcases hw with rfl | rfl
    exacts [na this, nb this]
  have inE : ∀ (v : E), (v : A) ∈ insert a (insert b ((↑) '' T : Set A)) ↔ v ∈ T := fun v => by
    constructor
    · rintro (h | h | ⟨t, ht, h⟩)
      · exact absurd (h ▸ v.2) na
      · exact absurd (h ▸ v.2) nb
      · rwa [← Subtype.ext h]
    · exact fun h => Or.inr (Or.inr ⟨v, h, rfl⟩)
  have off : ∀ (v : E) {w : A}, (w = a ∨ w = b) →
      ((v : A) + w ∈ insert a (insert b ((↑) '' T : Set A)) ↔ (v : A) + w = a ∨ (v : A) + w = b) :=
    fun v w hw => by
      constructor
      · rintro (h | h | ⟨t, -, h⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ t.2) (out v hw)
      · rintro (h | h)
        exacts [Or.inl h, Or.inr (Or.inl h)]
  let φ := Equiv.ofBijective (place a (c := c)) (place_bijective ha na top)
  refine ⟨φ, ?_⟩
  intro x y
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by abel⟩
  change (circulantGraph _).Adj (place a x) (place a (x + d)) ↔ _
  rw [circulantGraph_adj, circulantGraph_adj, place_add hc ha, left_eq_add, left_eq_add,
    sub_add_cancel_left, add_sub_cancel_left, sub_add_cancel_left, add_sub_cancel_left]
  rcases d with ⟨v, _ | _⟩
  · -- a step of `E`
    have e1 : (⟨v, false⟩ : Root c) = of c v := rfl
    have e2 : -(⟨v, false⟩ : Root c) = of c (-v) := by ext <;> simp
    have mem : ∀ u : E, of c u ∈ insert (new c) (of c '' T) ↔ u ∈ T := fun u => by
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · exact absurd (congrArg odd h) (by simp)
        · rwa [← of_injective h]
      · exact fun h => Or.inr ⟨u, h, rfl⟩
    simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [e2, e1, mem, mem, ← AddSubgroup.coe_neg, inE, inE]
    refine and_congr (not_congr ?_) Iff.rfl
    rw [← e1]
    constructor
    · intro h; exact Root.ext (Subtype.ext h) rfl
    · intro h; exact congrArg (fun z : Root c => (z.val : A)) h
  · -- the new element, or its opposite
    have mem : ∀ u : E, (⟨u, true⟩ : Root c) ∈ insert (new c) (of c '' T) ↔ u = 0 := fun u => by
      constructor
      · rintro (h | ⟨t, -, h⟩)
        · exact congrArg val h
        · exact absurd (congrArg odd h) (by simp)
      · rintro rfl; exact Or.inl rfl
    have e2 : -(⟨v, true⟩ : Root c) = ⟨-v - c, true⟩ := rfl
    have hw : (if x.odd = true then b else a) = a ∨ (if x.odd = true then b else a) = b := by
      cases x.odd <;> simp
    simp only [ite_true]
    generalize (if x.odd = true then b else a) = w at hw ⊢
    have nw : -w = w := by rcases hw with rfl | rfl <;> assumption
    have ne0 : (v : A) + w ≠ 0 := fun h => out v hw (h ▸ E.zero_mem)
    have ned : (⟨v, true⟩ : Root c) ≠ 0 := fun h => absurd (congrArg odd h) (by simp)
    have key : ∀ u : E, ((u : A) + w ∈ insert a (insert b ((↑) '' T : Set A)) ↔ u = 0 ∨ u = c) :=
      fun u => by
        rw [off u hw, ← Subtype.coe_inj, ← Subtype.coe_inj, hc, AddSubgroup.coe_zero]
        rcases hw with rfl | rfl
        · rw [add_eq_right, ← eq_sub_iff_add_eq, sub_eq_add_neg, na', add_comm b]
        · rw [add_eq_right, ← eq_sub_iff_add_eq, sub_eq_add_neg, nb', or_comm]
    have h1 : -v = 0 ↔ v = 0 := neg_eq_zero
    have h2 : -v = c ↔ v = c := by rw [neg_eq_iff_eq_neg, nc]
    have h3 : -v - c = 0 ↔ v = c := by rw [sub_eq_zero, neg_eq_iff_eq_neg, nc]
    rw [e2, mem, mem, show -((v : A) + w) = ((-v : E) : A) + w by
      rw [neg_add, nw, AddSubgroup.coe_neg], key, key, h1, h2, h3]
    exact ⟨fun h => ⟨ned, by tauto⟩, fun h => ⟨ne0, by tauto⟩⟩

end place

end Root

end Paths

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph Paths

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two of them their own opposites, outside the subgroup of the six
others.** The group has 52 elements or more, `a` and `b` are their own opposites, and neither is
in the subgroup that the six other steps generate. Their sum `a + b` is not one of the six, nor the
difference of two of them. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_own_opposites [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (a2 : a + a = 0) (b2 : b + b = 0) (ab : a ≠ b)
    (na : a ∉ AddSubgroup.closure ((S \ {a, b} : Finset A) : Set A))
    (nb : b ∉ AddSubgroup.closure ((S \ {a, b} : Finset A) : Set A))
    (size : 52 ≤ Nat.card A) (out : a + b ∉ S)
    (sep : ∀ x ∈ S \ {a, b}, ∀ x' ∈ S \ {a, b}, x - x' ≠ a + b) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  classical
  have na' : -a = a := neg_eq_of_add_eq_zero_left a2
  have nb' : -b = b := neg_eq_of_add_eq_zero_left b2
  have cc : a + b + (a + b) = 0 := by
    rw [show a + b + (a + b) = (a + a) + (b + b) by abel, a2, b2, add_zero]
  have c0 : a + b ≠ 0 := fun h => ab (by rw [eq_neg_of_add_eq_zero_left h, nb'])
  set L := S \ {a, b} with hL
  have memL : ∀ x, x ∈ L ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := fun x => by
    simp [hL, Finset.mem_sdiff]
  have cardL : L.card = 6 := by
    rw [hL, Finset.card_sdiff_of_subset (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hb⟩),
      Finset.card_pair ab, eight]
  have zeroL : 0 ∉ L := fun h => zero ((memL 0).1 h).1
  have negL : ∀ x ∈ L, -x ∈ L := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (memL x).1 hx
    exact (memL _).2 ⟨neg x h1, fun h => h2 (by rw [← neg_neg x, h, na']),
      fun h => h3 (by rw [← neg_neg x, h, nb'])⟩
  -- the subgroup of the six others and `a + b`
  set E := AddSubgroup.closure (insert (a + b) (L : Set A)) with hE
  have LE : ∀ x ∈ L, x ∈ E := fun x hx =>
    AddSubgroup.subset_closure (Or.inr (Finset.mem_coe.2 hx))
  have cE : a + b ∈ E := AddSubgroup.subset_closure (Or.inl rfl)
  have naE : a ∉ E := fun h => by
    have le : E ≤ AddSubgroup.closure (L : Set A) ⊔ AddSubgroup.zmultiples (a + b) :=
      (AddSubgroup.closure_le _).2 (by
        rintro x (rfl | hx)
        · exact (le_sup_right : _ ≤ AddSubgroup.closure (L : Set A) ⊔ _)
            (AddSubgroup.mem_zmultiples _)
        · exact (le_sup_left : AddSubgroup.closure (L : Set A) ≤ _)
            (AddSubgroup.subset_closure hx))
    obtain ⟨m, hm, z, hz, e⟩ := AddSubgroup.mem_sup.1 (le h)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    rcases Root.zsmul_eq cc k with h0 | h0 <;> rw [h0] at e
    · exact na (by rwa [← e, add_zero])
    · refine nb ?_
      have : m = b := by
        rw [← nb', ← sub_eq_zero, sub_neg_eq_add]
        calc m + b = m + (a + b) - a := by abel
          _ = 0 := by rw [e, sub_self]
      rwa [← this]
  have top : ∀ x, x ∈ E ∨ x + a ∈ E := fun x => by
    have all : E ⊔ AddSubgroup.zmultiples a = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      intro y hy
      by_cases h1 : y = a
      · exact h1 ▸ (le_sup_right : _ ≤ E ⊔ _) (AddSubgroup.mem_zmultiples _)
      by_cases h2 : y = b
      · rw [h2, show b = a + b - a by abel]
        exact sub_mem ((le_sup_left : E ≤ _) cE)
          ((le_sup_right : _ ≤ E ⊔ _) (AddSubgroup.mem_zmultiples _))
      · exact (le_sup_left : E ≤ _) (LE y ((memL y).2 ⟨hy, h1, h2⟩))
    obtain ⟨m, hm, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (all ▸ AddSubgroup.mem_top x)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    rcases Root.zsmul_eq a2 k with h0 | h0 <;> rw [h0]
    · exact Or.inl (by rwa [add_zero])
    · exact Or.inr (by rwa [add_assoc, a2, add_zero])
  -- the other group
  let c : E := ⟨a + b, cE⟩
  have cc' : c + c = 0 := Subtype.ext cc
  have c0' : c ≠ 0 := fun h => c0 (congrArg Subtype.val h)
  have : Finite (Root c) := Finite.of_injective (fun z : Root c => (z.val, z.odd))
    fun x y h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have cardB : Nat.card (Root c) = Nat.card A :=
    Nat.card_congr (Equiv.ofBijective _ (Root.place_bijective (c := c) a2 naE top))
  let T : Set E := {t | (t : A) ∈ L}
  obtain ⟨ψ⟩ := Root.iso a2 b2 naE (c := c) rfl top T
  have setA : insert a (insert b ((↑) '' T : Set A)) = (S : Set A) := by
    ext x
    constructor
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
      exacts [ha, hb, ((memL _).1 ht).1]
    · intro hx
      by_cases h1 : x = a
      · exact Or.inl h1
      by_cases h2 : x = b
      · exact Or.inr (Or.inl h2)
      · have := (memL x).2 ⟨hx, h1, h2⟩
        exact Or.inr (Or.inr ⟨⟨x, LE x this⟩, this, rfl⟩)
  -- its eight steps
  let I : Finset (Root c) := (L.subtype (· ∈ E)).image (Root.of c)
  have memI : ∀ z, z ∈ I ↔ ∃ t : E, (t : A) ∈ L ∧ Root.of c t = z := fun z => by
    simp [I, Finset.mem_image, Finset.mem_subtype]
  have oddI : ∀ z ∈ I, z.odd = false := fun z hz => by
    obtain ⟨t, -, rfl⟩ := (memI z).1 hz; rfl
  have negI : ∀ z ∈ I, -z ∈ I := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := (memI z).1 hz
    exact (memI _).2 ⟨-t, by simpa using negL _ ht, map_neg _ _⟩
  have cardI : I.card = 6 := by
    rw [Finset.card_image_of_injective _ Root.of_injective, Finset.card_subtype,
      Finset.filter_true_of_mem LE, cardL]
  have ne : Root.new c ≠ -Root.new c := fun h => c0' (by
    have := congrArg Root.val (eq_neg_iff_add_eq_zero.1 h)
    rw [Root.new_add_new] at this
    simpa using this)
  let SB : Finset (Root c) := insert (Root.new c) (insert (-Root.new c) I)
  have memSB : ∀ z, z ∈ SB ↔ z = Root.new c ∨ z = -Root.new c ∨ z ∈ I := fun z => by
    simp [SB]
  have eI : Root.new c ∉ I := fun h => by simpa using oddI _ h
  have eI' : -Root.new c ∉ I := fun h => by simpa using oddI _ h
  have rest : ∀ z, z ∈ SB \ {Root.new c, -Root.new c} → z ∈ I := fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
    rcases (memSB z).1 h1 with h | h | h
    · exact absurd (by simp [h]) h2
    · exact absurd (by simp [h]) h2
    · exact h
  have graphB : circulantGraph (SB : Set (Root c)) =
      circulantGraph (insert (Root.new c) (Root.of c '' T)) := by
    have hI : ∀ z, z ∈ Root.of c '' T ↔ z ∈ I := fun z => by
      rw [memI]; exact Iff.rfl
    refine SymmetricSteps.circulantGraph_congr fun z => ?_
    constructor
    · rintro (h | h)
      · rcases (memSB z).1 h with rfl | rfl | h
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl (neg_neg _))
        · exact Or.inl (Or.inr ((hI z).2 h))
      · rcases (memSB _).1 h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl (neg_inj.1 h))
        · exact Or.inr (Or.inr ((hI _).2 h))
    · rintro ((rfl | h) | (h | h))
      · exact Or.inl ((memSB _).2 (Or.inl rfl))
      · exact Or.inl ((memSB _).2 (Or.inr (Or.inr ((hI z).1 h))))
      · exact Or.inr ((memSB _).2 (Or.inl h))
      · exact Or.inr ((memSB _).2 (Or.inr (Or.inr ((hI _).1 h))))
  have four := isHamiltonDecomposableInto_of_order_four (S := SB)
    (by rw [Finset.card_insert_of_notMem (by simp [ne, eI]),
      Finset.card_insert_of_notMem eI', cardI])
    (fun h => by
      rcases (memSB 0).1 h with h | h | h
      · simpa using congrArg Root.odd h
      · simpa using congrArg Root.odd h
      · obtain ⟨t, ht, h⟩ := (memI 0).1 h
        rw [← map_zero (Root.of c)] at h
        exact zeroL (by rw [← AddSubgroup.coe_zero E, ← Root.of_injective h]; exact ht))
    (fun z hz => by
      rcases (memSB z).1 hz with rfl | rfl | h
      · exact (memSB _).2 (Or.inr (Or.inl rfl))
      · exact (memSB _).2 (Or.inl (neg_neg _))
      · exact (memSB _).2 (Or.inr (Or.inr (negI z h))))
    (by
      -- `E`, seen in the other group, is reached by the steps
      have inner : ∀ x : E, Root.of c x ∈ AddSubgroup.closure (SB : Set (Root c)) := by
        have le : E ≤ ((AddSubgroup.closure (SB : Set (Root c))).comap (Root.of c)).map
            E.subtype := by
          refine (AddSubgroup.closure_le _).2 ?_
          rintro y (rfl | hy)
          · refine ⟨c, ?_, rfl⟩
            change Root.of c c ∈ AddSubgroup.closure (SB : Set (Root c))
            rw [← Root.new_add_new]
            exact add_mem (AddSubgroup.subset_closure ((memSB _).2 (Or.inl rfl)))
              (AddSubgroup.subset_closure ((memSB _).2 (Or.inl rfl)))
          · exact ⟨⟨y, LE y hy⟩, AddSubgroup.subset_closure ((memSB _).2 (Or.inr (Or.inr
              ((memI _).2 ⟨⟨y, LE y hy⟩, hy, rfl⟩)))), rfl⟩
        intro x
        obtain ⟨x', h1, h2⟩ := le x.2
        rwa [← Subtype.ext (show (x' : A) = x from h2)]
      rw [eq_top_iff]
      rintro z -
      cases h : z.odd
      · rw [Root.eq_of z h]; exact inner _
      · rw [Root.eq_of_add_new z h]
        exact add_mem (inner _) (AddSubgroup.subset_closure ((memSB _).2 (Or.inl rfl))))
    (y := Root.new c) ((memSB _).2 (Or.inl rfl)) (Root.addOrderOf_new cc' c0')
    (by
      have h1 := (AddSubgroup.zmultiples (Root.new c)).index_mul_card
      rw [Nat.card_zmultiples, Root.addOrderOf_new cc' c0', cardB] at h1
      omega)
    (fun z hz h => by
      obtain ⟨t, ht, rfl⟩ := (memI z).1 (rest z hz)
      rcases Root.val_of_mem_zmultiples cc' h with h | h
      · exact zeroL (by rw [← AddSubgroup.coe_zero E, ← show t = 0 from h]; exact ht)
      · exact out ((memL _).1 (show a + b ∈ L by
          rw [show a + b = ((c : E) : A) from rfl, ← show t = c from h]; exact ht)).1)
    (fun z hz z' hz' h => by
      obtain ⟨t, ht, rfl⟩ := (memI z).1 (rest z hz)
      obtain ⟨t', ht', rfl⟩ := (memI z').1 (rest z' hz')
      rw [← map_sub] at h
      rcases Root.val_of_mem_zmultiples cc' h with h | h
      · rw [sub_eq_zero.1 (show t - t' = 0 from h)]
      · exact absurd (congrArg Subtype.val (show t - t' = c from h)) (sep t ht t' ht'))
  rw [← setA]
  exact (Iso.isHamiltonDecomposableInto_iff ψ).1 (graphB ▸ four)

end EightSteps
