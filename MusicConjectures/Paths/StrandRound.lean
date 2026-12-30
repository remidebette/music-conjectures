module

public import MusicConjectures.Paths.ClassOrder
public import MusicConjectures.Paths.StrandLevel

/-!
# The first round

The colours 0 and 1 are one tour in each class of `H`, and the colours 2 and 3 one tour in each
class of `K`. The first round of trades makes one tour of each of the colours 0 and 1, and the
colours 2 and 3 join the same classes of `K`, or, when `H` has two classes, one class each.

* `round`: any list of trades where each class has at most one lower neighbour for each colour.
* `round_of_lists`: the list of trades made of two lists of classes of `H` and two of `K`.
* **`exists_state`**: the first round.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A : Type*} [AddCommGroup A] {G : SimpleGraph A} {s : Fin 4 → A}
  {N : Fin 4 → AddSubgroup A → ℕ}
  {H K : AddSubgroup A}

/-- The functions told by the edges of a list, as functions on the classes. -/
theorem told_eq_said {E : Set (A × A)} :
    told K E = said fun Y : A ⧸ K → Bool => ∀ e ∈ E, Y (e.1 : A ⧸ K) = Y (e.2 : A ⧸ K) := by
  ext Z
  constructor
  · rintro ⟨f, g⟩
    have h : ∀ x : A, Z (x : A ⧸ K).out = Z x := fun x => by
      obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add K x
      rw [hl]; exact f x l l.2
    exact ⟨fun y => Z y.out, fun e he => by simp only [h]; exact g e he, fun x => (h x).symm⟩
  · rintro ⟨Y, h, e⟩
    refine ⟨fun x l hl => ?_, fun p hp => by rw [e, e]; exact h p hp⟩
    rw [e, e, QuotientAddGroup.mk_add_of_mem x hl]

variable [DecidableEq A]

/-- **Any list of trades** where the classes are joined to lower ones, each at most once for each
colour, and where the colours 0 and 1 join all classes of `H`. -/
theorem round [Finite A] (hs : Apart s) (top : H ⊔ K = ⊤)
    (room : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    (R₀ : Within G s N fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅)
    {nU : A ⧸ H → ℕ} (iU : Function.Injective nU) {nT : A ⧸ K → ℕ}
    {Λ : Type*} [Finite Λ] {p q : Λ → Fin 4} (hp : ∀ k, p k = 0 ∨ p k = 1)
    (hq : ∀ k, q k = 2 ∨ q k = 3) {x : Λ → A ⧸ H} {y : Λ → A ⧸ K}
    (lx : ∀ k, nU (x k - (s (q k) : A)) < nU (x k)) (ly : ∀ k, nT (y k - (s (p k) : A)) < nT (y k))
    (ix : ∀ k k', p k = p k' → x k = x k' → k = k') (iy : ∀ k k', q k = q k' → y k = y k' → k = k')
    (all : ∀ i, i = 0 ∨ i = 1 → ∀ z, nU z ≠ 0 → ∃ k, p k = i ∧ x k = z) :
    ∃ R, State G s K N R ∧ ∀ j, j = 2 ∨ j = 3 →
      R j = said fun Y => ∀ k, q k = j → Y (y k) = Y (y k - (s (p k) : A)) := by
  classical
  have := Fintype.ofFinite Λ
  let u : Λ → A := fun k => (x k).out - s (q k)
  let v : Λ → A := fun k => (y k).out - s (p k)
  have hu : ∀ k, (u k : A ⧸ H) = x k - (s (q k) : A) := fun k => by
    simp only [u, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
  have hv : ∀ k, (v k : A ⧸ K) = y k - (s (p k) : A) := fun k => by
    simp only [v, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
  have hu' : ∀ k, ((u k + s (q k) : A) : A ⧸ H) = x k := fun k => by
    simp only [u, sub_add_cancel, QuotientAddGroup.out_eq']
  have hv' : ∀ k, ((v k + s (p k) : A) : A ⧸ K) = y k := fun k => by
    simp only [v, sub_add_cancel, QuotientAddGroup.out_eq']
  have W := Within.many hs top room hp hq (u := u) (v := v) R₀ Finset.univ (fun k _ => by
      obtain ⟨Y, h1, h2⟩ := exists_cut (num := nU) (Λ := {k' // p k' = p k})
        (t := fun k' => x k') (π := fun k' => x k' - (s (q k') : A))
        (fun k₁ k₂ h => Subtype.ext (ix _ _ (k₁.2.trans k₂.2.symm) h)) (fun k' => lx k') ⟨k, rfl⟩
      refine ⟨fun z => Y z, fun z l hl => by
        simp only [QuotientAddGroup.mk_add_of_mem z hl], ?_, ?_⟩
      · simp only [hu, hu']; exact h1
      · intro k' _ hk h
        simp only [hu, hu']
        exact h2 ⟨k', h⟩ fun h => hk (congrArg Subtype.val h)) (fun k _ => by
      obtain ⟨Y, h1, h2⟩ := exists_cut (num := nT) (Λ := {k' // q k' = q k})
        (t := fun k' => y k') (π := fun k' => y k' - (s (p k') : A))
        (fun k₁ k₂ h => Subtype.ext (iy _ _ (k₁.2.trans k₂.2.symm) h)) (fun k' => ly k') ⟨k, rfl⟩
      refine ⟨fun z => Y z, fun z l hl => by
        simp only [QuotientAddGroup.mk_add_of_mem z hl], ?_, ?_⟩
      · simp only [hv, hv']; exact h1
      · intro k' _ hk h
        simp only [hv, hv']
        exact h2 ⟨k', h⟩ fun h => hk (congrArg Subtype.val h))
  refine ⟨_, ⟨W, ?_, ?_⟩, ?_⟩
  · intro i hi Z hZ
    simp only [hi, ite_true, told_eq_said] at hZ
    obtain ⟨Y, h, e⟩ := hZ
    intro z z'
    rw [e, e]
    refine const_of_tree (num := nU) (Λ := {k' // p k' = i}) (t := fun k' => x k')
      (π := fun k' => x k' - (s (q k') : A)) iU (fun k' => lx k') (fun z hz => ?_) (fun k => ?_) _ _
    · obtain ⟨k, h1, h2⟩ := all i hi z hz
      exact ⟨⟨k, h1⟩, h2⟩
    · have := h (u k + s (q k), u k) ⟨k, by simp, Or.inl ⟨k.2, rfl⟩⟩
      simp only [hu, hu'] at this
      exact this
  · intro j hj Z hZ
    have : ¬ (j = 0 ∨ j = 1) := by rcases hj with rfl | rfl <;> decide
    simp only [this, ite_false] at hZ
    exact hZ.1
  · intro j hj
    have n1 : ¬ (j = 0 ∨ j = 1) := by rcases hj with rfl | rfl <;> decide
    simp only [n1, ite_false, told_eq_said]
    refine said_congr fun Y => ⟨fun h k hk => ?_, ?_⟩
    · have := h (v k + s (p k), v k) ⟨k, by simp, Or.inr ⟨hk, rfl⟩⟩
      simp only [hv, hv'] at this
      exact this
    · rintro h e ⟨k, -, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · exact absurd (h1 ▸ hp k) n1
      · simp only [hv, hv']
        exact h k h1

/-- One of the colours 0 and 1. -/
def low (β : Bool) : Fin 4 := bif β then 1 else 0

/-- One of the colours 2 and 3. -/
def high (β : Bool) : Fin 4 := bif β then 3 else 2

/-- One element of a list, of one of two kinds. -/
def pick {V : Type*} {n : ℕ} (f : Fin n ⊕ Fin n → V) (i : Fin n) (β : Bool) : V :=
  bif β then f (Sum.inr i) else f (Sum.inl i)

theorem pick_inj {V : Type*} {n : ℕ} {f : Fin n ⊕ Fin n → V} (hf : Function.Injective f)
    {i i' : Fin n} {β β' : Bool} (h : pick f i β = pick f i' β') : i = i' ∧ β = β' := by
  cases β <;> cases β' <;> simpa [pick] using hf h

theorem low_inj {β β' : Bool} (h : low β = low β') : β = β' := by revert β β'; decide

theorem high_inj {β β' : Bool} (h : high β = high β') : β = β' := by revert β β'; decide

/-- **The trades from two pairs of lists.** Each class of the lists `f` is used by the colours 0 and
1, and each class of the lists `g` by the colours 2 and 3. If `e` holds, there are two more trades,
with the classes `w` and `w'`. -/
theorem round_of_lists [Finite A] (hs : Apart s) (top : H ⊔ K = ⊤)
    (room : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    (R₀ : Within G s N fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅)
    {nU : A ⧸ H → ℕ} (iU : Function.Injective nU) {nT : A ⧸ K → ℕ} {n : ℕ}
    {f : Fin n ⊕ Fin n → A ⧸ H} {g : Fin n ⊕ Fin n → A ⧸ K} (hf : Function.Injective f)
    (hg : Function.Injective g)
    (f1 : ∀ i β, nU (pick f i β - (s (high β) : A)) < nU (pick f i β))
    (g1 : ∀ i β, nT (pick g i β - (s (low β) : A)) < nT (pick g i β)) {e : Prop} {w : A ⧸ H}
    {w' : A ⧸ K} (hw : e → ∀ β, nU (w - (s (high β) : A)) < nU w)
    (hw' : e → ∀ β, nT (w' - (s (low β) : A)) < nT w') (nw : e → ∀ i β, pick f i β ≠ w)
    (nw' : e → ∀ i β, pick g i β ≠ w')
    (all : ∀ z, nU z ≠ 0 → (∃ i β, pick f i β = z) ∨ (e ∧ z = w)) :
    ∃ R, State G s K N R ∧ ∀ β, R (high β) = said fun Y =>
      (∀ i β', Y (pick g i β') = Y (pick g i β' - (s (low β') : A))) ∧
      (e → Y w' = Y (w' - (s (low β) : A))) := by
  classical
  let Λ := (Fin n × Bool × Bool) ⊕ {β : Bool // e}
  let p : Λ → Fin 4 := Sum.elim (fun k => low k.2.1) fun k => low k.1
  let q : Λ → Fin 4 := Sum.elim (fun k => high k.2.2) fun k => high k.1
  let x : Λ → A ⧸ H := Sum.elim (fun k => pick f k.1 k.2.2) fun _ => w
  let y : Λ → A ⧸ K := Sum.elim (fun k => pick g k.1 k.2.1) fun _ => w'
  have l01 : ∀ β, low β = 0 ∨ low β = 1 := by decide
  have h23 : ∀ β, high β = 2 ∨ high β = 3 := by decide
  obtain ⟨R, S, h⟩ := round hs top room R₀ iU (nT := nT) (p := p) (q := q) (x := x) (y := y)
    (by rintro (k | k) <;> exact l01 _) (by rintro (k | k) <;> exact h23 _)
    (by rintro (k | k); exacts [f1 _ _, hw k.2 _]) (by rintro (k | k); exacts [g1 _ _, hw' k.2 _])
    (by
      rintro (⟨i, β, γ⟩ | ⟨β, h⟩) (⟨i', β', γ'⟩ | ⟨β', h'⟩) h1 h2
      · obtain ⟨rfl, rfl⟩ := pick_inj hf h2
        obtain rfl := low_inj h1
        rfl
      · exact absurd h2 (nw h' _ _)
      · exact absurd h2.symm (nw h _ _)
      · obtain rfl := low_inj h1
        rfl)
    (by
      rintro (⟨i, β, γ⟩ | ⟨β, h⟩) (⟨i', β', γ'⟩ | ⟨β', h'⟩) h1 h2
      · obtain ⟨rfl, rfl⟩ := pick_inj hg h2
        obtain rfl := high_inj h1
        rfl
      · exact absurd h2 (nw' h' _ _)
      · exact absurd h2.symm (nw' h _ _)
      · obtain rfl := high_inj h1
        rfl)
    (by
      intro i hi z hz
      obtain ⟨β, rfl⟩ : ∃ β, low β = i := by
        rcases hi with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      rcases all z hz with ⟨i, γ, h⟩ | ⟨h, rfl⟩
      · exact ⟨Sum.inl (i, β, γ), rfl, h⟩
      · exact ⟨Sum.inr ⟨β, h⟩, rfl, rfl⟩)
  refine ⟨R, S, fun γ => ?_⟩
  rw [h _ (h23 γ)]
  refine said_congr fun Y => ⟨fun h => ⟨fun i β => h (Sum.inl (i, β, γ)) rfl,
    fun e => h (Sum.inr ⟨γ, e⟩) rfl⟩, ?_⟩
  rintro ⟨h1, h2⟩ (⟨i, β, γ'⟩ | ⟨β, h⟩) hk
  · exact h1 i β
  · obtain rfl := high_inj hk
    exact h2 h

/-! ### The lists -/

section Lists

variable {Q : Type*} [AddCommGroup Q] [Finite Q] [DecidableEq Q] {a b w : Q} {num : Q → ℕ}
  {P P' : Finset Q} {n : ℕ} {f : Fin n ⊕ Fin n → Q}

/-- All elements but the first have a lower neighbour. -/
theorem Order.card_union (O : Order a b num P P' w) :
    (P ∪ P').card + 1 = Nat.card Q ∧ ∀ x, x ∈ P ∪ P' ↔ num x ≠ 0 := by
  have := Fintype.ofFinite Q
  obtain ⟨z, -, hz'⟩ := Finset.exists_min_image Finset.univ num ⟨0, Finset.mem_univ _⟩
  have hz : ∀ x, num z ≤ num x := fun x => hz' x (Finset.mem_univ x)
  have z0 : num z = 0 := by
    by_contra h
    rcases O.cover z h with h | h
    · exact absurd (O.low z h) (not_lt.2 (hz _))
    · exact absurd (O.low' z h) (not_lt.2 (hz _))
  have key : ∀ x, x ∈ P ∪ P' ↔ num x ≠ 0 := fun x => by
    rw [Finset.mem_union]
    refine ⟨?_, O.cover x⟩
    rintro (h | h)
    · have := O.low x h; omega
    · have := O.low' x h; omega
  have e : P ∪ P' = Finset.univ.erase z := by
    ext x
    rw [key, Finset.mem_erase, ← z0]
    simp [O.inj.eq_iff]
  refine ⟨?_, key⟩
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
  have : 0 < Nat.card Q := Nat.card_pos
  omega

/-- Two lists that avoid a set `D`. -/
theorem Order.lists (O : Order a b num P P' w) (D : Finset Q) (h : n + (P ∩ D).card ≤ P.card)
    (h' : n + (P' ∩ D).card ≤ P'.card) (u : 2 * n + 1 + D.card ≤ Nat.card Q) :
    ∃ f : Fin n ⊕ Fin n → Q, Function.Injective f ∧ (∀ i, f (Sum.inl i) ∈ P) ∧
      (∀ i, f (Sum.inr i) ∈ P') ∧ ∀ i, f i ∉ D := by
  have c : ∀ S : Finset Q, (S \ D).card + (S ∩ D).card = S.card := fun S =>
    Finset.card_sdiff_add_card_inter S D
  have c1 := c P
  have c2 := c P'
  have c3 := c (P ∪ P')
  have c4 := O.card_union.1
  have c5 : ((P ∪ P') ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨f, inj, f1, f2⟩ := exists_choice (P := P \ D) (P' := P' \ D) (q := n) (by omega)
    (by omega) (by rw [← Finset.union_sdiff_distrib]; omega)
  refine ⟨f, inj, fun i => (Finset.mem_sdiff.1 (f1 i)).1,
    fun i => (Finset.mem_sdiff.1 (f2 i)).1, ?_⟩
  rintro (i | i)
  exacts [(Finset.mem_sdiff.1 (f1 i)).2, (Finset.mem_sdiff.1 (f2 i)).2]

/-- Lists that are long enough have all elements. -/
theorem Order.full (O : Order a b num P P' w) (hf : Function.Injective f)
    (f1 : ∀ i, f (Sum.inl i) ∈ P) (f2 : ∀ i, f (Sum.inr i) ∈ P') (D : Finset Q)
    (hD : D ⊆ P ∪ P') (f3 : ∀ i, f i ∉ D) (c : 2 * n + 1 + D.card = Nat.card Q) (z : Q)
    (hz : num z ≠ 0) (zD : z ∉ D) : ∃ i β, pick f i β = z := by
  have e : Finset.univ.image f = (P ∪ P') \ D := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i | i, -, rfl⟩ := Finset.mem_image.1 hx
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (f1 i), f3 _⟩
      · exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (f2 i), f3 _⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Finset.card_sdiff_of_subset hD]
      have := O.card_union.1
      omega
  have : z ∈ Finset.univ.image f := by
    rw [e, Finset.mem_sdiff]
    exact ⟨(O.card_union.2 z).2 hz, zD⟩
  obtain ⟨i | i, -, h⟩ := Finset.mem_image.1 this
  exacts [⟨i, false, h⟩, ⟨i, true, h⟩]

/-- Lists that have the two elements next to the last one. -/
theorem Order.lists_square (O : Order a b num P P' w) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (n1 : 1 ≤ n) (c : 2 * n + 2 ≤ Nat.card Q) :
    ∃ f : Fin n ⊕ Fin n → Q, Function.Injective f ∧ (∀ i, f (Sum.inl i) ∈ P) ∧
      (∀ i, f (Sum.inr i) ∈ P') ∧ (∀ i, f i ≠ w) ∧ (∃ i, f (Sum.inl i) = w - b) ∧
      ∃ i, f (Sum.inr i) = w - a := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := O.square (by omega)
  have wa : w - a ≠ w := fun h => ha (by simpa using h)
  have wb : w - b ≠ w := fun h => hb (by simpa using h)
  have wab : w - a ≠ w - b := fun h => ab (by simpa using h)
  let D : Finset Q := {w, w - a, w - b}
  have cD : D.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, wa.symm, wb.symm, wab, rfl⟩
  have c1 : (P ∩ D).card ≤ 3 := cD ▸ Finset.card_le_card Finset.inter_subset_right
  have c2 : (P' ∩ D).card ≤ 3 := cD ▸ Finset.card_le_card Finset.inter_subset_right
  have h1 := O.half
  have h2 := O.half'
  have c3 : w - a ∉ P → (P ∩ D).card ≤ 2 := fun h => by
    refine (Finset.card_le_card (t := {w, w - b}) fun x hx => ?_).trans Finset.card_le_two
    simp only [D, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨h', rfl | rfl | rfl⟩
    exacts [Or.inl rfl, absurd h' h, Or.inr rfl]
  have c4 : w - b ∉ P' → (P' ∩ D).card ≤ 2 := fun h => by
    refine (Finset.card_le_card (t := {w, w - a}) fun x hx => ?_).trans Finset.card_le_two
    simp only [D, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨h', rfl | rfl | rfl⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd h' h]
  obtain ⟨g, inj, g1, g2, g3⟩ := O.lists (n := r) D
    (by by_cases h : w - a ∈ P; · have := s3 h; omega
        · have := c3 h; omega)
    (by by_cases h : w - b ∈ P'; · have := s4 h; omega
        · have := c4 h; omega) (by omega)
  have ga : ∀ i, g i ≠ w - a := fun i h => g3 i (by simp [D, h])
  have gb : ∀ i, g i ≠ w - b := fun i h => g3 i (by simp [D, h])
  refine ⟨Sum.elim (Fin.cons (w - b) fun i => g (Sum.inl i))
    (Fin.cons (w - a) fun i => g (Sum.inr i)), ?_, ?_, ?_, ?_, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · rintro (i | i) (j | j) h
    all_goals
      revert h
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        intro h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ] at h
    all_goals first
      | rfl
      | exact absurd h (ga _)
      | exact absurd h (gb _)
      | exact absurd h.symm (ga _)
      | exact absurd h.symm (gb _)
      | exact absurd h wab
      | exact absurd h.symm wab
      | (have := inj h; simp_all)
  · exact fun i => Fin.cases s1 (fun i => g1 i) i
  · exact fun i => Fin.cases s2 (fun i => g2 i) i
  · rintro (i | i)
    · exact Fin.cases wb (fun i h => g3 (Sum.inl i) (by
        rw [show g (Sum.inl i) = w from h]; simp [D])) i
    · exact Fin.cases wa (fun i h => g3 (Sum.inr i) (by
        rw [show g (Sum.inr i) = w from h]; simp [D])) i

end Lists

/-- **The first round.** The colours 0 and 1 become one tour each, and the colours 2 and 3 have the
same tours. -/
theorem exists_state [Finite A] (hs : Apart s) (top : H ⊔ K = ⊤)
    (room : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      2 * N i (H ⊓ K) + 2 * N j (H ⊓ K) < Nat.card (H ⊓ K : AddSubgroup A))
    (R₀ : Within G s N fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅) (B : Ground s K N)
    {nU : A ⧸ H → ℕ} {PU PU' : Finset (A ⧸ H)} {w : A ⧸ H}
    (OU : Order (s 2 : A ⧸ H) (s 3 : A ⧸ H) nU PU PU' w)
    {nT : A ⧸ K → ℕ} {PT PT' : Finset (A ⧸ K)} {w' : A ⧸ K}
    (OT : Order (s 0 : A ⧸ K) (s 1 : A ⧸ K) nT PT PT' w')
    (gen : AddSubgroup.closure {(s 0 : A ⧸ K), (s 1 : A ⧸ K)} = ⊤)
    (le : Nat.card (A ⧸ H) ≤ Nat.card (A ⧸ K)) :
    ∃ R, State G s K N R ∧ R 2 = R 3 := by
  classical
  have a0 : (s 0 : A ⧸ K) ≠ 0 := fun h =>
    B.out 0 (Or.inl rfl) ((QuotientAddGroup.eq_zero_iff _).1 h)
  have b0 : (s 1 : A ⧸ K) ≠ 0 := fun h =>
    B.out 1 (Or.inr rfl) ((QuotientAddGroup.eq_zero_iff _).1 h)
  have u1 := OU.half
  have u2 := OU.half'
  have t1 := OT.half
  have t2 := OT.half'
  have pos : 0 < Nat.card (A ⧸ H) := Nat.card_pos
  have lowU : ∀ {n} {f : Fin n ⊕ Fin n → A ⧸ H}, (∀ i, f (Sum.inl i) ∈ PU) →
      (∀ i, f (Sum.inr i) ∈ PU') → ∀ i β, nU (pick f i β - (s (high β) : A)) < nU (pick f i β) := by
    rintro n f h h' i (_ | _)
    exacts [OU.low _ (h i), OU.low' _ (h' i)]
  have lowT : ∀ {n} {f : Fin n ⊕ Fin n → A ⧸ K}, (∀ i, f (Sum.inl i) ∈ PT) →
      (∀ i, f (Sum.inr i) ∈ PT') → ∀ i β, nT (pick f i β - (s (low β) : A)) < nT (pick f i β) := by
    rintro n f h h' i (_ | _)
    exacts [OT.low _ (h i), OT.low' _ (h' i)]
  have ne : ∀ {V : Type _} {n} {f : Fin n ⊕ Fin n → V} {w}, (∀ i, f i ≠ w) →
      ∀ i β, pick f i β ≠ w := by
    rintro V n f w h i (_ | _)
    exacts [h _, h _]
  have one : ∀ {V : Type _} [DecidableEq V] (P : Finset V) (w : V), (P ∩ {w}).card ≤ 1 :=
    fun P w => (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_singleton w).le
  obtain ⟨n, hn | hn⟩ : ∃ n, Nat.card (A ⧸ H) = 2 * n + 1 ∨ Nat.card (A ⧸ H) = 2 * n + 2 :=
    ⟨(Nat.card (A ⧸ H) - 1) / 2, by omega⟩
  · -- an odd number of classes
    obtain ⟨f, hf, f1, f2, f3⟩ := OU.lists (n := n) ∅ (by simp; omega) (by simp; omega)
      (by simp; omega)
    obtain ⟨g, hg, g1, g2, -⟩ := OT.lists (n := n) ∅ (by simp; omega) (by simp; omega)
      (by simp; omega)
    obtain ⟨R, S, h⟩ := round_of_lists hs top room R₀ OU.inj hf hg (lowU f1 f2) (lowT g1 g2)
      (e := False) (w := w) (w' := w') (by simp) (by simp) (by simp) (by simp) (fun z hz =>
        Or.inl (OU.full hf f1 f2 ∅ (by simp) f3 (by simp; omega) z hz (by simp)))
    exact ⟨R, S, (h false).trans ((said_congr fun Y => by simp).trans (h true).symm)⟩
  -- an even number
  obtain ⟨f, hf, f1, f2, f3⟩ := OU.lists (n := n) {w} (by have := one PU w; omega)
    (by have := one PU' w; omega) (by simp; omega)
  have hwU : ∀ β, nU (w - (s (high β) : A)) < nU w := by
    rintro (_ | _)
    exacts [OU.low _ OU.mem.1, OU.low' _ OU.mem.2]
  have hwT : ∀ β, nT (w' - (s (low β) : A)) < nT w' := by
    rintro (_ | _)
    exacts [OT.low _ OT.mem.1, OT.low' _ OT.mem.2]
  have fullU : ∀ z, nU z ≠ 0 → (∃ i β, pick f i β = z) ∨ (True ∧ z = w) := fun z hz => by
    by_cases h : z = w
    · exact Or.inr ⟨trivial, h⟩
    · exact Or.inl (OU.full hf f1 f2 {w} (by simp [OU.mem.1]) f3 (by simp; omega) z hz (by simpa))
  have go : ∀ {g : Fin n ⊕ Fin n → A ⧸ K}, Function.Injective g → (∀ i, g (Sum.inl i) ∈ PT) →
      (∀ i, g (Sum.inr i) ∈ PT') → (∀ i, g i ≠ w') → _ := fun hg g1 g2 g3 =>
    round_of_lists hs top room R₀ OU.inj hf hg (lowU f1 f2) (lowT g1 g2)
      (e := True) (w := w) (w' := w') (fun _ => hwU) (fun _ => hwT)
      (fun _ => ne fun i h => f3 i (by simp [h])) (fun _ => ne g3) fullU
  by_cases sq : (s 0 : A ⧸ K) ≠ (s 1 : A ⧸ K) ∧ 1 ≤ n
  · obtain ⟨g, hg, g1, g2, g3, ⟨i, hi⟩, i', hi'⟩ := OT.lists_square a0 b0 sq.1 sq.2 (by omega)
    obtain ⟨R, S, h⟩ := go hg g1 g2 g3
    refine ⟨R, S, (h false).trans ((said_congr fun Y => and_congr_right fun l => ?_).trans
      (h true).symm)⟩
    have k1 := l i false
    have k2 := l i' true
    simp only [pick, low, Bool.cond_false, Bool.cond_true, hi, hi'] at k1 k2 ⊢
    rw [k1, k2, sub_right_comm]
  obtain ⟨g, hg, g1, g2, g3⟩ := OT.lists (n := n) {w'} (by have := one PT w'; omega)
    (by have := one PT' w'; omega) (by simp; omega)
  obtain ⟨R, S, h⟩ := go hg g1 g2 fun i h => g3 i (by simp [h])
  by_cases ab : (s 0 : A ⧸ K) = (s 1 : A ⧸ K)
  · refine ⟨R, S, (h false).trans ((said_congr fun Y => ?_).trans (h true).symm)⟩
    simp only [low, Bool.cond_false, Bool.cond_true, ab]
  -- two classes of `H`
  obtain rfl : n = 0 := by
    by_contra h0
    exact sq ⟨ab, by omega⟩
  have r2 : R 2 = said fun Y : A ⧸ K → Bool => Y w' = Y (w' - (s 0 : A ⧸ K)) :=
    (h false).trans (said_congr fun Y => by simp [low])
  have r3 : R 3 = said fun Y : A ⧸ K → Bool => Y w' = Y (w' - (s 1 : A ⧸ K)) :=
    (h true).trans (said_congr fun Y => by simp [low])
  have opp : (s 0 : A ⧸ K) ≠ -(s 1 : A ⧸ K) := fun h => ab (OT.ne h)
  -- one step is a multiple of the other
  have mult : ∀ {x y : A ⧸ K}, AddSubgroup.closure {x, y} = ⊤ → y ≠ 0 → x ≠ y → x ≠ -y →
      (∃ n : ℕ, y = n • x) → (∀ z, z ∈ AddSubgroup.zmultiples x) ∧
        ∃ μ, 2 ≤ μ ∧ μ + 2 ≤ addOrderOf x ∧ y = μ • x := by
    rintro x y gen y0 xy xy' ⟨n, hn⟩
    constructor
    · have : AddSubgroup.closure {x, y} ≤ AddSubgroup.zmultiples x := by
        rw [AddSubgroup.closure_le]
        rintro z (rfl | rfl)
        exacts [AddSubgroup.mem_zmultiples _, hn ▸ AddSubgroup.nsmul_mem_zmultiples _ _]
      exact fun z => this (gen ▸ AddSubgroup.mem_top z)
    · have m0 : 0 < addOrderOf x := addOrderOf_pos x
      have h1 : y = (n % addOrderOf x) • x := by rw [hn, mod_addOrderOf_nsmul]
      have h2 := Nat.mod_lt n m0
      refine ⟨_, ?_, ?_, h1⟩
      · by_contra h
        have : n % addOrderOf x = 0 ∨ n % addOrderOf x = 1 := by omega
        rcases this with h | h
        · exact y0 (by rw [h1, h, zero_smul])
        · exact xy (by rw [h1, h, one_smul])
      · by_contra h
        have h3 : n % addOrderOf x + 1 = addOrderOf x := by omega
        refine xy' (eq_neg_of_add_eq_zero_left ?_)
        rw [h1, add_comm, ← succ_nsmul, h3, addOrderOf_nsmul_eq_zero]
  by_cases h01 : ∃ n : ℕ, (s 1 : A ⧸ K) = n • (s 0 : A ⧸ K)
  · obtain ⟨z, μ, m1, m2, hμ⟩ := mult gen b0 ab opp h01
    exact S.level_ring B (i := 0) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) m1 m2 z r2
      (by rw [← hμ]; exact r3)
  by_cases h10 : ∃ n : ℕ, (s 0 : A ⧸ K) = n • (s 1 : A ⧸ K)
  · obtain ⟨z, μ, m1, m2, hμ⟩ := mult (by rwa [Set.pair_comm]) a0 (Ne.symm ab)
      (fun h => opp (by rw [h, neg_neg])) h10
    exact S.level_ring B (i := 1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) m1 m2 z r3
      (by rw [← hμ]; exact r2)
  push Not at h01 h10
  exact S.level_plane B r2 r3 h01 h10

end HostLayers
