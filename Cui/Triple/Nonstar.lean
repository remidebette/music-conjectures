module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring

/-!
# Non-star branch of the three-prime problem

Conditional finite arguments. The trace formula and the parity tests have
to be obtained separately from the spectral matrix.
-/

@[expose] public section

namespace TriplePriority.Nonstar

open Finset
open scoped symmDiff

/-- Two opposite occupied corners cannot give opposite phases for three
pairwise admissible column pairs. -/
theorem impossible_phases {K : Type*} [Field K] [CharZero K] {a b c : K}
    (ha : a ≠ 0) (hab : a = -b) (hbc : b = -c) (hac : a = -c) : False := by
  have h : a + a = 0 := by
    have e : a = c := by rw [hab, hbc, neg_neg]
    conv => lhs; lhs; rw [e]
    rw [hac, add_neg_cancel]
  rw [← two_mul] at h
  exact ha ((mul_eq_zero.mp h).resolve_left two_ne_zero)

variable {p q u : ℕ}

/-- At each fixed r-coordinate the child sizes sum to pq. The common
multiplicity R in the restricted trace formula forces a dichotomy. -/
theorem last_child_dichotomy (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hu : 0 < u) (hup : u < p) (size n : Fin q → ℕ) (R : ℕ)
    (ht : ∀ i, u * size i = p * (q * n i + R))
    (hs : ∑ i, size i = p * q) :
    (∃ i, size i = p * q) ∨ (R = u ∧ ∀ i, size i = p ∧ n i = 0) := by
  have hpu : ¬ p ∣ u := fun h => hup.not_ge (Nat.le_of_dvd hu h)
  have hqu : ¬ q ∣ u := fun h => (hup.trans hpq).not_ge (Nat.le_of_dvd hu h)
  have hd : ∀ i, p ∣ size i := fun i =>
    (hp.dvd_mul.mp ⟨_, ht i⟩).resolve_left hpu
  have hle (i) : size i ≤ p * q := by
    rw [← hs]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases hR : R = 0
  · left
    have hpos : ∃ i, 0 < size i := by
      by_contra h
      have hz : ∀ i, size i = 0 := fun i => Nat.eq_zero_of_not_pos (fun h' => h ⟨i,h'⟩)
      simp only [hz, sum_const_zero] at hs
      exact (Nat.mul_pos hp.pos hq.pos).ne hs
    obtain ⟨i, hi⟩ := hpos
    have hqsi : q ∣ size i := by
      apply (hq.dvd_mul.mp ?_).resolve_left hqu
      rw [ht i, hR, add_zero]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hdiv : p * q ∣ size i := by
      obtain ⟨v, hv⟩ := hd i
      rw [hv] at hqsi ⊢
      have hqp : ¬ q ∣ p := fun h => hpq.not_ge (Nat.le_of_dvd hp.pos h)
      exact Nat.mul_dvd_mul_left _ ((hq.dvd_mul.mp hqsi).resolve_left hqp)
    exact ⟨i, le_antisymm (hle i) (Nat.le_of_dvd hi hdiv)⟩
  right
  have hlo (i) : p ≤ size i := by
    apply Nat.le_of_dvd _ (hd i)
    by_contra! he
    have hh := ht i
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hh
    exact hR (Nat.eq_zero_of_le_zero (by
      have ht0 := (Nat.mul_eq_zero.mp hh.symm).resolve_left hp.ne_zero
      omega))
  have heq (i) : size i = p := by
    by_contra hh
    have hlt : (∑ _ : Fin q, p) < ∑ j, size j :=
      sum_lt_sum (fun j _ => hlo j) ⟨i, mem_univ i, lt_of_le_of_ne (hlo i) (Ne.symm hh)⟩
    simp [hs, Nat.mul_comm] at hlt
  have hb (i) : n i = 0 ∧ R = u := by
    have h := ht i
    rw [heq i, Nat.mul_comm u p] at h
    have e := Nat.eq_of_mul_eq_mul_left hp.pos h
    have hz : n i = 0 := by
      by_contra hn
      have hl := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hn)
      omega
    rw [hz, mul_zero, zero_add] at e
    exact ⟨hz, e.symm⟩
  exact ⟨(hb ⟨0,hq.pos⟩).2, fun i => ⟨heq i,(hb i).1⟩⟩

/-- The inverse-root matrix is a second input. No positivity or involution
on the residue field is needed. -/
theorem impossible_duplicate_gram {K : Type*} [Field K]
    (G : Matrix (Fin u) (Fin p) K) (T : Matrix (Fin p) (Fin u) K)
    (hu : 0 < u) (hup : u < p) (hGT : G * T = 1)
    (hTG : T * G = 0 ∨ T * G = 1) : False := by
  have h₁ := Matrix.rank_mul_le_left G T
  rw [hGT, Matrix.rank_one, Fintype.card_fin] at h₁
  have h₂ := Matrix.rank_mul_le_right G (T * G)
  rw [← Matrix.mul_assoc, hGT, Matrix.one_mul] at h₂
  have h₃ := Matrix.rank_mul_le_left T G
  have h₄ := Matrix.rank_le_card_width T
  rw [Fintype.card_fin] at h₄
  rcases hTG with h | h
  · rw [h, Matrix.rank_zero] at h₂
    omega
  · rw [h, Matrix.rank_one, Fintype.card_fin] at h₃
    omega

section Lines

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set is a union of fibres of the last-digit parent map. -/
def Complete (g : α → β) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y, g y = g x → y ∈ s

omit [DecidableEq α] in
theorem complete_card [Fintype α] {g : α → β} {s : Finset α}
    (hf : ∀ x, (univ.filter (fun z => g z = g x)).card = p)
    (hs : Complete g s) : p ∣ s.card := by
  have h := sum_card_fiberwise_eq_card_filter s (s.image g) g
  have he : s.filter (fun z => g z ∈ s.image g) = s :=
    filter_true_of_mem (fun z hz => mem_image_of_mem _ hz)
  rw [he] at h
  rw [← h]
  apply dvd_sum
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have e : s.filter (fun z => g z = g x) = univ.filter (fun z => g z = g x) := by
    ext z
    simpa using (show (z ∈ s ∧ g z = g x) ↔ g z = g x from
      ⟨And.right, fun h' => ⟨hs x hx z h', h'⟩⟩)
  rw [e, hf]

theorem disjoint_of_symmetric (hp : p.Prime) (hodd : 2 < p)
    {s t : Finset α} (hs : s.card = p) (ht : t.card = p) (hne : s ≠ t)
    (hd : p ∣ (s ∆ t).card) : Disjoint s t := by
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h2
  have h3 : (s ∆ t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint]
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  have h4 := card_pos.mpr (symmDiff_nonempty.mpr hne)
  have h5 : p ∣ 2 * (s \ t).card := by
    rw [show 2 * (s \ t).card = (s ∆ t).card by omega]
    exact hd
  have h6 := (hp.dvd_mul.mp h5).resolve_left
    (fun h => hodd.not_ge (Nat.le_of_dvd (by decide) h))
  have h7 := Nat.le_of_dvd (show 0 < (s \ t).card by omega) h6
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

/-- Intersect two saturated pairwise unions. -/
theorem all_children_complete [Fintype α] (hp : p.Prime) (hodd : 2 < p) (hq : 2 < q)
    (g : α → β) (hf : ∀ x, (univ.filter (fun z => g z = g x)).card = p)
    (V : Fin q → Finset α) (hV : ∀ i, (V i).card = p)
    (hinj : Function.Injective V) (hs : ∀ i j, i ≠ j → Complete g (V i ∆ V j)) :
    ∀ i, Complete g (V i) := by
  have hd (i j) (h : i ≠ j) : Disjoint (V i) (V j) :=
    disjoint_of_symmetric hp hodd (hV i) (hV j) (fun e => h (hinj e))
      (complete_card hf (hs i j h))
  have hw (i j) (h : i ≠ j) : Complete g (V i ∪ V j) := by
    rw [← Finset.symmDiff_eq_union (hd i j h)]
    exact hs i j h
  intro i x hx y hy
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin q, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    let a : Fin q := ⟨0, by omega⟩
    let b : Fin q := ⟨1, by omega⟩
    let c : Fin q := ⟨2, by omega⟩
    by_cases e : i = a
    · subst i; exact ⟨b,c,by simp [a,b,c,Fin.ext_iff]⟩
    by_cases f : i = b
    · subst i; exact ⟨a,c,by simp [a,b,c,Fin.ext_iff]⟩
    exact ⟨a,b,e,f,by simp [a,b,Fin.ext_iff]⟩
  have h1 := mem_union.mp (hw i j hij x (mem_union_left _ hx) y hy)
  have h2 := mem_union.mp (hw i k hik x (mem_union_left _ hx) y hy)
  by_contra h
  exact disjoint_left.mp (hd j k hjk) (h1.resolve_left h) (h2.resolve_left h)

end Lines

section Trees

/-! Digits and levels here are indexed from zero, least significant first.
Rows use distinct indices even when their p-coordinates agree. -/

variable {α β : Type*} {b : ℕ}

/-- The rows with the same first i digits as x. -/
def node (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) (x : α) : Finset α :=
  s.filter (fun y => ∀ j : Fin i, d j y = d j x)

/-- The k-th child of the prefix node of x. -/
def child (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) (x : α) (k : Fin p) : Finset α :=
  (node s d i x).filter (fun y => d i y = k)

/-- Sibling counts have the same parity at this level. -/
def Balanced (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) : Prop :=
  ∀ x ∈ s, ∀ k l, (child s d i x k).card % 2 = (child s d i x l).card % 2

def RefSplit (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) (x : α) : Prop :=
  ∃ y ∈ node s d i x, d i y ≠ d i x

def Split (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) : Prop :=
  ∃ x ∈ s, RefSplit s d i x

variable {s : Finset α} {d : ℕ → α → Fin p} {i : ℕ} {x y : α} {k : Fin p}

@[simp] theorem node_zero (s : Finset α) (d : ℕ → α → Fin p) (x : α) :
    node s d 0 x = s := by simp [node]

theorem self_mem_node (hx : x ∈ s) (d : ℕ → α → Fin p) (i : ℕ) :
    x ∈ node s d i x := mem_filter.mpr ⟨hx, fun _ => rfl⟩

theorem child_sum (s : Finset α) (d : ℕ → α → Fin p) (i : ℕ) (x : α) :
    ∑ k, (child s d i x k).card = (node s d i x).card := by
  simpa [child] using sum_card_fiberwise_eq_card_filter (node s d i x) univ (d i)

theorem next_node (hy : y ∈ child s d i x k) :
    node s d (i+1) y = child s d i x k := by
  obtain ⟨hy',hyk⟩ := mem_filter.mp hy
  obtain ⟨_,hyx⟩ := mem_filter.mp hy'
  ext z
  simp only [child, node, mem_filter]
  constructor
  · rintro ⟨hz,hzy⟩
    exact ⟨⟨hz, fun j => (hzy ⟨j,by omega⟩).trans (hyx j)⟩,
      (hzy ⟨i,by omega⟩).trans hyk⟩
  · rintro ⟨⟨hz,hzx⟩,hzk⟩
    refine ⟨hz, fun j => ?_⟩
    by_cases hj : j.val = i
    · rw [hj, hzk, hyk]
    · exact (hzx ⟨j,by omega⟩).trans (hyx ⟨j,by omega⟩).symm

theorem next_of_unsplit (hx : x ∈ s) (hn : ¬ RefSplit s d i x) :
    node s d (i+1) x = node s d i x := by
  rw [next_node (show x ∈ child s d i x (d i x) from
    mem_filter.mpr ⟨self_mem_node hx d i, rfl⟩)]
  exact filter_true_of_mem (fun y hy => by
    by_contra h
    exact hn ⟨y,hy,h⟩)

theorem odd_child (ho : (node s d i x).card % 2 = 1) :
    ∃ k, (child s d i x k).card % 2 = 1 := by
  by_contra hn
  have he : 2 ∣ (node s d i x).card := by
    rw [← child_sum]
    apply dvd_sum
    intro k _
    have h : (child s d i x k).card % 2 ≠ 1 := fun h => hn ⟨k,h⟩
    omega
  omega

theorem all_odd (hx : x ∈ s) (ho : (node s d i x).card % 2 = 1)
    (hb : Balanced s d i) (k : Fin p) : (child s d i x k).card % 2 = 1 := by
  obtain ⟨l, hl⟩ := odd_child ho
  exact (hb x hx k l).trans hl

theorem child_witness (ho : (child s d i x k).card % 2 = 1) :
    ∃ y ∈ s, y ∈ child s d i x k := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (child s d i x k).card by omega)
  exact ⟨y,(mem_filter.mp (mem_filter.mp hy).1).1,hy⟩

theorem odd_node (hs : s.card % 2 = 1) (d : ℕ → α → Fin p) (i : ℕ) :
    ∃ x ∈ s, (node s d i x).card % 2 = 1 := by
  induction i with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨x,hx,by simpa using hs⟩
  | succ i ih =>
    obtain ⟨x,_,ho⟩ := ih
    obtain ⟨k,hk⟩ := odd_child ho
    obtain ⟨y,hy,hy'⟩ := child_witness hk
    exact ⟨y,hy,by rw [next_node hy']; exact hk⟩

theorem split_at_odd (hp : 1 < p) (hx : x ∈ s) (ho : (node s d i x).card % 2 = 1)
    (hb : Balanced s d i) : RefSplit s d i x := by
  obtain ⟨k,hk⟩ : ∃ k : Fin p, k ≠ d i x := by
    by_cases h : (d i x).val = 0
    · exact ⟨⟨1,hp⟩, fun he => by have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩, fun he => h (congrArg Fin.val he.symm)⟩
  obtain ⟨y,_,hy⟩ := child_witness (all_odd hx ho hb k)
  exact ⟨y,(mem_filter.mp hy).1,fun h => hk ((mem_filter.mp hy).2.symm.trans h)⟩

theorem split_of_balanced (hp : 1 < p) (hs : s.card % 2 = 1) (hb : Balanced s d i) :
    Split s d i := by
  obtain ⟨x,hx,ho⟩ := odd_node hs d i
  exact ⟨x,hx,split_at_odd hp hx ho hb⟩

/-- If every branching level has equal sibling parities, then an odd set
of distinct digit words has cardinality a power of p. -/
theorem cardinal_power (hs : s.card % 2 = 1)
    (hsep : ∀ x ∈ s, ∀ y ∈ node s d b x, y = x)
    (hbal : ∀ i < b, Split s d i → Balanced s d i) :
    ∃ e : ℕ, s.card = p^e := by
  classical
  have aux (n : ℕ) (hn : n ≤ b) :
      ∃ e : ℕ, ∀ x ∈ s, (node s d (b-n) x).card % 2 = 1 →
        (node s d (b-n) x).card = p^e := by
    induction n with
    | zero =>
      refine ⟨0, fun x hx _ => ?_⟩
      rw [Nat.sub_zero, pow_zero, card_eq_one]
      refine ⟨x, ?_⟩
      ext y
      rw [mem_singleton]
      exact ⟨hsep x hx y, fun h => h.symm ▸ self_mem_node hx d b⟩
    | succ n ih =>
      obtain ⟨e,he⟩ := ih (by omega)
      let i := b-(n+1)
      have hi : i < b := by omega
      have hsucc : b-n = i+1 := by omega
      rw [hsucc] at he
      by_cases hh : Split s d i
      · refine ⟨e+1, fun x hx ho => ?_⟩
        have hc (k : Fin p) : (child s d i x k).card = p^e := by
          have hk := all_odd hx ho (hbal i hi hh) k
          obtain ⟨y,hy,hy'⟩ := child_witness hk
          rw [← next_node hy'] at hk ⊢
          exact he y hy hk
        change (node s d i x).card = _
        rw [← child_sum, pow_succ]
        simp [hc, Nat.mul_comm]
      · refine ⟨e, fun x hx ho => ?_⟩
        have heq := next_of_unsplit hx (show ¬ RefSplit s d i x from fun h => hh ⟨x,hx,h⟩)
        have he' := he x hx
        rw [heq] at he'
        exact he' ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨e,he⟩ := aux b le_rfl
  specialize he x hx
  simp only [Nat.sub_self, node_zero] at he
  exact ⟨e,he hs⟩


/-- A one-sided test on first differences from a single reference row
suffices for the reflected parity argument. -/
theorem reflected_cardinal_power {X : Finset α} {S : Finset β}
    {dx : ℕ → α → Fin p} {ds : ℕ → β → Fin p} {x₀ : α}
    (hp : 1 < p) (hx : x₀ ∈ X) (hX : X.card % 2 = 1) (hS : S.card % 2 = 1)
    (hsep : ∀ y ∈ S, ∀ z ∈ node S ds b y, z = y)
    (hcols : ∀ i < b, Split S ds i → Balanced X dx (b-1-i))
    (hrows : ∀ i < b, RefSplit X dx i x₀ → Balanced S ds (b-1-i)) :
    ∃ e : ℕ, S.card = p^e := by
  have ho (i : ℕ) (hi : i ≤ b) : (node X dx i x₀).card % 2 = 1 := by
    induction i with
    | zero => simpa using hX
    | succ i ih =>
      have hb : i < b := hi
      have he := ih (by omega)
      by_cases h : RefSplit X dx i x₀
      · have h' := split_of_balanced hp hS (hrows i hb h)
        have ha := hcols (b-1-i) (by omega) h'
        rw [show b-1-(b-1-i) = i by omega] at ha
        have hc := all_odd hx he ha (dx i x₀)
        rw [next_node (show x₀ ∈ child X dx i x₀ (dx i x₀) from
          mem_filter.mpr ⟨self_mem_node hx dx i, rfl⟩)]
        exact hc
      · rw [next_of_unsplit hx h]
        exact he
  apply cardinal_power hS hsep
  intro i hi h
  have ha := hcols i hi h
  have hs' := split_at_odd hp hx (ho (b-1-i) (by omega)) ha
  have hr := hrows (b-1-i) (by omega) hs'
  rwa [show b-1-(b-1-i) = i by omega] at hr

/-- Single-child exclusion in Section 5.5. The orthogonality input for
row differences is required only outside the small class or on the
reference r-slice. Completeness supplies the missing cases. -/
theorem exclude_single_child {X : Finset α} {S : Finset β}
    {dx : ℕ → α → Fin p} {ds : ℕ → β → Fin p} {x₀ : α}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x₀ ∈ X) (hX : X.card % 2 = 1) (hS : S.card % 2 = 1) (hcard : S.card = p*q)
    (hsep : ∀ y ∈ S, ∀ z ∈ node S ds b y, z = y)
    (hcols : ∀ i < b, Split S ds i → Balanced X dx (b-1-i))
    (small slice : α → Prop)
    (hline : ∀ x ∈ X, small x → ∃ y ∈ X, slice y ∧ ∀ i < b, dx i y = dx i x)
    (hrows : ∀ i < b, ∀ y ∈ node X dx i x₀, (¬ small y ∨ slice y) →
      dx i y ≠ dx i x₀ → Balanced S ds (b-1-i)) : False := by
  have ha : ∀ i < b, RefSplit X dx i x₀ → Balanced S ds (b-1-i) := by
    rintro i hi ⟨x,hx',hd⟩
    by_cases h : small x
    · obtain ⟨hmem,hpref⟩ := mem_filter.mp hx'
      obtain ⟨y,hy,hs,he⟩ := hline x hmem h
      have hnode : y ∈ node X dx i x₀ := mem_filter.mpr ⟨hy,
        fun j => (he j (by omega)).trans (hpref j)⟩
      exact hrows i hi y hnode (.inr hs) (fun e => hd ((he i hi).symm.trans e))
    · exact hrows i hi x hx' (.inl h) hd
  obtain ⟨e,he⟩ := reflected_cardinal_power hp.one_lt hx hX hS hsep hcols ha
  have hd : q ∣ p^e := by rw [← he,hcard]; exact dvd_mul_left q p
  exact hpq.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd))


end Trees

section Blocks

open scoped Matrix

variable {F K R : Type*} [Field K] [Field F] [CommRing R]
variable {r m n : ℕ}

/-- The geometric progression along a complete line gives the indicated
row of the transported column projection. Only the scalar Fourier
inversion identity and a right inverse for U enter the calculation. -/
theorem projected_line_row (U V : Matrix (Fin m) (Fin m) K) (hUV : U * V = 1)
    (line : Fin r → Fin m) (label : Fin m → Fin r) (w : Fin r → Fin r → K)
    (base : Fin m → K) (t k : Fin r) (coeff : Fin r → K)
    (hrow : ∀ v j, U (line v) j = w v (label j) * base j)
    (hinv : ∀ a, (∑ v, coeff v * w v a) = if a = k then w t a else 0)
    (b : Fin m) :
    ∑ j, (if label j = k then U (line t) j else 0) * V j b =
      ∑ v, coeff v * (if line v = b then 1 else 0) := by
  have h (j) : (if label j = k then U (line t) j else 0) =
      ∑ v, coeff v * U (line v) j := by
    simp_rw [hrow, ← mul_assoc]
    rw [← sum_mul, hinv, ite_mul, zero_mul]
  simp_rw [h, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum, ← Matrix.mul_apply, hUV, Matrix.one_apply]

/-- A reduced scalar identity matrix lifts to a nonsingular matrix.
The source ring can be the cyclotomic integers localized at the odd m. -/
theorem lifted_minor (B : Matrix (Fin u) (Fin u) R)
    (ι : R →+* F) (red : R →+* K) (hi : Function.Injective ι)
    (z : K) (hz : z ≠ 0) (hb : red.mapMatrix B = z • 1) :
    IsUnit (ι.mapMatrix B).det := by
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  intro he
  have h0 : B.det = 0 := hi (he.trans (map_zero ι).symm)
  have hr : red B.det ≠ 0 := by
    rw [RingHom.map_det, hb, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hz
  exact hr (by rw [h0, map_zero])

/-- Let C be the concatenation of all cross blocks, E select a slice of
a second row class and P include the corresponding small slice. The
support condition CE = PB and a nonsingular reduction of B imply the
scalar action on P in the original field. -/
theorem compression_on_slice [StarRing F] [PartialOrder F] [StarOrderedRing F]
    (A : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin m) (Fin n) F)
    (E : Matrix (Fin n) (Fin u) F) (P : Matrix (Fin m) (Fin u) F)
    (B : Matrix (Fin u) (Fin u) R)
    (ι : R →+* F) (red : R →+* K) (hi : Function.Injective ι)
    (z : K) (hz : z ≠ 0) (hb : red.mapMatrix B = z • 1)
    (c : F) (hA : (A - c • 1) * (A - A * A) = 0)
    (hcross : A - A * A = C * Cᴴ)
    (hsupp : C * E = P * ι.mapMatrix B) : A * P = c • P := by
  have hdet := lifted_minor B ι red hi z hz hb
  rw [hcross, Matrix.mul_self_mul_conjTranspose_eq_zero] at hA
  have hp : (A - c • 1) * P = 0 := by
    calc
      _ = (A - c • 1) * (P * (ι.mapMatrix B * (ι.mapMatrix B)⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = 0 := by
        rw [← Matrix.mul_assoc P, ← hsupp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hA, Matrix.zero_mul, Matrix.zero_mul]
  rwa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hp

/-- Restrict the common defect identity to a reducing projection. -/
theorem restrict_defect {M : Type*} [Ring M] (A B Q : M) (hq : Q * Q = Q)
    (ha : A * Q = Q * A) (hb : B * Q = Q * B) (he : A - A*A = B - B*B) :
    Q*A - Q*A*(Q*A) = Q*B - Q*B*(Q*B) := by
  have aux (T : M) (h : T * Q = Q * T) : Q*T - Q*T*(Q*T) = Q*(T-T*T) := by
    rw [mul_sub, mul_assoc Q T (Q*T), ← mul_assoc T Q, h, mul_assoc Q T T,
      ← mul_assoc Q Q, hq]
  rw [aux A ha, aux B hb, he]

/-- If eigenvalue 1 has been excluded, the restricted compressions coincide. -/
theorem equal_compressions (A B : Matrix (Fin m) (Fin m) F) {c : F} (hc : c ≠ 1)
    (ha : A * A = c • A) (hb : B * B = c • B)
    (he : A - A*A = B - B*B) : A = B := by
  apply smul_right_injective _ (sub_ne_zero.mpr (Ne.symm hc))
  change (1-c) • A = (1-c) • B
  rw [sub_smul, sub_smul, one_smul, one_smul]
  rwa [ha, hb] at he

end Blocks

/-- Inverse-root entries pair to one. Orthogonality of every pair of
distinct columns would make the reverse Gram matrix scalar and hence
impossible for a proper, nonempty rectangle. -/
theorem impossible_orthogonal_columns {K : Type*} [Field K]
    (G : Matrix (Fin u) (Fin p) K) (T : Matrix (Fin p) (Fin u) K)
    (hu : 0 < u) (hup : u < p) (hGT : G * T = 1)
    (hentry : ∀ a i, T a i * G i a = 1)
    (horth : ∀ a b, a ≠ b → ∑ i, T a i * G i b = 0) : False := by
  have heq : T * G = (u : K) • (1 : Matrix (Fin p) (Fin p) K) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [Matrix.mul_apply, hentry]
    · simp [Matrix.mul_apply, horth a b h, h]
  have hn : G ≠ 0 := by
    intro h
    have h' := hentry ⟨0,hu.trans hup⟩ ⟨0,hu⟩
    simp [h] at h'
  have he : (u : K) • G = G := by
    have e := Matrix.mul_assoc G T G
    rw [hGT, heq, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul] at e
    exact e.symm
  have hz : ((u : K)-1) • G = 0 := by rw [sub_smul, he, one_smul, sub_self]
  have hu1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)
  rw [hu1, one_smul] at heq
  exact impossible_duplicate_gram G T hu hup hGT (.inr heq)


/-- Conditional end of the non-star argument, at one fixed column
r-coordinate. The hypotheses are the restricted trace identity, sibling
parity tests in the single-child case, the inverse-root pairings in the
equal-size case, and saturation of the symmetric differences. -/
theorem fixed_r_class_complete {α β γ K : Type*} [DecidableEq β] [DecidableEq γ]
    [Fintype β] [Field K] {b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hodd : 2 < p)
    (hu : 0 < u) (hup : u < p)
    (V : Fin q → Finset β) (n : Fin q → ℕ) (R : ℕ)
    (ht : ∀ i, u * (V i).card = p * (q * n i + R))
    (hs : ∑ i, (V i).card = p * q)
    (X : Finset α) (dx : ℕ → α → Fin p) (ds : ℕ → β → Fin p)
    (x₀ : α) (hx : x₀ ∈ X) (hX : X.card % 2 = 1)
    (hsep : ∀ l, ∀ y ∈ V l, ∀ z ∈ node (V l) ds b y, z = y)
    (hcols : ∀ l, (V l).card = p*q → ∀ i < b, Split (V l) ds i → Balanced X dx (b-1-i))
    (small slice : α → Prop)
    (hline : ∀ x ∈ X, small x → ∃ y ∈ X, slice y ∧ ∀ i < b, dx i y = dx i x)
    (hrows : ∀ l, (V l).card = p*q → ∀ i < b,
      ∀ y ∈ node X dx i x₀, (¬ small y ∨ slice y) →
      dx i y ≠ dx i x₀ → Balanced (V l) ds (b-1-i))
    (hGram : R = u → (∀ l, (V l).card = p) → ∀ i,
      ∃ (G : Matrix (Fin u) (Fin p) K) (T : Matrix (Fin p) (Fin u) K),
        G * T = 1 ∧ (∀ a x, T a x * G x a = 1) ∧
        (∀ j, i ≠ j → V i = V j → ∀ a b, a ≠ b → ∑ x, T a x * G x b = 0))
    (g : β → γ) (hf : ∀ x, (univ.filter (fun z => g z = g x)).card = p)
    (hd : ∀ i j, i ≠ j → Complete g (V i ∆ V j)) :
    ∀ l, Complete g (V l) := by
  rcases last_child_dichotomy hp hq hpq hu hup (fun i => (V i).card) n R ht hs with
    ⟨l,hl⟩ | ⟨he,hv⟩
  · have ho : (V l).card % 2 = 1 := by
      change (V l).card = p*q at hl
      rw [hl]
      exact Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)))
    exact (exclude_single_child hp hq hpq hx hX ho hl (hsep l) (hcols l hl)
      small slice hline (hrows l hl)).elim
  · refine all_children_complete hp hodd (by omega) g hf V (fun i => (hv i).1) ?_ hd
    intro i j hij
    by_contra hne
    obtain ⟨G,T,hGT,heq,ho⟩ := hGram he (fun l => (hv l).1) i
    exact impossible_orthogonal_columns G T hu hup hGT heq (ho j hne hij)


end TriplePriority.Nonstar
