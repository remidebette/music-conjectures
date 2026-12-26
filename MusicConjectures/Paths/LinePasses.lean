module

public import MusicConjectures.Paths.OrderingAverage
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Equal use of the classes of a line

The edges `{a, a ± s}` of the complete graph on `ℤ/q`, `q` an odd prime, form the class of `± s`.
Many copies of this graph, one for each residue `a` modulo `p`, are to be passed once or twice, each
pass with its two ends given, so that the passes of one copy share its points. Can the passes be
mixed so that every class is used equally often in all? In the group of order `p q` the copies are
the cosets of `⟨c⟩`, and the ends of the passes come from the steps by `n`.

**Theorem** (`exists_passes`). Yes, if there are at most `2 p q / (q + 1)` passes. The statement is
the dual one: for every weight `f` of the classes some choice of the passes weighs at least what
equal use would. (That this suffices is Farkas' lemma; `fair_of_dual` of `FairCayleyDual.lean` is
the form used for fair traversals.)

* `exists_path_heavy`: from `i` to `j` there is a Hamiltonian path of `ℤ/q` with `q - 2` edges of
  any one class and one edge of the class of `j - i`;
* `heavy_convex`: these paths mix into any use `y ≥ 0` of the classes with the right total and
  `y ≥ 1` at the class of `j - i`;
* `exists_two_passes`: two passes over one copy, at least as heavy as the average of all of them
  (`sum_throughTwice` of `OrderingAverage.lean`);
* `web_bound_iff`, `web_share`: with `n₁` copies passed once and `n₂` twice, the bound on the number
  of passes says `n₁ ≥ 2 n₂ / (q - 1)`, and then every class can get what it lacks from the copies
  passed once;
* `balance`: the same count in the dual form that `exists_passes` uses.

The proof on paper is in `notes/problems/gillibert-fair-traversal.md` ("Equal class use for webs").
Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace PathAverage

open Finset

section Lists

variable {V : Type*} (W : V → V → ℚ)

theorem pathSum_append_of {l₁ l₂ : List V} {a b : V} (h₁ : l₁.getLast? = some a)
    (h₂ : l₂.head? = some b) :
    pathSum W (l₁ ++ l₂) = pathSum W l₁ + W a b + pathSum W l₂ := by
  obtain ⟨l₁, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  obtain ⟨l₂, rfl⟩ := List.head?_eq_some_iff.1 h₂
  rw [List.append_assoc, List.singleton_append, pathSum_append, pathSum_cons_cons]
  ring

/-- Two weights that agree on the consecutive entries of a list. -/
theorem pathSum_congr {W W' : V → V → ℚ} {l : List V} (h : l.IsChain fun a b => W a b = W' a b) :
    pathSum W l = pathSum W' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.isChain_cons_cons] at h
      rw [pathSum_cons_cons, pathSum_cons_cons, h.1, ih h.2]

theorem mem_of_nodup_of_length [Fintype V] [DecidableEq V] {l : List V} (h : l.Nodup)
    (hl : l.length = Fintype.card V) (a : V) : a ∈ l := by
  rw [← List.mem_toFinset, eq_univ_of_card l.toFinset (by rw [List.toFinset_card_of_nodup h, hl])]
  exact mem_univ a

theorem nodup_of_mem_of_length [Fintype V] [DecidableEq V] {l : List V} (h : ∀ a, a ∈ l)
    (hl : l.length = Fintype.card V) : l.Nodup := by
  refine Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_)
  change l.toFinset.card = l.length
  rw [hl, ← card_univ]
  congr 1
  ext a; simp [h a]

/-- **Lists one after the other**: each list `s i`, `i ≤ m`, goes from `a i` to `b i`. -/
theorem flatMap_segments (R : V → V → Prop) (s : ℕ → List V) (a b : ℕ → V) (m : ℕ)
    (h : ∀ i ≤ m, (s i).head? = some (a i) ∧ (s i).getLast? = some (b i))
    (hch : ∀ i ≤ m, (s i).IsChain R) (hR : ∀ i < m, R (b i) (a (i + 1))) :
    ((List.range (m + 1)).flatMap s).getLast? = some (b m) ∧
      ((List.range (m + 1)).flatMap s).IsChain R ∧
      pathSum W ((List.range (m + 1)).flatMap s) =
        ∑ i ∈ range (m + 1), pathSum W (s i) + ∑ i ∈ range m, W (b i) (a (i + 1)) := by
  induction m with
  | zero => simpa using ⟨(h 0 le_rfl).2, hch 0 le_rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => h i (by omega)) (fun i hi => hch i (by omega))
      fun i hi => hR i (by omega)
    obtain ⟨h4, h5⟩ := h (m + 1) le_rfl
    have e : (List.range (m + 1 + 1)).flatMap s = (List.range (m + 1)).flatMap s ++ s (m + 1) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [e]
    refine ⟨by rw [List.getLast?_append, h5]; rfl, List.isChain_append.2 ⟨h2, hch _ le_rfl, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [h1, Option.mem_some] at hx
      rw [h4, Option.mem_some] at hy
      subst hx hy
      exact hR m (by omega)
    · rw [pathSum_append_of W h1 h4, h3, sum_range_succ _ (m + 1),
        sum_range_succ (fun i => W (b i) (a (i + 1))) m]
      ring

theorem pathSum_eq_sum_range (d : V) (l : List V) :
    pathSum W l = ∑ i ∈ range (l.length - 1), W (l.getD i d) (l.getD (i + 1) d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [pathSum_cons_cons, ih, show (a :: b :: l).length - 1 = l.length + 1 from rfl,
        show (b :: l).length - 1 = l.length from rfl, sum_range_succ', add_comm]
      simp

end Lists

/-! ### One pass -/

section One

variable {q : ℕ} [hq : Fact q.Prime]

theorem ne_neg_self_of_odd (hq3 : 3 ≤ q) {d : ZMod q} (hd : d ≠ 0) : d ≠ -d := fun h => by
  have h1 : ((2 : ℕ) : ZMod q) * d = 0 := by push_cast; linear_combination h
  have h2 := (ZMod.natCast_eq_zero_iff 2 q).1 ((mul_eq_zero.1 h1).resolve_right hd)
  have := Nat.le_of_dvd two_pos h2
  omega

/-- **The path heavy in one class.** For `i ≠ j` and `s ≠ 0` in `ℤ/q` there is a Hamiltonian path
from `i` to `j` of the complete graph on `ℤ/q` with `q - 2` edges of the class of `s` and one of the
class of `j - i` (so `q - 1` of the class of `s` when `j - i = ± s`): in units of `s` from `i`, with
`j` at `k`, it is `0, 1, …, k - 1, q - 1, q - 2, …, k`. -/
theorem exists_path_heavy {i j s : ZMod q} (hij : i ≠ j) (hs : s ≠ 0) :
    ∃ l : List (ZMod q), l.head? = some i ∧ l.getLast? = some j ∧ l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∀ f : ZMod q → ℚ, (∀ x, f (-x) = f x) →
        pathSum (fun a b => f (b - a)) l = (q - 2) * f s + f (j - i) := by
  have hq1 := hq.1.two_le
  obtain ⟨k, hk⟩ : ∃ k, k = ((j - i) / s).val := ⟨_, rfl⟩
  have hkq : k < q := hk ▸ ZMod.val_lt _
  have hks : (k : ZMod q) * s = j - i := by
    rw [hk, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hij (by
    rw [h, Nat.cast_zero, zero_mul] at hks; exact (sub_eq_zero.1 hks.symm).symm)
  have hqq : (q : ZMod q) = 0 := ZMod.natCast_self q
  let h : ℕ → ℕ := fun u => if u < k then u else q - 1 - (u - k)
  let g : Fin (q - 1 + 1) → ZMod q := fun u => i + (h u : ZMod q) * s
  have hlen : (List.ofFn g).length = Fintype.card (ZMod q) := by
    rw [List.length_ofFn, ZMod.card]; omega
  have hinj : Function.Injective g := by
    intro u v huv
    have h1 := mul_right_cancel₀ hs (add_left_cancel huv)
    have hlt : ∀ w : Fin (q - 1 + 1), h w < q := fun w => by simp only [h]; split_ifs <;> omega
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt u), Nat.mod_eq_of_lt (hlt v)] at h1
    simp only [h] at h1
    ext
    split_ifs at h1 <;> omega
  have hnd : (List.ofFn g).Nodup := List.nodup_ofFn.2 hinj
  refine ⟨List.ofFn g, ?_, ?_, hnd, mem_of_nodup_of_length hnd hlen, fun f hf => ?_⟩
  · simp [List.ofFn_succ, g, h, hk0]
  · rw [List.getLast?_eq_getLast_of_ne_nil (by simp [List.ofFn_succ]), List.getLast_ofFn_succ]
    have : h (q - 1) = k := by simp only [h]; split_ifs <;> omega
    simp only [g, Fin.val_last, this, hks, add_sub_cancel]
  · rw [pathSum_ofFn]
    have hstep : ∀ u : Fin (q - 1), f (g u.succ - g u.castSucc) =
        f s + if (u : ℕ) = k - 1 then f (j - i) - f s else 0 := by
      intro u
      have hu := u.2
      have e : g u.succ - g u.castSucc = ((h (u + 1) : ZMod q) - h u) * s := by
        simp only [g, Fin.val_succ, Fin.val_castSucc]; ring
      rw [e]
      rcases lt_trichotomy (u + 1 : ℕ) k with h1 | h1 | h1
      · rw [show h (u + 1) = u + 1 from ite_eq_left h1, show h u = u from ite_eq_left (by omega),
          ite_eq_right (by omega)]
        push_cast; rw [add_sub_cancel_left, one_mul, add_zero]
      · have e1 : h (u + 1) = q - 1 := by simp only [h]; rw [ite_eq_right (by omega)]; omega
        rw [e1, show h u = u from ite_eq_left (by omega), ite_eq_left (by omega),
          Nat.cast_sub (by omega), hqq, add_sub_cancel, ← hf (j - i), ← hks, ← h1]
        congr 1; push_cast; ring
      · have e1 : h u = h (u + 1) + 1 := by
          simp only [h]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [e1, ite_eq_right (by omega), add_zero, ← hf s]
        congr 1; push_cast; ring
    simp only [hstep, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun u => if u = k - 1 then f (j - i) - f s else 0),
      sum_ite_eq' , ite_eq_left (mem_range.2 (by omega)), Nat.cast_sub (by omega)]
    push_cast; ring

/-- **The convex combination of the heavy paths.** Let `y` be an even function on `ℤ/q`, with
`y ≥ 0`, sum `2 (q - 1)` over the `s ≠ 0`, and `y ≥ 1` at `d = j - i`. Then the weights `t s`,
`(y s - 1) / (2 (q - 2))` at `s = ± d` and `y s / (2 (q - 2))` elsewhere, are nonnegative, have
sum `1`, and mix the paths of `exists_path_heavy` into one that uses each class `± s` `y s` times
(each class is counted for `s` and for `-s`). -/
theorem heavy_convex (hq3 : 3 ≤ q) {d : ZMod q} (hd : d ≠ 0) {y : ZMod q → ℚ}
    (hy0 : ∀ s, 0 ≤ y s) (hyd : 1 ≤ y d) (hyn : ∀ s, y (-s) = y s)
    (hy : ∑ s ∈ univ.erase 0, y s = 2 * (q - 1)) :
    ∃ t : ZMod q → ℚ, (∀ s, 0 ≤ t s) ∧ ∑ s ∈ univ.erase 0, t s = 1 ∧
      ∀ f : ZMod q → ℚ, (∀ x, f (-x) = f x) →
        ∑ s ∈ univ.erase 0, t s * ((q - 2) * f s + f d) = (∑ s ∈ univ.erase 0, y s * f s) / 2 := by
  have hq3' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hdd : d ≠ -d := ne_neg_self_of_odd hq3 hd
  let δ : ZMod q → ℚ := fun s => if s ∈ ({d, -d} : Finset (ZMod q)) then 1 else 0
  have hδ : ∀ g : ZMod q → ℚ, ∑ s ∈ univ.erase 0, δ s * g s = g d + g (-d) := by
    intro g
    simp only [δ, ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [← sum_pair hdd]
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton,
      and_iff_right_iff_imp]
    rintro (rfl | rfl)
    · exact hd
    · exact neg_ne_zero.2 hd
  have hsum : ∑ s ∈ univ.erase 0, (y s - δ s) / (2 * (q - 2)) = 1 := by
    have h1 := hδ fun _ => 1
    simp only [mul_one] at h1
    rw [← sum_div, sum_sub_distrib, hy, h1, div_eq_one_iff_eq (by linarith)]
    ring
  refine ⟨fun s => (y s - δ s) / (2 * (q - 2)), fun s => div_nonneg ?_ (by linarith), hsum,
    fun f hf => ?_⟩
  · simp only [δ, mem_insert, mem_singleton]
    split_ifs with h
    · rcases h with rfl | rfl
      · linarith
      · rw [hyn]; linarith
    · linarith [hy0 s]
  · have h1 : ∑ s ∈ univ.erase 0, (y s - δ s) / (2 * (q - 2)) * f s =
        (∑ s ∈ univ.erase 0, y s * f s - 2 * f d) / (2 * (q - 2)) := by
      rw [show 2 * f d = f d + f (-d) by rw [hf]; ring, ← hδ f, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun s _ => by ring
    have h2 : (q - 2 : ℚ) ≠ 0 := by linarith
    calc _ = (q - 2) * (∑ s ∈ univ.erase 0, (y s - δ s) / (2 * (q - 2)) * f s) +
          (∑ s ∈ univ.erase 0, (y s - δ s) / (2 * (q - 2))) * f d := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun s _ => by ring
      _ = _ := by rw [h1, hsum]; field_simp; ring

end One

/-! ### Two passes -/

section Two

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [AddCommGroup A] in
/-- An ordering of the points off `{i₁, j₁, i₂, j₂}` and of the mark gives two passes. -/
theorem throughTwice_split {m : ℕ} (hA : Fintype.card A = m + 4) {i₁ j₁ i₂ j₂ : A}
    (hE : ({i₁, j₁, i₂, j₂} : Finset A).card = 4)
    (e : Fin (m + 1) ≃ Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}) :
    ∃ l₁ l₂ : List A, throughTwice i₁ j₁ i₂ j₂ e = l₁ ++ l₂ ∧ l₁.head? = some i₁ ∧
      l₁.getLast? = some j₁ ∧ l₂.head? = some i₂ ∧ l₂.getLast? = some j₂ ∧ (l₁ ++ l₂).Nodup ∧
        ∀ a, a ∈ l₁ ++ l₂ := by
  let g : Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)} → List A := fun b =>
    b.elim [j₁, i₂] fun a => [(a : A)]
  have hall : ∀ b, b ∈ List.ofFn e := fun b => List.mem_ofFn.2 ⟨e.symm b, e.apply_symm_apply b⟩
  have hmem : ∀ a, a ∈ throughTwice i₁ j₁ i₂ j₂ e := by
    intro a
    have hg : ∀ b, a ∈ g b → a ∈ throughTwice i₁ j₁ i₂ j₂ e := fun b hb =>
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hall b, hb⟩))
    by_cases ha : a ∈ ({i₁, j₁, i₂, j₂} : Finset A)
    · simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact hg none (by simp [g])
      · exact hg none (by simp [g])
      · simp [throughTwice]
    · exact hg (some ⟨a, ha⟩) (by simp [g])
  have hlen : (throughTwice i₁ j₁ i₂ j₂ e).length = Fintype.card A := by
    have h1 : ((List.ofFn e).map fun b => (g b).length).sum = m + 2 := by
      rw [List.map_ofFn, List.sum_ofFn]
      change ∑ k, (g (e k)).length = _
      rw [Equiv.sum_comp e fun b => (g b).length, Fintype.sum_option]
      simp only [g, Option.elim_none, Option.elim_some, List.length_cons, List.length_nil,
        sum_const, card_univ, Fintype.card_subtype_compl, Fintype.card_coe, hE, hA, smul_eq_mul]
      omega
    rw [throughTwice, List.length_cons, List.length_append, List.length_flatMap, h1, hA]
    rfl
  obtain ⟨s, t, hst⟩ := List.append_of_mem (hall none)
  have heq : throughTwice i₁ j₁ i₂ j₂ e =
      (i₁ :: (s.flatMap g ++ [j₁])) ++ (i₂ :: (t.flatMap g ++ [j₂])) := by
    rw [throughTwice, hst]; simp [g]
  refine ⟨_, _, heq, rfl, ?_, rfl, ?_, heq ▸ nodup_of_mem_of_length hmem hlen, heq ▸ hmem⟩
  · rw [← List.cons_append, List.getLast?_concat]
  · rw [← List.cons_append, List.getLast?_concat]

/-- **Two passes as good as the average.** Two passes, from `i₁` to `j₁` and from `i₂` to `j₂`, that
share all the points, whose weight for an even `f` is at least the average of `sum_throughTwice`. -/
theorem exists_two_passes {m : ℕ} (hA : Fintype.card A = m + 4) {f : A → ℚ}
    (hf : ∀ x, f (-x) = f x) (h0 : f 0 = 0) {i₁ j₁ i₂ j₂ : A}
    (hE : ({i₁, j₁, i₂, j₂} : Finset A).card = 4) :
    ∃ l₁ l₂ : List A, l₁.head? = some i₁ ∧ l₁.getLast? = some j₁ ∧ l₂.head? = some i₂ ∧
      l₂.getLast? = some j₂ ∧ (l₁ ++ l₂).Nodup ∧ (∀ a, a ∈ l₁ ++ l₂) ∧
        (m * ∑ x, f x + f (j₁ - i₁) + f (j₂ - i₂)) / (m + 1) ≤
          pathSum (fun a b => f (b - a)) l₁ + pathSum (fun a b => f (b - a)) l₂ := by
  have hc : Fintype.card (Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}) = m + 1 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, hE, hA]; rfl
  set R := (m * ∑ x, f x + f (j₁ - i₁) + f (j₂ - i₂)) / (m + 1) with hR
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  have hne : (univ : Finset (Fin (m + 1) ≃ Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)})).Nonempty :=
    univ_nonempty_iff.2 ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  obtain ⟨e, -, he⟩ := exists_le_of_sum_le hne (f := fun _ => R + f (i₂ - j₁))
    (g := fun e => pathSum (fun a b => f (b - a)) (throughTwice i₁ j₁ i₂ j₂ e)) (by
      rw [sum_throughTwice hA hf h0 hE, sum_const, card_univ, card_orderings hc, nsmul_eq_mul,
        Nat.factorial_succ, hR]
      push_cast
      apply le_of_eq
      field_simp)
  obtain ⟨l₁, l₂, h, h1, h2, h3, h4, h5, h6⟩ := throughTwice_split hA hE e
  refine ⟨l₁, l₂, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [h, pathSum_append_of _ h2 h3] at he
  linarith

end Two

/-! ### The count -/

section Balance

/-- **The bound on the edges of a web.** With `n₁` residues passed once and `n₂` passed twice,
`p = n₁ + n₂`, the web has `p + n₂` edges; they are at most `2 p q / (q + 1)` exactly when
`n₁ ≥ 2 n₂ / (q - 1)`. -/
theorem web_bound_iff {n₁ n₂ p q : ℚ} (hq : 1 < q) (hp : n₁ + n₂ = p) :
    p + n₂ ≤ 2 * p * q / (q + 1) ↔ 2 * n₂ / (q - 1) ≤ n₁ := by
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith), ← hp]
  constructor <;> intro h <;> linarith

/-- **What the residues passed once must give to each class.** Let `T = n₁ (q - 1) + n₂ (q - 2)` be
the number of edges inside the cosets, and `g ≤ 2 n₂` the number of passes, at residues passed
twice, whose two ends differ by a given class. The class gets `(g + (2 q - 8) n₂) / (q - 3)` from
the residues passed twice; its share `2 T / (q - 1)` leaves at least `n₁` to the `n₁` others. -/
theorem web_share {n₁ n₂ q g : ℚ} (hq : 3 < q) (hg : g ≤ 2 * n₂) (h : 2 * n₂ / (q - 1) ≤ n₁) :
    n₁ ≤ 2 * (n₁ * (q - 1) + n₂ * (q - 2)) / (q - 1) - (g + (2 * q - 8) * n₂) / (q - 3) := by
  have h1 : (g + (2 * q - 8) * n₂) / (q - 3) ≤ 2 * n₂ := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 2 * (n₁ * (q - 1) + n₂ * (q - 2)) / (q - 1) = 2 * n₁ + 2 * n₂ - 2 * n₂ / (q - 1) := by
    have : q - 1 ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- **Balance, in dual form.** Let `f` be even on `ℤ/q`, `f 0 = 0`, with its largest value on the
`s ≠ 0` at `s₀`. Give `n₁` cosets the path heavy in `s₀`, `(q - 2) f s₀ + f d`, and `n₂` cosets two
passes, `((q - 4) ∑ f + f d + f d') / (q - 3)`; `w` holds the weights of the `f d`: `1` for a coset
passed once and `1 / (q - 3)` for each pass of the others. If `n₁ ≥ 2 n₂ / (q - 1)`, the total is
at least the equal use of all the classes, `(n₁ (q - 1) + n₂ (q - 2)) / (q - 1) ∑ f`. -/
theorem balance {q : ℕ} [Fact q.Prime] (hq : 3 < q) {f : ZMod q → ℚ} (hf : ∀ x, f (-x) = f x)
    (h0 : f 0 = 0) {s₀ : ZMod q} (hs : ∀ s ≠ 0, f s ≤ f s₀) {n₁ n₂ : ℚ}
    (h : 2 * n₂ / (q - 1) ≤ n₁) {ι : Type*} (K : Finset ι) (w : ι → ℚ) (d : ι → ZMod q)
    (hw : ∀ k ∈ K, 0 ≤ w k) (hd : ∀ k ∈ K, d k ≠ 0) (hwK : ∑ k ∈ K, w k = n₁ + 2 * n₂ / (q - 3)) :
    (n₁ * (q - 1) + n₂ * (q - 2)) / (q - 1) * ∑ x, f x ≤
      n₁ * (q - 2) * f s₀ + ∑ k ∈ K, w k * f (d k) + n₂ * (q - 4) / (q - 3) * ∑ x, f x := by
  have hq' : (3 : ℚ) < q := by exact_mod_cast hq
  -- `H` is the sum of the gaps `f s₀ - f s`
  set H := ∑ s ∈ univ.erase 0, (f s₀ - f s) with hH
  have hY : ∑ x, f x = (q - 1) * f s₀ - H := by
    rw [hH, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub (by omega), ← add_sum_erase univ f (mem_univ 0), h0]
    push_cast; ring
  have hgap : ∀ x ≠ 0, f s₀ - f x ≤ H / 2 := by
    intro x hx
    have h1 : ∑ s ∈ ({x, -x} : Finset (ZMod q)), (f s₀ - f s) ≤ H := by
      refine sum_le_sum_of_subset_of_nonneg (fun s hs' => ?_) fun s hs' _ =>
        sub_nonneg.2 (hs s (mem_erase.1 hs').1)
      simp only [mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl
      · exact mem_erase.2 ⟨hx, mem_univ _⟩
      · exact mem_erase.2 ⟨neg_ne_zero.2 hx, mem_univ _⟩
    rw [sum_pair (ne_neg_self_of_odd hq.le hx), hf] at h1
    linarith
  have hK : (n₁ + 2 * n₂ / (q - 3)) * (f s₀ - H / 2) ≤ ∑ k ∈ K, w k * f (d k) := by
    rw [← hwK, sum_mul]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (by linarith [hgap _ (hd k hk)]) (hw k hk)
  have hH0 : 0 ≤ H := sum_nonneg fun s hs' => sub_nonneg.2 (hs s (mem_erase.1 hs').1)
  have h3 : (q - 3 : ℚ) ≠ 0 := by linarith
  have h1 : (q - 1 : ℚ) ≠ 0 := by linarith
  have key : n₁ * (q - 2) * f s₀ + (n₁ + 2 * n₂ / (q - 3)) * (f s₀ - H / 2) +
      n₂ * (q - 4) / (q - 3) * ((q - 1) * f s₀ - H) -
        (n₁ * (q - 1) + n₂ * (q - 2)) / (q - 1) * ((q - 1) * f s₀ - H) =
      (n₁ - 2 * n₂ / (q - 1)) * H / 2 := by
    field_simp; ring
  have := mul_nonneg (sub_nonneg.2 h) hH0
  rw [hY]
  linarith

end Balance

/-! ### All the residues together -/

section Residues

variable {p q : ℕ} [NeZero p] [hq : Fact q.Prime]

/-- **Equal use of the classes for a web, in dual form.** Let `x i`, `i < ν`, be residues modulo
`p`, each met once or twice, and let the pass `i` enter the complete graph on `ℤ/q` over `x i` at
`l i` and leave it at `l (i + 1)`, all these ends over one residue being different. If
`ν ≤ 2 p q / (q + 1)`, then for every even `f` the passes can be chosen, those over one residue
sharing all its points, so that their total weight is at least that of the equal use of all the
classes, `(p q - ν) / (q - 1) ∑ f`. (By Farkas' lemma: some mixture of such choices uses all the
classes equally.) -/
theorem exists_passes (hq3 : 3 < q) {ν : ℕ} (hν : ν * (q + 1) ≤ 2 * (p * q)) {x : ℕ → ZMod p}
    {l : ℕ → ZMod q} (ends : ∀ i < ν, ∀ j < ν, x i = x j →
      l i ≠ l (j + 1) ∧ (i ≠ j → l i ≠ l j ∧ l (i + 1) ≠ l (j + 1)))
    (surj : ∀ a, ∃ i < ν, x i = a) (two : ∀ a, ((range ν).filter (x · = a)).card ≤ 2)
    {f : ZMod q → ℚ} (hf : ∀ x, f (-x) = f x) (h0 : f 0 = 0) :
    ∃ L : ℕ → List (ZMod q),
      (∀ i < ν, (L i).head? = some (l i) ∧ (L i).getLast? = some (l (i + 1)) ∧ (L i).Nodup) ∧
      (∀ i < ν, ∀ j < ν, i ≠ j → x i = x j → (L i).Disjoint (L j)) ∧
      (∀ a k, ∃ i < ν, x i = a ∧ k ∈ L i) ∧
      (p * q - ν : ℚ) / (q - 1) * ∑ s, f s ≤
        ∑ i ∈ range ν, pathSum (fun a b => f (b - a)) (L i) := by
  classical
  have hq' : (3 : ℚ) < q := by exact_mod_cast hq3
  have hq3' : (q - 3 : ℚ) ≠ 0 := by linarith
  let R : ZMod p → Finset ℕ := fun a => (range ν).filter (x · = a)
  have hR : ∀ {a i}, i ∈ R a ↔ i < ν ∧ x i = a := by simp [R]
  have hR0 : ∀ a, 0 < (R a).card := fun a => by
    obtain ⟨i, hi, hia⟩ := surj a
    exact card_pos.2 ⟨i, hR.2 ⟨hi, hia⟩⟩
  have hR2 : ∀ a, (R a).card ≠ 1 → (R a).card = 2 := fun a h => by
    have := hR0 a; have := two a; simp only [R] at *; omega
  let d : ℕ → ZMod q := fun i => l (i + 1) - l i
  have hd : ∀ i < ν, d i ≠ 0 := fun i hi => sub_ne_zero.2 (ends i hi i hi rfl).1.symm
  obtain ⟨s₀, hs₀, hmax⟩ := exists_max_image (univ.erase (0 : ZMod q)) f
    ⟨1, mem_erase.2 ⟨one_ne_zero, mem_univ _⟩⟩
  have hs₀0 := (mem_erase.1 hs₀).1
  let w : ℕ → ℚ := fun i => if (R (x i)).card = 1 then 1 else 1 / (q - 3)
  -- one residue
  have hres : ∀ a, ∃ L : ℕ → List (ZMod q),
      (∀ i ∈ R a, (L i).head? = some (l i) ∧ (L i).getLast? = some (l (i + 1)) ∧ (L i).Nodup) ∧
      (∀ i ∈ R a, ∀ j ∈ R a, i ≠ j → (L i).Disjoint (L j)) ∧ (∀ k, ∃ i ∈ R a, k ∈ L i) ∧
      (if (R a).card = 1 then (q - 2) * f s₀ else (q - 4) / (q - 3) * ∑ s, f s) +
        ∑ i ∈ R a, w i * f (d i) ≤ ∑ i ∈ R a, pathSum (fun a b => f (b - a)) (L i) := by
    intro a
    have hw : ∀ i ∈ R a, w i * f (d i) =
        (if (R a).card = 1 then (1 : ℚ) else 1 / (q - 3)) * f (d i) :=
      fun i hi => by simp only [w, (hR.1 hi).2]
    rw [sum_congr rfl hw]
    by_cases h1 : (R a).card = 1
    · obtain ⟨i, hi⟩ := card_eq_one.1 h1
      have hi' := hR.1 (hi ▸ mem_singleton_self i : i ∈ R a)
      obtain ⟨P, hP1, hP2, hP3, hP4, hP5⟩ := exists_path_heavy (i := l i) (j := l (i + 1))
        (ends i hi'.1 i hi'.1 rfl).1 hs₀0
      simp only [ite_eq_left h1]
      simp only [hi, mem_singleton, sum_singleton]
      refine ⟨fun _ => P, ?_, ?_, fun k => ⟨i, rfl, hP4 k⟩, ?_⟩
      · rintro _ rfl; exact ⟨hP1, hP2, hP3⟩
      · rintro _ rfl _ rfl h; exact absurd rfl h
      · rw [hP5 f hf, one_mul]
    · obtain ⟨i, j, hij, hi⟩ := card_eq_two.1 (hR2 a h1)
      have hi' := hR.1 (hi ▸ mem_insert_self i {j} : i ∈ R a)
      have hj' := hR.1 (hi ▸ mem_insert_of_mem (mem_singleton_self j) : j ∈ R a)
      have hxij := hi'.2.trans hj'.2.symm
      have e1 := ends i hi'.1 j hj'.1 hxij
      have e2 := ends j hj'.1 i hi'.1 hxij.symm
      have hE : ({l i, l (i + 1), l j, l (j + 1)} : Finset (ZMod q)).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (ends j hj'.1 j hj'.1 rfl).1]
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨e2.1.symm, (e1.2 hij).2⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(ends i hi'.1 i hi'.1 rfl).1, (e1.2 hij).1, e1.1⟩
      obtain ⟨m, hm⟩ : ∃ m, q = m + 4 := ⟨q - 4, by omega⟩
      obtain ⟨P, P', h1', h2, h3, h4, h5, h6, h7⟩ := exists_two_passes (m := m)
        ((ZMod.card q).trans hm) hf h0 hE
      have hdis := (List.nodup_append'.1 h5)
      simp only [ite_eq_right h1]
      simp only [hi, mem_insert, mem_singleton, sum_pair hij]
      refine ⟨fun n => if n = i then P else P', ?_, ?_, fun k => ?_, ?_⟩
      · rintro _ (rfl | rfl)
        · simpa using ⟨h1', h2, hdis.1⟩
        · simpa [hij.symm] using ⟨h3, h4, hdis.2.1⟩
      · rintro _ (rfl | rfl) _ (rfl | rfl) h
        · exact absurd rfl h
        · simpa [hij.symm] using hdis.2.2
        · simpa [hij.symm] using hdis.2.2.symm
        · exact absurd rfl h
      · rcases List.mem_append.1 (h6 k) with h | h
        · exact ⟨i, Or.inl rfl, by simpa using h⟩
        · exact ⟨j, Or.inr rfl, by simpa [hij.symm] using h⟩
      · simp only [ite_true, ite_eq_right hij.symm]
        refine le_trans (le_of_eq ?_) h7
        have hmq : (m : ℚ) = q - 4 := by rw [hm]; push_cast; ring
        rw [hmq, show (q - 4 + 1 : ℚ) = q - 3 by ring]
        simp only [d]
        field_simp
        ring
  choose L hL1 hL2 hL3 hL4 using hres
  refine ⟨fun i => L (x i) i, fun i hi => hL1 _ i (hR.2 ⟨hi, rfl⟩), fun i hi j hj hij hx => ?_,
    fun a k => ?_, ?_⟩
  · change (L (x i) i).Disjoint (L (x j) j)
    rw [← hx]; exact hL2 _ i (hR.2 ⟨hi, rfl⟩) j (hR.2 ⟨hj, hx.symm⟩) hij
  · obtain ⟨i, hi, hk⟩ := hL3 a k
    obtain ⟨h1, rfl⟩ := hR.1 hi
    exact ⟨i, h1, rfl, hk⟩
  -- the sums over the passes, residue by residue
  have hfib : ∀ g : ℕ → ℚ, ∑ i ∈ range ν, g i = ∑ a, ∑ i ∈ R a, g i := fun g =>
    (sum_fiberwise (range ν) x g).symm
  set n₁ := (univ.filter fun a => (R a).card = 1).card
  set n₂ := (univ.filter fun a => ¬ (R a).card = 1).card
  have hite : ∀ u v : ℚ, ∑ a, (if (R a).card = 1 then u else v) = n₁ * u + n₂ * v := by
    intro u v; rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hp : (n₁ + n₂ : ℚ) = p := by
    have := hite 1 1
    simpa using this.symm
  have hνn : (ν : ℚ) = n₁ * 1 + n₂ * 2 := by
    rw [← hite, ← card_range ν, ← nsmul_one, ← sum_const, hfib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_const, nsmul_one]
    split_ifs with h
    · rw [h, Nat.cast_one]
    · rw [hR2 a h, Nat.cast_ofNat]
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hL4 a
  rw [sum_add_distrib, ← hfib, hite] at hsum
  have hrhs : ∑ i ∈ range ν, pathSum (fun a b => f (b - a)) (L (x i) i) =
      ∑ a, ∑ i ∈ R a, pathSum (fun a b => f (b - a)) (L a i) := by
    rw [hfib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i hi => by rw [(hR.1 hi).2]
  have hwsum : ∑ i ∈ range ν, w i = n₁ + 2 * n₂ / (q - 3) := by
    rw [hfib, show (n₁ + 2 * n₂ / (q - 3) : ℚ) = n₁ * 1 + n₂ * (2 / (q - 3)) by ring, ← hite]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun i hi => (by simp only [w, (hR.1 hi).2] :
      w i = if (R a).card = 1 then (1 : ℚ) else 1 / (q - 3)), sum_const, nsmul_eq_mul]
    split_ifs with h
    · rw [h]; norm_num
    · rw [hR2 a h]; push_cast; ring
  have hbound : 2 * (n₂ : ℚ) / (q - 1) ≤ n₁ := by
    rw [← web_bound_iff (by linarith) hp, le_div_iff₀ (by linarith)]
    have : (ν * (q + 1) : ℚ) ≤ 2 * (p * q) := by exact_mod_cast hν
    rw [hνn, ← hp] at this
    rw [← hp]; linarith
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [w]; split_ifs
    · exact zero_le_one
    · exact one_div_nonneg.2 (by linarith)
  have hbal := balance hq3 hf h0 (fun s hs => hmax s (mem_erase.2 ⟨hs, mem_univ _⟩)) hbound
    (range ν) w d (fun i _ => hw0 i) (fun i hi => hd i (mem_range.1 hi)) hwsum
  rw [hrhs]
  refine le_trans (le_of_eq ?_) (hbal.trans (le_trans (le_of_eq ?_) hsum))
  · rw [hνn, ← hp]; congr 2; ring
  · ring

end Residues

end PathAverage
