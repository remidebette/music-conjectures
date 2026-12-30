module

public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Ring

/-!
# Alternating orders from bricks (odd `μ` dividing `(p - 1) / 2` or `(p + 1) / 2`)

Formalizes the **brick lemma** of `notes/problems/gillibert-fair-traversal.md` ("One line outside
N", implemented in `scripts/fair_pq_linked.py`):

For every odd `μ ≥ 3` and every `m ≥ 1`:
* when `p = 2 μ m + 1`, there is a duplicate-free ordering of `{0, …, p - 1}` whose consecutive
  steps alternate strictly between `± μ` and `± 1` (in `ℕ`, no wrap-around);
* when `p = 2 μ m - 1`, there is likewise such an ordering of `{0, …, p - 1}`.

Each brick `brick a μ c` covers columns `k = 0, …, c - 1` of `{a, …, a + c - 1} ∪ {a + μ, …,
a + μ + c - 1}` by alternating `[a + k, a + k + μ]` (for `k` even) and `[a + k + μ, a + k]`
(for `k` odd). Because `μ` is odd, a full brick (`c = μ`) starts at `a`, ends at `a + 2 μ - 1`,
and joins to the next brick (starting at `a + 2 μ`) by `+ 1`.

Ours (no source): the Lean formalization.
-/

@[expose] public section

namespace BrickOrder

open List

/-- Steps of `l` alternate strictly between `± a` and `± b` (in `ℕ`). -/
def Alt (a b : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => (y = x + a ∨ x = y + a) ∧ Alt b a (y :: t)

lemma alt_append {a b : ℕ} :
    ∀ {l₁ l₂ : List ℕ} (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      Alt a b l₁ →
      (if l₁.length % 2 = 1 then Alt b a l₂ else Alt a b l₂) →
      (let s := if l₁.length % 2 = 1 then a else b
       l₂.head h2 = l₁.getLast h1 + s ∨ l₁.getLast h1 = l₂.head h2 + s) →
      Alt a b (l₁ ++ l₂)
  | [], _, h1, _, _, _, _ => (h1 rfl).elim
  | [x], l₂, _, h2, _, ha2, hj => by
    cases l₂ with
    | nil => exact (h2 rfl).elim
    | cons y t =>
      simp only [length_singleton, ↓reduceIte, getLast_singleton, head_cons] at ha2 hj
      exact ⟨hj, ha2⟩
  | x :: y :: t, l₂, _, h2, ⟨hxy, hyt⟩, ha2, hj => by
    refine ⟨hxy, ?_⟩
    have ha2' : if (y :: t).length % 2 = 1 then Alt a b l₂ else Alt b a l₂ := by
      by_cases h : (x :: y :: t).length % 2 = 1
      · simp only [h, ↓reduceIte] at ha2
        simp only [show ¬((y :: t).length % 2 = 1) by simp only [length_cons] at h ⊢; omega, ↓reduceIte]
        exact ha2
      · simp only [h, ↓reduceIte] at ha2
        simp only [show (y :: t).length % 2 = 1 by simp only [length_cons] at h ⊢; omega, ↓reduceIte]
        exact ha2
    have hj' :
        let s := if (y :: t).length % 2 = 1 then b else a
        l₂.head h2 = (y :: t).getLast (by simp) + s ∨ (y :: t).getLast (by simp) = l₂.head h2 + s := by
      have hgl : (x :: y :: t).getLast (by simp) = (y :: t).getLast (by simp) :=
        List.getLast_cons_cons
      rw [hgl] at hj
      by_cases h : (x :: y :: t).length % 2 = 1
      · have h' : ¬((y :: t).length % 2 = 1) := by simp only [length_cons] at h ⊢; omega
        simp only [h, ↓reduceIte] at hj
        simp only [h', ↓reduceIte]; exact hj
      · have h' : (y :: t).length % 2 = 1 := by simp only [length_cons] at h ⊢; omega
        simp only [h, ↓reduceIte] at hj
        simp only [h', ↓reduceIte]; exact hj
    exact alt_append (by simp) h2 hyt ha2' hj'

lemma nodup_append_of_disjoint {l₁ l₂ : List ℕ}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun x hx _ hy hxy => hd x hx (hxy ▸ hy)⟩

/-- `c` columns of a brick of jump `μ` starting at `a` and column offset `k`. -/
def brickFrom (a μ k : ℕ) : ℕ → List ℕ
  | 0 => []
  | c + 1 =>
    (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]) ++
      brickFrom a μ (k + 1) c

/-- A brick starting at `a` with jump `μ` and `c` columns. -/
def brick (a μ c : ℕ) : List ℕ :=
  brickFrom a μ 0 c

@[simp] lemma length_brickFrom (a μ k c : ℕ) :
    (brickFrom a μ k c).length = 2 * c := by
  induction c generalizing k with
  | zero => simp [brickFrom]
  | succ c ih =>
    by_cases h : k % 2 = 0 <;> simp [brickFrom, h, ih] <;> ring

@[simp] lemma length_brick (a μ c : ℕ) : (brick a μ c).length = 2 * c :=
  length_brickFrom a μ 0 c

lemma brickFrom_ne_nil {a μ k c : ℕ} (hc : 0 < c) : brickFrom a μ k c ≠ [] := by
  intro he; have := congrArg length he; simp at this; omega

lemma mem_brickFrom {a μ k c x : ℕ} :
    x ∈ brickFrom a μ k c ↔ ∃ j, k ≤ j ∧ j < k + c ∧ (x = a + j ∨ x = a + j + μ) := by
  induction c generalizing k with
  | zero => simp [brickFrom]; omega
  | succ c ih =>
    simp only [brickFrom, mem_append, ih]
    constructor
    · intro h
      rcases h with h1 | ⟨j, hj1, hj2, hjx⟩
      · by_cases hk : k % 2 = 0
        · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false] at h1
          exact ⟨k, le_rfl, by omega, h1⟩
        · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false] at h1
          exact ⟨k, le_rfl, by omega, h1.symm⟩
      · exact ⟨j, by omega, by omega, hjx⟩
    · rintro ⟨j, hj1, hj2, hjx⟩
      by_cases hjk : j = k
      · left; subst hjk
        by_cases hk : j % 2 = 0
        · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false]; exact hjx
        · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false]; exact hjx.symm
      · right; exact ⟨j, by omega, by omega, hjx⟩

lemma mem_brick {a μ c x : ℕ} :
    x ∈ brick a μ c ↔ ∃ j < c, (x = a + j ∨ x = a + j + μ) := by
  simp [brick, mem_brickFrom]

lemma nodup_brickFrom (a μ k c : ℕ) (hμ : 0 < μ) (hc : c ≤ μ) :
    (brickFrom a μ k c).Nodup := by
  induction c generalizing k with
  | zero => simp [brickFrom]
  | succ c ih =>
    have hhead_nd : (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]).Nodup := by
      by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega
    refine nodup_append_of_disjoint hhead_nd (ih (k + 1) (by omega)) ?_
    intro x hx hy
    rw [mem_brickFrom] at hy
    obtain ⟨j, hj1, hj2, hjx⟩ := hy
    have hxk : x = a + k ∨ x = a + k + μ := by
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false] at hx; exact hx
      · simp only [hk, ↓reduceIte, mem_cons, not_mem_nil, or_false] at hx; exact hx.symm
    rcases hxk with rfl | rfl <;> rcases hjx with h | h <;> omega

lemma head_brickFrom {a μ k c : ℕ} (hc : 0 < c) :
    (brickFrom a μ k c).head (brickFrom_ne_nil hc) =
      if k % 2 = 0 then a + k else a + k + μ := by
  cases c with
  | zero => omega
  | succ c =>
    have hne : (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]) ≠ [] := by
      by_cases hk : k % 2 = 0 <;> simp [hk]
    simp only [brickFrom, List.head_append_of_ne_nil hne]
    by_cases hk : k % 2 = 0 <;> simp [hk]

lemma getLast_brickFrom {a μ k c : ℕ} (hc : 0 < c) :
    (brickFrom a μ k c).getLast (brickFrom_ne_nil hc) =
      if (k + c - 1) % 2 = 0 then a + (k + c - 1) + μ else a + (k + c - 1) := by
  induction c generalizing k with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero =>
      simp only [brickFrom, append_nil, Nat.add_sub_cancel]
      by_cases hk : k % 2 = 0 <;> simp [hk]
    | succ c =>
      have hne := brickFrom_ne_nil (a := a) (μ := μ) (k := k + 1) (by omega : 0 < c + 1)
      have hgl : (brickFrom a μ k (c + 2)).getLast (brickFrom_ne_nil hc) =
          (brickFrom a μ (k + 1) (c + 1)).getLast hne :=
        List.getLast_append_of_ne_nil _ hne
      rw [hgl, ih (by omega)]
      have hidx : k + 1 + (c + 1) - 1 = k + (c + 2) - 1 := by omega
      rw [hidx]

lemma alt_brickFrom (a μ k c : ℕ) : Alt μ 1 (brickFrom a μ k c) := by
  induction c generalizing k with
  | zero => simp [brickFrom, Alt]
  | succ c ih =>
    have hpair_alt : Alt μ 1 (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]) := by
      by_cases hk : k % 2 = 0 <;> simp [hk, Alt]
    cases c with
    | zero => simpa [brickFrom] using hpair_alt
    | succ c =>
      have hne1 : (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]) ≠ [] := by
        by_cases hk : k % 2 = 0 <;> simp [hk]
      have hne2 := brickFrom_ne_nil (a := a) (μ := μ) (k := k + 1) (by omega : 0 < c + 1)
      have hlen : (if k % 2 = 0 then [a + k, a + k + μ] else [a + k + μ, a + k]).length % 2 = 0 := by
        by_cases hk : k % 2 = 0 <;> simp [hk]
      refine alt_append hne1 hne2 hpair_alt ?_ ?_
      · rw [hlen]; simp only [show ¬(0 = 1) by decide, ↓reduceIte]; exact ih (k + 1)
      · dsimp only
        rw [hlen, ite_eq_right (by decide : ¬(0 = 1)), head_brickFrom (by omega)]
        by_cases hk : k % 2 = 0
        · simp only [hk, ↓reduceIte, getLast_cons_cons, getLast_singleton,
            show ¬((k + 1) % 2 = 0) by omega]
          left; omega
        · simp only [hk, ↓reduceIte, getLast_cons_cons, getLast_singleton,
            show (k + 1) % 2 = 0 by omega]
          left; omega

/-! ### Chaining `m` full bricks of odd width `μ` -/

/-- `m` consecutive full bricks starting at `a`. -/
def bricks (a μ : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => brick a μ μ ++ bricks (a + 2 * μ) μ m

@[simp] lemma length_bricks (a μ m : ℕ) : (bricks a μ m).length = 2 * μ * m := by
  induction m generalizing a with
  | zero => simp [bricks]
  | succ m ih => simp [bricks, ih]; ring

lemma bricks_ne_nil {a μ m : ℕ} (hμ : 0 < μ) (hm : 0 < m) : bricks a μ m ≠ [] := by
  intro he; have := congrArg length he; simp at this
  rcases this with (rfl | rfl) | rfl <;> omega

lemma mem_bricks {a μ m x : ℕ} :
    x ∈ bricks a μ m ↔ a ≤ x ∧ x < a + 2 * μ * m := by
  induction m generalizing a with
  | zero => simp [bricks]
  | succ m ih =>
    simp only [bricks, mem_append, mem_brick, ih]
    have hmul : a + 2 * μ * (m + 1) = a + 2 * μ + 2 * μ * m := by ring
    constructor
    · rintro (⟨j, hj, rfl | rfl⟩ | ⟨h1, h2⟩) <;>
        exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x < a + 2 * μ
      · left
        by_cases hx1 : x < a + μ
        · exact ⟨x - a, by omega, Or.inl (by omega)⟩
        · exact ⟨x - a - μ, by omega, Or.inr (by omega)⟩
      · right; exact ⟨by omega, by omega⟩

lemma nodup_bricks (a μ m : ℕ) (hμ : 0 < μ) : (bricks a μ m).Nodup := by
  induction m generalizing a with
  | zero => simp [bricks]
  | succ m ih =>
    refine nodup_append_of_disjoint (nodup_brickFrom a μ 0 μ hμ le_rfl) (ih (a + 2 * μ)) ?_
    intro x hx hy
    rw [brick, mem_brickFrom] at hx
    rw [mem_bricks] at hy
    obtain ⟨j, _, hj, rfl | rfl⟩ := hx <;> omega

lemma head_bricks {a μ m : ℕ} (hμ : 0 < μ) (hm : 0 < m) :
    (bricks a μ m).head (bricks_ne_nil hμ hm) = a := by
  cases m with
  | zero => omega
  | succ m =>
    have hne : brick a μ μ ≠ [] := brickFrom_ne_nil hμ
    rw [show (bricks a μ (m + 1)).head (bricks_ne_nil hμ hm) = (brick a μ μ).head hne from
          List.head_append_of_ne_nil hne,
        show (brick a μ μ).head hne = (brickFrom a μ 0 μ).head hne from rfl,
        head_brickFrom hμ]
    simp

lemma getLast_bricks {a μ m : ℕ} (hμ : 0 < μ) (hodd : μ % 2 = 1) (hm : 0 < m) :
    (bricks a μ m).getLast (bricks_ne_nil hμ hm) = a + 2 * μ * m - 1 := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [bricks, append_nil, brick, getLast_brickFrom hμ, zero_add]
      have hpar : (μ - 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte]; omega
    | succ m =>
      have hne := bricks_ne_nil (a := a + 2 * μ) hμ (by omega : 0 < m + 1)
      have hgl : (bricks a μ (m + 2)).getLast (bricks_ne_nil hμ hm) =
          (bricks (a + 2 * μ) μ (m + 1)).getLast hne :=
        List.getLast_append_of_ne_nil _ hne
      rw [hgl, ih (a := a + 2 * μ) (by omega)]
      have hidx : a + 2 * μ + 2 * μ * (m + 1) = a + 2 * μ * (m + 2) := by ring
      rw [hidx]

lemma alt_bricks {a μ m : ℕ} (hμ : 0 < μ) (hodd : μ % 2 = 1) :
    Alt μ 1 (bricks a μ m) := by
  induction m generalizing a with
  | zero => simp [bricks, Alt]
  | succ m ih =>
    cases m with
    | zero => simpa [bricks, brick] using alt_brickFrom a μ 0 μ
    | succ m =>
      have hne1 : brick a μ μ ≠ [] := brickFrom_ne_nil hμ
      have hne2 := bricks_ne_nil (a := a + 2 * μ) hμ (by omega : 0 < m + 1)
      have hlen : (brick a μ μ).length % 2 = 0 := by simp
      refine alt_append hne1 hne2 (alt_brickFrom a μ 0 μ) ?_ ?_
      · rw [hlen]; simp only [show ¬(0 = 1) by decide, ↓reduceIte]; exact ih
      · dsimp only
        rw [hlen, ite_eq_right (by decide : ¬(0 = 1)),
            show (brick a μ μ).getLast hne1 = (brickFrom a μ 0 μ).getLast hne1 from rfl,
            getLast_brickFrom hμ, head_bricks hμ (by omega), zero_add]
        have hpar : (μ - 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte]; left; omega

/-! ### The brick lemma -/

/-- **Brick lemma (`p = 2 μ m + 1`).** For odd `μ ≥ 3` and `m ≥ 1`, `{0, …, 2 μ m}` has a
duplicate-free ordering whose consecutive steps alternate strictly between `± μ` and `± 1`. -/
theorem exists_alt_order_add_one {μ m : ℕ} (hμ : 3 ≤ μ) (hodd : μ % 2 = 1) (hm : 1 ≤ m) :
    let p := 2 * μ * m + 1
    ∃ l : List ℕ, l.length = p ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x < p) ∧ Alt μ 1 l := by
  intro p
  let l := bricks 0 μ m ++ [p - 1]
  have hne : bricks 0 μ m ≠ [] := bricks_ne_nil (by omega) hm
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · simp [l, p]
  · refine nodup_append_of_disjoint (nodup_bricks 0 μ m (by omega)) (by simp) ?_
    intro x hx hy
    rw [mem_bricks] at hx; simp only [mem_singleton] at hy; omega
  · intro x
    simp only [l, mem_append, mem_bricks, mem_singleton]
    omega
  · have hlen : (bricks 0 μ m).length % 2 = 0 := by simp [Nat.mul_assoc]
    refine alt_append hne (by simp) (alt_bricks (by omega) hodd) ?_ ?_
    · rw [hlen]; simp [Alt]
    · dsimp only
      rw [hlen, ite_eq_right (by decide : ¬(0 = 1)), getLast_bricks (by omega) hodd hm, head_cons]
      left; simp only [p]
      have hpos : 0 < 2 * μ * m := Nat.mul_pos (by omega) (by omega)
      omega

/-- **Brick lemma (`p = 2 μ m - 1`).** For odd `μ ≥ 3` and `m ≥ 1`, `{0, …, 2 μ m - 2}` has a
duplicate-free ordering whose consecutive steps alternate strictly between `± μ` and `± 1`. -/
theorem exists_alt_order_sub_one {μ m : ℕ} (hμ : 3 ≤ μ) (hodd : μ % 2 = 1) (hm : 1 ≤ m) :
    let p := 2 * μ * m - 1
    ∃ l : List ℕ, l.length = p ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x < p) ∧ Alt μ 1 l := by
  intro p
  let a := 2 * μ * (m - 1)
  let b := bricks 0 μ (m - 1)
  let tail := brick a μ (μ - 1) ++ [p - μ]
  let l := b ++ tail
  have htail_ne : tail ≠ [] := by simp [tail]
  have hb1_ne : brick a μ (μ - 1) ≠ [] := brickFrom_ne_nil (by omega)
  have htail_alt : Alt μ 1 tail := by
    have hlen : (brick a μ (μ - 1)).length % 2 = 0 := by simp
    refine alt_append hb1_ne (by simp) (alt_brickFrom a μ 0 (μ - 1)) ?_ ?_
    · rw [hlen]; simp [Alt]
    · dsimp only
      rw [hlen, ite_eq_right (by decide : ¬(0 = 1)),
          show (brick a μ (μ - 1)).getLast hb1_ne = (brickFrom a μ 0 (μ - 1)).getLast hb1_ne from rfl,
          getLast_brickFrom (by omega), head_cons]
      have hpar : ¬((0 + (μ - 1) - 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte]; left
      have ha_eq : a + 2 * μ = 2 * μ * m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
          _ = 2 * μ * m := by rw [← hm_eq]
      omega
  have htail_nd : tail.Nodup :=
    nodup_append_of_disjoint (nodup_brickFrom a μ 0 (μ - 1) (by omega) (by omega)) (by simp)
      fun x hx hy => by
        rw [brick, mem_brickFrom] at hx; simp only [mem_singleton] at hy
        obtain ⟨j, _, hj, rfl | rfl⟩ := hx
        · have ha_eq : a + 2 * μ = 2 * μ * m := by
            have hm_eq : m = (m - 1) + 1 := by omega
            calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
              _ = 2 * μ * m := by rw [← hm_eq]
          omega
        · have ha_eq : a + 2 * μ = 2 * μ * m := by
            have hm_eq : m = (m - 1) + 1 := by omega
            calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
              _ = 2 * μ * m := by rw [← hm_eq]
          omega
  have hmem_tail : ∀ x, x ∈ tail ↔ a ≤ x ∧ x < p := by
    intro x
    have ha_eq : a + 2 * μ = 2 * μ * m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
        _ = 2 * μ * m := by rw [← hm_eq]
    simp only [tail, mem_append, mem_brick, mem_singleton]
    constructor
    · rintro (⟨j, hj, rfl | rfl⟩ | rfl) <;> omega
    · rintro ⟨h1, h2⟩
      by_cases hx1 : x < a + μ - 1
      · left; exact ⟨x - a, by omega, Or.inl (by omega)⟩
      · by_cases hx2 : x = a + μ - 1
        · right; omega
        · left; exact ⟨x - a - μ, by omega, Or.inr (by omega)⟩
  refine ⟨l, ?_, ?_, ?_, ?_⟩
  · have ha_eq : a + 2 * μ = 2 * μ * m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
        _ = 2 * μ * m := by rw [← hm_eq]
    simp only [l, b, tail, length_append, length_bricks, length_brick, length_singleton]
    omega
  · refine nodup_append_of_disjoint (nodup_bricks 0 μ (m - 1) (by omega)) htail_nd ?_
    intro x hx hy
    rw [mem_bricks] at hx; rw [hmem_tail] at hy; omega
  · intro x
    simp only [l, b, mem_append, mem_bricks, hmem_tail]
    have ha_eq : a + 2 * μ = 2 * μ * m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc a + 2 * μ = 2 * μ * ((m - 1) + 1) := by simp only [a]; ring
        _ = 2 * μ * m := by rw [← hm_eq]
    omega
  · by_cases hm1 : m = 1
    · simpa [l, b, hm1, bricks] using htail_alt
    · have hb_ne : b ≠ [] := bricks_ne_nil (by omega) (by omega)
      have hlen : b.length % 2 = 0 := by simp [b, Nat.mul_assoc]
      refine alt_append hb_ne htail_ne (alt_bricks (by omega) hodd) ?_ ?_
      · rw [hlen]; simp only [show ¬(0 = 1) by decide, ↓reduceIte]; exact htail_alt
      · dsimp only
        rw [hlen, ite_eq_right (by decide : ¬(0 = 1)),
            show b.getLast hb_ne = (bricks 0 μ (m - 1)).getLast hb_ne from rfl,
            getLast_bricks (by omega) hodd (by omega),
            show tail.head htail_ne = (brick a μ (μ - 1)).head hb1_ne from
              List.head_append_of_ne_nil hb1_ne,
            show (brick a μ (μ - 1)).head hb1_ne = (brickFrom a μ 0 (μ - 1)).head hb1_ne from rfl,
            head_brickFrom (by omega)]
        simp only [Nat.zero_mod, ↓reduceIte, add_zero, a]
        have hpos : 0 < 2 * μ * (m - 1) := Nat.mul_pos (by omega) (by omega)
        left; omega

end BrickOrder
