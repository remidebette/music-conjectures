module

public import MusicConjectures.Paths.BackbiteCheck

/-!
# A keyed certificate for backbites, checked in chunks

`MusicConjectures.BackbiteCheck` lists every Hamiltonian path ending at a vertex `v₀` and numbers
them; the kernel compares the list with the enumerator and finds each parent by its number in the
list. For the hexagonal pads (51 932 paths) that ran out of memory. Here:

* the paths are not listed: the kernel runs the enumerator itself, from **seeds** (the paths of a
  few vertices ending at `v₀`), one check per seed (`chunkOK`); `lev_eq_flatMap` proves that the
  seeds and their completions give back the whole enumeration;
* each path has a **witness** in a search tree keyed by a number (`key`; `WTree.get`): its depth,
  and a move (a backbite at either end, then possibly a reversal) whose result, moved by the
  symmetry sending its last vertex to `v₀` (`norm`), has a witness of depth one less; depth `0`
  only for the root. Nothing is assumed of the tree: a lookup that fails makes the check fail, and
  two paths with the same key share a witness, which the check tests on each of them;
* as in `BackbiteCheck` (whose `Cert` holds the tables), the symmetries are checked to keep the
  edges, and a chain of backbites leads from the image of the root by each of them back to it.

`linked_of_keys`: these checks prove `BackbiteLinked G`. The argument is `BackbiteCheck`'s, by
induction on the depth read in the tree.

Ours (no source): the method; the move is Kazazi's (`MusicConjectures.Backbite`).
-/

@[expose] public section

namespace MusicConjectures.BackbiteKeys

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck List

/-- A binary search tree of keys, each with a witness. -/
inductive WTree where
  | leaf
  | node (l : WTree) (k w : ℕ) (r : WTree)

namespace WTree

/-- The witness of the key `x`, searched as in a binary search tree. -/
def get (x : ℕ) : WTree → Option ℕ
  | leaf => none
  | node l k w r =>
    bif Nat.blt x k then get x l else bif Nat.blt k x then get x r else some w

end WTree

/-- A keyed certificate: the tables of `BackbiteCheck.Cert` (only `adj`, `syms`, `inv`, `zero`,
the root as the first entry of `paths`, and `chains` are used) and the witnesses. -/
structure KCert (N : ℕ) where
  base : Cert N
  wit : WTree

variable {N : ℕ}

/-- The key of a list of vertices: its entries as the digits of a number in base `N`. -/
def key (l : List (Fin N)) : ℕ :=
  l.foldr (fun v acc => acc * N + v.val) 0

/-- Move a path by the symmetry sending its last vertex to `v₀` (from the table `zero`). -/
def norm (c : Cert N) (q : List (Fin N)) : List (Fin N) :=
  match q.getLast? with
  | none => q
  | some z => q.map (sym c (c.zero.getD z.val 0))

/-- The depth read in a witness. -/
def wDepth (w : ℕ) : ℕ := w / 64

/-- The check of one path: its witness, and the move to a path of smaller depth. -/
def okB (c : KCert N) (l : List (Fin N)) : Bool :=
  match c.wit.get (key l) with
  | none => false
  | some w =>
    if wDepth w = 0 then l == rootPath c.base
    else
      match stepB (adjOf c.base) l (w / 16 % 2 == 1) (w % 16) with
      | none => false
      | some q =>
        match c.wit.get (key (norm c.base (if w / 32 % 2 == 1 then q.reverse else q))) with
        | none => false
        | some w' => wDepth w' + 1 == wDepth w

/-- The paths grown at the head from `seed`, `k` vertices more. -/
def levFrom (adj : Fin N → List (Fin N)) (seed : List (Fin N)) : ℕ → List (List (Fin N))
  | 0 => [seed]
  | k + 1 => (levFrom adj seed k).flatMap (ext adj)

/-- The check of one chunk: every path grown from `seed` has a good witness. -/
def chunkOK (c : KCert N) (seed : List (Fin N)) (k : ℕ) : Bool :=
  (levFrom (adjOf c.base) seed k).all (okB c)

/-! ### The enumeration in chunks -/

theorem lev_eq_levFrom (adj : Fin N → List (Fin N)) (v₀ : Fin N) :
    ∀ k, lev adj v₀ k = levFrom adj [v₀] k
  | 0 => rfl
  | k + 1 => by rw [lev, levFrom, lev_eq_levFrom adj v₀ k]

theorem levFrom_add (adj : Fin N → List (Fin N)) (s : List (Fin N)) (a : ℕ) :
    ∀ b, levFrom adj s (a + b) = (levFrom adj s a).flatMap (levFrom adj · b)
  | 0 => by simp [levFrom]
  | b + 1 => by
    rw [← Nat.add_assoc, levFrom, levFrom_add adj s a b, flatMap_assoc]
    rfl

/-- **The seeds and their completions are the whole enumeration.** -/
theorem lev_eq_flatMap (adj : Fin N → List (Fin N)) (v₀ : Fin N) (a b : ℕ) :
    lev adj v₀ (a + b) = (lev adj v₀ a).flatMap (levFrom adj · b) := by
  rw [lev_eq_levFrom, lev_eq_levFrom, levFrom_add]

/-! ### The proof -/

section Proof

variable {G : SimpleGraph (Fin N)} {c : KCert N} {v₀ : Fin N}

/-- The checks on the tables: every symmetry passes `symOK`, and `zero` sends each vertex to
`v₀`. -/
def tablesOK (c : KCert N) (v₀ : Fin N) : Bool :=
  (List.range c.base.syms.length).all (symOK c.base) &&
  (List.finRange N).all (fun v => decide (c.base.zero.getD v.val 0 < c.base.syms.length) &&
    sym c.base (c.base.zero.getD v.val 0) v == v₀)

theorem tablesOK_sym (h : tablesOK c v₀ = true) {s : ℕ} (hs : s < c.base.syms.length) :
    symOK c.base s = true := by
  simp only [tablesOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1 s hs

theorem tablesOK_zero (h : tablesOK c v₀ = true) (v : Fin N) :
    c.base.zero.getD v.val 0 < c.base.syms.length ∧
      sym c.base (c.base.zero.getD v.val 0) v = v₀ := by
  simp only [tablesOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at h
  exact h.2 v

/-- A Hamiltonian path moved by the symmetry sending its last vertex to `v₀` is a Hamiltonian
path ending at `v₀`, linked back by the inverse symmetry and the chain of `symOK`. -/
theorem norm_props (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c.base x) (ht : tablesOK c v₀ = true)
    {q : List (Fin N)} (hq : IsHamPath G q) :
    IsHamPath G (norm c.base q) ∧ (norm c.base q).getLast? = some v₀ ∧
      (Linked G (norm c.base q) (rootPath c.base) → Linked G q (rootPath c.base)) := by
  have hne : q ≠ [] := ne_nil_of_mem (hq.2.1 v₀)
  have hz : q.getLast? = some (q.getLast hne) := getLast?_eq_some_getLast hne
  obtain ⟨hs, hsv⟩ := tablesOK_zero ht (q.getLast hne)
  have hS := tablesOK_sym ht hs
  have hT := tablesOK_sym ht (inv_lt hS)
  set s := c.base.zero.getD (q.getLast hne).val 0
  have hn : norm c.base q = q.map (sym c.base s) := by rw [norm, hz]
  have hinj : Function.Injective (sym c.base s) := fun x y h => by
    rw [← (sym_inv hS x).1, h, (sym_inv hS y).1]
  have hsurj : Function.Surjective (sym c.base s) := fun y => ⟨_, (sym_inv hS y).2⟩
  rw [hn]
  refine ⟨hq.map (sym_adj hadj hS) hinj hsurj, by rw [getLast?_map, hz, Option.map_some, hsv],
    fun h => ?_⟩
  have h2 := (h.map (sym_adj hadj hT)).trans (chain_of_symOK hadj hT)
  have hid : map (sym c.base (c.base.inv.getD s 0) ∘ sym c.base s) q = q := by
    conv_rhs => rw [← map_id q]
    exact map_congr_left fun x _ => (sym_inv hS x).1
  rwa [map_map, hid] at h2

/-- **Induction on the depth read in the tree.** -/
theorem linked_root_of_ok (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c.base x)
    (ht : tablesOK c v₀ = true)
    (hok : ∀ l, IsHamPath G l → l.getLast? = some v₀ → okB c l = true) :
    ∀ d l, IsHamPath G l → l.getLast? = some v₀ → ∀ w, c.wit.get (key l) = some w →
      wDepth w = d → Linked G l (rootPath c.base) := by
  intro d
  induction d with
  | zero =>
    intro l hl hlast w hw hd
    have h := hok l hl hlast
    simp only [okB, hw, hd, ↓reduceIte, beq_iff_eq] at h
    rw [h]; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro l hl hlast w hw hd
    have h := hok l hl hlast
    simp only [okB, hw, hd, Nat.add_one_ne_zero, ↓reduceIte] at h
    split at h
    · exact absurd h (by simp)
    · rename_i q hq
      have hlq := linked_of_stepB hadj hq
      have hqH := hlq.isHamPath hl
      set q' := if w / 32 % 2 == 1 then q.reverse else q with hq'
      have hqq' : Linked G q q' := by
        rw [hq']; split
        · exact Linked.reverse q
        · exact Relation.ReflTransGen.refl
      have hq'H := hqq'.isHamPath hqH
      obtain ⟨hpH, hpl, hback⟩ := norm_props hadj ht hq'H
      split at h
      · exact absurd h (by simp)
      · rename_i w' hw'
        simp only [beq_iff_eq, Nat.add_right_cancel_iff] at h
        exact hlq.trans (hqq'.trans (hback (ih _ hpH hpl w' hw' h)))

/-- **The keyed checks prove that backbites link all Hamiltonian paths.** The seeds are the
enumeration of `k₁ + 1` vertices; each chunk is checked separately. -/
theorem linked_of_keys (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c.base x) (ht : tablesOK c v₀ = true)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ = N - 1) {seeds : List (List (Fin N))}
    (hseeds : lev (adjOf c.base) v₀ k₁ = seeds)
    (hchunks : ∀ i, i < seeds.length → chunkOK c (seeds.getD i []) k₂ = true) :
    BackbiteLinked G := by
  have hok : ∀ l, IsHamPath G l → l.getLast? = some v₀ → okB c l = true := by
    intro l hl hlast
    have hmem := mem_lev hadj v₀ (N - 1) l (by rw [IsHamPath.length_eq hl]; have := v₀.pos; omega)
      hl.1 hl.2.2 hlast
    rw [← hk, lev_eq_flatMap, hseeds, mem_flatMap] at hmem
    obtain ⟨s, hs, hls⟩ := hmem
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hs
    have := hchunks i hi
    rw [getD_eq_getElem _ _ hi] at this
    simp only [chunkOK, List.all_eq_true] at this
    exact this l hls
  have key' : ∀ l, IsHamPath G l → Linked G l (rootPath c.base) := by
    intro l hl
    obtain ⟨hpH, hpl, hback⟩ := norm_props hadj ht hl
    apply hback
    have h := hok _ hpH hpl
    unfold okB at h
    split at h
    · exact absurd h (by simp)
    · rename_i w hw
      exact linked_root_of_ok hadj ht hok _ _ hpH hpl w hw rfl
  intro l l' hl hl'
  exact (key' l hl).trans ((key' l' hl').symm hl')

end Proof

end MusicConjectures.BackbiteKeys
