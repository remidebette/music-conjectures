module

public import MusicConjectures.Paths.Backbite
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Fin.Basic

/-!
# Checking by the kernel that backbites link all Hamiltonian paths of a finite graph

`linked_of_cert`: for a graph `G` on `Fin N`, a certificate (`Cert`, printed by
`scripts/backbite_cert.py`) whose checks the kernel runs (`decide +kernel`, no `native_decide`)
proves `BackbiteLinked G`. Nothing in the certificate is trusted; it only spares the kernel the
search. The argument:

1. **Every Hamiltonian path ending at `v₀` is listed.** `lev adj v₀ k` grows paths at their head
   from `[v₀]` through the neighbours `adj`; `mem_lev` proves that it lists every path of `k + 1`
   distinct vertices with consecutive ones joined and ending at `v₀`. The kernel checks that
   `lev adj v₀ (N - 1)` is the certificate's list `paths`.
2. **Symmetries.** The certificate gives tables of maps of the vertices; the kernel checks that
   each keeps the edges and has an inverse in the list, and that each vertex is sent to `v₀` by one
   of them. A symmetry keeps Hamiltonian paths and moves (`Backbite.Linked.map`), so every
   Hamiltonian path is the image by a symmetry of a listed one.
3. **A tree of moves.** Each listed path but the root has a backbite (possibly at its other end)
   to the image by a symmetry of a listed path of smaller depth, or to its reverse; and for each
   symmetry a chain of backbites leads from the image of the root back to the root. By induction
   on the depth every listed path is linked to the root, hence every path, hence any two
   (`Backbite.Linked.symm`).

The checks read the neighbours from `adj` only; `hadj` says that `adj` lists the neighbours in `G`.

Ours (no source): the method; the move is Kazazi's (`MusicConjectures.Backbite`).
-/

@[expose] public section

namespace MusicConjectures.BackbiteCheck

open MusicConjectures.Backbite List

/-- One entry of the tree: a backbite (`rev`: first read the path backwards; `j`: the position
joined to the first vertex) to the image by the symmetry `s` of the path `par`, at `depth`. -/
structure Step where
  rev : Bool
  j : ℕ
  s : ℕ
  par : ℕ
  depth : ℕ

instance : Inhabited Step := ⟨⟨false, 0, 0, 0, 0⟩⟩

/-- A certificate for a graph on `Fin N`. -/
structure Cert (N : ℕ) where
  adj : List (List (Fin N))
  syms : List (List (Fin N))
  inv : List ℕ
  zero : List ℕ
  paths : List (List (Fin N))
  root : ℕ
  steps : List Step
  chains : List (List (Bool × ℕ))

variable {N : ℕ}

/-! ### The enumerator -/

/-- The paths one vertex longer: a neighbour of the head not yet used, put at the head. -/
def ext (adj : Fin N → List (Fin N)) : List (Fin N) → List (List (Fin N))
  | [] => []
  | a :: t => ((adj a).filter fun w => !((a :: t).elem w)).map (· :: a :: t)

/-- The paths of `k + 1` vertices ending at `v₀`, grown at the head. -/
def lev (adj : Fin N → List (Fin N)) (v₀ : Fin N) : ℕ → List (List (Fin N))
  | 0 => [[v₀]]
  | k + 1 => (lev adj v₀ k).flatMap (ext adj)

variable {G : SimpleGraph (Fin N)} {adj : Fin N → List (Fin N)}

/-- **The enumerator lists every path ending at `v₀`.** -/
theorem mem_lev (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) (v₀ : Fin N) :
    ∀ (k : ℕ) (l : List (Fin N)), l.length = k + 1 → l.Nodup → l.IsChain G.Adj →
      l.getLast? = some v₀ → l ∈ lev adj v₀ k
  | 0, l, hlen, _, _, hlast => by
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hlen
    simp only [getLast?_singleton, Option.some.injEq] at hlast
    simp [lev, hlast]
  | k + 1, l, hlen, hnd, hch, hlast => by
    match l, hlen, hnd, hch, hlast with
    | a :: b :: t, hlen, hnd, hch, hlast =>
      rw [isChain_cons_cons] at hch
      have hrest : b :: t ∈ lev adj v₀ k :=
        mem_lev hadj v₀ k (b :: t) (by simpa using hlen) (nodup_cons.mp hnd).2 hch.2
          (by rwa [getLast?_cons_cons] at hlast)
      simp only [lev, mem_flatMap]
      refine ⟨b :: t, hrest, ?_⟩
      simp only [ext, mem_map, mem_filter, cons.injEq, and_true]
      refine ⟨a, ⟨(hadj b a).mp hch.1.symm, ?_⟩, rfl⟩
      simpa [elem_eq_mem] using (nodup_cons.mp hnd).1

/-! ### Moves computed -/

/-- A backbite at the first vertex, at position `j`, if allowed. -/
def bite (adj : Fin N → List (Fin N)) : List (Fin N) → ℕ → Option (List (Fin N))
  | [], _ => none
  | a :: t, j =>
    if 2 ≤ j ∧ j < (a :: t).length ∧ ((adj a).elem ((a :: t).getD j a)) then
      some (((a :: t).take j).reverse ++ (a :: t).drop j)
    else none

/-- A backbite at the first vertex (`r = false`) or at the last (`r = true`). -/
def stepB (adj : Fin N → List (Fin N)) (l : List (Fin N)) (r : Bool) (j : ℕ) :
    Option (List (Fin N)) :=
  bite adj (if r then l.reverse else l) j

/-- A chain of moves from `l` to `target` (or to its reverse). -/
def chainB (adj : Fin N → List (Fin N)) : List (Fin N) → List (Bool × ℕ) → List (Fin N) → Bool
  | l, [], target => l == target || l.reverse == target
  | l, (r, j) :: ms, target =>
    match stepB adj l r j with
    | none => false
    | some l' => chainB adj l' ms target

theorem backbiteAt_of_bite (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) {l l' : List (Fin N)} {j : ℕ}
    (h : bite adj l j = some l') : BackbiteAt G l l' := by
  match l, h with
  | a :: t, h =>
    simp only [bite] at h
    split_ifs at h with hc
    obtain ⟨hj2, hjl, hadjj⟩ := hc
    refine ⟨j, hj2, hjl, ?_, (Option.some.inj h).symm⟩
    rw [hadj]
    simpa [elem_eq_mem, getD_eq_getElem?_getD, getElem?_eq_getElem hjl] using hadjj

theorem linked_of_stepB (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) {l l' : List (Fin N)} {r : Bool}
    {j : ℕ} (h : stepB adj l r j = some l') : Linked G l l' := by
  cases r with
  | false => exact Relation.ReflTransGen.single (Or.inl (backbiteAt_of_bite hadj h))
  | true =>
    exact (Linked.reverse l).trans
      (Relation.ReflTransGen.single (Or.inl (backbiteAt_of_bite hadj (by simpa [stepB] using h))))

theorem linked_of_chainB (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) :
    ∀ (l : List (Fin N)) (ms : List (Bool × ℕ)) (target : List (Fin N)),
      chainB adj l ms target = true → Linked G l target
  | l, [], target, h => by
    simp only [chainB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Linked.reverse l
  | l, (r, j) :: ms, target, h => by
    simp only [chainB] at h
    split at h
    · exact absurd h (by simp)
    · exact (linked_of_stepB hadj ‹_›).trans (linked_of_chainB hadj _ ms target h)

/-! ### The checks -/

/-- The neighbours from the certificate's table. -/
def adjOf (c : Cert N) (v : Fin N) : List (Fin N) := c.adj.getD v.val []

/-- The symmetry `s`, from its table. -/
def sym (c : Cert N) (s : ℕ) (v : Fin N) : Fin N := (c.syms.getD s []).getD v.val v

/-- The root path. -/
def rootPath (c : Cert N) : List (Fin N) := c.paths.getD c.root []

/-- The checks on symmetry `s`: it keeps the edges, it has an inverse, and a chain leads from the
image of the root back to the root. -/
def symOK (c : Cert N) (s : ℕ) : Bool :=
  let t := c.inv.getD s 0
  decide (t < c.syms.length) &&
  (List.finRange N).all (fun x => sym c t (sym c s x) == x && sym c s (sym c t x) == x) &&
  (List.finRange N).all (fun x => (adjOf c x).all fun y => (adjOf c (sym c s x)).elem (sym c s y)) &&
  chainB (adjOf c) ((rootPath c).map (sym c s)) (c.chains.getD s []) (rootPath c)

/-- The move of a tree entry `e` from the path `p`: a backbite to the image of the parent `u`
by the symmetry, or to its reverse. -/
def moveOK (c : Cert N) (e : Step) (p : List (Fin N)) : Bool :=
  match stepB (adjOf c) p e.rev e.j with
  | none => false
  | some q =>
    q == (c.paths.getD e.par []).map (sym c e.s) ||
      q.reverse == (c.paths.getD e.par []).map (sym c e.s)

/-- The check on the listed path `i`. -/
def stepOK (c : Cert N) (i : ℕ) : Bool :=
  if (c.steps.getD i default).depth = 0 then i == c.root
  else
    decide ((c.steps.getD i default).s < c.syms.length) &&
    decide ((c.steps.getD i default).par < c.paths.length) &&
    (c.steps.getD (c.steps.getD i default).par default).depth + 1 ==
      (c.steps.getD i default).depth &&
    moveOK c (c.steps.getD i default) (c.paths.getD i [])

/-- All the checks but the enumeration. -/
def check (c : Cert N) (v₀ : Fin N) : Bool :=
  (List.range c.syms.length).all (symOK c) &&
  (List.finRange N).all (fun v => decide (c.zero.getD v.val 0 < c.syms.length) &&
    sym c (c.zero.getD v.val 0) v == v₀) &&
  decide (c.steps.length = c.paths.length) &&
  (List.range c.paths.length).all (stepOK c)

/-! ### The proof -/

section Proof

variable {c : Cert N} {v₀ : Fin N} {s : ℕ}

theorem sym_adj (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) {s : ℕ} (h : symOK c s = true)
    (x y : Fin N) (hxy : G.Adj x y) : G.Adj (sym c s x) (sym c s y) := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    List.elem_eq_mem, decide_eq_true_eq] at h
  exact (hadj _ _).mpr (h.1.2 x y ((hadj x y).mp hxy))

theorem sym_inv (h : symOK c s = true) (x : Fin N) :
    sym c (c.inv.getD s 0) (sym c s x) = x ∧ sym c s (sym c (c.inv.getD s 0) x) = x := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact h.1.1.2 x

theorem inv_lt (h : symOK c s = true) : c.inv.getD s 0 < c.syms.length := by
  simp only [symOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem chain_of_symOK (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) (h : symOK c s = true) :
    Linked G ((rootPath c).map (sym c s)) (rootPath c) := by
  simp only [symOK, Bool.and_eq_true] at h
  exact linked_of_chainB hadj _ _ _ h.2

theorem linked_of_moveOK (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) {e : Step}
    {p : List (Fin N)} (h : moveOK c e p = true) :
    Linked G p ((c.paths.getD e.par []).map (sym c e.s)) := by
  unfold moveOK at h
  split at h
  · exact absurd h (by simp)
  · rename_i q hq
    refine (linked_of_stepB hadj hq).trans ?_
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h]; exact Relation.ReflTransGen.refl
    · rw [← h]; exact Linked.reverse q

theorem linked_root_of_check (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x)
    (hc : check c v₀ = true) :
    ∀ d i, i < c.paths.length → (c.steps.getD i default).depth = d →
      Linked G (c.paths.getD i []) (rootPath c) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hsym, -⟩, -⟩, hst⟩ := hc
  intro d
  induction d with
  | zero =>
    intro i hi hd
    have := hst i hi
    simp only [stepOK, hd, ite_true, beq_iff_eq] at this
    rw [this]
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro i hi hd
    have := hst i hi
    simp only [stepOK, hd, Nat.add_one_ne_zero, ite_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Nat.add_right_cancel_iff] at this
    obtain ⟨⟨⟨hs, hpar⟩, hpd⟩, hm⟩ := this
    have hs' := hsym _ hs
    exact (linked_of_moveOK hadj hm).trans
      (((ih _ hpar hpd).map (sym_adj hadj hs')).trans (chain_of_symOK hadj hs'))

/-- **The certificate proves that backbites link all Hamiltonian paths.** -/
theorem linked_of_cert (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x)
    (hlev : lev (adjOf c) v₀ (N - 1) = c.paths) (hc : check c v₀ = true) :
    BackbiteLinked G := by
  have hc' := hc
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange,
    true_implies, decide_eq_true_eq, beq_iff_eq] at hc'
  obtain ⟨⟨⟨hsym, hzero⟩, -⟩, -⟩ := hc'
  have key : ∀ l, IsHamPath G l → Linked G l (rootPath c) := by
    intro l hl
    have hne : l ≠ [] := ne_nil_of_mem (hl.2.1 v₀)
    obtain ⟨hs, hsv⟩ := hzero (l.getLast hne)
    have hS := hsym _ hs
    have hT := hsym _ (inv_lt hS)
    have hinj : Function.Injective (sym c (c.zero.getD (l.getLast hne).val 0)) := fun x y h => by
      rw [← (sym_inv hS x).1, h, (sym_inv hS y).1]
    have hsurj : Function.Surjective (sym c (c.zero.getD (l.getLast hne).val 0)) :=
      fun y => ⟨_, (sym_inv hS y).2⟩
    have hl1 := hl.map (sym_adj hadj hS) hinj hsurj
    have hlenN : (l.map (sym c (c.zero.getD (l.getLast hne).val 0))).length = N := by
      rw [← toFinset_card_of_nodup hl1.1]
      have : (l.map (sym c (c.zero.getD (l.getLast hne).val 0))).toFinset = Finset.univ :=
        Finset.eq_univ_of_forall fun x => mem_toFinset.mpr (hl1.2.1 x)
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hmem := mem_lev hadj v₀ (N - 1) _ (by have := v₀.pos; omega) hl1.1 hl1.2.2
      (by rw [getLast?_map, getLast?_eq_some_getLast hne, Option.map_some, hsv])
    rw [hlev] at hmem
    obtain ⟨i, hi, hpi⟩ := mem_iff_getElem.mp hmem
    have h1 := linked_root_of_check hadj hc _ i hi rfl
    rw [getD_eq_getElem _ _ hi, hpi] at h1
    have h2 := (h1.map (sym_adj hadj hT)).trans (chain_of_symOK hadj hT)
    have hid : map (sym c (c.inv.getD (c.zero.getD (l.getLast hne).val 0) 0) ∘
        sym c (c.zero.getD (l.getLast hne).val 0)) l = l := by
      conv_rhs => rw [← map_id l]
      exact map_congr_left fun x _ => (sym_inv hS x).1
    rwa [map_map, hid] at h2
  intro l l' hl hl'
  exact (key l hl).trans ((key l' hl').symm hl')

end Proof

/-! ### Counting -/

section Count

variable {c : Cert N} {v₀ : Fin N}

/-- What the enumerator lists are paths ending at `v₀`. -/
theorem mem_lev_sound (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) (v₀ : Fin N) :
    ∀ (k : ℕ) (l : List (Fin N)), l ∈ lev adj v₀ k →
      l.length = k + 1 ∧ l.Nodup ∧ l.IsChain G.Adj ∧ l.getLast? = some v₀
  | 0, l, h => by
    simp only [lev, mem_singleton] at h
    subst h
    simp
  | k + 1, l, h => by
    simp only [lev, mem_flatMap] at h
    obtain ⟨p, hp, hl⟩ := h
    obtain ⟨hlen, hnd, hch, hlast⟩ := mem_lev_sound hadj v₀ k p hp
    match p, hl, hlen, hnd, hch, hlast with
    | a :: t, hl, hlen, hnd, hch, hlast =>
      simp only [ext, mem_map, mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        elem_eq_mem, decide_eq_false_iff_not] at hl
      obtain ⟨w, ⟨hw, hwn⟩, rfl⟩ := hl
      refine ⟨by simp [hlen], nodup_cons.mpr ⟨hwn, hnd⟩,
        isChain_cons_cons.mpr ⟨((hadj a w).mpr hw).symm, hch⟩, ?_⟩
      rw [getLast?_cons_cons]
      exact hlast

theorem IsHamPath.length_eq {l : List (Fin N)} (hl : IsHamPath G l) : l.length = N := by
  rw [← toFinset_card_of_nodup hl.1]
  have : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x => mem_toFinset.mpr (hl.2.1 x)
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- **The listed paths are exactly the Hamiltonian paths ending at `v₀`.** -/
theorem mem_paths_iff (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x)
    (hlev : lev (adjOf c) v₀ (N - 1) = c.paths) (l : List (Fin N)) :
    l ∈ c.paths ↔ IsHamPath G l ∧ l.getLast? = some v₀ := by
  rw [← hlev]
  constructor
  · intro h
    obtain ⟨hlen, hnd, hch, hlast⟩ := mem_lev_sound hadj v₀ _ l h
    refine ⟨⟨hnd, fun v => ?_, hch⟩, hlast⟩
    have hc : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]; have := v₀.pos; omega)
    exact mem_toFinset.mp (hc ▸ Finset.mem_univ v)
  · rintro ⟨hl, hlast⟩
    exact mem_lev hadj v₀ _ l (by rw [IsHamPath.length_eq hl]; have := v₀.pos; omega) hl.1 hl.2.2 hlast

/-- The Hamiltonian paths ending at `v`, with the property `P`. -/
abbrev Fibre (G : SimpleGraph (Fin N)) (P : List (Fin N) → Prop) (v : Fin N) :=
  {l : List (Fin N) // (IsHamPath G l ∧ P l) ∧ l.getLast? = some v}

/-- Moving the paths ending at `v` to those ending at `v₀` by a symmetry. -/
def fibreEquiv (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) (hc : check c v₀ = true)
    (P : List (Fin N) → Prop)
    (hP : ∀ s, s < c.syms.length → ∀ l, P (l.map (sym c s)) ↔ P l) (v : Fin N) :
    Fibre G P v ≃ Fibre G P v₀ := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange,
    true_implies, decide_eq_true_eq, beq_iff_eq] at hc
  have hS := hc.1.1.1 _ (hc.1.1.2 v).1
  have hsv := (hc.1.1.2 v).2
  have hT := hc.1.1.1 _ (inv_lt hS)
  have bij : ∀ {s}, symOK c s = true → Function.Injective (sym c s) ∧
      Function.Surjective (sym c s) := fun {s} h =>
    ⟨fun x y hxy => by rw [← (sym_inv h x).1, hxy, (sym_inv h y).1],
      fun y => ⟨_, (sym_inv h y).2⟩⟩
  have hid : ∀ l : List (Fin N), (l.map (sym c (c.zero.getD v.val 0))).map
      (sym c (c.inv.getD (c.zero.getD v.val 0) 0)) = l := fun l => by
    rw [map_map]; conv_rhs => rw [← map_id l]
    exact map_congr_left fun x _ => (sym_inv hS x).1
  have hid' : ∀ l : List (Fin N), (l.map (sym c (c.inv.getD (c.zero.getD v.val 0) 0))).map
      (sym c (c.zero.getD v.val 0)) = l := fun l => by
    rw [map_map]; conv_rhs => rw [← map_id l]
    exact map_congr_left fun x _ => (sym_inv hS x).2
  exact
  { toFun := fun x => ⟨x.1.map (sym c (c.zero.getD v.val 0)),
      ⟨x.2.1.1.map (sym_adj hadj hS) (bij hS).1 (bij hS).2,
        (hP _ (hc.1.1.2 v).1 _).mpr x.2.1.2⟩,
      by rw [getLast?_map, x.2.2, Option.map_some, hsv]⟩
    invFun := fun y => ⟨y.1.map (sym c (c.inv.getD (c.zero.getD v.val 0) 0)),
      ⟨y.2.1.1.map (sym_adj hadj hT) (bij hT).1 (bij hT).2,
        (hP _ (inv_lt hS) _).mpr y.2.1.2⟩,
      by rw [getLast?_map, y.2.2, Option.map_some, ← hsv, (sym_inv hS v).1]⟩
    left_inv := fun x => Subtype.ext (hid x.1)
    right_inv := fun y => Subtype.ext (hid' y.1) }

/-- **The count of Hamiltonian paths with a property kept by the symmetries**: `N` times the
number of listed ones that have it (a path read each way is counted twice). -/
theorem card_hamPaths (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x)
    (hlev : lev (adjOf c) v₀ (N - 1) = c.paths) (hc : check c v₀ = true) (hnd : c.paths.Nodup)
    (P : List (Fin N) → Prop) [DecidablePred P]
    (hP : ∀ s, s < c.syms.length → ∀ l, P (l.map (sym c s)) ↔ P l) :
    Nat.card {l : List (Fin N) // IsHamPath G l ∧ P l} = N * (c.paths.filter P).length := by
  have e1 : {l : List (Fin N) // IsHamPath G l ∧ P l} ≃ Σ v : Fin N, Fibre G P v :=
    { toFun := fun x => ⟨x.1.getLast (ne_nil_of_mem (x.2.1.2.1 v₀)),
        x.1, x.2, getLast?_eq_some_getLast _⟩
      invFun := fun y => ⟨y.2.1, y.2.2.1⟩
      left_inv := fun x => rfl
      right_inv := fun y => by
        refine Sigma.subtype_ext ?_ rfl
        have := y.2.2.2
        rw [getLast?_eq_some_getLast (ne_nil_of_mem (y.2.2.1.1.2.1 v₀))] at this
        exact Option.some.inj this }
  have e2 : Fibre G P v₀ ≃ {l // l ∈ (c.paths.filter P).toFinset} :=
    Equiv.subtypeEquivRight fun l => by
      rw [mem_toFinset, mem_filter, mem_paths_iff hadj hlev, decide_eq_true_iff]; tauto
  have hfin : ∀ v, Nat.card (Fibre G P v) = (c.paths.filter P).length := fun v => by
    rw [Nat.card_congr ((fibreEquiv hadj hc P hP v).trans e2), Nat.card_eq_fintype_card,
      Fintype.card_coe, toFinset_card_of_nodup (hnd.filter _)]
  have : ∀ v, Finite (Fibre G P v) := fun v =>
    Finite.of_equiv _ ((fibreEquiv hadj hc P hP v).trans e2).symm
  rw [Nat.card_congr e1, Nat.card_sigma]
  simp [hfin]

/-- Whether the two ends of a path are joined, from the table. -/
def closedB (c : Cert N) (l : List (Fin N)) : Bool :=
  match l.head?, l.getLast? with
  | some a, some b => (adjOf c a).elem b
  | _, _ => false

theorem closedB_iff (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) (l : List (Fin N)) :
    closedB c l = true ↔ EndsJoined G l := by
  unfold closedB EndsJoined
  split
  · rename_i a b ha hb
    simp only [elem_eq_mem, decide_eq_true_eq, ← hadj]
    constructor
    · exact fun h => ⟨a, b, ha, hb, h⟩
    · rintro ⟨a', b', ha', hb', h⟩
      rw [ha, Option.some.injEq] at ha'
      rw [hb, Option.some.injEq] at hb'
      rwa [ha', hb']
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro a b ha hb _
    exact hn a b ha hb

theorem closedB_map (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x) (hc : check c v₀ = true)
    (s : ℕ) (hs : s < c.syms.length) (l : List (Fin N)) :
    closedB c (l.map (sym c s)) = true ↔ closedB c l = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have hS := hc.1.1.1 s hs
  have hT := hc.1.1.1 _ (inv_lt hS)
  rw [closedB_iff hadj, closedB_iff hadj]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [head?_map, Option.map_eq_some_iff] at ha
    rw [getLast?_map, Option.map_eq_some_iff] at hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    refine ⟨a', b', ha', hb', ?_⟩
    have := sym_adj hadj hT _ _ hab
    rwa [(sym_inv hS a').1, (sym_inv hS b').1] at this
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨sym c s a, sym c s b, by rw [head?_map, ha, Option.map_some],
      by rw [getLast?_map, hb, Option.map_some], sym_adj hadj hS _ _ hab⟩

end Count

end MusicConjectures.BackbiteCheck
