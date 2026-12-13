module

public import MusicConjectures.Paths.BackbiteCheck

/-!
# Counting Hamiltonian cycles from the certificates of backbites

A **Hamiltonian cycle** of a graph is counted here as its set of edges (`hamCycles`): the edges
`cycleEdges l` of a Hamiltonian path `l` of at least three vertices whose two ends are joined,
the closing edge included. A cycle of `n` vertices is the closing of `2n` such lists (which edge
is left out, which way it is read); counting edge sets counts each cycle once, whatever its start
and direction.

`card_hamCycles`: on a graph on `Fin N` with a certificate of `MusicConjectures.BackbiteCheck`
(the list `c.paths` of the Hamiltonian paths ending at `v₀`, checked by the kernel to be
complete), the number of Hamiltonian cycles is the number of distinct keys `cycKey` among the
listed paths whose ends are joined. A cycle passes through `v₀`; rotating the list of a cycle
(`cycleEdges_rotate`, `IsHamPath.rotate`) makes it end at `v₀` without changing its edges, so
every cycle is the closing of a listed path. The key is the sorted list of the codes of the
edges (`code`; sorted by insertion, which the kernel reduces, where `mergeSort` is stuck on its
well-founded recursion), which the kernel computes quickly and which determines the edge set
(`cycKey_eq_iff`). `card_hamCycles_iso`: isomorphic graphs have as many Hamiltonian cycles.

**Mathlib's Hamiltonian cycles** (`mem_hamCycles_iff`, `hamCycles_eq`): `hamCycles G` is exactly
the set of edge sets of the closed walks `p` with `p.IsHamiltonianCycle` (Mathlib's
`SimpleGraph.Walk.IsHamiltonianCycle`): a Hamiltonian path with joined ends, closed by its last
edge, is such a walk (`Walk.concat`), and a Hamiltonian cycle without its last edge
(`Walk.dropLast`) is such a path. So the counts below are counts of Mathlib's Hamiltonian cycles,
each taken once whatever its start and direction.

The counts themselves (62 for the triads, 126 for the notes by thirds) are in
`MusicConjectures.BackbiteCycles`.

Ours (no source): the definitions and the method.
-/

@[expose] public section

namespace MusicConjectures.HamCycles

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck List

variable {V W : Type*}

/-- The edges of the cycle closing the list `l`: each vertex with the next, the last with the
first. -/
def cycleEdges (l : List V) : List (Sym2 V) :=
  (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)

/-- **The Hamiltonian cycles of `G`**, each as its set of edges: those of a Hamiltonian path of at
least three vertices whose ends are joined, with the closing edge. -/
def hamCycles [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {s | ∃ l, IsHamPath G l ∧ EndsJoined G l ∧ 3 ≤ l.length ∧ (cycleEdges l).toFinset = s}

/-! ### Rotating a cycle -/

theorem cycleEdges_rotate_one_perm (l : List V) :
    cycleEdges (l.rotate 1) ~ cycleEdges l := by
  match l with
  | [] => simp [cycleEdges]
  | [a] => simp [cycleEdges]
  | a :: b :: t =>
    have h1 : (a :: b :: t).rotate 1 = (b :: t) ++ [a] := by simp
    have h2 : ((b :: t) ++ [a]).rotate 1 = (t ++ [a]) ++ [b] := by simp
    have hz : cycleEdges ((b :: t) ++ [a]) =
        ((b :: t).zip (t ++ [a])).map (fun p => s(p.1, p.2)) ++ [s(a, b)] := by
      rw [cycleEdges, h2, zip_append (by simp), map_append]
      simp
    have hz' : cycleEdges (a :: b :: t) =
        s(a, b) :: ((b :: t).zip (t ++ [a])).map (fun p => s(p.1, p.2)) := by
      rw [cycleEdges, h1]
      simp
    rw [h1, hz, hz']
    exact perm_append_singleton _ _

theorem cycleEdges_rotate_perm (l : List V) : ∀ k, cycleEdges (l.rotate k) ~ cycleEdges l
  | 0 => by simp
  | k + 1 => by
    rw [← rotate_rotate]
    exact (cycleEdges_rotate_one_perm _).trans (cycleEdges_rotate_perm l k)

/-- Rotating the list of a cycle keeps its edges. -/
theorem cycleEdges_rotate [DecidableEq V] (l : List V) (k : ℕ) :
    (cycleEdges (l.rotate k)).toFinset = (cycleEdges l).toFinset :=
  toFinset_eq_of_perm _ _ (cycleEdges_rotate_perm l k)

variable {G : SimpleGraph V}

theorem _root_.MusicConjectures.Backbite.IsHamPath.rotate_one {l : List V}
    (hl : IsHamPath G l) (hj : EndsJoined G l) (h2 : 2 ≤ l.length) :
    IsHamPath G (l.rotate 1) ∧ EndsJoined G (l.rotate 1) := by
  match l, hl, hj, h2 with
  | a :: b :: t, hl, hj, _ =>
    obtain ⟨x, y, hx, hy, hxy⟩ := hj
    simp only [head?_cons, Option.some.injEq] at hx
    subst hx
    have hy' : (b :: t).getLast? = some y := by rw [← hy, getLast?_cons_cons]
    have hr : (a :: b :: t).rotate 1 = (b :: t) ++ [a] := by simp
    have hch := isChain_cons_cons.mp hl.2.2
    rw [hr]
    have hnd := (nodup_rotate (n := 1)).mpr hl.1
    rw [hr] at hnd
    refine ⟨⟨hnd, fun v => ?_, ?_⟩, ⟨b, a, by simp, by rw [getLast?_append]; simp,
      hch.1.symm⟩⟩
    · have := (mem_rotate (n := 1)).mpr (hl.2.1 v); rwa [hr] at this
    · refine hch.2.append (isChain_singleton a) fun u hu w hw => ?_
      rw [hy', Option.mem_some_iff] at hu
      simp only [head?_cons, Option.mem_some_iff] at hw
      rw [← hu, ← hw]
      exact hxy.symm

/-- Rotating a Hamiltonian path whose ends are joined gives another one. -/
theorem _root_.MusicConjectures.Backbite.IsHamPath.rotate {l : List V} (hl : IsHamPath G l)
    (hj : EndsJoined G l) (h2 : 2 ≤ l.length) (k : ℕ) :
    IsHamPath G (l.rotate k) ∧ EndsJoined G (l.rotate k) := by
  induction k with
  | zero => simpa using ⟨hl, hj⟩
  | succ k ih =>
    rw [← rotate_rotate]
    exact ih.1.rotate_one ih.2 (by simpa using h2)

/-- A rotation of a list ends at any of its vertices. -/
theorem exists_rotate_getLast {l : List V} {v : V} (hv : v ∈ l) :
    ∃ k, (l.rotate k).getLast? = some v := by
  obtain ⟨i, hi, hiv⟩ := getElem_of_mem hv
  subst hiv
  refine ⟨i + 1, ?_⟩
  have hlen : (l.rotate (i + 1)).length = l.length := length_rotate l (i + 1)
  rw [getLast?_eq_getElem?, hlen, getElem?_eq_getElem (by rw [hlen]; omega), getElem_rotate]
  congr 2
  rw [show l.length - 1 + (i + 1) = i + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi]

/-! ### Isomorphisms -/

theorem cycleEdges_map (f : V → W) (l : List V) :
    cycleEdges (l.map f) = (cycleEdges l).map (Sym2.map f) := by
  simp [cycleEdges, ← map_rotate, zip_map]

theorem mem_hamCycles_map [DecidableEq V] [DecidableEq W] {H : SimpleGraph W} (φ : G ≃g H)
    {s : Finset (Sym2 V)}
    (hs : s ∈ hamCycles G) :
    s.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ ∈ hamCycles H := by
  obtain ⟨l, hl, hj, h3, rfl⟩ := hs
  have hφ : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y) := fun x y h => φ.map_adj_iff.mpr h
  refine ⟨l.map φ, hl.map hφ φ.injective φ.surjective, ?_, by simpa using h3, ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hj
    exact ⟨φ a, φ b, by simp [head?_map, ha], by simp [getLast?_map, hb], hφ _ _ hab⟩
  · rw [cycleEdges_map]
    ext e
    simp

/-- **Isomorphic graphs have as many Hamiltonian cycles.** -/
theorem card_hamCycles_iso [DecidableEq V] [DecidableEq W] {H : SimpleGraph W} (φ : G ≃g H) :
    Nat.card (hamCycles G) = Nat.card (hamCycles H) := by
  let f : Finset (Sym2 V) → Finset (Sym2 W) := fun s =>
    s.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hinj : Function.Injective f := Finset.map_injective _
  have himg : f '' hamCycles G = hamCycles H := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mem_hamCycles_map φ hs
    · intro ht
      refine ⟨_, mem_hamCycles_map φ.symm ht, ?_⟩
      ext e
      simp only [f, Finset.map_map, Finset.mem_map, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk, Sym2.map_map]
      constructor
      · rintro ⟨e', he', rfl⟩
        simpa [Function.comp_def] using he'
      · intro he
        exact ⟨e, he, by simp⟩
  rw [← himg, Nat.card_image_of_injective hinj]

/-! ### Keys the kernel can compare -/

variable {N : ℕ}

/-- The code of the edge `{a, b}` of a graph on `Fin N`. -/
def code (a b : Fin N) : ℕ :=
  min a.val b.val * N + max a.val b.val

/-- The code of an edge. -/
def codeE : Sym2 (Fin N) → ℕ :=
  Sym2.lift ⟨code, fun a b => by unfold code; rw [min_comm, max_comm]⟩

theorem codeE_injective : Function.Injective (codeE (N := N)) := by
  intro s t
  induction s using Sym2.ind with | _ a b => ?_
  induction t using Sym2.ind with | _ c d => ?_
  intro h
  unfold codeE code at h
  rw [Sym2.lift_mk, Sym2.lift_mk] at h
  have hN : ∀ x y : Fin N, max x.val y.val < N := fun x y => max_lt x.2 y.2
  have hd := congrArg (· / N) h
  have hm := congrArg (· % N) h
  simp only at hd hm
  have hNpos : 0 < N := a.pos
  rw [add_comm (min _ _ * N), add_comm (min (c : ℕ) d * N), Nat.add_mul_div_right _ _ hNpos,
    Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (hN a b), Nat.div_eq_of_lt (hN c d)] at hd
  rw [add_comm (min _ _ * N), add_comm (min (c : ℕ) d * N), Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hN a b), Nat.mod_eq_of_lt (hN c d)] at hm
  rw [Sym2.eq_iff]
  rcases le_total a.val b.val with h1 | h1 <;> rcases le_total c.val d.val with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at hd hm <;>
    simp only [Fin.ext_iff] <;> omega

/-- The key of the cycle closing `l`: the sorted codes of its edges. -/
def cycKey (l : List (Fin N)) : List ℕ :=
  (((l.zip (l.rotate 1)).map fun p => code p.1 p.2).dedup).insertionSort (· ≤ ·)

theorem mem_cycKey (l : List (Fin N)) (x : ℕ) :
    x ∈ cycKey l ↔ ∃ e ∈ (cycleEdges l).toFinset, codeE e = x := by
  simp only [cycKey, mem_insertionSort, mem_dedup, mem_map, mem_toFinset, cycleEdges]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨e, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem sorted_cycKey (l : List (Fin N)) : (cycKey l).Pairwise (· ≤ ·) :=
  pairwise_insertionSort _ _

theorem nodup_cycKey (l : List (Fin N)) : (cycKey l).Nodup :=
  (perm_insertionSort _ _).nodup_iff.mpr (nodup_dedup _)

/-- **The key determines the edges.** -/
theorem cycKey_eq_iff (l l' : List (Fin N)) :
    cycKey l = cycKey l' ↔ (cycleEdges l).toFinset = (cycleEdges l').toFinset := by
  constructor
  · intro h
    ext e
    have := mem_cycKey l (codeE e)
    rw [h, mem_cycKey] at this
    constructor
    · intro he
      obtain ⟨e', he', hc⟩ := this.mpr ⟨e, he, rfl⟩
      rwa [← codeE_injective hc]
    · intro he
      obtain ⟨e', he', hc⟩ := (mem_cycKey l (codeE e)).mp
        ((mem_cycKey l' (codeE e)).mpr ⟨e, he, rfl⟩ |> (h ▸ ·))
      rwa [← codeE_injective hc]
  · intro h
    refine Perm.eq_of_pairwise' (sorted_cycKey l) (sorted_cycKey l') ?_
    refine (perm_ext_iff_of_nodup (nodup_cycKey l) (nodup_cycKey l')).mpr fun x => ?_
    rw [mem_cycKey, mem_cycKey, h]

/-! ### The count -/

variable {G : SimpleGraph (Fin N)} {c : Cert N} {v₀ : Fin N}

/-- **The number of Hamiltonian cycles from a certificate**: the number of distinct keys among
the listed Hamiltonian paths (those ending at `v₀`) whose ends are joined. -/
theorem card_hamCycles (hadj : ∀ x y, G.Adj x y ↔ y ∈ adjOf c x)
    (hlev : lev (adjOf c) v₀ (N - 1) = c.paths) (hN : 3 ≤ N) :
    Nat.card (hamCycles G) =
      ((c.paths.filter fun l => closedB c l).map cycKey).dedup.length := by
  set L := c.paths.filter fun l => closedB c l
  let F : List (Fin N) → Finset (Sym2 (Fin N)) := fun l => (cycleEdges l).toFinset
  have hset : hamCycles G = ((L.map F).toFinset : Set (Finset (Sym2 (Fin N)))) := by
    ext s
    simp only [Finset.mem_coe, mem_toFinset, mem_map, L, mem_filter]
    constructor
    · rintro ⟨l, hl, hj, h3, rfl⟩
      obtain ⟨k, hk⟩ := exists_rotate_getLast (hl.2.1 v₀)
      obtain ⟨hl', hj'⟩ := hl.rotate hj (by omega) k
      refine ⟨l.rotate k, ⟨(mem_paths_iff hadj hlev _).mpr ⟨hl', hk⟩, ?_⟩,
        cycleEdges_rotate l k⟩
      exact (closedB_iff hadj _).mpr hj'
    · rintro ⟨l, ⟨hm, hc⟩, rfl⟩
      obtain ⟨hl, -⟩ := (mem_paths_iff hadj hlev _).mp hm
      exact ⟨l, hl, (closedB_iff hadj _).mp hc, by rw [IsHamPath.length_eq hl]; exact hN, rfl⟩
  have hkey : ∀ l l', cycKey l = cycKey l' ↔ F l = F l' := cycKey_eq_iff
  -- Distinct keys and distinct edge sets are counted alike.
  have hcount : ∀ M : List (List (Fin N)),
      (M.map cycKey).dedup.length = (M.map F).dedup.length := by
    intro M
    induction M with
    | nil => simp
    | cons l M ih =>
      simp only [map_cons]
      by_cases h : cycKey l ∈ M.map cycKey
      · have h' : F l ∈ M.map F := by
          obtain ⟨m, hm, he⟩ := mem_map.mp h
          exact mem_map.mpr ⟨m, hm, (hkey m l).mp he⟩
        rw [dedup_cons_of_mem h, dedup_cons_of_mem h', ih]
      · have h' : F l ∉ M.map F := by
          rintro hh
          obtain ⟨m, hm, he⟩ := mem_map.mp hh
          exact h (mem_map.mpr ⟨m, hm, (hkey m l).mpr he⟩)
        rw [dedup_cons_of_notMem h, dedup_cons_of_notMem h', length_cons, length_cons, ih]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_toFinset, hcount]

/-! ### Mathlib's Hamiltonian cycles -/

section Mathlib

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of a walk: each vertex of its support with the next. -/
theorem edges_eq_zip {u v : V} (p : G.Walk u v) :
    p.edges = (p.support.zip p.support.tail).map fun x => s(x.1, x.2) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    cases q with
    | nil => simp
    | cons h' q' => simp_all

theorem head?_support {u v : V} (p : G.Walk u v) : p.support.head? = some u := by
  cases p <;> simp

theorem exists_support_eq_cons {u v : V} (p : G.Walk u v) : ∃ t, p.support = u :: t := by
  cases p <;> simp

theorem getLast?_support {u v : V} (p : G.Walk u v) : p.support.getLast? = some v := by
  rw [getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]

/-- The cycle closing `a :: t` has the edges of a closed walk through `a :: t` and back to `a`. -/
theorem cycleEdges_eq_edges {a : V} {t : List V} (q : G.Walk a a)
    (hq : q.support = a :: t ++ [a]) : cycleEdges (a :: t) = q.edges := by
  rw [edges_eq_zip, hq, cycleEdges]
  have : (a :: t).rotate 1 = t ++ [a] := by simp
  rw [this, show (a :: t ++ [a]).tail = t ++ [a] by simp]
  conv_rhs => rw [show t ++ [a] = (t ++ [a]) ++ [] by simp, List.zip_append (by simp)]
  simp

/-- **Our cycles are Mathlib's Hamiltonian cycles**: an edge set is in `hamCycles G` exactly
when it is the set of edges of a closed walk `p` with `p.IsHamiltonianCycle`
(`SimpleGraph.Walk.IsHamiltonianCycle`). No hypothesis is needed: both sides force a finite graph
with at least three vertices. -/
theorem mem_hamCycles_iff [DecidableEq V] {s : Finset (Sym2 V)} :
    s ∈ hamCycles G ↔
      ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s := by
  constructor
  · rintro ⟨l, hl, ⟨a, b, ha, hb, hab⟩, h3, rfl⟩
    have : Nonempty V := ⟨a⟩
    obtain ⟨a', b', p, hp, rfl⟩ := (isHamPath_iff_walk l).mp hl
    rw [head?_support, Option.some.injEq] at ha
    rw [getLast?_support, Option.some.injEq] at hb
    subst ha hb
    have := hp.fintype
    refine ⟨a', p.concat hab.symm, ?_, ?_⟩
    · have key : (Walk.cons hab p.reverse).IsHamiltonianCycle := by
        rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card, Walk.tail_cons]
        simp_rw [Walk.getVert_cons_succ, Walk.isHamiltonian_copy, Walk.isHamiltonian_reverse,
          Nat.card_eq_fintype_card, ← hp.length_support]
        exact ⟨hp, h3⟩
      rw [← Walk.isHamiltonianCycle_reverse, Walk.reverse_concat]
      exact key
    · obtain ⟨t, ht⟩ := exists_support_eq_cons p
      rw [ht, cycleEdges_eq_edges (p.concat hab.symm) (by rw [Walk.support_concat, ht])]
  · rintro ⟨u, q, hq, rfl⟩
    have : Nonempty V := ⟨u⟩
    have hnil := hq.isCycle.not_nil
    obtain ⟨t, ht⟩ := exists_support_eq_cons q.dropLast
    refine ⟨q.dropLast.support, (isHamPath_iff_walk _).mpr
      ⟨u, _, q.dropLast, hq.isHamiltonian_dropLast, rfl⟩,
      ⟨u, q.penultimate, head?_support _, getLast?_support _, (q.adj_penultimate hnil).symm⟩,
      ?_, ?_⟩
    · rw [Walk.length_support, Walk.length_dropLast_add_one hnil]
      exact hq.isCycle.three_le_length
    · rw [ht, cycleEdges_eq_edges _ (by rw [← Walk.support_dropLast_concat hnil, ht])]

/-- **`hamCycles G`, read in Mathlib**: the edge sets of the Hamiltonian cycles of
`SimpleGraph.Walk.IsHamiltonianCycle`, so a cycle up to its start and its direction. -/
theorem hamCycles_eq [DecidableEq V] :
    hamCycles G = {s | ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} :=
  Set.ext fun _ => mem_hamCycles_iff

end Mathlib

end MusicConjectures.HamCycles
