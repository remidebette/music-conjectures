module

public import MusicConjectures.Paths.BackbiteStuckData
public import MusicConjectures.Paths.Cayley

/-!
# A stuck Hamiltonian path: our vertex-transitive conjecture is false

The graph `G20`: the Cayley graph of `S₃ × ℤ/20` for the three generators `(a, 0)`, `(b, 1)` and
`(b⁻¹, -1)`, with `a` a swap and `b` a 3-cycle: the vertex `(g, h)` is joined to `(g a, h)` and to
`(g b, h + 1)` (and so to `(g b⁻¹, h - 1)`). It has 120 vertices, three neighbours each. It is the
graph `G_20` of P. Wu and Q. Peng, "Two-ended Pósa rotations can get stuck in cubic Cayley graphs",
Zenodo doi:10.5281/zenodo.24621623 (2026), Theorem 1, p. 1 (they note, p. 2, that for `m = 20 + 6t`
it is the generalized Petersen graph `GP(3m, m - 1)`); so is the idea of a path made of two halves
that never meet (their Lemma 4, p. 3). Their trapped path misses vertices; the Hamiltonian path below and the search for it (two
bands of 10 layers) are ours, computed (`scripts/backbite_stuck.py`).

**Theorem** (`not_linked_stuck`, `not_backbiteLinked_G20`): the Hamiltonian path `stuckPath` of
`G20` and its translate by one layer `movedPath` are Hamiltonian paths not linked by backbites
(Kazazi's move, `MusicConjectures.Backbite`). As `G20` is connected (`connected_G20`) and its left
translations move any vertex to any other (`transl`, `vertexTransitive_G20`), the conjecture
`VertexTransitiveConjecture` of `MusicConjectures.Backbite` is false
(`not_vertexTransitiveConjecture`).

`G20` is Mathlib's Cayley graph `SimpleGraph.mulCayley gens20` of `S₃ × Multiplicative (ℤ/20)`
(`G20Iso`); its vertex-transitivity is PaperLib's (`MusicConjectures.Cayley`: left translations,
`SimpleGraph.mulCayleyMulLeftIso`), and its connectedness, proved by the Hamiltonian path, says
through PaperLib's `SimpleGraph.connected_mulCayley_iff_closure_eq_top` that the three generators
generate the group (`closure_gens20`).

Proof: an invariant. Every Hamiltonian path reached from `stuckPath`, read in the right direction,
is `x ++ y.reverse` with `x` one of 26 halves through layers 10 to 19 and `y` one of 26 halves
through layers 0 to 9 (`Inv`, lists in `MusicConjectures.BackbiteStuckData`). Each half starts at
its free end, all of whose neighbours are in the half, so a backbite at that end stays inside the
half (`exists_of_halvesOK`), and the kernel checks (`decide +kernel`) that it gives a half of the
same list. The moved path is not of that form. The general step: a property kept by moves between
Hamiltonian paths that holds at `p` and fails at `q` separates them (`not_linked_of_invariant`).

The computations run on a copy on `Fin 120` (vertex `6 * layer + i`, `i` the index of the
permutation in lexicographic order) through the bijection `enc`.

Ours (no source but the one above): the Lean statements and proofs.
-/

@[expose] public section

namespace MusicConjectures.BackbiteStuck

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck MusicConjectures.BackbiteStuckData
  List

/-! ### Separating two paths by an invariant -/

section Invariant

variable {V : Type*} {G : SimpleGraph V}

/-- **A property kept by moves separates.** If moves from Hamiltonian paths keep `P`, a
Hamiltonian path where `P` holds is not linked to a path where it fails. -/
theorem not_linked_of_invariant (P : List V → Prop)
    (hP : ∀ l l', IsHamPath G l → P l → Move G l l' → P l') {p q : List V}
    (hp : IsHamPath G p) (h0 : P p) (h1 : ¬ P q) : ¬ Linked G p q := by
  have key : ∀ r, Linked G p r → IsHamPath G r ∧ P r := by
    intro r h
    induction h with
    | refl => exact ⟨hp, h0⟩
    | tail _ hm ih => exact ⟨ih.1.move hm, hP _ _ ih.1 ih.2 hm⟩
  exact fun h => h1 (key q h).2

/-- A graph with a Hamiltonian path is connected. -/
theorem connected_of_isHamPath [Nonempty V] {l : List V} (h : IsHamPath G l) : G.Connected := by
  classical
  obtain ⟨a, b, p, hp, -⟩ := (isHamPath_iff_walk l).mp h
  exact (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    ⟨a, fun w => ⟨p.takeUntil w (hp.mem_support w)⟩⟩

end Invariant

/-! ### Halves closed under backbites at their free end -/

section Halves

variable {N : ℕ} {G : SimpleGraph (Fin N)} {adj : Fin N → List (Fin N)}

/-- The check on a list of halves: each starts at a vertex all of whose neighbours are in it, and
each backbite at that vertex gives a half of the list. -/
def halvesOK (adj : Fin N → List (Fin N)) (X : List (List (Fin N))) : Bool :=
  X.all fun x =>
    match x with
    | [] => false
    | a :: t => (adj a).all (fun w => (a :: t).elem w) &&
      (List.range (a :: t).length).all fun j =>
        match bite adj (a :: t) j with
        | none => true
        | some x' => X.elem x'

/-- **A backbite at the free end of a half stays in the half.** -/
theorem exists_of_halvesOK (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) {X : List (List (Fin N))}
    (hX : halvesOK adj X = true) {x z l' : List (Fin N)} (hx : x ∈ X) (hnd : (x ++ z).Nodup)
    (h : BackbiteAt G (x ++ z) l') : ∃ x' ∈ X, l' = x' ++ z := by
  have hc := List.all_eq_true.mp hX x hx
  match x, hc, hnd, h, hx with
  | a :: t, hc, hnd, h, hx =>
    simp only [Bool.and_eq_true, List.all_eq_true, elem_eq_mem, decide_eq_true_eq,
      List.mem_range] at hc
    obtain ⟨hnb, hbite⟩ := hc
    obtain ⟨j, hj2, hj, hadjj, rfl⟩ := h
    have h0 : (a :: t ++ z)[0]'(by omega) = a := rfl
    rw [h0, hadj] at hadjj
    have hin := hnb _ hadjj
    have hjx : j < (a :: t).length := by
      by_contra hge
      rw [Nat.not_lt] at hge
      have hz : (a :: t ++ z)[j] ∈ z := by
        rw [getElem_append_right hge]; exact getElem_mem _
      exact (nodup_append.mp hnd).2.2 _ hin _ hz rfl
    have hb : bite adj (a :: t) j = some (((a :: t).take j).reverse ++ (a :: t).drop j) := by
      simp only [bite]
      rw [ite_eq_left]
      refine ⟨hj2, hjx, ?_⟩
      rw [getElem_append_left hjx] at hadjj
      simpa [elem_eq_mem, getD_eq_getElem?_getD, getElem?_eq_getElem hjx] using hadjj
    have hm := hbite j hjx
    rw [hb] at hm
    refine ⟨_, by simpa [elem_eq_mem] using hm, ?_⟩
    rw [take_append_of_le_length hjx.le, drop_append_of_le_length hjx.le, append_assoc]

/-- The invariant: `x ++ y.reverse` or its reverse `y ++ x.reverse`, with `x ∈ X` and `y ∈ Y`. -/
def Inv (X Y : List (List (Fin N))) (l : List (Fin N)) : Prop :=
  (∃ x ∈ X, ∃ y ∈ Y, l = x ++ y.reverse) ∨ (∃ y ∈ Y, ∃ x ∈ X, l = y ++ x.reverse)

instance (X Y : List (List (Fin N))) (l : List (Fin N)) : Decidable (Inv X Y l) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **Moves keep the invariant.** -/
theorem inv_move (hadj : ∀ x y, G.Adj x y ↔ y ∈ adj x) {X Y : List (List (Fin N))}
    (hX : halvesOK adj X = true) (hY : halvesOK adj Y = true) (l l' : List (Fin N))
    (hl : IsHamPath G l) (hi : Inv X Y l) (hm : Move G l l') : Inv X Y l' := by
  rcases hm with hb | rfl
  · rcases hi with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, x, hx, rfl⟩
    · obtain ⟨x', hx', rfl⟩ := exists_of_halvesOK hadj hX hx hl.1 hb
      exact Or.inl ⟨x', hx', y, hy, rfl⟩
    · obtain ⟨y', hy', rfl⟩ := exists_of_halvesOK hadj hY hy hl.1 hb
      exact Or.inr ⟨y', hy', x, hx, rfl⟩
  · rcases hi with ⟨x, hx, y, hy, rfl⟩ | ⟨y, hy, x, hx, rfl⟩
    · exact Or.inr ⟨y, hy, x, hx, by simp⟩
    · exact Or.inl ⟨x, hx, y, hy, by simp⟩

end Halves

/-! ### The graph -/

/-- The six permutations of three things. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The swap `a`. -/
def gA : S3 := Equiv.swap 0 1

/-- The 3-cycle `b`: `i ↦ i + 1`. -/
def gB : S3 := finRotate 3

/-- `(g, h)` to `(g a, h)` and to `(g b, h + 1)`. -/
def relG (x y : S3 × ZMod 20) : Prop :=
  (y.1 = x.1 * gA ∧ y.2 = x.2) ∨ (y.1 = x.1 * gB ∧ y.2 = x.2 + 1)

instance : DecidableRel relG := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **The graph `G_20` of Wu and Peng** (Zenodo doi:10.5281/zenodo.24621623): the
Cayley graph of `S₃ × ℤ/20` for `(a, 0)`, `(b, 1)`, `(b⁻¹, -1)`. -/
def G20 : SimpleGraph (S3 × ZMod 20) :=
  SimpleGraph.fromRel relG

instance : DecidableRel G20.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The left translation by `(s, t)`: `(g, h) ↦ (s g, h + t)`, a symmetry of `G20`. -/
def transl (s : S3) (t : ZMod 20) : G20 ≃g G20 where
  toEquiv := (Equiv.mulLeft s).prodCongr (Equiv.addRight t)
  map_rel_iff' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    simp only [G20, SimpleGraph.fromRel_adj, relG, Equiv.prodCongr_apply, Prod.map,
      Equiv.coe_mulLeft, Equiv.coe_addRight, ne_eq, Prod.mk.injEq, mul_assoc, mul_right_inj,
      add_left_inj, add_right_comm _ t 1]

/-- The three generators `(a, 0)`, `(b, 1)`, `(b⁻¹, -1)`, the second factor written
multiplicatively. -/
def gens20 : Set (S3 × Multiplicative (ZMod 20)) :=
  {(gA, 1), (gB, .ofAdd 1), (gB⁻¹, .ofAdd (-1))}

/-- **`G20` is Mathlib's Cayley graph** `SimpleGraph.mulCayley gens20`. -/
def G20Iso : G20 ≃g SimpleGraph.mulCayley gens20 where
  toEquiv := (Equiv.refl S3).prodCongr Multiplicative.ofAdd
  map_rel_iff' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    simp only [G20, SimpleGraph.fromRel_adj, relG, SimpleGraph.mulCayley_adj', gens20,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk_mul_mk, Prod.mk.injEq, ne_eq,
      mul_one, ← ofAdd_add, Multiplicative.ofAdd.apply_eq_iff_eq]
    simp only [mul_inv_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, ← sub_eq_add_neg,
      sub_eq_iff_eq_add, eq_sub_iff_add_eq, @eq_comm _ g' (g * gA), @eq_comm _ g' (g * gB),
      @eq_comm _ h' h, @eq_comm _ h' (h + 1)]
    tauto

/-- **Any vertex is moved to any other by a symmetry**: PaperLib's left translations of the
Cayley graph (`MusicConjectures.Cayley.vertexTransitive_of_iso`). -/
theorem vertexTransitive_G20 (x y : S3 × ZMod 20) : ∃ φ : G20 ≃g G20, φ x = y :=
  MusicConjectures.Cayley.vertexTransitive_of_iso G20Iso x y

/-! ### The copy on `Fin 120` -/

/-- The permutations in lexicographic order of `(p 0, p 1, p 2)`. -/
def perm6 : Fin 6 → S3 :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, finRotate 3, (finRotate 3)⁻¹, Equiv.swap 0 2]

/-- The vertex `6 * layer + i`. -/
def enc (v : Fin 120) : S3 × ZMod 20 :=
  (perm6 ⟨v.val % 6, by omega⟩, ((v.val / 6 : ℕ) : ZMod 20))

/-- The index of a permutation in `perm6`. -/
def idx (g : S3) : ℕ :=
  2 * (g 0).val + if g 1 < g 2 then 0 else 1

/-- Back to the copy. -/
def dec (x : S3 × ZMod 20) : Fin 120 :=
  ⟨(6 * x.2.val + idx x.1) % 120, Nat.mod_lt _ (by norm_num)⟩

theorem dec_enc : ∀ v, dec (enc v) = v := by
  decide +kernel

theorem enc_bijective : Function.Bijective enc := by
  have hinj : Function.Injective enc := Function.LeftInverse.injective dec_enc
  refine (Fintype.bijective_iff_injective_and_card enc).mpr ⟨hinj, ?_⟩
  simp [Fintype.card_perm, Nat.factorial]

/-- The numbering of the vertices. -/
noncomputable def encE : Fin 120 ≃ S3 × ZMod 20 :=
  Equiv.ofBijective enc enc_bijective

theorem enc_dec (x : S3 × ZMod 20) : enc (dec x) = x := by
  obtain ⟨v, rfl⟩ := enc_bijective.2 x
  rw [dec_enc]

/-- The copy on `Fin 120`. -/
noncomputable def G120 : SimpleGraph (Fin 120) :=
  G20.comap encE

/-- The neighbours, from the table. -/
def adjS (v : Fin 120) : List (Fin 120) :=
  adjT.getD v.val []

theorem adj_G20_table : ∀ x y : Fin 120, G20.Adj (enc x) (enc y) ↔ y ∈ adjS x := by
  decide +kernel

theorem adj_G120 (x y : Fin 120) : G120.Adj x y ↔ y ∈ adjS x := by
  rw [G120, SimpleGraph.comap_adj]
  exact adj_G20_table x y

/-! ### The checks -/

set_option maxRecDepth 100000 in
theorem halvesOK_X : halvesOK adjS halvesX = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem halvesOK_Y : halvesOK adjS halvesY = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem stuck_ok :
    stuck.Nodup ∧ (∀ v, v ∈ stuck) ∧ stuck.IsChain (fun a b => b ∈ adjS a) := by
  decide +kernel

/-- The stuck path moved up one layer, on the copy. -/
def movedF : List (Fin 120) :=
  stuck.map fun v => dec ((enc v).1, (enc v).2 + 1)

set_option maxRecDepth 100000 in
theorem inv_stuck : Inv halvesX halvesY stuck := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem not_inv_moved : ¬ Inv halvesX halvesY movedF := by
  decide +kernel

theorem isHamPath_stuck120 : IsHamPath G120 stuck :=
  ⟨stuck_ok.1, stuck_ok.2.1, stuck_ok.2.2.imp fun a b h => (adj_G120 a b).mpr h⟩

/-! ### The theorems -/

/-- **The stuck Hamiltonian path** of `G20` (ours, computed). -/
def stuckPath : List (S3 × ZMod 20) :=
  stuck.map enc

/-- **Its translate by one layer**. -/
def movedPath : List (S3 × ZMod 20) :=
  stuckPath.map (transl 1 1)

theorem enc_adj (x y : Fin 120) (h : G120.Adj x y) : G20.Adj (enc x) (enc y) := h

theorem dec_adj (x y : S3 × ZMod 20) (h : G20.Adj x y) : G120.Adj (dec x) (dec y) := by
  show G20.Adj (enc (dec x)) (enc (dec y))
  rwa [enc_dec, enc_dec]

theorem isHamPath_stuckPath : IsHamPath G20 stuckPath :=
  isHamPath_stuck120.map enc_adj enc_bijective.1 enc_bijective.2

theorem isHamPath_movedPath : IsHamPath G20 movedPath :=
  isHamPath_stuckPath.map (fun _ _ h => (transl 1 1).map_adj_iff.mpr h) (transl 1 1).injective
    (transl 1 1).surjective

/-- **The two Hamiltonian paths are not linked by backbites.** -/
theorem not_linked_stuck : ¬ Linked G20 stuckPath movedPath := by
  intro h
  have h120 := h.map dec_adj
  have e1 : stuckPath.map dec = stuck := by
    simp [stuckPath, map_map, Function.comp_def, dec_enc]
  have e2 : movedPath.map dec = movedF := by
    simp [movedPath, stuckPath, movedF, map_map, Function.comp_def, transl,
      Equiv.prodCongr_apply, Prod.map]
  rw [e1, e2] at h120
  exact not_linked_of_invariant (Inv halvesX halvesY) (inv_move adj_G120 halvesOK_X halvesOK_Y)
    isHamPath_stuck120 inv_stuck not_inv_moved h120

/-- **Backbites do not link all Hamiltonian paths of `G20`.** -/
theorem not_backbiteLinked_G20 : ¬ BackbiteLinked G20 := fun h =>
  not_linked_stuck (h _ _ isHamPath_stuckPath isHamPath_movedPath)

theorem connected_G20 : G20.Connected :=
  connected_of_isHamPath isHamPath_stuckPath

/-- **The three generators generate `S₃ × ℤ/20`**: `G20` is connected (PaperLib's
`SimpleGraph.connected_mulCayley_iff_closure_eq_top`). -/
theorem closure_gens20 : Subgroup.closure gens20 = ⊤ :=
  (MusicConjectures.Cayley.connected_iff_of_iso G20Iso).mp connected_G20

/-- **Our vertex-transitive conjecture is false**: `G20` is finite, connected and
vertex-transitive, and backbites do not link all its Hamiltonian paths. -/
theorem not_vertexTransitiveConjecture : ¬ VertexTransitiveConjecture := fun h =>
  not_backbiteLinked_G20 (h _ G20 connected_G20 vertexTransitive_G20)

end MusicConjectures.BackbiteStuck
