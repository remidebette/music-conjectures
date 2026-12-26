module

public import MusicConjectures.Paths.FairOrderThreePrime
public import MusicConjectures.Paths.LinePasses
public import PaperLib.Combinatorics.SimpleGraph.Eulerian

/-!
# Webs, and fair traversals for the whole line

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "One line outside N") for the
non-abelian groups `G` of order `p q`, `3 < q < p` primes, with normal subgroup `N` of order `p`,
when the elements of `S` outside `N` are, up to inverses, all the elements but `1` of a subgroup of
order `q` (the *line*).

A *web* (`IsWeb`) is a connected graph on `ℤ/p` whose edges join residues that differ by a power
of some `t`, `t ^ q = 1`, with two or four edges at each residue, no two of them on one axis.

**Theorem** (`fair_order_pq_of_web`). If `ℤ/p` has a web with at most `2 p q / (q + 1)` edges for
every `t ≠ 1` with `t ^ q = 1`, then the Cayley graph of `S` has a nonempty list of Hamiltonian
paths that use every edge equally often. That such webs always exist is a hypothesis here;
`isWeb_eleven` is one for `p = 11`, `q = 5`.

Proof. The elements are `n ^ a * c ^ k` (`FairOrderPQCoords.lean`), and an edge `a ~ a + r ^ k` of
the web stands for the step `n` from `(a, k)` to `(a + r ^ k, k)`.
* A web has a closed walk through every edge once (`IsWeb.exists_tour`). This is Euler's theorem,
  taken from PaperLib (AI-written, agent-reviewed; the commit after v4.37.0 pinned in
  `lakefile.toml`): `SimpleGraph.exists_vertex_closed_isEulerian_iff`, in
  `PaperLib/Combinatorics/SimpleGraph/Eulerian.lean`.
* It passes each residue `a` once or twice, each time in on one axis and out on another; the passes
  become paths in the coset `{(a, k)}`, which share its elements (`IsPQ.exists_path_web`). They can
  be chosen so that the elements of the line are used equally often on average (`exists_passes` of
  `LinePasses.lean`).
* These paths and those that walk the cosets of `N` (`IsPQ.exists_path_ker`) mix into an equal use
  of every edge, by duality (`fair_of_dual`).

Ours (no source): the statements and the proofs, Euler's theorem apart.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley PathAverage

/-! ### Webs and their tours -/

section Tour

variable {p q : ℕ} [NeZero p]

/-- A **web** on `ℤ/p` for `t`: a connected graph whose edges join residues that differ by a power
`t ^ k`, `k` modulo `q` (the *axis* of the edge), with two or four edges at each residue, and never
both edges `a ~ a + t ^ k` and `a ~ a - t ^ k` of one axis at a residue `a`. -/
structure IsWeb (q : ℕ) (t : ZMod p) (W : SimpleGraph (ZMod p)) [DecidableRel W.Adj] : Prop where
  step : ∀ a b, W.Adj a b → ∃ k : ZMod q, b = a + t ^ k.val ∨ b = a - t ^ k.val
  axes : ∀ (a : ZMod p) (k : ZMod q), ¬ (W.Adj a (a + t ^ k.val) ∧ W.Adj a (a - t ^ k.val))
  connected : W.Connected
  degree : ∀ a, W.degree a = 2 ∨ W.degree a = 4

/-- A closed walk through all the edges of a web, cut into its `ν` passes: the pass `i` is over the
residue `x i`; it comes in on the axis `l i` and leaves on the axis `l (i + 1)`. -/
structure IsWebTour (t : ZMod p) (ν : ℕ) (x : ℕ → ZMod p) (l : ℕ → ZMod q) : Prop where
  step : ∀ i, i + 1 < ν → x (i + 1) = x i + t ^ (l (i + 1)).val ∨
    x (i + 1) = x i - t ^ (l (i + 1)).val
  ends : ∀ i < ν, ∀ j < ν, x i = x j →
    l i ≠ l (j + 1) ∧ (i ≠ j → l i ≠ l j ∧ l (i + 1) ≠ l (j + 1))
  surj : ∀ a, ∃ i < ν, x i = a
  two : ∀ a, ((range ν).filter (x · = a)).card ≤ 2

/-- **Euler's circuit of a web.** -/
theorem IsWeb.exists_tour (hp1 : 1 < p) {t : ZMod p} {W : SimpleGraph (ZMod p)}
    [DecidableRel W.Adj] (hW : IsWeb q t W) :
    ∃ (x : ℕ → ZMod p) (l : ℕ → ZMod q), IsWebTour t W.edgeSet.ncard x l := by
  have hp1' : Fact (1 < p) := ⟨hp1⟩
  obtain ⟨u, P, hP⟩ := SimpleGraph.exists_vertex_closed_isEulerian_iff.2
    ⟨⟨0⟩, hW.connected.isActiveConnected, fun w => by
      rcases hW.degree w with h | h <;> rw [h] <;> decide⟩
  rw [← hP.length_eq_ncard_edgeSet]
  set ν := P.length
  let v := P.getVert
  have hv0 : v ν = v 0 := by simp [v, ν]
  have hadj : ∀ i < ν, W.Adj (v i) (v (i + 1)) := fun i hi => P.adj_getVert_succ hi
  have hinj : ∀ i < ν, ∀ j < ν, s(v i, v (i + 1)) = s(v j, v (j + 1)) → i = j := by
    intro i hi j hj h
    have hi' : i < P.edges.length := by rwa [P.length_edges]
    have hj' : j < P.edges.length := by rwa [P.length_edges]
    refine (hP.isTrail.edges_nodup.getElem_inj_iff (hi := hi') (hj := hj')).1 ?_
    rw [SimpleGraph.Walk.getElem_edges, SimpleGraph.Walk.getElem_edges]; exact h
  have hax : ∀ i, ∃ k : ZMod q, i < ν → v (i + 1) = v i + t ^ k.val ∨ v (i + 1) = v i - t ^ k.val :=
    fun i => by
      by_cases hi : i < ν
      · obtain ⟨k, hk⟩ := hW.step _ _ (hadj i hi)
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hi⟩
  choose κ hκ using hax
  -- two edges of one axis at a residue are one edge
  have hone : ∀ {a b b' : ZMod p} {k : ZMod q}, W.Adj a b → W.Adj a b' →
      (b = a + t ^ k.val ∨ b = a - t ^ k.val) → (b' = a + t ^ k.val ∨ b' = a - t ^ k.val) →
        b = b' := by
    rintro a b b' k h h' (rfl | rfl) (rfl | rfl)
    · rfl
    · exact absurd ⟨h, h'⟩ (hW.axes a k)
    · exact absurd ⟨h', h⟩ (hW.axes a k)
    · rfl
  -- the edge before the residue `i`
  let pr : ℕ → ℕ := fun i => if i = 0 then ν - 1 else i - 1
  have hpr : ∀ i < ν, pr i < ν ∧ v (pr i + 1) = v i := by
    intro i hi
    simp only [pr]
    split_ifs with h
    · rw [h, Nat.sub_add_cancel (by omega), hv0]; exact ⟨by omega, rfl⟩
    · rw [Nat.sub_add_cancel (by omega)]; exact ⟨by omega, rfl⟩
  have hprinj : ∀ i < ν, ∀ j < ν, pr i = pr j → i = j := by
    intro i hi j hj h
    simp only [pr] at h
    split_ifs at h <;> omega
  have hin : ∀ i < ν, W.Adj (v i) (v (pr i)) ∧
      (v (pr i) = v i + t ^ (κ (pr i)).val ∨ v (pr i) = v i - t ^ (κ (pr i)).val) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hpr i hi
    have h3 := hadj _ h1
    have h4 := hκ _ h1
    rw [h2] at h3 h4
    refine ⟨h3.symm, ?_⟩
    rcases h4 with h4 | h4
    · right; rw [h4]; ring
    · left; rw [h4]; ring
  -- the neighbours met in different passes over a residue are different
  have hoo : ∀ i < ν, ∀ j < ν, v i = v j → v (i + 1) = v (j + 1) → i = j := fun i hi j hj h h' =>
    hinj i hi j hj (by rw [h, h'])
  have hii : ∀ i < ν, ∀ j < ν, v i = v j → v (pr i) = v (pr j) → i = j := fun i hi j hj h h' =>
    hprinj i hi j hj (hinj _ (hpr i hi).1 _ (hpr j hj).1 (by
      rw [(hpr i hi).2, (hpr j hj).2, h, h']))
  have hio : ∀ i < ν, ∀ j < ν, v i = v j → v (pr i) ≠ v (j + 1) := by
    intro i hi j hj h h'
    have h1 : pr i = j := hinj _ (hpr i hi).1 _ hj (by
      rw [(hpr i hi).2, h, h', Sym2.eq_swap])
    have h2 := hadj j hj
    rw [← h', h1] at h2
    exact h2.ne rfl
  refine ⟨v, fun i => κ (pr i), ⟨fun i hi => ?_, fun i hi j hj h => ⟨fun h1 => ?_, fun hij =>
    ⟨fun h1 => ?_, fun h1 => ?_⟩⟩, fun a => ?_, fun a => ?_⟩⟩
  · exact hκ i (by omega)
  · have h2 : pr (j + 1) = j := by simp [pr]
    rw [h2] at h1
    have h3 := hin i hi
    rw [h1, h] at h3
    exact hio i hi j hj h (hone h3.1 (hadj j hj) h3.2 (hκ j hj))
  · have h3 := hin i hi
    have h4 := hin j hj
    rw [h1, h] at h3
    exact hij (hii i hi j hj h (hone h3.1 h4.1 h3.2 h4.2))
  · have h2 : ∀ i, pr (i + 1) = i := fun i => by simp [pr]
    simp only [h2] at h1
    have h3 := hadj i hi
    have h4 := hκ i hi
    rw [h1, h] at h4
    rw [h] at h3
    exact hij (hoo i hi j hj h (hone h3 (hadj j hj) h4 (hκ j hj)))
  · obtain ⟨i, hi, hi'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
      (hP.mem_support_of_preconnected hW.connected.preconnected (w := a))
    rcases hi'.lt_or_eq with h | h
    · exact ⟨i, h, hi⟩
    · refine ⟨0, Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
      · have h1 := hW.degree a
        have h2 : P.Nil := SimpleGraph.Walk.length_eq_zero_iff.1 h0
        have h3 := hP.nil_iff.1 h2
        subst h3
        simp at h1
      · rw [← hv0]; rw [h] at hi; exact hi
  · -- two neighbours for each pass
    have h1 : (((range ν).filter (v · = a)) ×ˢ (univ : Finset Bool)).card ≤
        (W.neighborFinset a).card := by
      refine card_le_card_of_injOn (fun y => if y.2 then v (pr y.1) else v (y.1 + 1)) ?_ ?_
      · rintro ⟨i, b⟩ hy
        simp only [coe_product, coe_filter, mem_range, coe_univ, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true] at hy
        obtain ⟨hi, rfl⟩ := hy
        rw [mem_coe, SimpleGraph.mem_neighborFinset]
        cases b
        · exact hadj i hi
        · exact (hin i hi).1
      · rintro ⟨i, b⟩ hy ⟨j, b'⟩ hy' h
        simp only [coe_product, coe_filter, mem_range, coe_univ, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true] at hy hy'
        obtain ⟨hi, hia⟩ := hy
        obtain ⟨hj, hja⟩ := hy'
        have hij := hia.trans hja.symm
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
        · rw [hoo i hi j hj hij h]
        · exact absurd h.symm (hio j hj i hi hij.symm)
        · exact absurd h (hio i hi j hj hij)
        · rw [hii i hi j hj hij h]
    rw [card_product, card_univ, Fintype.card_bool, SimpleGraph.card_neighborFinset_eq_degree] at h1
    rcases hW.degree a with h2 | h2 <;> omega

end Tour

/-! ### Paths of a group from lists -/

section Lists

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A list of all the elements of the group, each once, with steps in `Γ`, gives a Hamiltonian path;
its uses of the colours of `S`, weighted by `F`, are the weight of the list. -/
theorem exists_cosetPath_of_list {S : Finset G} {L : List G} (hnd : L.Nodup) (hmem : ∀ g, g ∈ L)
    (hch : L.IsChain fun u v => u⁻¹ * v ∈ steps (S : Set G)) (F : Finset G → ℚ) :
    ∃ w, IsCosetPath (steps (S : Set G)) ⊤ w ∧
      ∑ c ∈ colours S, (cnt c w (Fintype.card G - 1) : ℚ) * F c =
        pathSum (fun u v => F {u⁻¹ * v, (u⁻¹ * v)⁻¹}) L := by
  have hlen : L.length = Fintype.card G := by
    rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
    congr 1; ext g; simp [hmem g]
  have hget : ∀ i (hi : i < L.length), L.getD i 1 = L[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hstep : ∀ i, i + 1 < Fintype.card G →
      (L.getD i 1)⁻¹ * L.getD (i + 1) 1 ∈ steps (S : Set G) := by
    intro i hi
    rw [← hlen] at hi
    rw [hget i (by omega), hget _ hi]
    exact List.isChain_iff_getElem.1 hch i hi
  obtain ⟨h1, h2⟩ := isCosetPath_translate (Γ := steps (S : Set G)) (f := fun i => L.getD i 1) hstep
    fun i hi j hj h => by
      rw [← hlen] at hi hj
      simp only [hget i hi, hget j hj] at h
      exact hnd.getElem_inj_iff.1 h
  refine ⟨_, h1, ?_⟩
  simp only [h2]
  rw [pathSum_eq_sum_range _ 1, hlen]
  simp only [cnt, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h3, h4⟩ := hstep i (by have := mem_range.1 hi; omega)
  rw [← sum_colours_mem S F (g := (L.getD i 1)⁻¹ * L.getD (i + 1) 1)]
  · exact sum_congr rfl fun c _ => by push_cast; rfl
  · rcases h4 with h4 | h4
    · exact mem_colours.2 ⟨_, h4, h3, rfl⟩
    · exact mem_colours.2 ⟨_, h4, inv_ne_one.2 h3, by rw [inv_inv, pair_comm]⟩

/-- A sum over the colours, each counted with its elements, is a sum over the steps. -/
theorem sum_card_colours (S : Finset G) (F : Finset G → ℚ)
    [DecidablePred (· ∈ steps (S : Set G))] :
    ∑ c ∈ colours S, (c.card : ℚ) * F c =
      ∑ g ∈ univ.filter (· ∈ steps (S : Set G)), F {g, g⁻¹} := by
  have h1 : univ.filter (· ∈ steps (S : Set G)) = (colours S).biUnion id := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, id]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨c, hc, hg⟩ => mem_steps_of_mem_colour hc hg⟩
    rcases h2 with h2 | h2
    · exact ⟨_, mem_colours.2 ⟨g, h2, h1, rfl⟩, mem_insert_self _ _⟩
    · exact ⟨_, mem_colours.2 ⟨_, h2, inv_ne_one.2 h1, rfl⟩, by simp⟩
  rw [h1, sum_biUnion (t := id) fun c hc c' hc' h => colours_disjoint S c hc c' hc' h]
  refine sum_congr rfl fun c hc => ?_
  rw [id, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun g hg => by rw [← colour_eq hc hg]

end Lists

/-! ### The lift -/

section Lift

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
  {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- **The lift of a tour of a web.** Let `n ≠ 1` be in the kernel, `c` outside it, and let `S` hold,
up to inverses, `n` and every power of `c` but `1`. A tour with `ν ≤ 2 p q / (q + 1)` passes gives,
for every weight `F` of the colours, a Hamiltonian path with `ν - 1` steps `n` or `n⁻¹` whose other
steps weigh at least what `p q - ν` steps shared equally among the powers of `c` would. -/
theorem IsPQ.exists_path_web (h : IsPQ p q φ) (hp : p.Prime) (hq3 : 3 < q) {S : Finset G} {n c : G}
    (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) (hnS : n ∈ steps (S : Set G))
    (hcS : ∀ k : ZMod q, k ≠ 0 → zpw c k ∈ steps (S : Set G)) {r : ZMod p}
    (hconj : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i) {ν : ℕ}
    (hν : ν * (q + 1) ≤ 2 * (p * q)) {x : ℕ → ZMod p} {l : ℕ → ZMod q} (hT : IsWebTour r ν x l)
    (F : Finset G → ℚ) :
    ∃ w, IsCosetPath (steps (S : Set G)) ⊤ w ∧
      (ν - 1) * F {n, n⁻¹} + (p * q - ν : ℚ) / (q - 1) *
          ∑ k ∈ univ.erase (0 : ZMod q), F {zpw c k, (zpw c k)⁻¹} ≤
        ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hcq := h.pow_eq_one hc
  let f : ZMod q → ℚ := fun k => if k = 0 then 0 else F {zpw c k, (zpw c k)⁻¹}
  have hf : ∀ k, f (-k) = f k := fun k => by
    simp only [f, neg_eq_zero, zpw_neg hcq, inv_inv, pair_comm]
  have hfsum : ∑ k, f k = ∑ k ∈ univ.erase (0 : ZMod q), F {zpw c k, (zpw c k)⁻¹} := by
    rw [← add_sum_erase univ f (mem_univ 0), show f 0 = 0 from ite_eq_left rfl, zero_add]
    exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.1 hk).1
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_passes hq3 hν hT.ends hT.surj hT.two hf (ite_eq_left rfl)
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := by
    obtain ⟨i, hi, -⟩ := hT.surj 0
    exact ⟨ν - 1, by omega⟩
  let s : ℕ → List G := fun i => (L i).map (pt n c (x i))
  have hbij := h.pt_bijective hp hn hn1 hc
  have hptinj : ∀ a, Function.Injective (pt n c a) := fun a k k' hk =>
    congrArg Prod.snd (hbij.1 (a₁ := (a, k)) (a₂ := (a, k')) hk)
  have hchL : ∀ i ≤ m, (L i).IsChain (· ≠ ·) := fun i hi =>
    List.Pairwise.isChain (hL1 i (by omega)).2.2
  let U : G → G → ℚ := fun u v => F {u⁻¹ * v, (u⁻¹ * v)⁻¹}
  have hjump : ∀ i < m, (pt n c (x i) (l (i + 1)))⁻¹ * pt n c (x (i + 1)) (l (i + 1)) = n ∨
      (pt n c (x i) (l (i + 1)))⁻¹ * pt n c (x (i + 1)) (l (i + 1)) = n⁻¹ := by
    intro i hi
    rcases hT.step i (by omega) with h1 | h1 <;> rw [h1]
    · exact Or.inl (h.pt_step hp hn hn1 hconj _ _).1
    · exact Or.inr (h.pt_step hp hn hn1 hconj _ _).2
  obtain ⟨-, hch, hsum⟩ := flatMap_segments U (fun u v => u⁻¹ * v ∈ steps (S : Set G)) s
    (fun i => pt n c (x i) (l i)) (fun i => pt n c (x i) (l (i + 1))) m
    (fun i hi => by
      obtain ⟨h1, h2, -⟩ := hL1 i (by omega)
      simp only [s, List.head?_map, List.getLast?_map, h1, h2, Option.map_some, and_self])
    (fun i hi => by
      rw [List.isChain_map]
      refine (hchL i hi).imp fun k k' hk => ?_
      rw [h.pt_inv_mul_pt hc]
      exact hcS _ (sub_ne_zero.2 hk.symm))
    (fun i hi => by
      rcases hjump i hi with h1 | h1 <;> rw [h1]
      · exact hnS
      · exact ⟨inv_ne_one.2 hn1, by rw [inv_inv]; exact hnS.2.symm⟩)
  have hmem : ∀ g, g ∈ (List.range (m + 1)).flatMap s := by
    intro g
    obtain ⟨⟨a, k⟩, rfl⟩ := hbij.2 g
    obtain ⟨i, hi, rfl, hk⟩ := hL3 a k
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨k, hk, rfl⟩⟩
  have hnd : ((List.range (m + 1)).flatMap s).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => (hL1 i (List.mem_range.1 hi)).2.2.map (hptinj _),
      List.Nodup.pairwise_of_forall_ne List.nodup_range fun i hi j hj hij => ?_⟩
    intro g hg hg'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg
    obtain ⟨k', hk', he⟩ := List.mem_map.1 hg'
    have h1 := hbij.1 (a₁ := (x j, k')) (a₂ := (x i, k)) he
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 h1
    exact hL2 i (List.mem_range.1 hi) j (List.mem_range.1 hj) hij h2.symm hk hk'
  obtain ⟨w, hw, hwsum⟩ := exists_cosetPath_of_list hnd hmem hch F
  refine ⟨w, hw, ?_⟩
  rw [hwsum, hsum, ← hfsum]
  have h1 : ∑ i ∈ range (m + 1), pathSum U (s i) =
      ∑ i ∈ range (m + 1), pathSum (fun a b => f (b - a)) (L i) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [s, pathSum_map]
    refine pathSum_congr ((hchL i (by have := mem_range.1 hi; omega)).imp fun k k' hk => ?_)
    simp only [U, h.pt_inv_mul_pt hc, f]
    rw [ite_eq_right (sub_ne_zero.2 hk.symm)]
  have h2 : ∑ i ∈ range m, U (pt n c (x i) (l (i + 1))) (pt n c (x (i + 1)) (l (i + 1))) =
      m * F {n, n⁻¹} := by
    rw [← nsmul_eq_mul, ← card_range m, ← sum_const, card_range]
    refine sum_congr rfl fun i hi => ?_
    simp only [U]
    rcases hjump i (mem_range.1 hi) with h1 | h1 <;> rw [h1]
    rw [inv_inv, pair_comm]
  rw [h1, h2]
  push_cast at hL4 ⊢
  linarith

/-- **The mixture for the whole line.** The elements of `S` outside the kernel are, up to inverses,
all the elements but `1` of a subgroup `H` of order `q ≥ 5`, and `S` has an element other than `1`
in the kernel. With webs of at most `2 p q / (q + 1)` edges, `mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_web [NeZero p] (h : IsPQ p q φ) (hp : p.Prime) (hqp : q < p) (hq3 : 3 < q)
    (hweb : ∀ t : ZMod p, t ≠ 1 → t ^ q = 1 → ∃ (W : SimpleGraph (ZMod p)) (_ : DecidableRel W.Adj),
      IsWeb q t W ∧ W.edgeSet.ncard * (q + 1) ≤ 2 * (p * q))
    (S : Finset G) (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hHS : ∀ g ∈ H, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S) (hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  obtain ⟨n0, hn0S, hn0, hn01⟩ := hin
  -- a generator of the line
  obtain ⟨c, hcH, hc1⟩ : ∃ c ∈ H, c ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have : H = ⊥ := (Subgroup.eq_bot_iff_forall H).2 hcon
    rw [this, Subgroup.card_bot] at hH; omega
  have hcz : Subgroup.zpowers c = H := by
    have hle : Subgroup.zpowers c ≤ H := Subgroup.zpowers_le.2 hcH
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hH] at hdvd ⊢
    rcases (Nat.dvd_prime hq.1).1 hdvd with h0 | h0
    · exact absurd (Subgroup.zpowers_eq_bot.1 (Subgroup.card_eq_one.1 h0)) hc1
    · exact h0.ge
  have hco : orderOf c = q := by rw [← Nat.card_zpowers, hcz, hH]
  have hc : φ c ≠ 1 := fun h1 => hqp.ne (hco.symm.trans (h.orderOf_ker hp h1 hc1))
  have hcq := h.pow_eq_one hc
  have hzH : ∀ k : ZMod q, zpw c k ∈ H := fun k => H.pow_mem hcH _
  have hz1 : ∀ k : ZMod q, k ≠ 0 → zpw c k ≠ 1 := fun k hk h1 =>
    hk (zpw_inj hco (h1.trans zpw_zero.symm))
  have hHker : ∀ g ∈ H, g ≠ 1 → φ g ≠ 1 := by
    intro g hg hg1 h1
    have h2 : orderOf g ∣ q := hH ▸ Subgroup.orderOf_dvd_natCard H hg
    rw [h.orderOf_ker hp h1 hg1] at h2
    exact absurd (Nat.le_of_dvd hq.1.pos h2) (by omega)
  have hcS : ∀ k : ZMod q, k ≠ 0 → zpw c k ∈ steps (S : Set G) := fun k hk =>
    ⟨hz1 k hk, hHS _ (hzH k) (hz1 k hk)⟩
  have hinv : ∀ {g}, g ∈ steps (S : Set G) → g⁻¹ ∈ steps (S : Set G) := fun {g} hg =>
    ⟨inv_ne_one.2 hg.1, by rw [inv_inv]; exact hg.2.symm⟩
  refine fair_of_dual S ⟨n0, hn0S, hn01⟩ fun F hF => ?_
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  let E : G → ℚ := fun g => F {g, g⁻¹}
  let N := univ.filter fun g => g ∈ steps (S : Set G) ∧ φ g = 1
  set Y := ∑ k ∈ univ.erase (0 : ZMod q), E (zpw c k) with hY
  -- the steps are those of the kernel and the powers of `c`
  have htot : ∑ c ∈ colours S, (c.card : ℚ) * F c = ∑ g ∈ N, E g + Y := by
    rw [sum_card_colours, ← sum_filter_add_sum_filter_not _ fun g => φ g = 1, filter_filter]
    congr 1
    rw [hY, ← sum_image (f := E) fun k _ k' _ hk => zpw_inj hco hk]
    refine sum_congr ?_ fun _ _ => rfl
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
    constructor
    · rintro ⟨⟨hg1, hg⟩, hgφ⟩
      have hgH : g ∈ H := by
        rcases hg with hg | hg
        · exact hSH g hg hgφ
        · exact inv_mem_iff.1 (hSH _ hg (by rwa [map_inv, Ne, inv_eq_one]))
      rw [← hcz, ← mem_powers_iff_mem_zpowers] at hgH
      obtain ⟨k, rfl⟩ := hgH
      have e : zpw c (k : ZMod q) = c ^ k := by
        rw [zpw, ZMod.val_natCast, ← pow_eq_pow_mod _ hcq]
      exact ⟨k, fun h0 => hg1 (by simp only [← e, h0, zpw_zero]), e⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hcS k hk, hHker _ (hzH k) (hz1 k hk)⟩
  -- there are between `2` and `p - 1` steps in the kernel
  have hn0N : n0 ∈ N := mem_filter.2 ⟨mem_univ _, ⟨hn01, Or.inl hn0S⟩, hn0⟩
  have hN2 : (2 : ℚ) ≤ N.card := by
    have h1 : ({n0, n0⁻¹} : Finset G) ⊆ N := by
      intro g hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hn0N
      · exact mem_filter.2 ⟨mem_univ _, hinv ⟨hn01, Or.inl hn0S⟩, by rw [map_inv, hn0, inv_one]⟩
    have h2 := card_le_card h1
    rw [card_pair (h.ne_inv hp (by omega) (by omega) hn01)] at h2
    exact_mod_cast h2
  have hNp : (N.card : ℚ) + 1 ≤ p := by
    have h1 : (insert 1 N).card ≤ Nat.card φ.ker := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, MonoidHom.mem_ker.2 ?_⟩
      rcases mem_insert.1 hg with rfl | hg
      · exact map_one φ
      · exact (mem_filter.1 hg).2.2
    rw [card_insert_of_notMem fun h1 => (mem_filter.1 h1).2.1.1 rfl, h.card_ker] at h1
    exact_mod_cast h1
  have hq' : (3 : ℚ) < q := by exact_mod_cast hq3
  have hqp' : (q : ℚ) < p := by exact_mod_cast hqp
  -- the paths that walk the cosets of the kernel
  have hker : ∀ n ∈ N, (q * (p - 1) : ℚ) * E n + Y ≤ 0 := by
    intro n hnN
    obtain ⟨-, hnS, hn⟩ := mem_filter.1 hnN
    have h1 : ∀ k ∈ univ.erase (0 : ZMod q),
        (q * (p - 1) : ℚ) * E n + (q - 1) * E (zpw c k) ≤ 0 := by
      intro k hk
      have hk0 := (mem_erase.1 hk).1
      obtain ⟨w, hw, hcnt⟩ := h.exists_path_ker hp (Γ := steps (S : Set G)) hn hnS.1
        (hHker _ (hzH k) (hz1 k hk0)) hnS (hcS k hk0)
      have hcol : ∀ g ∈ steps (S : Set G), ({g, g⁻¹} : Finset G) ∈ colours S := by
        intro g hg
        rcases hg.2 with h2 | h2
        · exact mem_colours.2 ⟨_, h2, hg.1, rfl⟩
        · exact mem_colours.2 ⟨_, h2, inv_ne_one.2 hg.1, by rw [inv_inv, pair_comm]⟩
      have h1 := hno w hw
      rwa [sum_colours_two S F n (zpw c k) (q * (p - 1)) (q - 1) _ (hcol _ hnS) (hcol _ (hcS k hk0))
        fun x _ => by
          rw [hcnt x]; push_cast [Nat.cast_sub hq.1.pos, Nat.cast_sub hp.pos]; ring] at h1
    have h2 := sum_nonpos h1
    rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub hq.1.pos, ← mul_sum, Nat.cast_one, ← mul_add] at h2
    exact nonpos_of_mul_nonpos_right h2 (by linarith)
  -- the paths of the webs
  have hwebs : ∀ n ∈ N, 0 ≤ Y → 2 * E n + Y ≤ 0 := by
    intro n hnN hY0
    obtain ⟨-, hnS, hn⟩ := mem_filter.1 hnN
    obtain ⟨r, hr1, hrq, hconj⟩ := h.exists_conj hp hn hnS.1 hc
    obtain ⟨W, _, hW, hν⟩ := hweb r hr1 hrq
    obtain ⟨x, l, hT⟩ := hW.exists_tour hp.one_lt
    obtain ⟨w, hw, hle⟩ := h.exists_path_web hp hq3 hn hnS.1 hc hnS hcS hconj hν hT F
    have h1 := hle.trans (hno w hw)
    set ν := W.edgeSet.ncard
    have hpν : (p : ℚ) ≤ ν := by
      have h2 : (univ : Finset (ZMod p)) ⊆ (range ν).image x := fun a _ => by
        obtain ⟨i, hi, hia⟩ := hT.surj a
        exact mem_image.2 ⟨i, mem_range.2 hi, hia⟩
      have h3 := (card_le_card h2).trans card_image_le
      rw [card_univ, ZMod.card, card_range] at h3
      exact_mod_cast h3
    have hνq : (ν * (q + 1) : ℚ) ≤ 2 * (p * q) := by exact_mod_cast hν
    have h4 : (ν / 2 : ℚ) ≤ (p * q - ν) / (q - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hY0
    change (ν - 1 : ℚ) * E n + _ * Y ≤ 0 at h1
    have h6 : (ν - 1 : ℚ) * (2 * E n + Y) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h6 (by linarith)
  rw [htot] at hF
  rcases le_or_gt 0 Y with hY0 | hY0
  · have h1 := sum_nonpos fun n hn => hwebs n hn hY0
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_right hN2 hY0
    linarith
  · have h1 := sum_nonpos hker
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 : (N.card - q * (p - 1) : ℚ) * Y ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hY0.le
    have h3 : (0 : ℚ) < q * (p - 1) * (∑ g ∈ N, E g + Y) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hF
    linarith

end Lift

/-- **The whole line, given webs.** Let `G` be a non-abelian group of order `p q`, `3 < q < p`
primes, `H` a subgroup of order `q` and `S` a set that generates `G`, whose elements of order `q` all
lie in `H` and are, up to inverses, all the elements of `H` but `1`. If for every `t ≠ 1` modulo `p`
with `t ^ q = 1` there is a web on `ℤ/p` with at most `2 p q / (q + 1)` edges, then `mulCayley S` has
a nonempty list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_pq_of_web {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    [NeZero p] (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq3 : 3 < q) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, orderOf s = q → s ∈ H)
    (hHS : ∀ g ∈ H, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S)
    (hweb : ∀ t : ZMod p, t ≠ 1 → t ^ q = 1 → ∃ (W : SimpleGraph (ZMod p)) (_ : DecidableRel W.Adj),
      IsWeb q t W ∧ W.edgeSet.ncard * (q + 1) ≤ 2 * (p * q)) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  obtain ⟨φ, h⟩ := exists_isPQ hp hqp hG hnc
  have hSH' : ∀ s ∈ S, φ s ≠ 1 → s ∈ H := fun s hs h1 => hSH s hs
    (orderOf_eq_prime (h.pow_eq_one h1) fun h2 => h1 (by rw [h2, map_one]))
  refine h.fair_of_web hp hqp hq3 hweb S H hH hSH' hHS ?_
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have h1 : H = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le H).2 fun s hs => by
    by_cases h2 : φ s = 1
    · rw [hcon s hs h2]; exact H.one_mem
    · exact hSH' s hs h2)
  rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, hG] at hH
  nlinarith [hq.pos, hp.two_le]

/-! ### An example -/

/-- The cycle `0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8` on `ℤ/11`: what comes after each residue. -/
def nextEleven (a : ZMod 11) : ZMod 11 := [1, 3, 4, 2, 5, 7, 9, 6, 0, 10, 8].getD a.val 0

/-- The graph of the cycle `nextEleven`. -/
def webEleven : SimpleGraph (ZMod 11) := SimpleGraph.fromRel fun a b => b = nextEleven a

instance : DecidableRel webEleven.Adj := by unfold webEleven; infer_instance

/-- A web for `p = 11` and `q = 5`: a single cycle, of `11 ≤ 2 · 55 / 6` edges. -/
theorem isWeb_eleven (t : ZMod 11) (ht : t ≠ 1) (ht5 : t ^ 5 = 1) :
    IsWeb 5 t webEleven ∧ webEleven.edgeSet.ncard * (5 + 1) ≤ 2 * (11 * 5) := by
  have h1 : ∀ t : ZMod 11, t ≠ 1 → t ^ 5 = 1 → ∀ a b, webEleven.Adj a b →
      ∃ k : ZMod 5, b = a + t ^ k.val ∨ b = a - t ^ k.val := by decide +kernel
  have h2 : ∀ t : ZMod 11, t ≠ 1 → t ^ 5 = 1 → ∀ (a : ZMod 11) (k : ZMod 5),
      ¬ (webEleven.Adj a (a + t ^ k.val) ∧ webEleven.Adj a (a - t ^ k.val)) := by decide +kernel
  have h3 : ∀ a, webEleven.degree a = 2 ∨ webEleven.degree a = 4 := by decide +kernel
  refine ⟨⟨h1 t ht ht5, h2 t ht ht5, ?_, h3⟩, ?_⟩
  · have hadj : ∀ b, webEleven.Adj b (nextEleven b) := by decide +kernel
    have h : ∀ a, webEleven.Reachable 0 (nextEleven^[a] 0) := by
      intro a
      induction a with
      | zero => exact .refl _
      | succ a ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hadj _).reachable
    have hs : ∀ b : ZMod 11, ∃ a : Fin 11, nextEleven^[a] 0 = b := by decide +kernel
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨0, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hs b
    exact h a
  · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide +kernel

end FairOrderPQ
