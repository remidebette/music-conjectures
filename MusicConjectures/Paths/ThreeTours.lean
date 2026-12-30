module

public import MusicConjectures.Paths.EvenManyTours

/-!
# An even number of layers when the steps up make three tours

As in `EvenManyTours.lean`, each layer holds three Hamilton cycles, and the first gap is filled with
one edge of each. There the steps up are one tour; here they are three, one for each class of the
multiples of `s`, and the three edges have to join them.

* `exists_two`: two of the cycles have edges without a common end that join three classes. If not,
  take a step `d` that leaves the class. An edge of the step `d` from the first class to the
  second and one from the second to the third are in the same cycle when they do not touch, so
  all edges of the step `d` are in one cycle. Then an edge of another cycle does it.
* `exists_inside`: the third cycle has an edge between two places outside the class where the first
  two edges meet, away from their ends. If not, these places would be more than half of all
  places without an edge of the cycle between them. This needs 15 places.
* `round_of_three`: whatever this third edge is, one tour is left.
* **`isHamiltonDecomposableInto_of_layers_three_tours`**: a step `a` whose multiples have index 3,
  and six steps that generate a subgroup of even index. The graph splits into four Hamilton cycles
  if the index is 2 and the subgroup has 15 elements or more, or if it has 19 or more.

`isHamiltonDecomposableInto_of_layers_tours` is the part that does not depend on the number of
tours, and `isHamiltonDecomposableInto_of_layers_tours_gaps` the same with more gaps filled first.

The proof does not rest on any preprint. For two and four tours, `TwoTours.lean` and
`FourTours.lean` name one that has the same plan.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {C : Fin 3 → SimpleGraph T}

/-! ### Going up from one end to the next -/

section walk

variable {α : Type*} {f : T → α} {E : T → Prop}

/-- Nothing changes on the way to the next end. -/
theorem walk_eq (h : ∀ t, ¬ E t → f (t + s) = f t) (t : T) (n : ℕ)
    (hn : ∀ k < n, ¬ E (t + k • s)) : f (t + n • s) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, h _ (hn n (by omega)), ih fun k hk => hn k (by omega)]

/-- In a class with an end, the value is the value at some end. -/
theorem exists_end (h : ∀ t, ¬ E t → f (t + s) = f t) {t : T} (ht : ∃ k : ℕ, E (t + k • s)) :
    ∃ k : ℕ, E (t + k • s) ∧ f t = f (t + k • s) := by
  classical
  exact ⟨Nat.find ht, Nat.find_spec ht, (walk_eq h t _ fun k hk => Nat.find_min ht hk).symm⟩

/-- The first end after `a` is `b`, if the class has no other. -/
theorem walk_next (h : ∀ t, ¬ E t → f (t + s) = f t) {a b : T} (hab : a ≠ b) (hb : E b)
    (same : ∃ k : ℕ, b = a + k • s)
    (only : ∀ k : ℕ, E (a + k • s) → a + k • s = a ∨ a + k • s = b) :
    f (a + s) = f b := by
  classical
  obtain ⟨k, hk⟩ := same
  have k0 : k ≠ 0 := by rintro rfl; exact hab (by simpa using hk.symm)
  have step : ∀ j : ℕ, a + s + j • s = a + (j + 1) • s := fun j => by rw [succ_nsmul]; abel
  have ex : ∃ j : ℕ, E (a + s + j • s) :=
    ⟨k - 1, by rw [step, Nat.sub_add_cancel (by omega), ← hk]; exact hb⟩
  have e := walk_eq h (a + s) (Nat.find ex) fun j hj => Nat.find_min ex hj
  have hj := Nat.find_spec ex
  have least := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
  generalize Nat.find ex = j at e hj least
  rw [step] at hj e
  rcases only _ hj with h1 | h1
  · -- back at `a` without meeting `b`
    exfalso
    have z : (j + 1) • s = 0 := by simpa using h1
    have hk' : b = a + (k % (j + 1)) • s := by
      rw [hk]
      nth_rw 1 [← Nat.div_add_mod k (j + 1)]
      rw [add_nsmul, mul_comm, mul_nsmul', z, nsmul_zero, zero_add]
    have lt := Nat.mod_lt k (show 0 < j + 1 by omega)
    generalize k % (j + 1) = r at hk' lt
    rcases r with _ | r
    · exact hab (by simpa using hk'.symm)
    · exact least r (by omega) (by rw [step, ← hk']; exact hb)
  · rw [← e, h1]

end walk

/-! ### Three classes, one tour -/

section round

variable {α Q : Type*} {π : T → Q} (cls : ∀ t t', π t = π t' ↔ ∃ k : ℕ, t' = t + k • s) {f : T → α}
include cls

/-- A class with one end: the end does not matter. -/
theorem one_end {E : T → Prop} (h : ∀ t, ¬ E t → f (t + s) = f t) {a : T} (ha : E a)
    (only : ∀ t, E t → π t = π a → t = a) : f (a + s) = f a := by
  have up : ∀ k : ℕ, π (a + s + k • s) = π a := fun k =>
    ((cls _ _).2 ⟨k + 1, by rw [succ_nsmul]; abel⟩).symm
  obtain ⟨k, hk⟩ := (cls (a + s) a).1 (by simpa using up 0)
  obtain ⟨n, hn, e⟩ := exists_end h (t := a + s) ⟨k, hk ▸ ha⟩
  rw [e, only _ hn (up n)]

/-- A class with two ends. -/
theorem two_ends {E : T → Prop} (h : ∀ t, ¬ E t → f (t + s) = f t) {a a' : T} (ne : a ≠ a')
    (ha : E a) (ha' : E a') (k : π a = π a') (only : ∀ t, E t → π t = π a → t = a ∨ t = a') :
    f (a + s) = f a' ∧ f (a' + s) = f a := by
  have up : ∀ t (k : ℕ), π (t + k • s) = π t := fun t k => ((cls t _).2 ⟨k, rfl⟩).symm
  exact ⟨walk_next h ne ha' ((cls _ _).1 k) fun n hn => only _ hn (up _ _),
    walk_next h ne.symm ha ((cls _ _).1 k.symm) fun n hn =>
      (only _ hn ((up _ _).trans k.symm)).symm⟩

/-- The third edge `u w` in the class of `b`: no end matters. -/
theorem round_same {y b y' c u w : T} (k1 : π y' = π y) (k2 : π b ≠ π y)
    (k3 : π c ≠ π y) (k4 : π b ≠ π c) (uw : u ≠ w) (ku : π u = π b) (kw : π w = π b)
    (h : ∀ t, ¬ (t = y ∨ t = b ∨ t = y' ∨ t = c ∨ t = u ∨ t = w) → f (t + s) = f t)
    (d1 : f y = f b) (d1' : f (y + s) = f (b + s)) (d2 : f y' = f c)
    (d2' : f (y' + s) = f (c + s)) (e3 : f u = f w) (t : T) : f (t + s) = f t := by
  have fc : f (c + s) = f c := one_end cls h (by tauto) fun t ht k => by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd k.symm k3
    · exact absurd k k4
    · exact absurd (k.symm.trans k1) k3
    · rfl
    · exact absurd (ku.symm.trans k) k4
    · exact absurd (kw.symm.trans k) k4
  have fy' : f (y' + s) = f y' := by rw [d2', fc, d2]
  have h₁ : ∀ t, ¬ (t = y ∨ t = b ∨ t = u ∨ t = w) → f (t + s) = f t := fun t ht => by
    by_cases k : t = y'
    · rw [k, fy']
    · by_cases k' : t = c
      · rw [k', fc]
      · exact h t (by tauto)
  have fy : f (y + s) = f y := one_end cls h₁ (by tauto) fun t ht k => by
    rcases ht with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd k k2
    · exact absurd (ku.symm.trans k) k2
    · exact absurd (kw.symm.trans k) k2
  have fb : f (b + s) = f b := by rw [← d1', fy, d1]
  have h₂ : ∀ t, ¬ (t = u ∨ t = w) → f (t + s) = f t := fun t ht => by
    by_cases k : t = y
    · rw [k, fy]
    · by_cases k' : t = b
      · rw [k', fb]
      · exact h₁ t (by tauto)
  have := two_ends cls h₂ uw (by tauto) (by tauto) (ku.trans kw.symm) fun t ht _ => ht
  by_cases k : t = u
  · rw [k, this.1, e3]
  · by_cases k' : t = w
    · rw [k', this.2, e3]
    · exact h₂ t (by tauto)

/-- The third edge from the class of `b` to the class of `c`: no end matters. -/
theorem round_cross {x b x' c u w : T} (xx : x ≠ x') (bu : b ≠ u) (cw : c ≠ w) (hx : π x' = π x)
    (hb : π b ≠ π x) (hc : π c ≠ π x) (hbc : π b ≠ π c) (ku : π u = π b) (kw : π w = π c)
    (h : ∀ t, ¬ (t = x ∨ t = b ∨ t = x' ∨ t = c ∨ t = u ∨ t = w) → f (t + s) = f t)
    (e1 : f x = f b) (e1' : f (x + s) = f (b + s)) (e2 : f x' = f c)
    (e2' : f (x' + s) = f (c + s)) (e3 : f u = f w) (e3' : f (u + s) = f (w + s)) (t : T) :
    f (t + s) = f t := by
  obtain ⟨g1, g1'⟩ := two_ends cls h xx (by tauto) (by tauto) hx.symm fun t ht k => by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd k hb
    · exact Or.inr rfl
    · exact absurd k hc
    · exact absurd (ku.symm.trans k) hb
    · exact absurd (kw.symm.trans k) hc
  obtain ⟨g2, g2'⟩ := two_ends cls h bu (by tauto) (by tauto) ku.symm fun t ht k => by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd k.symm hb
    · exact Or.inl rfl
    · exact absurd (k.symm.trans hx) hb
    · exact absurd k.symm hbc
    · exact Or.inr rfl
    · exact absurd (k.symm.trans kw) hbc
  obtain ⟨g3, g3'⟩ := two_ends cls h cw (by tauto) (by tauto) kw.symm fun t ht k => by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd k.symm hc
    · exact absurd k hbc
    · exact absurd (k.symm.trans hx) hc
    · exact Or.inl rfl
    · exact absurd (ku.symm.trans k) hbc
    · exact Or.inr rfl
  have a1 : f x = f x' := by rw [e1, ← g2', e3', g3', ← e2]
  have a2 : f u = f x := by rw [← g2, ← e1', g1, a1]
  by_cases k : t = x ∨ t = b ∨ t = x' ∨ t = c ∨ t = u ∨ t = w
  · rcases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g1, a1]
    · rw [g2, a2, e1]
    · rw [g1', a1]
    · rw [g3, ← e3, a2, a1, e2]
    · rw [g2', ← e1, a2]
    · rw [g3', ← e2, ← a1, ← a2, e3]
  · exact h t k

/-- **One tour is left.** The classes of the multiples of `s` are the values of `π`. The first edge
goes from `x` to another class, the second from `x'`, in the class of `x`, to the third class, and
the third edge has both ends outside the class of `x`. -/
theorem round_of_three {x b x' c u w : T} (xx : x ≠ x') (uw : u ≠ w) (ub : u ≠ b) (uc : u ≠ c)
    (wb : w ≠ b) (wc : w ≠ c) (hx : π x' = π x) (hb : π b ≠ π x) (hc : π c ≠ π x)
    (hbc : π b ≠ π c) (hu : π u ≠ π x) (hw : π w ≠ π x)
    (cover : ∀ t, π t = π x ∨ π t = π b ∨ π t = π c)
    (h : ∀ t, t ∉ [x, b, x', c, u, w] → f (t + s) = f t) (e1 : f x = f b)
    (e1' : f (x + s) = f (b + s)) (e2 : f x' = f c) (e2' : f (x' + s) = f (c + s))
    (e3 : f u = f w) (e3' : f (u + s) = f (w + s)) (t t' : T) : f t = f t' := by
  have h0 : ∀ t, ¬ (t = x ∨ t = b ∨ t = x' ∨ t = c ∨ t = u ∨ t = w) → f (t + s) = f t :=
    fun t ht => h t (by simpa using ht)
  have free : ∀ t, f (t + s) = f t := by
    rcases (cover u).resolve_left hu with ku | ku <;>
      rcases (cover w).resolve_left hw with kw | kw
    · exact round_same cls hx hb hc hbc uw ku kw h0 e1 e1' e2 e2' e3
    · exact round_cross cls xx ub.symm wc.symm hx hb hc hbc ku kw h0 e1 e1' e2 e2' e3 e3'
    · exact round_cross cls xx wb.symm uc.symm hx hb hc hbc kw ku (fun t ht => h0 t (by tauto))
        e1 e1' e2 e2' e3.symm e3'.symm
    · exact round_same cls hx.symm (by rwa [hx]) (by rwa [hx]) hbc.symm uw ku kw
        (fun t ht => h0 t (by tauto)) e2 e2' e1 e1' e3
  have same : ∀ t t', π t = π t' → f t = f t' := fun t t' k => by
    obtain ⟨n, rfl⟩ := (cls _ _).1 k
    exact (walk_eq (E := fun _ => False) (fun t _ => free t) t n fun _ _ => id).symm
  have main : ∀ t, f t = f x := fun t => by
    rcases cover t with k | k | k
    · exact same _ _ k
    · exact (same _ _ k).trans e1.symm
    · exact (same _ _ k).trans (e2.symm.trans (same _ _ hx))
  exact (main t).trans (main t').symm

end round

/-! ### The three edges exist -/

section three

variable {S : AddSubgroup T} (three : S.index = 3)
include three

/-- A step that leaves a subgroup of index 3 goes round its three classes. -/
theorem classes_of_index_three {d : T} (hd : d ∉ S) :
    d + d + d ∈ S ∧ ∀ t, t ∈ S ∨ t - d ∈ S ∨ t + d ∈ S := by
  have h3 : d + d + d ∈ S := by
    have := S.nsmul_index_mem d
    rwa [three, show 3 • d = d + d + d by abel] at this
  refine ⟨h3, fun t => ?_⟩
  have card : Nat.card (T ⧸ S) = 3 := three
  have := Nat.finite_of_card_ne_zero (α := T ⧸ S) (by omega)
  have := Fintype.ofFinite (T ⧸ S)
  have hd' : (d : T ⧸ S) ≠ 0 := by rwa [ne_eq, QuotientAddGroup.eq_zero_iff]
  have := Fact.mk Nat.prime_three
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (mem_zmultiples_of_prime_card card hd' (g' := (t : T ⧸ S)))
  have hk' : t - k • d ∈ S := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, hk,
      sub_self]
  have red : ∀ j : ℤ, (3 * j) • d ∈ S := fun j => by
    rw [mul_comm, mul_zsmul, show (3 : ℤ) • d = d + d + d by abel]
    exact S.zsmul_mem h3 j
  have h4 := S.add_mem hk' (red (k / 3))
  have h5 : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  have h6 : t - (k % 3) • d ∈ S := by
    rw [show t - (k % 3) • d = t - k • d + (3 * (k / 3)) • d by
      nth_rw 2 [h5]; rw [add_zsmul]; abel]
    exact h4
  obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  · left; simpa [h] using h6
  · right; left; simpa [h] using h6
  · right; right
    rw [h] at h6
    have := S.add_mem h6 h3
    rwa [show t - (2 : ℤ) • d + (d + d + d) = t + d by abel] at this

omit three in
/-- A cycle through every place has an edge that leaves a proper subgroup. -/
theorem exists_leaving {D : SimpleGraph T} (conn : D.Connected) {d : T} (hd : d ∉ S) :
    ∃ v w, D.Adj v w ∧ w - v ∉ S := by
  by_contra no
  push Not at no
  have go : ∀ {a b : T}, D.Walk a b → b - a ∈ S := by
    intro a b p
    induction p with
    | nil => simp
    | cons h _ ih => simpa using S.add_mem ih (no _ _ h)
  obtain ⟨p⟩ := conn.preconnected 0 d
  exact hd (by simpa using go p)

/-- **Two edges that join three classes.** -/
theorem exists_two [Finite T] (size : 3 ≤ Nat.card S) (conn : ∀ r, (C r).Connected) {d : T}
    (hd : d ∉ S) (edge : ∀ t, ∃ r, (C r).Adj t (t + d)) :
    ∃ r r', r ≠ r' ∧ ∃ x b x' c : T, (C r).Adj x b ∧ (C r').Adj x' c ∧ x ≠ x' ∧ x' - x ∈ S ∧
      b - x ∉ S ∧ c - x ∉ S ∧ b - c ∉ S := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨h3, cover⟩ := classes_of_index_three three hd
  have h2 : d + d ∉ S := fun h => hd (by simpa using S.sub_mem h3 h)
  -- an element of `S` other than two given ones
  have other : ∀ a b : T, ∃ e ∈ S, e ≠ a ∧ e ≠ b := fun a b => by
    obtain ⟨e, he⟩ : ∃ e : S, (e : T) ∉ ({a, b} : Finset T) := by
      by_contra no
      push Not at no
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset S)) (t := {a, b})
        (fun e => (e : T)) (fun e _ => no e) (fun _ _ _ _ h => Subtype.ext h)
      have := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at *
      omega
    exact ⟨e, e.2, by simpa using he⟩
  by_contra no
  choose g hg using edge
  have key : ∀ t e, e ∈ S → e ≠ 0 → g t = g (t + d + e) := fun t e he e0 => by
    by_contra ne
    refine no ⟨g t, g (t + d + e), ne, t + d, t, t + d + e, t + d + e + d, (hg t).symm, hg _,
      by simpa using e0, by simpa using he, ?_, ?_, ?_⟩
    · rw [show t - (t + d) = -d by abel, neg_mem_iff]; exact hd
    · rw [show t + d + e + d - (t + d) = e + d by abel, S.add_mem_cancel_left he]; exact hd
    · rw [show t - (t + d + e + d) = -(e + (d + d)) by abel, neg_mem_iff,
        S.add_mem_cancel_left he]
      exact h2
  have cls : ∀ t e, e ∈ S → g (t + e) = g t := fun t e he => by
    obtain ⟨e', he', e0, e1⟩ := other 0 e
    rw [key t e' he' e0, key (t + e) (e' - e) (S.sub_mem he' he) (sub_ne_zero.2 e1)]
    congr 1
    abel
  have next : ∀ t, g (t + d) = g t := fun t => by
    obtain ⟨e, he, e0, -⟩ := other 0 0
    rw [key t e he e0, cls _ e he]
  have all : ∀ t, g t = g 0 := fun t => by
    rcases cover t with h | h | h
    · simpa using cls 0 t h
    · have h1 := cls d _ h
      rw [add_sub_cancel] at h1
      rw [h1]
      simpa using next 0
    · rw [← next t]
      simpa using cls 0 _ h
  -- an edge of another cycle
  obtain ⟨r, hr⟩ : ∃ r, r ≠ g 0 := exists_ne _
  have last : ∀ v w, (C r).Adj v w → w - v - d ∈ S → False := fun v w a h => by
    obtain ⟨e, he, e0, -⟩ := other 0 0
    refine no ⟨g 0, r, hr.symm, w + e, w + e + d, w, v, all (w + e) ▸ hg _, a.symm,
      by simpa using e0, ?_, by simpa using hd, ?_, ?_⟩
    · simpa using he
    · rw [show v - (w + e) = -((w - v - d) + e + d) by abel, neg_mem_iff,
        S.add_mem_cancel_left (S.add_mem h he)]
      exact hd
    · rw [show w + e + d - v = (w - v - d) + e + (d + d) by abel,
        S.add_mem_cancel_left (S.add_mem h he)]
      exact h2
  obtain ⟨v, w, a, out⟩ := exists_leaving (conn r) hd
  rcases (cover (w - v)).resolve_left out with h | h
  · exact last v w a h
  · refine last w v a.symm ?_
    rw [show v - w - d = -(w - v + d) by abel, neg_mem_iff]
    exact h

/-- **The third edge**: outside the class of `x`, and away from `b` and `c`. -/
theorem exists_inside [Finite T] (size : 5 ≤ Nat.card S) {D : SimpleGraph T}
    (deg : ∀ v, (D.neighborSet v).encard = 2) (x b c : T) :
    ∃ u w, D.Adj u w ∧ (u - x ∉ S ∧ u ≠ b ∧ u ≠ c) ∧ w - x ∉ S ∧ w ≠ b ∧ w ≠ c := by
  classical
  have := Fintype.ofFinite T
  by_contra no
  push Not at no
  let F : Finset T := (Finset.univ.filter fun t => t - x ∉ S) \ {b, c}
  have mem : ∀ t, t ∈ F ↔ t - x ∉ S ∧ t ≠ b ∧ t ≠ c := by simp [F]
  have half := (ThreeChords.two_mul_card_le deg (S := F) fun v hv w hw a =>
    ((mem w).1 hw).2.2 (no v w a ((mem v).1 hv) ((mem w).1 hw).1 ((mem w).1 hw).2.1)).1
  have c1 : (Finset.univ.filter fun t => t - x ∈ S).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij' (fun t ht => ⟨t - x, (Finset.mem_filter.1 ht).2⟩)
      (fun e _ => (e : T) + x) ?_ ?_ ?_ ?_ <;> simp
  have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T))
    fun t => t - x ∈ S
  have c3 := Finset.le_card_sdiff {b, c} (Finset.univ.filter fun t => t - x ∉ S)
  have c4 := Finset.card_le_two (a := b) (b := c)
  have c5 := S.index_mul_card
  rw [three, Nat.card_eq_fintype_card (α := T)] at c5
  rw [Finset.card_univ] at c2
  change _ ≤ F.card at c3
  omega

end three

/-- **The first gap filled** when the multiples of `s` have index 3. -/
theorem exists_state_of_index_three [Finite T] [DecidableEq T]
    (three : (AddSubgroup.zmultiples s).index = 3)
    (size : 5 ≤ Nat.card (AddSubgroup.zmultiples s)) (deg : ∀ r v, ((C r).neighborSet v).encard = 2)
    (conn : ∀ r, (C r).Connected) {d : T} (hd : d ∉ AddSubgroup.zmultiples s)
    (edge : ∀ t, ∃ r, (C r).Adj t (t + d)) (hm : 1 ≤ m) :
    ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1 := by
  obtain ⟨r, r', hr, x, b, x', c, a, a', xx, hx, hb, hc, hbc⟩ :=
    exists_two three (by omega) conn hd edge
  obtain ⟨r'', h1, h2⟩ := (by decide : ∀ r r' : Fin 3, ∃ r'', r ≠ r'' ∧ r' ≠ r'') r r'
  obtain ⟨u, w, a'', ⟨hu, ub, uc⟩, hw, wb, wc⟩ := exists_inside three size (deg r'') x b c
  set S := AddSubgroup.zmultiples s with hS
  let π : T → T ⧸ S := fun t => t
  have eq : ∀ t t', π t = π t' ↔ t - t' ∈ S := fun t t' => by
    rw [← neg_mem_iff, neg_sub, sub_eq_neg_add]
    exact QuotientAddGroup.eq
  have cls : ∀ t t', π t = π t' ↔ ∃ k : ℕ, t' = t + k • s := fun t t' => by
    rw [eq, ← neg_mem_iff, neg_sub, hS, ← mem_multiples_iff_mem_zmultiples,
      AddSubmonoid.mem_multiples_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have ne : ∀ {t t'}, t - x ∈ S → t' - x ∉ S → t ≠ t' := fun h h' k => h' (k ▸ h)
  have x0 : x - x ∈ S := by simp
  refine exists_state_of_three hr h1 h2 a a' a'' ?_ (fun f f0 e1 e1' e2 e2' e3 e3' =>
    round_of_three cls xx a''.ne ub uc wb wc ((eq _ _).2 hx) (mt (eq _ _).1 hb) (mt (eq _ _).1 hc)
      (mt (eq _ _).1 hbc) (mt (eq _ _).1 hu) (mt (eq _ _).1 hw) (fun t => ?_) f0 e1 e1' e2 e2' e3
      e3') hm
  · have bc : b ≠ c := fun k => hbc (by simp [k])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne x0 hb, xx, ne x0 hc, ne x0 hu, ne x0 hw⟩,
      ⟨(ne hx hb).symm, bc, ub.symm, wb.symm⟩, ⟨ne hx hc, ne hx hu, ne hx hw⟩,
      ⟨uc.symm, wc.symm⟩, a''.ne⟩
  · -- the classes of `x`, `b` and `c` are all of them
    rw [eq, eq, eq]
    obtain ⟨-, cover⟩ := classes_of_index_three three hb
    rcases cover (t - x) with h | h | h
    · exact Or.inl h
    · right; left
      rwa [show t - x - (b - x) = t - b by abel] at h
    · right; right
      -- `c - x` is in the class of `-(b - x)`
      have hc' : c - x + (b - x) ∈ S := by
        rcases cover (c - x) with k | k | k
        · exact absurd k hc
        · exfalso
          apply hbc
          rw [← neg_mem_iff]
          rwa [show c - x - (b - x) = -(b - c) by abel] at k
        · exact k
      have := S.sub_mem h hc'
      rwa [show t - x + (b - x) - (c - x + (b - x)) = t - c by abel] at this

/-! ### Groups -/

variable {A : Type u} [AddCommGroup A]

/-- If `a` and `H` generate the group, `a` generates the quotient. -/
theorem zmultiples_mk_eq_top {a : A} {H : AddSubgroup A}
    (gen : AddSubgroup.zmultiples a ⊔ H = ⊤) : AddSubgroup.zmultiples (a : A ⧸ H) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (gen ▸ AddSubgroup.mem_top t)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff z).2 hz, add_zero,
    QuotientAddGroup.mk_zsmul]
  exact AddSubgroup.zsmul_mem_zmultiples _ k

/-- The first multiple of `a` in `H` has the same index in `H` as `a` in the group, if `a` and `H`
generate the group. -/
theorem index_zmultiples_index_nsmul [Finite A] {a : A} {H : AddSubgroup A}
    (gen : AddSubgroup.zmultiples a ⊔ H = ⊤) (s : H) (hs : (s : A) = H.index • a) :
    (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
  have top := zmultiples_mk_eq_top gen
  have h1 : H.index ∣ addOrderOf a := by
    have := addOrderOf_map_dvd (QuotientAddGroup.mk' H) a
    rwa [QuotientAddGroup.mk'_apply, addOrderOf_eq_card_of_zmultiples_eq_top top] at this
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h2 : addOrderOf s * H.index = addOrderOf a := by
    rw [← AddSubgroup.addOrderOf_coe, hs, addOrderOf_nsmul_of_dvd h0 h1, Nat.div_mul_cancel h1]
  have h3 := (AddSubgroup.zmultiples s).index_mul_card
  have h4 := (AddSubgroup.zmultiples a).index_mul_card
  have h5 := H.index_mul_card
  rw [Nat.card_zmultiples] at h3 h4
  have h6 : 0 < addOrderOf a := addOrderOf_pos a
  refine Nat.eq_of_mul_eq_mul_right h6 ?_
  rw [h4, ← h5, ← h3, ← h2]
  ring

/-- **Layers with three cycles, whatever the number of tours** of the steps up, if the first `k`
gaps can be filled and an even number of gaps is left: `s` is the first multiple of `a` in `H`. -/
theorem isHamiltonDecomposableInto_of_layers_tours_gaps [Finite A] [DecidableEq A] {a : A}
    {L : Set A} {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤)
    {k : ℕ} (big : (AddSubgroup.zmultiples a).index < Nat.card H ∨ 2 ≤ k) (k1 : 1 ≤ k)
    (hk : k + 1 ≤ H.index) (even : Even (H.index - (k + 1)))
    (hN : H.index = k + 1 ∨ 19 ≤ Nat.card H)
    (first : ∀ s : H, (s : A) = H.index • a →
      (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index →
      ∀ C : Fin 3 → SimpleGraph H, (∀ r v, ((C r).neighborSet v).encard = 2) →
        (∀ r, (C r).Connected) → (∀ r r', r ≠ r' → Disjoint (C r) (C r')) →
          (∀ d ∈ {t : H | (t : A) ∈ L}, ∀ t, ∃ r, (C r).Adj t (t + d)) →
            ∀ m, k ≤ m → ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < k)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  have := Fintype.ofFinite H
  have hx : 2 ≤ H.index := by omega
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  have index : (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index := by
    refine index_zmultiples_index_nsmul ?_ s rfl
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure ht)⟩
  have s0 : s ≠ 0 ∨ 2 ≤ k := big.imp_left fun big s0 => by
    have size := (AddSubgroup.zmultiples s).index_mul_card
    rw [index, s0, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.card_bot] at size
    omega
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set h0 hH hg hx s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 three
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (h1 r)).2.2.1.2
  have conn : ∀ r, (C r).Connected := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (h1 r)).2.2.2
  have edge : ∀ d ∈ {t : H | (t : A) ∈ L}, ∀ t, ∃ r, (C r).Adj t (t + d) := fun d hd t => by
    rw [← iSup_adj, h3, ColourSwitch.circulantGraph_adj' (by simpa using h0)]
    exact Or.inr (by simpa using hd)
  have := isHamiltonDecomposableInto_of_first_gaps h1 (fun r r' h => h2 h) k1 hk even s0
    (first s rfl index C deg conn (fun r r' h => h2 h) edge)
    (hN.imp_right fun k => hasPaths_three deg (by rwa [← Nat.card_eq_fintype_card]))
  rwa [h3] at this

/-- **An even number of layers with three cycles, whatever the number of tours** of the steps up, if
the first gap can be filled. -/
theorem isHamiltonDecomposableInto_of_layers_tours [Finite A] [DecidableEq A] {a : A} {L : Set A}
    {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤)
    (big : (AddSubgroup.zmultiples a).index < Nat.card H) (even : Even H.index)
    (hN : H.index = 2 ∨ 19 ≤ Nat.card H)
    (first : ∀ s : H, (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index →
      ∀ C : Fin 3 → SimpleGraph H, (∀ r v, ((C r).neighborSet v).encard = 2) →
        (∀ r, (C r).Connected) → (∀ r r', r ≠ r' → Disjoint (C r) (C r')) →
          (∀ d ∈ {t : H | (t : A) ∈ L}, ∀ t, ∃ r, (C r).Adj t (t + d)) → ∀ m, 1 ≤ m →
            ∃ e σ, State C m ∅ e σ ∧ One (up m s) σ ∧ ∀ r g, e r g ≠ none ↔ g < 1)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  have h0' : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  exact isHamiltonDecomposableInto_of_layers_tours_gaps h0 hH hg (Or.inl big) le_rfl
    (by obtain ⟨k, hk⟩ := even; omega) (even.tsub even_two) hN (fun s _ => first s)
    three

/-- **Layers with three cycles, and a step that makes three tours**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_layers_three_tours [Finite A] {a : A} {L : Set A}
    {H : AddSubgroup A} (h0 : 0 ∉ L) (hH : AddSubgroup.closure L = H)
    (hg : AddSubgroup.closure (insert a L) = ⊤) (ha : (AddSubgroup.zmultiples a).index = 3)
    (even : Even H.index) (hN : 15 ≤ Nat.card H) (hN' : H.index = 2 ∨ 19 ≤ Nat.card H)
    (three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {t : H | (t : A) ∈ L}) 3) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a L)) 4 := by
  classical
  refine isHamiltonDecomposableInto_of_layers_tours h0 hH hg (by omega) even hN'
    (fun s index C deg conn _ edge m hm => ?_) three
  rw [ha] at index
  have size := (AddSubgroup.zmultiples s).index_mul_card
  rw [index] at size
  -- one of the steps leaves the multiples of `s`
  obtain ⟨d, dL, hd⟩ : ∃ d ∈ {t : H | (t : A) ∈ L}, d ∉ AddSubgroup.zmultiples s := by
    by_contra no
    push Not at no
    have : AddSubgroup.zmultiples s = ⊤ := by
      rw [eq_top_iff, ← closure_preimage hH, AddSubgroup.closure_le]
      exact no
    rw [this, AddSubgroup.index_top] at index
    omega
  exact exists_state_of_index_three index (by omega) deg conn hd (edge d dL) hm

end LayerStages
