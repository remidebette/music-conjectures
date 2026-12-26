module

public import MusicConjectures.Chords.BCITwelveCycles
public import MusicConjectures.Chords.BCICyclicStepSylow
public import TauCeti.GroupTheory.Perm.Jordan
public import Mathlib.Tactic.NormNum.Prime

/-!
# What the finite check on 12 points proves

`exists_isCycle_pow`: let `v ≠ 1` be a permutation of the points `0, …, 11` with `v ^ 3 = 1` that
fixes 0, 1 and 11. Then some power of the product of `v` or `v⁻¹` and a reflection is one cycle, of
length 2, 3, 5 or 7. The *reflection* `i` sends `j ≤ 10` to `i - j` modulo 11 and fixes 11.

`BCITwelveCycles.lean` does the check on numbers in base 16. Here the numbers are read as
permutations (`Twelve.Codes`), and the list of the check is shown to have every `v`
(`Twelve.test_of_sweepInv`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

namespace Twelve

/-! ### From numbers to permutations -/

/-- The image of `i` as a number; `0` for `i ≥ 12`. -/
def val (v : Equiv.Perm (Fin 12)) (i : ℕ) : ℕ := if h : i < 12 then (v ⟨i, h⟩).val else 0

theorem val_lt (v : Equiv.Perm (Fin 12)) (i : ℕ) : val v i < 12 := by
  unfold val; split <;> omega

theorem val_mul (v w : Equiv.Perm (Fin 12)) {i : ℕ} (hi : i < 12) :
    val (v * w) i = val v (val w i) := by
  simp [val, hi]

theorem val_one {i : ℕ} (hi : i < 12) : val 1 i = i := by simp [val, hi]

theorem val_inj (v : Equiv.Perm (Fin 12)) {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (h : val v i = val v j) : i = j := by
  simp only [val, hi, hj, dite_true] at h
  exact congrArg Fin.val (v.injective (Fin.ext h))

/-- The part of the number that writes `v` for the points of `l`. -/
def part (v : Equiv.Perm (Fin 12)) (l : List ℕ) : ℕ := (l.map fun i => val v i * 16 ^ i).sum

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

theorem put_eq (c a x : ℕ) : put c a x = c + x * 16 ^ a := rfl

theorem part_erase (v : Equiv.Perm (Fin 12)) {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    val v x * 16 ^ x + part v (l.erase x) = part v l :=
  List.sum_map_erase (fun i => val v i * 16 ^ i) hx

/-- What the first cycle of a map of order 3 looks like, and what is left. -/
theorem first_cycle {v : Equiv.Perm (Fin 12)} (h3 : v ^ 3 = 1) {a : ℕ} {l : List ℕ}
    (hnd : (a :: l).Nodup) (hlt : ∀ i ∈ a :: l, i < 12) (hcl : ∀ i ∈ a :: l, val v i ∈ a :: l)
    (hne : val v a ≠ a) :
    val v a ∈ l ∧ val v (val v a) ∈ l.erase (val v a) ∧ val v (val v (val v a)) = a ∧
      ∀ i ∈ (l.erase (val v a)).erase (val v (val v a)),
        val v i ∈ (l.erase (val v a)).erase (val v (val v a)) := by
  have ha := hlt a (by simp)
  have hx : val v a ∈ l := (List.mem_cons.1 (hcl a (by simp))).resolve_left hne
  have hxl := hlt _ (List.mem_cons_of_mem a hx)
  have hy3 : val v (val v (val v a)) = a := by
    have h := val_one ha
    rw [← h3, pow_succ, pow_two, val_mul _ _ ha, val_mul _ _ hxl] at h
    exact h
  have hyx : val v (val v a) ≠ val v a := fun h => hne (val_inj v hxl ha h)
  have hya : val v (val v a) ≠ a := fun h => hne (by rw [h] at hy3; exact hy3)
  have hy : val v (val v a) ∈ l :=
    (List.mem_cons.1 (hcl _ (List.mem_cons_of_mem a hx))).resolve_left hya
  have hyl := hlt _ (List.mem_cons_of_mem a hy)
  obtain ⟨hal, hnl⟩ := List.nodup_cons.1 hnd
  refine ⟨hx, (hnl.mem_erase_iff).2 ⟨hyx, hy⟩, hy3, fun i hi => ?_⟩
  rw [(hnl.erase _).mem_erase_iff, hnl.mem_erase_iff] at hi ⊢
  obtain ⟨h1, h2, h4⟩ := hi
  have hil := hlt i (List.mem_cons_of_mem a h4)
  refine ⟨fun h => h2 (val_inj v hil hxl h), fun h => ?_, ?_⟩
  · exact hal (val_inj v hil ha h ▸ h4)
  · exact (List.mem_cons.1 (hcl i (List.mem_cons_of_mem a h4))).resolve_left fun h =>
      h1 (val_inj v hil hyl (h.trans hy3.symm))

/-- A fixed first point, and what is left. -/
theorem first_fixed {v : Equiv.Perm (Fin 12)} {a : ℕ} {l : List ℕ}
    (hnd : (a :: l).Nodup) (hlt : ∀ i ∈ a :: l, i < 12) (hcl : ∀ i ∈ a :: l, val v i ∈ a :: l)
    (he : val v a = a) : ∀ i ∈ l, val v i ∈ l := fun i hi =>
  (List.mem_cons.1 (hcl i (List.mem_cons_of_mem a hi))).resolve_left fun h =>
    (List.nodup_cons.1 hnd).1
      (val_inj v (hlt i (List.mem_cons_of_mem a hi)) (hlt a (by simp)) (h.trans he.symm) ▸ hi)

theorem nodup_rest {a x y : ℕ} {l : List ℕ} (hnd : (a :: l).Nodup) (hlt : ∀ i ∈ a :: l, i < 12) :
    ((l.erase x).erase y).Nodup ∧ ∀ i ∈ (l.erase x).erase y, i < 12 :=
  ⟨((List.nodup_cons.1 hnd).2.erase _).erase _, fun i hi =>
    hlt i (List.mem_cons_of_mem a (List.mem_of_mem_erase (List.mem_of_mem_erase hi)))⟩

theorem part_cycle {v : Equiv.Perm (Fin 12)} {a : ℕ} {l : List ℕ} (c : ℕ) (hx : val v a ∈ l)
    (hy : val v (val v a) ∈ l.erase (val v a)) (h3 : val v (val v (val v a)) = a) :
    put (put (put c a (val v a)) (val v a) (val v (val v a))) (val v (val v a)) a +
      part v ((l.erase (val v a)).erase (val v (val v a))) = c + part v (a :: l) := by
  have h1 := part_erase v hx
  have h2 := part_erase v hy
  have h4 : part v (a :: l) = val v a * 16 ^ a + part v l := rfl
  rw [h3] at h2
  rw [put_eq, put_eq, put_eq, h4, ← h1, ← h2]
  ring

theorem test_of_sweep {v : Equiv.Perm (Fin 12)} (h3 : v ^ 3 = 1) :
    ∀ (n : ℕ) (l : List ℕ) (c : ℕ), l.Nodup → (∀ i ∈ l, i < 12) → (∀ i ∈ l, val v i ∈ l) →
      sweep n l c = true → test (c + part v l) = true := by
  intro n
  induction n with
  | zero =>
    rintro (_ | ⟨a, l⟩) c _ _ _ h
    · exact h
    · simp [sweep] at h
  | succ n ih =>
    rintro (_ | ⟨a, l⟩) c hnd hlt hcl h
    · exact h
    simp only [sweep, Bool.and_eq_true, List.all_eq_true, force_eq] at h
    by_cases he : val v a = a
    · have h1 := ih l _ (List.nodup_cons.1 hnd).2 (fun i hi => hlt i (List.mem_cons_of_mem a hi))
        (first_fixed hnd hlt hcl he) h.1
      have h4 : part v (a :: l) = val v a * 16 ^ a + part v l := rfl
      rw [he] at h4
      rwa [put_eq, add_assoc, ← h4] at h1
    · obtain ⟨hx, hy, h4, hcl'⟩ := first_cycle h3 hnd hlt hcl he
      have h1 := ih _ _ (nodup_rest hnd hlt).1 (nodup_rest hnd hlt).2 hcl' (h.2 _ hx _ hy)
      rwa [part_cycle c hx hy h4] at h1

theorem test_of_sweepInv {v : Equiv.Perm (Fin 12)} (h3 : v ^ 3 = 1) :
    ∀ (n : ℕ) (l : List ℕ) (c : ℕ), l.Nodup → (∀ i ∈ l, i < 12) → (∀ i ∈ l, val v i ∈ l) →
      sweepInv n l c = true → (∀ i ∈ l, val v i = i) ∨
        test (c + part v l) = true ∨ test (c + part v⁻¹ l) = true := by
  intro n
  induction n with
  | zero =>
    rintro (_ | ⟨a, l⟩) c _ _ _ h
    · exact .inl (by simp)
    · simp [sweepInv] at h
  | succ n ih =>
    rintro (_ | ⟨a, l⟩) c hnd hlt hcl h
    · exact .inl (by simp)
    simp only [sweepInv, Bool.and_eq_true, List.all_eq_true, force_eq, Bool.or_eq_true] at h
    have ha := hlt a (by simp)
    have hv2 : v⁻¹ = v * v :=
      inv_eq_of_mul_eq_one_right (by rw [← h3, pow_succ, pow_two, mul_assoc])
    have hinv : ∀ i, i < 12 → val v⁻¹ i = val v (val v i) := fun i hi => by rw [hv2, val_mul _ _ hi]
    by_cases he : val v a = a
    · have h4 : ∀ w : Equiv.Perm (Fin 12), val w a = a →
          put c a a + part w l = c + part w (a :: l) :=
        fun w hw => by
          have : part w (a :: l) = val w a * 16 ^ a + part w l := rfl
          rw [put_eq, this, hw, add_assoc]
      have h5 := ih l _ (List.nodup_cons.1 hnd).2 (fun i hi => hlt i (List.mem_cons_of_mem a hi))
        (first_fixed hnd hlt hcl he) h.1
      rw [h4 v he, h4 v⁻¹ (by rw [hinv a ha, he, he])] at h5
      exact h5.imp_left fun h6 => List.forall_mem_cons.2 ⟨he, h6⟩
    · refine .inr ?_
      -- the case of a first cycle in increasing order
      have key : ∀ w : Equiv.Perm (Fin 12), w ^ 3 = 1 → (∀ i ∈ a :: l, val w i ∈ a :: l) →
          val w a ≠ a → val w a ≤ val w (val w a) → test (c + part w (a :: l)) = true := by
        intro w hw hclw hne hle
        obtain ⟨hx, hy, h4, hcl'⟩ := first_cycle hw hnd hlt hclw hne
        have h5 := (h.2 _ hx _ hy).resolve_left fun h6 =>
          absurd (Nat.blt_eq ▸ h6 : _ < _) (not_lt.2 hle)
        have h1 := test_of_sweep hw n _ _ (nodup_rest hnd hlt).1 (nodup_rest hnd hlt).2 hcl' h5
        rwa [part_cycle c hx hy h4] at h1
      rcases le_total (val v a) (val v (val v a)) with hle | hle
      · exact .inl (key v h3 hcl he hle)
      · obtain ⟨hx, hy, h4, -⟩ := first_cycle h3 hnd hlt hcl he
        have hy' : val v (val v a) < 12 := val_lt _ _
        refine .inr (key v⁻¹ (by rw [inv_pow, h3, inv_one]) (fun i hi => ?_) ?_ ?_)
        · rw [hinv i (hlt i hi)]; exact hcl _ (hcl i hi)
        · rw [hinv a ha]
          intro h5
          rw [h5] at h4
          exact he h4
        · rw [hinv a ha, hinv _ hy', h4]
          exact hle

/-- The number `c` writes the permutation `v`. -/
def Codes (c : ℕ) (v : Equiv.Perm (Fin 12)) : Prop := ∀ j : Fin 12, ap c j.val = (v j).val

theorem part_range_succ (v : Equiv.Perm (Fin 12)) (n : ℕ) :
    part v (List.range (n + 1)) = part v (List.range n) + val v n * 16 ^ n := by
  simp [part, List.range_succ]

theorem part_range_lt (v : Equiv.Perm (Fin 12)) (n : ℕ) : part v (List.range n) < 16 ^ n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [part_range_succ, pow_succ]
    have h := Nat.mul_le_mul_right (16 ^ n) (Nat.le_sub_one_of_lt ((val_lt v n).trans_le
      (by norm_num : 12 ≤ 16)))
    omega

theorem part_range_digit (v : Equiv.Perm (Fin 12)) {n j : ℕ} (hj : j < n) :
    part v (List.range n) / 16 ^ j % 16 = val v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [part_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [← ih h, show val v (j + k + 1) * 16 ^ (j + k + 1) =
        16 ^ j * (16 * (val v (j + k + 1) * 16 ^ k)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (part_range_lt v j),
        Nat.zero_add, Nat.mod_eq_of_lt ((val_lt v j).trans (by norm_num))]

theorem codes_part (v : Equiv.Perm (Fin 12)) : Codes (part v (List.range 12)) v := by
  intro j
  have e : (v j).val = val v j.val := by simp [val]
  rw [e]
  exact part_range_digit v j.isLt

theorem itr_eq {c r : ℕ} {v s : Equiv.Perm (Fin 12)} (hc : Codes c v) (hr : Codes r s) (k : ℕ)
    (j : Fin 12) : itr c r k j.val = (((v * s) ^ k) j).val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [itr, ih, hr, hc, pow_succ']; rfl

theorem card_of_moves {c r : ℕ} {v s : Equiv.Perm (Fin 12)} (hc : Codes c v) (hr : Codes r s)
    (k : ℕ) : ∀ m b, m ≤ 12 → moves c r k m b = true →
      (Finset.univ.filter fun j : Fin 12 => j.val < m ∧ ((v * s) ^ k) j ≠ j).card = b := by
  intro m
  induction m with
  | zero =>
    rintro (_ | b) _ h
    · simp
    · simp [moves] at h
  | succ m ih =>
    intro b hm h
    have e := itr_eq hc hr k ⟨m, hm⟩
    simp only at e
    have hfix : Nat.beq (itr c r k m) m = true ↔ ((v * s) ^ k) ⟨m, hm⟩ = ⟨m, hm⟩ := by
      rw [e, Nat.beq_eq, Fin.ext_iff]
    by_cases hf : ((v * s) ^ k) ⟨m, hm⟩ = ⟨m, hm⟩
    · have e1 : (Finset.univ.filter fun j : Fin 12 => j.val < m + 1 ∧ ((v * s) ^ k) j ≠ j) =
          Finset.univ.filter fun j : Fin 12 => j.val < m ∧ ((v * s) ^ k) j ≠ j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hj => ⟨fun h1 => ?_, fun h1 => by omega⟩
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) fun h2 => hj ?_
        rwa [show j = ⟨m, hm⟩ from Fin.ext h2]
      rw [e1]
      refine ih b (by omega) ?_
      cases b with
      | zero => simp only [moves, Bool.and_eq_true] at h; exact h.2
      | succ b => simpa only [moves, hfix.2 hf, Bool.cond_true] using h
    · have e1 : (Finset.univ.filter fun j : Fin 12 => j.val < m + 1 ∧ ((v * s) ^ k) j ≠ j) =
          insert ⟨m, hm⟩
            (Finset.univ.filter fun j : Fin 12 => j.val < m ∧ ((v * s) ^ k) j ≠ j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
          · exact .inr ⟨h3, h2⟩
          · exact .inl (Fin.ext h3)
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self m, hf⟩
          · exact ⟨by omega, h2⟩
      rw [e1, Finset.card_insert_of_notMem (by simp)]
      have hf' : Nat.beq (itr c r k m) m = false := by
        rw [← Bool.not_eq_true, hfix]; exact hf
      cases b with
      | zero => simp [moves, hf'] at h
      | succ b =>
        rw [ih b (by omega) (by simpa only [moves, hf', Bool.cond_false] using h)]

theorem part_split (w : Equiv.Perm (Fin 12)) (e0 : w 0 = 0) (e1 : w 1 = 1) (e11 : w 11 = 11)
    {c : ℕ} (hc : c = 1 * 16 ^ 1 + 11 * 16 ^ 11) :
    c + part w [2, 3, 4, 5, 6, 7, 8, 9, 10] = part w (List.range 12) := by
  have a0 : val w 0 = 0 := congrArg Fin.val e0
  have a1 : val w 1 = 1 := congrArg Fin.val e1
  have a11 : val w 11 = 11 := congrArg Fin.val e11
  have hr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  -- the powers of 16 are made opaque: the kernel must not compute with them
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ i, 16 ^ i = g i := ⟨_, fun _ => rfl⟩
  rw [hg, hg] at hc
  have h : ∀ l, part w l = (l.map fun i => val w i * g i).sum := fun l => by simp only [part, hg]
  rw [h, h, hr, hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a0, a1, a11]
  ring

end Twelve

/-- The reflection `j ↦ i - j` modulo 11, which fixes the point 11. -/
def reflection (i : Fin 11) : Equiv.Perm (Fin 12) :=
  Function.Involutive.toPerm
    (fun j => if j = 11 then 11 else ⟨(i.val + 11 - j.val) % 11, by omega⟩) (by
      unfold Function.Involutive; decide +revert)

theorem Twelve.table_spec : ∀ t ∈ Twelve.table, (t.2.2 = 2 ∨ t.2.2 = 3 ∨ t.2.2 = 5 ∨ t.2.2 = 7) ∧
    ∃ i, ∀ j : Fin 12, Twelve.ap t.1 j.val = (reflection i j).val := by
  decide +kernel

theorem Twelve.exists_isCycle_of_test (w : Equiv.Perm (Fin 12))
    (ht : Twelve.test (Twelve.part w (List.range 12)) = true) :
    ∃ (i : Fin 11) (k p : ℕ), p.Prime ∧ p ≤ 7 ∧
      ((w * reflection i) ^ k).IsCycle ∧ ((w * reflection i) ^ k).supportFinset.card = p := by
  rw [Twelve.test, List.any_eq_true] at ht
  obtain ⟨⟨r, k, p⟩, hmem, ht⟩ := ht
  obtain ⟨hp, i, hi⟩ := Twelve.table_spec _ hmem
  simp only [Twelve.isCyc, Bool.and_eq_true] at ht hp hi
  have hc := Twelve.codes_part w
  have c1 := Twelve.card_of_moves hc hi k 12 p le_rfl ht.1
  have c2 := Twelve.card_of_moves hc hi (k * p) 12 0 le_rfl ht.2
  have hp' : p.Prime ∧ p ≤ 7 := by
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hs : ((w * reflection i) ^ k).supportFinset.card = p := by
    rw [← c1]
    refine congrArg Finset.card (Finset.ext fun j => ?_)
    simp
  have hpow : ((w * reflection i) ^ k) ^ p = 1 := by
    rw [← pow_mul]
    refine Equiv.ext fun j => ?_
    by_contra h
    rw [Finset.card_eq_zero] at c2
    have : j ∈ (∅ : Finset (Fin 12)) := by rw [← c2]; simpa [j.2] using h
    simp at this
  have ho : orderOf ((w * reflection i) ^ k) = p := by
    have := Fact.mk hp'.1
    refine orderOf_eq_prime hpow fun h => ?_
    rw [h, supportFinset_one, Finset.card_empty] at hs
    exact hp'.1.ne_zero hs.symm
  refine ⟨i, k, p, hp'.1, hp'.2, isCycle_of_prime_order (ho.symm ▸ hp'.1) ?_, hs⟩
  rw [hs, ho]
  have := hp'.1.pos
  omega

/-- **The finite check.** `v ≠ 1` with `v ^ 3 = 1` fixes the points 0, 1 and 11; then some power of
the product of `v` or `v⁻¹` and a reflection is one cycle, of length 2, 3, 5 or 7. -/
theorem exists_isCycle_pow {v : Equiv.Perm (Fin 12)} (h0 : v 0 = 0) (h1 : v 1 = 1)
    (h11 : v 11 = 11) (h3 : v ^ 3 = 1) (hv : v ≠ 1) :
    ∃ w : Equiv.Perm (Fin 12), (w = v ∨ w = v⁻¹) ∧ ∃ (i : Fin 11) (k p : ℕ), p.Prime ∧ p ≤ 7 ∧
      ((w * reflection i) ^ k).IsCycle ∧ ((w * reflection i) ^ k).supportFinset.card = p := by
  have hcl : ∀ i ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10], Twelve.val v i ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by
    intro i hi
    have hi' : 2 ≤ i ∧ i ≤ 10 := by simp at hi; omega
    have hl := Twelve.val_lt v i
    have b0 : Twelve.val v i ≠ 0 := fun h => by
      have := Twelve.val_inj v (by omega : i < 12) (by omega : 0 < 12)
        (h.trans (congrArg Fin.val h0).symm)
      omega
    have b1 : Twelve.val v i ≠ 1 := fun h => by
      have := Twelve.val_inj v (by omega : i < 12) (by omega : 1 < 12)
        (h.trans (congrArg Fin.val h1).symm)
      omega
    have b11 : Twelve.val v i ≠ 11 := fun h => by
      have := Twelve.val_inj v (by omega : i < 12) (by omega : 11 < 12)
        (h.trans (congrArg Fin.val h11).symm)
      omega
    simp
    omega
  rcases Twelve.test_of_sweepInv h3 9 _ _ (by decide) (by decide) hcl Twelve.sweepInv_eq with
    h | h | h
  · refine (hv (Equiv.ext fun j => Fin.ext ?_)).elim
    have e : (v j).val = Twelve.val v j.val := by simp [Twelve.val]
    rw [Equiv.Perm.one_apply, e]
    by_cases hj : j.val ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10]
    · exact h _ hj
    · have : j = 0 ∨ j = 1 ∨ j = 11 := by simp at hj; omega
      rcases this with rfl | rfl | rfl
      exacts [congrArg Fin.val h0, congrArg Fin.val h1, congrArg Fin.val h11]
  · exact ⟨v, .inl rfl, Twelve.exists_isCycle_of_test v 
      (Twelve.part_split v h0 h1 h11 (c := 0xB00000000010) (by norm_num) ▸ h)⟩
  · exact ⟨v⁻¹, .inr rfl, Twelve.exists_isCycle_of_test v⁻¹
      (Twelve.part_split v⁻¹ (Equiv.Perm.inv_eq_iff_eq.2 h0.symm)
        (Equiv.Perm.inv_eq_iff_eq.2 h1.symm) (Equiv.Perm.inv_eq_iff_eq.2 h11.symm)
        (c := 0xB00000000010) (by norm_num) ▸ h)⟩

end OrbitCover.Squarefree
