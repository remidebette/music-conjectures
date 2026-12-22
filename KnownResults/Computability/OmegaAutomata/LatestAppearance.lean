module

public import KnownResults.Computability.OmegaAutomata.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# The latest appearance record turns a Muller condition into a parity condition

**`OmegaAutomata.parityWins_latestAppearance_iff`** (target 2.1 of the Tau Ceti roadmap 3371,
`notes/known/roadmap-3371/`). Keep a list `r k` of all the elements of a finite type, ordered by
their latest appearances in a sequence `s` (the most recent first): reading `s k` moves it to the
front. At time `k`, let `h` be the position of `s k` in `r k`, and give the priority `2 h + 2` if
the first `h + 1` entries of `r k` form a set in the family `F`, `2 h + 1` otherwise. Then the
largest priority seen infinitely often is even exactly when the set of elements seen infinitely
often belongs to `F`.

The proof, in our words: once the play has entered the set `I` of elements seen infinitely often
and has seen each of them again, the elements of `I` fill the first `|I|` places of the record
(`OmegaAutomata.LatestAppearance`), so every position read is below `|I|`; the element in place
`|I| - 1` stays there until it is read, which happens infinitely often, and then the first `|I|`
entries form `I`. So the largest priority seen infinitely often is `2 |I|` when `I ∈ F`, and
`2 |I| - 1` otherwise.

## Source

T. Wilke, *ω-Automata*, https://arxiv.org/abs/1609.03062, §4.5 p. 12 (the latest appearance
record), as the roadmap cites it; E. Grädel, *Logic and Games*, lecture notes, RWTH Aachen, summer 2009,
https://www.logic.rwth-aachen.de/files/LS/LS-chapter5.pdf, Lemma 3.39 and Theorem 3.40, p. 65
(there the *least* priority decides, here the *largest*, as in the roadmap). The statement is the roadmap's (Brett Koonce, Apache-2.0); the
proof is ours.
-/

@[expose] public section

open Filter

namespace OmegaAutomata

universe u

namespace LatestAppearance

variable {β : Type*} [DecidableEq β]

/-- An element is among the first `n` entries of a list exactly when it is in the list and its
first position is below `n`. -/
theorem mem_take_iff_idxOf {l : List β} {n : ℕ} {c : β} :
    c ∈ l.take n ↔ c ∈ l ∧ l.idxOf c < n := by
  have hl : l.idxOf c = (l.take n ++ l.drop n).idxOf c := by rw [List.take_append_drop]
  constructor
  · intro hc
    refine ⟨List.mem_of_mem_take hc, ?_⟩
    rw [hl, List.idxOf_append_of_mem hc]
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hc) (List.length_take_le _ _)
  · rintro ⟨hc, hlt⟩
    by_contra hn
    have h2 := List.idxOf_lt_length_of_mem hc
    rw [hl, List.idxOf_append] at hlt h2
    simp only [hn, ↓reduceIte, List.length_take] at hlt h2
    omega

/-- In a list without repetitions, the entries before a member `b` are `idxOf b` many. -/
theorem card_toFinset_take_idxOf {l : List β} (hl : l.Nodup) {b : β} (hb : b ∈ l) :
    (l.take (l.idxOf b)).toFinset.card = l.idxOf b := by
  rw [List.toFinset_card_of_nodup (hl.sublist (List.take_sublist _ _)), List.length_take,
    min_eq_left (List.idxOf_lt_length_of_mem hb).le]

/-- Moving a member `a` of a list without repetitions to the front: `a` goes to place `0`, the
entries before it move one place back, the others stay. -/
theorem idxOf_cons_erase {l : List β} (hl : l.Nodup) {a : β} (ha : a ∈ l) (b : β) :
    (a :: l.erase a).idxOf b =
      if b = a then 0 else if l.idxOf b < l.idxOf a then l.idxOf b + 1 else l.idxOf b := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have has : a ∉ s := fun h => List.disjoint_of_nodup_append hl h List.mem_cons_self
  rw [List.erase_append_right _ has, List.erase_cons_head]
  by_cases hba : b = a
  · subst hba; simp
  have e1 : (s ++ a :: t).idxOf a = s.length := by
    rw [List.idxOf_append]; simp [has]
  rw [e1, List.idxOf_cons_ne _ (Ne.symm hba)]
  simp only [hba, ↓reduceIte]
  by_cases hbs : b ∈ s
  · have h2 := List.idxOf_lt_length_of_mem hbs
    simp [List.idxOf_append, hbs, h2]
  · rw [List.idxOf_append, List.idxOf_append, List.idxOf_cons_ne _ (Ne.symm hba)]
    simp only [hbs, ↓reduceIte, Nat.succ_eq_add_one]
    split_ifs <;> omega

end LatestAppearance

open LatestAppearance

open Classical in
/-- **Target 2.1 of roadmap 3371.** Let `r k` list every element of the finite type `β` once,
in the order of their latest appearances in `s 0, …, s (k - 1)`, the most recent first, so that
`r (k + 1)` moves `s k` to the front of `r k`. Give time `k` the priority `2 * h + 2` or
`2 * h + 1`, where `h` is the position of `s k` in `r k`, according as the first `h + 1` entries
of `r k` form a set in `F` or not. Then the largest priority occurring infinitely often is even
exactly when the set of elements occurring infinitely often in `s` belongs to `F`. -/
theorem parityWins_latestAppearance_iff {β : Type u} [Finite β] [DecidableEq β]
    (F : Set (Set β)) (s : ℕ → β) (r : ℕ → List β) (hr₀ : (r 0).Nodup ∧ ∀ b, b ∈ r 0)
    (hr : ∀ k, r (k + 1) = s k :: (r k).erase (s k)) :
    ParityWins 0 (fun k ↦
        if {b | b ∈ (r k).take ((r k).idxOf (s k) + 1)} ∈ F then 2 * (r k).idxOf (s k) + 2
        else 2 * (r k).idxOf (s k) + 1) ↔
      {b | ∃ᶠ k in atTop, s k = b} ∈ F := by
  obtain ⟨I, hI⟩ : ∃ I : Set β, I = {b | ∃ᶠ k in atTop, s k = b} := ⟨_, rfl⟩
  have memI : ∀ b, b ∈ I ↔ ∃ᶠ k in atTop, s k = b := fun b => by rw [hI]; rfl
  rw [← hI]
  suffices H : ∀ c : ℕ → ℕ, (∀ k, c k =
      if {b | b ∈ (r k).take ((r k).idxOf (s k) + 1)} ∈ F then 2 * (r k).idxOf (s k) + 2
        else 2 * (r k).idxOf (s k) + 1) → (ParityWins 0 c ↔ I ∈ F) by
    exact H _ fun _ => rfl
  intro c hc
  have hfin : I.Finite := Set.toFinite I
  obtain ⟨M, hMdef⟩ : ∃ M, hfin.toFinset.card = M := ⟨_, rfl⟩
  -- every record lists each element once
  have inv : ∀ k, (r k).Nodup ∧ ∀ b, b ∈ r k := by
    intro k
    induction k with
    | zero => exact hr₀
    | succ k ih =>
      rw [hr k]
      refine ⟨List.nodup_cons.2 ⟨ih.1.not_mem_erase, ih.1.erase _⟩, fun b => ?_⟩
      by_cases hb : b = s k
      · simp [hb]
      · simp [List.mem_erase_of_ne hb, ih.2 b]
  have hpos : ∀ k b, (r (k + 1)).idxOf b = if b = s k then 0 else
      if (r k).idxOf b < (r k).idxOf (s k) then (r k).idxOf b + 1 else (r k).idxOf b := by
    intro k b
    rw [hr k]
    exact idxOf_cons_erase (inv k).1 ((inv k).2 _) b
  have hinj : ∀ k b b', b ≠ b' → (r k).idxOf b ≠ (r k).idxOf b' := fun k b _ h e =>
    h ((List.idxOf_inj ((inv k).2 b)).1 e)
  -- from `N0` on, the sequence stays in `I`
  have hev : ∀ᶠ k in atTop, s k ∈ I :=
    (eventually_mem_infOften s).mono fun k h => (memI _).2 h
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  have hM : 0 < M := by
    rw [← hMdef]
    exact Finset.card_pos.2 ⟨s N0, (Set.Finite.mem_toFinset _).2 (hN0 N0 le_rfl)⟩
  -- the elements seen since `N0` come before all others in the record
  let seen : ℕ → Set β := fun k => {b | ∃ t, N0 ≤ t ∧ t < k ∧ s t = b}
  have hsep : ∀ k, N0 ≤ k → ∀ b c, b ∈ seen k → c ∉ seen k →
      (r k).idxOf b < (r k).idxOf c := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rintro b c ⟨t, h1, h2, -⟩
      omega
    | succ k hk ih =>
      intro b c hb hc
      have hc' : c ∉ seen k := fun ⟨t, h1, h2, h3⟩ => hc ⟨t, h1, by omega, h3⟩
      have hcs : c ≠ s k := fun h => hc ⟨k, hk, by omega, h.symm⟩
      have hpc := hinj k c (s k) hcs
      rw [hpos, hpos]
      simp only [hcs, ↓reduceIte]
      by_cases hbs : b = s k
      · subst hbs
        simp only [↓reduceIte]
        split_ifs <;> omega
      · have hb' : b ∈ seen k := by
          obtain ⟨t, h1, h2, h3⟩ := hb
          have : t ≠ k := by rintro rfl; exact hbs h3.symm
          exact ⟨t, h1, by omega, h3⟩
        have := ih b c hb' hc'
        have hpb := hinj k b (s k) hbs
        simp only [hbs, ↓reduceIte]
        split_ifs <;> omega
  -- eventually every element of `I` has been seen since `N0`
  have hall : ∀ᶠ k in atTop, ∀ b ∈ I, b ∈ seen k := by
    refine (eventually_all_finite hfin).2 fun b hb => ?_
    obtain ⟨t, ht, hst⟩ := frequently_atTop.1 ((memI b).1 hb) N0
    exact eventually_atTop.2 ⟨t + 1, fun k hk => ⟨t, ht, by omega, hst⟩⟩
  -- then the elements of `I` are exactly those in the first `M` places
  have key : ∀ k, N0 ≤ k → (∀ b ∈ I, b ∈ seen k) → ∀ b, b ∈ I ↔ (r k).idxOf b < M := by
    intro k hk hk' b
    rw [← hMdef]
    have hseen : ∀ c, c ∈ seen k ↔ c ∈ I :=
      fun c => ⟨fun ⟨t, h1, _, h3⟩ => h3 ▸ hN0 t h1, hk' c⟩
    have sep : ∀ b c, b ∈ I → c ∉ I → (r k).idxOf b < (r k).idxOf c := fun b c hb hc =>
      hsep k hk b c ((hseen b).2 hb) fun h => hc ((hseen c).1 h)
    have hcard := card_toFinset_take_idxOf (inv k).1 ((inv k).2 b)
    constructor
    · intro hb
      have hsub : ((r k).take ((r k).idxOf b)).toFinset ⊆ hfin.toFinset.erase b := by
        intro c hc
        rw [List.mem_toFinset, mem_take_iff_idxOf] at hc
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        refine ⟨fun h => ?_, ?_⟩
        · rw [h] at hc; exact lt_irrefl _ hc.2
        · by_contra hcI
          have := sep b c hb hcI
          omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).2 hb)] at this
      have h0 : 0 < hfin.toFinset.card := Finset.card_pos.2 ⟨b, (Set.Finite.mem_toFinset _).2 hb⟩
      omega
    · intro hlt
      by_contra hbI
      have hsub : hfin.toFinset ⊆ ((r k).take ((r k).idxOf b)).toFinset := by
        intro c hc
        rw [Set.Finite.mem_toFinset] at hc
        rw [List.mem_toFinset, mem_take_iff_idxOf]
        exact ⟨(inv k).2 c, sep c b hc hbI⟩
      have := Finset.card_le_card hsub
      omega
  have hgood : ∀ᶠ k in atTop, N0 ≤ k ∧ ∀ b ∈ I, b ∈ seen k :=
    (eventually_ge_atTop N0).and hall
  -- the place `M - 1` is read infinitely often
  have hfreq : ∃ᶠ k in atTop, (r k).idxOf (s k) = M - 1 := by
    by_contra hnot
    rw [not_frequently] at hnot
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hnot.and hgood)
    have hlen : M - 1 < (r N2).length := by
      have hsub : hfin.toFinset ⊆ (r N2).toFinset := fun c _ => List.mem_toFinset.2 ((inv N2).2 c)
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (inv N2).1] at this
      omega
    obtain ⟨b, hbdef⟩ : ∃ b, b = (r N2)[M - 1] := ⟨_, rfl⟩
    have hbpos : (r N2).idxOf b = M - 1 := by
      rw [hbdef]; exact (inv N2).1.idxOf_getElem _ _
    have hbI : b ∈ I :=
      (key N2 (hN2 N2 le_rfl).2.1 (hN2 N2 le_rfl).2.2 b).2 (by omega)
    have stay : ∀ k, N2 ≤ k → (r k).idxOf b = M - 1 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hbpos
      | succ k hk ih =>
        obtain ⟨hne, hg1, hg2⟩ := hN2 k hk
        have hlt : (r k).idxOf (s k) < M := (key k hg1 hg2 (s k)).1 (hN0 k hg1)
        have hbs : b ≠ s k := fun h => hne (by rw [← h]; exact ih)
        rw [hpos]
        simp only [hbs, ↓reduceIte]
        split_ifs <;> omega
    obtain ⟨t, ht, hst⟩ := frequently_atTop.1 ((memI b).1 hbI) N2
    exact (hN2 t ht).1 (by rw [hst]; exact stay t ht)
  -- the largest priority seen infinitely often
  obtain ⟨P, hPdef⟩ : ∃ P, P = if I ∈ F then 2 * M else 2 * M - 1 := ⟨_, rfl⟩
  have hPeq : ∀ k, N0 ≤ k → (∀ b ∈ I, b ∈ seen k) → (r k).idxOf (s k) = M - 1 → c k = P := by
    intro k hk1 hk2 he
    have hset : {b | b ∈ (r k).take ((r k).idxOf (s k) + 1)} = I := by
      ext b
      rw [Set.mem_ofPred_eq, mem_take_iff_idxOf, he, Nat.sub_add_cancel hM,
        key k hk1 hk2 b]
      exact and_iff_right ((inv k).2 b)
    rw [hc k, hset, he]
    by_cases hF : I ∈ F <;> simp only [hF, ↓reduceIte] at hPdef ⊢ <;> omega
  have h1 : ∃ᶠ k in atTop, c k = P :=
    (hfreq.and_eventually hgood).mono fun k ⟨he, hk1, hk2⟩ => hPeq k hk1 hk2 he
  have h2 : ∀ᶠ k in atTop, c k ≤ P := by
    refine hgood.mono fun k ⟨hk1, hk2⟩ => ?_
    have hlt : (r k).idxOf (s k) < M := (key k hk1 hk2 (s k)).1 (hN0 k hk1)
    by_cases he : (r k).idxOf (s k) = M - 1
    · exact (hPeq k hk1 hk2 he).le
    · have hle : c k ≤ 2 * (r k).idxOf (s k) + 2 := by rw [hc k]; split_ifs <;> omega
      have : 2 * M - 1 ≤ P := by split_ifs at hPdef <;> omega
      omega
  rw [parityWins_iff_of_frequently_of_eventually h1 h2]
  by_cases hF : I ∈ F <;> simp only [hF, ↓reduceIte] at hPdef <;> simp only [hF, iff_true,
    iff_false] <;> omega

end OmegaAutomata
