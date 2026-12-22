module

public import KnownResultsPaperLib.Computability.Shamir
public import KnownResultsPaperLib.Computability.ContextFreeSubstitution
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Option

import KnownResultsPaperLib.Computability.FiniteLanguage
import Mathlib.Data.Set.Finite.Range

/-!
# Greibach's hardest context-free language

A *block* `[h₁ + ⋯ + hₖ]` is a list of alternatives `hᵢ`, words over an alphabet `α`, between
the delimiters `[`, `]` and separated by `+` (the letters `.inr 0`, `.inr 1`, `.inr 2` of
`α ⊕ Fin 3`). The *nondeterministic version* `Language.ndVersion L` of a language `L` is the set
of words of blocks from which one alternative per block can be chosen so that the chosen words,
read in order, form a word of `L`. Greibach's *hardest context-free language*
`Language.hardestLanguage` is the nondeterministic version of the Dyck language over two bracket
pairs.

* `Language.isContextFree_ndVersion`: over a finite alphabet, the nondeterministic version of a
  context-free language is context-free; so is the hardest language
  (`Language.isContextFree_hardestLanguage`).
* `Language.exists_ndVersion_dyckLanguage_eq_preimage`: over a countable bracket alphabet, the
  nondeterministic version of the Dyck language is an inverse homomorphic image of the hardest
  language.
* `Language.IsContextFree.exists_hardestLanguage` (**Greibach's theorem**): for every
  context-free language `L` there are a word `x₀` and a word homomorphism `φ` with
  `x₀ ++ φ(w)` in the hardest language exactly when `w ∈ L`.
* `Language.isContextFree_of_hardestLanguage`: conversely, over a finite alphabet, a language
  read off the hardest language in this way is context-free.

These are targets 4.1–4.3 of the closed Tau Ceti roadmap
https://github.com/TauCetiProject/TauCetiRoadmap/pull/3379.

**Musical reading.** Every harmony grammar is a coding of one universal bracket language, so a
single parser for it parses them all.

**Proofs.** *Coding the brackets.* The `n`-th bracket of a countable alphabet is coded by the
word `code n` (`n` falses then a true) over `Bool`: its opening bracket opens the brackets of
`code n` from last to first, its closing bracket closes them from first to last
(`HardestContextFree.bracketCode`). No two codes are comparable for the prefix order, so a stack
machine reading the coded word (Shamir's `Shamir.run`) mirrors the one reading the word itself,
and the coding preserves and reflects Dyck words
(`HardestContextFree.flatMap_bracketCode_mem_dyckLanguage_iff`).

*Greibach's theorem.* Shamir's theorem (`Language.IsContextFree.exists_shamir`) gives brackets
`V`, a start bracket `X` and finite sets `φ a` of bracket words. The letter `a` is sent to the
block of the codes of the words of `φ a`, and `x₀` is the block holding the code of the opening
bracket of `X`, together with the empty word when `L` has it. A word of blocks with no empty block
determines its blocks (`HardestContextFree.encode_injective`), so the choices in the hardest
language are exactly the choices in Shamir's theorem. A letter with `φ a` empty never occurs in
`L`; it is sent to a lone `]`, and a count of `[` against `]` shows such words are never in the
hardest language.

*Closure.* The nondeterministic version is written with the operations of the semiring of
languages and a substitution (`Language.ndVersion_eq`): the empty word if `L` has it, and
otherwise `[`, alternatives each followed by `+`, the words of `L` with any number of block
boundaries `+⋯] [⋯+` after each letter (and before the first), alternatives each preceded by `+`,
and `]`. Each piece is context-free, and the substitution is carried to an alphabet in `Type`
along `α ≃ Fin n` (`Language.IsContextFree.subst_of_finite`). The converse takes the inverse image
of the hardest language under `none ↦ x₀`, `some a ↦ φ a`, cuts it down to the regular language
`none (some _)*` and erases `none`.

**Sources.** S. A. Greibach, *The hardest context-free language*, SIAM J. Comput. 2(4) (1973)
304–310, doi:10.1137/0202025: Thm 2.1, p. 305 (every context-free language, the empty word apart,
is an inverse homomorphic image of the hardest one) and Thm 2.2, p. 308. Also J. Berstel,
*Transductions and Context-Free Languages*, Teubner (1979; electronic edition 2007),
Exercise III.5.12, p. 65.

The Lean rests on PaperLib (release v4.36.0; PaperLib is AI-written and agent-reviewed):
`RestrictedDyckMonoid.dyckLanguage`, `mem_dyckLanguage_iff`, `evalWord_cons`, `evalWord_append`,
`openGen_def`, `closeGen_def`, `openGen_mul_closeGen`, `closeGen_mul_ne_one`,
`nil_mem_dyckLanguage` and `isContextFree_dyckLanguage`
(`PaperLib/Computability/ContextFree/Dyck.lean`); `Language.IsContextFree.add`, `.mul`, `.kstar`,
`.one`, `.zero`, `isContextFree_singleton`, `IsContextFree.image_flatMap`,
`IsContextFree.preimage_flatMap` and `IsContextFree.inf_isRegular`
(`PaperLib/Computability/ContextFree/Closure.lean`). From this repository:
`Language.IsContextFree.exists_shamir`, `Shamir.run`, `Shamir.step`, `Shamir.run_none`,
`Shamir.run_append`, `Shamir.run_opens` and `Shamir.run_eq_of_evalWord_eq_one`
(`KnownResultsPaperLib/Computability/Shamir.lean`); `Language.subst`, `Language.mem_subst`,
`Language.mem_subst_iff_prod` and `Language.IsContextFree.subst`
(`KnownResultsPaperLib/Computability/ContextFreeSubstitution.lean`);
`Language.isContextFree_of_finite` (`KnownResultsPaperLib/Computability/FiniteLanguage.lean`).
-/

@[expose] public section

universe u

open RestrictedDyckMonoid Shamir

namespace HardestContextFree

section Coding

variable {N : Type*}

/-- A word is a Dyck word exactly when the stack machine `Shamir.run` empties the empty stack. -/
theorem mem_dyckLanguage_iff_run [DecidableEq N] (w : List (N ⊕ N)) :
    w ∈ dyckLanguage N ↔ run w (some []) = some [] := by
  refine ⟨fun h ↦ run_eq_of_evalWord_eq_one ((mem_dyckLanguage_iff _).mp h) _, fun h ↦ ?_⟩
  have key : ∀ (w : List (N ⊕ N)) (s t : List N), run w (some s) = some t →
      evalWord ((s.map .inl).reverse ++ w) = evalWord (t.map .inl).reverse := by
    intro w
    induction w with
    | nil => intro s t h; cases h; simp
    | cons x w ih =>
      intro s t h
      rcases x with X | X
      · simpa [List.append_assoc] using ih (X :: s) t h
      · cases s with
        | nil => simp [run, step, run_none] at h
        | cons Y s =>
          by_cases hY : Y = X
          · subst hY
            simp only [run, step, ite_true] at h
            rw [← ih s t h]
            simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
              evalWord_append, evalWord_cons, ← openGen_def, ← closeGen_def]
            rw [← mul_assoc (openGen Y), openGen_mul_closeGen, one_mul]
          · simp [run, step, hY, run_none] at h
  rw [mem_dyckLanguage_iff]
  simpa using key w [] [] h

/-- Closing the brackets of `u` in order pops `u` off the stack. -/
theorem run_map_inr_append [DecidableEq N] (u t : List N) :
    run (u.map .inr) (some (u ++ t)) = some t := by
  induction u with
  | nil => rfl
  | cons Y u ih => simpa [run, step] using ih

/-- Closing the brackets of `u` fails on a stack that does not begin with `u`. -/
theorem run_map_inr_of_not_prefix [DecidableEq N] (u s : List N) (h : ¬ u <+: s) :
    run (u.map .inr) (some s) = none := by
  induction u generalizing s with
  | nil => exact absurd (List.nil_prefix) h
  | cons Y u ih =>
    cases s with
    | nil => simp [run, step, run_none]
    | cons Z s =>
      by_cases hZ : Z = Y
      · subst hZ
        simp only [List.cons_prefix_cons, true_and] at h
        simpa [run, step] using ih s h
      · simp [run, step, hZ, run_none]

/-- The word over `Bool` coding the bracket number `n`: `n` falses and a true. No two of these
words are comparable under the prefix order. -/
def code (n : ℕ) : List Bool := List.replicate n false ++ [true]

theorem eq_of_code_prefix : ∀ {m n : ℕ} {t : List Bool}, code m <+: code n ++ t → m = n
  | 0, 0, _, _ => rfl
  | 0, n + 1, _, h => by simp [code, List.replicate_succ, List.cons_prefix_cons] at h
  | m + 1, 0, _, h => by simp [code, List.replicate_succ, List.cons_prefix_cons] at h
  | m + 1, n + 1, t, h => by
    simp only [code, List.replicate_succ, List.cons_append, List.cons_prefix_cons, true_and] at h
    exact congrArg (· + 1) (eq_of_code_prefix (t := t) h)

/-- The coding of the brackets of `N` by words over two bracket pairs, through an injection
`ι : N → ℕ`: the opening bracket of `a` opens the brackets of `code (ι a)` in reverse order, and
its closing bracket closes them in order. -/
def bracketCode (ι : N → ℕ) : N ⊕ N → List (Bool ⊕ Bool) :=
  Sum.elim (fun a ↦ ((code (ι a)).map .inl).reverse) (fun a ↦ (code (ι a)).map .inr)

/-- The stack machine on the coded word follows the one on the word, with coded stacks. -/
theorem run_flatMap_bracketCode [DecidableEq N] {ι : N → ℕ} (hι : Function.Injective ι)
    (x : List (N ⊕ N)) (s : List N) :
    run (x.flatMap (bracketCode ι)) (some (s.flatMap (code ∘ ι))) =
      (run x (some s)).map (·.flatMap (code ∘ ι)) := by
  induction x generalizing s with
  | nil => rfl
  | cons y x ih =>
    rw [List.flatMap_cons, run_append]
    rcases y with a | a
    · simp only [bracketCode, Sum.elim_inl, run_opens]
      exact ih (a :: s)
    · cases s with
      | nil =>
        have : run ((code (ι a)).map .inr) (some []) = none :=
          run_map_inr_of_not_prefix _ _ (by simp [code])
        simp [bracketCode, this, run_none, run, step]
      | cons b s =>
        by_cases hb : b = a
        · subst hb
          rw [show bracketCode ι (.inr b) = (code (ι b)).map .inr from rfl, List.flatMap_cons,
            Function.comp_apply, run_map_inr_append]
          simpa [run, step] using ih s
        · have : run ((code (ι a)).map .inr) (some ((b :: s).flatMap (code ∘ ι))) = none := by
            refine run_map_inr_of_not_prefix _ _ fun h ↦ hb (hι ?_).symm
            exact eq_of_code_prefix (t := s.flatMap (code ∘ ι)) h
          rw [show bracketCode ι (.inr a) = (code (ι a)).map .inr from rfl, this, run_none]
          simp [run, step, hb, run_none]

/-- A word over the brackets of `N` is a Dyck word exactly when its coding over two bracket
pairs is. -/
theorem flatMap_bracketCode_mem_dyckLanguage_iff [DecidableEq N] {ι : N → ℕ}
    (hι : Function.Injective ι) (x : List (N ⊕ N)) :
    x.flatMap (bracketCode ι) ∈ dyckLanguage Bool ↔ x ∈ dyckLanguage N := by
  rw [mem_dyckLanguage_iff_run, mem_dyckLanguage_iff_run]
  have := run_flatMap_bracketCode hι x []
  simp only [List.flatMap_nil] at this
  rw [this]
  cases run x (some []) with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.some.injEq, List.flatMap_eq_nil_iff, Function.comp_apply]
    exact ⟨fun h ↦ List.eq_nil_iff_forall_not_mem.mpr fun a ha ↦ by simpa [code] using h a ha,
      fun h ↦ by simp [h]⟩

theorem bracketCode_ne_nil (ι : N → ℕ) (x : N ⊕ N) : bracketCode ι x ≠ [] := by
  rcases x with a | a <;> simp [bracketCode, code]

end Coding


section Blocks

variable {α β : Type*}

/-- The alternatives of a block, `h₁ + ⋯ + hₖ`, with `+` the letter `.inr 2`. -/
def alts (b : List (List α)) : List (α ⊕ Fin 3) :=
  List.intercalate [.inr 2] (b.map (List.map .inl))

/-- A block `[h₁ + ⋯ + hₖ]`, with `[` and `]` the letters `.inr 0` and `.inr 1`. -/
def block (b : List (List α)) : List (α ⊕ Fin 3) := .inr 0 :: (alts b ++ [.inr 1])

/-- A word of blocks. -/
def encode (bs : List (List (List α))) : List (α ⊕ Fin 3) := (bs.map block).flatten

@[simp] theorem alts_nil : alts ([] : List (List α)) = [] := rfl

@[simp] theorem alts_singleton (c : List α) : alts [c] = c.map .inl := by simp [alts]

theorem alts_cons_cons (c d : List α) (r : List (List α)) :
    alts (c :: d :: r) = c.map .inl ++ .inr 2 :: alts (d :: r) := by
  simp [alts, List.intercalate_cons_cons]

@[simp] theorem encode_nil : encode ([] : List (List (List α))) = [] := rfl

theorem encode_cons (b : List (List α)) (bs : List (List (List α))) :
    encode (b :: bs) = .inr 0 :: (alts b ++ .inr 1 :: encode bs) := by
  simp [encode, block]

theorem mem_alts {b : List (List α)} {y : α ⊕ Fin 3} (hy : y ∈ alts b) :
    y.isLeft ∨ y = .inr 2 := by
  induction b with
  | nil => simp at hy
  | cons c r ih =>
    cases r with
    | nil => simp only [alts_singleton, List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy; simp
    | cons d r =>
      rw [alts_cons_cons] at hy
      simp only [List.mem_append, List.mem_map, List.mem_cons] at hy
      rcases hy with ⟨a, -, rfl⟩ | rfl | hy
      · simp
      · simp
      · exact ih hy

/-- A word of blocks has as many `[` (and as many `]`) as blocks. -/
theorem count_encode [BEq α] [LawfulBEq α] (bs : List (List (List α))) {i : Fin 3} (hi : i ≠ 2) :
    (encode bs).count (.inr i) = bs.length := by
  have h0 : ∀ b : List (List α), (alts b).count (.inr i) = 0 := fun b ↦
    List.count_eq_zero.mpr fun h ↦ by rcases mem_alts h with h | h <;> simp_all
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [encode_cons, List.count_cons, List.count_append, List.count_cons, ih, h0]
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, hi => exact absurd rfl hi

theorem count_block [BEq α] [LawfulBEq α] (b : List (List α)) {i : Fin 3} (hi : i ≠ 2) :
    (block b).count (.inr i) = 1 := by
  simpa [encode] using count_encode [b] hi

/-- The letter map lifting `f : α → List β` to blocks: letters go through `f`, the three
separators are kept. -/
def liftMap (f : α → List β) : α ⊕ Fin 3 → List (β ⊕ Fin 3) :=
  Sum.elim (fun a ↦ (f a).map .inl) (fun i ↦ [.inr i])

theorem flatMap_map_inl (f : α → List β) (c : List α) :
    (c.map .inl).flatMap (liftMap f) = (c.flatMap f).map .inl := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons, List.map_append]; rfl

theorem flatMap_alts (f : α → List β) (b : List (List α)) :
    (alts b).flatMap (liftMap f) = alts (b.map (·.flatMap f)) := by
  induction b with
  | nil => rfl
  | cons c r ih =>
    cases r with
    | nil => simp [flatMap_map_inl]
    | cons d r =>
      simp only [alts_cons_cons, List.map_cons, List.flatMap_append, List.flatMap_cons,
        flatMap_map_inl] at ih ⊢
      rw [ih]; rfl

theorem flatMap_encode (f : α → List β) (bs : List (List (List α))) :
    (encode bs).flatMap (liftMap f) = encode (bs.map (List.map (·.flatMap f))) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encode_cons, List.flatMap_cons, List.flatMap_append, flatMap_alts, ih,
      List.map_cons]
    rfl

/-- Splitting at the first separator of an image under `liftMap f`. -/
theorem exists_of_flatMap_liftMap_eq (f : α → List β) :
    ∀ (x : List (α ⊕ Fin 3)) (w : List β) (i : Fin 3) (y : List (β ⊕ Fin 3)),
      x.flatMap (liftMap f) = w.map .inl ++ .inr i :: y →
        ∃ (u : List α) (x' : List (α ⊕ Fin 3)), x = u.map .inl ++ .inr i :: x' ∧
          u.flatMap f = w ∧ x'.flatMap (liftMap f) = y
  | [], w, i, y, h => by cases w <;> simp at h
  | .inr j :: x, w, i, y, h => by
    cases w with
    | nil =>
      rw [List.flatMap_cons] at h
      change .inr j :: _ = .inr i :: y at h
      simp only [List.cons.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], x, rfl, rfl, rfl⟩
    | cons c w => simp [liftMap] at h
  | .inl a :: x, w, i, y, h => by
    rw [List.flatMap_cons] at h
    change (f a).map (Sum.inl : β → β ⊕ Fin 3) ++ _ = _ at h
    have key : ∃ a', w.map .inl = (f a).map .inl ++ a' ∧
        x.flatMap (liftMap f) = a' ++ .inr i :: y := by
      rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · exact ⟨a', h1, h2⟩
      · cases c' with
        | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
        | cons c c' =>
          have hc : c ∈ (f a).map .inl := h1 ▸ List.mem_append_right _ List.mem_cons_self
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          simp at hc
    obtain ⟨a', h1, h2⟩ := key
    obtain ⟨w₁, w₂, rfl, hw₁, rfl⟩ := List.map_eq_append_iff.mp h1
    obtain rfl := List.map_injective_iff.mpr Sum.inl_injective hw₁
    obtain ⟨u, x', rfl, hu, hx'⟩ := exists_of_flatMap_liftMap_eq f x w₂ i y h2
    exact ⟨a :: u, x', rfl, by simp [hu], hx'⟩

theorem eq_nil_of_flatMap_eq_nil {f : α → List β} (hf : ∀ a, f a ≠ []) {u : List α}
    (h : u.flatMap f = []) : u = [] := by
  cases u with
  | nil => rfl
  | cons a u => simp [hf] at h

theorem exists_alts_of_flatMap_liftMap_eq {f : α → List β} (hf : ∀ a, f a ≠ []) :
    ∀ (b' : List (List β)) (x : List (α ⊕ Fin 3)) (r : List (β ⊕ Fin 3)),
      x.flatMap (liftMap f) = alts b' ++ .inr 1 :: r →
        ∃ (b : List (List α)) (x' : List (α ⊕ Fin 3)), x = alts b ++ .inr 1 :: x' ∧
          b.map (·.flatMap f) = b' ∧
          x'.flatMap (liftMap f) = r
  | [], x, r, h => by
    obtain ⟨u, x', rfl, hu, hx'⟩ := exists_of_flatMap_liftMap_eq f x [] 1 r (by simpa using h)
    obtain rfl := eq_nil_of_flatMap_eq_nil hf hu
    exact ⟨[], x', rfl, rfl, hx'⟩
  | [c'], x, r, h => by
    obtain ⟨u, x', rfl, hu, hx'⟩ := exists_of_flatMap_liftMap_eq f x c' 1 r (by simpa using h)
    exact ⟨[u], x', by simp, by simp [hu], hx'⟩
  | c' :: d' :: q', x, r, h => by
    rw [alts_cons_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨u, x₁, rfl, hu, hx₁⟩ := exists_of_flatMap_liftMap_eq f x c' 2 _ h
    obtain ⟨b, x', rfl, hb, hx'⟩ := exists_alts_of_flatMap_liftMap_eq hf (d' :: q') x₁ r hx₁
    cases b with
    | nil => simp at hb
    | cons d q =>
      refine ⟨u :: d :: q, x', ?_, by simp [hu, hb], hx'⟩
      simp [alts_cons_cons]

/-- Decoding: a word whose image under `liftMap f` is a word of blocks is itself a word of
blocks, when no letter is sent to the empty word. -/
theorem exists_encode_of_flatMap_liftMap_eq {f : α → List β} (hf : ∀ a, f a ≠ []) :
    ∀ (bs' : List (List (List β))) (x : List (α ⊕ Fin 3)),
      x.flatMap (liftMap f) = encode bs' →
        ∃ bs : List (List (List α)), x = encode bs ∧ bs.map (List.map (·.flatMap f)) = bs'
  | [], x, h => by
    refine ⟨[], ?_, rfl⟩
    cases x with
    | nil => rfl
    | cons y x => rcases y with a | i <;> simp [liftMap, hf] at h
  | b' :: bs', x, h => by
    rw [encode_cons] at h
    obtain ⟨u, x₁, rfl, hu, hx₁⟩ :=
      exists_of_flatMap_liftMap_eq f x [] 0 _ (by simpa using h)
    obtain rfl := eq_nil_of_flatMap_eq_nil hf hu
    obtain ⟨b, x₂, rfl, hb, hx₂⟩ := exists_alts_of_flatMap_liftMap_eq hf b' x₁ _ hx₁
    obtain ⟨bs, rfl, hbs⟩ := exists_encode_of_flatMap_liftMap_eq hf bs' x₂ hx₂
    exact ⟨b :: bs, by simp [encode_cons], by simp [hb, hbs]⟩

theorem map_inl_append_inr_inj : ∀ {u v : List α} {i j : Fin 3} {r s : List (α ⊕ Fin 3)},
    u.map .inl ++ .inr i :: r = v.map .inl ++ .inr j :: s → u = v ∧ i = j ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | a :: u, b :: v, i, j, r, s, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := map_inl_append_inr_inj h
    exact ⟨rfl, rfl, rfl⟩

theorem alts_append_inj : ∀ {b₁ b₂ : List (List α)} {r₁ r₂ : List (α ⊕ Fin 3)},
    b₁ ≠ [] → b₂ ≠ [] → alts b₁ ++ .inr 1 :: r₁ = alts b₂ ++ .inr 1 :: r₂ → b₁ = b₂ ∧ r₁ = r₂
  | [], _, _, _, h, _, _ => absurd rfl h
  | _, [], _, _, _, h, _ => absurd rfl h
  | [c₁], [c₂], _, _, _, _, h => by
    obtain ⟨rfl, -, rfl⟩ := map_inl_append_inr_inj (by simpa using h)
    exact ⟨rfl, rfl⟩
  | [c₁], c₂ :: d₂ :: q₂, _, _, _, _, h => by
    rw [alts_cons_cons, alts_singleton, List.append_assoc, List.cons_append] at h
    exact absurd (map_inl_append_inr_inj h).2.1 (by decide)
  | c₁ :: d₁ :: q₁, [c₂], _, _, _, _, h => by
    rw [alts_cons_cons, alts_singleton, List.append_assoc, List.cons_append] at h
    exact absurd (map_inl_append_inr_inj h).2.1 (by decide)
  | c₁ :: d₁ :: q₁, c₂ :: d₂ :: q₂, r₁, r₂, _, _, h => by
    simp only [alts_cons_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨rfl, -, h⟩ := map_inl_append_inr_inj h
    obtain ⟨h', rfl⟩ := alts_append_inj (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h
    exact ⟨by rw [h'], rfl⟩

/-- A word of blocks with no empty block determines its blocks. -/
theorem encode_injective : ∀ {bs₁ bs₂ : List (List (List α))}, (∀ b ∈ bs₁, b ≠ []) →
    (∀ b ∈ bs₂, b ≠ []) → encode bs₁ = encode bs₂ → bs₁ = bs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [encode_cons] at h
  | _ :: _, [], _, _, h => by simp [encode_cons] at h
  | b₁ :: bs₁, b₂ :: bs₂, h₁, h₂, h => by
    simp only [encode_cons, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h'⟩ := alts_append_inj (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) h
    rw [encode_injective (fun b hb ↦ h₁ b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ h₂ b (List.mem_cons_of_mem _ hb)) h']

end Blocks


section Lists

variable {ι β γ : Type*}

theorem ne_nil_of_forall₂_mem : ∀ {cs : List β} {bs : List (List β)},
    List.Forall₂ (fun c b ↦ c ∈ b) cs bs → ∀ b ∈ bs, b ≠ []
  | _, _, .nil => by simp
  | _, _, .cons hc h => by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.ne_nil_of_mem hc
    · exact ne_nil_of_forall₂_mem h b hb

theorem forall₂_mem_map_map_iff {S : ι → List β} {g : β → γ} :
    ∀ {l : List ι} {cs : List γ}, List.Forall₂ (fun c b ↦ c ∈ b) cs (l.map fun a ↦ (S a).map g) ↔
      ∃ ws : List β, List.Forall₂ (fun a v ↦ v ∈ S a) l ws ∧ cs = ws.map g
  | [], cs => by simp
  | a :: l, cs => by
    rw [List.map_cons, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨c, cs, hc, hcs, rfl⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ws, hws, rfl⟩ := forall₂_mem_map_map_iff.mp hcs
      exact ⟨v :: ws, .cons hv hws, rfl⟩
    · rintro ⟨_, hws, rfl⟩
      cases hws with
      | cons hv hws =>
        exact ⟨_, _, List.mem_map_of_mem hv, forall₂_mem_map_map_iff.mpr ⟨_, hws, rfl⟩, rfl⟩

theorem flatten_map_flatMap (f : β → List γ) (cs : List (List β)) :
    (cs.map (·.flatMap f)).flatten = cs.flatten.flatMap f := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih, List.flatMap_append]

theorem count_flatMap_le [BEq γ] {f : ι → List γ} {p q : γ}
    (hf : ∀ a, (f a).count p ≤ (f a).count q) :
    ∀ w : List ι, (w.flatMap f).count p ≤ (w.flatMap f).count q
  | [] => le_rfl
  | b :: w => by
    simp only [List.flatMap_cons, List.count_append]
    have := count_flatMap_le hf w
    have := hf b
    omega

theorem count_flatMap_lt [BEq γ] {f : ι → List γ} {p q : γ}
    (hf : ∀ a, (f a).count p ≤ (f a).count q) :
    ∀ {w : List ι} {a : ι}, a ∈ w → (f a).count p < (f a).count q →
      (w.flatMap f).count p < (w.flatMap f).count q
  | b :: w, a, ha, hlt => by
    simp only [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · have := count_flatMap_le hf w
      omega
    · have := count_flatMap_lt hf ha hlt
      have := hf b
      omega

end Lists

section Closure

variable {α : Type*}

theorem encode_cons' (b : List (List α)) (bs : List (List (List α))) :
    encode (b :: bs) = block b ++ encode bs := rfl

variable {δ ε : Type*}

theorem exists_eq_map {g : δ → ε} : ∀ {L : List ε}, (∀ y ∈ L, ∃ a, y = g a) →
    ∃ as : List δ, L = as.map g
  | [], _ => ⟨[], rfl⟩
  | y :: L, h => by
    obtain ⟨a, rfl⟩ := h y List.mem_cons_self
    obtain ⟨as, rfl⟩ := exists_eq_map fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    exact ⟨a :: as, rfl⟩

variable (α) in
/-- The one-letter words `.inl a`. -/
def letters : Language (α ⊕ Fin 3) := {x | ∃ a, x = [.inl a]}

variable (α) in
/-- The words over the letters `.inl a`. -/
def words : Language (α ⊕ Fin 3) := KStar.kstar (letters α)

theorem mem_words {x : List (α ⊕ Fin 3)} : x ∈ words α ↔ ∃ w : List α, x = w.map .inl := by
  rw [words, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    obtain ⟨as, rfl⟩ := exists_eq_map (g := fun a : α ↦ [(.inl a : α ⊕ Fin 3)]) hL
    exact ⟨as, by induction as <;> simp_all⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w.map fun a ↦ [.inl a], by induction w <;> simp_all, fun y hy ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨a, rfl⟩

theorem isContextFree_words [Finite α] : (words α).IsContextFree := by
  refine (Language.isContextFree_of_finite ?_).kstar
  exact (Set.finite_range fun a : α ↦ ([.inl a] : List (α ⊕ Fin 3))).subset
    fun x ⟨a, h⟩ ↦ ⟨a, h.symm⟩


variable (α) in
/-- The alternatives before the chosen one in a block: words each followed by `+`. -/
def pre : Language (α ⊕ Fin 3) := KStar.kstar (words α * {[.inr 2]})

variable (α) in
/-- The alternatives after the chosen one in a block: words each preceded by `+`. -/
def post : Language (α ⊕ Fin 3) := KStar.kstar ({[.inr 2]} * words α)

variable (α) in
/-- A boundary between two blocks, `⋯] [⋯`: the alternatives after the chosen one, the end of
the block, the start of the next block and the alternatives before its chosen one. -/
def gap : Language (α ⊕ Fin 3) := post α * {[.inr 1, .inr 0]} * pre α

/-- A letter followed by any number of block boundaries. -/
def tail (a : α) : Language (α ⊕ Fin 3) := {[.inl a]} * KStar.kstar (gap α)

/-- The word `u` with any number of block boundaries before and after each letter. -/
def spread (u : List α) : Language (α ⊕ Fin 3) := KStar.kstar (gap α) * (u.map tail).prod

/-- The chosen alternatives `c₁, …, cₙ` with one block boundary between consecutive ones. -/
def chain : List (List α) → Language (α ⊕ Fin 3)
  | [] => 0
  | [c] => {c.map .inl}
  | c :: d :: r => {c.map .inl} * gap α * chain (d :: r)

theorem mem_pre {p : List (α ⊕ Fin 3)} :
    p ∈ pre α ↔ ∃ b : List (List α), p = (b.map fun w ↦ w.map .inl ++ [.inr 2]).flatten := by
  rw [pre, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    obtain ⟨b, rfl⟩ := exists_eq_map (g := fun w : List α ↦ w.map .inl ++ [(.inr 2 : α ⊕ Fin 3)])
      fun y hy ↦ by
        obtain ⟨_, hw, _, rfl, rfl⟩ := Language.mem_mul.mp (hL y hy)
        obtain ⟨w, rfl⟩ := mem_words.mp hw
        exact ⟨w, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, rfl, fun y hy ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
    exact Language.mem_mul.mpr ⟨_, mem_words.mpr ⟨w, rfl⟩, _, rfl, rfl⟩

theorem mem_post {s : List (α ⊕ Fin 3)} :
    s ∈ post α ↔ ∃ b : List (List α), s = (b.map fun w ↦ .inr 2 :: w.map .inl).flatten := by
  rw [post, Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    obtain ⟨b, rfl⟩ := exists_eq_map (g := fun w : List α ↦ (.inr 2 : α ⊕ Fin 3) :: w.map .inl)
      fun y hy ↦ by
        obtain ⟨_, rfl, _, hw, rfl⟩ := Language.mem_mul.mp (hL y hy)
        obtain ⟨w, rfl⟩ := mem_words.mp hw
        exact ⟨w, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, rfl, fun y hy ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
    exact Language.mem_mul.mpr ⟨_, rfl, _, mem_words.mpr ⟨w, rfl⟩, rfl⟩

theorem alts_cons_eq (c : List α) (b : List (List α)) :
    alts (c :: b) = c.map .inl ++ (b.map fun w ↦ .inr 2 :: w.map .inl).flatten := by
  induction b generalizing c with
  | nil => simp
  | cons d b ih => rw [alts_cons_cons, ih]; simp

theorem alts_append_cons (b₁ : List (List α)) (c : List α) (b₂ : List (List α)) :
    alts (b₁ ++ c :: b₂) =
      (b₁.map fun w ↦ w.map .inl ++ [.inr 2]).flatten ++ alts (c :: b₂) := by
  induction b₁ with
  | nil => simp
  | cons w b₁ ih =>
    rw [List.cons_append]
    cases h : b₁ ++ c :: b₂ with
    | nil => simp at h
    | cons d r => rw [alts_cons_cons, ← h, ih]; simp

theorem exists_block {c : List α} {b : List (List α)} (hc : c ∈ b) :
    ∃ p ∈ pre α, ∃ s ∈ post α, block b = .inr 0 :: (p ++ c.map .inl ++ s ++ [.inr 1]) := by
  obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hc
  exact ⟨_, mem_pre.mpr ⟨b₁, rfl⟩, _, mem_post.mpr ⟨b₂, rfl⟩,
    by simp [block, alts_append_cons, alts_cons_eq]⟩

theorem exists_block_of {c : List α} {p s : List (α ⊕ Fin 3)} (hp : p ∈ pre α)
    (hs : s ∈ post α) :
    ∃ b : List (List α), c ∈ b ∧ block b = .inr 0 :: (p ++ c.map .inl ++ s ++ [.inr 1]) := by
  obtain ⟨b₁, rfl⟩ := mem_pre.mp hp
  obtain ⟨b₂, rfl⟩ := mem_post.mp hs
  exact ⟨b₁ ++ c :: b₂, by simp, by simp [block, alts_append_cons, alts_cons_eq]⟩

theorem mem_gap {g : List (α ⊕ Fin 3)} :
    g ∈ gap α ↔ ∃ s ∈ post α, ∃ p ∈ pre α, g = s ++ [.inr 1, .inr 0] ++ p := by
  simp only [gap, Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨s, hs, _, rfl, rfl⟩, p, hp, rfl⟩
    exact ⟨s, hs, p, hp, rfl⟩
  · rintro ⟨s, hs, p, hp, rfl⟩
    exact ⟨_, ⟨s, hs, _, rfl, rfl⟩, p, hp, rfl⟩

theorem spread_cons (a : α) (u : List α) :
    spread (a :: u) = KStar.kstar (gap α) * (tail a * (u.map tail).prod) := by
  simp [spread]

theorem mem_spread_cons {a : α} {u : List α} {m : List (α ⊕ Fin 3)} (hm : m ∈ spread u) :
    [.inl a] ++ m ∈ spread (a :: u) := by
  obtain ⟨g, hg, t, ht, rfl⟩ := Language.mem_mul.mp hm
  rw [spread_cons]
  exact Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, _,
    Language.mem_mul.mpr ⟨_, Language.mem_mul.mpr ⟨_, rfl, g, hg, rfl⟩, t, ht, rfl⟩, by simp⟩

theorem map_inl_mem_spread (c : List α) : c.map .inl ∈ spread c := by
  induction c with
  | nil => exact Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [], rfl, rfl⟩
  | cons a c ih => exact mem_spread_cons ih

theorem gap_append_mem_spread {g n : List (α ⊕ Fin 3)} {u : List α} (hg : g ∈ gap α)
    (hn : n ∈ spread u) : g ++ n ∈ spread u := by
  obtain ⟨g₁, hg₁, t, ht, rfl⟩ := Language.mem_mul.mp hn
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hg₁
  refine Language.mem_mul.mpr ⟨g ++ L.flatten, Language.mem_kstar.mpr ⟨g :: L, rfl, ?_⟩, t, ht,
    by simp⟩
  rintro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  exacts [hg, hL y hy]

theorem map_inl_append_mem_spread {g n : List (α ⊕ Fin 3)} {u : List α} (hg : g ∈ gap α)
    (hn : n ∈ spread u) (c : List α) : c.map .inl ++ (g ++ n) ∈ spread (c ++ u) := by
  induction c with
  | nil => simpa using gap_append_mem_spread hg hn
  | cons a c ih => simpa using mem_spread_cons ih

/-- Every word of blocks lies in `[` `pre` `spread` `post` `]`. -/
theorem exists_of_forall₂ : ∀ {cs : List (List α)} {bs : List (List (List α))},
    List.Forall₂ (fun c b ↦ c ∈ b) cs bs → bs ≠ [] →
      ∃ p ∈ pre α, ∃ n ∈ spread cs.flatten, ∃ s ∈ post α,
        encode bs = .inr 0 :: (p ++ n ++ s ++ [.inr 1])
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons (a := c) hc .nil, _ => by
    obtain ⟨p, hp, s, hs, h⟩ := exists_block hc
    exact ⟨p, hp, c.map .inl, by simpa using map_inl_mem_spread c, s, hs, by simp [encode, h]⟩
  | _, _, .cons (a := c) hc (.cons hc' h'), _ => by
    obtain ⟨p, hp, s, hs, hb⟩ := exists_block hc
    obtain ⟨p', hp', n, hn, s', hs', he⟩ := exists_of_forall₂ (.cons hc' h') (List.cons_ne_nil _ _)
    refine ⟨p, hp, c.map .inl ++ ((s ++ [.inr 1, .inr 0] ++ p') ++ n), ?_, s', hs', ?_⟩
    · rw [List.flatten_cons]
      exact map_inl_append_mem_spread (mem_gap.mpr ⟨s, hs, p', hp', rfl⟩) hn c
    · rw [encode_cons', hb, he]; simp

theorem mem_chain_cons_letter {a : α} {c : List α} {r : List (List α)}
    {x : List (α ⊕ Fin 3)} (hx : x ∈ chain (c :: r)) : [.inl a] ++ x ∈ chain ((a :: c) :: r) := by
  cases r with
  | nil =>
    change x = c.map .inl at hx
    subst hx; rfl
  | cons d r =>
    obtain ⟨_, ⟨_, rfl, g, hg, rfl⟩, k, hk, rfl⟩ := Language.mem_mul.mp hx
    exact Language.mem_mul.mpr ⟨_, Language.mem_mul.mpr ⟨_, rfl, g, hg, rfl⟩, k, hk, by simp⟩

theorem exists_chain_append {g k : List (α ⊕ Fin 3)} (hg : g ∈ KStar.kstar (gap α))
    {cs : List (List α)} (hcs : cs ≠ []) (hk : k ∈ chain cs) :
    ∃ cs' : List (List α), cs' ≠ [] ∧ cs'.flatten = cs.flatten ∧ g ++ k ∈ chain cs' := by
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hg
  clear hg
  induction L with
  | nil => exact ⟨cs, hcs, rfl, hk⟩
  | cons g₀ L ih =>
    obtain ⟨cs', hne, hfl, hmem⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨[] :: d :: r, List.cons_ne_nil _ _, by simpa using hfl, ?_⟩
    exact Language.mem_mul.mpr ⟨[] ++ g₀, Language.mem_mul.mpr ⟨[], rfl, g₀,
      hL g₀ List.mem_cons_self, rfl⟩, _, hmem, by simp⟩

/-- A word spread with block boundaries splits as a chain of chosen alternatives. -/
theorem exists_chain_of_mem_spread : ∀ {u : List α} {n : List (α ⊕ Fin 3)}, n ∈ spread u →
    ∃ cs : List (List α), cs ≠ [] ∧ cs.flatten = u ∧ n ∈ chain cs
  | [], n, h => by
    obtain ⟨g, hg, t, ht, rfl⟩ := Language.mem_mul.mp h
    rw [List.map_nil, List.prod_nil, Language.mem_one] at ht
    subst ht
    simpa using exists_chain_append hg (cs := [[]]) (List.cons_ne_nil _ _) rfl
  | a :: u, n, h => by
    rw [spread_cons] at h
    obtain ⟨g, hg, _, hy, rfl⟩ := Language.mem_mul.mp h
    obtain ⟨_, hy₁, t, ht, rfl⟩ := Language.mem_mul.mp hy
    obtain ⟨_, rfl, g', hg', rfl⟩ := Language.mem_mul.mp hy₁
    obtain ⟨cs, hne, rfl, hk⟩ :=
      exists_chain_of_mem_spread (Language.mem_mul.mpr ⟨g', hg', t, ht, rfl⟩)
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨cs', hne', hfl, hmem⟩ :=
      exists_chain_append hg (List.cons_ne_nil _ _) (mem_chain_cons_letter (a := a) hk)
    exact ⟨cs', hne', by simp [hfl], by simpa using hmem⟩

/-- A chain of chosen alternatives in `[` `pre` `⋯` `post` `]` is a word of blocks. -/
theorem exists_encode_of_mem_chain : ∀ {cs : List (List α)} {p k s : List (α ⊕ Fin 3)},
    cs ≠ [] → p ∈ pre α → k ∈ chain cs → s ∈ post α →
      ∃ bs, List.Forall₂ (fun c b ↦ c ∈ b) cs bs ∧
        .inr 0 :: (p ++ k ++ s ++ [.inr 1]) = encode bs
  | [], _, _, _, h, _, _, _ => absurd rfl h
  | [c], p, k, s, _, hp, hk, hs => by
    change k = c.map .inl at hk
    subst hk
    obtain ⟨b, hc, hb⟩ := exists_block_of (c := c) hp hs
    exact ⟨[b], .cons hc .nil, by simp [encode, hb]⟩
  | c :: d :: r, p, k, s, _, hp, hk, hs => by
    obtain ⟨_, ⟨_, rfl, g, hg, rfl⟩, k', hk', rfl⟩ := Language.mem_mul.mp hk
    obtain ⟨s₁, hs₁, p₁, hp₁, rfl⟩ := mem_gap.mp hg
    obtain ⟨b, hc, hb⟩ := exists_block_of (c := c) hp hs₁
    obtain ⟨bs, hbs, he⟩ := exists_encode_of_mem_chain (List.cons_ne_nil _ _) hp₁ hk' hs
    exact ⟨b :: bs, .cons hc hbs, by rw [encode_cons', hb, ← he]; simp⟩

theorem mem_context {M : Language (α ⊕ Fin 3)} {x : List (α ⊕ Fin 3)} :
    x ∈ {[.inr 0]} * pre α * M * post α * {[.inr 1]} ↔
      ∃ p ∈ pre α, ∃ m ∈ M, ∃ s ∈ post α, x = .inr 0 :: (p ++ m ++ s ++ [.inr 1]) := by
  simp only [Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, rfl, p, hp, rfl⟩, m, hm, rfl⟩, s, hs, rfl⟩, _, rfl, rfl⟩
    exact ⟨p, hp, m, hm, s, hs, by simp⟩
  · rintro ⟨p, hp, m, hm, s, hs, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨_, rfl, p, hp, rfl⟩, m, hm, rfl⟩, s, hs, rfl⟩, _, rfl, by simp⟩

theorem mem_kstar_gap_mul_subst {L : Language α} {m : List (α ⊕ Fin 3)} :
    m ∈ KStar.kstar (gap α) * L.subst tail ↔ ∃ u ∈ L, m ∈ spread u := by
  simp only [Language.mem_mul, Language.mem_subst_iff_prod, spread]
  constructor
  · rintro ⟨g, hg, t, ⟨u, hu, ht⟩, rfl⟩
    exact ⟨u, hu, g, hg, t, ht, rfl⟩
  · rintro ⟨u, hu, g, hg, t, ht, rfl⟩
    exact ⟨g, hg, t, ⟨u, hu, ht⟩, rfl⟩

end Closure
end HardestContextFree

namespace Language

open HardestContextFree

/-- The **nondeterministic version** of a language `L` over `α`: the words of blocks
`[h₁₁ + ⋯ + h₁ₖ₁] ⋯ [hₙ₁ + ⋯ + hₙₖₙ]`, each `hᵢⱼ` a word over `α`, from whose blocks one can
choose one alternative each, `h₁ⱼ₁ ⋯ hₙⱼₙ`, to get a word of `L`. The letters `[`, `]` and `+`
are `.inr 0`, `.inr 1` and `.inr 2` (`HardestContextFree.encode`). -/
def ndVersion {α : Type u} (L : Language α) : Language (α ⊕ Fin 3) :=
  {x | ∃ (blocks : List (List (List α))) (cs : List (List α)),
    x = encode blocks ∧ List.Forall₂ (fun c b ↦ c ∈ b) cs blocks ∧ cs.flatten ∈ L}

/-- **Greibach's hardest context-free language**: the nondeterministic version of the Dyck
language over two bracket pairs. -/
def hardestLanguage : Language ((Bool ⊕ Bool) ⊕ Fin 3) :=
  ndVersion (dyckLanguage Bool)

/-- Membership of a word of nonempty blocks: a choice of one alternative per block. -/
theorem mem_ndVersion_encode {α : Type u} {L : Language α} {bs : List (List (List α))}
    (hbs : ∀ b ∈ bs, b ≠ []) :
    encode bs ∈ ndVersion L ↔
      ∃ cs : List (List α), List.Forall₂ (fun c b ↦ c ∈ b) cs bs ∧ cs.flatten ∈ L := by
  constructor
  · rintro ⟨bs', cs, h, hcs, hL⟩
    obtain rfl := encode_injective hbs (ne_nil_of_forall₂_mem hcs) h
    exact ⟨cs, hcs, hL⟩
  · rintro ⟨cs, hcs, hL⟩
    exact ⟨bs, cs, rfl, hcs, hL⟩

/-- **Coding the brackets** (Greibach 1973): over a countable bracket alphabet `α`, the
nondeterministic version of the Dyck language is the inverse image of the hardest language under
a word homomorphism, which codes each bracket of `α` by a word over two bracket pairs. -/
theorem exists_ndVersion_dyckLanguage_eq_preimage (α : Type u) [Countable α] :
    ∃ ψ : (α ⊕ α) ⊕ Fin 3 → List ((Bool ⊕ Bool) ⊕ Fin 3),
      ndVersion (dyckLanguage α) = {x | x.flatMap ψ ∈ hardestLanguage} := by
  classical
  obtain ⟨ι, hι⟩ := exists_injective_nat α
  refine ⟨liftMap (bracketCode ι), Set.ext fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨bs, cs, rfl, hcs, hD⟩
    refine ⟨bs.map (List.map (·.flatMap (bracketCode ι))), cs.map (·.flatMap (bracketCode ι)),
      flatMap_encode _ _, forall₂_mem_map_map_iff (S := id).mpr ⟨cs, hcs.flip, rfl⟩, ?_⟩
    rw [flatten_map_flatMap]
    exact (flatMap_bracketCode_mem_dyckLanguage_iff hι _).mpr hD
  · rintro ⟨bs', cs', hx, hcs', hD⟩
    obtain ⟨bs, rfl, rfl⟩ := exists_encode_of_flatMap_liftMap_eq (bracketCode_ne_nil ι) bs' x hx
    obtain ⟨cs, hcs, rfl⟩ := forall₂_mem_map_map_iff (S := id).mp hcs'
    rw [flatten_map_flatMap] at hD
    exact ⟨bs, cs, rfl, hcs.flip, (flatMap_bracketCode_mem_dyckLanguage_iff hι _).mp hD⟩

theorem cons_inr_notMem_dyckLanguage {V : Type*} (Y : V) (m : List (V ⊕ V)) :
    .inr Y :: m ∉ dyckLanguage V := by
  rw [mem_dyckLanguage_iff, evalWord_cons, ← closeGen_def]
  exact closeGen_mul_ne_one Y _

/-- **Greibach's theorem** (Greibach 1973, the main theorem): every context-free language is an
inverse homomorphic image of the hardest one, after a fixed prefix `x₀`. -/
theorem IsContextFree.exists_hardestLanguage {α : Type u} {L : Language α}
    (hL : L.IsContextFree) :
    ∃ (x₀ : List ((Bool ⊕ Bool) ⊕ Fin 3)) (φ : α → List ((Bool ⊕ Bool) ⊕ Fin 3)),
      ∀ w : List α, x₀ ++ w.flatMap φ ∈ hardestLanguage ↔ w ∈ L := by
  classical
  obtain ⟨V, _, X, φ, hφ, hLφ⟩ := hL.exists_shamir
  obtain ⟨ι, hι⟩ := exists_injective_nat V
  have he := flatMap_bracketCode_mem_dyckLanguage_iff hι
  set e := bracketCode ι
  let A : α → List (List (Bool ⊕ Bool)) := fun a ↦ (φ a).toList.map (·.flatMap e)
  let b₀ : List (List (Bool ⊕ Bool)) := if [] ∈ L then [e (.inl X), []] else [e (.inl X)]
  have hb₀ : e (.inl X) ∈ b₀ := by unfold b₀; split_ifs <;> simp
  let φ' : α → List ((Bool ⊕ Bool) ⊕ Fin 3) := fun a ↦
    if (φ a).Nonempty then block (A a) else [.inr 1]
  refine ⟨block b₀, φ', fun w ↦ ?_⟩
  by_cases hw : ∀ a ∈ w, (φ a).Nonempty
  · have hx : block b₀ ++ w.flatMap φ' = encode (b₀ :: w.map A) := by
      suffices w.flatMap φ' = encode (w.map A) by rw [this]; simp [encode]
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.flatMap_cons, ih fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)]
        simp [φ', hw a List.mem_cons_self, encode]
    have hne : ∀ b ∈ b₀ :: w.map A, b ≠ [] := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.ne_nil_of_mem hb₀
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        obtain ⟨v, hv⟩ := hw a ha
        exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
    rw [hardestLanguage, hx, mem_ndVersion_encode hne]
    constructor
    · rintro ⟨_, hcs, hD⟩
      obtain ⟨c₀, cs, hc₀, hcs', rfl⟩ := List.forall₂_cons_right_iff.mp hcs
      obtain ⟨ws, hws, rfl⟩ := forall₂_mem_map_map_iff.mp hcs'
      simp only [Finset.mem_toList] at hws
      rw [List.flatten_cons, flatten_map_flatMap] at hD
      have hc₀' : c₀ = e (.inl X) ∨ (c₀ = [] ∧ [] ∈ L) := by
        unfold b₀ at hc₀; split_ifs at hc₀ with h0 <;> simp_all
      rcases hc₀' with rfl | ⟨rfl, h0⟩
      · rw [← List.flatMap_cons, he] at hD
        exact ((hLφ w).mpr ⟨ws, hws, hD⟩).1
      · rw [List.nil_append, he] at hD
        cases hws with
        | nil => exact h0
        | cons hv _ =>
          obtain ⟨Y, m, rfl⟩ := hφ _ _ hv
          exact absurd hD (cons_inr_notMem_dyckLanguage _ _)
    · intro hwL
      by_cases hnil : w = []
      · subst hnil
        have h0 : [] ∈ b₀ := by unfold b₀; simp [hwL]
        exact ⟨[[]], .cons h0 .nil, nil_mem_dyckLanguage⟩
      · obtain ⟨ws, hws, hD⟩ := (hLφ w).mp ⟨hwL, hnil⟩
        refine ⟨e (.inl X) :: ws.map (·.flatMap e), .cons hb₀ ?_, ?_⟩
        · exact forall₂_mem_map_map_iff.mpr ⟨ws, by simpa using hws, rfl⟩
        · rw [List.flatten_cons, flatten_map_flatMap, ← List.flatMap_cons, he]
          exact hD
  · push Not at hw
    obtain ⟨a, ha, hφa⟩ := hw
    constructor
    · rintro ⟨bs, cs, hx, -, -⟩
      have hcount : ∀ b, (φ' b).count (.inr 0) ≤ (φ' b).count (.inr 1) := by
        intro b
        unfold φ'
        split_ifs
        · rw [count_block _ (by decide), count_block _ (by decide)]
        · simp
      have hlt := count_flatMap_lt hcount ha (by simp [φ', hφa])
      have h0 := count_encode bs (i := 0) (by decide)
      have h1 := count_encode bs (i := 1) (by decide)
      rw [← hx, List.count_append, count_block _ (by decide)] at h0 h1
      omega
    · intro hwL
      obtain ⟨ws, hws, -⟩ := (hLφ w).mp ⟨hwL, List.ne_nil_of_mem ha⟩
      have key : ∀ {w : List α} {ws : List (List (V ⊕ V))},
          List.Forall₂ (fun a v ↦ v ∈ φ a) w ws → ∀ a ∈ w, (φ a).Nonempty := by
        intro w ws h
        induction h with
        | nil => simp
        | cons hv _ ih =>
          rintro b (_ | ⟨_, hb⟩)
          · exact ⟨_, hv⟩
          · exact ih b hb
      exact absurd (key hws a ha) (by simpa [Finset.not_nonempty_iff_eq_empty] using hφa)


/-- Closure under substitution over a finite alphabet in any universe:
`Language.IsContextFree.subst` carried along an equivalence `α ≃ Fin n`. -/
theorem IsContextFree.subst_of_finite {α : Type u} [Finite α] {β : Type*} {L : Language α}
    {σ : α → Language β} (hL : L.IsContextFree) (hσ : ∀ a, (σ a).IsContextFree) :
    (L.subst σ).IsContextFree := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hfm : ∀ u : List (Fin n), u.flatMap (fun i ↦ [e.symm i]) = u.map e.symm := by
    intro u; induction u <;> simp_all
  let L' : Language (Fin n) := {u | u.flatMap (fun i ↦ [e.symm i]) ∈ L}
  have key : L.subst σ = L'.subst fun i ↦ σ (e.symm i) := by
    ext x
    simp only [mem_subst]
    constructor
    · rintro ⟨u, hu, ws, hws, rfl⟩
      refine ⟨u.map e, ?_, ws, ?_, rfl⟩
      · change (u.map e).flatMap _ ∈ L
        simpa [hfm] using hu
      · rw [List.forall₂_map_left_iff]; simpa using hws
    · rintro ⟨u, hu, ws, hws, rfl⟩
      refine ⟨u.map e.symm, ?_, ws, ?_, rfl⟩
      · change u.flatMap _ ∈ L at hu
        simpa [hfm] using hu
      · rw [List.forall₂_map_left_iff]; exact hws
  rw [key]
  exact (hL.preimage_flatMap _).subst fun i ↦ hσ _

open Classical in
/-- The nondeterministic version as a combination of `L` with regular pieces: the empty word if
`L` has it, and otherwise the words `[` (alternatives) (block boundaries) `u` spread with block
boundaries (alternatives) `]` for `u ∈ L`. -/
theorem ndVersion_eq {α : Type u} (L : Language α) :
    ndVersion L = (if [] ∈ L then 1 else 0) +
      {[.inr 0]} * pre α * (KStar.kstar (gap α) * L.subst tail) * post α * {[.inr 1]} := by
  ext x
  rw [mem_add, mem_context]
  constructor
  · rintro ⟨bs, cs, rfl, hcs, hL⟩
    cases bs with
    | nil =>
      cases hcs
      left
      rw [List.flatten_nil] at hL
      simp [hL]
    | cons b bs =>
      right
      obtain ⟨p, hp, n, hn, s, hs, h⟩ := exists_of_forall₂ hcs (List.cons_ne_nil _ _)
      exact ⟨p, hp, n, mem_kstar_gap_mul_subst.mpr ⟨_, hL, hn⟩, s, hs, h⟩
  · rintro (h | ⟨p, hp, m, hm, s, hs, rfl⟩)
    · split_ifs at h with h0
      · rw [mem_one] at h
        exact ⟨[], [], h, .nil, h0⟩
      · exact absurd h (by simp)
    · obtain ⟨u, hu, hn⟩ := mem_kstar_gap_mul_subst.mp hm
      obtain ⟨cs, hne, rfl, hk⟩ := exists_chain_of_mem_spread hn
      obtain ⟨bs, hbs, he⟩ := exists_encode_of_mem_chain hne hp hk hs
      exact ⟨bs, cs, he, hbs, hu⟩

/-- **The nondeterministic version of a context-free language is context-free**, over a finite
alphabet. -/
theorem isContextFree_ndVersion {α : Type u} [Finite α] {L : Language α}
    (hL : L.IsContextFree) : (ndVersion L).IsContextFree := by
  classical
  rw [ndVersion_eq]
  have hw := isContextFree_words (α := α)
  have hpre : (pre α).IsContextFree := (hw.mul (isContextFree_singleton _)).kstar
  have hpost : (post α).IsContextFree := ((isContextFree_singleton _).mul hw).kstar
  have hgap : (gap α).IsContextFree := (hpost.mul (isContextFree_singleton _)).mul hpre
  have htail : ∀ a : α, (tail a).IsContextFree := fun a ↦
    (isContextFree_singleton _).mul hgap.kstar
  refine IsContextFree.add ?_ ?_
  · split_ifs
    exacts [IsContextFree.one, IsContextFree.zero]
  · exact ((((isContextFree_singleton _).mul hpre).mul
      (hgap.kstar.mul (hL.subst_of_finite htail))).mul hpost).mul (isContextFree_singleton _)

/-- The hardest language is context-free. -/
theorem isContextFree_hardestLanguage : hardestLanguage.IsContextFree :=
  isContextFree_ndVersion (isContextFree_dyckLanguage Bool)

/-- The words `none (some _)*` form a regular language. -/
theorem isRegular_cons_none_map_some (β : Type*) :
    IsRegular ({v | ∃ w : List β, v = none :: w.map some} : Language (Option β)) := by
  let step : Option Bool → Option β → Option Bool
    | some false, none => some true
    | some true, some _ => some true
    | _, _ => none
  refine ⟨Option Bool, inferInstance, ⟨step, some false, {some true}⟩, ?_⟩
  have hnone : ∀ v : List (Option β), List.foldl step none v = none := by
    intro v; induction v with
    | nil => rfl
    | cons x v ih => exact ih
  have htrue : ∀ v : List (Option β),
      List.foldl step (some true) v = some true ↔ ∃ w : List β, v = w.map some := by
    intro v; induction v with
    | nil => exact ⟨fun _ ↦ ⟨[], rfl⟩, fun _ ↦ rfl⟩
    | cons x v ih =>
      cases x with
      | none =>
        simp only [List.foldl_cons]
        exact ⟨fun h ↦ by simp [step, hnone] at h, fun ⟨w, hw⟩ ↦ by cases w <;> simp at hw⟩
      | some b =>
        simp only [List.foldl_cons]
        refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
        · obtain ⟨w, rfl⟩ := ih.mp h
          exact ⟨b :: w, rfl⟩
        · cases w with
          | nil => simp at hw
          | cons c w =>
            simp only [List.map_cons, List.cons.injEq] at hw
            exact ih.mpr ⟨w, hw.2⟩
  ext v
  rw [DFA.mem_accepts]
  change List.foldl step (some false) v ∈ ({some true} : Set (Option Bool)) ↔
    ∃ w : List β, v = none :: w.map some
  rw [Set.mem_singleton_iff]
  cases v with
  | nil => simp [step]
  | cons x v =>
    cases x with
    | none =>
      change List.foldl step (some true) v = some true ↔ _
      rw [htrue]
      simp
    | some b => simp [step, hnone]

/-- **Conversely**, over a finite alphabet, a language read off the hardest language through a
prefix and a word homomorphism is context-free. -/
theorem isContextFree_of_hardestLanguage {α : Type u} [Finite α] {L : Language α}
    (x₀ : List ((Bool ⊕ Bool) ⊕ Fin 3)) (φ : α → List ((Bool ⊕ Bool) ⊕ Fin 3))
    (h : ∀ w : List α, x₀ ++ w.flatMap φ ∈ hardestLanguage ↔ w ∈ L) :
    L.IsContextFree := by
  let ψ : Option α → List ((Bool ⊕ Bool) ⊕ Fin 3) := fun o ↦ o.elim x₀ φ
  let er : Option α → List α := fun o ↦ o.elim [] fun a ↦ [a]
  have hψ : ∀ w : List α, (w.map some).flatMap ψ = w.flatMap φ := by
    intro w; induction w <;> simp_all [ψ]
  have her : ∀ w : List α, (w.map some).flatMap er = w := by
    intro w; induction w <;> simp_all [er]
  let S : Language (Option α) := {v | v.flatMap ψ ∈ hardestLanguage} ⊓
    {v | ∃ w : List α, v = none :: w.map some}
  have hK : IsContextFree (List.flatMap er '' S) :=
    ((isContextFree_hardestLanguage.preimage_flatMap ψ).inf_isRegular
      (isRegular_cons_none_map_some α)).image_flatMap er
  suffices hL : L = List.flatMap er '' S by rw [hL]; exact hK
  ext w
  constructor
  · intro hw
    refine ⟨none :: w.map some, ⟨?_, w, rfl⟩, ?_⟩
    · change (none :: w.map some).flatMap ψ ∈ hardestLanguage
      rw [List.flatMap_cons, hψ]
      exact (h w).mpr hw
    · rw [List.flatMap_cons, her]; rfl
  · rintro ⟨_, ⟨hv, u, rfl⟩, rfl⟩
    change (none :: u.map some).flatMap ψ ∈ hardestLanguage at hv
    rw [List.flatMap_cons, hψ] at hv
    rw [List.flatMap_cons, her]
    exact (h u).mp hv

end Language
