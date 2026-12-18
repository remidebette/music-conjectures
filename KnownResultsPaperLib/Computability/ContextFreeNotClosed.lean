module

public import KnownResultsPaperLib.Computability.NotContextFreeABC
public import PaperLib.Computability.ContextFree.Closure

/-!
# Context-free languages are not closed under intersection or complement

Over `Fin 3` (letters `0`, `1`, `2` for `a`, `b`, `c`), the languages `{aⁿ bⁿ cᵐ}`
(`Language.anbncm`) and `{aᵐ bⁿ cⁿ}` (`Language.ambncn`) are context-free, and their intersection
is `{aⁿ bⁿ cⁿ}`, which is not (`KnownResultsPaperLib/Computability/NotContextFreeABC.lean`). So
context-free languages are not closed under intersection
(`Language.exists_isContextFree_inf_not_isContextFree`). As they are closed under union, closure
under complement would give closure under intersection by De Morgan's law, so they are not closed
under complement either (`Language.exists_isContextFree_compl_not_isContextFree`).

Each of the two languages is a concatenation of a balanced block language `{xⁿ yⁿ}`, the image
of PaperLib's `{trueⁿ falseⁿ}` under a letter-to-letter homomorphism, with a Kleene star of one
letter; no grammar is written by hand.

Musical reading: two context-free harmony grammars can each match two parts of equal length, but
a phrase accepted by both, three parts of equal length, is beyond any single context-free grammar.

**Sources.** J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
Computation* (Addison-Wesley, 1979): non-closure under intersection is Theorem 6.4, p. 135, and
under complement the corollary following it, p. 135; closure under union, concatenation and
Kleene star is Theorem 6.1, p. 131. The Lean rests on PaperLib's
`Language.isContextFree_replicate_true_append_replicate_false`,
`Language.IsContextFree.image_flatMap`, `Language.IsContextFree.mul`,
`Language.IsContextFree.kstar`, `Language.IsContextFree.sup` and
`Language.isContextFree_singleton` (`PaperLib/Computability/ContextFree/Closure.lean`, release
v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open scoped Computability

namespace Language

/-- The language `{aⁿ bⁿ cᵐ}` over `Fin 3`. -/
def anbncm : Language (Fin 3) :=
  {w | ∃ n m : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate m 2}

/-- The language `{aᵐ bⁿ cⁿ}` over `Fin 3`. -/
def ambncn : Language (Fin 3) :=
  {w | ∃ m n : ℕ, w = List.replicate m 0 ++ List.replicate n 1 ++ List.replicate n 2}

private lemma mem_kstar_singleton {T : Type*} (c : T) (w : List T) :
    w ∈ ({[c]} : Language T)∗ ↔ ∃ m : ℕ, w = List.replicate m c := by
  rw [mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨0, rfl⟩
    | cons x S ih =>
      obtain ⟨hx, hS'⟩ := List.forall_mem_cons.mp hS
      obtain ⟨m, hm⟩ := ih hS'
      rw [show x = [c] from hx]
      exact ⟨m + 1, by rw [List.flatten_cons, hm]; rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨List.replicate m [c], ?_, fun y hy => ?_⟩
    · induction m with
      | zero => rfl
      | succ m ih => exact congrArg (c :: ·) ih
    · rw [(List.mem_replicate.mp hy).2]; rfl

/-- The balanced block language `{xⁿ yⁿ}` for two letters `x` and `y`. -/
private def balanced {T : Type*} (x y : T) : Language T :=
  {w | ∃ n : ℕ, w = List.replicate n x ++ List.replicate n y}

private lemma mem_balanced {T : Type*} {x y : T} {w : List T} :
    w ∈ balanced x y ↔ ∃ n : ℕ, w = List.replicate n x ++ List.replicate n y :=
  Iff.rfl

/-- `{xⁿ yⁿ}` is context-free for any two letters, as a homomorphic image of PaperLib's
`{trueⁿ falseⁿ}`. -/
private lemma isContextFree_balanced {T : Type*} (x y : T) : (balanced x y).IsContextFree := by
  let g : Bool → T := fun b => if b then x else y
  let f : Bool → List T := fun b => [g b]
  have hf : ∀ (b : Bool) (n : ℕ), (List.replicate n b).flatMap f = List.replicate n (g b) := by
    intro b n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  have heq : List.flatMap f ''
      {w : List Bool | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false} =
      balanced x y := by
    ext w
    constructor
    · rintro ⟨u, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [List.flatMap_append, hf, hf]; rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, by rw [List.flatMap_append, hf, hf]; rfl⟩
  exact heq ▸ isContextFree_replicate_true_append_replicate_false.image_flatMap f

private lemma anbncm_eq : anbncm = balanced 0 1 * ({[2]} : Language (Fin 3))∗ := by
  ext w
  rw [mem_mul]
  simp only [mem_balanced, mem_kstar_singleton]
  constructor
  · rintro ⟨n, m, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    exact ⟨n, m, rfl⟩

private lemma ambncn_eq : ambncn = ({[0]} : Language (Fin 3))∗ * balanced 1 2 := by
  ext w
  rw [mem_mul]
  simp only [mem_balanced, mem_kstar_singleton]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨m, n, by simp⟩

theorem isContextFree_anbncm : anbncm.IsContextFree :=
  anbncm_eq ▸ (isContextFree_balanced 0 1).mul (isContextFree_singleton _).kstar

theorem isContextFree_ambncn : ambncn.IsContextFree :=
  ambncn_eq ▸ (isContextFree_singleton _).kstar.mul (isContextFree_balanced 1 2)

/-- `{aⁿ bⁿ cᵐ} ∩ {aᵐ bⁿ cⁿ} = {aⁿ bⁿ cⁿ}`. -/
theorem anbncm_inf_ambncn : anbncm ⊓ ambncn = anbncn := by
  ext w
  change w ∈ anbncm ∧ w ∈ ambncn ↔ w ∈ anbncn
  constructor
  · rintro ⟨⟨n, m, rfl⟩, ⟨m', n', h⟩⟩
    have h0 := congrArg (List.count 0) h
    have h1 := congrArg (List.count 1) h
    have h2 := congrArg (List.count 2) h
    simp [List.count_replicate] at h0 h1 h2
    exact ⟨n, by rw [show m = n by omega]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, n, rfl⟩, ⟨n, n, rfl⟩⟩

/-- **Context-free languages are not closed under intersection** (Hopcroft and Ullman 1979,
Theorem 6.4, p. 135). -/
theorem exists_isContextFree_inf_not_isContextFree :
    ∃ L₁ L₂ : Language (Fin 3), L₁.IsContextFree ∧ L₂.IsContextFree ∧ ¬ (L₁ ⊓ L₂).IsContextFree :=
  ⟨anbncm, ambncn, isContextFree_anbncm, isContextFree_ambncn,
    anbncm_inf_ambncn ▸ not_isContextFree_anbncn⟩

/-- **Context-free languages are not closed under complement** (Hopcroft and Ullman 1979, the
corollary after Theorem 6.4, p. 135). -/
theorem exists_isContextFree_compl_not_isContextFree :
    ∃ L : Language (Fin 3), L.IsContextFree ∧ ¬ Lᶜ.IsContextFree := by
  by_contra hne
  have hcompl : ∀ L : Language (Fin 3), L.IsContextFree → Lᶜ.IsContextFree := fun L hL => by
    by_contra h
    exact hne ⟨L, hL, h⟩
  obtain ⟨L₁, L₂, h₁, h₂, hnot⟩ := exists_isContextFree_inf_not_isContextFree
  apply hnot
  have h := hcompl _ ((hcompl _ h₁).sup (hcompl _ h₂))
  rwa [compl_sup, compl_compl, compl_compl] at h

end Language
