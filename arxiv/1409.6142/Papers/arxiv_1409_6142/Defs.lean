module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Basic Notions on Mealy Automata, Duals, Minimizations, and Automaton Groups

This module formalizes complete deterministic automata, Mealy automata, invertibility,
reversibility, dual automata, production functions on finite words, generated semigroups and
groups bridged to `TreeAut` and `TreeAut.MealyAutomaton`, residual finiteness, equivalence of
group and semigroup finiteness, duality invariance of finiteness, Nerode equivalence and
minimization `𝔪(A)`, powers `A^n`, structural isomorphisms, the power minimization finiteness
criterion, and the two concrete 3-state benchmark automata.

## Source correspondence

* `arXiv:1409.6142v1`, Section 2 (Sections 2.1–2.2): Figures 1 and 2, Propositions 2 and 3,
  Lemma 4, and Section 3 (definition of `A^n`).

## Formalization notes

None. All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1409_6142

/-! ### Deterministic Automata, Mealy Automata, Invertibility, Reversibility, and Duality -/

/-- A deterministic complete automaton `(Q, X, δ)` with stateset `Q` and alphabet `X`. -/
@[ext] structure DetAutomaton (Q X : Type*) where
  /-- Transition function `δ i : Q → Q` associated with input letter `i : X`. -/
  δ : X → Q → Q

/-- A complete deterministic Mealy automaton `(Q, X, δ, ρ)` with stateset `Q`, alphabet `X`,
transition functions `δ_i : Q → Q`, and output functions `ρ_x : X → X`. -/
@[ext] structure Mealy (Q X : Type*) where
  /-- State transition function `δ_i(x)` moving state `x : Q` under input letter `i : X`. -/
  δ : X → Q → Q
  /-- Output function `ρ_x(i)` emitting output in `X` at state `x : Q` on input `i : X`. -/
  ρ : Q → X → X

namespace Mealy

variable {Q X : Type*}

/-- A Mealy automaton is invertible if every output map `ρ_x : X → X` is bijective. -/
def IsInvertible (A : Mealy Q X) : Prop := ∀ x : Q, Function.Bijective (A.ρ x)
theorem isInvertible_def (A : Mealy Q X) :
    A.IsInvertible = ∀ x : Q, Function.Bijective (A.ρ x) := by rfl
@[grind =] theorem isInvertible_iff (A : Mealy Q X) :
    A.IsInvertible ↔ ∀ x : Q, Function.Bijective (A.ρ x) := by rfl

/-- A Mealy automaton is reversible if every transition map `δ_i : Q → Q` is bijective. -/
def IsReversible (A : Mealy Q X) : Prop := ∀ i : X, Function.Bijective (A.δ i)
theorem isReversible_def (A : Mealy Q X) :
    A.IsReversible = ∀ i : X, Function.Bijective (A.δ i) := by rfl
@[grind =] theorem isReversible_iff (A : Mealy Q X) :
    A.IsReversible ↔ ∀ i : X, Function.Bijective (A.δ i) := by rfl

/-- The dual Mealy automaton `𝔡(A) = (X, Q, ρ, δ)` obtained by exchanging states and letters. -/
def dual (A : Mealy Q X) : Mealy X Q := ⟨A.ρ, A.δ⟩
theorem dual_def (A : Mealy Q X) : A.dual = ⟨A.ρ, A.δ⟩ := by rfl
@[simp, grind =] theorem dual_δ (A : Mealy Q X) (x : Q) (i : X) :
    A.dual.δ x i = A.ρ x i := by rfl
@[simp, grind =] theorem dual_ρ (A : Mealy Q X) (i : X) (x : Q) :
    A.dual.ρ i x = A.δ i x := by rfl
@[simp, grind =] theorem dual_dual (A : Mealy Q X) : A.dual.dual = A := by rfl
@[simp, grind =] theorem isInvertible_dual_iff (A : Mealy Q X) :
    A.dual.IsInvertible ↔ A.IsReversible := by exact Iff.rfl
@[simp, grind =] theorem isReversible_dual_iff (A : Mealy Q X) :
    A.dual.IsReversible ↔ A.IsInvertible := by exact Iff.rfl
theorem IsReversible.dual_isInvertible {A : Mealy Q X} (h : A.IsReversible) :
    A.dual.IsInvertible := A.isInvertible_dual_iff.mpr h
theorem IsInvertible.dual_isReversible {A : Mealy Q X} (h : A.IsInvertible) :
    A.dual.IsReversible := A.isReversible_dual_iff.mpr h

/-! ### Production Functions, Multi-Letter Transitions, and Cross-Duality Laws -/

/-- Production function `ρ_x : X* → X*` associated with state `x : Q`. -/
def prodState (A : Mealy Q X) : Q → List X → List X
  | _, [] => [] | x, i :: s => A.ρ x i :: A.prodState (A.δ i x) s
@[simp, grind =] theorem prodState_nil (A : Mealy Q X) (x : Q) : A.prodState x [] = [] := by rfl
@[simp, grind =] theorem prodState_cons (A : Mealy Q X) (x : Q) (i : X) (s : List X) :
    A.prodState x (i :: s) = A.ρ x i :: A.prodState (A.δ i x) s := by rfl
@[simp, grind =] theorem length_prodState (A : Mealy Q X) (x : Q) (s : List X) :
    (A.prodState x s).length = s.length := by induction s generalizing x <;> simp [*]
theorem isPrefix_prodState (A : Mealy Q X) (x : Q) {s t : List X} (h : s <+: t) :
    A.prodState x s <+: A.prodState x t := by
  induction s generalizing x t with
  | nil => simp
  | cons i _ ih =>
    rcases t with _ | ⟨j, t⟩; · simp at h
    obtain ⟨rfl, hst⟩ := List.cons_prefix_cons.mp h; simpa using ih (A.δ i x) hst

/-- Multi-letter state transition `(δ_{s_n} ∘ ⋯ ∘ δ_{s_1})(x)` of `x : Q` along `s : List X`. -/
def transitionWord (A : Mealy Q X) : Q → List X → Q
  | x, [] => x | x, i :: s => A.transitionWord (A.δ i x) s
@[simp, grind =] theorem transitionWord_nil (A : Mealy Q X) (x : Q) :
    A.transitionWord x [] = x := by rfl
@[simp, grind =] theorem transitionWord_cons (A : Mealy Q X) (x : Q) (i : X) (s : List X) :
    A.transitionWord x (i :: s) = A.transitionWord (A.δ i x) s := by rfl
@[simp, grind =] theorem transitionWord_append (A : Mealy Q X) (x : Q) (s t : List X) :
    A.transitionWord x (s ++ t) = A.transitionWord (A.transitionWord x s) t := by
  induction s generalizing x <;> simp [*]
@[simp, grind =] theorem prodState_append (A : Mealy Q X) (x : Q) (s t : List X) :
    A.prodState x (s ++ t) = A.prodState x s ++ A.prodState (A.transitionWord x s) t := by
  induction s generalizing x <;> simp [*]

/-- Production function `ρ_u = ρ_{x_n} ∘ ⋯ ∘ ρ_{x_1}` associated with `u : List Q`. -/
def prodWord (A : Mealy Q X) : List Q → List X → List X
  | [], s => s | x :: u, s => A.prodWord u (A.prodState x s)
@[simp, grind =] theorem prodWord_nil (A : Mealy Q X) (s : List X) :
    A.prodWord [] s = s := by rfl
@[simp, grind =] theorem prodWord_cons (A : Mealy Q X) (x : Q) (u : List Q) (s : List X) :
    A.prodWord (x :: u) s = A.prodWord u (A.prodState x s) := by rfl
theorem prodWord_singleton (A : Mealy Q X) (x : Q) :
    A.prodWord [x] = A.prodState x := funext fun _ ↦ by simp
@[simp, grind =] theorem prodWord_append (A : Mealy Q X) (u v : List Q) (s : List X) :
    A.prodWord (u ++ v) s = A.prodWord v (A.prodWord u s) := by
  induction u generalizing s <;> simp [*]
theorem prodWord_append_eq_comp (A : Mealy Q X) (u v : List Q) :
    A.prodWord (u ++ v) = A.prodWord v ∘ A.prodWord u := funext (A.prodWord_append u v)
@[simp, grind =] theorem prodWord_empty_word (A : Mealy Q X) (u : List Q) :
    A.prodWord u [] = [] := by induction u <;> simp [*]
@[simp, grind =] theorem length_prodWord (A : Mealy Q X) (u : List Q) (s : List X) :
    (A.prodWord u s).length = s.length := by induction u generalizing s <;> simp [*]
theorem isPrefix_prodWord (A : Mealy Q X) (u : List Q) {s t : List X} (h : s <+: t) :
    A.prodWord u s <+: A.prodWord u t := by
  induction u generalizing s t with
  | nil => simpa using h
  | cons x _ ih => simpa using ih (A.isPrefix_prodState x h)

/-- Single-letter output `ρ_u(i) : X` of state word `u : List Q` on input `i : X`. -/
def rhoWord (A : Mealy Q X) : List Q → X → X
  | [], i => i | x :: u, i => A.rhoWord u (A.ρ x i)
@[simp, grind =] theorem rhoWord_nil (A : Mealy Q X) (i : X) : A.rhoWord [] i = i := by rfl
@[simp, grind =] theorem rhoWord_cons (A : Mealy Q X) (x : Q) (u : List Q) (i : X) :
    A.rhoWord (x :: u) i = A.rhoWord u (A.ρ x i) := by rfl
@[simp, grind =] theorem rhoWord_append (A : Mealy Q X) (u v : List Q) (i : X) :
    A.rhoWord (u ++ v) i = A.rhoWord v (A.rhoWord u i) := by
  induction u generalizing i <;> simp [*]
theorem IsInvertible.bijective_rhoWord {A : Mealy Q X} (hA : A.IsInvertible) (u : List Q) :
    Function.Bijective (A.rhoWord u) := by
  induction u with
  | nil => exact Function.bijective_id
  | cons x u ih => exact ih.comp (hA x)
@[simp, grind =] theorem dual_rhoWord_eq_transitionWord (A : Mealy Q X) (s : List X) (x : Q) :
    A.dual.rhoWord s x = A.transitionWord x s := by induction s generalizing x <;> simp [*]
theorem IsReversible.bijective_transitionWord {A : Mealy Q X} (hRev : A.IsReversible)
    (s : List X) : Function.Bijective (fun x ↦ A.transitionWord x s) := by
  have h := hRev.dual_isInvertible.bijective_rhoWord s
  rwa [funext (A.dual_rhoWord_eq_transitionWord s)] at h
@[simp, grind =] theorem prodWord_cons_letter (A : Mealy Q X) (u : List Q) (i : X)
    (s : List X) : A.prodWord u (i :: s) = A.rhoWord u i :: A.prodWord (A.dual.prodState i u) s :=
  by induction u generalizing i s <;> simp [*]
@[grind =] theorem dual_prodWord_singleton (A : Mealy Q X) (s : List X) (x : Q) :
    A.dual.prodWord s [x] = [A.transitionWord x s] := by simp
theorem prodWord_word_append (A : Mealy Q X) (u : List Q) (s t : List X) :
    A.prodWord u (s ++ t) = A.prodWord u s ++ A.prodWord (A.dual.prodWord s u) t := by
  induction s generalizing u <;> simp [*]
theorem dual_prodWord_append (A : Mealy Q X) (s : List X) (u v : List Q) :
    A.dual.prodWord s (u ++ v) = A.dual.prodWord s u ++ A.dual.prodWord (A.prodWord u s) v :=
  A.dual.prodWord_word_append s u v
theorem dual_prodWord_cons_state (A : Mealy Q X) (s : List X) (x : Q) (u : List Q) :
    A.dual.prodWord s (x :: u) =
      A.transitionWord x s :: A.dual.prodWord (A.prodState x s) u := by
  simpa only [dual_prodWord_singleton, prodWord_singleton, List.singleton_append] using
    A.dual_prodWord_append s [x] u
theorem dual_prodWord_concat_state (A : Mealy Q X) (s : List X) (u : List Q) (x : Q) :
    A.dual.prodWord s (u ++ [x]) =
      A.dual.prodWord s u ++ [A.transitionWord x (A.prodWord u s)] := by
  rw [dual_prodWord_append, dual_prodWord_singleton]

/-! ### Generated Semigroup, Bridge to `TreeAut.MealyAutomaton`, and Generated Group -/

/-- The semigroup `⟨A⟩_+` of word mappings generated by `{A.prodState x | x : Q}`. -/
def generatedSemigroup (A : Mealy Q X) : Subsemigroup (Function.End (List X)) :=
  Subsemigroup.closure (Set.range fun x : Q ↦ (A.prodState x : Function.End (List X)))
theorem generatedSemigroup_def (A : Mealy Q X) : A.generatedSemigroup =
    Subsemigroup.closure (M := Function.End (List X))
      (Set.range fun x : Q ↦ (A.prodState x : Function.End (List X))) := by rfl
theorem prodState_mem_generatedSemigroup (A : Mealy Q X) (x : Q) :
    (A.prodState x : Function.End (List X)) ∈ A.generatedSemigroup :=
  Subsemigroup.subset_closure ⟨x, rfl⟩
theorem prodWord_mem_generatedSemigroup (A : Mealy Q X) {u : List Q} (hu : u ≠ []) :
    (A.prodWord u : Function.End (List X)) ∈ A.generatedSemigroup := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rcases u with _ | ⟨y, v⟩
    · rw [A.prodWord_singleton x]; exact A.prodState_mem_generatedSemigroup x
    · have hc : (A.prodWord (x :: y :: v) : Function.End (List X)) =
          @Mul.mul (Function.End (List X)) _ (A.prodWord (y :: v)) (A.prodState x) :=
        funext (A.prodWord_cons x (y :: v))
      rw [hc]
      exact A.generatedSemigroup.mul_mem
        (ih (List.cons_ne_nil y v)) (A.prodState_mem_generatedSemigroup x)
@[simp, grind =] theorem mem_generatedSemigroup_iff (A : Mealy Q X)
    {f : Function.End (List X)} : f ∈ A.generatedSemigroup ↔
      ∃ u : List Q, u ≠ [] ∧ (A.prodWord u : Function.End (List X)) = f := by
  refine ⟨Subsemigroup.closure_induction (fun g hg ↦ ?_) (fun _ _ _ _ h₁ h₂ ↦ ?_),
    fun ⟨u, hu, huf⟩ ↦ huf ▸ A.prodWord_mem_generatedSemigroup hu⟩
  · rcases hg with ⟨x, rfl⟩; exact ⟨[x], by simp, A.prodWord_singleton x⟩
  · rcases h₁ with ⟨u₁, _, rfl⟩; rcases h₂ with ⟨u₂, hu₂, rfl⟩
    exact ⟨u₂ ++ u₁, by simp [hu₂], funext (A.prodWord_append u₂ u₁)⟩

/-- Canonical invertible `TreeAut.MealyAutomaton Q X` associated with `(A, hA)`. -/
noncomputable def toCanonical (A : Mealy Q X) (hA : A.IsInvertible) :
    TreeAut.MealyAutomaton Q X :=
  ⟨fun x ↦ Equiv.ofBijective (A.ρ x) (A.isInvertible_iff.mp hA x), fun x i ↦ A.δ i x⟩
theorem toCanonical_def (A : Mealy Q X) (hA : A.IsInvertible) : A.toCanonical hA =
    ⟨fun x ↦ Equiv.ofBijective (A.ρ x) (A.isInvertible_iff.mp hA x), fun x i ↦ A.δ i x⟩ := by rfl
@[simp, grind =] theorem toCanonical_output_apply (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) (i : X) : (A.toCanonical hA).output x i = A.ρ x i :=
  Equiv.ofBijective_apply (A.ρ x) (A.isInvertible_iff.mp hA x) i
@[simp, grind =] theorem toCanonical_step (A : Mealy Q X) (hA : A.IsInvertible) (x : Q)
    (i : X) : (A.toCanonical hA).step x i = A.δ i x := by rfl
@[simp, grind =] theorem toCanonical_stepWord (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) (s : List X) : (A.toCanonical hA).stepWord x s = A.transitionWord x s := by
  induction s generalizing x <;> simp [*]

/-- Rooted tree automorphism `x_* ∈ TreeAut X` induced by state `x : Q` of invertible `A`. -/
noncomputable def stateToTreeAut (A : Mealy Q X) (hA : A.IsInvertible) (x : Q) : TreeAut X :=
  (A.toCanonical hA).toTreeAut x
theorem stateToTreeAut_def (A : Mealy Q X) (hA : A.IsInvertible) (x : Q) :
    A.stateToTreeAut hA x = (A.toCanonical hA).toTreeAut x := by rfl
@[simp, grind =] theorem stateToTreeAut_apply (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) (s : List X) : A.stateToTreeAut hA x s = A.prodState x s := by
  induction s generalizing x with
  | nil => simp [stateToTreeAut_def]
  | cons i _ ih =>
    rw [stateToTreeAut_def, TreeAut.MealyAutomaton.toTreeAut_cons, toCanonical_output_apply,
      toCanonical_step, prodState_cons, ← stateToTreeAut_def, ih]
theorem coe_stateToTreeAut (A : Mealy Q X) (hA : A.IsInvertible) (x : Q) :
    (A.stateToTreeAut hA x : List X → List X) = A.prodState x :=
  funext (A.stateToTreeAut_apply hA x)

/-- Rooted tree automorphism `u_* = x_n_* * ⋯ * x_1_* ∈ TreeAut X` induced by `u : List Q`. -/
noncomputable def wordToTreeAut (A : Mealy Q X) (hA : A.IsInvertible) : List Q → TreeAut X
  | [] => 1 | x :: u => A.wordToTreeAut hA u * A.stateToTreeAut hA x
@[simp, grind =] theorem wordToTreeAut_nil (A : Mealy Q X) (hA : A.IsInvertible) :
    A.wordToTreeAut hA [] = 1 := by rfl
@[simp, grind =] theorem wordToTreeAut_cons (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) (u : List Q) :
    A.wordToTreeAut hA (x :: u) = A.wordToTreeAut hA u * A.stateToTreeAut hA x := by rfl
@[grind =] theorem wordToTreeAut_singleton (A : Mealy Q X) (hA : A.IsInvertible) (x : Q) :
    A.wordToTreeAut hA [x] = A.stateToTreeAut hA x := by simp
@[simp, grind =] theorem wordToTreeAut_append (A : Mealy Q X) (hA : A.IsInvertible)
    (u v : List Q) :
    A.wordToTreeAut hA (u ++ v) = A.wordToTreeAut hA v * A.wordToTreeAut hA u := by
  induction u <;> simp [*, mul_assoc]
@[simp, grind =] theorem wordToTreeAut_replicate_flatten (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (k : ℕ) :
    A.wordToTreeAut hA (List.replicate k u).flatten = A.wordToTreeAut hA u ^ k := by
  induction k <;> simp [List.replicate_succ, pow_succ, *]
@[simp, grind =] theorem wordToTreeAut_apply (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (s : List X) : A.wordToTreeAut hA u s = A.prodWord u s := by
  induction u generalizing s <;> simp [*]
theorem coe_wordToTreeAut (A : Mealy Q X) (hA : A.IsInvertible) (u : List Q) :
    (A.wordToTreeAut hA u : List X → List X) = A.prodWord u :=
  funext (A.wordToTreeAut_apply hA u)
theorem wordToTreeAut_eq_iff (A : Mealy Q X) (hA : A.IsInvertible) {u v : List Q} :
    A.wordToTreeAut hA u = A.wordToTreeAut hA v ↔ A.prodWord u = A.prodWord v :=
  ⟨fun h ↦ by rw [← A.coe_wordToTreeAut hA u, ← A.coe_wordToTreeAut hA v, h],
    fun h ↦ TreeAut.ext fun s ↦ by simpa using congrFun h s⟩
theorem wordPrefix_wordToTreeAut_smul (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (w : ℕ → X) (n : ℕ) :
    TreeAut.wordPrefix (A.wordToTreeAut hA u • w) n = A.prodWord u (TreeAut.wordPrefix w n) := by
  rw [TreeAut.wordPrefix_smul, wordToTreeAut_apply]
@[simp, grind =] theorem firstLevelPerm_wordToTreeAut_apply (A : Mealy Q X)
    (hA : A.IsInvertible) (u : List Q) (i : X) :
    (A.wordToTreeAut hA u).firstLevelPerm i = A.rhoWord u i := by
  simpa [TreeAut.apply_singleton] using A.wordToTreeAut_apply hA u [i]
@[simp, grind =] theorem restrict_wordToTreeAut (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (s : List X) :
    (A.wordToTreeAut hA u).restrict s = A.wordToTreeAut hA (A.dual.prodWord s u) := by
  symm; rw [TreeAut.eq_restrict_iff]; intro t
  simp only [wordToTreeAut_apply, prodWord_word_append]
@[simp, grind =] theorem restrictLetter_wordToTreeAut (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (i : X) :
    (A.wordToTreeAut hA u).restrictLetter i = A.wordToTreeAut hA (A.dual.prodState i u) := by
  rw [TreeAut.restrictLetter_def, restrict_wordToTreeAut, prodWord_singleton]

/-- The automaton group `⟨A⟩ ≤ TreeAut X` generated by an invertible Mealy automaton `A`. -/
noncomputable def generatedGroup (A : Mealy Q X) (hA : A.IsInvertible) : Subgroup (TreeAut X) :=
  (A.toCanonical hA).automatonGroup
theorem generatedGroup_def (A : Mealy Q X) (hA : A.IsInvertible) :
    A.generatedGroup hA = (A.toCanonical hA).automatonGroup := by rfl
theorem generatedGroup_eq_closure (A : Mealy Q X) (hA : A.IsInvertible) :
    A.generatedGroup hA = Subgroup.closure (Set.range (A.stateToTreeAut hA)) := by
  rw [generatedGroup_def, TreeAut.MealyAutomaton.automatonGroup_def,
    TreeAut.MealyAutomaton.stateSet_def]; congr 1
theorem stateToTreeAut_mem_generatedGroup (A : Mealy Q X) (hA : A.IsInvertible) (x : Q) :
    A.stateToTreeAut hA x ∈ A.generatedGroup hA :=
  (A.toCanonical hA).toTreeAut_mem_automatonGroup x
theorem wordToTreeAut_mem_generatedGroup (A : Mealy Q X) (hA : A.IsInvertible) (u : List Q) :
    A.wordToTreeAut hA u ∈ A.generatedGroup hA := by
  induction u with
  | nil => exact (A.generatedGroup hA).one_mem
  | cons x _ ih =>
    exact (A.generatedGroup hA).mul_mem ih (A.stateToTreeAut_mem_generatedGroup hA x)
theorem isSelfSimilar_generatedGroup (A : Mealy Q X) (hA : A.IsInvertible) :
    TreeAut.IsSelfSimilar (A.generatedGroup hA) := (A.toCanonical hA).isSelfSimilar_automatonGroup
theorem fg_generatedGroup [Finite Q] (A : Mealy Q X) (hA : A.IsInvertible) :
    Group.FG (A.generatedGroup hA) := by
  rw [Group.fg_iff]
  let S₀ : Set (A.generatedGroup hA) :=
    Set.range fun x : Q ↦ ⟨A.stateToTreeAut hA x, A.stateToTreeAut_mem_generatedGroup hA x⟩
  refine ⟨S₀, Subgroup.map_injective (A.generatedGroup hA).subtype_injective ?_,
    Set.finite_range _⟩
  rw [MonoidHom.map_closure, show Subgroup.map (A.generatedGroup hA).subtype ⊤ =
    A.generatedGroup hA by ext g; simp]
  conv_rhs => rw [A.generatedGroup_eq_closure]
  congr 1; ext g; simp [S₀]

end Mealy

/-! ### Residual Finiteness of `TreeAut` and Automaton Groups -/

theorem residuallyFinite_treeAut {X : Type*} [Finite X] :
    Group.ResiduallyFinite (TreeAut X) := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex]; intro g hmem
  rw [← Subgroup.mem_bot, ← TreeAut.iInf_levelStabilizer_eq_bot (⊤ : Subgroup (TreeAut X)),
    Subgroup.mem_iInf]
  exact fun n ↦ hmem (TreeAut.levelStabilizer ⊤ n)

theorem residuallyFinite_subgroup_treeAut {X : Type*} [Finite X] (H : Subgroup (TreeAut X)) :
    Group.ResiduallyFinite H := by
  have _ : Group.ResiduallyFinite (TreeAut X) := residuallyFinite_treeAut; infer_instance

theorem Mealy.residuallyFinite_generatedGroup {Q X : Type*} [Finite X]
    (A : Mealy Q X) (hA : A.IsInvertible) : Group.ResiduallyFinite (A.generatedGroup hA) :=
  residuallyFinite_subgroup_treeAut (A.generatedGroup hA)

namespace Mealy

variable {Q X : Type*}

/-! ### Finiteness of Semigroup vs. Group and Duality Invariance -/

private def treeAutToEnd : TreeAut X →* Function.End (List X) :=
  ⟨⟨fun g ↦ (g : List X → List X), rfl⟩, fun _ _ ↦ rfl⟩
private theorem treeAutToEnd_word (A : Mealy Q X) (hA : A.IsInvertible) (u : List Q) :
    treeAutToEnd (A.wordToTreeAut hA u) = A.prodWord u := funext (A.wordToTreeAut_apply hA u)
private theorem treeAutToEnd_injective : Function.Injective (treeAutToEnd (X := X)) :=
  fun _ _ h ↦ TreeAut.ext fun w ↦ congrFun h w
private theorem stateToTreeAut_pow_mem_semigroup (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) {k : ℕ} (hk : 1 ≤ k) :
    treeAutToEnd ((A.stateToTreeAut hA x) ^ k) ∈ A.generatedSemigroup := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hrep : A.wordToTreeAut hA (List.replicate (1 + m) x) =
      (A.stateToTreeAut hA x) ^ (1 + m) := by
    simpa using A.wordToTreeAut_replicate_flatten hA [x] (1 + m)
  rw [← hrep, treeAutToEnd_word]; exact A.prodWord_mem_generatedSemigroup (by simp)

/-- An invertible Mealy automaton generates a finite group iff it generates a finite semigroup. -/
theorem finite_generatedGroup_iff_finite_generatedSemigroup
    (A : Mealy Q X) (hA : A.IsInvertible) :
    Finite (A.generatedGroup hA) ↔ Finite A.generatedSemigroup := by
  constructor
  · intro _
    refine (Set.finite_range fun g : A.generatedGroup hA ↦ treeAutToEnd g.1).subset
      fun f hf ↦ ?_
    obtain ⟨u, _, rfl⟩ := A.mem_generatedSemigroup_iff.mp hf
    exact ⟨⟨A.wordToTreeAut hA u, A.wordToTreeAut_mem_generatedGroup hA u⟩,
      A.treeAutToEnd_word hA u⟩
  · intro _
    rcases isEmpty_or_nonempty Q with _ | ⟨⟨x₀⟩⟩
    · rw [generatedGroup_eq_closure, Set.range_eq_empty, Subgroup.closure_empty]; infer_instance
    · have hpow : ∀ x : Q, ∃ k : ℕ, 1 ≤ k ∧ (A.stateToTreeAut hA x) ^ k = 1 := fun x ↦ by
        let g := A.stateToTreeAut hA x
        let φ : ℕ → A.generatedSemigroup := fun n ↦
          ⟨treeAutToEnd (g ^ (n + 1)), A.stateToTreeAut_pow_mem_semigroup hA x (by omega)⟩
        have hex : ∃ i j : ℕ, i ≠ j ∧ φ i = φ j := by
          by_contra! hinj
          have _ : Finite ℕ :=
            Finite.of_injective φ fun i j h ↦ by_contra fun hne ↦ hinj i j hne h
          exact not_finite ℕ
        obtain ⟨i, j, hij, heq⟩ := hex
        have hcancel : ∀ {a b : ℕ}, a < b → g ^ (a + 1) = g ^ (b + 1) →
            ∃ k : ℕ, 1 ≤ k ∧ g ^ k = 1 := fun {a b} hab hgab ↦
          ⟨b - a, by omega, mul_left_cancel (a := g ^ (a + 1)) (by
            rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, mul_one]; exact hgab.symm)⟩
        have hgij : g ^ (i + 1) = g ^ (j + 1) :=
          treeAutToEnd_injective (congrArg Subtype.val heq)
        exact (lt_or_gt_of_ne hij).elim (fun h ↦ hcancel h hgij) (fun h ↦ hcancel h hgij.symm)
      have hone : treeAutToEnd (1 : TreeAut X) ∈ A.generatedSemigroup :=
        let ⟨k, hk, hgk⟩ := hpow x₀; hgk ▸ A.stateToTreeAut_pow_mem_semigroup hA x₀ hk
      let H : Subgroup (TreeAut X) :=
        { carrier := {g | treeAutToEnd g ∈ A.generatedSemigroup ∧
            treeAutToEnd g⁻¹ ∈ A.generatedSemigroup}
          one_mem' := ⟨hone, by simpa using hone⟩
          mul_mem' := fun ha hb ↦ ⟨(map_mul treeAutToEnd _ _).symm ▸
              A.generatedSemigroup.mul_mem ha.1 hb.1,
            by rw [mul_inv_rev, map_mul]; exact A.generatedSemigroup.mul_mem hb.2 ha.2⟩
          inv_mem' := fun ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
      have hle : A.generatedGroup hA ≤ H := by
        rw [generatedGroup_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, rfl⟩
        refine ⟨by simpa using A.stateToTreeAut_pow_mem_semigroup hA x (k := 1) (by omega), ?_⟩
        obtain ⟨k, hk, hgk⟩ := hpow x
        rcases Nat.eq_or_lt_of_le hk with rfl | hk2
        · rw [pow_one] at hgk; simpa [hgk] using hone
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
          have hinv : (A.stateToTreeAut hA x)⁻¹ = (A.stateToTreeAut hA x) ^ (m + 1) := by
            rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact hgk
          exact hinv ▸ A.stateToTreeAut_pow_mem_semigroup hA x (by omega)
      exact Finite.of_injective
        (fun g : A.generatedGroup hA ↦ (⟨treeAutToEnd g.1, (hle g.2).1⟩ : A.generatedSemigroup))
        (fun _ _ h ↦ Subtype.ext (treeAutToEnd_injective (congrArg Subtype.val h)))

private theorem finite_dual_generatedSemigroup_of_finite [Finite Q] (A : Mealy Q X)
    (_ : Finite A.generatedSemigroup) : Finite A.dual.generatedSemigroup := by
  classical
  let profile : List X → (Q → Q) × (A.generatedSemigroup → Q → Q) :=
    fun s ↦ (fun x ↦ A.transitionWord x s, fun f x ↦ A.transitionWord x (f.1 s))
  have hdet : ∀ {s₁ s₂ : List X}, profile s₁ = profile s₂ →
      A.dual.prodWord s₁ = A.dual.prodWord s₂ := fun {s₁ s₂} hp ↦ by
    have hp1 : ∀ x : Q, A.transitionWord x s₁ = A.transitionWord x s₂ :=
      fun x ↦ congrFun (congrArg Prod.fst hp) x
    have hp2 : ∀ (f : A.generatedSemigroup) (x : Q),
        A.transitionWord x (f.1 s₁) = A.transitionWord x (f.1 s₂) :=
      fun f x ↦ congrFun (congrFun (congrArg Prod.snd hp) f) x
    funext u; induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton v x ih =>
      rw [dual_prodWord_concat_state, dual_prodWord_concat_state, ih]
      rcases eq_or_ne v [] with rfl | hv
      · simp [hp1 x]
      · simpa using hp2 ⟨A.prodWord v, A.prodWord_mem_generatedSemigroup hv⟩ x
  let rep : A.dual.generatedSemigroup → List X :=
    fun g ↦ Classical.choose (A.dual.mem_generatedSemigroup_iff.mp g.2)
  refine Finite.of_injective (fun g ↦ profile (rep g)) fun g₁ g₂ h ↦ Subtype.ext ?_
  rw [← (Classical.choose_spec (A.dual.mem_generatedSemigroup_iff.mp g₁.2)).2,
    ← (Classical.choose_spec (A.dual.mem_generatedSemigroup_iff.mp g₂.2)).2]
  exact hdet h

/-- A Mealy automaton over finite stateset and alphabet generates a finite semigroup iff its
dual generates a finite semigroup. -/
theorem finite_generatedSemigroup_iff_dual [Finite Q] [Finite X] (A : Mealy Q X) :
    Finite A.generatedSemigroup ↔ Finite A.dual.generatedSemigroup :=
  ⟨A.finite_dual_generatedSemigroup_of_finite,
    fun h ↦ A.dual_dual ▸ A.dual.finite_dual_generatedSemigroup_of_finite h⟩

/-- An invertible-reversible Mealy automaton over finite stateset and alphabet generates a
finite group iff its dual generates a finite group. -/
theorem finite_generatedGroup_iff_dual [Finite Q] [Finite X] (A : Mealy Q X)
    (hInv : A.IsInvertible) (hRev : A.IsReversible) :
    Finite (A.generatedGroup hInv) ↔ Finite (A.dual.generatedGroup hRev.dual_isInvertible) := by
  rw [A.finite_generatedGroup_iff_finite_generatedSemigroup hInv,
    A.dual.finite_generatedGroup_iff_finite_generatedSemigroup hRev.dual_isInvertible,
    A.finite_generatedSemigroup_iff_dual]

/-! ### Nerode Equivalence and Minimization `𝔪(A)` -/

/-- Level-`k` Nerode approximation `x ≡_k y` on states of `A`. -/
def nerodeStep (A : Mealy Q X) : ℕ → Q → Q → Prop
  | 0, x, y => ∀ i : X, A.ρ x i = A.ρ y i
  | k + 1, x, y => A.nerodeStep k x y ∧ ∀ i : X, A.nerodeStep k (A.δ i x) (A.δ i y)
@[simp, grind =] theorem nerodeStep_zero_iff (A : Mealy Q X) (x y : Q) :
    A.nerodeStep 0 x y ↔ ∀ i : X, A.ρ x i = A.ρ y i := by rfl
@[simp, grind =] theorem nerodeStep_succ_iff (A : Mealy Q X) (k : ℕ) (x y : Q) :
    A.nerodeStep (k + 1) x y ↔
      A.nerodeStep k x y ∧ ∀ i : X, A.nerodeStep k (A.δ i x) (A.δ i y) := by rfl
theorem nerodeStep_refl (A : Mealy Q X) (k : ℕ) (x : Q) : A.nerodeStep k x x := by
  induction k generalizing x <;> simp [*]
theorem nerodeStep_symm (A : Mealy Q X) {k : ℕ} {x y : Q} (h : A.nerodeStep k x y) :
    A.nerodeStep k y x := by
  induction k generalizing x y with
  | zero => exact fun i ↦ (h i).symm
  | succ _ ih => exact ⟨ih h.1, fun i ↦ ih (h.2 i)⟩
theorem nerodeStep_trans (A : Mealy Q X) {k : ℕ} {x y z : Q}
    (hxy : A.nerodeStep k x y) (hyz : A.nerodeStep k y z) : A.nerodeStep k x z := by
  induction k generalizing x y z with
  | zero => exact fun i ↦ (hxy i).trans (hyz i)
  | succ _ ih => exact ⟨ih hxy.1 hyz.1, fun i ↦ ih (hxy.2 i) (hyz.2 i)⟩
theorem equivalence_nerodeStep (A : Mealy Q X) (k : ℕ) : Equivalence (A.nerodeStep k) :=
  ⟨A.nerodeStep_refl k, A.nerodeStep_symm, A.nerodeStep_trans⟩
theorem nerodeStep_antitone (A : Mealy Q X) {m n : ℕ} (hmn : m ≤ n) {x y : Q}
    (h : A.nerodeStep n x y) : A.nerodeStep m x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with | zero => exact h | succ _ ih => exact ih h.1
theorem nerodeStep_iff_prodState_eq_of_length_le (A : Mealy Q X) (k : ℕ) (x y : Q) :
    A.nerodeStep k x y ↔
      ∀ s : List X, s.length ≤ k + 1 → A.prodState x s = A.prodState y s := by
  induction k generalizing x y with
  | zero =>
    refine ⟨fun h s hs ↦ ?_, fun h i ↦ by simpa using h [i] (by simp)⟩
    rcases s with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp_all
  | succ k ih =>
    rw [nerodeStep_succ_iff, ih]
    refine ⟨fun ⟨hk, hstep⟩ s hs ↦ ?_, fun h ↦
      ⟨fun s hs ↦ h s (by omega), fun i ↦ (ih _ _).mpr fun t ht ↦ ?_⟩⟩
    · rcases s with _ | ⟨i, t⟩; · simp
      have h0 : A.ρ x i = A.ρ y i := by simpa using hk [i] (by simp)
      rw [prodState_cons, prodState_cons, h0,
        (ih (A.δ i x) (A.δ i y)).mp (hstep i) t (by simpa using hs)]
    · exact (List.cons.inj (h (i :: t) (by simpa using ht))).2

/-- Nerode equivalence `x ≡ y` on states of `A`. -/
def nerodeEquiv (A : Mealy Q X) (x y : Q) : Prop := ∀ k : ℕ, A.nerodeStep k x y
theorem nerodeEquiv_def (A : Mealy Q X) (x y : Q) :
    A.nerodeEquiv x y = ∀ k : ℕ, A.nerodeStep k x y := by rfl
@[grind =] theorem nerodeEquiv_iff_forall_nerodeStep (A : Mealy Q X) (x y : Q) :
    A.nerodeEquiv x y ↔ ∀ k : ℕ, A.nerodeStep k x y := by rfl
theorem nerodeEquiv_iff_prodState_eq (A : Mealy Q X) {x y : Q} :
    A.nerodeEquiv x y ↔ A.prodState x = A.prodState y :=
  ⟨fun h ↦ funext fun s ↦ (A.nerodeStep_iff_prodState_eq_of_length_le s.length x y).mp
    (h s.length) s (by omega),
   fun h k ↦ (A.nerodeStep_iff_prodState_eq_of_length_le k x y).mpr fun s _ ↦ congrFun h s⟩
theorem nerodeEquiv_iff_stateToTreeAut_eq (A : Mealy Q X) (hA : A.IsInvertible) {x y : Q} :
    A.nerodeEquiv x y ↔ A.stateToTreeAut hA x = A.stateToTreeAut hA y := by
  rw [nerodeEquiv_iff_prodState_eq, ← A.wordToTreeAut_singleton hA x,
    ← A.wordToTreeAut_singleton hA y, A.wordToTreeAut_eq_iff hA,
    prodWord_singleton, prodWord_singleton]
theorem equivalence_nerodeEquiv (A : Mealy Q X) : Equivalence A.nerodeEquiv :=
  ⟨fun x k ↦ A.nerodeStep_refl k x, fun h k ↦ A.nerodeStep_symm (h k),
   fun h₁ h₂ k ↦ A.nerodeStep_trans (h₁ k) (h₂ k)⟩

/-- Setoid of Nerode equivalence on `Q`. -/
def nerodeSetoid (A : Mealy Q X) : Setoid Q := ⟨A.nerodeEquiv, A.equivalence_nerodeEquiv⟩

theorem exists_nerodeStep_eq_nerodeEquiv [Finite Q] (A : Mealy Q X) :
    ∃ K : ℕ, ∀ k ≥ K, A.nerodeStep k = A.nerodeEquiv := by
  classical
  let _ : Fintype (Q × Q) := Fintype.ofFinite (Q × Q)
  let w : Q × Q → ℕ := fun p ↦ if h : ¬ A.nerodeEquiv p.1 p.2 then
    Classical.choose (not_forall.mp h) else 0
  refine ⟨Finset.univ.sup w, fun k hk ↦ ?_⟩
  ext x y; refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy k⟩
  by_contra hne
  have hle : w (x, y) ≤ k := (Finset.le_sup (f := w) (Finset.mem_univ (x, y))).trans hk
  have hw : w (x, y) = Classical.choose (not_forall.mp hne) := by dsimp only [w]; split_ifs; rfl
  exact Classical.choose_spec (not_forall.mp hne) (A.nerodeStep_antitone (hw ▸ hle) hxy)

/-- Stateset `Q / ≡` of the minimized Mealy automaton `𝔪(A)`. -/
def MinState (A : Mealy Q X) : Type _ := Quotient A.nerodeSetoid
/-- Quotient projection `Q → A.MinState` onto Nerode classes. -/
def toMin (A : Mealy Q X) (x : Q) : A.MinState := Quotient.mk A.nerodeSetoid x
theorem toMin_surjective (A : Mealy Q X) : Function.Surjective A.toMin := Quotient.exists_rep
theorem MinState.ind {A : Mealy Q X} {motive : A.MinState → Prop}
    (h : ∀ x : Q, motive (A.toMin x)) (q : A.MinState) : motive q :=
  let ⟨x, hx⟩ := A.toMin_surjective q; hx ▸ h x
/-- Nonemptiness of `A.MinState` when `Q` is nonempty. -/
instance instNonemptyMinState [Nonempty Q] (A : Mealy Q X) : Nonempty A.MinState :=
  ⟨A.toMin (Classical.arbitrary Q)⟩
/-- Finiteness of `A.MinState` when `Q` is finite. -/
instance instFiniteMinState [Finite Q] (A : Mealy Q X) : Finite A.MinState :=
  Finite.of_surjective A.toMin A.toMin_surjective
@[simp, grind =] theorem toMin_eq_iff (A : Mealy Q X) {x y : Q} :
    A.toMin x = A.toMin y ↔ A.nerodeEquiv x y := Quotient.eq
theorem toMin_eq_iff_prodState_eq (A : Mealy Q X) {x y : Q} :
    A.toMin x = A.toMin y ↔ A.prodState x = A.prodState y :=
  A.toMin_eq_iff.trans A.nerodeEquiv_iff_prodState_eq

/-- The minimization `𝔪(A) = (Q / ≡, X, δ̃, ρ̃)` of `A`. -/
def minimize (A : Mealy Q X) : Mealy A.MinState X :=
  ⟨fun i ↦ Quotient.map' (A.δ i) fun _ _ h k ↦ (h (k + 1)).2 i,
   Quotient.lift A.ρ fun _ _ h ↦ funext (h 0)⟩
@[simp, grind =] theorem minimize_δ_toMin (A : Mealy Q X) (i : X) (x : Q) :
    A.minimize.δ i (A.toMin x) = A.toMin (A.δ i x) := by rfl
@[simp, grind =] theorem minimize_ρ_toMin (A : Mealy Q X) (x : Q) (i : X) :
    A.minimize.ρ (A.toMin x) i = A.ρ x i := by rfl
@[simp, grind =] theorem minimize_prodState_toMin_apply (A : Mealy Q X) (x : Q) (s : List X) :
    A.minimize.prodState (A.toMin x) s = A.prodState x s := by
  induction s generalizing x <;> simp [*]
theorem minimize_prodState_toMin (A : Mealy Q X) (x : Q) :
    A.minimize.prodState (A.toMin x) = A.prodState x :=
  funext (A.minimize_prodState_toMin_apply x)
theorem minimize_prodState_injective (A : Mealy Q X) :
    Function.Injective A.minimize.prodState := fun q₁ q₂ h ↦ by
  obtain ⟨x₁, rfl⟩ := A.toMin_surjective q₁; obtain ⟨x₂, rfl⟩ := A.toMin_surjective q₂
  exact A.toMin_eq_iff_prodState_eq.mpr
    ((A.minimize_prodState_toMin x₁).symm.trans (h.trans (A.minimize_prodState_toMin x₂)))
@[simp, grind =] theorem range_minimize_prodState (A : Mealy Q X) :
    Set.range A.minimize.prodState = Set.range A.prodState := by
  rw [← A.toMin_surjective.range_comp]
  exact congrArg Set.range (funext A.minimize_prodState_toMin)

/-- Canonical bijection between `A.MinState` and `Set.range A.prodState`. -/
noncomputable def minStateEquivProdRange (A : Mealy Q X) : A.MinState ≃ Set.range A.prodState :=
  Equiv.ofBijective (fun q ↦ ⟨A.minimize.prodState q, A.range_minimize_prodState ▸ ⟨q, rfl⟩⟩)
    ⟨fun _ _ h ↦ A.minimize_prodState_injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨A.toMin x, Subtype.ext ((A.minimize_prodState_toMin x).trans hx)⟩⟩

@[simp, grind =] theorem isInvertible_minimize_iff (A : Mealy Q X) :
    A.minimize.IsInvertible ↔ A.IsInvertible :=
  ⟨fun h x ↦ h (A.toMin x), fun h q ↦ let ⟨x, hx⟩ := A.toMin_surjective q; hx ▸ h x⟩
theorem IsInvertible.minimize {A : Mealy Q X} (hA : A.IsInvertible) :
    A.minimize.IsInvertible := A.isInvertible_minimize_iff.mpr hA
@[simp, grind =] theorem minimize_stateToTreeAut_toMin (A : Mealy Q X) (hA : A.IsInvertible)
    (x : Q) : A.minimize.stateToTreeAut hA.minimize (A.toMin x) = A.stateToTreeAut hA x :=
  TreeAut.ext fun s ↦ by simp
@[simp, grind =] theorem generatedSemigroup_minimize (A : Mealy Q X) :
    A.minimize.generatedSemigroup = A.generatedSemigroup := by
  apply le_antisymm <;> rw [generatedSemigroup_def, Subsemigroup.closure_le]
  · rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := A.toMin_surjective q
    dsimp only; rw [A.minimize_prodState_toMin x]; exact A.prodState_mem_generatedSemigroup x
  · rintro _ ⟨x, rfl⟩
    dsimp only; rw [← A.minimize_prodState_toMin x]
    exact A.minimize.prodState_mem_generatedSemigroup (A.toMin x)
@[simp, grind =] theorem generatedGroup_minimize (A : Mealy Q X) (hA : A.IsInvertible) :
    A.minimize.generatedGroup hA.minimize = A.generatedGroup hA := by
  rw [generatedGroup_eq_closure, generatedGroup_eq_closure, ← A.toMin_surjective.range_comp]
  exact congrArg (Subgroup.closure ∘ Set.range) (funext (A.minimize_stateToTreeAut_toMin hA))

/-! ### Powers `A^n` of a Mealy Automaton -/

/-- The `n`-th power `A^n` of `A`, with stateset `List.Vector Q n` (`Q^n`), transitions
`δ_i : Q^n → Q^n`, and outputs `ρ_u : X → X`. -/
def pow (A : Mealy Q X) (n : ℕ) : Mealy (List.Vector Q n) X :=
  ⟨fun i u ↦ ⟨A.dual.prodState i u.toList, by simp [u.toList_length]⟩,
   fun u ↦ A.rhoWord u.toList⟩
theorem pow_def (A : Mealy Q X) (n : ℕ) :
    A.pow n = ⟨fun i u ↦ ⟨A.dual.prodState i u.toList, by simp [u.toList_length]⟩,
      fun u ↦ A.rhoWord u.toList⟩ := by rfl
@[simp, grind =] theorem toList_pow_δ (A : Mealy Q X) (n : ℕ) (i : X) (u : List.Vector Q n) :
    ((A.pow n).δ i u).toList = A.dual.prodState i u.toList := by rfl
@[simp, grind =] theorem pow_ρ_apply (A : Mealy Q X) (n : ℕ) (u : List.Vector Q n) (i : X) :
    (A.pow n).ρ u i = A.rhoWord u.toList i := by rfl
@[grind =] theorem pow_zero_ρ (A : Mealy Q X) (u : List.Vector Q 0) (i : X) :
    (A.pow 0).ρ u i = i := by simp
@[simp, grind =] theorem pow_prodState_apply (A : Mealy Q X) (n : ℕ) (u : List.Vector Q n)
    (s : List X) : (A.pow n).prodState u s = A.prodWord u.toList s := by
  induction s generalizing u <;> simp [*]
theorem pow_prodState (A : Mealy Q X) (n : ℕ) (u : List.Vector Q n) :
    (A.pow n).prodState u = A.prodWord u.toList := funext (A.pow_prodState_apply n u)
@[simp, grind =] theorem toList_pow_transitionWord (A : Mealy Q X) (n : ℕ) (u : List.Vector Q n)
    (s : List X) : ((A.pow n).transitionWord u s).toList = A.dual.prodWord s u.toList := by
  induction s generalizing u <;> simp [*]
theorem IsInvertible.pow {A : Mealy Q X} (hA : A.IsInvertible) (n : ℕ) :
    (A.pow n).IsInvertible := fun u ↦ hA.bijective_rhoWord u.toList
@[simp, grind =] theorem pow_stateToTreeAut (A : Mealy Q X) (hA : A.IsInvertible)
    (n : ℕ) (u : List.Vector Q n) :
    (A.pow n).stateToTreeAut (hA.pow n) u = A.wordToTreeAut hA u.toList :=
  TreeAut.ext fun s ↦ by simp
theorem pow_δ_eq_levelHom_dual (A : Mealy Q X) (hRev : A.IsReversible)
    (n : ℕ) (i : X) (u : List.Vector Q n) :
    (A.pow n).δ i u =
      TreeAut.levelHom n (A.dual.stateToTreeAut hRev.dual_isInvertible i) u := by
  apply Subtype.ext; change ((A.pow n).δ i u).toList =
    (TreeAut.levelHom n (A.dual.stateToTreeAut hRev.dual_isInvertible i) u).toList
  rw [toList_pow_δ, TreeAut.levelHom_toList, stateToTreeAut_apply]
theorem pow_transitionWord_eq_levelHom_dual (A : Mealy Q X) (hRev : A.IsReversible)
    (n : ℕ) (u : List.Vector Q n) (s : List X) :
    (A.pow n).transitionWord u s =
      TreeAut.levelHom n (A.dual.wordToTreeAut hRev.dual_isInvertible s) u := by
  apply Subtype.ext; change ((A.pow n).transitionWord u s).toList =
    (TreeAut.levelHom n (A.dual.wordToTreeAut hRev.dual_isInvertible s) u).toList
  rw [toList_pow_transitionWord, TreeAut.levelHom_toList, wordToTreeAut_apply]
theorem IsReversible.pow {A : Mealy Q X} (hRev : A.IsReversible) (n : ℕ) :
    (A.pow n).IsReversible := fun i ↦ by
  rw [funext (A.pow_δ_eq_levelHom_dual hRev n i)]
  exact (TreeAut.levelHom n (A.dual.stateToTreeAut hRev.dual_isInvertible i)).bijective

/-! ### Structural Isomorphism and the Power Minimization Finiteness Lemma -/

/-- Isomorphism of Mealy automata over a common alphabet `X` (up to state relabeling). -/
@[ext] structure Iso {Q₁ Q₂ X : Type*} (A : Mealy Q₁ X) (B : Mealy Q₂ X) where
  /-- Bijection between the statesets of `A` and `B`. -/
  stateEquiv : Q₁ ≃ Q₂
  /-- Commutation with state transitions `δ_i` for every `i : X`. -/
  map_δ : ∀ (i : X) (x : Q₁), stateEquiv (A.δ i x) = B.δ i (stateEquiv x)
  /-- Preservation of output maps `ρ_x` at every state `x : Q₁`. -/
  map_ρ : ∀ (x : Q₁) (i : X), B.ρ (stateEquiv x) i = A.ρ x i

/-- Structural isomorphism between Mealy automata allowing state and alphabet bijections. -/
@[ext] structure StructIso {Q₁ Q₂ X₁ X₂ : Type*} (A : Mealy Q₁ X₁) (B : Mealy Q₂ X₂) where
  /-- Bijection between the statesets of `A` and `B`. -/
  stateEquiv : Q₁ ≃ Q₂
  /-- Bijection between the alphabets of `A` and `B`. -/
  alphabetEquiv : X₁ ≃ X₂
  /-- Equivariance of state transitions under `(stateEquiv, alphabetEquiv)`. -/
  map_δ : ∀ (i : X₁) (x : Q₁), stateEquiv (A.δ i x) = B.δ (alphabetEquiv i) (stateEquiv x)
  /-- Equivariance of output maps under `(stateEquiv, alphabetEquiv)`. -/
  map_ρ : ∀ (x : Q₁) (i : X₁), B.ρ (stateEquiv x) (alphabetEquiv i) = alphabetEquiv (A.ρ x i)

/-- Every fixed-alphabet `Mealy.Iso` induces a `Mealy.StructIso` with identity alphabet map. -/
def Iso.toStructIso {Q₁ Q₂ X : Type*} {A : Mealy Q₁ X} {B : Mealy Q₂ X} (e : Iso A B) :
    StructIso A B := ⟨e.stateEquiv, Equiv.refl X, e.map_δ, e.map_ρ⟩
/-- Reflexive `Mealy.Iso`. -/
def Iso.refl (A : Mealy Q X) : Iso A A := ⟨Equiv.refl Q, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Symmetric `Mealy.Iso`. -/
def Iso.symm {Q₁ Q₂ : Type*} {A : Mealy Q₁ X} {B : Mealy Q₂ X} (e : Iso A B) : Iso B A :=
  ⟨e.stateEquiv.symm, fun _ _ ↦ e.stateEquiv.injective (by simp [e.map_δ]),
    fun y i ↦ by simpa using (e.map_ρ (e.stateEquiv.symm y) i).symm⟩
/-- Transitive composition of `Mealy.Iso`. -/
def Iso.trans {Q₁ Q₂ Q₃ : Type*} {A : Mealy Q₁ X} {B : Mealy Q₂ X} {C : Mealy Q₃ X}
    (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C :=
  ⟨e₁.stateEquiv.trans e₂.stateEquiv, fun _ _ ↦ by simp [e₁.map_δ, e₂.map_δ],
    fun _ _ ↦ by simp [e₂.map_ρ, e₁.map_ρ]⟩
@[simp, grind =] theorem Iso.prodState_stateEquiv {Q₁ Q₂ : Type*} {A : Mealy Q₁ X}
    {B : Mealy Q₂ X} (e : Iso A B) (x : Q₁) (s : List X) :
    B.prodState (e.stateEquiv x) s = A.prodState x s := by
  induction s generalizing x <;> simp [*, e.map_ρ, ← e.map_δ]
theorem StructIso.prodState_map {Q₁ Q₂ X₁ X₂ : Type*} {A : Mealy Q₁ X₁} {B : Mealy Q₂ X₂}
    (e : StructIso A B) (x : Q₁) (s : List X₁) :
    B.prodState (e.stateEquiv x) (s.map e.alphabetEquiv) =
      (A.prodState x s).map e.alphabetEquiv := by
  induction s generalizing x <;> simp [*, e.map_ρ, ← e.map_δ]

private def treeAutMapFun {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (g : TreeAut X₁) : TreeAut X₂ :=
  ⟨(Equiv.listEquivOfEquiv e).symm.trans (g.toPerm.trans (Equiv.listEquivOfEquiv e)),
    fun _ ↦ by simp [Equiv.listEquivOfEquiv],
    fun {v w} h ↦ by
      obtain ⟨t, rfl⟩ := h; simp only [Equiv.trans_apply, Equiv.listEquivOfEquiv]
      obtain ⟨r, hr⟩ := g.isPrefix_apply (v := List.map e.symm v)
        (w := List.map e.symm (v ++ t)) (by rw [List.map_append]; exact List.prefix_append _ _)
      exact ⟨List.map e r, by simp [← List.map_append, ← hr]⟩⟩
private theorem treeAutMapFun_apply {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (g : TreeAut X₁)
    (w : List X₂) : treeAutMapFun e g w = (g (w.map e.symm)).map e := by rfl
private def treeAutMapEquiv {X₁ X₂ : Type*} (e : X₁ ≃ X₂) : TreeAut X₁ ≃* TreeAut X₂ where
  toFun := treeAutMapFun e
  invFun := treeAutMapFun e.symm
  left_inv _ := TreeAut.ext fun _ ↦ by simp [treeAutMapFun_apply, List.map_map]
  right_inv _ := TreeAut.ext fun _ ↦ by simp [treeAutMapFun_apply, List.map_map]
  map_mul' _ _ := TreeAut.ext fun _ ↦ by simp [treeAutMapFun_apply, List.map_map]
private theorem treeAutMapEquiv_apply {X₁ X₂ : Type*} (e : X₁ ≃ X₂) (g : TreeAut X₁)
    (w : List X₂) : (treeAutMapEquiv e).toMonoidHom g w = (g (w.map e.symm)).map e := by rfl

/-- If the minimizations of two invertible Mealy automata are structurally isomorphic, then the
two automata generate isomorphic groups. -/
noncomputable def generatedGroupMulEquivOfMinStructIso {Q₁ Q₂ X₁ X₂ : Type*}
    {A : Mealy Q₁ X₁} {B : Mealy Q₂ X₂} (hA : A.IsInvertible) (hB : B.IsInvertible)
    (e : StructIso A.minimize B.minimize) :
    A.generatedGroup hA ≃* B.generatedGroup hB := by
  have himg : (A.generatedGroup hA).map (treeAutMapEquiv e.alphabetEquiv).toMonoidHom =
      B.generatedGroup hB := by
    rw [← A.generatedGroup_minimize hA, ← B.generatedGroup_minimize hB,
      generatedGroup_eq_closure, generatedGroup_eq_closure, MonoidHom.map_closure]
    congr 1; ext g; constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; refine ⟨e.stateEquiv q, TreeAut.ext fun w ↦ ?_⟩
      rw [treeAutMapEquiv_apply, stateToTreeAut_apply, stateToTreeAut_apply,
        ← e.prodState_map]; simp [List.map_map]
    · rintro ⟨q₂, rfl⟩
      refine ⟨A.minimize.stateToTreeAut hA.minimize (e.stateEquiv.symm q₂),
        ⟨e.stateEquiv.symm q₂, rfl⟩, TreeAut.ext fun w ↦ ?_⟩
      rw [treeAutMapEquiv_apply, stateToTreeAut_apply, stateToTreeAut_apply,
        ← e.prodState_map]; simp [List.map_map]
  exact ((A.generatedGroup hA).equivMapOfInjective (treeAutMapEquiv e.alphabetEquiv).toMonoidHom
    (treeAutMapEquiv e.alphabetEquiv).injective).trans (MulEquiv.subgroupCongr himg)

/-- Fixed-alphabet isomorphism of minimizations yields identical subgroups in `TreeAut X`. -/
theorem generatedGroup_eq_of_minIso {Q₁ Q₂ : Type*}
    {A : Mealy Q₁ X} {B : Mealy Q₂ X} (hA : A.IsInvertible) (hB : B.IsInvertible)
    (e : Iso A.minimize B.minimize) : A.generatedGroup hA = B.generatedGroup hB := by
  rw [← A.generatedGroup_minimize hA, ← B.generatedGroup_minimize hB,
    generatedGroup_eq_closure, generatedGroup_eq_closure]
  congr 1; ext g; refine ⟨fun ⟨q, hq⟩ ↦ ⟨e.stateEquiv q, ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨e.stateEquiv.symm q, ?_⟩⟩
  · exact (TreeAut.ext fun w ↦ by simp [e.prodState_stateEquiv]).trans hq
  · exact (TreeAut.ext fun w ↦ by
      simp only [stateToTreeAut_apply]; exact e.symm.prodState_stateEquiv q w).trans hq

/-- Fixed-alphabet specialization of `generatedGroupMulEquivOfMinStructIso`. -/
noncomputable def generatedGroupMulEquivOfMinIso {Q₁ Q₂ : Type*}
    {A : Mealy Q₁ X} {B : Mealy Q₂ X} (hA : A.IsInvertible) (hB : B.IsInvertible)
    (e : Iso A.minimize B.minimize) : A.generatedGroup hA ≃* B.generatedGroup hB :=
  generatedGroupMulEquivOfMinStructIso hA hB e.toStructIso

/-- If an invertible Mealy automaton over a finite stateset `Q` satisfies `𝔪(A^p) ≅ 𝔪(A^q)` for
some `p < q`, then `A` generates a finite group. -/
theorem finite_generatedGroup_of_iso_minimize_pow [Finite Q]
    (A : Mealy Q X) (hA : A.IsInvertible) {p q : ℕ} (hpq : p < q)
    (hIso : Nonempty (Iso (A.pow p).minimize (A.pow q).minimize)) :
    Finite (A.generatedGroup hA) := by
  obtain ⟨e⟩ := hIso
  have hrange : Set.range (A.pow q).prodState = Set.range (A.pow p).prodState := by
    rw [← (A.pow q).range_minimize_prodState, ← (A.pow p).range_minimize_prodState]
    ext f; refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.stateEquiv.symm y, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨e.stateEquiv x, (funext (e.prodState_stateEquiv x)).trans hx⟩⟩
    exact (funext fun s ↦ (e.prodState_stateEquiv (e.stateEquiv.symm y) s).symm).trans
      (by simpa using hy)
  have hstep : ∀ w : List Q, w.length = q →
      ∃ u : List Q, u.length = p ∧ A.prodWord w = A.prodWord u := fun w hw ↦ by
    let wv : List.Vector Q q := ⟨w, hw⟩
    obtain ⟨u, hu⟩ : (A.pow q).prodState wv ∈ Set.range (A.pow p).prodState :=
      hrange ▸ ⟨wv, rfl⟩
    rw [pow_prodState, pow_prodState] at hu; exact ⟨u.toList, u.toList_length, hu.symm⟩
  have hshort : ∀ n : ℕ, ∀ w : List Q, w.length = n →
      ∃ u : List Q, u.length < q ∧ A.prodWord w = A.prodWord u := fun n ↦
    Nat.strong_induction_on n fun m ih w hlen ↦ by
      by_cases hlt : m < q
      · exact ⟨w, hlen ▸ hlt, rfl⟩
      · obtain ⟨u₁, hu₁_len, hu₁_eq⟩ := hstep (w.take q) (by simp [hlen]; omega)
        let w' := u₁ ++ w.drop q
        have hw' : A.prodWord w = A.prodWord w' := by
          conv_lhs => rw [← List.take_append_drop q w]
          rw [prodWord_append_eq_comp, hu₁_eq, ← prodWord_append_eq_comp]
        obtain ⟨u, hu_len, hu_eq⟩ := ih w'.length (by simp [w', hu₁_len, hlen]; omega) w' rfl
        exact ⟨u, hu_len, hw'.trans hu_eq⟩
  rw [A.finite_generatedGroup_iff_finite_generatedSemigroup hA]
  refine (Set.finite_range fun v : (k : Fin q) × List.Vector Q k.1 ↦
      (A.prodWord v.2.toList : Function.End (List X))).subset fun f hf ↦ ?_
  obtain ⟨w, _, rfl⟩ := A.mem_generatedSemigroup_iff.mp hf
  obtain ⟨u, hu_len, hu_eq⟩ := hshort w.length w rfl
  exact ⟨⟨⟨u.length, hu_len⟩, ⟨u, rfl⟩⟩, hu_eq.symm⟩

end Mealy

/-! ### Concrete 3-State Mealy Automata (Connected 4-Letter and Disconnected 3-Letter) -/

private def figConnDelta : Fin 4 → Fin 3 → Fin 3
  | 0, q => q | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1
  | 2, q => q | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1
private def figConnRho : Fin 3 → Fin 4 → Fin 4
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 0

/-- The connected 3-state, 4-letter invertible-reversible Mealy automaton on states
`Fin 3` (`0 = x`, `1 = y`, `2 = z`) and alphabet `Fin 4` (`0 = 1, 1 = 2, 2 = 3, 3 = 4`). -/
def figConnAutomaton : Mealy (Fin 3) (Fin 4) := ⟨figConnDelta, figConnRho⟩
@[simp, grind =] theorem figConnAutomaton_δ_apply (i : Fin 4) (q : Fin 3) :
    figConnAutomaton.δ i q =
      if i = 0 then q else if i = 1 then (if q = 0 then 0 else if q = 1 then 2 else 1)
      else if i = 2 then q else (if q = 0 then 2 else if q = 1 then 0 else 1) := by
  fin_cases i <;> fin_cases q <;> rfl
@[simp, grind =] theorem figConnAutomaton_ρ_apply (q : Fin 3) (i : Fin 4) :
    figConnAutomaton.ρ q i =
      if q = 2 then (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0)
      else (if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2) := by
  fin_cases q <;> fin_cases i <;> rfl
theorem isInvertible_figConnAutomaton : figConnAutomaton.IsInvertible := by
  intro q; fin_cases q <;> decide
theorem isReversible_figConnAutomaton : figConnAutomaton.IsReversible := by
  intro i; fin_cases i <;> decide

private def figDiscDelta : Fin 3 → Fin 3 → Fin 3
  | 0, q => q | 1, q => q | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1
private def figDiscRho : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 1, i => i | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2

/-- The disconnected 3-state, 3-letter invertible-reversible Mealy automaton on states
`Fin 3` (`0 = x`, `1 = y`, `2 = z`) and alphabet `Fin 3` (`0 = 1`, `1 = 2`, `2 = 3`). -/
def figDiscAutomaton : Mealy (Fin 3) (Fin 3) := ⟨figDiscDelta, figDiscRho⟩
@[simp, grind =] theorem figDiscAutomaton_δ_apply (i q : Fin 3) :
    figDiscAutomaton.δ i q =
      if i = 2 then (if q = 0 then 0 else if q = 1 then 2 else 1) else q := by
  fin_cases i <;> fin_cases q <;> rfl
@[simp, grind =] theorem figDiscAutomaton_ρ_apply (q i : Fin 3) :
    figDiscAutomaton.ρ q i =
      if q = 0 then (if i = 0 then 0 else if i = 1 then 2 else 1) else if q = 1 then i
      else (if i = 0 then 1 else if i = 1 then 0 else 2) := by
  fin_cases q <;> fin_cases i <;> rfl
theorem isInvertible_figDiscAutomaton : figDiscAutomaton.IsInvertible := by
  intro q; fin_cases q <;> decide
theorem isReversible_figDiscAutomaton : figDiscAutomaton.IsReversible := by
  intro i; fin_cases i <;> decide

end Papers.arxiv_1409_6142

end
