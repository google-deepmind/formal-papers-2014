module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi-Minh-Tam Nguyen, Viet-Trung Vu,
   The-Vinh Doan, Duc-Khanh Tran, "Resolution in Linguistic First Order Logic based on Linear
   Symmetrical Hedge Algebra", arXiv:1403.6237, https://arxiv.org/abs/1403.6237. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_6237.FreeHedgeAlgebra
public import Papers.arxiv_1403_6237.Resolution

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FinCases

/-!
# Worked Example `eg:RT` and Formalization-Notes Counterexamples

This module formalizes:
1. Three public counterexamples under standard Lean axioms substantiating the Case-1 boundary and
   quantifier clarifications documented in `Papers/arxiv_1403_6237/README.md` (`## Formalization
   Notes`):
   - `counterexample_neutral_predicate_soundness`: unrestricted interpretations allowing `I(P) = W`
     satisfy `{P^⊤, P^⊥}`, whereas binary resolution derives `(□, ⊤)` in one step.
   - `counterexample_weak_disjunction_soundness`: the literal weak side condition `W ≤ a ⊔ b`
     (`main.tex:471`) derives `(□, W)` from the non-neutrally satisfiable set `{P^⊥, P^W}` and
     violates `α > W` (`main.tex:444`).
   - `counterexample_fixed_derivation_incompleteness`: an unsatisfiable clause set admitting an
     infinite resolution derivation (`defi:derivable`) that never contains `□`, showing why
     `theo:completeness` (`main.tex:522-525`) requires existential quantification over derivations.
2. Worked Example `eg:RT` (`main.tex:550-615`) on the concrete four-hedge infinite truth domain
   `ExampleTruthDomain`, including both explicit resolution refutation trees
   `exampleRefutation_LTrue` (`eg:RT2`, reliability `LTrue`) and `exampleRefutation_True` (`ex:RT3`,
   reliability `True`), serving simultaneously as joint non-vacuity witnesses on intended-domain
   objects.

## Main definitions

- `PropLang`, `InfLang`: minimal first-order languages for the formalization-note counterexamples.
- `ExampleLang`, `exampleClause1` .. `exampleClause7`, `exampleClauseSet`: the seven-clause
  knowledge base of Example `eg:RT` (`main.tex:558-566`).
- `exampleRefutation_LTrue`, `exampleRefutation_True`: explicit `ResolutionTree` refutations
  achieving reliabilities `ExampleTruthDomain.vLTrue` (`eg:RT2`) and `ExampleTruthDomain.vTrue`
  (`ex:RT3`).

## Main results

- `counterexample_neutral_predicate_soundness`, `counterexample_weak_disjunction_soundness`,
  `counterexample_fixed_derivation_incompleteness`: formalization-note counterexamples.
- `example_clauseSet_unsatisfiable`, `example_joint_witness_completeness`: unsatisfiability and
  joint non-vacuity witnesses for `resolution_sound_and_complete` and `theo:HerbrandI`.
- `ExtendedIntTruthDomain`, `example_completeTruthDomain_quantifiers`: infinite non-degenerate
  instance of `LinguisticTruthDomain` and `CompleteTruthDomain` witnessing quantified formula
  evaluation (`Formula.all`, `Formula.ex`, `SatisfiesFormula`, `LogicallyEquivalent`).
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe t

/-! ### Counterexamples 1a & 1b: Neutral Predicate and Weak Disjunction (`main.tex:243, 471`) -/

section NeutralAndWeakCounterexamples

/-- Minimal propositional language with a single `0`-ary predicate symbol `P`. -/
abbrev PropLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Unit
    | _ + 1 => Empty

/-- The `0`-ary atom `P` in `PropLang`. -/
def propAtom : Atom PropLang ℕ := ⟨0, (), Fin.elim0⟩

private theorem vars_singleton_propAtom {τ : Type t} (v : τ) :
    Clause.vars ({⟨propAtom, v⟩} : Clause PropLang ℕ τ) = ∅ := by
  ext x
  rw [Clause.mem_vars_iff]
  simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro lit rfl hx
  rw [Literal.vars_eq_atom_vars, Atom.mem_vars_iff] at hx
  rcases hx with ⟨i, _⟩
  exact Fin.elim0 i

private theorem isMGUAtom_propAtom :
    IsMGUAtom (Language.Term.var (L := PropLang) (α := ℕ)) propAtom propAtom := by
  rw [isMGUAtom_iff]
  exact ⟨isUnifierAtom_iff.mpr rfl, fun σ _ => ⟨σ, fun _ => rfl⟩⟩

/-- **Counterexample 1a (`main.tex:243, 259-267, 286, 522-525`)**:
On any `LinguisticTruthDomain τ`, the clause set `S = { {P^⊤}, {P^⊥} }` is satisfiable under
unrestricted interpretations allowing `I(P) = W`, yet derives `(□, ⊤)` in a single binary
resolution step — demonstrating that predicate valuations must be restricted to non-neutral values
`X̄ \ {W}` (matching `defi:truth_domain`, `main.tex:121`). -/
theorem counterexample_neutral_predicate_soundness {τ : Type t} [LinguisticTruthDomain τ] :
    let R₁ : ReliableClause PropLang ℕ τ := ReliableClause.ofClause {⟨propAtom, ⊤⟩}
    let R₂ : ReliableClause PropLang ℕ τ := ReliableClause.ofClause {⟨propAtom, ⊥⟩}
    let S : ClauseSet PropLang ℕ τ := {R₁.clause, R₂.clause}
    SatisfiableClauseSet S ∧
      IsBinaryResolvent (ReliableClause.ofClause emptyClause) R₁ R₂ := by
  intro R₁ R₂ S
  constructor
  · apply constant_neutral_satisfies_of_empty_not_mem
    rintro (h | h)
    · have : (⟨propAtom, (⊤ : τ)⟩ : Literal PropLang ℕ τ) ∈ emptyClause := by
        rw [h]; rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _
      rw [emptyClause_eq_empty] at this
      exact Finset.notMem_empty _ this
    · have : (⟨propAtom, (⊥ : τ)⟩ : Literal PropLang ℕ τ) ∈ emptyClause := by
        rw [h]; rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _
      rw [emptyClause_eq_empty] at this
      exact Finset.notMem_empty _ this
  · rw [isBinaryResolvent_iff]
    refine ⟨?_, ⟨propAtom, ⊤⟩, ⟨propAtom, ⊥⟩,
      by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
      by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
      ?_, ?_, Language.Term.var, isMGUAtom_propAtom, ?_, ?_⟩
    · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause,
        vars_singleton_propAtom, vars_singleton_propAtom]
      exact Finset.disjoint_empty_left ∅
    · simp only [top_inf_eq]
      exact LinguisticTruthDomain.bot_lt_neutral
    · simp only [top_sup_eq]
      exact LinguisticTruthDomain.neutral_lt_top
    · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause,
        ReliableClause.ofClause_clause, Clause.subst_id]
      ext x
      rw [emptyClause_eq_empty, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
      simp
    · rw [ReliableClause.ofClause_reliability, ReliableClause.ofClause_reliability,
        ReliableClause.ofClause_reliability, combineReliability_eq]
      simp [LinguisticTruthDomain.lneg_bot]

/-- **Counterexample 1b (`main.tex:444, 471`)**:
On any `LinguisticTruthDomain τ`, the clause set `S = { {P^⊥}, {P^W} }` is satisfiable under a
**non-neutral** interpretation (`I(P) = ⊥ ≠ W`), yet the literal weak disjunction side condition
`W ≤ a ⊔ b` (`main.tex:471`) derives `(□, W)` in one step — refuting soundness and violating the
reliability condition `α > W` (`main.tex:444`). -/
theorem counterexample_weak_disjunction_soundness {τ : Type t} [LinguisticTruthDomain τ] :
    let R₁ : ReliableClause PropLang ℕ τ := ReliableClause.ofClause {⟨propAtom, ⊥⟩}
    let R₂ : ReliableClause PropLang ℕ τ :=
      ReliableClause.ofClause {⟨propAtom, LinguisticTruthDomain.neutral⟩}
    let S : ClauseSet PropLang ℕ τ := {R₁.clause, R₂.clause}
    SatisfiableClauseSetNonNeutral S ∧
      IsLiteralBinaryResolvent emptyClause LinguisticTruthDomain.neutral R₁ R₂ := by
  intro R₁ R₂ S
  constructor
  · rw [satisfiableClauseSetNonNeutral_iff]
    refine ⟨PUnit, ⟨PUnit.unit⟩,
      ⟨fun {n} f _ => Empty.elim f, fun {n} r _ => ⊥⟩, ?_, ?_⟩
    · rw [Interpretation.isNonNeutral_iff]
      intro n r xs
      exact ne_of_lt LinguisticTruthDomain.bot_lt_neutral
    · rw [satisfiesClauseSet_iff]
      intro C hC
      rw [satisfiesClause_iff]
      intro ρ
      rw [Interpretation.neutral_le_evalClause_iff]
      rcases hC with rfl | rfl
      · refine ⟨⟨propAtom, ⊥⟩,
          by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _, ?_⟩
        rw [evalLiteral_eq, evalAtom_eq]
        change LinguisticTruthDomain.neutral ≤ evalLitVal (⊥ : τ) (⊥ : τ)
        have hlt : (⊥ : τ) < LinguisticTruthDomain.neutral := LinguisticTruthDomain.bot_lt_neutral
        have hnot : ¬ (evalLitVal (⊥ : τ) (⊥ : τ) < LinguisticTruthDomain.neutral) := by
          rw [evalLitVal_lt_neutral_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> exact lt_asymm hlt (by assumption)
        exact not_lt.mp hnot
      · refine ⟨⟨propAtom, LinguisticTruthDomain.neutral⟩,
          by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _, ?_⟩
        rw [evalLiteral_eq, evalLitVal_neutral_right]
  · rw [isLiteralBinaryResolvent_iff]
    refine ⟨?_, ⟨propAtom, ⊥⟩, ⟨propAtom, LinguisticTruthDomain.neutral⟩,
      by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
      by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
      ?_, ?_, Language.Term.var, isMGUAtom_propAtom, ?_, ?_⟩
    · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause,
        vars_singleton_propAtom, vars_singleton_propAtom]
      exact Finset.disjoint_empty_left ∅
    · simp only [bot_inf_eq]
      exact LinguisticTruthDomain.bot_lt_neutral
    · simp only [bot_sup_eq, le_refl]
    · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause, Clause.subst_id]
      ext x
      rw [emptyClause_eq_empty, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
      simp
    · rw [ReliableClause.ofClause_reliability, ReliableClause.ofClause_reliability,
        combineReliability_eq]
      simp [LinguisticTruthDomain.lneg_bot]

end NeutralAndWeakCounterexamples

/-! ### Counterexample 3: Fixed Derivation Incompleteness (`main.tex:522-525`) -/

section FixedDerivationCounterexample

/-- First-order language with constant `a`, unary function `f`, and unary predicates `P, Q`. -/
abbrev InfLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => Empty
  Relations
    | 1 => Bool
    | _ => Empty

/-- Constant term `a` in `InfLang`. -/
def infConstA : InfLang.Term ℕ :=
  Language.Term.func (L := InfLang) (l := 0) () Fin.elim0

/-- Unary function application `f(t)` in `InfLang`. -/
def infAppF (t : InfLang.Term ℕ) : InfLang.Term ℕ :=
  Language.Term.func (L := InfLang) (l := 1) () fun _ => t

private def infIterF : ℕ → InfLang.Term ℕ
  | 0 => infConstA
  | k + 1 => infAppF (infIterF k)

private theorem infIterF_varFinset (k : ℕ) : (infIterF k).varFinset = ∅ := by
  induction k with
  | zero =>
    unfold infIterF infConstA
    ext x
    simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold infIterF infAppF
    ext x
    simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists]
    intro _ h
    rw [ih] at h
    exact Finset.notMem_empty _ h

private theorem infIterF_subst (σ : ℕ → InfLang.Term ℕ) (k : ℕ) :
    (infIterF k).subst σ = infIterF k := by
  conv_rhs => rw [← term_subst_var (infIterF k)]
  exact term_subst_congr fun x hx => by rw [infIterF_varFinset] at hx; exact absurd hx (by simp)

private theorem termSize_infIterF (k : ℕ) : termSize (infIterF k) = k + 1 := by
  induction k with
  | zero =>
    unfold infIterF infConstA
    rw [termSize_func]
    simp
  | succ k ih =>
    unfold infIterF infAppF
    rw [termSize_func]
    simp [ih]
    omega

private theorem infIterF_injective : Function.Injective infIterF := by
  intro a b h
  have := congrArg termSize h
  rw [termSize_infIterF, termSize_infIterF] at this
  omega

/-- Unary atom `P(t)` in `InfLang`. -/
def infAtomP (t : InfLang.Term ℕ) : Atom InfLang ℕ := ⟨1, false, fun _ => t⟩

/-- Unary atom `Q(t)` in `InfLang`. -/
def infAtomQ (t : InfLang.Term ℕ) : Atom InfLang ℕ := ⟨1, true, fun _ => t⟩

private theorem vars_singleton_ground_atom {τ : Type t} {b : Bool} {k : ℕ} (v : τ) :
    Clause.vars ({⟨⟨1, b, fun _ => infIterF k⟩, v⟩} : Clause InfLang ℕ τ) = ∅ := by
  ext x
  rw [Clause.mem_vars_iff]
  simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro lit rfl hx
  rw [Literal.vars_eq_atom_vars, Atom.mem_vars_iff] at hx
  rcases hx with ⟨_, hi⟩
  change x ∈ (infIterF k).varFinset at hi
  rw [infIterF_varFinset] at hi
  exact Finset.notMem_empty _ hi

private theorem isMGUAtom_ground_var_unary {b : Bool} (k : ℕ) :
    let γ : ℕ → InfLang.Term ℕ := fun v => if v = 0 then infIterF k else Language.Term.var v
    IsMGUAtom γ ⟨1, b, fun _ => infIterF k⟩ ⟨1, b, fun _ => Language.Term.var 0⟩ := by
  intro γ
  rw [isMGUAtom_iff]
  constructor
  · rw [isUnifierAtom_iff, Atom.subst_mk, Atom.subst_mk]
    congr 1; funext _
    rw [infIterF_subst]
    simp [γ, Language.Term.subst]
  · intro σ hσ
    rw [isUnifierAtom_iff, Atom.subst_mk, Atom.subst_mk] at hσ
    simp only [Atom.mk.injEq, heq_eq_eq, true_and] at hσ
    have h0 : infIterF k = σ 0 := by
      have := congrFun hσ 0
      simpa [infIterF_subst, Language.Term.subst] using this
    refine ⟨σ, fun v => ?_⟩
    dsimp only [γ]
    split_ifs with hv
    · subst hv; rw [infIterF_subst]; exact h0
    · rfl

/-- **Counterexample 3 (`main.tex:522-525`)**:
On any `LinguisticTruthDomain τ`, the 4-clause set
`S = { {P(a)^⊤}, {P(a)^⊥}, {Q(a)^⊤}, {Q(x)^⊥, Q(f(x))^⊤} }` is unsatisfiable (over non-neutral
interpretations), yet admits an infinite resolution derivation `seq : ℕ → Set (ReliableClause ...)`
satisfying `defi:derivable` (`main.tex:495-502`) that derives `Q(f^i(a))^⊤` forever and **never**
contains the empty clause `□`. This shows that `theo:completeness` requires existential
quantification ("there exists a resolution derivation containing `□`") rather than universal
quantification over an arbitrary fixed derivation. -/
theorem counterexample_fixed_derivation_incompleteness {τ : Type t} [LinguisticTruthDomain τ] :
    let C₁ : Clause InfLang ℕ τ := {⟨infAtomP infConstA, ⊤⟩}
    let C₂ : Clause InfLang ℕ τ := {⟨infAtomP infConstA, ⊥⟩}
    let C₃ : Clause InfLang ℕ τ := {⟨infAtomQ infConstA, ⊤⟩}
    let C₄ : Clause InfLang ℕ τ :=
      clauseUnion {⟨infAtomQ (Language.Term.var 0), ⊥⟩}
        {⟨infAtomQ (infAppF (Language.Term.var 0)), ⊤⟩}
    let S : ClauseSet InfLang ℕ τ := {C₁, C₂, C₃, C₄}
    UnsatisfiableClauseSetNonNeutral S ∧
      ∃ seq : ℕ → Set (ReliableClause InfLang ℕ τ),
        IsInfiniteResolutionDerivation (ReliableClause.ofClause '' S) seq ∧
        ∀ (i : ℕ) (R : ReliableClause InfLang ℕ τ), R ∈ seq i → R.clause ≠ emptyClause := by
  classical
  intro C₁ C₂ C₃ C₄ S
  have hQ_chain : ∀ k : ℕ,
      let Rk : ReliableClause InfLang ℕ τ :=
        ReliableClause.ofClause {⟨infAtomQ (infIterF k), ⊤⟩}
      let Rnext : ReliableClause InfLang ℕ τ :=
        ReliableClause.ofClause {⟨infAtomQ (infIterF (k + 1)), ⊤⟩}
      IsResolvent Rnext Rk (ReliableClause.ofClause C₄) := by
    intro k Rk Rnext
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal InfLang ℕ τ := ⟨infAtomQ (infIterF k), ⊤⟩
    let L₂ : Literal InfLang ℕ τ := ⟨infAtomQ (Language.Term.var 0), ⊥⟩
    let L₂' : Literal InfLang ℕ τ := ⟨infAtomQ (infAppF (Language.Term.var 0)), ⊤⟩
    have hL₂_ne : L₂' ≠ L₂ := by
      intro h
      have hv := congrArg Literal.val h
      exact absurd hv (ne_of_gt (lt_trans LinguisticTruthDomain.bot_lt_neutral
        LinguisticTruthDomain.neutral_lt_top))
    let γ : ℕ → InfLang.Term ℕ := fun v => if v = 0 then infIterF k else Language.Term.var v
    refine ⟨?_, L₁, L₂,
      (by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _),
      (by
        rw [ReliableClause.ofClause_clause]
        exact mem_clauseUnion_iff.mpr (Or.inl (Finset.mem_singleton_self _))),
      ?_, ?_, γ, isMGUAtom_ground_var_unary k, ?_, ?_⟩
    · dsimp only [Rk]; rw [ReliableClause.ofClause_clause]; unfold infAtomQ
      rw [vars_singleton_ground_atom]
      exact Finset.disjoint_empty_left _
    · simp only [L₁, L₂, top_inf_eq]; exact LinguisticTruthDomain.bot_lt_neutral
    · simp only [L₁, L₂, top_sup_eq]; exact LinguisticTruthDomain.neutral_lt_top
    · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause,
        ReliableClause.ofClause_clause]
      have hbody : clauseUnion (clauseErase ({L₁} : Clause InfLang ℕ τ) L₁)
          (clauseErase C₄ L₂) = {L₂'} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [Finset.mem_singleton, ne_eq, not_and_self, false_or, C₄, mem_clauseUnion_iff]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl
          exact ⟨hL₂_ne, Or.inr rfl⟩
      rw [hbody]
      ext x
      simp only [Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
      have hsubst : L₂'.subst γ = ⟨infAtomQ (infIterF (k + 1)), ⊤⟩ := by
        ext
        · rw [Literal.subst_atom]
          change (Atom.mk 1 true fun _ => infAppF (Language.Term.var 0)).subst γ =
            Atom.mk 1 true fun _ => infAppF (infIterF k)
          rw [Atom.subst_mk]
          congr 1
        · rw [Literal.subst_val]
      rw [hsubst, eq_comm]
    · rw [ReliableClause.ofClause_reliability, ReliableClause.ofClause_reliability,
        ReliableClause.ofClause_reliability, combineReliability_eq]
      simp [L₁, L₂, LinguisticTruthDomain.lneg_bot]
  constructor
  · have hP_res : IsResolvent (ReliableClause.ofClause emptyClause)
        (ReliableClause.ofClause C₁) (ReliableClause.ofClause C₂) := by
      apply isResolvent_of_isBinaryResolvent
      rw [isBinaryResolvent_iff]
      refine ⟨?_, ⟨infAtomP infConstA, ⊤⟩, ⟨infAtomP infConstA, ⊥⟩,
        by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
        by rw [ReliableClause.ofClause_clause]; exact Finset.mem_singleton_self _,
        ?_, ?_, Language.Term.var, ?_, ?_, ?_⟩
      · rw [ReliableClause.ofClause_clause]
        change Disjoint ({⟨⟨1, false, fun _ => infIterF 0⟩, (⊤ : τ)⟩} : Clause InfLang ℕ τ).vars _
        rw [vars_singleton_ground_atom]
        exact Finset.disjoint_empty_left _
      · simp only [top_inf_eq]; exact LinguisticTruthDomain.bot_lt_neutral
      · simp only [top_sup_eq]; exact LinguisticTruthDomain.neutral_lt_top
      · rw [isMGUAtom_iff]
        exact ⟨isUnifierAtom_iff.mpr rfl, fun σ _ => ⟨σ, fun _ => rfl⟩⟩
      · rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause,
          ReliableClause.ofClause_clause, Clause.subst_id]
        ext x
        rw [emptyClause_eq_empty, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp [C₁, C₂]
      · rw [ReliableClause.ofClause_reliability, ReliableClause.ofClause_reliability,
          ReliableClause.ofClause_reliability, combineReliability_eq]
        simp [LinguisticTruthDomain.lneg_bot]
    have hder : DerivableFrom (ReliableClause.ofClause '' S)
        (ReliableClause.ofClause emptyClause) :=
      DerivableFrom.resolve
        (DerivableFrom.mem ⟨C₁, by simp [S], rfl⟩)
        (DerivableFrom.mem ⟨C₂, by simp [S], rfl⟩)
        hP_res
    exact unsatisfiable_of_derivable_empty hder (ReliableClause.ofClause_clause _)
  · let qClause (k : ℕ) : ReliableClause InfLang ℕ τ :=
      ReliableClause.ofClause {⟨infAtomQ (infIterF k), ⊤⟩}
    let seq : ℕ → Set (ReliableClause InfLang ℕ τ) := fun i =>
      (ReliableClause.ofClause '' S) ∪ { R | ∃ k, 1 ≤ k ∧ k ≤ i ∧ R = qClause k }
    refine ⟨seq, isInfiniteResolutionDerivation_iff.mpr ⟨?_, fun i => ?_⟩, fun i R hR hemp => ?_⟩
    · ext R
      simp only [seq, Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
      rintro ⟨k, hk1, hk0, _⟩
      omega
    · refine ⟨qClause (i + 1), ?_, ⟨qClause i, ?_, ReliableClause.ofClause C₄, ?_, hQ_chain i⟩,
        ?_⟩
      · intro hmem
        rcases hmem with ⟨C, hCS, hCeq⟩ | ⟨k, _, hki, heq⟩
        · have hcl : C = {⟨infAtomQ (infIterF (i + 1)), ⊤⟩} := by
            have := congrArg ReliableClause.clause hCeq
            simpa [qClause, ReliableClause.ofClause_clause] using this
          rcases hCS with rfl | rfl | rfl | rfl
          · have hmem1 : (⟨infAtomP infConstA, (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈
                ({⟨infAtomQ (infIterF (i + 1)), ⊤⟩} : Clause InfLang ℕ τ) := by
              rw [← hcl]; exact Finset.mem_singleton_self _
            rw [Finset.mem_singleton] at hmem1
            have := congrArg Literal.atom hmem1
            simp [infAtomP, infAtomQ] at this
          · have hmem2 : (⟨infAtomP infConstA, (⊥ : τ)⟩ : Literal InfLang ℕ τ) ∈
                ({⟨infAtomQ (infIterF (i + 1)), ⊤⟩} : Clause InfLang ℕ τ) := by
              rw [← hcl]; exact Finset.mem_singleton_self _
            rw [Finset.mem_singleton] at hmem2
            have := congrArg Literal.atom hmem2
            simp [infAtomP, infAtomQ] at this
          · have hmem3 : (⟨infAtomQ infConstA, (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈
                ({⟨infAtomQ (infIterF (i + 1)), ⊤⟩} : Clause InfLang ℕ τ) := by
              rw [← hcl]; exact Finset.mem_singleton_self _
            rw [Finset.mem_singleton] at hmem3
            have hat := congrArg (fun l => l.atom) hmem3
            simp only [infAtomQ, Atom.mk.injEq, heq_eq_eq, true_and] at hat
            have h0 := congrFun hat 0
            have := infIterF_injective (show infIterF 0 = infIterF (i + 1) from h0)
            omega
          · have hmem4 : (⟨infAtomQ (Language.Term.var 0), (⊥ : τ)⟩ : Literal InfLang ℕ τ) ∈
                ({⟨infAtomQ (infIterF (i + 1)), ⊤⟩} : Clause InfLang ℕ τ) := by
              rw [← hcl]; exact mem_clauseUnion_iff.mpr (Or.inl (Finset.mem_singleton_self _))
            rw [Finset.mem_singleton] at hmem4
            have hv := congrArg Literal.val hmem4
            exact absurd hv (ne_of_lt (lt_trans LinguisticTruthDomain.bot_lt_neutral
              LinguisticTruthDomain.neutral_lt_top))
        · have hcl : ({⟨infAtomQ (infIterF (i + 1)), ⊤⟩} : Clause InfLang ℕ τ) =
              {⟨infAtomQ (infIterF k), ⊤⟩} := by
            have := congrArg ReliableClause.clause heq
            simpa [qClause, ReliableClause.ofClause_clause] using this
          have hmemk : (⟨infAtomQ (infIterF (i + 1)), (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈
              ({⟨infAtomQ (infIterF k), ⊤⟩} : Clause InfLang ℕ τ) := by
            rw [← hcl]; exact Finset.mem_singleton_self _
          rw [Finset.mem_singleton] at hmemk
          have hat := congrArg (fun l => l.atom) hmemk
          simp only [infAtomQ, Atom.mk.injEq, heq_eq_eq, true_and] at hat
          have h0 := congrFun hat 0
          have := infIterF_injective h0
          omega
      · cases i with
        | zero => exact Or.inl ⟨C₃, by simp [S], rfl⟩
        | succ m => exact Or.inr ⟨m + 1, Nat.succ_pos m, le_refl _, rfl⟩
      · exact Or.inl ⟨C₄, by simp [S], rfl⟩
      · ext R
        simp only [seq, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | ⟨k, hk1, hki, rfl⟩)
          · exact Or.inr (Or.inl h)
          · rcases Nat.lt_or_eq_of_le hki with hlt | rfl
            · exact Or.inr (Or.inr ⟨k, hk1, Nat.lt_succ_iff.mp hlt, rfl⟩)
            · exact Or.inl rfl
        · rintro (rfl | h | ⟨k, hk1, hki, rfl⟩)
          · exact Or.inr ⟨i + 1, Nat.succ_pos i, le_refl _, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, hk1, Nat.le_succ_of_le hki, rfl⟩
    · rcases hR with ⟨C, hCS, rfl⟩ | ⟨k, _, _, rfl⟩
      · rw [ReliableClause.ofClause_clause] at hemp
        rcases hCS with rfl | rfl | rfl | rfl
        · have : (⟨infAtomP infConstA, (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈ emptyClause := by
            rw [← hemp]; exact Finset.mem_singleton_self _
          rw [emptyClause_eq_empty] at this; exact Finset.notMem_empty _ this
        · have : (⟨infAtomP infConstA, (⊥ : τ)⟩ : Literal InfLang ℕ τ) ∈ emptyClause := by
            rw [← hemp]; exact Finset.mem_singleton_self _
          rw [emptyClause_eq_empty] at this; exact Finset.notMem_empty _ this
        · have : (⟨infAtomQ infConstA, (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈ emptyClause := by
            rw [← hemp]; exact Finset.mem_singleton_self _
          rw [emptyClause_eq_empty] at this; exact Finset.notMem_empty _ this
        · have : (⟨infAtomQ (Language.Term.var 0), (⊥ : τ)⟩ : Literal InfLang ℕ τ) ∈
              emptyClause := by
            rw [← hemp]; exact mem_clauseUnion_iff.mpr (Or.inl (Finset.mem_singleton_self _))
          rw [emptyClause_eq_empty] at this; exact Finset.notMem_empty _ this
      · rw [ReliableClause.ofClause_clause] at hemp
        have : (⟨infAtomQ (infIterF k), (⊤ : τ)⟩ : Literal InfLang ℕ τ) ∈ emptyClause := by
          rw [← hemp]; exact Finset.mem_singleton_self _
        rw [emptyClause_eq_empty] at this; exact Finset.notMem_empty _ this

end FixedDerivationCounterexample

/-! ### Worked Example `eg:RT` / `eg:RT2` / `ex:RT3` (`main.tex:550-615`) -/

section WorkedExample

/-- Unary predicate symbols `A, B, C, D` of Example `eg:RT` (`main.tex:558-566`). -/
inductive ExampleRel1 : Type
  | A | B | C | D
  deriving DecidableEq

/-- Constant symbols `a, b` of Example `eg:RT` (`main.tex:568`). -/
inductive ExampleConst : Type
  | a | b
  deriving DecidableEq

/-- First-order language of Example `eg:RT` (`main.tex:558-568`): constants `a, b`, unary function
`f`, unary predicates `A, B, C, D`, and binary predicate `E`. -/
abbrev ExampleLang : Language.{0, 0} where
  Functions
    | 0 => ExampleConst
    | 1 => Unit
    | _ + 2 => Empty
  Relations
    | 1 => ExampleRel1
    | 2 => Unit
    | _ => Empty

/-- Constant term `a`. -/
def termA : ExampleLang.Term ℕ :=
  Language.Term.func (L := ExampleLang) (l := 0) ExampleConst.a Fin.elim0

/-- Unary function application `f(t)`. -/
def termF (t : ExampleLang.Term ℕ) : ExampleLang.Term ℕ :=
  Language.Term.func (L := ExampleLang) (l := 1) () fun _ => t

/-- Variable `x` (`0`) in Example `eg:RT` (`main.tex:568`). -/
def varX : ExampleLang.Term ℕ := Language.Term.var 0

/-- Variable `y` (`1`) in Example `eg:RT` (`main.tex:568`). -/
def varY : ExampleLang.Term ℕ := Language.Term.var 1

/-- Variable `z` (`2`) in Example `eg:RT` (`main.tex:568`). -/
def varZ : ExampleLang.Term ℕ := Language.Term.var 2

/-- Variable `t` (`3`) in Example `eg:RT` (`main.tex:568`). -/
def varT : ExampleLang.Term ℕ := Language.Term.var 3

/-- Variable `u` (`4`) in Example `eg:RT` (`main.tex:568`). -/
def varU : ExampleLang.Term ℕ := Language.Term.var 4

/-- Unary atom `A(t)` in Example `eg:RT`. -/
def atomA (t : ExampleLang.Term ℕ) : Atom ExampleLang ℕ := ⟨1, ExampleRel1.A, fun _ => t⟩

/-- Unary atom `B(t)` in Example `eg:RT`. -/
def atomB (t : ExampleLang.Term ℕ) : Atom ExampleLang ℕ := ⟨1, ExampleRel1.B, fun _ => t⟩

/-- Unary atom `C(t)` in Example `eg:RT`. -/
def atomC (t : ExampleLang.Term ℕ) : Atom ExampleLang ℕ := ⟨1, ExampleRel1.C, fun _ => t⟩

/-- Unary atom `D(t)` in Example `eg:RT`. -/
def atomD (t : ExampleLang.Term ℕ) : Atom ExampleLang ℕ := ⟨1, ExampleRel1.D, fun _ => t⟩

/-- Binary atom `E(t₁, t₂)` in Example `eg:RT`. -/
def atomE (t₁ t₂ : ExampleLang.Term ℕ) : Atom ExampleLang ℕ :=
  ⟨2, (), fun i => if i.val = 0 then t₁ else t₂⟩

open ExampleTruthDomain in
/-- Clause 1 (`main.tex:558`): `A(x)^MFalse ∨ B(z)^MFalse ∨ C(x)^PTrue`. -/
noncomputable def exampleClause1 : Clause ExampleLang ℕ ExampleTruthDomain :=
  clauseUnion {⟨atomA varX, vMFalse⟩}
    (clauseUnion {⟨atomB varZ, vMFalse⟩} {⟨atomC varX, vPTrue⟩})

open ExampleTruthDomain in
/-- Clause 2 (`main.tex:559`): `C(y)^MFalse ∨ D(y)^VMTrue`. -/
noncomputable def exampleClause2 : Clause ExampleLang ℕ ExampleTruthDomain :=
  clauseUnion {⟨atomC varY, vMFalse⟩} {⟨atomD varY, vVMTrue⟩}

open ExampleTruthDomain in
/-- Clause 3 (`main.tex:560`): `C(t)^VVTrue ∨ E(t, f(t))^MFalse`. -/
noncomputable def exampleClause3 : Clause ExampleLang ℕ ExampleTruthDomain :=
  clauseUnion {⟨atomC varT, vVVTrue⟩} {⟨atomE varT (termF varT), vMFalse⟩}

open ExampleTruthDomain in
/-- Clause 4 (`main.tex:562`): `E(a, u)^True`. -/
def exampleClause4 : Clause ExampleLang ℕ ExampleTruthDomain := {⟨atomE termA varU, vTrue⟩}

open ExampleTruthDomain in
/-- Clause 5 (`main.tex:563`): `A(a)^VTrue`. -/
def exampleClause5 : Clause ExampleLang ℕ ExampleTruthDomain := {⟨atomA termA, vVTrue⟩}

open ExampleTruthDomain in
/-- Clause 6 (`main.tex:564`): `B(a)^LTrue`. -/
def exampleClause6 : Clause ExampleLang ℕ ExampleTruthDomain := {⟨atomB termA, vLTrue⟩}

open ExampleTruthDomain in
/-- Clause 7 (`main.tex:565`): `D(a)^MFalse`. -/
def exampleClause7 : Clause ExampleLang ℕ ExampleTruthDomain := {⟨atomD termA, vMFalse⟩}

/-- The seven-clause CNF set of Example `eg:RT` (`main.tex:558-566`). -/
noncomputable def exampleClauseSet : ClauseSet ExampleLang ℕ ExampleTruthDomain :=
  { exampleClause1, exampleClause2, exampleClause3, exampleClause4,
    exampleClause5, exampleClause6, exampleClause7 }

/-- Initial reliable clause set of Example `eg:RT` with reliability `⊤` (`main.tex:569`). -/
noncomputable def exampleReliableSet : Set (ReliableClause ExampleLang ℕ ExampleTruthDomain) :=
  ReliableClause.ofClause '' exampleClauseSet

private theorem termA_varFinset : termA.varFinset = ∅ := by
  unfold termA
  ext x
  simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists]
  intro i; exact Fin.elim0 i

private theorem termFA_varFinset : (termF termA).varFinset = ∅ := by
  unfold termF
  ext x
  simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists]
  intro _ h
  rw [termA_varFinset] at h
  exact Finset.notMem_empty _ h

private theorem termA_subst (σ : ℕ → ExampleLang.Term ℕ) : termA.subst σ = termA := by
  conv_rhs => rw [← term_subst_var termA]
  exact term_subst_congr fun x hx => by rw [termA_varFinset] at hx; exact absurd hx (by simp)

private theorem termFA_subst (σ : ℕ → ExampleLang.Term ℕ) :
    (termF termA).subst σ = termF termA := by
  conv_rhs => rw [← term_subst_var (termF termA)]
  exact term_subst_congr fun x hx => by rw [termFA_varFinset] at hx; exact absurd hx (by simp)

private theorem isMGUAtom_var_termA (r : ExampleRel1) (k : ℕ) :
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = k then termA else Language.Term.var v
    IsMGUAtom γ ⟨1, r, fun _ => Language.Term.var k⟩ ⟨1, r, fun _ => termA⟩ := by
  intro γ
  rw [isMGUAtom_iff]
  constructor
  · rw [isUnifierAtom_iff, Atom.subst_mk, Atom.subst_mk]
    congr 1; funext _
    rw [termA_subst]
    simp [γ, Language.Term.subst]
  · intro σ hσ
    rw [isUnifierAtom_iff, Atom.subst_mk, Atom.subst_mk] at hσ
    simp only [Atom.mk.injEq, heq_eq_eq, true_and] at hσ
    have hk : σ k = termA := by
      have := congrFun hσ 0
      simpa [termA_subst, Language.Term.subst] using this
    refine ⟨σ, fun v => ?_⟩
    dsimp only [γ]
    split_ifs with hv
    · subst hv; rw [termA_subst]; exact hk.symm
    · rfl

private theorem isMGUAtom_termA_var (r : ExampleRel1) (k : ℕ) :
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = k then termA else Language.Term.var v
    IsMGUAtom γ ⟨1, r, fun _ => termA⟩ ⟨1, r, fun _ => Language.Term.var k⟩ := by
  intro γ
  have h := isMGUAtom_var_termA r k
  rw [isMGUAtom_iff] at h ⊢
  refine ⟨isUnifierAtom_iff.mpr (isUnifierAtom_iff.mp h.1).symm,
    fun σ hσ => h.2 σ (isUnifierAtom_iff.mpr (isUnifierAtom_iff.mp hσ).symm)⟩

private theorem isMGUAtom_bin_var_termFA (k : ℕ) :
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = k then termF termA else Language.Term.var v
    IsMGUAtom γ (atomE termA (termF termA)) (atomE termA (Language.Term.var k)) := by
  intro γ
  rw [isMGUAtom_iff]
  constructor
  · rw [isUnifierAtom_iff]
    unfold atomE
    rw [Atom.subst_mk, Atom.subst_mk]
    congr 1; funext i
    fin_cases i
    · simp [termA_subst]
    · simp [termFA_subst, Language.Term.subst, γ]
  · intro σ hσ
    rw [isUnifierAtom_iff] at hσ
    unfold atomE at hσ
    rw [Atom.subst_mk, Atom.subst_mk] at hσ
    simp only [Atom.mk.injEq, heq_eq_eq, true_and] at hσ
    have hk : termF termA = σ k := by
      have := congrFun hσ ⟨1, by omega⟩
      simpa [termFA_subst, Language.Term.subst] using this
    refine ⟨σ, fun v => ?_⟩
    dsimp only [γ]
    split_ifs with hv
    · subst hv; rw [termFA_subst]; exact hk
    · rfl

private theorem vars_ground_singleton_unary {r : ExampleRel1} (v : ExampleTruthDomain) :
    Clause.vars ({⟨⟨1, r, fun _ => termA⟩, v⟩} : Clause ExampleLang ℕ ExampleTruthDomain) = ∅ := by
  ext x
  rw [Clause.mem_vars_iff]
  simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro lit rfl hx
  rw [Literal.vars_eq_atom_vars, Atom.mem_vars_iff] at hx
  rcases hx with ⟨_, hi⟩
  change x ∈ termA.varFinset at hi
  rw [termA_varFinset] at hi
  exact Finset.notMem_empty _ hi

private theorem vars_ground_singleton_E (v : ExampleTruthDomain) :
    Clause.vars ({⟨atomE termA (termF termA), v⟩} :
      Clause ExampleLang ℕ ExampleTruthDomain) = ∅ := by
  ext x
  rw [Clause.mem_vars_iff]
  simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro lit rfl hx
  rw [Literal.vars_eq_atom_vars, Atom.mem_vars_iff] at hx
  rcases hx with ⟨i, hi⟩
  fin_cases i
  · change x ∈ termA.varFinset at hi
    rw [termA_varFinset] at hi
    exact Finset.notMem_empty _ hi
  · change x ∈ (termF termA).varFinset at hi
    rw [termFA_varFinset] at hi
    exact Finset.notMem_empty _ hi

open ExampleTruthDomain in
private theorem example_combine_values :
    combineReliability (⊤ : ExampleTruthDomain) ⊤ vMFalse vVTrue = vMTrue ∧
    combineReliability vMTrue ⊤ vMFalse vLTrue = vLTrue ∧
    combineReliability vLTrue ⊤ vPTrue vMFalse = vLTrue ∧
    combineReliability vLTrue ⊤ vVMTrue vMFalse = vLTrue ∧
    combineReliability (⊤ : ExampleTruthDomain) ⊤ vVMTrue vMFalse = vMTrue ∧
    combineReliability vMTrue ⊤ vMFalse vVVTrue = vMTrue ∧
    combineReliability vMTrue ⊤ vMFalse vTrue = vTrue := by
  obtain ⟨hMF_W, hW_LT, hLT_PT, hPT_T, hT_MT, hMT_VT, hMT_VMT, hMT_VVT⟩ :=
    ExampleTruthDomain.ordering_chain
  have hMF_LT : vMFalse ≤ vLTrue := le_of_lt (lt_trans hMF_W hW_LT)
  have hMF_PT : vMFalse ≤ vPTrue := le_of_lt (lt_trans (lt_trans hMF_W hW_LT) hLT_PT)
  have hMF_T : vMFalse ≤ vTrue := le_of_lt (lt_trans (lt_trans (lt_trans hMF_W hW_LT) hLT_PT) hPT_T)
  have hMF_VT : vMFalse ≤ vVTrue :=
    le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans hMF_W hW_LT) hLT_PT) hPT_T) hT_MT)
      hMT_VT)
  have hMF_VMT : vMFalse ≤ vVMTrue :=
    le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans hMF_W hW_LT) hLT_PT) hPT_T) hT_MT)
      hMT_VMT)
  have hMF_VVT : vMFalse ≤ vVVTrue :=
    le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans hMF_W hW_LT) hLT_PT) hPT_T) hT_MT)
      hMT_VVT)
  have hLT_MT : vLTrue ≤ vMTrue := le_of_lt (lt_trans (lt_trans hLT_PT hPT_T) hT_MT)
  have hLT_VMT : vLTrue ≤ vVMTrue := le_trans hLT_MT (le_of_lt hMT_VMT)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [combineReliability_eq, top_inf_eq, inf_eq_left.mpr hMF_VT, sup_eq_right.mpr hMF_VT,
      lneg_vMFalse, top_inf_eq, inf_eq_left.mpr (le_of_lt hMT_VT)]
  · rw [combineReliability_eq, inf_top_eq, inf_eq_left.mpr hMF_LT, sup_eq_right.mpr hMF_LT,
      lneg_vMFalse, inf_idem, inf_eq_right.mpr hLT_MT]
  · rw [combineReliability_eq, inf_top_eq, inf_eq_right.mpr hMF_PT, sup_eq_left.mpr hMF_PT,
      lneg_vMFalse, inf_eq_left.mpr hLT_MT, inf_eq_left.mpr (le_of_lt hLT_PT)]
  · rw [combineReliability_eq, inf_top_eq, inf_eq_right.mpr hMF_VMT, sup_eq_left.mpr hMF_VMT,
      lneg_vMFalse, inf_eq_left.mpr hLT_MT, inf_eq_left.mpr hLT_VMT]
  · rw [combineReliability_eq, top_inf_eq, inf_eq_right.mpr hMF_VMT, sup_eq_left.mpr hMF_VMT,
      lneg_vMFalse, top_inf_eq, inf_eq_left.mpr (le_of_lt hMT_VMT)]
  · rw [combineReliability_eq, inf_top_eq, inf_eq_left.mpr hMF_VVT, sup_eq_right.mpr hMF_VVT,
      lneg_vMFalse, inf_idem, inf_eq_left.mpr (le_of_lt hMT_VVT)]
  · rw [combineReliability_eq, inf_top_eq, inf_eq_left.mpr hMF_T, sup_eq_right.mpr hMF_T,
      lneg_vMFalse, inf_idem, inf_eq_right.mpr (le_of_lt hT_MT)]

open ExampleTruthDomain in
/-- **First resolution refutation tree of Example `eg:RT` (`eg:RT2`, `main.tex:571-593`)**:
derives `(□, LTrue)` from `exampleReliableSet`. -/
noncomputable def exampleRefutation_LTrue :
    ResolutionTree exampleReliableSet
      ⟨emptyClause, vLTrue, ExampleTruthDomain.ordering_chain.2.1⟩ := by
  classical
  obtain ⟨hMF_W, hW_LT, hLT_PT, hPT_T, hT_MT, hMT_VT, hMT_VMT, _⟩ :=
    ExampleTruthDomain.ordering_chain
  obtain ⟨hcomb1, hcomb2, hcomb3, hcomb4, _, _, _⟩ := example_combine_values
  have hW_PT : LinguisticTruthDomain.neutral < vPTrue := lt_trans hW_LT hLT_PT
  have hW_MT : LinguisticTruthDomain.neutral < vMTrue :=
    lt_trans (lt_trans hW_PT hPT_T) hT_MT
  have hW_VT : LinguisticTruthDomain.neutral < vVTrue := lt_trans hW_MT hMT_VT
  have hW_VMT : LinguisticTruthDomain.neutral < vVMTrue := lt_trans hW_MT hMT_VMT
  let R1 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause1
  let R2 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause2
  let R5 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause5
  let R6 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause6
  let R7 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause7
  let S1 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨clauseUnion {⟨atomB varZ, vMFalse⟩} {⟨atomC termA, vPTrue⟩}, vMTrue, hW_MT⟩
  let S2 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨{⟨atomC termA, vPTrue⟩}, vLTrue, hW_LT⟩
  let S3 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨{⟨atomD termA, vVMTrue⟩}, vLTrue, hW_LT⟩
  let S4 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨emptyClause, vLTrue, hW_LT⟩
  have hstep1 : IsResolvent S1 R1 R5 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomA varX, vMFalse⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomA termA, vVTrue⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 0 then termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, ?_,
      by rw [ReliableClause.ofClause_clause, exampleClause5]; exact Finset.mem_singleton_self _,
      ?_, ?_, γ, isMGUAtom_var_termA ExampleRel1.A 0, ?_, ?_⟩
    · dsimp only [R1, R5]; rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause]
      unfold exampleClause5 atomA
      rw [vars_ground_singleton_unary]; exact Finset.disjoint_empty_right _
    · rw [ReliableClause.ofClause_clause, exampleClause1, mem_clauseUnion_iff]
      exact Or.inl (Finset.mem_singleton_self _)
    · exact lt_of_le_of_lt inf_le_left hMF_W
    · exact lt_of_lt_of_le hW_VT le_sup_right
    · have hBA : (⟨atomB varZ, vMFalse⟩ : Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₁ := by
        intro h; have := congrArg Literal.atom h; simp [L₁, atomA, atomB] at this
      have hCA : (⟨atomC varX, vPTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₁ := by
        intro h; have := congrArg Literal.atom h; simp [L₁, atomA, atomC] at this
      have hsub : clauseUnion (clauseErase R1.clause L₁) (clauseErase R5.clause L₂) =
          clauseUnion {⟨atomB varZ, vMFalse⟩} {⟨atomC varX, vPTrue⟩} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [R1, R5, ReliableClause.ofClause_clause, exampleClause1, exampleClause5,
          mem_clauseUnion_iff, Finset.mem_singleton, L₂, ne_eq, not_and_self, or_false]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hBA, Or.inr (Or.inl rfl)⟩
          · exact ⟨hCA, Or.inr (Or.inr rfl)⟩
      rw [hsub, clause_subst_clauseUnion]
      dsimp only [S1]
      congr 1
      · ext x
        simp only [Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
        have hs : (⟨atomB varZ, vMFalse⟩ : Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
            ⟨atomB varZ, vMFalse⟩ := by
          ext
          · rw [Literal.subst_atom]; unfold atomB varZ; rw [Atom.subst_mk]
            congr 1
          · rw [Literal.subst_val]
        rw [hs, eq_comm]
      · ext x
        simp only [Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
        have hs : (⟨atomC varX, vPTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
            ⟨atomC termA, vPTrue⟩ := by
          ext
          · rw [Literal.subst_atom]; unfold atomC varX; rw [Atom.subst_mk]
            congr 1
          · rw [Literal.subst_val]
        rw [hs, eq_comm]
    · simp only [S1, R1, R5, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb1.symm
  have hstep2 : IsResolvent S2 S1 R6 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomB varZ, vMFalse⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomB termA, vLTrue⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 2 then termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, ?_,
      by rw [ReliableClause.ofClause_clause, exampleClause6]; exact Finset.mem_singleton_self _,
      ?_, ?_, γ, isMGUAtom_var_termA ExampleRel1.B 2, ?_, ?_⟩
    · dsimp only [R6]; rw [ReliableClause.ofClause_clause]; unfold exampleClause6 atomB
      rw [vars_ground_singleton_unary]; exact Finset.disjoint_empty_right _
    · dsimp only [S1]; rw [mem_clauseUnion_iff]; exact Or.inl (Finset.mem_singleton_self _)
    · exact lt_of_le_of_lt inf_le_left hMF_W
    · exact lt_of_lt_of_le hW_LT le_sup_right
    · have hCB : (⟨atomC termA, vPTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₁ := by
        intro h; have := congrArg Literal.atom h; simp [L₁, atomB, atomC] at this
      have hsub : clauseUnion (clauseErase S1.clause L₁) (clauseErase R6.clause L₂) =
          {⟨atomC termA, vPTrue⟩} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [S1, R6, ReliableClause.ofClause_clause, exampleClause6, mem_clauseUnion_iff,
          Finset.mem_singleton, L₂, ne_eq, not_and_self, or_false]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨hCB, Or.inr rfl⟩
      rw [hsub]
      ext x
      simp only [S2, Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
      have hs : (⟨atomC termA, vPTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
          ⟨atomC termA, vPTrue⟩ := by
        ext
        · rw [Literal.subst_atom]; unfold atomC; rw [Atom.subst_mk]
          congr 1; funext _; exact termA_subst γ
        · rw [Literal.subst_val]
      rw [hs, eq_comm]
    · simp only [S2, S1, R6, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb2.symm
  have hstep3 : IsResolvent S3 S2 R2 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomC termA, vPTrue⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomC varY, vMFalse⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 1 then termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, Finset.mem_singleton_self _, ?_, ?_, ?_, γ,
      isMGUAtom_termA_var ExampleRel1.C 1, ?_, ?_⟩
    · dsimp only [S2]; unfold atomC; rw [vars_ground_singleton_unary]
      exact Finset.disjoint_empty_left _
    · rw [ReliableClause.ofClause_clause, exampleClause2, mem_clauseUnion_iff]
      exact Or.inl (Finset.mem_singleton_self _)
    · exact lt_of_le_of_lt inf_le_right hMF_W
    · exact lt_of_lt_of_le hW_PT le_sup_left
    · have hDC : (⟨atomD varY, vVMTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₂ := by
        intro h; have := congrArg Literal.atom h; simp [L₂, atomC, atomD] at this
      have hsub : clauseUnion (clauseErase S2.clause L₁) (clauseErase R2.clause L₂) =
          {⟨atomD varY, vVMTrue⟩} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [S2, R2, ReliableClause.ofClause_clause, exampleClause2, mem_clauseUnion_iff,
          Finset.mem_singleton, L₁, ne_eq, not_and_self, false_or]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨hDC, Or.inr rfl⟩
      rw [hsub]
      ext x
      simp only [S3, Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
      have hs : (⟨atomD varY, vVMTrue⟩ : Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
          ⟨atomD termA, vVMTrue⟩ := by
        ext
        · rw [Literal.subst_atom]; unfold atomD varY; rw [Atom.subst_mk]
          congr 1
        · rw [Literal.subst_val]
      rw [hs, eq_comm]
    · simp only [S3, S2, R2, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb3.symm
  have hstep4 : IsResolvent S4 S3 R7 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomD termA, vVMTrue⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomD termA, vMFalse⟩
    refine ⟨?_, L₁, L₂, Finset.mem_singleton_self _,
      by rw [ReliableClause.ofClause_clause, exampleClause7]; exact Finset.mem_singleton_self _,
      ?_, ?_, Language.Term.var, ?_, ?_, ?_⟩
    · dsimp only [S3]; unfold atomD; rw [vars_ground_singleton_unary]
      exact Finset.disjoint_empty_left _
    · exact lt_of_le_of_lt inf_le_right hMF_W
    · exact lt_of_lt_of_le hW_VMT le_sup_left
    · rw [isMGUAtom_iff]
      exact ⟨isUnifierAtom_iff.mpr rfl, fun σ _ => ⟨σ, fun _ => rfl⟩⟩
    · dsimp only [S4, S3, R7]
      rw [ReliableClause.ofClause_clause, exampleClause7, Clause.subst_id]
      ext x
      rw [emptyClause_eq_empty, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
      simp [L₁, L₂]
    · simp only [S4, S3, R7, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb4.symm
  exact ResolutionTree.node S4
    (ResolutionTree.node S3
      (ResolutionTree.node S2
        (ResolutionTree.node S1
          (ResolutionTree.leaf R1 ⟨exampleClause1, by simp [exampleClauseSet], rfl⟩)
          (ResolutionTree.leaf R5 ⟨exampleClause5, by simp [exampleClauseSet], rfl⟩)
          hstep1)
        (ResolutionTree.leaf R6 ⟨exampleClause6, by simp [exampleClauseSet], rfl⟩)
        hstep2)
      (ResolutionTree.leaf R2 ⟨exampleClause2, by simp [exampleClauseSet], rfl⟩)
      hstep3)
    (ResolutionTree.leaf R7 ⟨exampleClause7, by simp [exampleClauseSet], rfl⟩)
    hstep4

open ExampleTruthDomain in
/-- **Second resolution refutation tree of Example `eg:RT` (`ex:RT3`, `main.tex:596-614`)**:
derives `(□, True)` from `exampleReliableSet`, demonstrating higher reliability (`True > LTrue`). -/
noncomputable def exampleRefutation_True :
    ResolutionTree exampleReliableSet
      ⟨emptyClause, vTrue,
        lt_trans (lt_trans ExampleTruthDomain.ordering_chain.2.1
          ExampleTruthDomain.ordering_chain.2.2.1)
          ExampleTruthDomain.ordering_chain.2.2.2.1⟩ := by
  classical
  obtain ⟨hMF_W, hW_LT, hLT_PT, hPT_T, hT_MT, _, hMT_VMT, hMT_VVT⟩ :=
    ExampleTruthDomain.ordering_chain
  obtain ⟨_, _, _, _, hcomb5, hcomb6, hcomb7⟩ := example_combine_values
  have hW_T : LinguisticTruthDomain.neutral < vTrue := lt_trans (lt_trans hW_LT hLT_PT) hPT_T
  have hW_MT : LinguisticTruthDomain.neutral < vMTrue := lt_trans hW_T hT_MT
  have hW_VMT : LinguisticTruthDomain.neutral < vVMTrue := lt_trans hW_MT hMT_VMT
  have hW_VVT : LinguisticTruthDomain.neutral < vVVTrue := lt_trans hW_MT hMT_VVT
  let R2 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause2
  let R3 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause3
  let R4 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause4
  let R7 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ReliableClause.ofClause exampleClause7
  let T1 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨{⟨atomC termA, vMFalse⟩}, vMTrue, hW_MT⟩
  let T2 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨{⟨atomE termA (termF termA), vMFalse⟩}, vMTrue, hW_MT⟩
  let T3 : ReliableClause ExampleLang ℕ ExampleTruthDomain :=
    ⟨emptyClause, vTrue, hW_T⟩
  have hstep1 : IsResolvent T1 R2 R7 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomD varY, vVMTrue⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomD termA, vMFalse⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 1 then termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, ?_,
      by rw [ReliableClause.ofClause_clause, exampleClause7]; exact Finset.mem_singleton_self _,
      ?_, ?_, γ, isMGUAtom_var_termA ExampleRel1.D 1, ?_, ?_⟩
    · dsimp only [R2, R7]; rw [ReliableClause.ofClause_clause, ReliableClause.ofClause_clause]
      unfold exampleClause7 atomD
      rw [vars_ground_singleton_unary]; exact Finset.disjoint_empty_right _
    · rw [ReliableClause.ofClause_clause, exampleClause2, mem_clauseUnion_iff]
      exact Or.inr (Finset.mem_singleton_self _)
    · exact lt_of_le_of_lt inf_le_right hMF_W
    · exact lt_of_lt_of_le hW_VMT le_sup_left
    · have hCD : (⟨atomC varY, vMFalse⟩ : Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₁ := by
        intro h; have := congrArg Literal.atom h; simp [L₁, atomC, atomD] at this
      have hsub : clauseUnion (clauseErase R2.clause L₁) (clauseErase R7.clause L₂) =
          {⟨atomC varY, vMFalse⟩} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [R2, R7, ReliableClause.ofClause_clause, exampleClause2, exampleClause7,
          mem_clauseUnion_iff, Finset.mem_singleton, L₂, ne_eq, not_and_self, or_false]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact absurd rfl hne
        · rintro rfl; exact ⟨hCD, Or.inl rfl⟩
      rw [hsub]
      ext x
      simp only [T1, Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
      have hs : (⟨atomC varY, vMFalse⟩ : Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
          ⟨atomC termA, vMFalse⟩ := by
        ext
        · rw [Literal.subst_atom]; unfold atomC varY; rw [Atom.subst_mk]
          congr 1
        · rw [Literal.subst_val]
      rw [hs, eq_comm]
    · simp only [T1, R2, R7, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb5.symm
  have hstep2 : IsResolvent T2 T1 R3 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomC termA, vMFalse⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomC varT, vVVTrue⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 3 then termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, Finset.mem_singleton_self _, ?_, ?_, ?_, γ,
      isMGUAtom_termA_var ExampleRel1.C 3, ?_, ?_⟩
    · dsimp only [T1]; unfold atomC; rw [vars_ground_singleton_unary]
      exact Finset.disjoint_empty_left _
    · rw [ReliableClause.ofClause_clause, exampleClause3, mem_clauseUnion_iff]
      exact Or.inl (Finset.mem_singleton_self _)
    · exact lt_of_le_of_lt inf_le_left hMF_W
    · exact lt_of_lt_of_le hW_VVT le_sup_right
    · have hEC : (⟨atomE varT (termF varT), vMFalse⟩ :
          Literal ExampleLang ℕ ExampleTruthDomain) ≠ L₂ := by
        intro h; have := congrArg (fun l => l.atom.arity) h; simp [L₂, atomC, atomE] at this
      have hsub : clauseUnion (clauseErase T1.clause L₁) (clauseErase R3.clause L₂) =
          {⟨atomE varT (termF varT), vMFalse⟩} := by
        ext x
        rw [mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp only [T1, R3, ReliableClause.ofClause_clause, exampleClause3, mem_clauseUnion_iff,
          Finset.mem_singleton, L₁, ne_eq, not_and_self, false_or]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · exact absurd rfl hne
          · rfl
        · rintro rfl; exact ⟨hEC, Or.inr rfl⟩
      rw [hsub]
      ext x
      simp only [T2, Clause.mem_subst_iff, Finset.mem_singleton, exists_eq_left]
      have hs : (⟨atomE varT (termF varT), vMFalse⟩ :
          Literal ExampleLang ℕ ExampleTruthDomain).subst γ =
            ⟨atomE termA (termF termA), vMFalse⟩ := by
        ext
        · rw [Literal.subst_atom]; unfold atomE varT termF; dsimp only; rw [Atom.subst_mk]
          congr 1; funext i
          fin_cases i <;> simp [γ, Language.Term.subst]
        · rw [Literal.subst_val]
      rw [hs, eq_comm]
    · simp only [T2, T1, R3, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb6.symm
  have hstep3 : IsResolvent T3 T2 R4 := by
    apply isResolvent_of_isBinaryResolvent
    rw [isBinaryResolvent_iff]
    let L₁ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomE termA (termF termA), vMFalse⟩
    let L₂ : Literal ExampleLang ℕ ExampleTruthDomain := ⟨atomE termA varU, vTrue⟩
    let γ : ℕ → ExampleLang.Term ℕ := fun v => if v = 4 then termF termA else Language.Term.var v
    refine ⟨?_, L₁, L₂, Finset.mem_singleton_self _,
      by rw [ReliableClause.ofClause_clause, exampleClause4]; exact Finset.mem_singleton_self _,
      ?_, ?_, γ, isMGUAtom_bin_var_termFA 4, ?_, ?_⟩
    · dsimp only [T2]; rw [vars_ground_singleton_E]; exact Finset.disjoint_empty_left _
    · exact lt_of_le_of_lt inf_le_left hMF_W
    · exact lt_of_lt_of_le hW_T le_sup_right
    · have hsub : clauseUnion (clauseErase T2.clause L₁) (clauseErase R4.clause L₂) =
          emptyClause := by
        ext x
        rw [emptyClause_eq_empty, mem_clauseUnion_iff, mem_clauseErase_iff, mem_clauseErase_iff]
        simp [T2, R4, ReliableClause.ofClause_clause, exampleClause4, L₁, L₂]
      rw [hsub, Clause.subst_empty]
    · simp only [T3, T2, R4, ReliableClause.ofClause_reliability, L₁, L₂]
      exact hcomb7.symm
  exact ResolutionTree.node T3
    (ResolutionTree.node T2
      (ResolutionTree.node T1
        (ResolutionTree.leaf R2 ⟨exampleClause2, by simp [exampleClauseSet], rfl⟩)
        (ResolutionTree.leaf R7 ⟨exampleClause7, by simp [exampleClauseSet], rfl⟩)
        hstep1)
      (ResolutionTree.leaf R3 ⟨exampleClause3, by simp [exampleClauseSet], rfl⟩)
      hstep2)
    (ResolutionTree.leaf R4 ⟨exampleClause4, by simp [exampleClauseSet], rfl⟩)
    hstep3

/-- Both refutations of Example `eg:RT` have strictly positive reliabilities with `LTrue < True`. -/
theorem example_refutation_reliabilities :
    exampleRefutation_LTrue.reliability = ExampleTruthDomain.vLTrue ∧
    exampleRefutation_True.reliability = ExampleTruthDomain.vTrue ∧
    exampleRefutation_LTrue.reliability < exampleRefutation_True.reliability := by
  rw [ResolutionTree.reliability_eq, ResolutionTree.reliability_eq]
  refine ⟨rfl, rfl, ?_⟩
  exact lt_trans ExampleTruthDomain.ordering_chain.2.2.1 ExampleTruthDomain.ordering_chain.2.2.2.1

/-- The seven-clause CNF set of Example `eg:RT` is unsatisfiable over non-neutral
interpretations. -/
theorem example_clauseSet_unsatisfiable :
    UnsatisfiableClauseSetNonNeutral exampleClauseSet :=
  unsatisfiable_of_derivable_empty
    (derivableFrom_iff_nonempty_resolutionTree.mpr ⟨exampleRefutation_True⟩) rfl

/-- Joint intended-domain non-vacuity witness for `resolution_sound_and_complete` and
`unsatisfiable_iff_every_semanticTree_has_finiteClosedTree` on the infinite four-hedge algebra
`ExampleTruthDomain` and the seven-clause first-order knowledge base of Example `eg:RT`. -/
theorem example_joint_witness_completeness :
    UnsatisfiableClauseSetNonNeutral exampleClauseSet ∧
    (∀ T : SemanticTree exampleClauseSet, T.IsFiniteClosedTree exampleClauseSet) ∧
    ∃ (n : ℕ) (seq : Fin (n + 1) → Set (ReliableClause ExampleLang ℕ ExampleTruthDomain))
      (R : ReliableClause ExampleLang ℕ ExampleTruthDomain),
      IsFiniteResolutionDerivation exampleReliableSet n seq ∧
      R ∈ seq (Fin.last n) ∧
      R.clause = emptyClause := by
  have hfinS : exampleClauseSet.Finite := by
    unfold exampleClauseSet
    exact ((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert _
  have : Countable exampleClauseSet := hfinS.countable.to_subtype
  have : Countable (HerbrandAtom exampleClauseSet) :=
    countable_herbrandAtom_of_countable_clauseSet
  exact ⟨example_clauseSet_unsatisfiable,
    (unsatisfiable_iff_every_semanticTree_has_finiteClosedTree exampleClauseSet).mp
      example_clauseSet_unsatisfiable,
    (resolution_sound_and_complete exampleClauseSet).mp example_clauseSet_unsatisfiable⟩

end WorkedExample

section CompleteTruthDomainWitness

/-! ### Infinite Complete Linguistic Truth Domain Witness (`CompleteTruthDomain`) -/

/-- Extended integer truth domain `⊥ < … < -1 < 0 < 1 < … < ⊤`, with neutral value `0` and
involutive order-reversing negation `n ↦ -n`. Serves as a concrete infinite non-degenerate
witness for `LinguisticTruthDomain` and `CompleteTruthDomain` (quantifier evaluation). -/
inductive ExtendedIntTruthDomain : Type where
  /-- Least truth value `⊥`. -/
  | bot : ExtendedIntTruthDomain
  /-- Integer-indexed interior truth value (with `0` as the neutral value `W`). -/
  | mid : ℤ → ExtendedIntTruthDomain
  /-- Greatest truth value `⊤`. -/
  | top : ExtendedIntTruthDomain
  deriving DecidableEq

/-- Order relation on `ExtendedIntTruthDomain`: `bot < mid n < top`, with `mid m ≤ mid n ↔ m ≤ n`.
-/
@[expose] def ExtendedIntTruthDomain.le :
    ExtendedIntTruthDomain → ExtendedIntTruthDomain → Prop
  | .bot, _ => True
  | .mid _, .bot => False
  | .mid m, .mid n => m ≤ n
  | .mid _, .top => True
  | .top, .top => True
  | .top, _ => False

instance : DecidableRel ExtendedIntTruthDomain.le := fun a b => by
  cases a <;> cases b <;> unfold ExtendedIntTruthDomain.le <;> infer_instance

/-- Involutive order-reversing negation on `ExtendedIntTruthDomain`. -/
@[expose] def ExtendedIntTruthDomain.neg : ExtendedIntTruthDomain → ExtendedIntTruthDomain
  | .bot => .top
  | .mid n => .mid (-n)
  | .top => .bot

instance : LinguisticTruthDomain ExtendedIntTruthDomain where
  le := ExtendedIntTruthDomain.le
  le_refl a := by cases a <;> simp [ExtendedIntTruthDomain.le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [ExtendedIntTruthDomain.le] at hab hbc ⊢
    exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [ExtendedIntTruthDomain.le] at hab hba
    · rfl
    · exact congrArg ExtendedIntTruthDomain.mid (le_antisymm hab hba)
    · rfl
  le_total a b := by
    cases a <;> cases b <;> simp only [ExtendedIntTruthDomain.le]
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
  toDecidableLE := fun a b => inferInstanceAs (Decidable (ExtendedIntTruthDomain.le a b))
  bot := .bot
  bot_le a := by cases a <;> trivial
  top := .top
  le_top a := by cases a <;> trivial
  neutral := .mid 0
  bot_lt_neutral := ⟨trivial, fun h => h⟩
  neutral_lt_top := ⟨trivial, fun h => h⟩
  lneg := ExtendedIntTruthDomain.neg
  lneg_lneg a := by
    cases a with
    | bot => rfl
    | mid n => exact congrArg ExtendedIntTruthDomain.mid (neg_neg n)
    | top => rfl
  lneg_neutral := congrArg ExtendedIntTruthDomain.mid neg_zero
  lneg_le_lneg_iff a b := by
    cases a <;> cases b <;> simp only [ExtendedIntTruthDomain.neg, ExtendedIntTruthDomain.le]
    exact neg_le_neg_iff

/-- Complete infimum on `ExtendedIntTruthDomain`. -/
noncomputable def ExtendedIntTruthDomain.sInf (S : Set ExtendedIntTruthDomain) :
    ExtendedIntTruthDomain := by
  classical
  if ExtendedIntTruthDomain.bot ∈ S then
    exact .bot
  else if hne : ∃ n : ℤ, ExtendedIntTruthDomain.mid n ∈ S then
    if hbdd : ∃ b : ℤ, ∀ n : ℤ, ExtendedIntTruthDomain.mid n ∈ S → b ≤ n then
      let b := Classical.choose hbdd
      have hex : ∃ k : ℕ, ExtendedIntTruthDomain.mid (b + k) ∈ S := by
        rcases hne with ⟨n, hn⟩
        have hbn : b ≤ n := Classical.choose_spec hbdd n hn
        refine ⟨(n - b).toNat, ?_⟩
        have heq : b + ((n - b).toNat : ℤ) = n := by omega
        rwa [heq]
      exact .mid (b + Nat.find hex)
    else
      exact .bot
  else
    exact .top

theorem ExtendedIntTruthDomain.sInf_le {S : Set ExtendedIntTruthDomain}
    {a : ExtendedIntTruthDomain} (ha : a ∈ S) : ExtendedIntTruthDomain.sInf S ≤ a := by
  classical
  unfold ExtendedIntTruthDomain.sInf
  split_ifs with hbot hne hbdd
  · exact bot_le
  · cases a with
    | bot => exact absurd ha hbot
    | top => exact le_top
    | mid n =>
      let b := Classical.choose hbdd
      have hbn : b ≤ n := Classical.choose_spec hbdd n ha
      have hk : ExtendedIntTruthDomain.mid (b + ((n - b).toNat : ℤ)) ∈ S := by
        have heq : b + ((n - b).toNat : ℤ) = n := by omega
        rwa [heq]
      have hfind : Nat.find (show ∃ k : ℕ, ExtendedIntTruthDomain.mid (b + k) ∈ S from
          ⟨(n - b).toNat, hk⟩) ≤ (n - b).toNat := Nat.find_min' _ hk
      change b + (Nat.find _ : ℤ) ≤ n
      omega
  · exact bot_le
  · cases a with
    | bot => exact absurd ha hbot
    | mid n => exact absurd ⟨n, ha⟩ hne
    | top => exact le_rfl

theorem ExtendedIntTruthDomain.le_sInf {S : Set ExtendedIntTruthDomain}
    {c : ExtendedIntTruthDomain} (hc : ∀ a ∈ S, c ≤ a) : c ≤ ExtendedIntTruthDomain.sInf S := by
  classical
  unfold ExtendedIntTruthDomain.sInf
  split_ifs with hbot hne hbdd
  · exact hc _ hbot
  · let b := Classical.choose hbdd
    have hex : ∃ k : ℕ, ExtendedIntTruthDomain.mid (b + k) ∈ S := by
      rcases hne with ⟨n, hn⟩
      have hbn : b ≤ n := Classical.choose_spec hbdd n hn
      refine ⟨(n - b).toNat, ?_⟩
      have heq : b + ((n - b).toNat : ℤ) = n := by omega
      rwa [heq]
    exact hc _ (Nat.find_spec hex)
  · cases c with
    | bot => exact bot_le
    | mid m =>
      exfalso
      apply hbdd
      refine ⟨m, fun n hn => ?_⟩
      exact hc (.mid n) hn
    | top =>
      rcases hne with ⟨n, hn⟩
      exact absurd (hc (.mid n) hn) (by intro h; exact h)
  · exact le_top

/-- Complete supremum on `ExtendedIntTruthDomain`, defined by De Morgan duality via negation. -/
noncomputable def ExtendedIntTruthDomain.sSup (S : Set ExtendedIntTruthDomain) :
    ExtendedIntTruthDomain :=
  LinguisticTruthDomain.lneg (ExtendedIntTruthDomain.sInf (LinguisticTruthDomain.lneg '' S))

theorem ExtendedIntTruthDomain.le_sSup {S : Set ExtendedIntTruthDomain}
    {a : ExtendedIntTruthDomain} (ha : a ∈ S) : a ≤ ExtendedIntTruthDomain.sSup S := by
  unfold ExtendedIntTruthDomain.sSup
  have hmem : LinguisticTruthDomain.lneg a ∈ LinguisticTruthDomain.lneg '' S := ⟨a, ha, rfl⟩
  have hle := ExtendedIntTruthDomain.sInf_le hmem
  have hanti := (LinguisticTruthDomain.lneg_le_lneg_iff _ _).mpr hle
  rwa [LinguisticTruthDomain.lneg_lneg] at hanti

theorem ExtendedIntTruthDomain.sSup_le {S : Set ExtendedIntTruthDomain}
    {c : ExtendedIntTruthDomain} (hc : ∀ a ∈ S, a ≤ c) : ExtendedIntTruthDomain.sSup S ≤ c := by
  unfold ExtendedIntTruthDomain.sSup
  have hle : LinguisticTruthDomain.lneg c ≤
      ExtendedIntTruthDomain.sInf (LinguisticTruthDomain.lneg '' S) := by
    apply ExtendedIntTruthDomain.le_sInf
    rintro _ ⟨a, ha, rfl⟩
    exact (LinguisticTruthDomain.lneg_le_lneg_iff _ _).mpr (hc a ha)
  have hanti := (LinguisticTruthDomain.lneg_le_lneg_iff _ _).mpr hle
  rwa [LinguisticTruthDomain.lneg_lneg] at hanti

noncomputable instance : CompleteTruthDomain ExtendedIntTruthDomain where
  sInf := ExtendedIntTruthDomain.sInf
  sSup := ExtendedIntTruthDomain.sSup
  sInf_le := ExtendedIntTruthDomain.sInf_le
  le_sInf := ExtendedIntTruthDomain.le_sInf
  le_sSup := ExtendedIntTruthDomain.le_sSup
  sSup_le := ExtendedIntTruthDomain.sSup_le

/-- Concrete non-degenerate witness for `CompleteTruthDomain`, evaluating universally and
existentially quantified formulas (`Formula.all`, `Formula.ex`) over the infinite domain `ℕ` in
`ExtendedIntTruthDomain`, together with `SatisfiesFormula` and `LogicallyEquivalent`. -/
theorem example_completeTruthDomain_quantifiers :
    let I : Interpretation InfLang ExtendedIntTruthDomain ℕ :=
      { funMap := fun {n} f xs => match n, f with
          | 0, () => 0
          | 1, () => xs 0 + 1
          | _ + 2, f => Empty.elim f
        relVal := fun {n} r xs => match n, r with
          | 1, false => .mid (xs 0 + 1 : ℕ)
          | 1, true => .mid (-(xs 0 + 1 : ℤ))
          | 0, r => Empty.elim r
          | _ + 2, r => Empty.elim r }
    let F : Formula InfLang ℕ ExtendedIntTruthDomain :=
      .lit ⟨infAtomP (Language.Term.var 0), ⊤⟩
    I.evalFormula (fun _ => 0) (.all 0 F) = .mid 1 ∧
    I.evalFormula (fun _ => 0) (.ex 0 F) = .top ∧
    SatisfiesFormula I (.all 0 F) ∧
    LogicallyEquivalent (.all 0 F) (.not (.not (.all 0 F))) := by
  intro I F
  have hval : ∀ (ρ : ℕ → ℕ) (d : ℕ),
      I.evalFormula (fun v => @ite ℕ (v = 0) (Classical.propDecidable _) d (ρ v)) F =
        .mid (d + 1 : ℕ) := by
    intro ρ d
    have hatom : I.evalAtom (fun v => @ite ℕ (v = 0) (Classical.propDecidable _) d (ρ v))
        (infAtomP (Language.Term.var 0)) = .mid (d + 1 : ℕ) := by
      unfold infAtomP
      rw [Interpretation.evalAtom_mk]
      simp [I, Interpretation.evalTerm_var]
    have hgt : (LinguisticTruthDomain.neutral : ExtendedIntTruthDomain) < .mid (d + 1 : ℕ) := by
      refine ⟨?_, ?_⟩
      · change (0 : ℤ) ≤ (d + 1 : ℕ); omega
      · intro h; change ((d + 1 : ℕ) : ℤ) ≤ 0 at h; omega
    have htop : (LinguisticTruthDomain.neutral : ExtendedIntTruthDomain) < ⊤ :=
      LinguisticTruthDomain.neutral_lt_top
    rw [Interpretation.evalFormula_lit, evalLiteral_eq, hatom,
      evalLitVal_of_gt_of_gt hgt htop, LinguisticTruthDomain.land_eq_inf, inf_top_eq]
  have hall : ∀ ρ : ℕ → ℕ, I.evalFormula ρ (.all 0 F) = .mid 1 := by
    intro ρ
    rw [Interpretation.evalFormula_all]
    apply le_antisymm
    · exact CompleteTruthDomain.sInf_le ⟨0, hval ρ 0⟩
    · apply CompleteTruthDomain.le_sInf
      rintro _ ⟨d, rfl⟩
      dsimp only
      rw [hval ρ d]
      change (1 : ℤ) ≤ (d + 1 : ℕ)
      omega
  have hex : I.evalFormula (fun _ => 0) (.ex 0 F) = .top := by
    rw [Interpretation.evalFormula_ex]
    apply le_antisymm le_top
    have hle : ∀ n : ℕ, (.mid (n + 1 : ℕ) : ExtendedIntTruthDomain) ≤
        CompleteTruthDomain.sSup
          (Set.range fun d : ℕ =>
            I.evalFormula (fun v => @ite ℕ (v = 0) (Classical.propDecidable _) d 0) F) :=
      fun n => CompleteTruthDomain.le_sSup ⟨n, hval (fun _ => 0) n⟩
    generalize CompleteTruthDomain.sSup
        (Set.range fun d : ℕ =>
          I.evalFormula (fun v => @ite ℕ (v = 0) (Classical.propDecidable _) d 0) F) = v at hle ⊢
    cases v with
    | top => exact le_rfl
    | bot =>
      have h0 := hle 0
      exact False.elim h0
    | mid m =>
      have hm := hle (m.toNat + 1)
      change ((m.toNat + 1 + 1 : ℕ) : ℤ) ≤ m at hm
      omega
  refine ⟨hall _, hex, ?_, ?_⟩
  · rw [satisfiesFormula_iff]
    intro ρ
    rw [satisfiesFormulaAt_iff, hall ρ]
    change (0 : ℤ) ≤ 1
    omega
  · rw [logicallyEquivalent_iff, logicalConsequence_iff, logicalConsequence_iff]
    constructor <;> intro D _ J hJ
    · rw [satisfiesFormula_iff]
      intro ρ
      rw [satisfiesFormulaAt_iff, Interpretation.evalFormula_not, Interpretation.evalFormula_not,
        LinguisticTruthDomain.lneg_lneg]
      exact satisfiesFormulaAt_iff.mp
        ((satisfiesFormula_iff.mp (hJ (.all 0 F) (Set.mem_singleton _))) ρ)
    · rw [satisfiesFormula_iff]
      intro ρ
      have h' := satisfiesFormulaAt_iff.mp
        ((satisfiesFormula_iff.mp (hJ (.not (.not (.all 0 F))) (Set.mem_singleton _))) ρ)
      rw [Interpretation.evalFormula_not, Interpretation.evalFormula_not,
        LinguisticTruthDomain.lneg_lneg] at h'
      exact satisfiesFormulaAt_iff.mpr h'

end CompleteTruthDomainWitness

end Papers.arxiv_1403_6237
