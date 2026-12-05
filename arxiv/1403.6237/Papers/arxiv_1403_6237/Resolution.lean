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

public import Papers.arxiv_1403_6237.SemanticTree
public import Papers.arxiv_1403_6237.Unification

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Cases

/-!
# Fuzzy Linguistic Resolution, Lifting Lemma, Soundness, and Completeness

This module formalizes Section 4 (`main.tex:440-549`) of Nguyen, Vu, Doan, and Tran, *Resolution in
Linguistic First Order Logic based on Linear Symmetrical Hedge Algebra* (`arXiv:1403.6237`).

## Main definitions

- `ReliableClause`, `ReliableClause.ofClause`, `clauseSetReliability`: clauses paired with
  reliability `α > W` and reliability of finite clause sets (`main.tex:443-449`).
- `ReliableClause.IsVariant`: variable-renaming variants preserving reliability (`defi:variant`,
  `main.tex:452-453`).
- `Clause.IsFactor`, `ReliableClause.IsFactor`: factors via MGUs of nonempty literal subsets
  (`defi:factor`, `main.tex:458-459`).
- `combineReliability`: the reliability combination formula
  `α₃ = α₁ ⊓ α₂ ⊓ ¬(a ⊓ b) ⊓ (a ⊔ b)` (`formula:combine-reliability`, `main.tex:484`).
- `IsBinaryResolvent`, `IsResolvent`, `IsClauseResolvent`: binary resolution and full resolution
  inference rules (`defi:luathopgiai`, `defi:resolvent`, `main.tex:461-493`), using the strict
  repaired side condition `W < a ⊔ b` matching `main.tex:444, 514`.
- `IsLiteralBinaryResolvent`: the literal weak-disjunction (`W ≤ a ⊔ b`) rule from `main.tex:471`,
  retained to state the soundness counterexample in `Examples.lean`.
- `IsFiniteResolutionDerivation`, `IsInfiniteResolutionDerivation`, `DerivableFrom`,
  `ResolutionTree`: resolution derivations and resolution trees (`defi:derivable`,
  `main.tex:495-502, 545-548`).

## Main results

- `combineReliability_le_left`, `combineReliability_le_right`, `neutral_le_combineReliability`,
  `neutral_lt_combineReliability`: reliability monotonicity and threshold properties
  (`main.tex:477, 484-486`).
- `isBinaryResolvent_sound`, `isResolvent_sound`, `derivableFrom_sound`: soundness of linguistic
  resolution over non-neutral interpretations (`main.tex:488, 540-542`).
- `lifting_lemma`, `lifting_lemma_reliable`: the Lifting Lemma (`lemma:Lifting`,
  `main.tex:505-519`).
- `resolution_sound_and_complete`, `resolution_tree_sound_and_complete`: Soundness and Completeness
  of linguistic first-order resolution (`theo:completeness`, `main.tex:522-543`).
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe u v w w' t d

/-! ### Decidability-Free Clause Set Operations -/

section ClauseOps

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {τ : Type t}

/-- Erase a literal from a clause without requiring a `DecidableEq` instance. -/
noncomputable def clauseErase (C : Clause L V τ) (lit : Literal L V τ) : Clause L V τ := by
  classical
  exact C.erase lit

/-- Union of two clauses without requiring a `DecidableEq` instance. -/
noncomputable def clauseUnion (C₁ C₂ : Clause L V τ) : Clause L V τ := by
  classical
  exact C₁ ∪ C₂

theorem mem_clauseErase_iff {C : Clause L V τ} {lit x : Literal L V τ} :
    x ∈ clauseErase C lit ↔ x ≠ lit ∧ x ∈ C := by
  classical
  unfold clauseErase
  exact Finset.mem_erase

theorem mem_clauseUnion_iff {C₁ C₂ : Clause L V τ} {x : Literal L V τ} :
    x ∈ clauseUnion C₁ C₂ ↔ x ∈ C₁ ∨ x ∈ C₂ := by
  classical
  unfold clauseUnion
  exact Finset.mem_union

theorem clauseErase_eq_erase (C : Clause L V τ) (lit : Literal L V τ)
    [DecidableEq (Literal L V τ)] :
    clauseErase C lit = C.erase lit := by
  ext x
  rw [mem_clauseErase_iff, Finset.mem_erase]

theorem clauseUnion_eq_union (C₁ C₂ : Clause L V τ) [DecidableEq (Literal L V τ)] :
    clauseUnion C₁ C₂ = C₁ ∪ C₂ := by
  ext x
  rw [mem_clauseUnion_iff, Finset.mem_union]

theorem clause_subst_clauseUnion (σ : V → L.Term W) (C₁ C₂ : Clause L V τ) :
    Clause.subst σ (clauseUnion C₁ C₂) = clauseUnion (Clause.subst σ C₁) (Clause.subst σ C₂) := by
  ext x
  simp only [Clause.mem_subst_iff, mem_clauseUnion_iff]
  constructor
  · rintro ⟨lit, h | h, rfl⟩
    · exact Or.inl ⟨lit, h, rfl⟩
    · exact Or.inr ⟨lit, h, rfl⟩
  · rintro (⟨lit, h, rfl⟩ | ⟨lit, h, rfl⟩)
    · exact ⟨lit, Or.inl h, rfl⟩
    · exact ⟨lit, Or.inr h, rfl⟩

end ClauseOps

/-! ### Reliable Clauses, Reliability Formula, Variants, and Factors (`main.tex:443-460`) -/

/-- A clause paired with a reliability value `α > W` (`main.tex:443-445`). -/
@[ext]
structure ReliableClause (L : Language.{u, v}) (V : Type w) (τ : Type t)
    [LinguisticTruthDomain τ] : Type max u v w t where
  /-- Underlying linguistic clause `C`. -/
  clause : Clause L V τ
  /-- Reliability truth value `α`. -/
  reliability : τ
  /-- Strict reliability requirement `W < α` (`main.tex:444`). -/
  neutral_lt : LinguisticTruthDomain.neutral < reliability

section ReliableAndRules

variable {L : Language.{u, v}} {V : Type w} {τ : Type t} [LinguisticTruthDomain τ]

/-- Lift a bare clause to a reliable clause with maximal reliability `⊤` (`main.tex:569`). -/
def ReliableClause.ofClause (C : Clause L V τ) : ReliableClause L V τ :=
  ⟨C, ⊤, LinguisticTruthDomain.neutral_lt_top⟩

theorem ReliableClause.ofClause_clause (C : Clause L V τ) :
    (ReliableClause.ofClause C).clause = C := by
  unfold ofClause; rfl

theorem ReliableClause.ofClause_reliability (C : Clause L V τ) :
    (ReliableClause.ofClause C).reliability = ⊤ := by
  unfold ofClause; rfl

/-- Reliability `α₁ ∧ α₂ ∧ ... ∧ αₙ` of a finite set of reliable clauses (`main.tex:447-449`). -/
def clauseSetReliability (S : Finset (ReliableClause L V τ)) : τ :=
  S.inf ReliableClause.reliability

theorem neutral_lt_clauseSetReliability (S : Finset (ReliableClause L V τ)) :
    LinguisticTruthDomain.neutral < clauseSetReliability S := by
  classical
  unfold clauseSetReliability
  induction S using Finset.induction_on with
  | empty => exact LinguisticTruthDomain.neutral_lt_top
  | @insert R s _ ih =>
    rw [Finset.inf_insert]
    exact lt_min R.neutral_lt ih

/-- Reliability combination function `f(α₁, α₂, a, b) = α₁ ⊓ α₂ ⊓ ¬(a ⊓ b) ⊓ (a ⊔ b)`
(`formula:combine-reliability`, `main.tex:484`). -/
def combineReliability (α₁ α₂ a b : τ) : τ :=
  α₁ ⊓ α₂ ⊓ LinguisticTruthDomain.lneg (a ⊓ b) ⊓ (a ⊔ b)

theorem combineReliability_eq (α₁ α₂ a b : τ) :
    combineReliability α₁ α₂ a b =
      α₁ ⊓ α₂ ⊓ LinguisticTruthDomain.lneg (a ⊓ b) ⊓ (a ⊔ b) := by
  unfold combineReliability; rfl

/-- Reliability monotonicity (`main.tex:477`): `f(α₁, α₂, a, b) ≤ α₁`. -/
theorem combineReliability_le_left (α₁ α₂ a b : τ) :
    combineReliability α₁ α₂ a b ≤ α₁ := by
  rw [combineReliability_eq]
  exact le_trans inf_le_left (le_trans inf_le_left inf_le_left)

/-- Reliability monotonicity (`main.tex:477`): `f(α₁, α₂, a, b) ≤ α₂`. -/
theorem combineReliability_le_right (α₁ α₂ a b : τ) :
    combineReliability α₁ α₂ a b ≤ α₂ := by
  rw [combineReliability_eq]
  exact le_trans inf_le_left (le_trans inf_le_left inf_le_right)

/-- Non-strict threshold bound of `main.tex:486`: if `W ≤ α₁`, `W ≤ α₂`, `a ⊓ b < W`, and
`W ≤ a ⊔ b`, then `W ≤ f(α₁, α₂, a, b)`. -/
theorem neutral_le_combineReliability {α₁ α₂ a b : τ}
    (h1 : LinguisticTruthDomain.neutral ≤ α₁) (h2 : LinguisticTruthDomain.neutral ≤ α₂)
    (hinf : a ⊓ b < LinguisticTruthDomain.neutral)
    (hsup : LinguisticTruthDomain.neutral ≤ a ⊔ b) :
    LinguisticTruthDomain.neutral ≤ combineReliability α₁ α₂ a b := by
  rw [combineReliability_eq]
  have hneg : LinguisticTruthDomain.neutral < LinguisticTruthDomain.lneg (a ⊓ b) :=
    (LinguisticTruthDomain.neutral_lt_lneg_iff (a ⊓ b)).mpr hinf
  exact le_inf (le_inf (le_inf h1 h2) (le_of_lt hneg)) hsup

/-- Strict reliability preservation (matching `main.tex:444, 514`): if `W < α₁`, `W < α₂`,
`a ⊓ b < W`, and `W < a ⊔ b`, then `W < f(α₁, α₂, a, b)`. -/
theorem neutral_lt_combineReliability {α₁ α₂ a b : τ}
    (h1 : LinguisticTruthDomain.neutral < α₁) (h2 : LinguisticTruthDomain.neutral < α₂)
    (hinf : a ⊓ b < LinguisticTruthDomain.neutral)
    (hsup : LinguisticTruthDomain.neutral < a ⊔ b) :
    LinguisticTruthDomain.neutral < combineReliability α₁ α₂ a b := by
  rw [combineReliability_eq]
  have hneg : LinguisticTruthDomain.neutral < LinguisticTruthDomain.lneg (a ⊓ b) :=
    (LinguisticTruthDomain.neutral_lt_lneg_iff (a ⊓ b)).mpr hinf
  exact lt_min (lt_min (lt_min h1 h2) hneg) hsup

/-- Reliable clause variant (`defi:variant`, `main.tex:452-453`): bijective variable renaming
preserving reliability. -/
def ReliableClause.IsVariant (R₂ R₁ : ReliableClause L V τ) : Prop :=
  R₂.reliability = R₁.reliability ∧ Clause.IsVariant R₂.clause R₁.clause

theorem ReliableClause.isVariant_refl (R : ReliableClause L V τ) :
    ReliableClause.IsVariant R R :=
  ⟨rfl, Clause.isVariant_refl R.clause⟩

/-- Factor of a clause (`defi:factor`, `main.tex:458-459`): `C₂ = C₁ σ` where `σ` is an MGU of a
nonempty subset `M ⊆ C₁`. -/
def Clause.IsFactor (C₂ C₁ : Clause L V τ) : Prop :=
  ∃ M ⊆ C₁, M.Nonempty ∧ ∃ σ : V → L.Term V, IsMGULiteralFinset σ M ∧ C₂ = Clause.subst σ C₁

omit [LinguisticTruthDomain τ] in
theorem Clause.isFactor_self_of_nonempty {C : Clause L V τ} (hne : C.Nonempty) :
    Clause.IsFactor C C := by
  rcases hne with ⟨lit, hlit⟩
  refine ⟨{lit}, Finset.singleton_subset_iff.mpr hlit, Finset.singleton_nonempty lit,
    Language.Term.var, ?_, (Clause.subst_id C).symm⟩
  rw [isMGULiteralFinset_iff]
  refine ⟨isUnifierLiteralFinset_iff.mpr fun l₁ h1 l₂ h2 => ?_, fun σ _ => ⟨σ, fun _ => rfl⟩⟩
  rw [Finset.mem_singleton] at h1 h2
  subst h1; subst h2; rfl

/-- Factor of a reliable clause (`defi:factor`, `main.tex:458-459`), preserving reliability. -/
def ReliableClause.IsFactor (R₂ R₁ : ReliableClause L V τ) : Prop :=
  R₂.reliability = R₁.reliability ∧ Clause.IsFactor R₂.clause R₁.clause

theorem ReliableClause.isFactor_self_of_nonempty {R : ReliableClause L V τ}
    (hne : R.clause.Nonempty) : ReliableClause.IsFactor R R :=
  ⟨rfl, Clause.isFactor_self_of_nonempty hne⟩

/-- **Binary linguistic resolution rule (`defi:luathopgiai`, `main.tex:461-479`, repaired with
strict `W < a ⊔ b` matching `main.tex:444, 514`)**:
resolves variable-disjoint reliable clauses `(A^a ∨ C₁', α₁)` and `(B^b ∨ C₂', α₂)` on `A^a` and
`B^b` with `a ⊓ b < W`, `W < a ⊔ b`, and MGU `γ` of `A` and `B`, producing
`((C₁' ∪ C₂') γ, combineReliability α₁ α₂ a b)`. -/
def IsBinaryResolvent (R R₁ R₂ : ReliableClause L V τ) : Prop :=
  Disjoint (Clause.vars R₁.clause) (Clause.vars R₂.clause) ∧
  ∃ (L₁ L₂ : Literal L V τ),
    L₁ ∈ R₁.clause ∧ L₂ ∈ R₂.clause ∧
    L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral ∧
    LinguisticTruthDomain.neutral < L₁.val ⊔ L₂.val ∧
    ∃ γ : V → L.Term V, IsMGUAtom γ L₁.atom L₂.atom ∧
      R.clause =
        Clause.subst γ (clauseUnion (clauseErase R₁.clause L₁) (clauseErase R₂.clause L₂)) ∧
      R.reliability = combineReliability R₁.reliability R₂.reliability L₁.val L₂.val

theorem isBinaryResolvent_iff {R R₁ R₂ : ReliableClause L V τ} :
    IsBinaryResolvent R R₁ R₂ ↔
      Disjoint (Clause.vars R₁.clause) (Clause.vars R₂.clause) ∧
      ∃ (L₁ L₂ : Literal L V τ),
        L₁ ∈ R₁.clause ∧ L₂ ∈ R₂.clause ∧
        L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral ∧
        LinguisticTruthDomain.neutral < L₁.val ⊔ L₂.val ∧
        ∃ γ : V → L.Term V, IsMGUAtom γ L₁.atom L₂.atom ∧
          R.clause =
            Clause.subst γ (clauseUnion (clauseErase R₁.clause L₁) (clauseErase R₂.clause L₂)) ∧
          R.reliability = combineReliability R₁.reliability R₂.reliability L₁.val L₂.val := Iff.rfl

/-- Literal un-repaired binary resolution rule of `main.tex:471` with weak disjunction condition
`W ≤ a ⊔ b` (retaining raw reliability `α : τ`, since `α₃` can drop to `W`). Used in
`Examples.lean` to exhibit the soundness counterexample documented in `README.md`. -/
def IsLiteralBinaryResolvent (C : Clause L V τ) (α : τ)
    (R₁ R₂ : ReliableClause L V τ) : Prop :=
  Disjoint (Clause.vars R₁.clause) (Clause.vars R₂.clause) ∧
  ∃ (L₁ L₂ : Literal L V τ),
    L₁ ∈ R₁.clause ∧ L₂ ∈ R₂.clause ∧
    L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral ∧
    LinguisticTruthDomain.neutral ≤ L₁.val ⊔ L₂.val ∧
    ∃ γ : V → L.Term V, IsMGUAtom γ L₁.atom L₂.atom ∧
      C = Clause.subst γ (clauseUnion (clauseErase R₁.clause L₁) (clauseErase R₂.clause L₂)) ∧
      α = combineReliability R₁.reliability R₂.reliability L₁.val L₂.val

theorem isLiteralBinaryResolvent_iff {C : Clause L V τ} {α : τ}
    {R₁ R₂ : ReliableClause L V τ} :
    IsLiteralBinaryResolvent C α R₁ R₂ ↔
      Disjoint (Clause.vars R₁.clause) (Clause.vars R₂.clause) ∧
      ∃ (L₁ L₂ : Literal L V τ),
        L₁ ∈ R₁.clause ∧ L₂ ∈ R₂.clause ∧
        L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral ∧
        LinguisticTruthDomain.neutral ≤ L₁.val ⊔ L₂.val ∧
        ∃ γ : V → L.Term V, IsMGUAtom γ L₁.atom L₂.atom ∧
          C = Clause.subst γ (clauseUnion (clauseErase R₁.clause L₁) (clauseErase R₂.clause L₂)) ∧
          α = combineReliability R₁.reliability R₂.reliability L₁.val L₂.val := Iff.rfl

/-- **Resolvent (`defi:resolvent`, `main.tex:490-493`)**:
a binary resolvent of factors of variable-disjoint variants of `R₁` and `R₂`. -/
def IsResolvent (R R₁ R₂ : ReliableClause L V τ) : Prop :=
  ∃ V₁ V₂ F₁ F₂ : ReliableClause L V τ,
    ReliableClause.IsVariant V₁ R₁ ∧
    ReliableClause.IsVariant V₂ R₂ ∧
    ReliableClause.IsFactor F₁ V₁ ∧
    ReliableClause.IsFactor F₂ V₂ ∧
    IsBinaryResolvent R F₁ F₂

theorem isResolvent_of_isBinaryResolvent {R R₁ R₂ : ReliableClause L V τ}
    (h : IsBinaryResolvent R R₁ R₂) : IsResolvent R R₁ R₂ := by
  rcases h with ⟨hdisj, L₁, L₂, hL₁, hL₂, hinf, hsup, γ, hmgu, hC, hα⟩
  exact ⟨R₁, R₂, R₁, R₂,
    ReliableClause.isVariant_refl R₁,
    ReliableClause.isVariant_refl R₂,
    ReliableClause.isFactor_self_of_nonempty ⟨L₁, hL₁⟩,
    ReliableClause.isFactor_self_of_nonempty ⟨L₂, hL₂⟩,
    hdisj, L₁, L₂, hL₁, hL₂, hinf, hsup, γ, hmgu, hC, hα⟩

/-- Clause-level resolvent relation (for bare clauses without tracking reliability). -/
def IsClauseResolvent (C C₁ C₂ : Clause L V τ) : Prop :=
  ∃ V₁ V₂ F₁ F₂ : Clause L V τ,
    Clause.IsVariant V₁ C₁ ∧
    Clause.IsVariant V₂ C₂ ∧
    Clause.IsFactor F₁ V₁ ∧
    Clause.IsFactor F₂ V₂ ∧
    Disjoint (Clause.vars F₁) (Clause.vars F₂) ∧
    ∃ (L₁ L₂ : Literal L V τ),
      L₁ ∈ F₁ ∧ L₂ ∈ F₂ ∧
      L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral ∧
      LinguisticTruthDomain.neutral < L₁.val ⊔ L₂.val ∧
      ∃ γ : V → L.Term V, IsMGUAtom γ L₁.atom L₂.atom ∧
        C = Clause.subst γ (clauseUnion (clauseErase F₁ L₁) (clauseErase F₂ L₂))

theorem isClauseResolvent_of_isResolvent {R R₁ R₂ : ReliableClause L V τ}
    (h : IsResolvent R R₁ R₂) : IsClauseResolvent R.clause R₁.clause R₂.clause := by
  rcases h with ⟨V₁, V₂, F₁, F₂, hV₁, hV₂, hF₁, hF₂, hdisj, L₁, L₂, hL₁, hL₂, hinf, hsup, γ,
    hmgu, hC, _⟩
  exact ⟨V₁.clause, V₂.clause, F₁.clause, F₂.clause, hV₁.2, hV₂.2, hF₁.2, hF₂.2, hdisj,
    L₁, L₂, hL₁, hL₂, hinf, hsup, γ, hmgu, hC⟩

theorem isResolvent_of_isClauseResolvent {C : Clause L V τ} {R₁ R₂ : ReliableClause L V τ}
    (h : IsClauseResolvent C R₁.clause R₂.clause) :
    ∃ R : ReliableClause L V τ, R.clause = C ∧ IsResolvent R R₁ R₂ := by
  rcases h with ⟨V₁, V₂, F₁, F₂, hV₁, hV₂, hF₁, hF₂, hdisj, L₁, L₂, hL₁, hL₂, hinf, hsup, γ,
    hmgu, hC⟩
  let R : ReliableClause L V τ :=
    ⟨C, combineReliability R₁.reliability R₂.reliability L₁.val L₂.val,
      neutral_lt_combineReliability R₁.neutral_lt R₂.neutral_lt hinf hsup⟩
  refine ⟨R, rfl,
    ⟨V₁, R₁.reliability, R₁.neutral_lt⟩,
    ⟨V₂, R₂.reliability, R₂.neutral_lt⟩,
    ⟨F₁, R₁.reliability, R₁.neutral_lt⟩,
    ⟨F₂, R₂.reliability, R₂.neutral_lt⟩,
    ⟨rfl, hV₁⟩, ⟨rfl, hV₂⟩, ⟨rfl, hF₁⟩, ⟨rfl, hF₂⟩,
    hdisj, L₁, L₂, hL₁, hL₂, hinf, hsup, γ, hmgu, hC, rfl⟩

/-! ### Resolution Derivations and Trees (`defi:derivable`, `main.tex:495-502, 545-548`) -/

/-- A finite resolution derivation `S₀, S₁, ..., Sₙ` (`defi:derivable`, `main.tex:495-502`). -/
def IsFiniteResolutionDerivation (S₀ : Set (ReliableClause L V τ)) (n : ℕ)
    (seq : Fin (n + 1) → Set (ReliableClause L V τ)) : Prop :=
  seq 0 = S₀ ∧
  ∀ i : Fin n, ∃ R : ReliableClause L V τ,
    R ∉ seq i.castSucc ∧
    (∃ R₁ ∈ seq i.castSucc, ∃ R₂ ∈ seq i.castSucc, IsResolvent R R₁ R₂) ∧
    seq i.succ = insert R (seq i.castSucc)

/-- An infinite resolution derivation `S₀, S₁, ...` (`defi:derivable`, `main.tex:495-502`). -/
def IsInfiniteResolutionDerivation (S₀ : Set (ReliableClause L V τ))
    (seq : ℕ → Set (ReliableClause L V τ)) : Prop :=
  seq 0 = S₀ ∧
  ∀ i : ℕ, ∃ R : ReliableClause L V τ,
    R ∉ seq i ∧
    (∃ R₁ ∈ seq i, ∃ R₂ ∈ seq i, IsResolvent R R₁ R₂) ∧
    seq (i + 1) = insert R (seq i)

theorem isInfiniteResolutionDerivation_iff {S₀ : Set (ReliableClause L V τ)}
    {seq : ℕ → Set (ReliableClause L V τ)} :
    IsInfiniteResolutionDerivation S₀ seq ↔
      seq 0 = S₀ ∧
      ∀ i : ℕ, ∃ R : ReliableClause L V τ,
        R ∉ seq i ∧
        (∃ R₁ ∈ seq i, ∃ R₂ ∈ seq i, IsResolvent R R₁ R₂) ∧
        seq (i + 1) = insert R (seq i) := Iff.rfl

/-- Inductive derivability of a reliable clause `R` from initial reliable clause set `S₀`. -/
inductive DerivableFrom (S₀ : Set (ReliableClause L V τ)) : ReliableClause L V τ → Prop
  | mem {R : ReliableClause L V τ} : R ∈ S₀ → DerivableFrom S₀ R
  | resolve {R R₁ R₂ : ReliableClause L V τ} :
      DerivableFrom S₀ R₁ → DerivableFrom S₀ R₂ → IsResolvent R R₁ R₂ → DerivableFrom S₀ R

/-- Explicit binary resolution tree (`main.tex:545-548`) with conclusion `R` and reliability
`R.reliability`. -/
inductive ResolutionTree (S₀ : Set (ReliableClause L V τ)) :
    ReliableClause L V τ → Type max u v w t
  | leaf (R : ReliableClause L V τ) (hmem : R ∈ S₀) : ResolutionTree S₀ R
  | node {R₁ R₂ : ReliableClause L V τ} (R : ReliableClause L V τ)
      (left : ResolutionTree S₀ R₁) (right : ResolutionTree S₀ R₂)
      (hres : IsResolvent R R₁ R₂) : ResolutionTree S₀ R

/-- The reliability of a resolution tree (`main.tex:547-548`). -/
def ResolutionTree.reliability {S₀ : Set (ReliableClause L V τ)} {R : ReliableClause L V τ}
    (_ : ResolutionTree S₀ R) : τ :=
  R.reliability

theorem ResolutionTree.reliability_eq {S₀ : Set (ReliableClause L V τ)}
    {R : ReliableClause L V τ} (t : ResolutionTree S₀ R) :
    t.reliability = R.reliability := by
  unfold ResolutionTree.reliability; rfl

theorem derivableFrom_iff_nonempty_resolutionTree {S₀ : Set (ReliableClause L V τ)}
    {R : ReliableClause L V τ} :
    DerivableFrom S₀ R ↔ Nonempty (ResolutionTree S₀ R) := by
  constructor
  · intro h
    induction h with
    | mem hm => exact ⟨ResolutionTree.leaf _ hm⟩
    | resolve _ _ hres ih₁ ih₂ =>
      obtain ⟨t₁⟩ := ih₁
      obtain ⟨t₂⟩ := ih₂
      exact ⟨ResolutionTree.node _ t₁ t₂ hres⟩
  · rintro ⟨t⟩
    induction t with
    | leaf R hm => exact DerivableFrom.mem hm
    | node R _ _ hres ih₁ ih₂ => exact DerivableFrom.resolve ih₁ ih₂ hres

private theorem derivableFrom_of_isFiniteResolutionDerivation {S₀ : Set (ReliableClause L V τ)}
    {n : ℕ} {seq : Fin (n + 1) → Set (ReliableClause L V τ)}
    (hder : IsFiniteResolutionDerivation S₀ n seq) :
    ∀ (i : Fin (n + 1)) {R : ReliableClause L V τ}, R ∈ seq i → DerivableFrom S₀ R := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    intro R hR
    have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, hder.1] at hR
    exact DerivableFrom.mem hR
  | succ m ih =>
    intro R hR
    have hm : m < n := Nat.lt_of_succ_lt_succ hk
    rcases hder.2 ⟨m, hm⟩ with ⟨R', _, ⟨R₁, hR₁, R₂, hR₂, hres⟩, hstep⟩
    have hsucc : (⟨m + 1, hk⟩ : Fin (n + 1)) = (⟨m, hm⟩ : Fin n).succ := rfl
    rw [hsucc, hstep] at hR
    rcases Set.mem_insert_iff.mp hR with rfl | hprev
    · exact DerivableFrom.resolve (ih (Nat.lt_of_succ_lt hk) hR₁)
        (ih (Nat.lt_of_succ_lt hk) hR₂) hres
    · exact ih (Nat.lt_of_succ_lt hk) hprev

private theorem finiteResolutionDerivation_mono {S₀ : Set (ReliableClause L V τ)} {n : ℕ}
    {seq : Fin (n + 1) → Set (ReliableClause L V τ)}
    (hder : IsFiniteResolutionDerivation S₀ n seq) {i j : Fin (n + 1)} (hij : i ≤ j) :
    seq i ⊆ seq j := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  induction b, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hak ih =>
    have hk : k < n := Nat.lt_of_succ_lt_succ hb
    rcases hder.2 ⟨k, hk⟩ with ⟨R', _, _, hstep⟩
    have hsub : seq ⟨k, Nat.lt_of_succ_lt hb⟩ ⊆ seq ⟨k + 1, hb⟩ := by
      have hs : (⟨k + 1, hb⟩ : Fin (n + 1)) = (⟨k, hk⟩ : Fin n).succ := rfl
      rw [hs, hstep]
      exact Set.subset_insert _ _
    exact (ih (Nat.lt_of_succ_lt hb)).trans hsub

private theorem extend_finiteResolutionDerivation {S₀ : Set (ReliableClause L V τ)}
    {R : ReliableClause L V τ} (hR : DerivableFrom S₀ R) :
    ∀ {n : ℕ} {seq : Fin (n + 1) → Set (ReliableClause L V τ)},
      IsFiniteResolutionDerivation S₀ n seq →
      ∃ (m : ℕ) (seq' : Fin (m + 1) → Set (ReliableClause L V τ)),
        IsFiniteResolutionDerivation S₀ m seq' ∧
        seq (Fin.last n) ⊆ seq' (Fin.last m) ∧
        R ∈ seq' (Fin.last m) := by
  induction hR with
  | @mem R hm =>
    intro n seq hder
    refine ⟨n, seq, hder, Set.Subset.rfl, ?_⟩
    have hsub := finiteResolutionDerivation_mono hder (Fin.zero_le (Fin.last n))
    rw [hder.1] at hsub
    exact hsub hm
  | @resolve R R₁ R₂ _ _ hres ih₁ ih₂ =>
    intro n seq hder
    rcases ih₁ hder with ⟨m₁, seq₁, hder₁, hsub₁, hR₁⟩
    rcases ih₂ hder₁ with ⟨m₂, seq₂, hder₂, hsub₂, hR₂⟩
    have hR₁' : R₁ ∈ seq₂ (Fin.last m₂) := hsub₂ hR₁
    by_cases hmem : R ∈ seq₂ (Fin.last m₂)
    · exact ⟨m₂, seq₂, hder₂, hsub₁.trans hsub₂, hmem⟩
    · let seq₃ : Fin (m₂ + 1 + 1) → Set (ReliableClause L V τ) :=
        Fin.snoc (α := fun _ => Set (ReliableClause L V τ)) seq₂ (insert R (seq₂ (Fin.last m₂)))
      have hder₃ : IsFiniteResolutionDerivation S₀ (m₂ + 1) seq₃ := by
        refine ⟨?_, fun i => ?_⟩
        · change Fin.snoc (α := fun _ => Set (ReliableClause L V τ))
            seq₂ (insert R (seq₂ (Fin.last m₂))) 0 = S₀
          have h0 : (0 : Fin (m₂ + 1 + 1)) = (0 : Fin (m₂ + 1)).castSucc := rfl
          rw [h0, Fin.snoc_castSucc, hder₂.1]
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · refine ⟨R, ?_, ⟨R₁, ?_, R₂, ?_, hres⟩, ?_⟩
            · simp only [seq₃, Fin.snoc_castSucc]; exact hmem
            · simp only [seq₃, Fin.snoc_castSucc]; exact hR₁'
            · simp only [seq₃, Fin.snoc_castSucc]; exact hR₂
            · simp only [seq₃, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          · rcases hder₂.2 j with ⟨R', hnot, hprem, hstep⟩
            refine ⟨R', ?_, ?_, ?_⟩
            · simp only [seq₃, Fin.snoc_castSucc]; exact hnot
            · simp only [seq₃, Fin.snoc_castSucc]; exact hprem
            · have hs : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hs]
              simp only [seq₃, Fin.snoc_castSucc]
              exact hstep
      refine ⟨m₂ + 1, seq₃, hder₃, ?_, ?_⟩
      · have hlast : seq₃ (Fin.last (m₂ + 1)) = insert R (seq₂ (Fin.last m₂)) :=
          Fin.snoc_last (α := fun _ => Set (ReliableClause L V τ)) _ _
        rw [hlast]
        exact (hsub₁.trans hsub₂).trans (Set.subset_insert _ _)
      · rw [show seq₃ (Fin.last (m₂ + 1)) = insert R (seq₂ (Fin.last m₂)) from
          Fin.snoc_last (α := fun _ => Set (ReliableClause L V τ)) _ _]
        exact Set.mem_insert _ _

theorem derivableFrom_iff_exists_finiteResolutionDerivation {S₀ : Set (ReliableClause L V τ)}
    {R : ReliableClause L V τ} :
    DerivableFrom S₀ R ↔
      ∃ (n : ℕ) (seq : Fin (n + 1) → Set (ReliableClause L V τ)),
        IsFiniteResolutionDerivation S₀ n seq ∧ R ∈ seq (Fin.last n) := by
  constructor
  · intro hR
    let seq0 : Fin 1 → Set (ReliableClause L V τ) := fun _ => S₀
    have h0 : IsFiniteResolutionDerivation S₀ 0 seq0 := ⟨rfl, fun i => Fin.elim0 i⟩
    rcases extend_finiteResolutionDerivation hR h0 with ⟨m, seq, hder, _, hmem⟩
    exact ⟨m, seq, hder, hmem⟩
  · rintro ⟨n, seq, hder, hmem⟩
    exact derivableFrom_of_isFiniteResolutionDerivation hder (Fin.last n) hmem

end ReliableAndRules

/-! ### Soundness of Linguistic Resolution (`main.tex:488, 540-542`) -/

section Soundness

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {τ : Type t} [LinguisticTruthDomain τ]

theorem satisfiesClause_of_subst {D : Type d} {I : Interpretation L τ D}
    {C : Clause L V τ} (hC : SatisfiesClause I C) (σ : V → L.Term W) :
    SatisfiesClause I (Clause.subst σ C) := by
  rw [satisfiesClause_iff] at hC ⊢
  intro ρ
  rw [I.evalClause_subst]
  exact hC (fun v => I.evalTerm ρ (σ v))

theorem satisfiesClause_of_isVariant {D : Type d} {I : Interpretation L τ D}
    {C₁ C₂ : Clause L V τ} (hC₁ : SatisfiesClause I C₁) (hvar : Clause.IsVariant C₂ C₁) :
    SatisfiesClause I C₂ := by
  rcases Clause.isVariant_iff.mp hvar with ⟨e, rfl⟩
  rw [Clause.relabel_eq_subst]
  exact satisfiesClause_of_subst hC₁ _

theorem satisfiesClause_of_isFactor {D : Type d} {I : Interpretation L τ D}
    {C₁ C₂ : Clause L V τ} (hC₁ : SatisfiesClause I C₁) (hfac : Clause.IsFactor C₂ C₁) :
    SatisfiesClause I C₂ := by
  rcases hfac with ⟨_, _, _, σ, _, rfl⟩
  exact satisfiesClause_of_subst hC₁ σ

/-- **Soundness of binary linguistic resolution (`main.tex:488`)** over non-neutral
interpretations. -/
theorem isBinaryResolvent_sound {D : Type d} {I : Interpretation L τ D} (hnn : I.IsNonNeutral)
    {R R₁ R₂ : ReliableClause L V τ}
    (h1 : SatisfiesClause I R₁.clause) (h2 : SatisfiesClause I R₂.clause)
    (hres : IsBinaryResolvent R R₁ R₂) :
    SatisfiesClause I R.clause := by
  rcases hres with ⟨_, L₁, L₂, hL₁, hL₂, hinf, hsup, γ, hmgu, hRclause, _⟩
  rw [satisfiesClause_iff] at h1 h2 ⊢
  intro ρ
  let ρ' : V → D := fun v => I.evalTerm ρ (γ v)
  have h1' := (I.neutral_le_evalClause_iff ρ' R₁.clause).mp (h1 ρ')
  have h2' := (I.neutral_le_evalClause_iff ρ' R₂.clause).mp (h2 ρ')
  rcases h1' with ⟨lit₁, hlit₁, hval₁⟩
  rcases h2' with ⟨lit₂, hlit₂, hval₂⟩
  rw [hRclause, I.evalClause_subst, I.neutral_le_evalClause_iff]
  by_cases heq₁ : lit₁ = L₁
  · by_cases heq₂ : lit₂ = L₂
    · exfalso
      rw [heq₁] at hval₁
      rw [heq₂] at hval₂
      have hatom : I.evalAtom ρ' L₁.atom = I.evalAtom ρ' L₂.atom := by
        have h1a : I.evalAtom ρ' L₁.atom = I.evalAtom ρ (L₁.atom.subst γ) :=
          (I.evalAtom_subst ρ γ L₁.atom).symm
        have h2a : I.evalAtom ρ' L₂.atom = I.evalAtom ρ (L₂.atom.subst γ) :=
          (I.evalAtom_subst ρ γ L₂.atom).symm
        rw [h1a, h2a]
        exact congrArg (I.evalAtom ρ) (isUnifierAtom_iff.mp (isMGUAtom_iff.mp hmgu).1)
      have hnn_atom : I.evalAtom ρ' L₁.atom ≠ LinguisticTruthDomain.neutral := by
        rw [evalAtom_eq]
        exact (Interpretation.isNonNeutral_iff.mp hnn) L₁.atom.rel _
      rw [evalLiteral_eq] at hval₁ hval₂
      rw [← hatom] at hval₂
      rw [← LinguisticTruthDomain.land_eq_inf] at hinf
      rw [← LinguisticTruthDomain.lor_eq_sup] at hsup
      rcases evalLitVal_contra_of_nonNeutral hnn_atom hinf hsup with hlt₁ | hlt₂
      · exact not_lt_of_ge hval₁ hlt₁
      · exact not_lt_of_ge hval₂ hlt₂
    · exact ⟨lit₂, mem_clauseUnion_iff.mpr (Or.inr (mem_clauseErase_iff.mpr ⟨heq₂, hlit₂⟩)), hval₂⟩
  · exact ⟨lit₁, mem_clauseUnion_iff.mpr (Or.inl (mem_clauseErase_iff.mpr ⟨heq₁, hlit₁⟩)), hval₁⟩

/-- **Soundness of linguistic resolution (`main.tex:488, 540-541`)** over non-neutral
interpretations. -/
theorem isResolvent_sound {D : Type d} {I : Interpretation L τ D} (hnn : I.IsNonNeutral)
    {R R₁ R₂ : ReliableClause L V τ}
    (h1 : SatisfiesClause I R₁.clause) (h2 : SatisfiesClause I R₂.clause)
    (hres : IsResolvent R R₁ R₂) :
    SatisfiesClause I R.clause := by
  rcases hres with ⟨V₁, V₂, F₁, F₂, hV₁, hV₂, hF₁, hF₂, hbin⟩
  exact isBinaryResolvent_sound hnn
    (satisfiesClause_of_isFactor (satisfiesClause_of_isVariant h1 hV₁.2) hF₁.2)
    (satisfiesClause_of_isFactor (satisfiesClause_of_isVariant h2 hV₂.2) hF₂.2)
    hbin

/-- Every clause derivable from `S₀` is satisfied by every non-neutral model of `S₀`. -/
theorem derivableFrom_sound {D : Type d} {I : Interpretation L τ D} (hnn : I.IsNonNeutral)
    {S₀ : Set (ReliableClause L V τ)} (hsat : ∀ R ∈ S₀, SatisfiesClause I R.clause)
    {R : ReliableClause L V τ} (hder : DerivableFrom S₀ R) :
    SatisfiesClause I R.clause := by
  induction hder with
  | mem hm => exact hsat _ hm
  | resolve _ _ hres ih₁ ih₂ => exact isResolvent_sound hnn ih₁ ih₂ hres

/-- Refutation soundness (`theo:completeness`, `⇐` direction, `main.tex:540-542`):
if the empty clause is derivable from `S`, then `S` is unsatisfiable over non-neutral
interpretations. -/
theorem unsatisfiable_of_derivable_empty {S : ClauseSet L V τ} {R : ReliableClause L V τ}
    (hder : DerivableFrom (ReliableClause.ofClause '' S) R) (hemp : R.clause = emptyClause) :
    UnsatisfiableClauseSetNonNeutral S := by
  rw [unsatisfiableClauseSetNonNeutral_iff, satisfiableClauseSetNonNeutral_iff]
  rintro ⟨D, hD, I, hnn, hsat⟩
  have hsat₀ : ∀ R' ∈ ReliableClause.ofClause '' S, SatisfiesClause I R'.clause := by
    rintro _ ⟨C, hC, rfl⟩
    exact (satisfiesClauseSet_iff.mp hsat) C hC
  have hR := derivableFrom_sound hnn hsat₀ hder
  rw [hemp] at hR
  exact not_satisfiesClause_empty I hR

end Soundness

/-! ### Lifting Lemma (`lemma:Lifting`, `main.tex:505-519`) -/

section Lifting

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {τ : Type t} [LinguisticTruthDomain τ]

/-- Core cross-universe lifting lemma: lifts any binary resolution step on `W`-instances
`Clause.subst σ₁ R₁.clause` and `Clause.subst σ₂ R₂.clause` (with ANY unifier `γ : W → L.Term W`,
without requiring variable disjointness in `W`) to a reliable resolvent `R` of `R₁` and `R₂` whose
instance under `compSubst γ τ` equals the resolved instance, preserving reliability. -/
theorem lifting_core [Infinite V] {R₁ R₂ : ReliableClause L V τ}
    {σ₁ σ₂ : V → L.Term W} {L₁' L₂' : Literal L W τ}
    (hL₁' : L₁' ∈ Clause.subst σ₁ R₁.clause) (hL₂' : L₂' ∈ Clause.subst σ₂ R₂.clause)
    (hinf : L₁'.val ⊓ L₂'.val < LinguisticTruthDomain.neutral)
    (hsup : LinguisticTruthDomain.neutral < L₁'.val ⊔ L₂'.val)
    {γ : W → L.Term W} (hγ : IsUnifierAtom γ L₁'.atom L₂'.atom) :
    ∃ (R : ReliableClause L V τ) (η : V → L.Term W),
      IsResolvent R R₁ R₂ ∧
      R.reliability = combineReliability R₁.reliability R₂.reliability L₁'.val L₂'.val ∧
      Clause.subst η R.clause =
        Clause.subst γ
          (clauseUnion (clauseErase (Clause.subst σ₁ R₁.clause) L₁')
            (clauseErase (Clause.subst σ₂ R₂.clause) L₂')) ∧
      ∀ v : V, ∃ u : V, η v = (σ₁ u).subst γ ∨ η v = (σ₂ u).subst γ := by
  classical
  obtain ⟨e, hdisjD⟩ := exists_disjoint_variant R₁.clause R₂.clause
  let D₁ : Clause L V τ := R₁.clause
  let D₂ : Clause L V τ := Clause.relabel e R₂.clause
  let V₁ : ReliableClause L V τ := R₁
  let V₂ : ReliableClause L V τ := ⟨D₂, R₂.reliability, R₂.neutral_lt⟩
  have hV₁ : ReliableClause.IsVariant V₁ R₁ := ReliableClause.isVariant_refl R₁
  have hV₂ : ReliableClause.IsVariant V₂ R₂ := ⟨rfl, Clause.isVariant_iff.mpr ⟨e, rfl⟩⟩
  let θ : V → L.Term W := fun v => if v ∈ Clause.vars D₁ then σ₁ v else σ₂ (e.symm v)
  have hθD₁ : Clause.subst θ D₁ = Clause.subst σ₁ R₁.clause :=
    Clause.subst_congr fun x hx => by simp only [θ, hx, ↓reduceIte]
  have hθD₂ : Clause.subst θ D₂ = Clause.subst σ₂ R₂.clause := by
    have h1 : Clause.subst θ D₂ = Clause.subst (fun v => σ₂ (e.symm v)) D₂ :=
      Clause.subst_congr fun x hx => by
        have hnot : x ∉ Clause.vars D₁ := Finset.disjoint_right.mp hdisjD hx
        simp only [θ, hnot, ↓reduceIte]
    rw [h1]
    dsimp only [D₂]
    rw [Clause.relabel_eq_subst, Clause.subst_comp]
    congr 1; funext v
    simp only [Language.Term.subst, Equiv.symm_apply_apply]
  let M₁ : Finset (Literal L V τ) := D₁.filter fun lit => lit.subst θ = L₁'
  let M₂ : Finset (Literal L V τ) := D₂.filter fun lit => lit.subst θ = L₂'
  have hM₁_sub : M₁ ⊆ D₁ := Finset.filter_subset _ _
  have hM₂_sub : M₂ ⊆ D₂ := Finset.filter_subset _ _
  have hM₁_ne : M₁.Nonempty := by
    rw [← hθD₁] at hL₁'
    rcases Clause.mem_subst_iff.mp hL₁' with ⟨lit, hlit, heq⟩
    exact ⟨lit, Finset.mem_filter.mpr ⟨hlit, heq⟩⟩
  have hM₂_ne : M₂.Nonempty := by
    rw [← hθD₂] at hL₂'
    rcases Clause.mem_subst_iff.mp hL₂' with ⟨lit, hlit, heq⟩
    exact ⟨lit, Finset.mem_filter.mpr ⟨hlit, heq⟩⟩
  have hunif₁ : IsUnifierLiteralFinset θ M₁ := isUnifierLiteralFinset_iff.mpr fun l₁ h1 l₂ h2 =>
    ((Finset.mem_filter.mp h1).2).trans ((Finset.mem_filter.mp h2).2).symm
  have hunif₂ : IsUnifierLiteralFinset θ M₂ := isUnifierLiteralFinset_iff.mpr fun l₁ h1 l₂ h2 =>
    ((Finset.mem_filter.mp h1).2).trans ((Finset.mem_filter.mp h2).2).symm
  obtain ⟨φ₁, hφ₁, hφ₁θ⟩ := unifyLiteralFinset_complete hunif₁
  obtain ⟨φ₂, hφ₂, hφ₂θ⟩ := unifyLiteralFinset_complete hunif₂
  let E₁ : Clause L V τ := Clause.subst φ₁ D₁
  let E₂ : Clause L V τ := Clause.subst φ₂ D₂
  let F₁ : ReliableClause L V τ := ⟨E₁, R₁.reliability, R₁.neutral_lt⟩
  let F₂ : ReliableClause L V τ := ⟨E₂, R₂.reliability, R₂.neutral_lt⟩
  have hF₁ : ReliableClause.IsFactor F₁ V₁ :=
    ⟨rfl, M₁, hM₁_sub, hM₁_ne, φ₁, unifyLiteralFinset_isMGU hφ₁, rfl⟩
  have hF₂ : ReliableClause.IsFactor F₂ V₂ :=
    ⟨rfl, M₂, hM₂_sub, hM₂_ne, φ₂, unifyLiteralFinset_isMGU hφ₂, rfl⟩
  have hdisjE : Disjoint (Clause.vars E₁) (Clause.vars E₂) :=
    hdisjD.mono (unifyLiteralFinset_vars_subset hM₁_sub hφ₁)
      (unifyLiteralFinset_vars_subset hM₂_sub hφ₂)
  obtain ⟨lit₁₀, hlit₁₀⟩ := hM₁_ne
  obtain ⟨lit₂₀, hlit₂₀⟩ := hM₂_ne
  let L₁ : Literal L V τ := lit₁₀.subst φ₁
  let L₂ : Literal L V τ := lit₂₀.subst φ₂
  have hL₁_mem : L₁ ∈ E₁ := Clause.mem_subst_iff.mpr ⟨lit₁₀, hM₁_sub hlit₁₀, rfl⟩
  have hL₂_mem : L₂ ∈ E₂ := Clause.mem_subst_iff.mpr ⟨lit₂₀, hM₂_sub hlit₂₀, rfl⟩
  have hL₁_subst : L₁.subst θ = L₁' := by
    dsimp only [L₁]
    rw [Literal.subst_comp]
    have heq : (fun v => (φ₁ v).subst θ) = θ := funext hφ₁θ
    rw [heq]
    exact (Finset.mem_filter.mp hlit₁₀).2
  have hL₂_subst : L₂.subst θ = L₂' := by
    dsimp only [L₂]
    rw [Literal.subst_comp]
    have heq : (fun v => (φ₂ v).subst θ) = θ := funext hφ₂θ
    rw [heq]
    exact (Finset.mem_filter.mp hlit₂₀).2
  have hL₁_val : L₁.val = L₁'.val := by
    have := congrArg Literal.val hL₁_subst
    simpa [Literal.subst_val] using this
  have hL₂_val : L₂.val = L₂'.val := by
    have := congrArg Literal.val hL₂_subst
    simpa [Literal.subst_val] using this
  have herase₁ : Clause.subst θ (clauseErase E₁ L₁) =
      clauseErase (Clause.subst σ₁ R₁.clause) L₁' := by
    rw [← hθD₁]
    ext lit'
    simp only [Clause.mem_subst_iff, mem_clauseErase_iff]
    constructor
    · rintro ⟨l, ⟨hlne, hlE₁⟩, rfl⟩
      rcases Clause.mem_subst_iff.mp hlE₁ with ⟨l₀, hl₀D₁, rfl⟩
      have heqθ : (l₀.subst φ₁).subst θ = l₀.subst θ := by
        rw [Literal.subst_comp]; congr 1; funext v; exact hφ₁θ v
      rw [heqθ]
      refine ⟨fun h => ?_, ⟨l₀, hl₀D₁, rfl⟩⟩
      have hl₀M₁ : l₀ ∈ M₁ := Finset.mem_filter.mpr ⟨hl₀D₁, h⟩
      exact hlne
        (isUnifierLiteralFinset_iff.mp (unifyLiteralFinset_sound hφ₁) l₀ hl₀M₁ lit₁₀ hlit₁₀)
    · rintro ⟨hne', ⟨l₀, hl₀D₁, rfl⟩⟩
      have heqθ : (l₀.subst φ₁).subst θ = l₀.subst θ := by
        rw [Literal.subst_comp]; congr 1; funext v; exact hφ₁θ v
      refine ⟨l₀.subst φ₁, ⟨fun h => ?_, Clause.mem_subst_iff.mpr ⟨l₀, hl₀D₁, rfl⟩⟩, heqθ⟩
      have := congrArg (Literal.subst θ) h
      rw [heqθ, hL₁_subst] at this
      exact hne' this
  have herase₂ : Clause.subst θ (clauseErase E₂ L₂) =
      clauseErase (Clause.subst σ₂ R₂.clause) L₂' := by
    rw [← hθD₂]
    ext lit'
    simp only [Clause.mem_subst_iff, mem_clauseErase_iff]
    constructor
    · rintro ⟨l, ⟨hlne, hlE₂⟩, rfl⟩
      rcases Clause.mem_subst_iff.mp hlE₂ with ⟨l₀, hl₀D₂, rfl⟩
      have heqθ : (l₀.subst φ₂).subst θ = l₀.subst θ := by
        rw [Literal.subst_comp]; congr 1; funext v; exact hφ₂θ v
      rw [heqθ]
      refine ⟨fun h => ?_, ⟨l₀, hl₀D₂, rfl⟩⟩
      have hl₀M₂ : l₀ ∈ M₂ := Finset.mem_filter.mpr ⟨hl₀D₂, h⟩
      exact hlne
        (isUnifierLiteralFinset_iff.mp (unifyLiteralFinset_sound hφ₂) l₀ hl₀M₂ lit₂₀ hlit₂₀)
    · rintro ⟨hne', ⟨l₀, hl₀D₂, rfl⟩⟩
      have heqθ : (l₀.subst φ₂).subst θ = l₀.subst θ := by
        rw [Literal.subst_comp]; congr 1; funext v; exact hφ₂θ v
      refine ⟨l₀.subst φ₂, ⟨fun h => ?_, Clause.mem_subst_iff.mpr ⟨l₀, hl₀D₂, rfl⟩⟩, heqθ⟩
      have := congrArg (Literal.subst θ) h
      rw [heqθ, hL₂_subst] at this
      exact hne' this
  let η : V → L.Term W := fun v => (θ v).subst γ
  have hunifAB : IsUnifierAtom η L₁.atom L₂.atom := by
    rw [isUnifierAtom_iff]
    have hA : L₁.atom.subst θ = L₁'.atom := by
      have := congrArg Literal.atom hL₁_subst
      simpa [Literal.subst_atom] using this
    have hB : L₂.atom.subst θ = L₂'.atom := by
      have := congrArg Literal.atom hL₂_subst
      simpa [Literal.subst_atom] using this
    calc
      L₁.atom.subst η = (L₁.atom.subst θ).subst γ := (Atom.subst_comp θ γ L₁.atom).symm
      _ = L₁'.atom.subst γ := by rw [hA]
      _ = L₂'.atom.subst γ := isUnifierAtom_iff.mp hγ
      _ = (L₂.atom.subst θ).subst γ := by rw [hB]
      _ = L₂.atom.subst η := Atom.subst_comp θ γ L₂.atom
  obtain ⟨ω, hω, hωη⟩ := unifyAtoms_complete hunifAB
  have hinf' : L₁.val ⊓ L₂.val < LinguisticTruthDomain.neutral := by
    rw [hL₁_val, hL₂_val]; exact hinf
  have hsup' : LinguisticTruthDomain.neutral < L₁.val ⊔ L₂.val := by
    rw [hL₁_val, hL₂_val]; exact hsup
  let R : ReliableClause L V τ :=
    ⟨Clause.subst ω (clauseUnion (clauseErase E₁ L₁) (clauseErase E₂ L₂)),
      combineReliability R₁.reliability R₂.reliability L₁.val L₂.val,
      neutral_lt_combineReliability R₁.neutral_lt R₂.neutral_lt hinf' hsup'⟩
  have hR_res : IsResolvent R R₁ R₂ :=
    ⟨V₁, V₂, F₁, F₂, hV₁, hV₂, hF₁, hF₂, hdisjE, L₁, L₂, hL₁_mem, hL₂_mem, hinf', hsup',
      ω, unifyAtoms_isMGU hω, rfl, rfl⟩
  have hR_inst : Clause.subst η R.clause =
      Clause.subst γ
        (clauseUnion (clauseErase (Clause.subst σ₁ R₁.clause) L₁')
          (clauseErase (Clause.subst σ₂ R₂.clause) L₂')) := by
    change Clause.subst η (Clause.subst ω (clauseUnion (clauseErase E₁ L₁) (clauseErase E₂ L₂))) = _
    rw [Clause.subst_comp]
    have hcomp : (fun v => (ω v).subst η) = η := funext hωη
    rw [hcomp]
    dsimp only [η]
    rw [← Clause.subst_comp, clause_subst_clauseUnion, herase₁, herase₂]
  refine ⟨R, η, hR_res, by simp [R, hL₁_val, hL₂_val], hR_inst, fun v => ?_⟩
  by_cases hv : v ∈ Clause.vars D₁
  · exact ⟨v, Or.inl (by simp [η, θ, hv])⟩
  · exact ⟨e.symm v, Or.inr (by simp [η, θ, hv])⟩

/-- **Lifting Lemma (`lemma:Lifting`, `main.tex:505-519`)** for reliable clauses:
if `C₁'` and `C₂'` are instances of `R₁.clause` and `R₂.clause` (over any variable type `W`) and
`C'` is a resolvent of `C₁'` and `C₂'`, then there exists a resolvent `R` of `R₁` and `R₂` such
that `C'` is an instance of `R.clause`. -/
theorem lifting_lemma_reliable [Infinite V] {R₁ R₂ : ReliableClause L V τ}
    {C₁' C₂' C' : Clause L W τ}
    (h1 : Clause.IsInstance C₁' R₁.clause) (h2 : Clause.IsInstance C₂' R₂.clause)
    (hres : IsClauseResolvent C' C₁' C₂') :
    ∃ R : ReliableClause L V τ, IsResolvent R R₁ R₂ ∧ Clause.IsInstance C' R.clause := by
  rcases Clause.isInstance_iff.mp h1 with ⟨σ₁, rfl⟩
  rcases Clause.isInstance_iff.mp h2 with ⟨σ₂, rfl⟩
  rcases hres with ⟨V₁', V₂', F₁', F₂', hV₁', hV₂', ⟨_, _, _, μ₁, _, rfl⟩,
    ⟨_, _, _, μ₂, _, rfl⟩, _, L₁', L₂', hL₁', hL₂', hinf, hsup, γ, hmgu, rfl⟩
  rcases Clause.isVariant_iff.mp hV₁' with ⟨e₁, rfl⟩
  rcases Clause.isVariant_iff.mp hV₂' with ⟨e₂, rfl⟩
  let σ₁' : V → L.Term W := fun v => ((σ₁ v).relabel e₁).subst μ₁
  let σ₂' : V → L.Term W := fun v => ((σ₂ v).relabel e₂).subst μ₂
  have hF₁' : Clause.subst μ₁ (Clause.relabel e₁ (Clause.subst σ₁ R₁.clause)) =
      Clause.subst σ₁' R₁.clause := by
    rw [Clause.relabel_eq_subst, Clause.subst_comp, Clause.subst_comp]
    congr 1; funext v
    dsimp only [σ₁']
    rw [term_relabel_eq_subst, term_subst_subst]
  have hF₂' : Clause.subst μ₂ (Clause.relabel e₂ (Clause.subst σ₂ R₂.clause)) =
      Clause.subst σ₂' R₂.clause := by
    rw [Clause.relabel_eq_subst, Clause.subst_comp, Clause.subst_comp]
    congr 1; funext v
    dsimp only [σ₂']
    rw [term_relabel_eq_subst, term_subst_subst]
  rw [hF₁'] at hL₁' ⊢
  rw [hF₂'] at hL₂' ⊢
  rcases lifting_core hL₁' hL₂' hinf hsup (isMGUAtom_iff.mp hmgu).1 with ⟨R, η, hR, _, hinst, _⟩
  exact ⟨R, hR, Clause.isInstance_iff.mpr ⟨η, hinst⟩⟩

/-- **Lifting Lemma (`lemma:Lifting`, `main.tex:505-519`)** on bare clauses:
if `C₁'` and `C₂'` are instances of `C₁` and `C₂` and `C'` is a resolvent of `C₁'` and `C₂'`, then
there is a resolvent `C` of `C₁` and `C₂` such that `C'` is an instance of `C`. -/
theorem lifting_lemma [Infinite V] {C₁ C₂ : Clause L V τ} {C₁' C₂' C' : Clause L W τ}
    (h1 : Clause.IsInstance C₁' C₁) (h2 : Clause.IsInstance C₂' C₂)
    (hres : IsClauseResolvent C' C₁' C₂') :
    ∃ C : Clause L V τ, IsClauseResolvent C C₁ C₂ ∧ Clause.IsInstance C' C := by
  rcases lifting_lemma_reliable (R₁ := ReliableClause.ofClause C₁)
    (R₂ := ReliableClause.ofClause C₂) h1 h2 hres with ⟨R, hR, hinst⟩
  exact ⟨R.clause, isClauseResolvent_of_isResolvent hR, hinst⟩

/-- Ground Herbrand lifting specialization: lifts a ground binary resolution step between Herbrand
instances `herbrandInstance σ₁ R₁.clause` and `herbrandInstance σ₂ R₂.clause` on identical atoms
`L₁'.atom = L₂'.atom` to a reliable resolvent `R` and a Herbrand substitution `ρ` such that
`herbrandInstance ρ R.clause` is the exact ground binary resolvent. -/
private theorem lifting_herbrand_ground [Infinite V] {S : ClauseSet L V τ}
    {R₁ R₂ : ReliableClause L V τ} {σ₁ σ₂ : V → HerbrandUniverse S}
    {L₁' L₂' : Literal L Unit τ}
    (hL₁' : L₁' ∈ herbrandInstance σ₁ R₁.clause) (hL₂' : L₂' ∈ herbrandInstance σ₂ R₂.clause)
    (hatom : L₁'.atom = L₂'.atom)
    (hinf : L₁'.val ⊓ L₂'.val < LinguisticTruthDomain.neutral)
    (hsup : LinguisticTruthDomain.neutral < L₁'.val ⊔ L₂'.val) :
    ∃ (R : ReliableClause L V τ) (ρ : V → HerbrandUniverse S),
      IsResolvent R R₁ R₂ ∧
      herbrandInstance ρ R.clause =
        clauseUnion (clauseErase (herbrandInstance σ₁ R₁.clause) L₁')
          (clauseErase (herbrandInstance σ₂ R₂.clause) L₂') := by
  rw [herbrandInstance_eq_subst] at hL₁' hL₂' ⊢
  have hγ : IsUnifierAtom (Language.Term.var (L := L) (α := Unit)) L₁'.atom L₂'.atom := by
    rw [isUnifierAtom_iff, Atom.subst_id, Atom.subst_id]
    exact hatom
  rcases lifting_core hL₁' hL₂' hinf hsup hγ with ⟨R, η, hR, _, hinst, hη⟩
  rw [Clause.subst_id] at hinst
  have hη_herbrand : ∀ v : V, ∃ h : HerbrandUniverse S, h.toTerm = η v := by
    intro v
    rcases hη v with ⟨u, hu | hu⟩
    · exact ⟨σ₁ u, by rw [hu, term_subst_var]⟩
    · exact ⟨σ₂ u, by rw [hu, term_subst_var]⟩
  let ρ : V → HerbrandUniverse S := fun v => (hη_herbrand v).choose
  have hρ_eq : (fun v => (ρ v).toTerm) = η := funext fun v => (hη_herbrand v).choose_spec
  refine ⟨R, ρ, hR, ?_⟩
  rw [herbrandInstance_eq_subst, hρ_eq, hinst, herbrandInstance_eq_subst]

end Lifting

/-! ### Completeness of Linguistic Resolution (`theo:completeness`, `main.tex:522-543`) -/

section Completeness

variable {L : Language.{u, v}} {V : Type w} {τ : Type t} [LinguisticTruthDomain τ]

/-- Decidability-free clause filter helper for ground elimination. -/
private noncomputable def clauseFilter (p : Literal L Unit τ → Prop)
    (C' : Clause L Unit τ) : Clause L Unit τ := by
  classical
  exact C'.filter p

omit [LinguisticTruthDomain τ] in
private theorem mem_clauseFilter_iff {p : Literal L Unit τ → Prop} {C' : Clause L Unit τ}
    {lit : Literal L Unit τ} :
    lit ∈ clauseFilter p C' ↔ lit ∈ C' ∧ p lit := by
  classical
  unfold clauseFilter
  exact Finset.mem_filter

/-- Single-literal falsification at node `N` of semantic tree `T`. -/
private def FalsifiesLitAt {S : ClauseSet L V τ} (T : SemanticTree S) (N : List Bool)
    (lit : Literal L Unit τ) : Prop :=
  ∃ (i : ℕ) (hiN : i < N.length) (hiT : (i : ENat) < T.depth),
    (T.atomAt i hiT).toAtom = lit.atom ∧
    ((N[i]'hiN = false ∧ LinguisticTruthDomain.neutral < lit.val) ∨
      (N[i]'hiN = true ∧ lit.val < LinguisticTruthDomain.neutral))

private theorem falsifiesAt_iff_forall_falsifiesLitAt {S : ClauseSet L V τ} (T : SemanticTree S)
    (N : List Bool) (C' : Clause L Unit τ) :
    T.FalsifiesAt N C' ↔ ∀ lit ∈ C', FalsifiesLitAt T N lit :=
  T.falsifiesAt_iff

private theorem classify_lit_child_false {S : ClauseSet L V τ} (T : SemanticTree S)
    {N : List Bool} {hN : ((N.length + 1 : ℕ) : ENat) ≤ T.depth}
    {C' : Clause L Unit τ} (hf : T.FalsifiesAt (N ++ [false]) C') {lit : Literal L Unit τ}
    (hlit : lit ∈ C') :
    (lit.atom = (T.atomAt N.length
        (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom ∧
      LinguisticTruthDomain.neutral < lit.val) ∨
    FalsifiesLitAt T N lit := by
  rcases T.falsifiesAt_iff.mp hf lit hlit with ⟨i, hiN, hiT, hatom, hval⟩
  have hi_le : i ≤ N.length := by
    simp only [List.length_append, List.length_singleton] at hiN
    exact Nat.lt_succ_iff.mp hiN
  rcases Nat.lt_or_eq_of_le hi_le with hilt | rfl
  · right
    refine ⟨i, hilt, hiT, hatom, ?_⟩
    simpa [List.getElem_append_left hilt] using hval
  · left
    have hget : (N ++ [false])[N.length]'hiN = false := by simp
    rw [hget] at hval
    rcases hval with ⟨_, hgt⟩ | ⟨hf0, _⟩
    · exact ⟨hatom.symm, hgt⟩
    · cases hf0

private theorem classify_lit_child_true {S : ClauseSet L V τ} (T : SemanticTree S)
    {N : List Bool} {hN : ((N.length + 1 : ℕ) : ENat) ≤ T.depth}
    {C' : Clause L Unit τ} (hf : T.FalsifiesAt (N ++ [true]) C') {lit : Literal L Unit τ}
    (hlit : lit ∈ C') :
    (lit.atom = (T.atomAt N.length
        (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom ∧
      lit.val < LinguisticTruthDomain.neutral) ∨
    FalsifiesLitAt T N lit := by
  rcases T.falsifiesAt_iff.mp hf lit hlit with ⟨i, hiN, hiT, hatom, hval⟩
  have hi_le : i ≤ N.length := by
    simp only [List.length_append, List.length_singleton] at hiN
    exact Nat.lt_succ_iff.mp hiN
  rcases Nat.lt_or_eq_of_le hi_le with hilt | rfl
  · right
    refine ⟨i, hilt, hiT, hatom, ?_⟩
    simpa [List.getElem_append_left hilt] using hval
  · left
    have hget : (N ++ [true])[N.length]'hiN = true := by simp
    rw [hget] at hval
    rcases hval with ⟨ht0, _⟩ | ⟨_, hlt⟩
    · cases ht0
    · exact ⟨hatom.symm, hlt⟩

private theorem not_falsifiesLitAt_of_atom_eq_next {S : ClauseSet L V τ} (T : SemanticTree S)
    {N : List Bool} {hN : ((N.length + 1 : ℕ) : ENat) ≤ T.depth}
    {lit : Literal L Unit τ}
    (hatom : lit.atom = (T.atomAt N.length
        (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom) :
    ¬ FalsifiesLitAt T N lit := by
  rintro ⟨i, hiN, hiT, hi_atom, _⟩
  have hEqAtom : T.atomAt i hiT =
      T.atomAt N.length
        (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN) :=
    HerbrandAtom.toAtom_injective (hi_atom.trans hatom)
  have hi_eq : i = N.length := T.atomAt_injective hiT _ hEqAtom
  omega

/-- Inner multi-literal elimination: given a derivable clause whose ground instance `D₁'` has only
positive literals on `A₀`, negative literals from `C₂' \ {L₂'}`, and `N`-falsified literals,
repeatedly resolve against `(R₂, C₂')` on `L₂'` to eliminate every positive literal on `A₀`. -/
private theorem eliminate_pos_lits [Infinite V] {S : ClauseSet L V τ}
    {S₀ : Set (ReliableClause L V τ)} (T : SemanticTree S)
    {N : List Bool} {hN : ((N.length + 1 : ℕ) : ENat) ≤ T.depth}
    {R₂ : ReliableClause L V τ} (hR₂ : DerivableFrom S₀ R₂)
    {σ₂ : V → HerbrandUniverse S}
    (hC₂_good : ∀ lit ∈ herbrandInstance σ₂ R₂.clause,
      (lit.atom = (T.atomAt N.length
          (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom ∧
        lit.val < LinguisticTruthDomain.neutral) ∨
      FalsifiesLitAt T N lit)
    {L₂' : Literal L Unit τ} (hL₂'_mem : L₂' ∈ herbrandInstance σ₂ R₂.clause)
    (hL₂'_atom : L₂'.atom = (T.atomAt N.length
        (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom)
    (hL₂'_val : L₂'.val < LinguisticTruthDomain.neutral) :
    ∀ (k : ℕ) (R_D : ReliableClause L V τ) (ρ_D : V → HerbrandUniverse S),
      DerivableFrom S₀ R_D →
      (clauseFilter (fun lit => lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val)
        (herbrandInstance ρ_D R_D.clause)).card = k →
      (∀ lit ∈ herbrandInstance ρ_D R_D.clause,
        (lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val) ∨
        (lit ∈ clauseErase (herbrandInstance σ₂ R₂.clause) L₂' ∧
          lit.atom = L₂'.atom ∧ lit.val < LinguisticTruthDomain.neutral) ∨
        FalsifiesLitAt T N lit) →
      ∃ (R_res : ReliableClause L V τ) (ρ_res : V → HerbrandUniverse S),
        DerivableFrom S₀ R_res ∧
        (∀ lit ∈ herbrandInstance ρ_res R_res.clause,
          (lit ∈ clauseErase (herbrandInstance σ₂ R₂.clause) L₂' ∧
            lit.atom = L₂'.atom ∧ lit.val < LinguisticTruthDomain.neutral) ∨
          FalsifiesLitAt T N lit) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R_D ρ_D hRD hk hgood
    let P₁ := clauseFilter
      (fun lit => lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val)
      (herbrandInstance ρ_D R_D.clause)
    by_cases hPne : P₁.Nonempty
    · obtain ⟨L₁', hL₁'_P⟩ := hPne
      rcases mem_clauseFilter_iff.mp hL₁'_P with ⟨hL₁'_mem, hL₁'_atom, hL₁'_val⟩
      have hinf : L₁'.val ⊓ L₂'.val < LinguisticTruthDomain.neutral :=
        lt_of_le_of_lt inf_le_right hL₂'_val
      have hsup : LinguisticTruthDomain.neutral < L₁'.val ⊔ L₂'.val :=
        lt_of_lt_of_le hL₁'_val le_sup_left
      rcases lifting_herbrand_ground hL₁'_mem hL₂'_mem hL₁'_atom hinf hsup with
        ⟨R_next, ρ_next, hres_next, hinst_next⟩
      have hR_next : DerivableFrom S₀ R_next := DerivableFrom.resolve hRD hR₂ hres_next
      have hgood_next : ∀ lit ∈ herbrandInstance ρ_next R_next.clause,
          (lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val) ∨
          (lit ∈ clauseErase (herbrandInstance σ₂ R₂.clause) L₂' ∧
            lit.atom = L₂'.atom ∧ lit.val < LinguisticTruthDomain.neutral) ∨
          FalsifiesLitAt T N lit := by
        intro lit hlit
        rw [hinst_next, mem_clauseUnion_iff] at hlit
        rcases hlit with h1 | h2
        · exact hgood lit (mem_clauseErase_iff.mp h1).2
        · rcases hC₂_good lit (mem_clauseErase_iff.mp h2).2 with ⟨ha, hv⟩ | hfal
          · exact Or.inr (Or.inl ⟨h2, ha.trans hL₂'_atom.symm, hv⟩)
          · exact Or.inr (Or.inr hfal)
      let P₁' := clauseFilter
        (fun lit => lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val)
        (herbrandInstance ρ_next R_next.clause)
      have hPsub : P₁' ⊆ P₁.erase L₁' := by
        intro lit hlit
        rcases mem_clauseFilter_iff.mp hlit with ⟨hlit_mem, hlit_atom, hlit_val⟩
        rw [hinst_next, mem_clauseUnion_iff] at hlit_mem
        rcases hlit_mem with h1 | h2
        · rcases mem_clauseErase_iff.mp h1 with ⟨hne, hm⟩
          exact Finset.mem_erase.mpr
            ⟨hne, mem_clauseFilter_iff.mpr ⟨hm, hlit_atom, hlit_val⟩⟩
        · exfalso
          rcases hC₂_good lit (mem_clauseErase_iff.mp h2).2 with ⟨_, hv⟩ | hfal
          · exact not_lt_of_gt hlit_val hv
          · exact not_falsifiesLitAt_of_atom_eq_next T (hN := hN) (hlit_atom.trans hL₂'_atom) hfal
      have hcard_lt : P₁'.card < k := by
        have h1 : P₁'.card ≤ (P₁.erase L₁').card := Finset.card_le_card hPsub
        have h2 : (P₁.erase L₁').card < P₁.card := Finset.card_erase_lt_of_mem hL₁'_P
        have h3 : P₁.card = k := hk
        omega
      exact ih P₁'.card hcard_lt R_next ρ_next hR_next rfl hgood_next
    · refine ⟨R_D, ρ_D, hRD, fun lit hlit => ?_⟩
      rcases hgood lit hlit with ⟨ha, hv⟩ | hrest
      · exfalso
        exact hPne ⟨lit, mem_clauseFilter_iff.mpr ⟨hlit, ha, hv⟩⟩
      · exact hrest

/-- Outer multi-literal elimination at an inference node `N`: given derivable clauses `(R₁, σ₁)`
falsified at `N ++ [false]` and `(R₂, σ₂)` falsified at `N ++ [true]`, derives a reliable clause
`R_res` with a Herbrand ground instance falsified at `N`. -/
private theorem eliminate_at_inferenceNode [Infinite V] {S : ClauseSet L V τ}
    {S₀ : Set (ReliableClause L V τ)} (T : SemanticTree S)
    {N : List Bool} {hN : ((N.length + 1 : ℕ) : ENat) ≤ T.depth}
    {R₁ R₂ : ReliableClause L V τ} (hR₁ : DerivableFrom S₀ R₁) (hR₂ : DerivableFrom S₀ R₂)
    {σ₁ σ₂ : V → HerbrandUniverse S}
    (hf₁ : T.FalsifiesAt (N ++ [false]) (herbrandInstance σ₁ R₁.clause))
    (hf₂ : T.FalsifiesAt (N ++ [true]) (herbrandInstance σ₂ R₂.clause)) :
    ∃ (R_res : ReliableClause L V τ) (ρ_res : V → HerbrandUniverse S),
      DerivableFrom S₀ R_res ∧ T.FalsifiesAt N (herbrandInstance ρ_res R_res.clause) := by
  classical
  let A₀ : Atom L Unit := (T.atomAt N.length
    (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N.length)) hN)).toAtom
  have hC₁_good : ∀ lit ∈ herbrandInstance σ₁ R₁.clause,
      (lit.atom = A₀ ∧ LinguisticTruthDomain.neutral < lit.val) ∨ FalsifiesLitAt T N lit :=
    fun lit hlit => classify_lit_child_false T (hN := hN) hf₁ hlit
  have hC₂_good : ∀ lit ∈ herbrandInstance σ₂ R₂.clause,
      (lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral) ∨ FalsifiesLitAt T N lit :=
    fun lit hlit => classify_lit_child_true T (hN := hN) hf₂ hlit
  have houter : ∀ (m : ℕ) (R_cur : ReliableClause L V τ) (ρ_cur : V → HerbrandUniverse S),
      DerivableFrom S₀ R_cur →
      (clauseFilter (fun lit => lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral)
        (herbrandInstance ρ_cur R_cur.clause)).card = m →
      (∀ lit ∈ herbrandInstance ρ_cur R_cur.clause,
        (lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral) ∨ FalsifiesLitAt T N lit) →
      ∃ (R_res : ReliableClause L V τ) (ρ_res : V → HerbrandUniverse S),
        DerivableFrom S₀ R_res ∧ T.FalsifiesAt N (herbrandInstance ρ_res R_res.clause) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro R_cur ρ_cur hRcur hm hcur_good
      let P₂ := clauseFilter
        (fun lit => lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral)
        (herbrandInstance ρ_cur R_cur.clause)
      by_cases hPne : P₂.Nonempty
      · obtain ⟨L₂', hL₂'_P⟩ := hPne
        rcases mem_clauseFilter_iff.mp hL₂'_P with ⟨hL₂'_mem, hL₂'_atom, hL₂'_val⟩
        have hC₁_for_L₂ : ∀ lit ∈ herbrandInstance σ₁ R₁.clause,
            (lit.atom = L₂'.atom ∧ LinguisticTruthDomain.neutral < lit.val) ∨
            (lit ∈ clauseErase (herbrandInstance ρ_cur R_cur.clause) L₂' ∧
              lit.atom = L₂'.atom ∧ lit.val < LinguisticTruthDomain.neutral) ∨
            FalsifiesLitAt T N lit := by
          intro lit hlit
          rcases hC₁_good lit hlit with ⟨ha, hv⟩ | hfal
          · exact Or.inl ⟨ha.trans hL₂'_atom.symm, hv⟩
          · exact Or.inr (Or.inr hfal)
        rcases eliminate_pos_lits T (hN := hN) hRcur hcur_good hL₂'_mem hL₂'_atom hL₂'_val
            _ R₁ σ₁ hR₁ rfl hC₁_for_L₂ with ⟨R_next, ρ_next, hR_next, hnext_spec⟩
        have hnext_good : ∀ lit ∈ herbrandInstance ρ_next R_next.clause,
            (lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral) ∨ FalsifiesLitAt T N lit := by
          intro lit hlit
          rcases hnext_spec lit hlit with ⟨_, ha, hv⟩ | hfal
          · exact Or.inl ⟨ha.trans hL₂'_atom, hv⟩
          · exact Or.inr hfal
        let P₂' := clauseFilter
          (fun lit => lit.atom = A₀ ∧ lit.val < LinguisticTruthDomain.neutral)
          (herbrandInstance ρ_next R_next.clause)
        have hPsub : P₂' ⊆ P₂.erase L₂' := by
          intro lit hlit
          rcases mem_clauseFilter_iff.mp hlit with ⟨hlit_mem, hlit_atom, hlit_val⟩
          rcases hnext_spec lit hlit_mem with ⟨her, _, _⟩ | hfal
          · rcases mem_clauseErase_iff.mp her with ⟨hne, hmem⟩
            exact Finset.mem_erase.mpr
              ⟨hne, mem_clauseFilter_iff.mpr ⟨hmem, hlit_atom, hlit_val⟩⟩
          · exact False.elim (not_falsifiesLitAt_of_atom_eq_next T (hN := hN) hlit_atom hfal)
        have hcard_lt : P₂'.card < m := by
          have h1 : P₂'.card ≤ (P₂.erase L₂').card := Finset.card_le_card hPsub
          have h2 : (P₂.erase L₂').card < P₂.card := Finset.card_erase_lt_of_mem hL₂'_P
          have h3 : P₂.card = m := hm
          omega
        exact ih P₂'.card hcard_lt R_next ρ_next hR_next rfl hnext_good
      · refine ⟨R_cur, ρ_cur, hRcur, (falsifiesAt_iff_forall_falsifiesLitAt T N _).mpr ?_⟩
        intro lit hlit
        rcases hcur_good lit hlit with ⟨ha, hv⟩ | hfal
        · exact False.elim (hPne ⟨lit, mem_clauseFilter_iff.mpr ⟨hlit, ha, hv⟩⟩)
        · exact hfal
  exact houter _ R₂ σ₂ hR₂ rfl hC₂_good

/-- Completeness direction (`theo:completeness`, `⇒`, `main.tex:527-539`):
if `S` is unsatisfiable over non-neutral interpretations (with `[Infinite V]` and
`[Countable (HerbrandAtom S)]`), then there exists a derivable reliable clause `(□, α)` with
`W < α`. -/
theorem derivable_empty_of_unsatisfiable [Infinite V] (S : ClauseSet L V τ)
    [Countable (HerbrandAtom S)] (hunsat : UnsatisfiableClauseSetNonNeutral S) :
    ∃ R : ReliableClause L V τ,
      DerivableFrom (ReliableClause.ofClause '' S) R ∧ R.clause = emptyClause := by
  classical
  let S₀ : Set (ReliableClause L V τ) := ReliableClause.ofClause '' S
  obtain ⟨T⟩ := exists_semanticTree S
  have hfin₀ : T.IsFiniteClosedTree S :=
    (unsatisfiable_iff_every_semanticTree_has_finiteClosedTree S).mp hunsat T
  have hmain : ∀ (k : ℕ) (S' : ClauseSet L V τ) (hfin : T.IsFiniteClosedTree S'),
      (T.isFiniteClosedTree_iff.mp hfin).2.toFinset.card = k →
      (∀ C ∈ S', ∃ R : ReliableClause L V τ, DerivableFrom S₀ R ∧ R.clause = C) →
      ∃ R : ReliableClause L V τ, DerivableFrom S₀ R ∧ R.clause = emptyClause := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S' hfin hk hder_S'
      by_cases hroot : T.IsFailureNode S' []
      · have hemp : emptyClause ∈ S' := T.isFailureNode_root_iff_emptyClause_mem.mp hroot
        exact hder_S' emptyClause hemp
      · obtain ⟨N, hN_ct, hinf⟩ := T.exists_inferenceNode_of_finiteClosedTree hfin hroot
        rcases T.isInferenceNode_iff.mp hinf with ⟨hNdepth, _, hfal₁, hfal₂⟩
        rcases T.isFailedNode_iff.mp (T.isFailureNode_iff.mp hfal₁).1 with ⟨_, C₁, hC₁, σ₁, hf₁⟩
        rcases T.isFailedNode_iff.mp (T.isFailureNode_iff.mp hfal₂).1 with ⟨_, C₂, hC₂, σ₂, hf₂⟩
        rcases hder_S' C₁ hC₁ with ⟨R₁, hR₁, rfl⟩
        rcases hder_S' C₂ hC₂ with ⟨R₂, hR₂, rfl⟩
        rcases eliminate_at_inferenceNode T (hN := hNdepth) hR₁ hR₂ hf₁ hf₂ with
          ⟨R_res, ρ_res, hR_res, hf_res⟩
        rcases T.closedTreeNodes_prune_strict hfin hN_ct hinf hf_res with ⟨hfin', hstrict⟩
        have hfin_set := (T.isFiniteClosedTree_iff.mp hfin).2
        have hfin'_set := (T.isFiniteClosedTree_iff.mp hfin').2
        have hssub : hfin'_set.toFinset ⊂ hfin_set.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => hfin_set.mem_toFinset.mpr (hstrict.1 (hfin'_set.mem_toFinset.mp hx)),
            fun heq => hstrict.2 ?_⟩
          intro x hx
          exact hfin'_set.mem_toFinset.mp (heq ▸ hfin_set.mem_toFinset.mpr hx)
        have hcard_lt : hfin'_set.toFinset.card < k := hk ▸ Finset.card_lt_card hssub
        have hder_next : ∀ C ∈ insert R_res.clause S',
            ∃ R : ReliableClause L V τ, DerivableFrom S₀ R ∧ R.clause = C := by
          intro C hC
          rcases Set.mem_insert_iff.mp hC with rfl | hCS'
          · exact ⟨R_res, hR_res, rfl⟩
          · exact hder_S' C hCS'
        exact ih hfin'_set.toFinset.card hcard_lt (insert R_res.clause S') hfin' rfl hder_next
  exact hmain (T.isFiniteClosedTree_iff.mp hfin₀).2.toFinset.card S hfin₀ rfl
    fun C hC => ⟨ReliableClause.ofClause C, DerivableFrom.mem ⟨C, hC, rfl⟩, rfl⟩

/-- **Theorem (`theo:completeness`, `main.tex:522-543`) — Soundness and Completeness of Linguistic
Resolution**:
for a clause set `S` over an infinite variable set `V` with countable Herbrand base `A(S)` (in
particular, any countable clause set or countable language), `S` is unsatisfiable over non-neutral
interpretations iff there exists a finite resolution derivation from `S` (with initial reliability
`⊤`) containing `(□, α)` for some reliability `α > W`. -/
theorem resolution_sound_and_complete [Infinite V] (S : ClauseSet L V τ)
    [Countable (HerbrandAtom S)] :
    UnsatisfiableClauseSetNonNeutral S ↔
      ∃ (n : ℕ) (seq : Fin (n + 1) → Set (ReliableClause L V τ)) (R : ReliableClause L V τ),
        IsFiniteResolutionDerivation (ReliableClause.ofClause '' S) n seq ∧
        R ∈ seq (Fin.last n) ∧
        R.clause = emptyClause := by
  constructor
  · intro hunsat
    rcases derivable_empty_of_unsatisfiable S hunsat with ⟨R, hder, hemp⟩
    rcases derivableFrom_iff_exists_finiteResolutionDerivation.mp hder with ⟨n, seq, hfin, hmem⟩
    exact ⟨n, seq, R, hfin, hmem, hemp⟩
  · rintro ⟨n, seq, R, hfin, hmem, hemp⟩
    have hder := derivableFrom_iff_exists_finiteResolutionDerivation.mpr ⟨n, seq, hfin, hmem⟩
    exact unsatisfiable_of_derivable_empty hder hemp

/-- **Resolution-Tree Soundness and Completeness (`theo:completeness`, `main.tex:522-548`)**:
`S` is unsatisfiable over non-neutral interpretations iff there exists a resolution refutation tree
from `S` deriving `(□, α)` with reliability `α > W`. -/
theorem resolution_tree_sound_and_complete [Infinite V] (S : ClauseSet L V τ)
    [Countable (HerbrandAtom S)] :
    UnsatisfiableClauseSetNonNeutral S ↔
      ∃ R : ReliableClause L V τ,
        R.clause = emptyClause ∧ Nonempty (ResolutionTree (ReliableClause.ofClause '' S) R) := by
  constructor
  · intro hunsat
    rcases derivable_empty_of_unsatisfiable S hunsat with ⟨R, hder, hemp⟩
    exact ⟨R, hemp, derivableFrom_iff_nonempty_resolutionTree.mp hder⟩
  · rintro ⟨R, hemp, htree⟩
    exact unsatisfiable_of_derivable_empty
      (derivableFrom_iff_nonempty_resolutionTree.mpr htree) hemp

end Completeness

end Papers.arxiv_1403_6237
