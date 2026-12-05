module

public import Papers.arxiv_1410_5034.ImplicativeOCA

/-!
# Higher-Order Realizability in Krivine Ordered Combinatory Algebras (`arXiv:1410.5034v1`)

Formalization of Section 6 (Internal realizability in Krivine ordered combinatory algebras) of
Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and Alexandre Miquel,
*Ordered combinatory algebras and realizability* (`main.tex`,
`arXiv:1410.5034v1`).

## Main declarations

- **Language and substitution**: `LOmegaKind`, `LOmegaExpr`, `LOmegaFormula`, `botFormula`,
  `LOmegaExpr.HasFreeVar`, `LOmegaExpr.IsClosed`, `LOmegaExpr.freeVars`, `LOmegaExpr.renameVar`,
  `LOmegaExpr.subst`.
- **Semantics**: `LOmegaKind.denote`, `LOmegaModel`, `LOmegaAssign`, `LOmegaAssign.update`,
  `LOmegaExpr.eval`, `LOmegaExpr.eval_congr_free`, `LOmegaExpr.eval_subst`, `botFormula_eval`,
  `LOmegaExpr.evalClosed`.
- **Typing and adequacy**: `LOmegaContext`, `LOmegaSequent`, `SatisfiesSequent`,
  `satisfiesSequent_iff_tuple`, `LOmegaDeriv`, `rule_ax_adequate`, `rule_impIntro_adequate`,
  `rule_impElim_adequate`, `rule_allIntro_adequate`, `rule_allElim_adequate`,
  `LOmegaDeriv.satisfiesSequent`, `LOmegaDeriv.closed_mem_theory`,
  `LOmegaDeriv.mem_theory_of_ctx_mem_theory`.
- **Leibniz equality and theory**: `leibnizEq`, `RealizesFormula`, `LOmegaModel.theory`,
  `eAppIComb`, `leibnizEq_realized`, `universal_eq_mem_theory`, `peirceFormula`,
  `peirceFormula_mem_theory`.
- **Higher-order Peano arithmetic $(\mathrm{PA})^\omega$**: `PABaseKind`, `PAConst`,
  `standardPAModel`, `paSuccNeZero`, `paSuccNeZero_eval`, `eAppSComb`, `paSuccNeZero_mem_theory`,
  `paSuccInj`, `paSuccInj_mem_theory`, `paNatPred`, `paNatSelfFormula_mem_theory`,
  `paRelativizedInduction`, `paRelativizedInduction_mem_theory`, `botFormula_not_mem_theory_bool`,
  `exists_nonstandard_pa_model_not_succ_ne_zero`.

## Source correspondence

Corresponds to Section 6 (lines 2113–2409) of `main.tex`
(`arXiv:1410.5034v1`): Definition 6.1, Definition 6.2, Definition 6.3, Theorem 6.4,
Definitions 6.5–6.6, Lemma 6.7, Proposition 6.8, Definition 6.9, and Remark 6.10.

## Formalization notes

Standard tacit conventions from Section 6 are made explicit in the formalization: fresh binder
names `x ∉ Γ.map Prod.fst` in $(\to_i)$, the standard natural-number interpretation
`standardPAModel` of `0^I` and `succ^{I → I}`, and the balanced parenthesization of the Dedekind
predicate $\mathbb{N}(z^I)$ in `paNatPred`.
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u v w

section LanguageAndSubstitution

/-- Kinds of `L^ω` over base kind constants `B`: truth-value kind `prop` (`o`), base kinds
`base c`, and function kinds `arr σ τ` (`σ → τ`). -/
inductive LOmegaKind (B : Type u) : Type u where
  /-- Distinguished truth-value kind `o`. -/ | prop : LOmegaKind B
  /-- Base kind constant `c : B`. -/ | base : B → LOmegaKind B
  /-- Function kind `σ → τ`. -/ | arr : LOmegaKind B → LOmegaKind B → LOmegaKind B
  deriving DecidableEq

/-- Intrinsically kind-indexed expressions of `L^ω`. -/
inductive LOmegaExpr {B : Type u} (Const : LOmegaKind B → Type v) :
    LOmegaKind B → Type (max u v) where
  /-- Kinded variable `x^σ`. -/
  | var : ℕ → (σ : LOmegaKind B) → LOmegaExpr Const σ
  /-- Kinded expression constant `a^σ`. -/
  | const {σ : LOmegaKind B} : Const σ → LOmegaExpr Const σ
  /-- Lambda abstraction `(λ x^σ. M^τ)^{σ → τ}`. -/
  | lam : ℕ → (σ : LOmegaKind B) → {τ : LOmegaKind B} →
      LOmegaExpr Const τ → LOmegaExpr Const (.arr σ τ)
  /-- Application `(N^{σ → τ} M^σ)^τ`. -/
  | app {σ τ : LOmegaKind B} :
      LOmegaExpr Const (.arr σ τ) → LOmegaExpr Const σ → LOmegaExpr Const τ
  /-- Implication `(A^o ⇒ B^o)^o`. -/
  | imp : LOmegaExpr Const .prop → LOmegaExpr Const .prop → LOmegaExpr Const .prop
  /-- Universal quantification `(∀ x^τ. A^o)^o`. -/
  | all : ℕ → (τ : LOmegaKind B) → LOmegaExpr Const .prop → LOmegaExpr Const .prop

/-- Formulæ of `L^ω` (expressions of truth-value kind `o`). -/
abbrev LOmegaFormula {B : Type u} (Const : LOmegaKind B → Type v) : Type (max u v) :=
  LOmegaExpr Const .prop

/-- Second-order falsity formula `⊥ := ∀ z^o. z^o`. -/
def botFormula {B : Type u} (Const : LOmegaKind B → Type v) : LOmegaFormula Const :=
  .all 0 .prop (.var 0 .prop)

namespace LOmegaExpr

variable {B : Type u} {Const : LOmegaKind B → Type v}

/-- Structural expression size invariant under variable renaming. -/
def exprSize : ∀ {σ : LOmegaKind B}, LOmegaExpr Const σ → ℕ
  | _, .var _ _ | _, .const _ => 1
  | _, .lam _ _ b | _, .all _ _ b => b.exprSize + 1
  | _, .app n p => n.exprSize + p.exprSize + 1
  | _, .imp f g => f.exprSize + g.exprSize + 1

/-- Predicate holding when the kinded variable `(x, σ)` occurs free in an expression. -/
def HasFreeVar (x : ℕ) (σ : LOmegaKind B) : ∀ {τ : LOmegaKind B}, LOmegaExpr Const τ → Prop
  | _, .var y τ => y = x ∧ τ = σ | _, .const _ => False
  | _, .lam y τ b | _, .all y τ b => ¬ (y = x ∧ τ = σ) ∧ b.HasFreeVar x σ
  | _, .app n p => n.HasFreeVar x σ ∨ p.HasFreeVar x σ
  | _, .imp f g => f.HasFreeVar x σ ∨ g.HasFreeVar x σ

/-- Free-variable characterization of `var`. -/
@[simp, grind =] lemma hasFreeVar_var_iff (x y : ℕ) (σ τ : LOmegaKind B) :
    (var y τ : LOmegaExpr Const τ).HasFreeVar x σ ↔ y = x ∧ τ = σ := Iff.rfl
/-- Free-variable characterization of `const`. -/
@[simp, grind =] lemma hasFreeVar_const {τ : LOmegaKind B} (x : ℕ) (σ : LOmegaKind B)
    (c : Const τ) : (const c : LOmegaExpr Const τ).HasFreeVar x σ ↔ False := Iff.rfl
/-- Free-variable characterization of `lam`. -/
@[simp, grind =] lemma hasFreeVar_lam_iff {τ : LOmegaKind B} (x y : ℕ) (σ ρ : LOmegaKind B)
    (b : LOmegaExpr Const τ) : (lam y ρ b).HasFreeVar x σ ↔ ¬ (y = x ∧ ρ = σ) ∧ b.HasFreeVar x σ :=
  Iff.rfl
/-- Free-variable characterization of `app`. -/
@[simp, grind =] lemma hasFreeVar_app_iff {ρ τ : LOmegaKind B} (x : ℕ) (σ : LOmegaKind B)
    (n : LOmegaExpr Const (.arr ρ τ)) (p : LOmegaExpr Const ρ) :
    (app n p).HasFreeVar x σ ↔ n.HasFreeVar x σ ∨ p.HasFreeVar x σ := Iff.rfl
/-- Free-variable characterization of `imp`. -/
@[simp, grind =] lemma hasFreeVar_imp_iff (x : ℕ) (σ : LOmegaKind B)
    (f g : LOmegaFormula Const) : (imp f g).HasFreeVar x σ ↔ f.HasFreeVar x σ ∨ g.HasFreeVar x σ :=
  Iff.rfl
/-- Free-variable characterization of `all`. -/
@[simp, grind =] lemma hasFreeVar_all_iff (x y : ℕ) (σ ρ : LOmegaKind B)
    (f : LOmegaFormula Const) : (all y ρ f).HasFreeVar x σ ↔ ¬ (y = x ∧ ρ = σ) ∧ f.HasFreeVar x σ :=
  Iff.rfl

/-- An expression is closed when no kinded variable occurs free in it. -/
def IsClosed {σ : LOmegaKind B} (e : LOmegaExpr Const σ) : Prop := ∀ x τ, ¬ e.HasFreeVar x τ
/-- Definitional expansion of `LOmegaExpr.IsClosed`. -/
lemma isClosed_def {σ : LOmegaKind B} (e : LOmegaExpr Const σ) :
    e.IsClosed = (∀ x τ, ¬ e.HasFreeVar x τ) := rfl
/-- Equivalence characterizing `IsClosed`. -/
@[simp, grind =] lemma isClosed_iff {σ : LOmegaKind B} (e : LOmegaExpr Const σ) :
    e.IsClosed ↔ ∀ x τ, ¬ e.HasFreeVar x τ := Iff.rfl

/-- Finite set of free kinded variables `(x, σ)` in an expression. -/
def freeVars [DecidableEq B] : ∀ {σ : LOmegaKind B}, LOmegaExpr Const σ → Finset (ℕ × LOmegaKind B)
  | _, .var x σ => {(x, σ)} | _, .const _ => ∅
  | _, .lam y σ body | _, .all y σ body => body.freeVars.erase (y, σ)
  | _, .app n p => n.freeVars ∪ p.freeVars | _, .imp f g => f.freeVars ∪ g.freeVars

/-- Free variables of `var`. -/
@[simp, grind =] lemma freeVars_var [DecidableEq B] (x : ℕ) (σ : LOmegaKind B) :
    (var x σ : LOmegaExpr Const σ).freeVars = {(x, σ)} := rfl
/-- Free variables of `const`. -/
@[simp, grind =] lemma freeVars_const [DecidableEq B] {σ : LOmegaKind B} (c : Const σ) :
    (const c : LOmegaExpr Const σ).freeVars = ∅ := rfl
/-- Free variables of `lam`. -/
@[simp, grind =] lemma freeVars_lam [DecidableEq B] {τ : LOmegaKind B} (y : ℕ) (σ : LOmegaKind B)
    (body : LOmegaExpr Const τ) : (lam y σ body).freeVars = body.freeVars.erase (y, σ) := rfl
/-- Free variables of `app`. -/
@[simp, grind =] lemma freeVars_app [DecidableEq B] {σ τ : LOmegaKind B}
    (n : LOmegaExpr Const (.arr σ τ)) (p : LOmegaExpr Const σ) :
    (app n p).freeVars = n.freeVars ∪ p.freeVars := rfl
/-- Free variables of `imp`. -/
@[simp, grind =] lemma freeVars_imp [DecidableEq B] (f g : LOmegaFormula Const) :
    (imp f g).freeVars = f.freeVars ∪ g.freeVars := rfl
/-- Free variables of `all`. -/
@[simp, grind =] lemma freeVars_all [DecidableEq B] (y : ℕ) (τ : LOmegaKind B)
    (f : LOmegaFormula Const) : (all y τ f).freeVars = f.freeVars.erase (y, τ) := rfl

/-- Membership in `e.freeVars` coincides with `e.HasFreeVar`. -/
lemma mem_freeVars_iff_hasFreeVar [DecidableEq B] {τ : LOmegaKind B} (e : LOmegaExpr Const τ)
    (x : ℕ) (σ : LOmegaKind B) : (x, σ) ∈ e.freeVars ↔ e.HasFreeVar x σ := by
  induction e with
  | var => simp [eq_comm]
  | const => simp
  | lam _ _ _ ih | all _ _ _ ih =>
    simp only [freeVars, Finset.mem_erase, ne_eq, Prod.mk.injEq, ih, HasFreeVar]; tauto
  | app _ _ ihn ihp | imp _ _ ihn ihp => simp [ihn, ihp]

/-- An expression is closed iff its finite set of free variables is empty. -/
lemma isClosed_iff_freeVars_empty [DecidableEq B] {σ : LOmegaKind B} (e : LOmegaExpr Const σ) :
    e.IsClosed ↔ e.freeVars = ∅ := by
  simp [isClosed_iff, Finset.eq_empty_iff_forall_notMem, mem_freeVars_iff_hasFreeVar]

/-- Strict upper bound on all variable indices occurring in an expression. -/
def maxVarIndex : ∀ {σ : LOmegaKind B}, LOmegaExpr Const σ → ℕ
  | _, .var x _ => x + 1 | _, .const _ => 0
  | _, .lam y _ body | _, .all y _ body => max (y + 1) body.maxVarIndex
  | _, .app n p => max n.maxVarIndex p.maxVarIndex
  | _, .imp f g => max f.maxVarIndex g.maxVarIndex

/-- No variable index at or above `e.maxVarIndex` occurs free in `e`. -/
lemma not_hasFreeVar_of_maxVarIndex_le {τ : LOmegaKind B} (e : LOmegaExpr Const τ)
    {x : ℕ} (σ : LOmegaKind B) (hx : e.maxVarIndex ≤ x) : ¬ e.HasFreeVar x σ := by
  induction e with
  | var => simp only [maxVarIndex] at hx; intro h; simp at h; omega
  | const => simp
  | lam _ _ _ ih | all _ _ _ ih =>
    simp only [maxVarIndex, Nat.max_le] at hx; exact fun h ↦ ih hx.2 h.2
  | app _ _ ihn ihp | imp _ _ ihn ihp =>
    simp only [maxVarIndex, Nat.max_le] at hx; exact fun h ↦ h.elim (ihn hx.1) (ihp hx.2)

/-- Renames free occurrences of `(y, τ)` to `(z, τ)` without descending under binders of
`(y, τ)`. -/
def renameVar [DecidableEq B] (y : ℕ) (τ : LOmegaKind B) (z : ℕ) :
    ∀ {σ : LOmegaKind B}, LOmegaExpr Const σ → LOmegaExpr Const σ
  | σ, .var x _ => if x = y ∧ σ = τ then .var z σ else .var x σ | _, .const c => .const c
  | _, .lam w ρ b => if w = y ∧ ρ = τ then .lam w ρ b else .lam w ρ (renameVar y τ z b)
  | _, .app n p => .app (renameVar y τ z n) (renameVar y τ z p)
  | _, .imp f g => .imp (renameVar y τ z f) (renameVar y τ z g)
  | _, .all w ρ f => if w = y ∧ ρ = τ then .all w ρ f else .all w ρ (renameVar y τ z f)

/-- `renameVar` preserves `exprSize`. -/
@[simp, grind =] lemma exprSize_renameVar [DecidableEq B] (y : ℕ) (τ : LOmegaKind B) (z : ℕ) :
    ∀ {σ : LOmegaKind B} (e : LOmegaExpr Const σ), (renameVar y τ z e).exprSize = e.exprSize
  | _, .var x σ => by by_cases h : x = y ∧ σ = τ <;> simp [renameVar, h, exprSize]
  | _, .const _ => rfl
  | _, .lam w ρ b => by
    by_cases h : w = y ∧ ρ = τ <;> simp [renameVar, h, exprSize, exprSize_renameVar y τ z b]
  | _, .app n p => by
    simp [renameVar, exprSize, exprSize_renameVar y τ z n, exprSize_renameVar y τ z p]
  | _, .imp f g => by
    simp [renameVar, exprSize, exprSize_renameVar y τ z f, exprSize_renameVar y τ z g]
  | _, .all w ρ f => by
    by_cases h : w = y ∧ ρ = τ <;> simp [renameVar, h, exprSize, exprSize_renameVar y τ z f]

/-- Capture-avoiding substitution `e.subst x σ m` replacing free occurrences of `(x, σ)` by `m`. -/
def subst [DecidableEq B] {τ : LOmegaKind B} (e : LOmegaExpr Const τ)
    (x : ℕ) (σ : LOmegaKind B) (m : LOmegaExpr Const σ) : LOmegaExpr Const τ :=
  match e with
  | .var x₀ τ₀ => if h : x₀ = x ∧ τ₀ = σ then h.2.symm ▸ m else .var x₀ τ₀
  | .const c => .const c
  | .lam y ρ body =>
    if y = x ∧ ρ = σ then .lam y ρ body
    else if (y, ρ) ∈ m.freeVars then
      let z := max (max (x + 1) (y + 1)) (max body.maxVarIndex m.maxVarIndex)
      .lam z ρ ((renameVar y ρ z body).subst x σ m)
    else .lam y ρ (body.subst x σ m)
  | .app n p => .app (n.subst x σ m) (p.subst x σ m)
  | .imp f g => .imp (f.subst x σ m) (g.subst x σ m)
  | .all y ρ f =>
    if y = x ∧ ρ = σ then .all y ρ f
    else if (y, ρ) ∈ m.freeVars then
      let z := max (max (x + 1) (y + 1)) (max f.maxVarIndex m.maxVarIndex)
      .all z ρ ((renameVar y ρ z f).subst x σ m)
    else .all y ρ (f.subst x σ m)
termination_by e.exprSize
decreasing_by
  all_goals simp only [exprSize, exprSize_renameVar]
  all_goals omega

/-- Substitution into `const` is unchanged. -/
@[simp, grind =] lemma subst_const [DecidableEq B] (x : ℕ) (σ : LOmegaKind B)
    (m : LOmegaExpr Const σ) {τ : LOmegaKind B} (c : Const τ) :
    (const c).subst x σ m = const c := by simp [subst]
/-- Substitution for the matching variable returns `m`. -/
@[simp, grind =] lemma subst_var_self [DecidableEq B] (x : ℕ) (σ : LOmegaKind B)
    (m : LOmegaExpr Const σ) : (var x σ).subst x σ m = m := by simp [subst]
/-- Substitution for a non-matching variable leaves it unchanged. -/
lemma subst_var_of_ne [DecidableEq B] {x x₀ : ℕ} {σ τ : LOmegaKind B}
    (h : ¬ (x₀ = x ∧ τ = σ)) (m : LOmegaExpr Const σ) :
    (var x₀ τ).subst x σ m = var x₀ τ := by simp [subst, h]
/-- Substitution distributes over `app`. -/
@[simp, grind =] lemma subst_app [DecidableEq B] (x : ℕ) (σ : LOmegaKind B)
    (m : LOmegaExpr Const σ) {ρ τ : LOmegaKind B}
    (n : LOmegaExpr Const (.arr ρ τ)) (p : LOmegaExpr Const ρ) :
    (app n p).subst x σ m = app (n.subst x σ m) (p.subst x σ m) := by simp [subst]
/-- Substitution distributes over `imp`. -/
@[simp, grind =] lemma subst_imp [DecidableEq B] (x : ℕ) (σ : LOmegaKind B)
    (m : LOmegaExpr Const σ) (f g : LOmegaFormula Const) :
    (imp f g).subst x σ m = imp (f.subst x σ m) (g.subst x σ m) := by simp [subst]
/-- Substitution under a non-capturing `lam` binder pushes into the body. -/
lemma subst_lam_of_not_mem [DecidableEq B] {x y : ℕ} {σ ρ τ : LOmegaKind B}
    (hxy : ¬ (y = x ∧ ρ = σ)) {m : LOmegaExpr Const σ} (hm : ¬ m.HasFreeVar y ρ)
    (body : LOmegaExpr Const τ) : (lam y ρ body).subst x σ m = lam y ρ (body.subst x σ m) := by
  have hm' : (y, ρ) ∉ m.freeVars := by rwa [mem_freeVars_iff_hasFreeVar]
  simp [subst, hxy, hm']
private lemma subst_lam_of_mem [DecidableEq B] {x y : ℕ} {σ ρ τ : LOmegaKind B}
    (hxy : ¬ (y = x ∧ ρ = σ)) {m : LOmegaExpr Const σ} (hm : m.HasFreeVar y ρ)
    (body : LOmegaExpr Const τ) :
    (lam y ρ body).subst x σ m =
      let z := max (max (x + 1) (y + 1)) (max body.maxVarIndex m.maxVarIndex)
      lam z ρ ((renameVar y ρ z body).subst x σ m) := by
  have hm' : (y, ρ) ∈ m.freeVars := (mem_freeVars_iff_hasFreeVar m y ρ).mpr hm
  rw [subst]; simp only [hxy, ↓reduceIte, hm']
/-- Substitution under a non-capturing `all` binder pushes into the body. -/
lemma subst_all_of_not_mem [DecidableEq B] {x y : ℕ} {σ ρ : LOmegaKind B}
    (hxy : ¬ (y = x ∧ ρ = σ)) {m : LOmegaExpr Const σ} (hm : ¬ m.HasFreeVar y ρ)
    (f : LOmegaFormula Const) : (all y ρ f).subst x σ m = all y ρ (f.subst x σ m) := by
  have hm' : (y, ρ) ∉ m.freeVars := by rwa [mem_freeVars_iff_hasFreeVar]
  simp [subst, hxy, hm']
private lemma subst_all_of_mem [DecidableEq B] {x y : ℕ} {σ ρ : LOmegaKind B}
    (hxy : ¬ (y = x ∧ ρ = σ)) {m : LOmegaExpr Const σ} (hm : m.HasFreeVar y ρ)
    (f : LOmegaFormula Const) :
    (all y ρ f).subst x σ m =
      let z := max (max (x + 1) (y + 1)) (max f.maxVarIndex m.maxVarIndex)
      all z ρ ((renameVar y ρ z f).subst x σ m) := by
  have hm' : (y, ρ) ∈ m.freeVars := (mem_freeVars_iff_hasFreeVar m y ρ).mpr hm
  rw [subst]; simp only [hxy, ↓reduceIte, hm']

end LOmegaExpr

end LanguageAndSubstitution

section Semantics

/-- Semantic denotation of kinds in an `ImplicativeOCA` `A` relative to `baseInterp`. -/
@[reducible]
def LOmegaKind.denote {B : Type u} (A : ImplicativeOCA.{w}) (baseInterp : B → Type w) :
    LOmegaKind B → Type w
  | .prop => A.carrier
  | .base c => baseInterp c
  | .arr σ τ => σ.denote A baseInterp → τ.denote A baseInterp

/-- Model interpreting the base kinds and constants of `L^ω` over `A`. -/
@[ext]
structure LOmegaModel {B : Type u} (A : ImplicativeOCA.{w})
    (Const : LOmegaKind B → Type v) where
  /-- Semantic domain `⟦c⟧` assigned to each base kind `c : B`. -/
  baseInterp : B → Type w
  /-- Nonemptiness of every base-kind domain `⟦c⟧`. -/
  nonemptyBase : ∀ c : B, Nonempty (baseInterp c)
  /-- Interpretation `⟦a^σ⟧ ∈ ⟦σ⟧` of every constant `a^σ`. -/
  constInterp : ∀ {σ : LOmegaKind B}, Const σ → σ.denote A baseInterp

namespace LOmegaModel
variable {B : Type u} {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}
/-- Semantic denotation `⟦σ⟧` of a kind `σ` in a model `M`. -/
abbrev denote (M : LOmegaModel A Const) (σ : LOmegaKind B) : Type w := σ.denote A M.baseInterp
/-- Every kind denotation `M.denote σ` is nonempty. -/
theorem denote_nonempty (M : LOmegaModel A Const) (σ : LOmegaKind B) : Nonempty (M.denote σ) := by
  induction σ with
  | prop => exact ⟨A.kComb⟩
  | base c => exact M.nonemptyBase c
  | arr _ _ _ ihτ => exact ⟨fun _ ↦ Classical.choice ihτ⟩
end LOmegaModel

/-- Variable assignment `a(x^σ) ∈ ⟦σ⟧` into a model `M`. -/
abbrev LOmegaAssign {B : Type u} {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}
    (M : LOmegaModel A Const) : Type (max u w) := ∀ σ : LOmegaKind B, ℕ → M.denote σ

/-- Canonical variable assignment into a model `M`. -/
noncomputable def LOmegaModel.defaultAssign {B : Type u} {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} (M : LOmegaModel A Const) : LOmegaAssign M :=
  fun σ _ ↦ Classical.choice (M.denote_nonempty σ)

namespace LOmegaAssign
variable {B : Type u} {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}
variable {M : LOmegaModel A Const}
/-- Pointwise update `a{x^σ := s}` modifying `a` at `(x, σ)`. -/
def update [DecidableEq B] (frakA : LOmegaAssign M) (x : ℕ) (σ : LOmegaKind B) (s : M.denote σ) :
    LOmegaAssign M := fun τ y ↦ if h : τ = σ ∧ y = x then h.1 ▸ s else frakA τ y
/-- Lookup at the updated variable returns `s`. -/
@[simp, grind =] lemma update_self [DecidableEq B] (frakA : LOmegaAssign M) (x : ℕ)
    (σ : LOmegaKind B) (s : M.denote σ) : (frakA.update x σ s) σ x = s := by simp [update]
/-- Lookup at a distinct variable returns the original value. -/
lemma update_of_ne [DecidableEq B] (frakA : LOmegaAssign M) {x y : ℕ} {σ τ : LOmegaKind B}
    (h : ¬ (y = x ∧ τ = σ)) (s : M.denote σ) : (frakA.update x σ s) τ y = frakA τ y := by
  have h' : ¬ (τ = σ ∧ y = x) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
  simp [update, h']
/-- Updating the same variable twice overwrites the first update. -/
lemma update_update_same [DecidableEq B] (frakA : LOmegaAssign M) (x : ℕ) (σ : LOmegaKind B)
    (s₁ s₂ : M.denote σ) : (frakA.update x σ s₁).update x σ s₂ = frakA.update x σ s₂ := by
  funext τ y; by_cases h : y = x ∧ τ = σ
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [update_of_ne _ h]
/-- Updates at distinct kinded variables commute. -/
lemma update_comm [DecidableEq B] (frakA : LOmegaAssign M) {x₁ x₂ : ℕ} {σ₁ σ₂ : LOmegaKind B}
    (h : ¬ (x₁ = x₂ ∧ σ₁ = σ₂)) (s₁ : M.denote σ₁) (s₂ : M.denote σ₂) :
    (frakA.update x₁ σ₁ s₁).update x₂ σ₂ s₂ = (frakA.update x₂ σ₂ s₂).update x₁ σ₁ s₁ := by
  funext τ y; by_cases h₁ : y = x₁ ∧ τ = σ₁
  · rcases h₁ with ⟨rfl, rfl⟩; rw [update_of_ne _ h, update_self, update_self]
  · by_cases h₂ : y = x₂ ∧ τ = σ₂
    · rcases h₂ with ⟨rfl, rfl⟩; rw [update_self, update_of_ne _ h₁, update_self]
    · rw [update_of_ne _ h₂, update_of_ne _ h₁, update_of_ne _ h₁, update_of_ne _ h₂]
end LOmegaAssign

namespace LOmegaExpr
variable {B : Type u} {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}

/-- Semantic evaluation `⟦M^σ⟧_a ∈ M.denote σ` of an expression in `M` under `a`. -/
def eval [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M) :
    ∀ {σ : LOmegaKind B}, LOmegaExpr Const σ → M.denote σ
  | σ, .var x _ => frakA σ x | _, .const c => M.constInterp c
  | _, .lam x σ b => fun s ↦ b.eval M (frakA.update x σ s)
  | _, .app n p => (n.eval M frakA) (p.eval M frakA)
  | _, .imp f g => A.imp (f.eval M frakA) (g.eval M frakA)
  | _, .all x τ f =>
    (sInf {v : A.carrier | ∃ s : M.denote τ, f.eval M (frakA.update x τ s) = v} : A.carrier)

/-- Definitional expansion of `LOmegaExpr.eval`. -/
lemma eval_def [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} (e : LOmegaExpr Const σ) :
    e.eval M frakA = match e with
      | .var x ρ => frakA ρ x | .const c => M.constInterp c
      | .lam x ρ b => fun s ↦ b.eval M (frakA.update x ρ s)
      | .app n p => (n.eval M frakA) (p.eval M frakA)
      | .imp f g => A.imp (f.eval M frakA) (g.eval M frakA)
      | .all x τ f =>
        (sInf {v : A.carrier | ∃ s : M.denote τ, f.eval M (frakA.update x τ s) = v} :
          A.carrier) := by cases e <;> rfl

/-- Evaluation of a variable. -/
@[simp, grind =] lemma eval_var [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) (x : ℕ) (σ : LOmegaKind B) :
    (var x σ : LOmegaExpr Const σ).eval M frakA = frakA σ x := rfl
/-- Evaluation of a constant. -/
@[simp, grind =] lemma eval_const [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) {σ : LOmegaKind B} (c : Const σ) :
    (const c : LOmegaExpr Const σ).eval M frakA = M.constInterp c := rfl
/-- Evaluation of a lambda abstraction. -/
@[simp, grind =] lemma eval_lam [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) (x : ℕ) (σ : LOmegaKind B) {τ : LOmegaKind B}
    (b : LOmegaExpr Const τ) : (lam x σ b).eval M frakA = fun s ↦ b.eval M (frakA.update x σ s) :=
  rfl
/-- Evaluation of an application. -/
@[simp, grind =] lemma eval_app [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) {σ τ : LOmegaKind B}
    (n : LOmegaExpr Const (.arr σ τ)) (p : LOmegaExpr Const σ) :
    (app n p).eval M frakA = (n.eval M frakA) (p.eval M frakA) := rfl
/-- Evaluation of an implication. -/
@[simp, grind =] lemma eval_imp [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) (f g : LOmegaFormula Const) :
    (imp f g).eval M frakA = A.imp (f.eval M frakA) (g.eval M frakA) := rfl
/-- Evaluation of a universal quantification. -/
@[simp, grind =] lemma eval_all [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) (x : ℕ) (τ : LOmegaKind B) (f : LOmegaFormula Const) :
    (all x τ f).eval M frakA =
      (sInf {v : A.carrier | ∃ s : M.denote τ, f.eval M (frakA.update x τ s) = v} :
        A.carrier) := rfl

private lemma eval_agree_binder [DecidableEq B] (M : LOmegaModel A Const) {τ : LOmegaKind B}
    {e : LOmegaExpr Const τ} {y : ℕ} {ρ : LOmegaKind B} {frakA₁ frakA₂ : LOmegaAssign M}
    (ih : ∀ f₁ f₂ : LOmegaAssign M, (∀ x σ, e.HasFreeVar x σ → f₁ σ x = f₂ σ x) →
      e.eval M f₁ = e.eval M f₂)
    (h : ∀ x σ, ¬ (y = x ∧ ρ = σ) ∧ e.HasFreeVar x σ → frakA₁ σ x = frakA₂ σ x)
    (s : M.denote ρ) : e.eval M (frakA₁.update y ρ s) = e.eval M (frakA₂.update y ρ s) := by
  apply ih; intro x σ hx
  by_cases hyx : x = y ∧ ρ = σ
  · rcases hyx with ⟨rfl, rfl⟩; simp
  · have hyx' : ¬ (y = x ∧ ρ = σ) := fun ⟨h1, h2⟩ ↦ hyx ⟨h1.symm, h2⟩
    rw [LOmegaAssign.update_of_ne _ (fun ⟨h1, h2⟩ ↦ hyx ⟨h1, h2.symm⟩),
      LOmegaAssign.update_of_ne _ (fun ⟨h1, h2⟩ ↦ hyx ⟨h1, h2.symm⟩)]
    exact h x σ ⟨hyx', hx⟩

/-- Evaluation depends only on the values of free variables of an expression. -/
theorem eval_eq_of_agree_on_freeVars [DecidableEq B] (M : LOmegaModel A Const) :
    ∀ {σ : LOmegaKind B} (e : LOmegaExpr Const σ) (frakA₁ frakA₂ : LOmegaAssign M),
      (∀ x τ, e.HasFreeVar x τ → frakA₁ τ x = frakA₂ τ x) → e.eval M frakA₁ = e.eval M frakA₂
  | _, .var x σ, _, _, h => h x σ ⟨rfl, rfl⟩
  | _, .const _, _, _, _ => rfl
  | _, .lam y ρ b, _, _, h => funext fun s ↦
    eval_agree_binder M (eval_eq_of_agree_on_freeVars M b) (fun x τ hx ↦ h x τ hx) s
  | _, .app n p, f₁, f₂, h => by
    rw [eval_app, eval_app, eval_eq_of_agree_on_freeVars M n f₁ f₂ fun x τ hx ↦ h x τ (Or.inl hx),
      eval_eq_of_agree_on_freeVars M p f₁ f₂ fun x τ hx ↦ h x τ (Or.inr hx)]
  | _, .imp f g, f₁, f₂, h => by
    rw [eval_imp, eval_imp, eval_eq_of_agree_on_freeVars M f f₁ f₂ fun x τ hx ↦ h x τ (Or.inl hx),
      eval_eq_of_agree_on_freeVars M g f₁ f₂ fun x τ hx ↦ h x τ (Or.inr hx)]
  | _, .all y ρ f, _, _, h => by
    simp only [eval_all]; congr 1; ext v
    exact exists_congr fun s ↦ by
      rw [eval_agree_binder M (eval_eq_of_agree_on_freeVars M f) (fun x τ hx ↦ h x τ hx) s]

/-- Updating an assignment at a non-free variable `(x, σ)` leaves `e.eval` unchanged. -/
theorem eval_congr_free [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {τ : LOmegaKind B} {e : LOmegaExpr Const τ} {x : ℕ} {σ : LOmegaKind B}
    (hx : ¬ e.HasFreeVar x σ) (s : M.denote σ) :
    e.eval M (frakA.update x σ s) = e.eval M frakA :=
  eval_eq_of_agree_on_freeVars M e _ _ fun _ _ hy ↦
    LOmegaAssign.update_of_ne frakA (fun ⟨h1, h2⟩ ↦ hx (h1 ▸ h2 ▸ hy)) s

/-- A closed expression has the same denotation under all variable assignments. -/
theorem eval_eq_of_isClosed [DecidableEq B] (M : LOmegaModel A Const) {σ : LOmegaKind B}
    {e : LOmegaExpr Const σ} (he : e.IsClosed) (frakA₁ frakA₂ : LOmegaAssign M) :
    e.eval M frakA₁ = e.eval M frakA₂ :=
  eval_eq_of_agree_on_freeVars M e frakA₁ frakA₂ fun x τ hx ↦ absurd hx (he x τ)

private lemma eval_renameVar_step [DecidableEq B] (M : LOmegaModel A Const)
    {y w z : ℕ} {τ ρ : LOmegaKind B} {σ₀ : LOmegaKind B} {e : LOmegaExpr Const σ₀}
    (h : ¬ (w = y ∧ ρ = τ)) (hne : z ≠ w) (frakA : LOmegaAssign M) (s : M.denote ρ)
    (ih : (renameVar y τ z e).eval M (frakA.update w ρ s) =
      e.eval M ((frakA.update w ρ s).update y τ ((frakA.update w ρ s) τ z))) :
    (renameVar y τ z e).eval M (frakA.update w ρ s) =
      e.eval M ((frakA.update y τ (frakA τ z)).update w ρ s) := by
  have hcomm := LOmegaAssign.update_comm frakA h s (frakA τ z)
  have hzval : (frakA.update w ρ s) τ z = frakA τ z :=
    LOmegaAssign.update_of_ne frakA (fun ⟨h1, _⟩ ↦ hne h1) s
  rwa [hzval, hcomm] at ih

private lemma eval_renameVar [DecidableEq B] (M : LOmegaModel A Const) (y : ℕ) (τ : LOmegaKind B) :
    ∀ {σ : LOmegaKind B} (e : LOmegaExpr Const σ) (z : ℕ), e.maxVarIndex ≤ z →
      ∀ (frakA : LOmegaAssign M),
      (renameVar y τ z e).eval M frakA = e.eval M (frakA.update y τ (frakA τ z))
  | σ, .var x _, _, hz, frakA => by
    simp only [maxVarIndex] at hz; by_cases h : x = y ∧ σ = τ
    · rcases h with ⟨rfl, rfl⟩; simp [renameVar]
    · simp [renameVar, h, LOmegaAssign.update_of_ne _ h]
  | _, .const _, _, _, _ => rfl
  | _, .lam w ρ b, z, hz, frakA => by
    simp only [maxVarIndex, Nat.max_le] at hz; by_cases h : w = y ∧ ρ = τ
    · rcases h with ⟨rfl, rfl⟩; simp [renameVar, LOmegaAssign.update_update_same]
    · simp only [renameVar, h, ↓reduceIte, eval_lam]; funext s
      exact eval_renameVar_step M h (by omega) frakA s (eval_renameVar M y τ b z hz.2 _)
  | _, .app n p, z, hz, frakA => by
    simp only [maxVarIndex, Nat.max_le] at hz
    simp [renameVar, eval_renameVar M y τ n z hz.1 frakA, eval_renameVar M y τ p z hz.2 frakA]
  | _, .imp f g, z, hz, frakA => by
    simp only [maxVarIndex, Nat.max_le] at hz
    simp [renameVar, eval_renameVar M y τ f z hz.1 frakA, eval_renameVar M y τ g z hz.2 frakA]
  | _, .all w ρ f, z, hz, frakA => by
    simp only [maxVarIndex, Nat.max_le] at hz; by_cases h : w = y ∧ ρ = τ
    · rcases h with ⟨rfl, rfl⟩; simp [renameVar, LOmegaAssign.update_update_same]
    · simp only [renameVar, h, ↓reduceIte, eval_all]; congr 1; ext v
      exact exists_congr fun s ↦ by
        rw [eval_renameVar_step M h (by omega) frakA s (eval_renameVar M y τ f z hz.2 _)]

private lemma eval_subst_binder_mem [DecidableEq B] (M : LOmegaModel A Const)
    (x y z : ℕ) (σ ρ : LOmegaKind B) (m : LOmegaExpr Const σ) {τ : LOmegaKind B}
    (e₀ : LOmegaExpr Const τ) (frakA : LOmegaAssign M) (s : M.denote ρ)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz_le : e₀.maxVarIndex ≤ z) (hm_le : m.maxVarIndex ≤ z)
    (ih : ((renameVar y ρ z e₀).subst x σ m).eval M (frakA.update z ρ s) =
      (renameVar y ρ z e₀).eval M
        ((frakA.update z ρ s).update x σ (m.eval M (frakA.update z ρ s)))) :
    ((renameVar y ρ z e₀).subst x σ m).eval M (frakA.update z ρ s) =
      e₀.eval M ((frakA.update x σ (m.eval M frakA)).update y ρ s) := by
  have hm_eval := eval_congr_free M frakA (not_hasFreeVar_of_maxVarIndex_le m ρ hm_le) s
  have hcomm1 := LOmegaAssign.update_comm frakA (fun ⟨h1, _⟩ ↦ hzx h1) s (m.eval M frakA)
  let frakA' := frakA.update x σ (m.eval M frakA)
  have hren := eval_renameVar M y ρ e₀ z hz_le (frakA'.update z ρ s)
  have hcomm2 := LOmegaAssign.update_comm frakA' (fun ⟨h1, _⟩ ↦ hzy h1) s s
  have hcongr :=
    eval_congr_free M (frakA'.update y ρ s) (not_hasFreeVar_of_maxVarIndex_le e₀ ρ hz_le) s
  rw [hm_eval, hcomm1] at ih; simp only [LOmegaAssign.update_self] at hren
  exact ih.trans (hren.trans (by rw [hcomm2, hcongr]))

private lemma eval_subst_binder_not_mem [DecidableEq B] (M : LOmegaModel A Const)
    {x y : ℕ} {σ ρ : LOmegaKind B} (h : ¬ (y = x ∧ ρ = σ))
    {m : LOmegaExpr Const σ} (hm : ¬ m.HasFreeVar y ρ) {τ : LOmegaKind B}
    (e₀ : LOmegaExpr Const τ) (frakA : LOmegaAssign M) (s : M.denote ρ)
    (ih : (e₀.subst x σ m).eval M (frakA.update y ρ s) =
      e₀.eval M ((frakA.update y ρ s).update x σ (m.eval M (frakA.update y ρ s)))) :
    (e₀.subst x σ m).eval M (frakA.update y ρ s) =
      e₀.eval M ((frakA.update x σ (m.eval M frakA)).update y ρ s) := by
  have hm_eval := eval_congr_free M frakA hm s
  have hcomm := LOmegaAssign.update_comm frakA h s (m.eval M frakA); rwa [hm_eval, hcomm] at ih

/-- Semantic substitution lemma: `⟦e{x^σ := m}⟧_a = ⟦e⟧_{a{x^σ := ⟦m⟧_a}}`. -/
theorem eval_subst [DecidableEq B] (M : LOmegaModel A Const) (x : ℕ) (σ : LOmegaKind B)
    (m : LOmegaExpr Const σ) :
    ∀ {τ : LOmegaKind B} (e : LOmegaExpr Const τ) (frakA : LOmegaAssign M),
      (e.subst x σ m).eval M frakA = e.eval M (frakA.update x σ (m.eval M frakA))
  | τ, .var x₀ _, frakA => by
    by_cases h : x₀ = x ∧ τ = σ
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [subst_var_of_ne h]; simp [LOmegaAssign.update_of_ne _ h]
  | _, .const _, _ => by simp
  | _, .lam y ρ b, frakA => by
    by_cases h : y = x ∧ ρ = σ
    · rcases h with ⟨rfl, rfl⟩; simp [subst, LOmegaAssign.update_update_same]
    · by_cases hm : m.HasFreeVar y ρ
      · let z := max (max (x + 1) (y + 1)) (max b.maxVarIndex m.maxVarIndex)
        rw [subst_lam_of_mem h hm, eval_lam, eval_lam]; funext s
        exact eval_subst_binder_mem M x y z σ ρ m b frakA s (by omega) (by omega) (by omega)
          (by omega) (eval_subst M x σ m (renameVar y ρ z b) (frakA.update z ρ s))
      · rw [subst_lam_of_not_mem h hm, eval_lam, eval_lam]; funext s
        exact eval_subst_binder_not_mem M h hm b frakA s (eval_subst M x σ m b (frakA.update y ρ s))
  | _, .app n p, frakA => by simp [eval_subst M x σ m n frakA, eval_subst M x σ m p frakA]
  | _, .imp f g, frakA => by simp [eval_subst M x σ m f frakA, eval_subst M x σ m g frakA]
  | _, .all y ρ f, frakA => by
    by_cases h : y = x ∧ ρ = σ
    · rcases h with ⟨rfl, rfl⟩; simp [subst, LOmegaAssign.update_update_same]
    · by_cases hm : m.HasFreeVar y ρ
      · let z := max (max (x + 1) (y + 1)) (max f.maxVarIndex m.maxVarIndex)
        rw [subst_all_of_mem h hm, eval_all, eval_all]; congr 1; ext v
        exact exists_congr fun s ↦ by
          rw [eval_subst_binder_mem M x y z σ ρ m f frakA s (by omega) (by omega) (by omega)
            (by omega) (eval_subst M x σ m (renameVar y ρ z f) (frakA.update z ρ s))]
      · rw [subst_all_of_not_mem h hm, eval_all, eval_all]; congr 1; ext v
        exact exists_congr fun s ↦ by
          rw [eval_subst_binder_not_mem M h hm f frakA s
            (eval_subst M x σ m f (frakA.update y ρ s))]
termination_by _ e _ => e.exprSize
decreasing_by
  all_goals simp only [exprSize, exprSize_renameVar]
  all_goals omega

/-- Canonical closed evaluation of an expression in `M`. -/
noncomputable def evalClosed [DecidableEq B] (M : LOmegaModel A Const) {σ : LOmegaKind B}
    (e : LOmegaExpr Const σ) : M.denote σ := e.eval M M.defaultAssign
/-- Any closed expression evaluates to `evalClosed` under every assignment. -/
lemma eval_eq_evalClosed [DecidableEq B] (M : LOmegaModel A Const) {σ : LOmegaKind B}
    {e : LOmegaExpr Const σ} (he : e.IsClosed) (frakA : LOmegaAssign M) :
    e.eval M frakA = e.evalClosed M := eval_eq_of_isClosed M he frakA M.defaultAssign

end LOmegaExpr

/-- Second-order falsity `∀ z^o. z^o` evaluates to `⊥` in every `ImplicativeOCA` model. -/
@[simp] theorem botFormula_eval {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} (M : LOmegaModel A Const) (frakA : LOmegaAssign M) :
    (botFormula Const).eval M frakA = (⊥ : A.carrier) := by
  change (LOmegaExpr.all 0 .prop (.var 0 .prop) : LOmegaFormula Const).eval M frakA = ⊥
  rw [LOmegaExpr.eval_all]
  exact le_antisymm (sInf_le ⟨(⊥ : A.carrier), by simp⟩) bot_le

/-- Second-order falsity `botFormula Const` is closed. -/
lemma botFormula_isClosed {B : Type u} (Const : LOmegaKind B → Type v) :
    (botFormula Const).IsClosed := fun _ _ ⟨hne, h⟩ ↦ hne h

end Semantics

section TypingAndAdequacy

/-- Evaluates a combinatory term `p : Term A.carrier V` in `A.toOCA` under `ρ : V → A.carrier`. -/
def ImplicativeOCA.evalTerm (A : ImplicativeOCA.{w}) {V : Type*} (ρ : V → A.carrier)
    (p : Term A.carrier V) : A.carrier := p.eval A.toOCA ρ

/-- Definitional expansion of `ImplicativeOCA.evalTerm`. -/
lemma ImplicativeOCA.evalTerm_def (A : ImplicativeOCA.{w}) {V : Type*} (ρ : V → A.carrier)
    (p : Term A.carrier V) : A.evalTerm ρ p = p.eval A.toOCA ρ := rfl

/-- Constant term evaluation. -/
@[simp, grind =] lemma ImplicativeOCA.evalTerm_const (A : ImplicativeOCA.{w}) {V : Type*}
    (ρ : V → A.carrier) (a : A.carrier) : A.evalTerm ρ (.const a : Term A.carrier V) = a := rfl
/-- Variable term evaluation. -/
@[simp, grind =] lemma ImplicativeOCA.evalTerm_var (A : ImplicativeOCA.{w}) {V : Type*}
    (ρ : V → A.carrier) (x : V) : A.evalTerm ρ (.var x : Term A.carrier V) = ρ x := rfl
/-- Application term evaluation. -/
@[simp, grind =] lemma ImplicativeOCA.evalTerm_app (A : ImplicativeOCA.{w}) {V : Type*}
    (ρ : V → A.carrier) (p q : Term A.carrier V) :
    A.evalTerm ρ (.app p q) = A.app (A.evalTerm ρ p) (A.evalTerm ρ q) := rfl
/-- Term evaluation commutes with syntactic substitution. -/
@[simp, grind =] lemma ImplicativeOCA.evalTerm_subst (A : ImplicativeOCA.{w}) {V : Type*}
    [DecidableEq V] (ρ : V → A.carrier) (y : V) (u t : Term A.carrier V) :
    A.evalTerm ρ (t.subst y u) = A.evalTerm (Function.update ρ y (A.evalTerm ρ u)) t :=
  Term.eval_subst A.toOCA ρ y u t

private lemma evalTerm_mem_filter {A : ImplicativeOCA.{w}} {V : Type*} [DecidableEq V]
    {t : Term A.carrier V} (ht : t.HasConstsIn A.filter) {ρ : V → A.carrier}
    (hρ : ∀ x ∈ t.vars, ρ x ∈ A.filter) : A.evalTerm ρ t ∈ A.filter :=
  (A.mem_toFilter_iff _).mp (Term.eval_mem_filter (A := A.toOCA) (Φ := A.toFilter) ht
    fun x hx ↦ (A.mem_toFilter_iff _).mpr (hρ x hx))

/-- Bracket abstraction `λ^* x. p` on combinatory terms over `A.carrier`. -/
def ImplicativeOCA.bracketAbstract (A : ImplicativeOCA.{w}) {V : Type*} [DecidableEq V]
    (x : V) (p : Term A.carrier V) : Term A.carrier V :=
  Papers.arxiv_1410_5034.bracketAbstract A.toOCA x p
/-- Definitional expansion of `ImplicativeOCA.bracketAbstract`. -/
lemma ImplicativeOCA.bracketAbstract_def (A : ImplicativeOCA.{w}) {V : Type*} [DecidableEq V]
    (x : V) (p : Term A.carrier V) :
    A.bracketAbstract x p = Papers.arxiv_1410_5034.bracketAbstract A.toOCA x p := rfl

private lemma evalTerm_bracketAbstract_app_le (A : ImplicativeOCA.{w}) {V : Type*} [DecidableEq V]
    (y : V) (t : Term A.carrier V) (ρ : V → A.carrier) (u : A.carrier) :
    A.app (A.evalTerm ρ (A.bracketAbstract y t)) u ≤ A.evalTerm (Function.update ρ y u) t :=
  eval_bracketAbstract_app_le A.toOCA y t ρ u

/-- Typing context of declared realizer variables `x_1 : A_1^o, ..., x_k : A_k^o`. -/
abbrev LOmegaContext (V : Type*) {B : Type u} (Const : LOmegaKind B → Type v) :=
  List (V × LOmegaFormula Const)

/-- Typing sequent `Γ ⊢ p : B^o` over realizer variables `V`. -/
@[ext]
structure LOmegaSequent (A V : Type*) {B : Type u} (Const : LOmegaKind B → Type v) where
  /-- Typing context `x_1 : A_1^o, ..., x_k : A_k^o`. -/ ctx : LOmegaContext V Const
  /-- Realizer term `p`. -/ realizer : Term A V
  /-- Conclusion formula `B^o`. -/ concl : LOmegaFormula Const

/-- Satisfaction `A ⊨ Γ ⊢ p : B^o` in a model `M`. -/
def SatisfiesSequent {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} {V : Type*}
    (M : LOmegaModel A Const) (S : LOmegaSequent A.carrier V Const) : Prop :=
  ∀ (frakA : LOmegaAssign M) (ρ : V → A.carrier),
    (∀ d ∈ S.ctx, ρ d.1 ≤ d.2.eval M frakA) → A.evalTerm ρ S.realizer ≤ S.concl.eval M frakA
/-- Definitional expansion of `SatisfiesSequent`. -/
lemma satisfiesSequent_def {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} {V : Type*}
    (M : LOmegaModel A Const) (S : LOmegaSequent A.carrier V Const) :
    SatisfiesSequent M S = (∀ (frakA : LOmegaAssign M) (ρ : V → A.carrier),
      (∀ d ∈ S.ctx, ρ d.1 ≤ d.2.eval M frakA) →
      A.evalTerm ρ S.realizer ≤ S.concl.eval M frakA) := rfl
/-- Equivalence characterizing `SatisfiesSequent`. -/
@[simp, grind =] lemma satisfiesSequent_iff {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} {V : Type*}
    (M : LOmegaModel A Const) (S : LOmegaSequent A.carrier V Const) :
    SatisfiesSequent M S ↔ ∀ (frakA : LOmegaAssign M) (ρ : V → A.carrier),
      (∀ d ∈ S.ctx, ρ d.1 ≤ d.2.eval M frakA) →
      A.evalTerm ρ S.realizer ≤ S.concl.eval M frakA := Iff.rfl

/-- Realizer assignment induced by `Γ` and `b : Fin Γ.length → A` with fallback `fallback`. -/
def ctxAssign {A V : Type*} [DecidableEq V] {B : Type u} {Const : LOmegaKind B → Type v} :
    (Γ : LOmegaContext V Const) → (Fin Γ.length → A) → (V → A) → V → A
  | [], _, fallback => fallback
  | (x, _) :: rest, b, fallback =>
    Function.update (ctxAssign rest (fun i ↦ b i.succ) fallback) x (b 0)

/-- Simultaneous syntactic substitution `p{x_1 := b_1, ..., x_k := b_k}` into `p`. -/
def substCtx {A V : Type*} [DecidableEq V] {B : Type u} {Const : LOmegaKind B → Type v} :
    (Γ : LOmegaContext V Const) → (Fin Γ.length → A) → Term A V → Term A V
  | [], _, p => p
  | (x, _) :: rest, b, p => substCtx rest (fun i ↦ b i.succ) (p.subst x (.const (b 0)))

private lemma eval_substCtx {A : ImplicativeOCA.{w}} {V : Type*} [DecidableEq V]
    {B : Type u} {Const : LOmegaKind B → Type v} (Γ : LOmegaContext V Const)
    (b : Fin Γ.length → A.carrier) (p : Term A.carrier V) (ρ₀ : V → A.carrier) :
    A.evalTerm ρ₀ (substCtx Γ b p) = A.evalTerm (ctxAssign Γ b ρ₀) p := by
  induction Γ generalizing p with
  | nil => rfl
  | cons d _ ih =>
    rcases d with ⟨x, _⟩
    exact (ih (fun i ↦ b i.succ) (p.subst x (.const (b 0)))).trans (by simp [ctxAssign])

private lemma ctxAssign_get_eq {A V : Type*} [DecidableEq V] {B : Type u}
    {Const : LOmegaKind B → Type v} :
    ∀ (Γ : LOmegaContext V Const), (Γ.map Prod.fst).Nodup → ∀ (b : Fin Γ.length → A)
      (fallback : V → A) (i : Fin Γ.length), ctxAssign Γ b fallback (Γ.get i).1 = b i
  | [], _, _, _, i => i.elim0
  | (x, _) :: rest, hnd, b, fallback, i => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Function.update (ctxAssign rest (fun k ↦ b k.succ) fallback) x (b 0) x = b 0
      rw [Function.update_self]
    · have hne : (rest.get j).1 ≠ x := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr
        ⟨rest.get j, List.get_mem rest j, rfl⟩)
      change Function.update (ctxAssign rest (fun k ↦ b k.succ) fallback) x (b 0)
        (rest.get j).1 = b j.succ
      rw [Function.update_of_ne hne]
      exact ctxAssign_get_eq rest hnd.2 (fun k ↦ b k.succ) fallback j

private lemma eval_term_eq_of_agree_on_vars {A : ImplicativeOCA.{w}} {V : Type*}
    [DecidableEq V] {ρ₁ ρ₂ : V → A.carrier} (p : Term A.carrier V)
    (h : ∀ v ∈ p.vars, ρ₁ v = ρ₂ v) : A.evalTerm ρ₁ p = A.evalTerm ρ₂ p := by
  induction p with
  | const => rfl
  | var v => exact h v (by simp)
  | app _ _ ihp ihq =>
    simp only [Term.vars_app, Finset.mem_union] at h; simp only [ImplicativeOCA.evalTerm_app]
    rw [ihp fun v hv ↦ h v (Or.inl hv), ihq fun v hv ↦ h v (Or.inr hv)]

/-- Equivalence between `SatisfiesSequent M S` and explicit indexed tuple substitution. -/
theorem satisfiesSequent_iff_tuple {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}}
    {Const : LOmegaKind B → Type v} {V : Type*} [DecidableEq V]
    (M : LOmegaModel A Const) (S : LOmegaSequent A.carrier V Const)
    (hnd : (S.ctx.map Prod.fst).Nodup)
    (hvars : ∀ v ∈ S.realizer.vars, v ∈ S.ctx.map Prod.fst) :
    SatisfiesSequent M S ↔
      ∀ (frakA : LOmegaAssign M) (b : Fin S.ctx.length → A.carrier),
        (∀ i : Fin S.ctx.length, b i ≤ (S.ctx.get i).2.eval M frakA) →
        ∀ ρ₀ : V → A.carrier,
          A.evalTerm ρ₀ (substCtx S.ctx b S.realizer) ≤ S.concl.eval M frakA := by
  constructor
  · intro hsat frakA b hb ρ₀
    rw [eval_substCtx]
    refine hsat frakA (ctxAssign S.ctx b ρ₀) fun d hd ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    rw [ctxAssign_get_eq S.ctx hnd b ρ₀ i]; exact hb i
  · intro htuple frakA ρ hρ
    let b : Fin S.ctx.length → A.carrier := fun i ↦ ρ (S.ctx.get i).1
    have hle := htuple frakA b (fun i ↦ hρ _ (List.get_mem S.ctx i)) ρ
    rw [eval_substCtx] at hle
    have heq : A.evalTerm ρ S.realizer = A.evalTerm (ctxAssign S.ctx b ρ) S.realizer := by
      refine eval_term_eq_of_agree_on_vars S.realizer fun v hv ↦ ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hvars v hv)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
      exact (ctxAssign_get_eq S.ctx hnd b ρ i).symm
    rwa [heq]

/-- Inductive typing derivations for `L^ω` in an `ImplicativeOCA` `A`:
`(ax)`, `(→_i)`, `(→_e)`, `(∀_i)`, and `(∀_e)`. -/
inductive LOmegaDeriv {B : Type u} [DecidableEq B] {V : Type*} [DecidableEq V]
    {Const : LOmegaKind B → Type v} (A : ImplicativeOCA.{w}) :
    LOmegaContext V Const → Term A.carrier V → LOmegaFormula Const → Prop where
  /-- Axiom rule `(ax)`. -/
  | ax {Γ : LOmegaContext V Const} {x : V} {F : LOmegaFormula Const}
      (hmem : (x, F) ∈ Γ) : LOmegaDeriv A Γ (.var x) F
  /-- Implication introduction `(→_i)` with fresh variable `x`. -/
  | impIntro {Γ : LOmegaContext V Const} {x : V} {F G : LOmegaFormula Const}
      {p : Term A.carrier V} (hfresh : x ∉ Γ.map Prod.fst)
      (hp : LOmegaDeriv A (Γ ++ [(x, F)]) p G) :
      LOmegaDeriv A Γ (.app (.const A.eComb) (A.bracketAbstract x p)) (.imp F G)
  /-- Implication elimination `(→_e)`. -/
  | impElim {Γ : LOmegaContext V Const} {F G : LOmegaFormula Const} {p q : Term A.carrier V}
      (hp : LOmegaDeriv A Γ p (.imp F G)) (hq : LOmegaDeriv A Γ q F) :
      LOmegaDeriv A Γ (.app p q) G
  /-- Universal introduction `(∀_i)`. -/
  | allIntro {Γ : LOmegaContext V Const} {x : ℕ} {τ : LOmegaKind B}
      {F : LOmegaFormula Const} {p : Term A.carrier V}
      (hfresh : ∀ d ∈ Γ, ¬ d.2.HasFreeVar x τ) (hp : LOmegaDeriv A Γ p F) :
      LOmegaDeriv A Γ p (.all x τ F)
  /-- Universal elimination `(∀_e)`. -/
  | allElim {Γ : LOmegaContext V Const} {x : ℕ} {τ : LOmegaKind B}
      {F : LOmegaFormula Const} (m : LOmegaExpr Const τ) {p : Term A.carrier V}
      (hp : LOmegaDeriv A Γ p (.all x τ F)) : LOmegaDeriv A Γ p (F.subst x τ m)

section RuleAdequacy
variable {B : Type u} [DecidableEq B] {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}
variable {V : Type*} (M : LOmegaModel A Const)

/-- Adequacy of the axiom rule `(ax)`. -/
theorem rule_ax_adequate {Γ : LOmegaContext V Const} {x : V} {F : LOmegaFormula Const}
    (hmem : (x, F) ∈ Γ) : SatisfiesSequent M ⟨Γ, .var x, F⟩ := fun _ _ hρ ↦ by
  simpa using hρ (x, F) hmem

/-- Adequacy of the implication introduction rule `(→_i)`. -/
theorem rule_impIntro_adequate [DecidableEq V] {Γ : LOmegaContext V Const} {x : V}
    {F G : LOmegaFormula Const} {p : Term A.carrier V} (hfresh : x ∉ Γ.map Prod.fst)
    (hp : SatisfiesSequent M ⟨Γ ++ [(x, F)], p, G⟩) :
    SatisfiesSequent M ⟨Γ, .app (.const A.eComb) (A.bracketAbstract x p), .imp F G⟩ := by
  intro frakA ρ hρ
  have hρ' : ∀ d ∈ Γ ++ [(x, F)], Function.update ρ x (F.eval M frakA) d.1 ≤ d.2.eval M frakA := by
    intro d hd; simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · have hne : d.1 ≠ x := fun h ↦ hfresh (h ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
      rw [Function.update_of_ne hne]; exact hρ d hd
    · simp
  have hstep := le_trans (evalTerm_bracketAbstract_app_le A x p ρ (F.eval M frakA))
    (hp frakA (Function.update ρ x (F.eval M frakA)) hρ')
  simp only [ImplicativeOCA.evalTerm_app, ImplicativeOCA.evalTerm_const, LOmegaExpr.eval_imp]
  exact A.adjunctor_le hstep

/-- Adequacy of the implication elimination rule `(→_e)`. -/
theorem rule_impElim_adequate {Γ : LOmegaContext V Const} {F G : LOmegaFormula Const}
    {p q : Term A.carrier V} (hp : SatisfiesSequent M ⟨Γ, p, .imp F G⟩)
    (hq : SatisfiesSequent M ⟨Γ, q, F⟩) : SatisfiesSequent M ⟨Γ, .app p q, G⟩ := fun f ρ hρ ↦ by
  simpa using le_trans (A.app_mono (hp f ρ hρ) (hq f ρ hρ))
    (A.halfAdj_app (F.eval M f) (G.eval M f))

/-- Adequacy of the universal introduction rule `(∀_i)`. -/
theorem rule_allIntro_adequate {Γ : LOmegaContext V Const} {x : ℕ} {τ : LOmegaKind B}
    {F : LOmegaFormula Const} {p : Term A.carrier V}
    (hfresh : ∀ d ∈ Γ, ¬ d.2.HasFreeVar x τ) (hp : SatisfiesSequent M ⟨Γ, p, F⟩) :
    SatisfiesSequent M ⟨Γ, p, .all x τ F⟩ := fun frakA ρ hρ ↦ by
  rw [LOmegaExpr.eval_all]
  refine le_sInf fun v ⟨s, hs⟩ ↦ hs ▸ hp (frakA.update x τ s) ρ fun d hd ↦ ?_
  rw [LOmegaExpr.eval_congr_free M frakA (hfresh d hd) s]; exact hρ d hd

/-- Adequacy of the universal elimination rule `(∀_e)`. -/
theorem rule_allElim_adequate {Γ : LOmegaContext V Const} {x : ℕ} {τ : LOmegaKind B}
    {F : LOmegaFormula Const} (m : LOmegaExpr Const τ) {p : Term A.carrier V}
    (hp : SatisfiesSequent M ⟨Γ, p, .all x τ F⟩) :
    SatisfiesSequent M ⟨Γ, p, F.subst x τ m⟩ := fun frakA ρ hρ ↦ by
  rw [LOmegaExpr.eval_subst]; exact le_trans (hp frakA ρ hρ) (sInf_le ⟨m.eval M frakA, rfl⟩)
end RuleAdequacy

namespace LOmegaDeriv
variable {B : Type u} [DecidableEq B] {V : Type*} [DecidableEq V]
variable {Const : LOmegaKind B → Type v}

/-- Adequacy theorem for `L^ω` derivations in every `ImplicativeOCA` model. -/
theorem satisfiesSequent {A : ImplicativeOCA.{w}} (M : LOmegaModel A Const)
    {Γ : LOmegaContext V Const} {p : Term A.carrier V} {F : LOmegaFormula Const}
    (h : LOmegaDeriv A Γ p F) : SatisfiesSequent M ⟨Γ, p, F⟩ := by
  induction h with
  | ax hmem => exact rule_ax_adequate M hmem
  | impIntro hfresh _ ih => exact rule_impIntro_adequate M hfresh ih
  | impElim _ _ ihp ihq => exact rule_impElim_adequate M ihp ihq
  | allIntro hfresh _ ih => exact rule_allIntro_adequate M hfresh ih
  | allElim m _ ih => exact rule_allElim_adequate M m ih

/-- Adequacy specialization to `KrivineOCA` models. -/
theorem satisfiesSequent_krivine {K : KrivineOCA.{w}}
    (M : LOmegaModel K.toImplicativeOCA Const) {Γ : LOmegaContext V Const}
    {p : Term K.carrier V} {F : LOmegaFormula Const}
    (h : LOmegaDeriv K.toImplicativeOCA Γ p F) : SatisfiesSequent M ⟨Γ, p, F⟩ :=
  h.satisfiesSequent M

/-- Every realizer term extracted from an `LOmegaDeriv` has all its constants in `A.filter`. -/
theorem hasConstsIn_filter {A : ImplicativeOCA.{w}} {Γ : LOmegaContext V Const}
    {p : Term A.carrier V} {F : LOmegaFormula Const} (h : LOmegaDeriv A Γ p F) :
    p.HasConstsIn A.filter := by
  induction h with
  | ax _ => trivial
  | @impIntro Γ x F G p _ _ ih =>
    exact ⟨A.eComb_mem, hasConstsIn_bracketAbstract_filter (A := A.toOCA) (Φ := A.toFilter) x ih⟩
  | impElim _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | allIntro _ _ ih | allElim _ _ ih => exact ih

/-- Every free variable in a realizer term derived by `LOmegaDeriv` is declared in `Γ`. -/
theorem vars_subset {A : ImplicativeOCA.{w}} {Γ : LOmegaContext V Const}
    {p : Term A.carrier V} {F : LOmegaFormula Const} (h : LOmegaDeriv A Γ p F) :
    ∀ v ∈ p.vars, v ∈ Γ.map Prod.fst := by
  induction h with
  | @ax Γ x F hmem =>
    intro v hv; simp only [Term.vars_var, Finset.mem_singleton] at hv
    subst hv; exact List.mem_map.mpr ⟨(v, F), hmem, rfl⟩
  | @impIntro Γ x F G p _ _ ih =>
    intro v hv; simp only [Term.vars_app, Term.vars_const, Finset.empty_union] at hv
    have hv' := Finset.mem_erase.mp (vars_bracketAbstract_subset A.toOCA x p hv)
    have hmem := ih v hv'.2
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hmem
    exact hmem.resolve_right hv'.1
  | impElim _ _ ihp ihq =>
    intro v hv; simp only [Term.vars_app, Finset.mem_union] at hv
    exact hv.elim (ihp v) (ihq v)
  | allIntro _ _ ih | allElim _ _ ih => exact ih

/-- Realizers extracted from closed derivations `[] ⊢ p : F` evaluate inside `A.filter`. -/
theorem closed_eval_mem_filter {A : ImplicativeOCA.{w}} {p : Term A.carrier V}
    {F : LOmegaFormula Const} (h : LOmegaDeriv A [] p F) (ρ : V → A.carrier) :
    A.evalTerm ρ p ∈ A.filter := by
  refine evalTerm_mem_filter h.hasConstsIn_filter fun v hv ↦ ?_
  have hmem := h.vars_subset v hv; simp at hmem

end LOmegaDeriv

end TypingAndAdequacy

section LeibnizEqAndTheory
variable {B : Type u} {A : ImplicativeOCA.{w}} {Const : LOmegaKind B → Type v}

/-- Realizability relation `a ⊩_A F` under variable assignment `a`: `a ≤ F.eval M a`. -/
def RealizesFormula [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    (a : A.carrier) (F : LOmegaFormula Const) : Prop := a ≤ F.eval M frakA
/-- Definitional expansion of `RealizesFormula`. -/
lemma realizesFormula_def [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    (a : A.carrier) (F : LOmegaFormula Const) :
    RealizesFormula M frakA a F = (a ≤ F.eval M frakA) := rfl
/-- Equivalence characterizing `RealizesFormula`. -/
@[simp, grind =] lemma realizesFormula_iff [DecidableEq B] (M : LOmegaModel A Const)
    (frakA : LOmegaAssign M) (a : A.carrier) (F : LOmegaFormula Const) :
    RealizesFormula M frakA a F ↔ a ≤ F.eval M frakA := Iff.rfl

/-- Realizability theory `th(A)` of a model `M`: closed formulæ realized by some `a ∈ A.filter`. -/
def LOmegaModel.theory [DecidableEq B] (M : LOmegaModel A Const) :
    Set {F : LOmegaFormula Const // F.IsClosed} := {F | ∃ a ∈ A.filter, a ≤ F.1.evalClosed M}
/-- Definitional expansion of `LOmegaModel.theory`. -/
lemma LOmegaModel.theory_def [DecidableEq B] (M : LOmegaModel A Const) :
    M.theory = {F : {F : LOmegaFormula Const // F.IsClosed} |
      ∃ a ∈ A.filter, a ≤ F.1.evalClosed M} := rfl
/-- Membership characterization for `LOmegaModel.theory`. -/
@[simp, grind =] lemma LOmegaModel.mem_theory_iff [DecidableEq B] (M : LOmegaModel A Const)
    (F : {F : LOmegaFormula Const // F.IsClosed}) :
    F ∈ M.theory ↔ ∃ a ∈ A.filter, a ≤ F.1.evalClosed M := Iff.rfl

/-- Any closed formula derivable from the empty context belongs to `M.theory`. -/
theorem LOmegaDeriv.closed_mem_theory [DecidableEq B] {V : Type*} [DecidableEq V]
    (M : LOmegaModel A Const) {p : Term A.carrier V} {F : LOmegaFormula Const} (hF : F.IsClosed)
    (h : LOmegaDeriv A [] p F) : ⟨F, hF⟩ ∈ M.theory :=
  ⟨A.evalTerm (fun _ ↦ A.kComb) p, h.closed_eval_mem_filter _,
    h.satisfiesSequent M M.defaultAssign _ fun _ hmem ↦ by simp at hmem⟩

private lemma eq_of_mem_of_nodup_fst {α β : Type*} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup → ∀ {x : α} {b₁ b₂ : β},
      (x, b₁) ∈ l → (x, b₂) ∈ l → b₁ = b₂
  | [], _, _, _, _, h1, _ => by simp at h1
  | (c, _) :: rest, hnd, x, b₁, b₂, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, Prod.mk.injEq] at hnd h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2, rfl⟩ | h2
    · rfl
    · exact absurd (List.mem_map.mpr ⟨(x, b₂), h2, rfl⟩) hnd.1
    · subst h2; exact absurd (List.mem_map.mpr ⟨(x, b₁), h1, rfl⟩) hnd.1
    · exact eq_of_mem_of_nodup_fst hnd.2 h1 h2

/-- Any closed formula derivable from distinct closed assumptions in `M.theory` lies in
`M.theory`. -/
theorem LOmegaDeriv.mem_theory_of_ctx_mem_theory [DecidableEq B] {V : Type*} [DecidableEq V]
    (M : LOmegaModel A Const) {Γ : LOmegaContext V Const} {p : Term A.carrier V}
    {F : LOmegaFormula Const} (hnd : (Γ.map Prod.fst).Nodup) (hF : F.IsClosed)
    (h : LOmegaDeriv A Γ p F) (hΓ : ∀ d ∈ Γ, ∃ hd : d.2.IsClosed, ⟨d.2, hd⟩ ∈ M.theory) :
    ⟨F, hF⟩ ∈ M.theory := by
  classical
  have hpick : ∀ v : V, ∃ a ∈ A.filter, ∀ d ∈ Γ, d.1 = v → a ≤ d.2.evalClosed M := by
    intro v; by_cases hv : ∃ d ∈ Γ, d.1 = v
    · obtain ⟨⟨x₁, F₁⟩, hd, hdv⟩ := hv; obtain ⟨_, a, ha, hale⟩ := hΓ (x₁, F₁) hd
      refine ⟨a, ha, fun ⟨x₂, F₂⟩ hd' hdv' ↦ ?_⟩; dsimp only at hdv hdv' ⊢; subst hdv hdv'
      exact (eq_of_mem_of_nodup_fst hnd hd' hd) ▸ hale
    · exact ⟨A.kComb, A.kComb_mem, fun d hd hdv ↦ absurd ⟨d, hd, hdv⟩ hv⟩
  let ρ : V → A.carrier := fun v ↦ (hpick v).choose
  refine ⟨A.evalTerm ρ p,
    evalTerm_mem_filter h.hasConstsIn_filter fun v _ ↦ (hpick v).choose_spec.1,
    h.satisfiesSequent M M.defaultAssign ρ fun d hd ↦ (hpick d.1).choose_spec.2 d hd rfl⟩

/-- Leibniz equality `M₁ =_σ M₂` using an explicit predicate variable `y : ℕ`. -/
def leibnizEqWithVar (y : ℕ) {σ : LOmegaKind B} (m₁ m₂ : LOmegaExpr Const σ) :
    LOmegaFormula Const :=
  .all y (.arr σ .prop) (.imp (.app (.var y (.arr σ .prop)) m₁) (.app (.var y (.arr σ .prop)) m₂))
/-- Leibniz equality `M₁ =_σ M₂ := ∀ y^{σ → o}. y M₁ ⇒ y M₂` with `y` chosen fresh. -/
def leibnizEq {σ : LOmegaKind B} (m₁ m₂ : LOmegaExpr Const σ) : LOmegaFormula Const :=
  leibnizEqWithVar (max m₁.maxVarIndex m₂.maxVarIndex) m₁ m₂
/-- Free-variable characterization of `leibnizEq`. -/
lemma hasFreeVar_leibnizEq_iff {σ : LOmegaKind B} (m₁ m₂ : LOmegaExpr Const σ)
    (x : ℕ) (τ : LOmegaKind B) :
    (leibnizEq m₁ m₂).HasFreeVar x τ ↔ m₁.HasFreeVar x τ ∨ m₂.HasFreeVar x τ := by
  let y := max m₁.maxVarIndex m₂.maxVarIndex
  constructor
  · intro h
    simp only [leibnizEq, leibnizEqWithVar, LOmegaExpr.hasFreeVar_all_iff,
      LOmegaExpr.hasFreeVar_imp_iff, LOmegaExpr.hasFreeVar_app_iff,
      LOmegaExpr.hasFreeVar_var_iff] at h
    rcases h with ⟨hne, (⟨rfl, rfl⟩ | h₁) | (⟨rfl, rfl⟩ | h₂)⟩ <;>
      first | exact absurd ⟨rfl, rfl⟩ hne | exact Or.inl h₁ | exact Or.inr h₂
  · intro h
    have hy₁ : ¬ m₁.HasFreeVar y (.arr σ .prop) :=
      LOmegaExpr.not_hasFreeVar_of_maxVarIndex_le m₁ _ (le_max_left _ _)
    have hy₂ : ¬ m₂.HasFreeVar y (.arr σ .prop) :=
      LOmegaExpr.not_hasFreeVar_of_maxVarIndex_le m₂ _ (le_max_right _ _)
    exact ⟨by rintro ⟨rfl, rfl⟩; exact h.elim hy₁ hy₂,
      h.elim (fun h₁ ↦ Or.inl (Or.inr h₁)) (fun h₂ ↦ Or.inr (Or.inr h₂))⟩

/-- Evaluation of `leibnizEqWithVar` when the predicate variable `y` is fresh. -/
theorem eval_leibnizEqWithVar [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} {y : ℕ} {m₁ m₂ : LOmegaExpr Const σ}
    (hy₁ : ¬ m₁.HasFreeVar y (.arr σ .prop)) (hy₂ : ¬ m₂.HasFreeVar y (.arr σ .prop)) :
    (leibnizEqWithVar y m₁ m₂).eval M frakA =
      (sInf {v : A.carrier | ∃ f : M.denote σ → A.carrier,
        A.imp (f (m₁.eval M frakA)) (f (m₂.eval M frakA)) = v} : A.carrier) := by
  simp only [leibnizEqWithVar, LOmegaExpr.eval_all, LOmegaExpr.eval_imp, LOmegaExpr.eval_app,
    LOmegaExpr.eval_var, LOmegaAssign.update_self]
  congr 1; ext v; refine exists_congr fun f ↦ ?_
  rw [LOmegaExpr.eval_congr_free M frakA hy₁ f, LOmegaExpr.eval_congr_free M frakA hy₂ f]

/-- Semantic evaluation formula for `leibnizEq`. -/
theorem eval_leibnizEq [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} (m₁ m₂ : LOmegaExpr Const σ) :
    (leibnizEq m₁ m₂).eval M frakA =
      (sInf {v : A.carrier | ∃ f : M.denote σ → A.carrier,
        A.imp (f (m₁.eval M frakA)) (f (m₂.eval M frakA)) = v} : A.carrier) :=
  eval_leibnizEqWithVar M frakA
    (LOmegaExpr.not_hasFreeVar_of_maxVarIndex_le m₁ _ (le_max_left _ _))
    (LOmegaExpr.not_hasFreeVar_of_maxVarIndex_le m₂ _ (le_max_right _ _))

/-- Equal denotations evaluate `leibnizEq` to `sInf {A.imp u u | u}`. -/
theorem eval_leibnizEq_of_eq [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} {m₁ m₂ : LOmegaExpr Const σ} (heq : m₁.eval M frakA = m₂.eval M frakA) :
    (leibnizEq m₁ m₂).eval M frakA =
      (sInf {v : A.carrier | ∃ u : A.carrier, A.imp u u = v} : A.carrier) := by
  rw [eval_leibnizEq, heq]; congr 1; ext v
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f (m₂.eval M frakA), hf⟩, fun ⟨u, hu⟩ ↦ ⟨fun _ ↦ u, hu⟩⟩

/-- Distinct denotations evaluate `leibnizEq` to `A.imp ⊤ ⊥`. -/
theorem eval_leibnizEq_of_ne [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} {m₁ m₂ : LOmegaExpr Const σ} (hne : m₁.eval M frakA ≠ m₂.eval M frakA) :
    (leibnizEq m₁ m₂).eval M frakA = A.imp ⊤ ⊥ := by
  classical
  rw [eval_leibnizEq]
  refine le_antisymm ?_ (le_sInf fun v ⟨f, hf⟩ ↦ hf ▸ A.imp_mono le_top bot_le)
  exact sInf_le ⟨fun s ↦ if s = m₁.eval M frakA then ⊤ else ⊥, by simp [hne.symm]⟩

/-- Universal closure prefix wrapping `∀ x_i^{σ_i}` around a formula. -/
def forAllVars (vs : List (ℕ × LOmegaKind B)) (F : LOmegaFormula Const) : LOmegaFormula Const :=
  vs.foldr (fun p acc ↦ .all p.1 p.2 acc) F

/-- Free-variable characterization of `forAllVars`. -/
lemma hasFreeVar_forAllVars_iff (vs : List (ℕ × LOmegaKind B)) (F : LOmegaFormula Const)
    (x : ℕ) (σ : LOmegaKind B) :
    (forAllVars vs F).HasFreeVar x σ ↔ (x, σ) ∉ vs ∧ F.HasFreeVar x σ := by
  induction vs with
  | nil => simp [forAllVars]
  | cons p rest ih =>
    rcases p with ⟨y, τ⟩
    change (LOmegaExpr.all y τ (forAllVars rest F)).HasFreeVar x σ ↔ _
    rw [LOmegaExpr.hasFreeVar_all_iff, ih, List.mem_cons, not_or]
    constructor
    · rintro ⟨hne, hp, hf⟩; exact ⟨⟨fun h ↦ hne (by cases h; exact ⟨rfl, rfl⟩), hp⟩, hf⟩
    · rintro ⟨⟨hne, hp⟩, hf⟩; exact ⟨fun ⟨h1, h2⟩ ↦ hne (by subst h1 h2; rfl), hp, hf⟩

/-- Universal closure preservation for uniform realizers. -/
lemma realizes_forAllVars [DecidableEq B] (M : LOmegaModel A Const) {a : A.carrier}
    (vs : List (ℕ × LOmegaKind B)) {F : LOmegaFormula Const}
    (h : ∀ frakA : LOmegaAssign M, a ≤ F.eval M frakA) (frakA : LOmegaAssign M) :
    a ≤ (forAllVars vs F).eval M frakA := by
  induction vs generalizing frakA with
  | nil => exact h frakA
  | cons p rest ih =>
    change a ≤ (LOmegaExpr.all p.1 p.2 (forAllVars rest F)).eval M frakA
    rw [LOmegaExpr.eval_all]; exact le_sInf fun v ⟨s, hs⟩ ↦ hs ▸ ih (frakA.update p.1 p.2 s)

/-- Combinatory realizer `e (λ^* x. x) = e iComb` for reflexive implications and equalities. -/
def eAppIComb (A : ImplicativeOCA.{w}) : A.carrier := A.app A.eComb (iComb A.toOCA)
/-- Definitional expansion of `eAppIComb`. -/
lemma eAppIComb_def (A : ImplicativeOCA.{w}) :
    eAppIComb A = A.app A.eComb (iComb A.toOCA) := rfl
/-- `eAppIComb A` belongs to `A.filter`. -/
theorem eAppIComb_mem_filter (A : ImplicativeOCA.{w}) : eAppIComb A ∈ A.filter :=
  A.filter_app A.eComb_mem ((A.mem_toFilter_iff _).mp (iComb_mem A.toFilter))
/-- For every `a : A.carrier`, `eAppIComb A ≤ A.imp a a`. -/
theorem eAppIComb_le_imp_self (A : ImplicativeOCA.{w}) (a : A.carrier) :
    eAppIComb A ≤ A.imp a a := A.adjunctor_le (iComb_app A.toOCA a)

/-- Realizability of Leibniz equality: whenever `⟦M₁⟧_a = ⟦M₂⟧_a`, `e (λ^* x. x) ⊩ M₁ =_σ M₂`.
-/
theorem leibnizEq_realized [DecidableEq B] (M : LOmegaModel A Const) (frakA : LOmegaAssign M)
    {σ : LOmegaKind B} {m₁ m₂ : LOmegaExpr Const σ} (heq : m₁.eval M frakA = m₂.eval M frakA) :
    RealizesFormula M frakA (eAppIComb A) (leibnizEq m₁ m₂) := by
  rw [realizesFormula_iff, eval_leibnizEq, heq]
  exact le_sInf fun v ⟨f, hf⟩ ↦ hf ▸ eAppIComb_le_imp_self A (f (m₂.eval M frakA))

/-- Any universally closed Leibniz equality that holds identically in `M` belongs to `M.theory`.
-/
theorem universal_eq_mem_theory [DecidableEq B] (M : LOmegaModel A Const)
    (vs : List (ℕ × LOmegaKind B)) {σ : LOmegaKind B} {m₁ m₂ : LOmegaExpr Const σ}
    (hclosed : (forAllVars vs (leibnizEq m₁ m₂)).IsClosed)
    (heq : ∀ frakA : LOmegaAssign M, m₁.eval M frakA = m₂.eval M frakA) :
    ⟨forAllVars vs (leibnizEq m₁ m₂), hclosed⟩ ∈ M.theory := by
  refine ⟨eAppIComb A, eAppIComb_mem_filter A, ?_⟩; rw [LOmegaExpr.evalClosed]
  exact realizes_forAllVars M vs (fun f ↦ leibnizEq_realized M f (heq f)) M.defaultAssign

/-- Classical Peirce's law formula `∀ p^o q^o. ((p ⇒ q) ⇒ p) ⇒ p`. -/
def peirceFormula (Const : LOmegaKind B → Type v) : LOmegaFormula Const :=
  .all 0 .prop (.all 1 .prop
    (.imp (.imp (.imp (.var 0 .prop) (.var 1 .prop)) (.var 0 .prop)) (.var 0 .prop)))

/-- `peirceFormula Const` is closed. -/
lemma peirceFormula_isClosed (Const : LOmegaKind B → Type v) : (peirceFormula Const).IsClosed := by
  intro x τ ⟨h0, h1, hp⟩
  simp only [LOmegaExpr.hasFreeVar_imp_iff, LOmegaExpr.hasFreeVar_var_iff] at hp
  rcases hp with ((h | h) | h) | h <;> first | exact h0 h | exact h1 h

/-- Peirce's law is realized by `K.cComb` in every `KrivineOCA` model `M`. -/
theorem peirceFormula_realized [DecidableEq B] {K : KrivineOCA.{w}}
    (M : LOmegaModel K.toImplicativeOCA Const) (frakA : LOmegaAssign M) :
    RealizesFormula M frakA K.cComb (peirceFormula Const) := by
  rw [realizesFormula_iff]
  simp only [peirceFormula, LOmegaExpr.eval_all, LOmegaExpr.eval_imp, LOmegaExpr.eval_var]
  refine le_sInf fun v ⟨a, ha⟩ ↦ ha ▸ le_sInf fun u ⟨b, hb⟩ ↦ hb ▸ ?_
  simpa [LOmegaAssign.update_of_ne] using K.cComb_le a b

/-- Peirce's law belongs to `M.theory` for every `KrivineOCA` model `M`. -/
theorem peirceFormula_mem_theory [DecidableEq B] {K : KrivineOCA.{w}}
    (M : LOmegaModel K.toImplicativeOCA Const) :
    ⟨peirceFormula Const, peirceFormula_isClosed Const⟩ ∈ M.theory :=
  ⟨K.cComb, K.cComb_mem, peirceFormula_realized M M.defaultAssign⟩

end LeibnizEqAndTheory

section HigherOrderPeanoArithmetic

/-- Distinguished base kind `I` of higher-order Peano arithmetic `(PA)^ω`. -/
inductive PABaseKind : Type where
  /-- Individual natural-number kind `I`. -/ | nat : PABaseKind
  deriving DecidableEq

/-- Individual kind `I` in `(PA)^ω`. -/
abbrev paNatKind : LOmegaKind PABaseKind := .base PABaseKind.nat

/-- Expression constants of `(PA)^ω`: `0^I` and `succ^{I → I}`. -/
inductive PAConst : LOmegaKind PABaseKind → Type where
  /-- Zero constant `0^I`. -/ | zero : PAConst paNatKind
  /-- Successor constant `succ^{I → I}`. -/ | succ : PAConst (.arr paNatKind paNatKind)

/-- Standard natural-number model of `(PA)^ω` over any `ImplicativeOCA.{w}`. -/
def standardPAModel (A : ImplicativeOCA.{w}) : LOmegaModel A PAConst where
  baseInterp | .nat => ULift.{w} ℕ
  nonemptyBase | .nat => ⟨.up 0⟩
  constInterp := fun {σ} c ↦ match σ, c with
    | _, PAConst.zero => .up 0
    | _, PAConst.succ => fun n ↦ .up (n.down + 1)

/-- The Peano axiom `∀ x^I. (succ x =_I 0) ⇒ ⊥`. -/
def paSuccNeZero : LOmegaFormula PAConst :=
  .all 0 paNatKind
    (.imp (leibnizEq (.app (.const .succ) (.var 0 paNatKind)) (.const .zero)) (botFormula PAConst))
/-- `paSuccNeZero` is closed. -/
lemma paSuccNeZero_isClosed : paSuccNeZero.IsClosed := by
  intro x τ ⟨hne, h⟩; rcases h with h₁ | h₂
  · rw [hasFreeVar_leibnizEq_iff] at h₁; rcases h₁ with h₁ | h₁
    · simp only [LOmegaExpr.hasFreeVar_app_iff, LOmegaExpr.hasFreeVar_const,
        LOmegaExpr.hasFreeVar_var_iff, false_or] at h₁; exact hne h₁
    · simp at h₁
  · exact botFormula_isClosed PAConst x τ h₂

private lemma eval_paSucc_ne_zero (A : ImplicativeOCA.{w})
    (frakA : LOmegaAssign (standardPAModel A)) (s : (standardPAModel A).denote paNatKind) :
    (.app (.const .succ) (.var 0 paNatKind) : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) (frakA.update 0 paNatKind s) ≠
      (.const .zero : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) (frakA.update 0 paNatKind s) := by
  simp only [LOmegaExpr.eval_app, LOmegaExpr.eval_const, LOmegaExpr.eval_var,
    LOmegaAssign.update_self]
  intro h; have h1 : s.down + 1 = 0 := congrArg ULift.down h; omega

/-- Semantic evaluation of `∀ x^I. (succ x =_I 0) ⇒ ⊥` in `standardPAModel A`:
it equals `(⊤ → ⊥) → ⊥`. -/
theorem paSuccNeZero_eval (A : ImplicativeOCA.{w})
    (frakA : LOmegaAssign (standardPAModel A)) :
    paSuccNeZero.eval (standardPAModel A) frakA = A.imp (A.imp ⊤ ⊥) ⊥ := by
  simp only [paSuccNeZero, LOmegaExpr.eval_all, LOmegaExpr.eval_imp, botFormula_eval]
  refine le_antisymm ?_ (le_sInf fun v ⟨s, hs⟩ ↦ ?_)
  · exact sInf_le ⟨.up 0, by rw [eval_leibnizEq_of_ne _ _ (eval_paSucc_ne_zero A frakA (.up 0))]⟩
  · exact hs ▸ by rw [eval_leibnizEq_of_ne _ _ (eval_paSucc_ne_zero A frakA s)]

/-- Combinatory realizer `e (λ^* x. x s)` witnessing `∀ x^I. (succ x =_I 0) ⇒ ⊥`. -/
def eAppSComb (A : ImplicativeOCA.{w}) : A.carrier :=
  A.evalTerm (fun _ ↦ A.kComb) (Term.app (.const A.eComb)
    (A.bracketAbstract (0 : ℕ) (.app (.var 0) (.const A.sComb))))
/-- `eAppSComb A` belongs to `A.filter`. -/
theorem eAppSComb_mem_filter (A : ImplicativeOCA.{w}) : eAppSComb A ∈ A.filter := by
  have ht : (Term.app (.var (0 : ℕ)) (.const A.sComb)).HasConstsIn A.filter :=
    ⟨trivial, A.sComb_mem⟩
  exact A.filter_app A.eComb_mem (evalTerm_mem_filter
    (hasConstsIn_bracketAbstract_filter (A := A.toOCA) (Φ := A.toFilter) 0 ht)
    fun _ _ ↦ A.kComb_mem)
/-- `eAppSComb A` realizes `paSuccNeZero` in `standardPAModel A`. -/
theorem paSuccNeZero_realized (A : ImplicativeOCA.{w})
    (frakA : LOmegaAssign (standardPAModel A)) :
    RealizesFormula (standardPAModel A) frakA (eAppSComb A) paSuccNeZero := by
  rw [realizesFormula_iff, paSuccNeZero_eval]; refine A.adjunctor_le ?_
  have h1 := evalTerm_bracketAbstract_app_le A (0 : ℕ) (.app (.var 0) (.const A.sComb))
    (fun _ ↦ A.kComb) (A.imp ⊤ ⊥)
  simp only [ImplicativeOCA.evalTerm_app, ImplicativeOCA.evalTerm_var,
    ImplicativeOCA.evalTerm_const, Function.update_self] at h1
  exact le_trans h1 (le_trans (A.app_mono_right le_top) (A.halfAdj_app ⊤ ⊥))
/-- `paSuccNeZero` belongs to `(standardPAModel A).theory` for every `ImplicativeOCA` `A`. -/
theorem paSuccNeZero_mem_theory (A : ImplicativeOCA.{w}) :
    ⟨paSuccNeZero, paSuccNeZero_isClosed⟩ ∈ (standardPAModel A).theory :=
  ⟨eAppSComb A, eAppSComb_mem_filter A, paSuccNeZero_realized A (standardPAModel A).defaultAssign⟩

/-- Reflexivity of Leibniz equality over `I`: `∀ x^I. x =_I x`. -/
def paRefl : LOmegaFormula PAConst :=
  .all 0 paNatKind (leibnizEq (.var 0 paNatKind) (.var 0 paNatKind))
/-- `paRefl` is closed. -/
lemma paRefl_isClosed : paRefl.IsClosed := fun _ _ ⟨hne, h⟩ ↦ by
  rw [hasFreeVar_leibnizEq_iff] at h; exact h.elim hne hne
/-- `paRefl` belongs to `(standardPAModel A).theory` for every `ImplicativeOCA` `A`. -/
theorem paRefl_mem_theory (A : ImplicativeOCA.{w}) :
    ⟨paRefl, paRefl_isClosed⟩ ∈ (standardPAModel A).theory :=
  universal_eq_mem_theory (standardPAModel A) [(0, paNatKind)] paRefl_isClosed fun _ ↦ rfl

/-- Injectivity of successor: `∀ x^I y^I. (succ x =_I succ y) ⇒ (x =_I y)`. -/
def paSuccInj : LOmegaFormula PAConst :=
  .all 0 paNatKind (.all 1 paNatKind
    (.imp (leibnizEq (.app (.const .succ) (.var 0 paNatKind))
        (.app (.const .succ) (.var 1 paNatKind)))
      (leibnizEq (.var 0 paNatKind) (.var 1 paNatKind))))

/-- `paSuccInj` is closed. -/
lemma paSuccInj_isClosed : paSuccInj.IsClosed := by
  intro x τ ⟨hne0, hne1, h⟩
  rcases h with h | h <;> rw [hasFreeVar_leibnizEq_iff] at h <;> rcases h with h | h
  · simp only [LOmegaExpr.hasFreeVar_app_iff, LOmegaExpr.hasFreeVar_const,
      LOmegaExpr.hasFreeVar_var_iff, false_or] at h; exact hne0 h
  · simp only [LOmegaExpr.hasFreeVar_app_iff, LOmegaExpr.hasFreeVar_const,
      LOmegaExpr.hasFreeVar_var_iff, false_or] at h; exact hne1 h
  · exact hne0 h
  · exact hne1 h

/-- `eAppIComb A` realizes successor injectivity in `standardPAModel A`. -/
theorem paSuccInj_realized (A : ImplicativeOCA.{w})
    (frakA : LOmegaAssign (standardPAModel A)) :
    RealizesFormula (standardPAModel A) frakA (eAppIComb A) paSuccInj := by
  rw [realizesFormula_iff]; simp only [paSuccInj, LOmegaExpr.eval_all]
  refine le_sInf fun v ⟨m, hm⟩ ↦ hm ▸ le_sInf fun u ⟨n, hn⟩ ↦ ?_
  rw [← hn, LOmegaExpr.eval_imp]
  let frakA' := (frakA.update 0 paNatKind m).update 1 paNatKind n
  have h0 : frakA' paNatKind 0 = m := by
    have hne : ¬ (0 = 1 ∧ paNatKind = paNatKind) := by decide
    change ((frakA.update 0 paNatKind m).update 1 paNatKind n) paNatKind 0 = m
    rw [LOmegaAssign.update_of_ne _ hne n, LOmegaAssign.update_self]
  have h1 : frakA' paNatKind 1 = n := LOmegaAssign.update_self _ _ _ _
  by_cases hmn : m = n
  · have heq1 : (.app (.const .succ) (.var 0 paNatKind) : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' =
        (.app (.const .succ) (.var 1 paNatKind) : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' := by
      simp [LOmegaExpr.eval_app, LOmegaExpr.eval_const, LOmegaExpr.eval_var, h0, h1, hmn]
    have heq2 : (LOmegaExpr.var 0 paNatKind : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' =
        (LOmegaExpr.var 1 paNatKind : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' := by simp [LOmegaExpr.eval_var, h0, h1, hmn]
    rw [eval_leibnizEq_of_eq _ _ heq1, eval_leibnizEq_of_eq _ _ heq2]
    exact eAppIComb_le_imp_self A _
  · have hne1 : (.app (.const .succ) (.var 0 paNatKind) : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' ≠
        (.app (.const .succ) (.var 1 paNatKind) : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' := by
      rw [LOmegaExpr.eval_app, LOmegaExpr.eval_app, LOmegaExpr.eval_const, LOmegaExpr.eval_var,
        LOmegaExpr.eval_var, h0, h1]
      change ULift.up (ULift.down m + 1) ≠ ULift.up (ULift.down n + 1)
      intro h; apply hmn; cases m; cases n
      simp only [ULift.up.injEq, Nat.add_right_cancel_iff] at h; congr
    have hne2 : (LOmegaExpr.var 0 paNatKind : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' ≠
        (LOmegaExpr.var 1 paNatKind : LOmegaExpr PAConst paNatKind).eval
        (standardPAModel A) frakA' := by simp [LOmegaExpr.eval_var, h0, h1, hmn]
    rw [eval_leibnizEq_of_ne _ _ hne1, eval_leibnizEq_of_ne _ _ hne2]
    exact eAppIComb_le_imp_self A (A.imp ⊤ ⊥)

/-- Successor injectivity belongs to `(standardPAModel A).theory` for every `ImplicativeOCA` `A`.
-/
theorem paSuccInj_mem_theory (A : ImplicativeOCA.{w}) :
    ⟨paSuccInj, paSuccInj_isClosed⟩ ∈ (standardPAModel A).theory :=
  ⟨eAppIComb A, eAppIComb_mem_filter A, paSuccInj_realized A (standardPAModel A).defaultAssign⟩

/-- Dedekind natural-number predicate `N(z^I)` with bound variables chosen fresh for `z`. -/
def paNatPred (z : LOmegaExpr PAConst paNatKind) : LOmegaFormula PAConst :=
  let xIdx := z.maxVarIndex; let yIdx := z.maxVarIndex + 1
  .all xIdx (.arr paNatKind .prop) (.imp (.all yIdx paNatKind
      (.imp (.app (.var xIdx (.arr paNatKind .prop)) (.var yIdx paNatKind))
        (.app (.var xIdx (.arr paNatKind .prop)) (.app (.const .succ) (.var yIdx paNatKind)))))
    (.imp (.app (.var xIdx (.arr paNatKind .prop)) (.const .zero))
      (.app (.var xIdx (.arr paNatKind .prop)) z)))

/-- Free-variable characterization of `paNatPred`. -/
lemma hasFreeVar_paNatPred_iff (z : LOmegaExpr PAConst paNatKind)
    (w : ℕ) (σ : LOmegaKind PABaseKind) : (paNatPred z).HasFreeVar w σ ↔ z.HasFreeVar w σ := by
  have hx := LOmegaExpr.not_hasFreeVar_of_maxVarIndex_le z (.arr paNatKind .prop) le_rfl
  constructor
  · intro h
    simp only [paNatPred, LOmegaExpr.hasFreeVar_all_iff, LOmegaExpr.hasFreeVar_imp_iff,
      LOmegaExpr.hasFreeVar_app_iff, LOmegaExpr.hasFreeVar_var_iff,
      LOmegaExpr.hasFreeVar_const] at h
    rcases h with ⟨hnx, ⟨hny, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | false | ⟨rfl, rfl⟩)⟩ |
      ((⟨rfl, rfl⟩ | false) | (⟨rfl, rfl⟩ | hz))⟩
    all_goals first | exact absurd ⟨rfl, rfl⟩ hnx | exact absurd ⟨rfl, rfl⟩ hny |
      contradiction | exact hz
  · intro hz; exact ⟨by rintro ⟨rfl, rfl⟩; exact hx hz, Or.inr (Or.inr (Or.inr hz))⟩

/-- Reflexivity of the Dedekind predicate `∀ x^I. N(x) ⇒ N(x)`. -/
def paNatSelfFormula : LOmegaFormula PAConst :=
  .all 0 paNatKind (.imp (paNatPred (.var 0 paNatKind)) (paNatPred (.var 0 paNatKind)))

/-- `paNatSelfFormula` is closed. -/
lemma paNatSelfFormula_isClosed : paNatSelfFormula.IsClosed := fun _ _ ⟨hne, h⟩ ↦ by
  rcases h with h | h <;> rw [hasFreeVar_paNatPred_iff] at h <;> exact hne h

/-- `∀ x^I. N(x) ⇒ N(x)` is realized by `e (λ^* x. x)` and belongs to `(standardPAModel A).theory`.
-/
theorem paNatSelfFormula_mem_theory (A : ImplicativeOCA.{w}) :
    ⟨paNatSelfFormula, paNatSelfFormula_isClosed⟩ ∈ (standardPAModel A).theory := by
  refine ⟨eAppIComb A, eAppIComb_mem_filter A, ?_⟩; rw [LOmegaExpr.evalClosed]
  simp only [paNatSelfFormula, LOmegaExpr.eval_all, LOmegaExpr.eval_imp]
  exact le_sInf fun v ⟨s, hs⟩ ↦ hs ▸ eAppIComb_le_imp_self A _

/-- Relativized induction principle for `(PA)^ω`:
`∀ x^{I → o}. (∀ y^I. x y ⇒ x (succ y)) ⇒ x 0 ⇒ ∀ z^I. N(z) ⇒ x z`. -/
def paRelativizedInduction : LOmegaFormula PAConst :=
  .all 0 (.arr paNatKind .prop) (.imp (.all 1 paNatKind
      (.imp (.app (.var 0 (.arr paNatKind .prop)) (.var 1 paNatKind))
        (.app (.var 0 (.arr paNatKind .prop)) (.app (.const .succ) (.var 1 paNatKind)))))
    (.imp (.app (.var 0 (.arr paNatKind .prop)) (.const .zero)) (.all 2 paNatKind
      (.imp (paNatPred (.var 2 paNatKind))
        (.app (.var 0 (.arr paNatKind .prop)) (.var 2 paNatKind))))))

/-- `paRelativizedInduction` is closed. -/
lemma paRelativizedInduction_isClosed : paRelativizedInduction.IsClosed := by
  intro x τ ⟨hne0, h⟩
  rcases h with ⟨hne1, h⟩ | h
  · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | false | ⟨rfl, rfl⟩) <;>
      first | exact hne0 ⟨rfl, rfl⟩ | exact hne1 ⟨rfl, rfl⟩ | contradiction
  · rcases h with (⟨rfl, rfl⟩ | false) | ⟨hne2, h⟩
    · exact hne0 ⟨rfl, rfl⟩
    · contradiction
    · rcases h with h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hasFreeVar_paNatPred_iff] at h; exact hne2 h
      · exact hne0 ⟨rfl, rfl⟩
      · exact hne2 ⟨rfl, rfl⟩

/-- Formal `LOmegaDeriv` derivation of relativized induction `paRelativizedInduction`. -/
theorem paRelativizedInduction_deriv (A : ImplicativeOCA.{w}) :
    ∃ p : Term A.carrier ℕ, LOmegaDeriv A [] p paRelativizedInduction := by
  let xVar : LOmegaExpr PAConst (.arr paNatKind .prop) := .var 0 (.arr paNatKind .prop)
  let stepF : LOmegaFormula PAConst := .all 1 paNatKind (.imp (.app xVar (.var 1 paNatKind))
    (.app xVar (.app (.const .succ) (.var 1 paNatKind))))
  let stepF' : LOmegaFormula PAConst := .all 4 paNatKind (.imp (.app xVar (.var 4 paNatKind))
    (.app xVar (.app (.const .succ) (.var 4 paNatKind))))
  let zeroF : LOmegaFormula PAConst := .app xVar (.const .zero)
  let natF : LOmegaFormula PAConst := paNatPred (.var 2 paNatKind)
  let ctx : LOmegaContext ℕ PAConst := [(0, stepF), (1, zeroF), (2, natF)]
  have hinst : LOmegaDeriv A ctx (.var 2)
      (.imp stepF' (.imp zeroF (.app xVar (.var 2 paNatKind)))) := by
    have hel := LOmegaDeriv.allElim xVar
      (LOmegaDeriv.ax (A := A) (Γ := ctx) (x := 2) (F := natF) (by simp [ctx]))
    simp only [LOmegaExpr.maxVarIndex] at hel
    have hsub : (LOmegaExpr.imp (.all (2 + 1 + 1) paNatKind
        (.imp (.app (.var (2 + 1) (.arr paNatKind .prop)) (.var (2 + 1 + 1) paNatKind))
          (.app (.var (2 + 1) (.arr paNatKind .prop))
            (.app (.const .succ) (.var (2 + 1 + 1) paNatKind)))))
        (.imp (.app (.var (2 + 1) (.arr paNatKind .prop)) (.const .zero))
          (.app (.var (2 + 1) (.arr paNatKind .prop)) (.var 2 paNatKind)))).subst
        (2 + 1) (.arr paNatKind .prop) xVar =
        .imp stepF' (.imp zeroF (.app xVar (.var 2 paNatKind))) := by
      simp [stepF', zeroF, xVar, LOmegaExpr.subst_all_of_not_mem, LOmegaExpr.subst_var_of_ne]
    rwa [hsub] at hel
  have hstep1 : LOmegaDeriv A ctx (.var 0) (.imp (.app xVar (.var 4 paNatKind))
      (.app xVar (.app (.const .succ) (.var 4 paNatKind)))) := by
    have hel := LOmegaDeriv.allElim (.var 4 paNatKind)
      (LOmegaDeriv.ax (A := A) (Γ := ctx) (x := 0) (F := stepF) (by simp [ctx]))
    have hsub : (LOmegaExpr.imp (.app xVar (.var 1 paNatKind))
        (.app xVar (.app (.const .succ) (.var 1 paNatKind)))).subst 1 paNatKind (.var 4 paNatKind) =
        (.imp (.app xVar (.var 4 paNatKind))
          (.app xVar (.app (.const .succ) (.var 4 paNatKind)))) := by
      simp [xVar, LOmegaExpr.subst_var_of_ne]
    rwa [hsub] at hel
  have hstep' : LOmegaDeriv A ctx (.var 0) stepF' := by
    refine LOmegaDeriv.allIntro (fun d hd ↦ ?_) hstep1
    simp only [ctx, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [stepF, xVar]
    · simp [zeroF, xVar]
    · rw [hasFreeVar_paNatPred_iff]; simp
  have hconc := LOmegaDeriv.impElim (LOmegaDeriv.impElim hinst hstep')
    (LOmegaDeriv.ax (A := A) (Γ := ctx) (x := 1) (F := zeroF) (by simp [ctx]))
  refine ⟨_, LOmegaDeriv.allIntro (fun _ hd ↦ by simp at hd)
    (LOmegaDeriv.impIntro (by simp) (LOmegaDeriv.impIntro (by simp)
      (LOmegaDeriv.allIntro (fun d hd ↦ ?_) (LOmegaDeriv.impIntro (by simp) hconc))))⟩
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> simp

/-- Relativized induction belongs to `(standardPAModel A).theory` for every `ImplicativeOCA` `A`.
-/
theorem paRelativizedInduction_mem_theory (A : ImplicativeOCA.{w}) :
    ⟨paRelativizedInduction, paRelativizedInduction_isClosed⟩ ∈ (standardPAModel A).theory := by
  obtain ⟨_, hd⟩ := paRelativizedInduction_deriv A
  exact hd.closed_mem_theory (standardPAModel A) paRelativizedInduction_isClosed

end HigherOrderPeanoArithmetic

section ConcreteWitnessesAndSharpness

/-- Non-vacuity on `K := KrivineOCA.ofCompleteBooleanAlgebra Bool`: `botFormula` is NOT in
`(standardPAModel K.toImplicativeOCA).theory`. -/
theorem botFormula_not_mem_theory_bool :
    let K := KrivineOCA.ofCompleteBooleanAlgebra Bool
    ⟨botFormula PAConst, botFormula_isClosed PAConst⟩ ∉
      (standardPAModel K.toImplicativeOCA).theory := by
  intro K ⟨a, ha, hle⟩
  have ha' : (a : Bool) = ⊤ := by
    simpa only [K, KrivineOCA.ofCompleteBooleanAlgebra_filter, Set.mem_singleton_iff] using ha
  have hbot : (botFormula PAConst).evalClosed (standardPAModel K.toImplicativeOCA) = (⊥ : Bool) :=
    botFormula_eval (standardPAModel K.toImplicativeOCA) _
  rw [ha', hbot] at hle; exact Bool.false_ne_true (Bool.eq_true_of_true_le hle)

/-- Joint consistency and non-triviality witness on `Bool`: `botFormula` is excluded from
`theory`, while Peano axioms, relativized induction, and Peirce's law all belong to `theory`. -/
theorem peano_and_peirce_mem_theory_bool :
    let K := KrivineOCA.ofCompleteBooleanAlgebra Bool
    let M := standardPAModel K.toImplicativeOCA
    ⟨botFormula PAConst, botFormula_isClosed PAConst⟩ ∉ M.theory ∧
      ⟨paRefl, paRefl_isClosed⟩ ∈ M.theory ∧ ⟨paSuccNeZero, paSuccNeZero_isClosed⟩ ∈ M.theory ∧
      ⟨paSuccInj, paSuccInj_isClosed⟩ ∈ M.theory ∧
      ⟨paNatSelfFormula, paNatSelfFormula_isClosed⟩ ∈ M.theory ∧
      ⟨paRelativizedInduction, paRelativizedInduction_isClosed⟩ ∈ M.theory ∧
      ⟨peirceFormula PAConst, peirceFormula_isClosed PAConst⟩ ∈ M.theory :=
  ⟨botFormula_not_mem_theory_bool, paRefl_mem_theory _, paSuccNeZero_mem_theory _,
    paSuccInj_mem_theory _, paNatSelfFormula_mem_theory _, paRelativizedInduction_mem_theory _,
    peirceFormula_mem_theory _⟩

/-- Sharpness witness showing `paSuccNeZero` depends on the standard interpretation: on a
degenerate model with singleton `I` and `succ 0 = 0`, `paSuccNeZero` fails over `Bool`. -/
theorem exists_nonstandard_pa_model_not_succ_ne_zero :
    ∃ (K : KrivineOCA.{0}) (M : LOmegaModel K.toImplicativeOCA PAConst),
      ⟨paSuccNeZero, paSuccNeZero_isClosed⟩ ∉ M.theory := by
  let K := KrivineOCA.ofCompleteBooleanAlgebra Bool
  let M : LOmegaModel K.toImplicativeOCA PAConst :=
    { baseInterp := fun _ ↦ Unit, nonemptyBase := fun _ ↦ ⟨()⟩
      constInterp := fun {σ} c ↦ match σ, c with
        | _, PAConst.zero => () | _, PAConst.succ => fun _ ↦ () }
  refine ⟨K, M, ?_⟩; rintro ⟨a, ha, hle⟩
  have ha' : (a : Bool) = ⊤ := by
    simpa only [K, KrivineOCA.ofCompleteBooleanAlgebra_filter, Set.mem_singleton_iff] using ha
  have hle' := le_trans hle (sInf_le ⟨(), rfl⟩); rw [ha'] at hle'
  have he : (eAppIComb K.toImplicativeOCA : Bool) = ⊤ := by
    simpa only [K, KrivineOCA.ofCompleteBooleanAlgebra_filter, Set.mem_singleton_iff] using
      eAppIComb_mem_filter K.toImplicativeOCA
  have heq := leibnizEq_realized M (M.defaultAssign.update 0 paNatKind ())
    (m₁ := .app (.const .succ) (.var 0 paNatKind)) (m₂ := .const .zero) (by rfl)
  rw [realizesFormula_iff, he] at heq
  have heq_eval : (leibnizEq (.app (.const .succ) (.var 0 paNatKind)) (.const .zero)).eval M
      (M.defaultAssign.update 0 paNatKind ()) = (⊤ : Bool) := le_antisymm le_top heq
  change (⊤ : Bool) ≤ K.toImplicativeOCA.imp _ _ at hle'
  rw [heq_eval, botFormula_eval] at hle'
  have hle'' : (⊤ : Bool) ≤ (⊤ ⇨ ⊥ : Bool) := hle'
  exact Bool.false_ne_true (Bool.eq_true_of_true_le (by simpa using hle''))

end ConcreteWitnessesAndSharpness

end Papers.arxiv_1410_5034
