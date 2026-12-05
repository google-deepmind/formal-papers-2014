module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Order

/-!
# Ordered Combinatory Algebras and Combinatory Completeness (`arXiv:1410.5034v1`)

Formalization of Section 3.1 (Ordered combinatory algebras) of
Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and Alexandre Miquel,
*Ordered combinatory algebras and realizability* (`main.tex`,
`arXiv:1410.5034v1`).

## Main declarations

- **Ordered combinatory algebras & filters**: `OrderedCombinatoryAlgebra`,
  `Filter`, `MemAppClosure`, `OrderedCombinatoryAlgebra.appClosure`,
  `OrderedCombinatoryAlgebra.appClosure_subset_filter`, `OrderedCombinatoryAlgebra.filterClosure`.
- **Term algebra, preorder, quotient & combinatory completeness**: `Term`, `Term.vars`,
  `Term.HasConstsIn`, `Term.subst`, `Term.substEnv`, `Term.eval`, `TermLe`, `TermLe.eval_le`,
  `termLe_const_iff`, `TermEquiv`, `termSetoid`, `TermQuot`, `termQuotOCA`, `TermQuot.embed`,
  `bracketAbstract`, `termLe_app_bracketAbstract`, `not_mem_vars_bracketAbstract`,
  `vars_bracketAbstract_subset`, `hasConstsIn_bracketAbstract`,
  `hasConstsIn_bracketAbstract_filter`, `eval_bracketAbstract_app_le`,
  `termQuot_app_mk_bracketAbstract`, `termQuot_combinatory_completeness`,
  `exists_termEquiv_not_bracketAbstract`.
- **Standard combinators**: `bComb`, `iComb`, `flipComb`, `wComb`, `tComb`, `fComb`, `pairComb`,
  `fstComb`, `sndComb`, `aComb`, `dComb`, filter membership and reduction inequalities, plus
  `exists_pairComb_not_flip`.

## Source correspondence

Corresponds to Section 3.1 of `main.tex` (`arXiv:1410.5034v1`):

- Definition 3.1, Remark 3.2 (ordered combinatory algebras and filters):
  `OrderedCombinatoryAlgebra`, `Filter`, `MemAppClosure`,
  `OrderedCombinatoryAlgebra.appClosure`, `OrderedCombinatoryAlgebra.appClosure_subset_filter`.
- Definition 3.3 (terms, preorder extension, quotient OCA): `Term`, `Term.vars`,
  `Term.HasConstsIn`, `Term.subst`, `Term.substEnv`, `Term.eval`, `TermLe`, `TermLe.eval_le`,
  `termLe_const_iff`, `TermEquiv`, `termSetoid`, `TermQuot`, `termQuotOCA`, `TermQuot.embed`.
- Theorem 3.4 (combinatory completeness): `bracketAbstract`,
  `termLe_app_bracketAbstract`, `not_mem_vars_bracketAbstract`, `vars_bracketAbstract_subset`,
  `hasConstsIn_bracketAbstract`, `hasConstsIn_bracketAbstract_filter`,
  `eval_bracketAbstract_app_le`, `termQuot_app_mk_bracketAbstract`,
  `termQuot_combinatory_completeness`.
- Definition 3.5, Lemma 3.6 (standard combinators): `bComb`, `iComb`,
  `flipComb`, `wComb`, `tComb`, `fComb`, `pairComb`, `fstComb`, `sndComb`, `aComb`, `dComb`,
  filter-membership theorems, and `bComb_app`, `iComb_app`, `flipComb_app`, `wComb_app`,
  `tComb_app`, `fComb_app`, `pairComb_app`, `fstComb_pair`, `sndComb_pair`, `aComb_app_le`,
  `aComb_app`, `dComb_app`.

## Formalization notes

- In Definition 3.5, $\mathsf{c}$ is printed as
  $\lambda^* x \lambda^* y \lambda^* z (z x y)$ (the same term as $\mathsf{p}$), whereas
  $\mathsf{c} a b c \le a c b$ in Lemma 3.6 requires Curry's flipping combinator
  $\lambda^* x \lambda^* y \lambda^* z (x z y)$. Here `flipComb` implements the intended
  combinator (`flipComb_app`), `pairComb` implements $\lambda^* x \lambda^* y \lambda^* z (z x y)$,
  and `exists_pairComb_not_flip` gives a counterexample on the free SK ordered combinatory algebra.
- In Theorem 3.4, $\lambda^* y$ is stated on the quotient $A[\mathcal{V}]$ while
  its recursive formula is defined on raw terms $A(\mathcal{V})$. The raw recursion does not
  preserve $\equiv_R$ in general (`exists_termEquiv_not_bracketAbstract`), though combinatory
  completeness still holds on `TermQuot A V` (`termQuot_app_mk_bracketAbstract`,
  `termQuot_combinatory_completeness`). See `Papers/arxiv-1410.5034/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u v

section OrderedCombinatoryAlgebras

/-- An ordered combinatory algebra ($\mathrm{OCA}$) consists of a partially ordered carrier
`carrier` equipped with a monotone binary application `app` and combinators `kComb` and `sComb`
satisfying `app (app kComb a) b ≤ a` and `app (app (app sComb a) b) c ≤ app (app a c) (app b c)`.
-/
structure OrderedCombinatoryAlgebra : Type (u + 1) where
  /-- The underlying carrier type of elements. -/
  carrier : Type u
  /-- Partial order on the carrier. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Monotone binary application operation. -/
  app : carrier → carrier → carrier
  /-- Monotonicity of `app` in both arguments. -/
  app_mono : ∀ ⦃a₁ a₂ b₁ b₂ : carrier⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → app a₁ b₁ ≤ app a₂ b₂
  /-- Distinguished constant combinator $\mathsf{k}$. -/
  kComb : carrier
  /-- Distinguished substitution combinator $\mathsf{s}$. -/
  sComb : carrier
  /-- Reduction inequality $\mathsf{k} a b \le a$. -/
  kComb_app : ∀ a b : carrier, app (app kComb a) b ≤ a
  /-- Reduction inequality $\mathsf{s} a b c \le a c (b c)$. -/
  sComb_app : ∀ a b c : carrier, app (app (app sComb a) b) c ≤ app (app a c) (app b c)

attribute [scoped instance] OrderedCombinatoryAlgebra.instPartialOrder

namespace OrderedCombinatoryAlgebra
variable (A : OrderedCombinatoryAlgebra.{u})
lemma app_mono_left {a₁ a₂ b : A.carrier} (h : a₁ ≤ a₂) : A.app a₁ b ≤ A.app a₂ b :=
  A.app_mono h le_rfl
lemma app_mono_right {a b₁ b₂ : A.carrier} (h : b₁ ≤ b₂) : A.app a b₁ ≤ A.app a b₂ :=
  A.app_mono le_rfl h

end OrderedCombinatoryAlgebra

/-- A filter in an ordered combinatory algebra `A` is a subset `carrier : Set A.carrier` containing
`A.kComb` and `A.sComb` and closed under `A.app`. -/
@[ext]
structure Filter (A : OrderedCombinatoryAlgebra.{u}) : Type u where
  /-- The underlying subset of elements belonging to the filter. -/
  carrier : Set A.carrier
  /-- The combinator `A.kComb` belongs to the filter. -/
  kComb_mem : A.kComb ∈ carrier
  /-- The combinator `A.sComb` belongs to the filter. -/
  sComb_mem : A.sComb ∈ carrier
  /-- The filter is closed under `A.app`. -/
  app_mem : ∀ ⦃a b : A.carrier⦄, a ∈ carrier → b ∈ carrier → A.app a b ∈ carrier

namespace Filter
variable {A : OrderedCombinatoryAlgebra.{u}}

/-- Views a `Filter A` as a subset of `A.carrier`. -/
instance instSetLike : SetLike (Filter A) A.carrier where
  coe Φ := Φ.carrier
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

@[simp] lemma mem_carrier {Φ : Filter A} {a : A.carrier} : a ∈ Φ.carrier ↔ a ∈ Φ := Iff.rfl
@[simp, grind =] lemma mem_mk {S : Set A.carrier} {hk : A.kComb ∈ S} {hs : A.sComb ∈ S}
    {happ : ∀ ⦃a b : A.carrier⦄, a ∈ S → b ∈ S → A.app a b ∈ S} {a : A.carrier} :
    a ∈ (⟨S, hk, hs, happ⟩ : Filter A) ↔ a ∈ S := Iff.rfl
@[simp] lemma mem_kComb (Φ : Filter A) : A.kComb ∈ Φ := Φ.kComb_mem
@[simp] lemma mem_sComb (Φ : Filter A) : A.sComb ∈ Φ := Φ.sComb_mem
lemma mem_app {Φ : Filter A} {a b : A.carrier} (ha : a ∈ Φ) (hb : b ∈ Φ) : A.app a b ∈ Φ :=
  Φ.app_mem ha hb

end Filter

/-- Inductive predicate characterizing membership in the closure of `X ∪ {A.kComb, A.sComb}` under
application `A.app`. -/
inductive MemAppClosure (A : OrderedCombinatoryAlgebra.{u}) (X : Set A.carrier) :
    A.carrier → Prop where
  /-- Every element of `X` lies in the closure. -/
  | of_mem {a : A.carrier} (ha : a ∈ X) : MemAppClosure A X a
  /-- `A.kComb` lies in the closure. -/
  | kComb : MemAppClosure A X A.kComb
  /-- `A.sComb` lies in the closure. -/
  | sComb : MemAppClosure A X A.sComb
  /-- The closure is closed under `A.app`. -/
  | app {a b : A.carrier} (ha : MemAppClosure A X a) (hb : MemAppClosure A X b) :
      MemAppClosure A X (A.app a b)

namespace OrderedCombinatoryAlgebra
variable (A : OrderedCombinatoryAlgebra.{u})

/-- The closure of `X ∪ {A.kComb, A.sComb}` under `A.app`, as a subset of `A.carrier`. -/
def appClosure (X : Set A.carrier) : Set A.carrier := {a : A.carrier | MemAppClosure A X a}

/-- Definitional expansion of `appClosure`. -/
lemma appClosure_def (X : Set A.carrier) :
    A.appClosure X = {a : A.carrier | MemAppClosure A X a} := rfl
lemma mem_appClosure_iff {X : Set A.carrier} {a : A.carrier} :
    a ∈ A.appClosure X ↔ MemAppClosure A X a := Iff.rfl
lemma subset_appClosure (X : Set A.carrier) : X ⊆ A.appClosure X :=
  fun _ ha ↦ MemAppClosure.of_mem ha
@[simp] lemma kComb_mem_appClosure (X : Set A.carrier) : A.kComb ∈ A.appClosure X :=
  MemAppClosure.kComb
@[simp] lemma sComb_mem_appClosure (X : Set A.carrier) : A.sComb ∈ A.appClosure X :=
  MemAppClosure.sComb
lemma app_mem_appClosure {X : Set A.carrier} {a b : A.carrier} (ha : a ∈ A.appClosure X)
    (hb : b ∈ A.appClosure X) : A.app a b ∈ A.appClosure X := MemAppClosure.app ha hb

/-- The filter generated by a subset `X : Set A.carrier`, with carrier `A.appClosure X`. -/
def filterClosure (X : Set A.carrier) : Filter A where
  carrier := A.appClosure X
  kComb_mem := A.kComb_mem_appClosure X
  sComb_mem := A.sComb_mem_appClosure X
  app_mem _ _ ha hb := A.app_mem_appClosure ha hb

/-- Definitional expansion of `filterClosure`. -/
lemma filterClosure_def (X : Set A.carrier) :
    (A.filterClosure X : Set A.carrier) = A.appClosure X := rfl
@[simp, grind =] lemma mem_filterClosure_iff {X : Set A.carrier} {a : A.carrier} :
    a ∈ A.filterClosure X ↔ a ∈ A.appClosure X := Iff.rfl

/-- For any filter `Φ : Filter A` and any subset `X ⊆ Φ`, `A.appClosure X ⊆ Φ`. -/
theorem appClosure_subset_filter {X : Set A.carrier} {Φ : Filter A} (hX : X ⊆ Φ) :
    A.appClosure X ⊆ Φ := by
  intro a ha
  induction ha with
  | of_mem hx => exact hX hx
  | kComb => exact Φ.kComb_mem
  | sComb => exact Φ.sComb_mem
  | app _ _ iha ihb => exact Φ.app_mem iha ihb

@[simp] lemma appClosure_filter (Φ : Filter A) : A.appClosure Φ = Φ :=
  Set.Subset.antisymm (A.appClosure_subset_filter Set.Subset.rfl) (A.subset_appClosure Φ)

end OrderedCombinatoryAlgebra

end OrderedCombinatoryAlgebras

section TermsAndCompleteness

/-- Applicative terms built from constants in `A`, variables in `V`, and binary application. -/
inductive Term (A : Type u) (V : Type v) : Type (max u v) where
  /-- Constant element from `A`. -/
  | const : A → Term A V
  /-- Variable from `V`. -/
  | var : V → Term A V
  /-- Formal binary application `p · q`. -/
  | app : Term A V → Term A V → Term A V
  deriving Repr, DecidableEq

namespace Term

/-- Finite set of variables occurring in a term `t : Term A V`. -/
def vars {A : Type u} {V : Type v} [DecidableEq V] : Term A V → Finset V
  | .const _ => ∅
  | .var x => {x}
  | .app p q => p.vars ∪ q.vars

@[simp, grind =] lemma vars_const {A : Type u} {V : Type v} [DecidableEq V] (a : A) :
    (Term.const a : Term A V).vars = ∅ := rfl
@[simp, grind =] lemma vars_var {A : Type u} {V : Type v} [DecidableEq V] (x : V) :
    (Term.var x : Term A V).vars = {x} := rfl
@[simp, grind =] lemma vars_app {A : Type u} {V : Type v} [DecidableEq V] (p q : Term A V) :
    (Term.app p q).vars = p.vars ∪ q.vars := rfl

/-- Predicate stating that every constant occurring in a term lies in `X : Set A`. -/
def HasConstsIn {A : Type u} {V : Type v} (X : Set A) : Term A V → Prop
  | .const a => a ∈ X
  | .var _ => True
  | .app p q => p.HasConstsIn X ∧ q.HasConstsIn X

@[simp, grind =] lemma hasConstsIn_const {A : Type u} {V : Type v} {X : Set A} (a : A) :
    (Term.const a : Term A V).HasConstsIn X ↔ a ∈ X := Iff.rfl
@[simp] lemma hasConstsIn_var {A : Type u} {V : Type v} {X : Set A} (x : V) :
    (Term.var x : Term A V).HasConstsIn X := trivial
@[simp, grind =] lemma hasConstsIn_app {A : Type u} {V : Type v} {X : Set A} (p q : Term A V) :
    (Term.app p q).HasConstsIn X ↔ p.HasConstsIn X ∧ q.HasConstsIn X := Iff.rfl

lemma HasConstsIn.mono {A : Type u} {V : Type v} {X Y : Set A} (hXY : X ⊆ Y) {t : Term A V}
    (ht : t.HasConstsIn X) : t.HasConstsIn Y := by
  induction t with
  | const _ => exact hXY ht
  | var _ => trivial
  | app _ _ ihp ihq => exact ⟨ihp ht.1, ihq ht.2⟩

/-- Capture-avoiding single-variable substitution `t.subst y u` (`t{y := u}`) in `Term A V`. -/
def subst {A : Type u} {V : Type v} [DecidableEq V] : Term A V → V → Term A V → Term A V
  | .const a, _, _ => .const a
  | .var x, y, u => if x = y then u else .var x
  | .app p q, y, u => .app (p.subst y u) (q.subst y u)

@[simp, grind =] lemma subst_const {A : Type u} {V : Type v} [DecidableEq V] (y : V)
    (u : Term A V) (a : A) : (Term.const a : Term A V).subst y u = .const a := rfl
@[simp, grind =] lemma subst_var {A : Type u} {V : Type v} [DecidableEq V] (y : V) (u : Term A V)
    (x : V) : (Term.var x : Term A V).subst y u = if x = y then u else .var x := rfl
@[grind =] lemma subst_var_self {A : Type u} {V : Type v} [DecidableEq V] (y : V)
    (u : Term A V) : (Term.var y : Term A V).subst y u = u := by simp
@[grind =] lemma subst_var_of_ne {A : Type u} {V : Type v} [DecidableEq V] {x y : V}
    (h : x ≠ y) (u : Term A V) : (Term.var x : Term A V).subst y u = .var x := by simp [h]
@[simp, grind =] lemma subst_app {A : Type u} {V : Type v} [DecidableEq V] (y : V)
    (u p q : Term A V) : (Term.app p q).subst y u = .app (p.subst y u) (q.subst y u) := rfl

lemma subst_eq_self_of_not_mem_vars {A : Type u} {V : Type v} [DecidableEq V] {y : V}
    (u : Term A V) {t : Term A V} (hy : y ∉ t.vars) : t.subst y u = t := by
  induction t with
  | const _ => rfl
  | var x => exact subst_var_of_ne (fun h ↦ hy (by simp [h])) u
  | app _ _ ihp ihq =>
    simp only [vars_app, Finset.mem_union, not_or] at hy
    simp [ihp hy.1, ihq hy.2]

/-- Simultaneous variable substitution `substEnv ρ t` replacing each variable `x` by `ρ x`. -/
def substEnv {A : Type u} {V : Type v} (ρ : V → Term A V) : Term A V → Term A V
  | .const a => .const a
  | .var x => ρ x
  | .app p q => .app (p.substEnv ρ) (q.substEnv ρ)

@[simp, grind =] lemma substEnv_const {A : Type u} {V : Type v} (ρ : V → Term A V) (a : A) :
    (Term.const a : Term A V).substEnv ρ = .const a := rfl
@[simp, grind =] lemma substEnv_var {A : Type u} {V : Type v} (ρ : V → Term A V) (x : V) :
    (Term.var x : Term A V).substEnv ρ = ρ x := rfl
@[simp, grind =] lemma substEnv_app {A : Type u} {V : Type v} (ρ : V → Term A V)
    (p q : Term A V) : (Term.app p q).substEnv ρ = .app (p.substEnv ρ) (q.substEnv ρ) := rfl

/-- Evaluates a term `t : Term A.carrier V` in an ordered combinatory algebra `A` under variable
assignment `ρ : V → A.carrier`. -/
def eval (A : OrderedCombinatoryAlgebra.{u}) {V : Type v} (ρ : V → A.carrier) :
    Term A.carrier V → A.carrier
  | .const a => a
  | .var x => ρ x
  | .app p q => A.app (p.eval A ρ) (q.eval A ρ)

@[simp, grind =] lemma eval_const (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (ρ : V → A.carrier) (a : A.carrier) : (Term.const a : Term A.carrier V).eval A ρ = a := rfl
@[simp, grind =] lemma eval_var (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (ρ : V → A.carrier) (x : V) : (Term.var x : Term A.carrier V).eval A ρ = ρ x := rfl
@[simp, grind =] lemma eval_app (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (ρ : V → A.carrier) (p q : Term A.carrier V) :
    (Term.app p q).eval A ρ = A.app (p.eval A ρ) (q.eval A ρ) := rfl

@[simp, grind =] lemma eval_subst (A : OrderedCombinatoryAlgebra.{u}) {V : Type v} [DecidableEq V]
    (ρ : V → A.carrier) (y : V) (u t : Term A.carrier V) :
    (t.subst y u).eval A ρ = t.eval A (Function.update ρ y (u.eval A ρ)) := by
  induction t with
  | const _ => rfl
  | var x =>
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | app _ _ ihp ihq => simp [ihp, ihq]

@[simp, grind =] lemma eval_substEnv (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (ρ : V → A.carrier) (σ : V → Term A.carrier V) (t : Term A.carrier V) :
    (t.substEnv σ).eval A ρ = t.eval A (fun x ↦ (σ x).eval A ρ) := by
  induction t with
  | const _ => rfl
  | var _ => rfl
  | app _ _ ihp ihq => simp [ihp, ihq]

lemma eval_mem_filter {A : OrderedCombinatoryAlgebra.{u}} {V : Type v} [DecidableEq V]
    {Φ : Filter A} {t : Term A.carrier V} (ht : t.HasConstsIn Φ) {ρ : V → A.carrier}
    (hρ : ∀ x ∈ t.vars, ρ x ∈ Φ) : t.eval A ρ ∈ Φ := by
  induction t with
  | const _ => exact ht
  | var x => exact hρ x (Finset.mem_singleton_self x)
  | app _ _ ihp ihq =>
    simp only [hasConstsIn_app, vars_app, Finset.mem_union] at ht hρ
    exact Φ.app_mem (ihp ht.1 fun x hx ↦ hρ x (Or.inl hx)) (ihq ht.2 fun x hx ↦ hρ x (Or.inr hx))

end Term

/-- Preorder extension `TermLe A` on `Term A.carrier V` generated by the partial order of `A`,
compatibility with constant application, monotonicity of formal application, and the $\mathsf{k}$
and $\mathsf{s}$ reduction axioms. -/
inductive TermLe (A : OrderedCombinatoryAlgebra.{u}) {V : Type v} :
    Term A.carrier V → Term A.carrier V → Prop where
  /-- Reflexivity of `TermLe`. -/
  | refl (p : Term A.carrier V) : TermLe A p p
  /-- Transitivity of `TermLe`. -/
  | trans {p q r : Term A.carrier V} : TermLe A p q → TermLe A q r → TermLe A p r
  /-- Lifts the order `a ≤ b` on `A.carrier` to constant terms. -/
  | of_le {a b : A.carrier} : a ≤ b → TermLe A (.const a) (.const b)
  /-- Identifies formal application of constants with `A.app` (upper direction). -/
  | of_app_const (a b : A.carrier) : TermLe A (.app (.const a) (.const b)) (.const (A.app a b))
  /-- Identifies formal application of constants with `A.app` (lower direction). -/
  | of_const_app (a b : A.carrier) : TermLe A (.const (A.app a b)) (.app (.const a) (.const b))
  /-- Monotonicity of formal application in both arguments. -/
  | app_mono {p₁ p₂ q₁ q₂ : Term A.carrier V} :
      TermLe A p₁ p₂ → TermLe A q₁ q₂ → TermLe A (.app p₁ q₁) (.app p₂ q₂)
  /-- Formal constant combinator reduction $\mathsf{k} p q \le p$. -/
  | kComb (p q : Term A.carrier V) : TermLe A (.app (.app (.const A.kComb) p) q) p
  /-- Formal substitution combinator reduction $\mathsf{s} p q r \le p r (q r)$. -/
  | sComb (p q r : Term A.carrier V) :
      TermLe A (.app (.app (.app (.const A.sComb) p) q) r) (.app (.app p r) (.app q r))

namespace TermLe
variable {A : OrderedCombinatoryAlgebra.{u}} {V : Type v}

lemma app_mono_left {p₁ p₂ q : Term A.carrier V} (hp : TermLe A p₁ p₂) :
    TermLe A (.app p₁ q) (.app p₂ q) := TermLe.app_mono hp (TermLe.refl q)
lemma app_mono_right {p q₁ q₂ : Term A.carrier V} (hq : TermLe A q₁ q₂) :
    TermLe A (.app p q₁) (.app p q₂) := TermLe.app_mono (TermLe.refl p) hq

lemma subst [DecidableEq V] {p q : Term A.carrier V} (y : V) (u : Term A.carrier V)
    (h : TermLe A p q) : TermLe A (p.subst y u) (q.subst y u) := by
  induction h with
  | refl _ => exact TermLe.refl _
  | trans _ _ ih₁ ih₂ => exact TermLe.trans ih₁ ih₂
  | of_le hab => exact TermLe.of_le hab
  | of_app_const a b => exact TermLe.of_app_const a b
  | of_const_app a b => exact TermLe.of_const_app a b
  | app_mono _ _ ihp ihq => exact TermLe.app_mono ihp ihq
  | kComb p q => exact TermLe.kComb (p.subst y u) (q.subst y u)
  | sComb p q r => exact TermLe.sComb (p.subst y u) (q.subst y u) (r.subst y u)

lemma substEnv {p q : Term A.carrier V} (σ : V → Term A.carrier V) (h : TermLe A p q) :
    TermLe A (p.substEnv σ) (q.substEnv σ) := by
  induction h with
  | refl _ => exact TermLe.refl _
  | trans _ _ ih₁ ih₂ => exact TermLe.trans ih₁ ih₂
  | of_le hab => exact TermLe.of_le hab
  | of_app_const a b => exact TermLe.of_app_const a b
  | of_const_app a b => exact TermLe.of_const_app a b
  | app_mono _ _ ihp ihq => exact TermLe.app_mono ihp ihq
  | kComb p q => exact TermLe.kComb (p.substEnv σ) (q.substEnv σ)
  | sComb p q r => exact TermLe.sComb (p.substEnv σ) (q.substEnv σ) (r.substEnv σ)

/-- Soundness of `TermLe`: every derivation `TermLe A p q` implies `p.eval A ρ ≤ q.eval A ρ` for
every variable assignment `ρ : V → A.carrier`. -/
theorem eval_le {p q : Term A.carrier V} (h : TermLe A p q) (ρ : V → A.carrier) :
    p.eval A ρ ≤ q.eval A ρ := by
  induction h with
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact le_trans ih₁ ih₂
  | of_le hab => exact hab
  | of_app_const _ _ => exact le_rfl
  | of_const_app _ _ => exact le_rfl
  | app_mono _ _ ihp ihq => exact A.app_mono ihp ihq
  | kComb p q => exact A.kComb_app (p.eval A ρ) (q.eval A ρ)
  | sComb p q r => exact A.sComb_app (p.eval A ρ) (q.eval A ρ) (r.eval A ρ)

end TermLe

/-- Conservative extension theorem: for constants `a, b : A.carrier`,
`TermLe A (.const a) (.const b)` holds if and only if `a ≤ b` in `A`. -/
@[simp, grind =]
theorem termLe_const_iff {A : OrderedCombinatoryAlgebra.{u}} {V : Type v} (a b : A.carrier) :
    TermLe A (.const a : Term A.carrier V) (.const b) ↔ a ≤ b :=
  ⟨fun h ↦ h.eval_le (fun _ ↦ A.kComb), TermLe.of_le⟩

/-- Antisymmetric equivalence `TermEquiv A p q := TermLe A p q ∧ TermLe A q p` induced by
`TermLe A`. -/
def TermEquiv (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (p q : Term A.carrier V) : Prop := TermLe A p q ∧ TermLe A q p

/-- Definitional expansion of `TermEquiv`. -/
lemma termEquiv_def (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (p q : Term A.carrier V) : TermEquiv A p q ↔ TermLe A p q ∧ TermLe A q p := Iff.rfl
@[simp, grind =] lemma termEquiv_iff (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}
    (p q : Term A.carrier V) : TermEquiv A p q ↔ TermLe A p q ∧ TermLe A q p := Iff.rfl

namespace TermEquiv
variable {A : OrderedCombinatoryAlgebra.{u}} {V : Type v}

lemma refl (p : Term A.carrier V) : TermEquiv A p p := ⟨TermLe.refl p, TermLe.refl p⟩
lemma symm {p q : Term A.carrier V} (h : TermEquiv A p q) : TermEquiv A q p := ⟨h.2, h.1⟩
lemma trans {p q r : Term A.carrier V} (h₁ : TermEquiv A p q) (h₂ : TermEquiv A q r) :
    TermEquiv A p r := ⟨TermLe.trans h₁.1 h₂.1, TermLe.trans h₂.2 h₁.2⟩
lemma app_congr {p₁ p₂ q₁ q₂ : Term A.carrier V} (hp : TermEquiv A p₁ p₂)
    (hq : TermEquiv A q₁ q₂) : TermEquiv A (.app p₁ q₁) (.app p₂ q₂) :=
  ⟨TermLe.app_mono hp.1 hq.1, TermLe.app_mono hp.2 hq.2⟩

lemma subst [DecidableEq V] {p₁ p₂ u₁ u₂ : Term A.carrier V} (y : V) (hp : TermEquiv A p₁ p₂)
    (hu : TermEquiv A u₁ u₂) : TermEquiv A (p₁.subst y u₁) (p₂.subst y u₂) := by
  have hsub : ∀ p : Term A.carrier V, TermEquiv A (p.subst y u₁) (p.subst y u₂) := by
    intro p
    induction p with
    | const _ => exact TermEquiv.refl _
    | var x =>
      by_cases hx : x = y
      · simpa [hx] using hu
      · simp [hx, TermLe.refl]
    | app _ _ ihr ihs => exact TermEquiv.app_congr ihr ihs
  exact TermEquiv.trans ⟨TermLe.subst y u₁ hp.1, TermLe.subst y u₁ hp.2⟩ (hsub p₂)

end TermEquiv

/-- The `Setoid` on `Term A.carrier V` determined by `TermEquiv A`. -/
def termSetoid (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) : Setoid (Term A.carrier V) where
  r := TermEquiv A
  iseqv := ⟨TermEquiv.refl, TermEquiv.symm, TermEquiv.trans⟩

/-- The quotient `Term A.carrier V / TermEquiv A` of terms modulo preorder equivalence. -/
def TermQuot (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) : Type (max u v) :=
  Quotient (termSetoid A V)

namespace TermQuot
variable (A : OrderedCombinatoryAlgebra.{u}) {V : Type v}

/-- Definitional expansion of `TermQuot`. -/
lemma termQuot_def : TermQuot A V = Quotient (termSetoid A V) := rfl

/-- Canonical quotient map `Term A.carrier V → TermQuot A V`. -/
def mk (p : Term A.carrier V) : TermQuot A V := Quotient.mk (termSetoid A V) p

/-- Definitional expansion of `TermQuot.mk`. -/
lemma mk_def (p : Term A.carrier V) : mk A p = Quotient.mk (termSetoid A V) p := rfl

@[elab_as_elim]
private lemma ind {motive : TermQuot A V → Prop} (h : ∀ p : Term A.carrier V, motive (mk A p))
    (x : TermQuot A V) : motive x := Quotient.ind h x

/-- Quotient induction principle for `TermQuot A V`. -/
theorem inductionOn {motive : TermQuot A V → Prop} (x : TermQuot A V)
    (h : ∀ p : Term A.carrier V, motive (mk A p)) : motive x := Quotient.ind h x

/-- Partial order on `TermQuot A V` factored from the preorder `TermLe A`. -/
instance instPartialOrder : PartialOrder (TermQuot A V) where
  le := Quotient.lift₂ (TermLe A) fun _ _ _ _ hp hq ↦
    propext ⟨fun h ↦ TermLe.trans hp.2 (TermLe.trans h hq.1),
      fun h ↦ TermLe.trans hp.1 (TermLe.trans h hq.2)⟩
  le_refl x := Quotient.inductionOn x fun p ↦ TermLe.refl p
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ hpq hqr ↦ TermLe.trans hpq hqr
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

@[simp, grind =] lemma mk_le_mk_iff (p q : Term A.carrier V) :
    mk A p ≤ mk A q ↔ TermLe A p q := Iff.rfl
@[simp, grind =] lemma mk_eq_mk_iff (p q : Term A.carrier V) :
    mk A p = mk A q ↔ TermEquiv A p q := Quotient.eq (r := termSetoid A V)

/-- Binary application on `TermQuot A V` induced by `Term.app`. -/
def app : TermQuot A V → TermQuot A V → TermQuot A V :=
  Quotient.lift₂ (fun p q ↦ mk A (.app p q)) fun _ _ _ _ hp hq ↦
    Quotient.sound (TermEquiv.app_congr hp hq)

@[simp, grind =] lemma app_mk_mk (p q : Term A.carrier V) :
    app A (mk A p) (mk A q) = mk A (.app p q) := rfl

lemma app_mono {x₁ x₂ y₁ y₂ : TermQuot A V} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    app A x₁ y₁ ≤ app A x₂ y₂ := by
  induction x₁ using TermQuot.ind with | h p₁ =>
  induction x₂ using TermQuot.ind with | h p₂ =>
  induction y₁ using TermQuot.ind with | h q₁ =>
  induction y₂ using TermQuot.ind with | h q₂ =>
  exact TermLe.app_mono hx hy

/-- Substitution factored onto the quotient `TermQuot A V`. -/
def subst [DecidableEq V] (t : TermQuot A V) (y : V) (u : TermQuot A V) : TermQuot A V :=
  Quotient.lift₂ (fun t₀ u₀ ↦ mk A (t₀.subst y u₀)) (fun _ _ _ _ ht hu ↦
    Quotient.sound (TermEquiv.subst y ht hu)) t u

@[simp, grind =] lemma subst_mk_mk [DecidableEq V] (y : V) (t u : Term A.carrier V) :
    subst A (mk A t) y (mk A u) = mk A (t.subst y u) := rfl

/-- Canonical embedding `A.carrier → TermQuot A V` sending `a` to the class of `.const a`. -/
def embed (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) (a : A.carrier) : TermQuot A V :=
  mk A (.const a)

/-- Definitional expansion of `TermQuot.embed`. -/
lemma embed_def (V : Type v) (a : A.carrier) : embed A V a = mk A (.const a) := rfl
@[simp, grind =] lemma embed_le_embed_iff (V : Type v) (a b : A.carrier) :
    embed A V a ≤ embed A V b ↔ a ≤ b := termLe_const_iff a b

/-- The canonical embedding `TermQuot.embed A V` is injective. -/
theorem embed_injective (V : Type v) : Function.Injective (embed A V) := fun _ _ hab ↦
  le_antisymm ((embed_le_embed_iff A V _ _).mp hab.le) ((embed_le_embed_iff A V _ _).mp hab.ge)

@[simp, grind =] lemma embed_inj (V : Type v) (a b : A.carrier) :
    embed A V a = embed A V b ↔ a = b := (embed_injective A V).eq_iff

end TermQuot

/-- The quotient ordered combinatory algebra on `TermQuot A V`. -/
def termQuotOCA (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) :
    OrderedCombinatoryAlgebra.{max u v} where
  carrier := TermQuot A V
  instPartialOrder := inferInstance
  app := TermQuot.app A
  app_mono _ _ _ _ hx hy := TermQuot.app_mono A hx hy
  kComb := TermQuot.mk A (.const A.kComb)
  sComb := TermQuot.mk A (.const A.sComb)
  kComb_app x y := by
    induction x using TermQuot.ind with | h p =>
    induction y using TermQuot.ind with | h q =>
    exact TermLe.kComb p q
  sComb_app x y z := by
    induction x using TermQuot.ind with | h p =>
    induction y using TermQuot.ind with | h q =>
    induction z using TermQuot.ind with | h r =>
    exact TermLe.sComb p q r

@[grind =] lemma termQuotOCA_carrier (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) :
    (termQuotOCA A V).carrier = TermQuot A V := rfl
@[simp, grind =] lemma termQuotOCA_app (A : OrderedCombinatoryAlgebra.{u}) (V : Type v)
    (x y : TermQuot A V) : (termQuotOCA A V).app x y = TermQuot.app A x y := rfl
@[simp, grind =] lemma termQuotOCA_kComb (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) :
    (termQuotOCA A V).kComb = TermQuot.mk A (.const A.kComb) := rfl
@[simp, grind =] lemma termQuotOCA_sComb (A : OrderedCombinatoryAlgebra.{u}) (V : Type v) :
    (termQuotOCA A V).sComb = TermQuot.mk A (.const A.sComb) := rfl

namespace TermQuot
variable (A : OrderedCombinatoryAlgebra.{u})

@[simp, grind =] lemma embed_app (V : Type v) (a b : A.carrier) :
    TermQuot.app A (embed A V a) (embed A V b) = embed A V (A.app a b) :=
  Quotient.sound ⟨TermLe.of_app_const a b, TermLe.of_const_app a b⟩
@[simp, grind =] lemma embed_kComb (V : Type v) :
    embed A V A.kComb = (termQuotOCA A V).kComb := rfl
@[simp, grind =] lemma embed_sComb (V : Type v) :
    embed A V A.sComb = (termQuotOCA A V).sComb := rfl

end TermQuot

/-- Recursive bracket abstraction $\lambda^* y$ on `Term A.carrier V`. -/
def bracketAbstract {V : Type v} [DecidableEq V] (A : OrderedCombinatoryAlgebra.{u}) (y : V) :
    Term A.carrier V → Term A.carrier V
  | .const a => .app (.const A.kComb) (.const a)
  | .var x =>
    if x = y then .app (.app (.const A.sComb) (.const A.kComb)) (.const A.kComb)
    else .app (.const A.kComb) (.var x)
  | .app p q => .app (.app (.const A.sComb) (bracketAbstract A y p)) (bracketAbstract A y q)

@[simp, grind =] lemma bracketAbstract_const {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (a : A.carrier) :
    bracketAbstract A y (.const a) = .app (.const A.kComb) (.const a) := rfl
@[simp, grind =] lemma bracketAbstract_var {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y x : V) :
    bracketAbstract A y (.var x) =
      if x = y then .app (.app (.const A.sComb) (.const A.kComb)) (.const A.kComb)
      else .app (.const A.kComb) (.var x) := rfl
@[grind =] lemma bracketAbstract_var_self {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) :
    bracketAbstract A y (.var y) =
      .app (.app (.const A.sComb) (.const A.kComb)) (.const A.kComb) := by simp
@[grind =] lemma bracketAbstract_var_of_ne {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) {x y : V} (h : x ≠ y) :
    bracketAbstract A y (.var x) = .app (.const A.kComb) (.var x) := by simp [h]
@[simp, grind =] lemma bracketAbstract_app {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (p q : Term A.carrier V) :
    bracketAbstract A y (.app p q) =
      .app (.app (.const A.sComb) (bracketAbstract A y p)) (bracketAbstract A y q) := rfl

/-- Syntactic combinatory completeness: applying `bracketAbstract A y t` to `u` reduces below
`t.subst y u` in the term preorder `TermLe A`. -/
theorem termLe_app_bracketAbstract {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (t u : Term A.carrier V) :
    TermLe A (.app (bracketAbstract A y t) u) (t.subst y u) := by
  induction t with
  | const a => exact TermLe.kComb (.const a) u
  | var x =>
    by_cases h : x = y
    · subst h
      simp only [bracketAbstract_var_self, Term.subst_var_self]
      exact TermLe.trans (TermLe.sComb (.const A.kComb) (.const A.kComb) u)
        (TermLe.kComb u (.app (.const A.kComb) u))
    · simp only [bracketAbstract_var_of_ne A h, Term.subst_var_of_ne h]
      exact TermLe.kComb (.var x) u
  | app p q ihp ihq =>
    simp only [bracketAbstract_app, Term.subst_app]
    exact TermLe.trans (TermLe.sComb (bracketAbstract A y p) (bracketAbstract A y q) u)
      (TermLe.app_mono ihp ihq)

/-- Variable elimination: the abstracted variable `y` does not occur in `bracketAbstract A y t`. -/
theorem not_mem_vars_bracketAbstract {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (t : Term A.carrier V) :
    y ∉ (bracketAbstract A y t).vars := by
  induction t with
  | const _ => simp
  | var x =>
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  | app _ _ ihp ihq => simp [ihp, ihq]

/-- Free-variable bound for bracket abstraction: every variable occurring in `bracketAbstract A y t`
belongs to `t.vars.erase y`. -/
theorem vars_bracketAbstract_subset {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (t : Term A.carrier V) :
    (bracketAbstract A y t).vars ⊆ t.vars.erase y := by
  induction t with
  | const _ => simp
  | var x =>
    by_cases h : x = y
    · simp [h]
    · intro z hz
      simp only [bracketAbstract_var_of_ne A h, Term.vars_app, Term.vars_const, Term.vars_var,
        Finset.empty_union, Finset.mem_singleton] at hz
      rcases hz with rfl
      exact Finset.mem_erase.mpr ⟨h, Finset.mem_singleton_self z⟩
  | app p q ihp ihq =>
    intro z hz
    simp only [bracketAbstract_app, Term.vars_app, Term.vars_const, Finset.empty_union,
      Finset.mem_union] at hz
    rcases hz with hzp | hzq
    · have hmem := Finset.mem_erase.mp (ihp hzp)
      exact Finset.mem_erase.mpr ⟨hmem.1, Finset.mem_union_left q.vars hmem.2⟩
    · have hmem := Finset.mem_erase.mp (ihq hzq)
      exact Finset.mem_erase.mpr ⟨hmem.1, Finset.mem_union_right p.vars hmem.2⟩

/-- Constant preservation under bracket abstraction: if all constants in `t` lie in `X`, then all
constants in `bracketAbstract A y t` lie in `A.appClosure X`. -/
theorem hasConstsIn_bracketAbstract {V : Type v} [DecidableEq V]
    {A : OrderedCombinatoryAlgebra.{u}} {X : Set A.carrier} (y : V) {t : Term A.carrier V}
    (ht : t.HasConstsIn X) : (bracketAbstract A y t).HasConstsIn (A.appClosure X) := by
  induction t with
  | const _ => exact ⟨A.kComb_mem_appClosure X, A.subset_appClosure X ht⟩
  | var x =>
    by_cases h : x = y
    · simp [h]
    · simp [h]
  | app _ _ ihp ihq => exact ⟨⟨A.sComb_mem_appClosure X, ihp ht.1⟩, ihq ht.2⟩

/-- Constant preservation in filters: if all constants in `t` lie in a filter `Φ : Filter A`, then
all constants in `bracketAbstract A y t` also lie in `Φ`. -/
theorem hasConstsIn_bracketAbstract_filter {V : Type v} [DecidableEq V]
    {A : OrderedCombinatoryAlgebra.{u}} {Φ : Filter A} (y : V) {t : Term A.carrier V}
    (ht : t.HasConstsIn Φ) : (bracketAbstract A y t).HasConstsIn Φ :=
  (hasConstsIn_bracketAbstract y ht).mono (A.appClosure_subset_filter Set.Subset.rfl)

/-- Semantic combinatory completeness in `A`: for every term `t`, environment `ρ`, and value
`u : A.carrier`, `A.app ((bracketAbstract A y t).eval A ρ) u ≤ t.eval A (Function.update ρ y u)`.
-/
theorem eval_bracketAbstract_app_le {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (t : Term A.carrier V) (ρ : V → A.carrier)
    (u : A.carrier) :
    A.app ((bracketAbstract A y t).eval A ρ) u ≤ t.eval A (Function.update ρ y u) := by
  have h := (termLe_app_bracketAbstract A y t (.const u)).eval_le ρ
  simpa using h

/-- Quotient-level reduction for `bracketAbstract` in `termQuotOCA A V`. -/
theorem termQuot_app_mk_bracketAbstract {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) (t u : Term A.carrier V) :
    (termQuotOCA A V).app (TermQuot.mk A (bracketAbstract A y t)) (TermQuot.mk A u) ≤
      TermQuot.mk A (t.subst y u) := termLe_app_bracketAbstract A y t u

/-- Quotient-level combinatory completeness on `TermQuot A V`: every class `TermQuot.mk A t`
whose representative has constants in `X` admits a representative `f₀` free of `y` with constants in
`A.appClosure X` such that `(termQuotOCA A V).app (TermQuot.mk A f₀) u` lies below
`(TermQuot.mk A t).subst A y u` for all `u : TermQuot A V`. -/
theorem termQuot_combinatory_completeness {V : Type v} [DecidableEq V]
    (A : OrderedCombinatoryAlgebra.{u}) (y : V) {X : Set A.carrier} {t : Term A.carrier V}
    (ht : t.HasConstsIn X) :
    ∃ f₀ : Term A.carrier V,
      f₀.vars ⊆ t.vars.erase y ∧ f₀.HasConstsIn (A.appClosure X) ∧
        ∀ u : TermQuot A V,
          (termQuotOCA A V).app (TermQuot.mk A f₀) u ≤ (TermQuot.mk A t).subst A y u :=
  ⟨bracketAbstract A y t, vars_bracketAbstract_subset A y t, hasConstsIn_bracketAbstract y ht,
    fun u ↦ by
      induction u using TermQuot.ind with | h u₀ =>
      exact termQuot_app_mk_bracketAbstract A y t u₀⟩

end TermsAndCompleteness

section StandardCombinators

variable (A : OrderedCombinatoryAlgebra.{u})

/-- Composition combinator $\mathsf{b} = \lambda^* x \lambda^* y \lambda^* z.\; x (y z)$. -/
def bComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
    (.app (.var 0) (.app (.var 1) (.var 2)))))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `bComb`. -/
lemma bComb_def :
    bComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
      (.app (.var 0) (.app (.var 1) (.var 2)))))).eval A (fun _ ↦ A.kComb) := rfl

/-- Identity combinator $\mathsf{i} = \lambda^* x.\; x$. -/
def iComb : A.carrier := (bracketAbstract A (0 : ℕ) (.var 0)).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `iComb`. -/
lemma iComb_def : iComb A = (bracketAbstract A (0 : ℕ) (.var 0)).eval A (fun _ ↦ A.kComb) := rfl

/-- Argument-flipping combinator $\mathsf{c} = \lambda^* x \lambda^* y \lambda^* z.\; x z y$. -/
def flipComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
    (.app (.app (.var 0) (.var 2)) (.var 1))))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `flipComb`. -/
lemma flipComb_def :
    flipComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
      (.app (.app (.var 0) (.var 2)) (.var 1))))).eval A (fun _ ↦ A.kComb) := rfl

/-- Duplication combinator $\mathsf{w} = \lambda^* x \lambda^* y.\; x y y$. -/
def wComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1
    (.app (.app (.var 0) (.var 1)) (.var 1)))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `wComb`. -/
lemma wComb_def :
    wComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1
      (.app (.app (.var 0) (.var 1)) (.var 1)))).eval A (fun _ ↦ A.kComb) := rfl

/-- Boolean truth combinator $\mathsf{t} = \lambda^* x \lambda^* y.\; x$. -/
def tComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (.var 0))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `tComb`. -/
lemma tComb_def :
    tComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (.var 0))).eval A (fun _ ↦ A.kComb) :=
  rfl

/-- Boolean falsity combinator $\mathsf{f} = \lambda^* x \lambda^* y.\; y$. -/
def fComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (.var 1))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `fComb`. -/
lemma fComb_def :
    fComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (.var 1))).eval A (fun _ ↦ A.kComb) :=
  rfl

/-- Pairing combinator $\mathsf{p} = \lambda^* x \lambda^* y \lambda^* z.\; z x y$. -/
def pairComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
    (.app (.app (.var 2) (.var 0)) (.var 1))))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `pairComb`. -/
lemma pairComb_def :
    pairComb A = (bracketAbstract A (0 : ℕ) (bracketAbstract A 1 (bracketAbstract A 2
      (.app (.app (.var 2) (.var 0)) (.var 1))))).eval A (fun _ ↦ A.kComb) := rfl

/-- First projection combinator $\mathsf{p}_0 = \lambda^* x.\; x \mathsf{t}$. -/
def fstComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (.app (.var 0) (.const (tComb A)))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `fstComb`. -/
lemma fstComb_def :
    fstComb A =
      (bracketAbstract A (0 : ℕ) (.app (.var 0) (.const (tComb A)))).eval A (fun _ ↦ A.kComb) :=
  rfl

/-- Second projection combinator $\mathsf{p}_1 = \lambda^* x.\; x \mathsf{f}$. -/
def sndComb : A.carrier :=
  (bracketAbstract A (0 : ℕ) (.app (.var 0) (.const (fComb A)))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `sndComb`. -/
lemma sndComb_def :
    sndComb A =
      (bracketAbstract A (0 : ℕ) (.app (.var 0) (.const (fComb A)))).eval A (fun _ ↦ A.kComb) :=
  rfl

/-- Parametric pairing combinator $\mathsf{a}(r, s) = \lambda^* x.\; \mathsf{p}(r x)(s x)$. -/
def aComb (r s : A.carrier) : A.carrier :=
  (bracketAbstract A (0 : ℕ)
    (.app (.app (.const (pairComb A)) (.app (.const r) (.var 0)))
      (.app (.const s) (.var 0)))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `aComb`. -/
lemma aComb_def (r s : A.carrier) :
    aComb A r s = (bracketAbstract A (0 : ℕ)
      (.app (.app (.const (pairComb A)) (.app (.const r) (.var 0)))
        (.app (.const s) (.var 0)))).eval A (fun _ ↦ A.kComb) := rfl

/-- Uncurrying combinator $\mathsf{d}(f) = \lambda^* x.\; f (\mathsf{p}_0 x) (\mathsf{p}_1 x)$. -/
def dComb (f : A.carrier) : A.carrier :=
  (bracketAbstract A (0 : ℕ)
    (.app (.app (.const f) (.app (.const (fstComb A)) (.var 0)))
      (.app (.const (sndComb A)) (.var 0)))).eval A (fun _ ↦ A.kComb)
/-- Definitional expansion of `dComb`. -/
lemma dComb_def (f : A.carrier) :
    dComb A f = (bracketAbstract A (0 : ℕ)
      (.app (.app (.const f) (.app (.const (fstComb A)) (.var 0)))
        (.app (.const (sndComb A)) (.var 0)))).eval A (fun _ ↦ A.kComb) := rfl

section FilterMembership
variable {A}

private lemma eval_abstract_one_mem {Φ : Filter A} {t : Term A.carrier ℕ} (ht : t.HasConstsIn Φ) :
    (bracketAbstract A 0 t).eval A (fun _ ↦ A.kComb) ∈ Φ :=
  Term.eval_mem_filter (hasConstsIn_bracketAbstract_filter 0 ht) (fun _ _ ↦ Φ.kComb_mem)
private lemma eval_abstract_two_mem {Φ : Filter A} {t : Term A.carrier ℕ} (ht : t.HasConstsIn Φ) :
    (bracketAbstract A 0 (bracketAbstract A 1 t)).eval A (fun _ ↦ A.kComb) ∈ Φ :=
  eval_abstract_one_mem (hasConstsIn_bracketAbstract_filter 1 ht)
private lemma eval_abstract_three_mem {Φ : Filter A} {t : Term A.carrier ℕ} (ht : t.HasConstsIn Φ) :
    (bracketAbstract A 0 (bracketAbstract A 1 (bracketAbstract A 2 t))).eval A (fun _ ↦ A.kComb) ∈
      Φ :=
  eval_abstract_two_mem (hasConstsIn_bracketAbstract_filter 2 ht)

/-- `bComb A` belongs to every filter `Φ : Filter A`. -/
theorem bComb_mem (Φ : Filter A) : bComb A ∈ Φ := eval_abstract_three_mem (by simp)
/-- `iComb A` belongs to every filter `Φ : Filter A`. -/
theorem iComb_mem (Φ : Filter A) : iComb A ∈ Φ := eval_abstract_one_mem (by simp)
/-- `flipComb A` belongs to every filter `Φ : Filter A`. -/
theorem flipComb_mem (Φ : Filter A) : flipComb A ∈ Φ := eval_abstract_three_mem (by simp)
/-- `wComb A` belongs to every filter `Φ : Filter A`. -/
theorem wComb_mem (Φ : Filter A) : wComb A ∈ Φ := eval_abstract_two_mem (by simp)
/-- `tComb A` belongs to every filter `Φ : Filter A`. -/
theorem tComb_mem (Φ : Filter A) : tComb A ∈ Φ := eval_abstract_two_mem (by simp)
/-- `fComb A` belongs to every filter `Φ : Filter A`. -/
theorem fComb_mem (Φ : Filter A) : fComb A ∈ Φ := eval_abstract_two_mem (by simp)
/-- `pairComb A` belongs to every filter `Φ : Filter A`. -/
theorem pairComb_mem (Φ : Filter A) : pairComb A ∈ Φ := eval_abstract_three_mem (by simp)
/-- `fstComb A` belongs to every filter `Φ : Filter A`. -/
theorem fstComb_mem (Φ : Filter A) : fstComb A ∈ Φ :=
  eval_abstract_one_mem ⟨trivial, tComb_mem Φ⟩
/-- `sndComb A` belongs to every filter `Φ : Filter A`. -/
theorem sndComb_mem (Φ : Filter A) : sndComb A ∈ Φ :=
  eval_abstract_one_mem ⟨trivial, fComb_mem Φ⟩
/-- If `r ∈ Φ` and `s ∈ Φ`, then `aComb A r s ∈ Φ`. -/
theorem aComb_mem {Φ : Filter A} {r s : A.carrier} (hr : r ∈ Φ) (hs : s ∈ Φ) :
    aComb A r s ∈ Φ := eval_abstract_one_mem ⟨⟨pairComb_mem Φ, ⟨hr, trivial⟩⟩, ⟨hs, trivial⟩⟩
/-- If `f ∈ Φ`, then `dComb A f ∈ Φ`. -/
theorem dComb_mem {Φ : Filter A} {f : A.carrier} (hf : f ∈ Φ) : dComb A f ∈ Φ :=
  eval_abstract_one_mem ⟨⟨hf, ⟨fstComb_mem Φ, trivial⟩⟩, ⟨sndComb_mem Φ, trivial⟩⟩

end FilterMembership

section Reductions

private lemma eval_abstract_two_app_le (t : Term A.carrier ℕ) (a b : A.carrier) :
    A.app (A.app ((bracketAbstract A 0 (bracketAbstract A 1 t)).eval A (fun _ ↦ A.kComb)) a) b ≤
      t.eval A (Function.update (Function.update (fun _ ↦ A.kComb) 0 a) 1 b) :=
  le_trans (A.app_mono_left (eval_bracketAbstract_app_le A 0 _ _ a))
    (eval_bracketAbstract_app_le A 1 t _ b)

private lemma eval_abstract_three_app_le (t : Term A.carrier ℕ) (a b c : A.carrier) :
    A.app (A.app (A.app ((bracketAbstract A 0 (bracketAbstract A 1 (bracketAbstract A 2 t))).eval
        A (fun _ ↦ A.kComb)) a) b) c ≤
      t.eval A (Function.update (Function.update (Function.update
        (fun _ ↦ A.kComb) 0 a) 1 b) 2 c) :=
  le_trans (A.app_mono_left (eval_abstract_two_app_le A (bracketAbstract A 2 t) a b))
    (eval_bracketAbstract_app_le A 2 t _ c)

/-- Reduction inequality $\mathsf{b} a b c \le a (b c)$. -/
theorem bComb_app (a b c : A.carrier) :
    A.app (A.app (A.app (bComb A) a) b) c ≤ A.app a (A.app b c) := by
  simpa [bComb_def] using
    eval_abstract_three_app_le A (.app (.var 0) (.app (.var 1) (.var 2))) a b c

/-- Reduction inequality $\mathsf{i} a \le a$. -/
theorem iComb_app (a : A.carrier) : A.app (iComb A) a ≤ a := by
  rw [iComb_def]
  have h := eval_bracketAbstract_app_le A 0 (.var 0) (fun _ ↦ A.kComb) a
  simpa only [Term.eval_var, Function.update_self] using h

/-- Reduction inequality $\mathsf{c} a b c \le a c b$ for Curry's flipping combinator `flipComb`.
-/
theorem flipComb_app (a b c : A.carrier) :
    A.app (A.app (A.app (flipComb A) a) b) c ≤ A.app (A.app a c) b := by
  simpa [flipComb_def] using
    eval_abstract_three_app_le A (.app (.app (.var 0) (.var 2)) (.var 1)) a b c

/-- Reduction inequality $\mathsf{w} a b \le a b b$. -/
theorem wComb_app (a b : A.carrier) : A.app (A.app (wComb A) a) b ≤ A.app (A.app a b) b := by
  simpa [wComb_def] using eval_abstract_two_app_le A (.app (.app (.var 0) (.var 1)) (.var 1)) a b

/-- Reduction inequality $\mathsf{t} a b \le a$. -/
theorem tComb_app (a b : A.carrier) : A.app (A.app (tComb A) a) b ≤ a := by
  simpa [tComb_def] using eval_abstract_two_app_le A (.var 0) a b

/-- Reduction inequality $\mathsf{f} a b \le b$. -/
theorem fComb_app (a b : A.carrier) : A.app (A.app (fComb A) a) b ≤ b := by
  simpa [fComb_def] using eval_abstract_two_app_le A (.var 1) a b

/-- Reduction inequality $\mathsf{p} a b c \le c a b$. -/
theorem pairComb_app (a b c : A.carrier) :
    A.app (A.app (A.app (pairComb A) a) b) c ≤ A.app (A.app c a) b := by
  simpa [pairComb_def] using
    eval_abstract_three_app_le A (.app (.app (.var 2) (.var 0)) (.var 1)) a b c

/-- First projection reduction $\mathsf{p}_0 (\mathsf{p} a b) \le a$. -/
theorem fstComb_pair (a b : A.carrier) :
    A.app (fstComb A) (A.app (A.app (pairComb A) a) b) ≤ a := by
  have h1 : A.app (fstComb A) (A.app (A.app (pairComb A) a) b) ≤
      A.app (A.app (A.app (pairComb A) a) b) (tComb A) := by
    rw [fstComb_def]
    have h := eval_bracketAbstract_app_le A 0 (.app (.var 0) (.const (tComb A)))
      (fun _ ↦ A.kComb) (A.app (A.app (pairComb A) a) b)
    simpa only [Term.eval_app, Term.eval_var, Term.eval_const, Function.update_self] using h
  exact le_trans h1 (le_trans (pairComb_app A a b (tComb A)) (tComb_app A a b))

/-- Second projection reduction $\mathsf{p}_1 (\mathsf{p} a b) \le b$. -/
theorem sndComb_pair (a b : A.carrier) :
    A.app (sndComb A) (A.app (A.app (pairComb A) a) b) ≤ b := by
  have h1 : A.app (sndComb A) (A.app (A.app (pairComb A) a) b) ≤
      A.app (A.app (A.app (pairComb A) a) b) (fComb A) := by
    rw [sndComb_def]
    have h := eval_bracketAbstract_app_le A 0 (.app (.var 0) (.const (fComb A)))
      (fun _ ↦ A.kComb) (A.app (A.app (pairComb A) a) b)
    simpa only [Term.eval_app, Term.eval_var, Term.eval_const, Function.update_self] using h
  exact le_trans h1 (le_trans (pairComb_app A a b (fComb A)) (fComb_app A a b))

/-- Unconditional reduction inequality $\mathsf{a}(r, s) c \le \mathsf{p} (r c) (s c)$. -/
theorem aComb_app_le (r s c : A.carrier) :
    A.app (aComb A r s) c ≤ A.app (A.app (pairComb A) (A.app r c)) (A.app s c) := by
  rw [aComb_def]
  have h := eval_bracketAbstract_app_le A 0
    (.app (.app (.const (pairComb A)) (.app (.const r) (.var 0))) (.app (.const s) (.var 0)))
    (fun _ ↦ A.kComb) c
  simpa only [Term.eval_app, Term.eval_const, Term.eval_var, Function.update_self] using h

/-- Conditional reduction inequality: if $r c \le a$ and $s c \le b$, then
$\mathsf{a}(r, s) c \le \mathsf{p} a b$. -/
theorem aComb_app {r s a b c : A.carrier} (hr : A.app r c ≤ a) (hs : A.app s c ≤ b) :
    A.app (aComb A r s) c ≤ A.app (A.app (pairComb A) a) b :=
  le_trans (aComb_app_le A r s c) (A.app_mono (A.app_mono_right hr) hs)

/-- Uncurrying reduction inequality
$\mathsf{d}(f) \ell \le f (\mathsf{p}_0 \ell) (\mathsf{p}_1 \ell)$. -/
theorem dComb_app (f l : A.carrier) :
    A.app (dComb A f) l ≤ A.app (A.app f (A.app (fstComb A) l)) (A.app (sndComb A) l) := by
  rw [dComb_def]
  have h := eval_bracketAbstract_app_le A 0
    (.app (.app (.const f) (.app (.const (fstComb A)) (.var 0)))
      (.app (.const (sndComb A)) (.var 0))) (fun _ ↦ A.kComb) l
  simpa only [Term.eval_app, Term.eval_const, Term.eval_var, Function.update_self] using h

end Reductions

section Counterexamples

private inductive SKTerm : Type
  | k : SKTerm
  | s : SKTerm
  | atom : ℕ → SKTerm
  | app : SKTerm → SKTerm → SKTerm

private inductive SKRed : SKTerm → SKTerm → Prop
  | refl (t : SKTerm) : SKRed t t
  | trans {t u v : SKTerm} : SKRed t u → SKRed u v → SKRed t v
  | app {t₁ t₂ u₁ u₂ : SKTerm} :
      SKRed t₁ t₂ → SKRed u₁ u₂ → SKRed (.app t₁ u₁) (.app t₂ u₂)
  | k (t u : SKTerm) : SKRed (.app (.app .k t) u) t
  | s (t u v : SKTerm) : SKRed (.app (.app (.app .s t) u) v) (.app (.app t v) (.app u v))

private def skSetoid : Setoid SKTerm where
  r t u := SKRed t u ∧ SKRed u t
  iseqv :=
    { refl := fun t ↦ ⟨SKRed.refl t, SKRed.refl t⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨SKRed.trans h₁.1 h₂.1, SKRed.trans h₂.2 h₁.2⟩ }

private abbrev SKQuot : Type := Quotient skSetoid

private def skMk (t : SKTerm) : SKQuot := Quotient.mk skSetoid t

private def skLe : SKQuot → SKQuot → Prop :=
  Quotient.lift₂ SKRed fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ SKRed.trans h₁.2 (SKRed.trans h h₂.1),
      fun h ↦ SKRed.trans h₁.1 (SKRed.trans h h₂.2)⟩

@[instance_reducible]
private def skPartialOrder : PartialOrder SKQuot where
  le := skLe
  le_refl x := Quotient.inductionOn x fun t ↦ SKRed.refl t
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ ↦ SKRed.trans h₁ h₂
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

private def skApp : SKQuot → SKQuot → SKQuot :=
  Quotient.lift₂ (fun t u ↦ skMk (.app t u)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨SKRed.app h₁.1 h₂.1, SKRed.app h₁.2 h₂.2⟩

private def skOCA : OrderedCombinatoryAlgebra.{0} where
  carrier := SKQuot
  instPartialOrder := skPartialOrder
  app := skApp
  app_mono := fun a₁ a₂ b₁ b₂ ↦
    Quotient.inductionOn₂ a₁ a₂ fun _ _ ↦
      Quotient.inductionOn₂ b₁ b₂ fun _ _ h₁ h₂ ↦ SKRed.app h₁ h₂
  kComb := skMk .k
  sComb := skMk .s
  kComb_app a b := Quotient.inductionOn₂ a b fun t u ↦ SKRed.k t u
  sComb_app a b c := Quotient.inductionOn₃ a b c fun t u v ↦ SKRed.s t u v

private inductive SType : Type
  | base : SType
  | arr : SType → SType → SType

private inductive HasType : SKTerm → SType → Prop
  | k {α β : SType} : HasType .k (.arr α (.arr β α))
  | s {α β γ : SType} :
      HasType .s (.arr (.arr α (.arr β γ)) (.arr (.arr α β) (.arr α γ)))
  | atom0 : HasType (.atom 0) .base
  | atom1 : HasType (.atom 1) .base
  | atom2 : HasType (.atom 2) (.arr .base (.arr .base .base))
  | app {t u : SKTerm} {α β : SType} :
      HasType t (.arr α β) → HasType u α → HasType (.app t u) β

private lemma hasType_of_skRed {t u : SKTerm} (hred : SKRed t u) :
    ∀ {τ : SType}, HasType t τ → HasType u τ := by
  induction hred with
  | refl _ => exact fun h ↦ h
  | trans _ _ ih₁ ih₂ => exact fun h ↦ ih₂ (ih₁ h)
  | app _ _ ih₁ ih₂ =>
    intro τ h
    cases h with
    | app h₁ h₂ => exact HasType.app (ih₁ h₁) (ih₂ h₂)
  | k _ _ =>
    intro τ h
    cases h with
    | app h₁ _ =>
      cases h₁ with
      | app hk ht =>
        cases hk
        exact ht
  | s _ _ _ =>
    intro τ h
    cases h with
    | app h₁ hv =>
      cases h₁ with
      | app h₂ hu =>
        cases h₂ with
        | app hs ht =>
          cases hs
          exact HasType.app (HasType.app ht hv) (HasType.app hu hv)

private def QuotHasType (x : skOCA.carrier) (τ : SType) : Prop :=
  ∃ t : SKTerm, x = skMk t ∧ HasType t τ

private lemma quotHasType_app {x y : skOCA.carrier} {α β : SType}
    (hx : QuotHasType x (.arr α β)) (hy : QuotHasType y α) :
    QuotHasType (skOCA.app x y) β := by
  rcases hx with ⟨t, rfl, ht⟩
  rcases hy with ⟨u, rfl, hu⟩
  exact ⟨.app t u, rfl, HasType.app ht hu⟩

private inductive TermHasType (Γ : ℕ → SType) : Term skOCA.carrier ℕ → SType → Prop
  | var (x : ℕ) : TermHasType Γ (.var x) (Γ x)
  | const {a : skOCA.carrier} {τ : SType} : QuotHasType a τ → TermHasType Γ (.const a) τ
  | app {p q : Term skOCA.carrier ℕ} {α β : SType} :
      TermHasType Γ p (.arr α β) → TermHasType Γ q α → TermHasType Γ (.app p q) β

private lemma quotHasType_eval {Γ : ℕ → SType} {t : Term skOCA.carrier ℕ} {τ : SType}
    (ht : TermHasType Γ t τ) {ρ : ℕ → skOCA.carrier}
    (hρ : ∀ z ∈ t.vars, QuotHasType (ρ z) (Γ z)) :
    QuotHasType (t.eval skOCA ρ) τ := by
  induction ht with
  | var x => exact hρ x (by simp)
  | const h => exact h
  | app _ _ ihp ihq =>
    exact quotHasType_app
      (ihp fun z hz ↦ hρ z (by simp [hz]))
      (ihq fun z hz ↦ hρ z (by simp [hz]))

private lemma termHasType_bracketAbstract (y : ℕ) {Γ : ℕ → SType}
    {t : Term skOCA.carrier ℕ} {τ : SType} (ht : TermHasType Γ t τ) :
    TermHasType Γ (bracketAbstract skOCA y t) (.arr (Γ y) τ) := by
  induction ht with
  | var x =>
    by_cases h : x = y
    · subst h
      rw [bracketAbstract_var_self]
      exact TermHasType.app
        (TermHasType.app (TermHasType.const ⟨.s, rfl, HasType.s (β := .arr (Γ x) (Γ x))⟩)
          (TermHasType.const ⟨.k, rfl, HasType.k⟩))
        (TermHasType.const ⟨.k, rfl, HasType.k⟩)
    · rw [bracketAbstract_var_of_ne skOCA h]
      exact TermHasType.app (TermHasType.const ⟨.k, rfl, HasType.k⟩) (TermHasType.var x)
  | const h =>
    rw [bracketAbstract_const]
    exact TermHasType.app (TermHasType.const ⟨.k, rfl, HasType.k⟩) (TermHasType.const h)
  | app _ _ ihp ihq =>
    rw [bracketAbstract_app]
    exact TermHasType.app (TermHasType.app (TermHasType.const ⟨.s, rfl, HasType.s⟩) ihp) ihq

/-- Counterexample showing that `pairComb` (`\lambda^* x \lambda^* y \lambda^* z (z x y)`) does not
satisfy `A.app (A.app (A.app (pairComb A) a) b) c ≤ A.app (A.app a c) b` in general, witnessed on
the free SK ordered combinatory algebra `skOCA` via simple-type subject reduction. -/
theorem exists_pairComb_not_flip :
    ∃ (A : OrderedCombinatoryAlgebra.{0}) (a b c : A.carrier),
      ¬ A.app (A.app (A.app (pairComb A) a) b) c ≤ A.app (A.app a c) b := by
  let a : skOCA.carrier := skMk (.atom 0)
  let b : skOCA.carrier := skMk (.atom 1)
  let c : skOCA.carrier := skMk (.atom 2)
  refine ⟨skOCA, a, b, c, ?_⟩
  let Γ : ℕ → SType := fun n ↦ if n = 2 then .arr .base (.arr .base .base) else .base
  let t : Term skOCA.carrier ℕ := .app (.app (.var 2) (.var 0)) (.var 1)
  let t₀ : Term skOCA.carrier ℕ :=
    bracketAbstract skOCA 0 (bracketAbstract skOCA 1 (bracketAbstract skOCA 2 t))
  have ht : TermHasType Γ t .base :=
    TermHasType.app (TermHasType.app (TermHasType.var 2) (TermHasType.var 0)) (TermHasType.var 1)
  have ht₀ : TermHasType Γ t₀
      (.arr .base (.arr .base (.arr (.arr .base (.arr .base .base)) .base))) :=
    termHasType_bracketAbstract 0
      (termHasType_bracketAbstract 1 (termHasType_bracketAbstract 2 ht))
  have hvars : ∀ z ∈ t₀.vars, False := by
    intro z hz
    have h0 := Finset.mem_erase.mp (vars_bracketAbstract_subset skOCA 0 _ hz)
    have h1 := Finset.mem_erase.mp (vars_bracketAbstract_subset skOCA 1 _ h0.2)
    have h2 := Finset.mem_erase.mp (vars_bracketAbstract_subset skOCA 2 _ h1.2)
    simp only [t, Term.vars_app, Term.vars_var, Finset.mem_union, Finset.mem_singleton] at h2
    rcases h2.2 with (rfl | rfl) | rfl
    · exact h2.1 rfl
    · exact h0.1 rfl
    · exact h1.1 rfl
  have hp : QuotHasType (pairComb skOCA)
      (.arr .base (.arr .base (.arr (.arr .base (.arr .base .base)) .base))) := by
    rw [pairComb_def]
    exact quotHasType_eval ht₀ (fun z hz ↦ (hvars z hz).elim)
  have hlhs : QuotHasType (skOCA.app (skOCA.app (skOCA.app (pairComb skOCA) a) b) c) .base :=
    quotHasType_app (quotHasType_app (quotHasType_app hp ⟨.atom 0, rfl, HasType.atom0⟩)
      ⟨.atom 1, rfl, HasType.atom1⟩) ⟨.atom 2, rfl, HasType.atom2⟩
  intro hle
  rcases hlhs with ⟨u, hu, htu⟩
  rw [hu] at hle
  have hred : SKRed u (.app (.app (.atom 0) (.atom 2)) (.atom 1)) := hle
  have hrhs : HasType (.app (.app (.atom 0) (.atom 2)) (.atom 1)) .base :=
    hasType_of_skRed hred htu
  cases hrhs with
  | app h₁ _ =>
    cases h₁ with
    | app h₀ _ => cases h₀

/-- Counterexample on a non-degenerate OCA equipped with a proper filter `Φ` showing that the
recursive raw-term bracket abstraction `bracketAbstract` does not preserve `TermEquiv` in general
(even on terms with constants in `Φ`), so it does not factor directly to a map on `TermQuot`. -/
theorem exists_termEquiv_not_bracketAbstract :
    ∃ (A : OrderedCombinatoryAlgebra.{0}) (Φ : Filter A) (x : A.carrier)
      (p q : Term A.carrier ℕ),
      x ∉ Φ ∧ p.HasConstsIn Φ ∧ q.HasConstsIn Φ ∧ TermEquiv A p q ∧
        ¬ TermEquiv A (bracketAbstract A 0 p) (bracketAbstract A 0 q) := by
  let fin3OCA : OrderedCombinatoryAlgebra.{0} :=
    { carrier := Fin 3
      app := min
      app_mono := fun _ _ _ _ ha hb ↦ min_le_min ha hb
      kComb := 2
      sComb := 1
      kComb_app := by decide
      sComb_app := by decide }
  let fin3Filter : Filter fin3OCA :=
    { carrier := {x : Fin 3 | (1 : Fin 3) ≤ x}
      kComb_mem := by decide
      sComb_mem := by decide
      app_mem := fun a b ha hb ↦ show (1 : Fin 3) ≤ min a b from le_min ha hb }
  let c0 : Fin 3 := 0
  let c2 : Fin 3 := 2
  let p : Term fin3OCA.carrier ℕ := .app (.const c2) (.const c2)
  let q : Term fin3OCA.carrier ℕ := .const (fin3OCA.app c2 c2)
  have h0 : c0 ∉ fin3Filter := by
    intro hmem
    have hle : (1 : Fin 3) ≤ 0 := hmem
    exact absurd hle (by decide)
  have h2 : c2 ∈ fin3Filter := by
    change (1 : Fin 3) ≤ 2
    decide
  refine ⟨fin3OCA, fin3Filter, c0, p, q, h0, ⟨h2, h2⟩, h2,
    ⟨TermLe.of_app_const (A := fin3OCA) c2 c2,
      TermLe.of_const_app (A := fin3OCA) c2 c2⟩, ?_⟩
  intro h
  have hev := h.2.eval_le (fun _ ↦ c0)
  have hq : (bracketAbstract fin3OCA 0 q).eval fin3OCA (fun _ ↦ c0) = (2 : Fin 3) := rfl
  have hp : (bracketAbstract fin3OCA 0 p).eval fin3OCA (fun _ ↦ c0) = (1 : Fin 3) := rfl
  rw [hq, hp] at hev
  exact absurd hev (by decide)

end Counterexamples

end StandardCombinators

end Papers.arxiv_1410_5034
