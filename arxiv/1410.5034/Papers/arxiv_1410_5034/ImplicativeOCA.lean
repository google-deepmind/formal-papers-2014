module

public import Papers.arxiv_1410_5034.OrderedCombinatoryAlgebra

/-!
# Implicative and Krivine Ordered Combinatory Algebras (`arXiv:1410.5034v1`)

Formalization of Sections 3.2 and 3.3 (Implicative ordered combinatory algebras, Krivine ordered
combinatory algebras, and proper implicative quadruples) of
Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and Alexandre Miquel,
*Ordered combinatory algebras and realizability* (`main.tex`,
`arXiv:1410.5034v1`).

## Main declarations

- **Implicative and Krivine OCAs**: `ImplicativeOCA`, `ImplicativeOCA.ofInfComplete`,
  `ImplicativeOCA.toOCA`, `ImplicativeOCA.toFilter`, `ImplicativeOCA.neg`,
  `ImplicativeOCA.halfAdj_app`, `ImplicativeOCA.adjunctor_imp`, `KrivineOCA`, `KrivineOCA.toOCA`,
  `KrivineOCA.toFilter`, `KrivineOCA.cComb_mem_toFilter`.
- **Proper quadruples**: `ImplicativeQuadruple`, `ImplicativeQuadruple.ofInfComplete`,
  `ImplicativeQuadruple.app`, `ImplicativeQuadruple.kComb`, `ImplicativeQuadruple.sComb`,
  `ImplicativeQuadruple.eComb`, `ImplicativeQuadruple.cComb`, `ImplicativeQuadruple.IsProper`,
  `ImplicativeQuadruple.toKrivineOCA`.
- **Concrete witnesses**: `KrivineOCA.ofCompleteBooleanAlgebra`,
  `ImplicativeQuadruple.ofCompleteBooleanAlgebra`,
  `ImplicativeQuadruple.ofCompleteBooleanAlgebra_isProper`, `exists_nontrivial_krivineOCA_bool`.

## Source correspondence

Corresponds to Sections 3.2 and 3.3 of `main.tex`
(`arXiv:1410.5034v1`):

- Definition 3.7 (Section 3.2): `ImplicativeOCA`, `ImplicativeOCA.ofInfComplete`,
  `ImplicativeOCA.toOCA`, `ImplicativeOCA.toFilter`, `ImplicativeOCA.neg`,
  `ImplicativeOCA.halfAdj_app`, `ImplicativeOCA.adjunctor_imp`.
- Definition 3.8 (Section 3.3): `KrivineOCA`, `KrivineOCA.toOCA`, `KrivineOCA.toFilter`,
  `KrivineOCA.cComb_mem_toFilter`.
- Definition 3.9 (Section 3.3): `ImplicativeQuadruple`,
  `ImplicativeQuadruple.ofInfComplete`, `ImplicativeQuadruple.app`,
  `ImplicativeQuadruple.kComb`, `ImplicativeQuadruple.sComb`, `ImplicativeQuadruple.eComb`,
  `ImplicativeQuadruple.cComb`, `ImplicativeQuadruple.IsProper`.
- Theorem 3.10 (Section 3.3): `ImplicativeQuadruple.toKrivineOCA`,
  `KrivineOCA.ofCompleteBooleanAlgebra`, `ImplicativeQuadruple.ofCompleteBooleanAlgebra`,
  `ImplicativeQuadruple.ofCompleteBooleanAlgebra_isProper`, `exists_nontrivial_krivineOCA_bool`.
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u

section ImplicativeAndKrivineOCAs

/-- An implicative ordered combinatory algebra ($\mathrm{IOCA}$) consists of a complete lattice
(equivalently, inf-complete poset) equipped with monotone application `app`, implication `imp`
(antitonic in the first argument and monotone in the second), a filter subset `filter` closed under
`app`, and distinguished elements `kComb, sComb, eComb ∈ filter` satisfying the combinator axioms
and the half-adjunction / adjunctor axioms. -/
structure ImplicativeOCA : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Complete lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Monotone binary application operation. -/
  app : carrier → carrier → carrier
  /-- Monotonicity of `app` in both arguments. -/
  app_mono : ∀ ⦃a₁ a₂ b₁ b₂ : carrier⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → app a₁ b₁ ≤ app a₂ b₂
  /-- Binary implication operation. -/
  imp : carrier → carrier → carrier
  /-- Mixed variance of `imp`: antitonic in the first argument and monotone in the second. -/
  imp_mono : ∀ ⦃a₁ a₂ b₁ b₂ : carrier⦄, a₂ ≤ a₁ → b₁ ≤ b₂ → imp a₁ b₁ ≤ imp a₂ b₂
  /-- Distinguished filter subset closed under `app`. -/
  filter : Set carrier
  /-- Closure of `filter` under `app`. -/
  filter_app : ∀ ⦃a b : carrier⦄, a ∈ filter → b ∈ filter → app a b ∈ filter
  /-- Distinguished constant combinator $\mathsf{k}$. -/
  kComb : carrier
  /-- Distinguished substitution combinator $\mathsf{s}$. -/
  sComb : carrier
  /-- Distinguished adjunctor combinator $\mathsf{e}$. -/
  eComb : carrier
  /-- Membership of `kComb` in `filter`. -/
  kComb_mem : kComb ∈ filter
  /-- Membership of `sComb` in `filter`. -/
  sComb_mem : sComb ∈ filter
  /-- Membership of `eComb` in `filter`. -/
  eComb_mem : eComb ∈ filter
  /-- Reduction inequality $\mathsf{k} a b \le a$. -/
  kComb_app : ∀ a b : carrier, app (app kComb a) b ≤ a
  /-- Reduction inequality $\mathsf{s} a b c \le a c (b c)$. -/
  sComb_app : ∀ a b c : carrier, app (app (app sComb a) b) c ≤ app (app a c) (app b c)
  /-- Half-adjunction axiom: $a \le b \to c \implies a b \le c$. -/
  halfAdj : ∀ ⦃a b c : carrier⦄, a ≤ imp b c → app a b ≤ c
  /-- Adjunctor axiom: $a b \le c \implies \mathsf{e} a \le b \to c$. -/
  adjunctor_le : ∀ ⦃a b c : carrier⦄, app a b ≤ c → app eComb a ≤ imp b c

attribute [scoped instance] ImplicativeOCA.instCompleteLattice

namespace ImplicativeOCA

section Projections
variable (A : ImplicativeOCA.{u})

lemma app_mono_left {a₁ a₂ b : A.carrier} (h : a₁ ≤ a₂) : A.app a₁ b ≤ A.app a₂ b :=
  A.app_mono h le_rfl
lemma app_mono_right {a b₁ b₂ : A.carrier} (h : b₁ ≤ b₂) : A.app a b₁ ≤ A.app a b₂ :=
  A.app_mono le_rfl h
lemma imp_mono_left {a₁ a₂ b : A.carrier} (h : a₂ ≤ a₁) : A.imp a₁ b ≤ A.imp a₂ b :=
  A.imp_mono h le_rfl
lemma imp_mono_right {a b₁ b₂ : A.carrier} (h : b₁ ≤ b₂) : A.imp a b₁ ≤ A.imp a b₂ :=
  A.imp_mono le_rfl h

/-- Half-adjunction modus ponens inequality $(b \to c) b \le c$ in an `ImplicativeOCA`. -/
theorem halfAdj_app (b c : A.carrier) : A.app (A.imp b c) b ≤ c :=
  A.halfAdj (le_rfl : A.imp b c ≤ A.imp b c)

/-- Adjunctor implication inequality $\mathsf{e} a \le b \to a b$ in an `ImplicativeOCA`. -/
theorem adjunctor_imp (a b : A.carrier) : A.app A.eComb a ≤ A.imp b (A.app a b) :=
  A.adjunctor_le (le_rfl : A.app a b ≤ A.app a b)

/-- Underlying ordered combinatory algebra of an `ImplicativeOCA`. -/
def toOCA : OrderedCombinatoryAlgebra.{u} where
  carrier := A.carrier
  instPartialOrder := inferInstance
  app := A.app
  app_mono := A.app_mono
  kComb := A.kComb
  sComb := A.sComb
  kComb_app := A.kComb_app
  sComb_app := A.sComb_app

@[grind =] lemma toOCA_carrier : A.toOCA.carrier = A.carrier := rfl
@[simp, grind =] lemma toOCA_app (a b : A.carrier) : A.toOCA.app a b = A.app a b := rfl
@[simp, grind =] lemma toOCA_kComb : A.toOCA.kComb = A.kComb := rfl
@[simp, grind =] lemma toOCA_sComb : A.toOCA.sComb = A.sComb := rfl

/-- The distinguished filter of `A` viewed as a `Filter A.toOCA`. -/
def toFilter : Filter A.toOCA where
  carrier := A.filter
  kComb_mem := A.kComb_mem
  sComb_mem := A.sComb_mem
  app_mem := A.filter_app

@[simp, grind =] lemma mem_toFilter_iff (a : A.carrier) : a ∈ A.toFilter ↔ a ∈ A.filter := Iff.rfl

/-- Negation operation $\neg a := a \to \bot$ in an `ImplicativeOCA`. -/
def neg (a : A.carrier) : A.carrier := A.imp a ⊥

/-- Definitional expansion of `ImplicativeOCA.neg`. -/
lemma neg_def (a : A.carrier) : A.neg a = A.imp a ⊥ := rfl
lemma neg_antitone : Antitone A.neg := fun _ _ h ↦ A.imp_mono h le_rfl
lemma app_neg_le_bot (a : A.carrier) : A.app (A.neg a) a ≤ ⊥ :=
  A.halfAdj (le_rfl : A.neg a ≤ A.imp a ⊥)

end Projections

/-- Constructs an `ImplicativeOCA` from a partial order in which every subset has a greatest
lower bound (`IsGLB`), matching the inf-complete poset formulation. -/
noncomputable def ofInfComplete (α : Type u) [PartialOrder α]
    (hinf : ∀ s : Set α, ∃ b : α, IsGLB s b)
    (app : α → α → α)
    (app_mono : ∀ ⦃a₁ a₂ b₁ b₂ : α⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → app a₁ b₁ ≤ app a₂ b₂)
    (imp : α → α → α)
    (imp_mono : ∀ ⦃a₁ a₂ b₁ b₂ : α⦄, a₂ ≤ a₁ → b₁ ≤ b₂ → imp a₁ b₁ ≤ imp a₂ b₂)
    (filter : Set α)
    (filter_app : ∀ ⦃a b : α⦄, a ∈ filter → b ∈ filter → app a b ∈ filter)
    (kComb sComb eComb : α)
    (kComb_mem : kComb ∈ filter) (sComb_mem : sComb ∈ filter) (eComb_mem : eComb ∈ filter)
    (kComb_app : ∀ a b : α, app (app kComb a) b ≤ a)
    (sComb_app : ∀ a b c : α, app (app (app sComb a) b) c ≤ app (app a c) (app b c))
    (halfAdj : ∀ ⦃a b c : α⦄, a ≤ imp b c → app a b ≤ c)
    (adjunctor_le : ∀ ⦃a b c : α⦄, app a b ≤ c → app eComb a ≤ imp b c) :
    ImplicativeOCA.{u} :=
  let _instInf : InfSet α := ⟨fun s ↦ (hinf s).choose⟩
  let instCL : CompleteLattice α := completeLatticeOfInf α (fun s ↦ (hinf s).choose_spec)
  { carrier := α, instCompleteLattice := instCL, app := app, app_mono := app_mono, imp := imp,
    imp_mono := imp_mono, filter := filter, filter_app := filter_app, kComb := kComb,
    sComb := sComb, eComb := eComb, kComb_mem := kComb_mem, sComb_mem := sComb_mem,
    eComb_mem := eComb_mem, kComb_app := kComb_app, sComb_app := sComb_app, halfAdj := halfAdj,
    adjunctor_le := adjunctor_le }

end ImplicativeOCA

/-- A Krivine ordered combinatory algebra ($\mathrm{KOCA}$) is an implicative ordered combinatory
algebra equipped with a distinguished Peirce combinator `cComb ∈ filter` satisfying
`cComb ≤ imp (imp (imp a b) a) a` for all `a, b`. -/
structure KrivineOCA : Type (u + 1) extends ImplicativeOCA.{u} where
  /-- Distinguished control / Peirce combinator $\mathsf{c}$. -/
  cComb : carrier
  /-- Membership of `cComb` in `filter`. -/
  cComb_mem : cComb ∈ filter
  /-- Peirce's law axiom: $\mathsf{c} \le ((a \to b) \to a) \to a$. -/
  cComb_le : ∀ a b : carrier, cComb ≤ imp (imp (imp a b) a) a

namespace KrivineOCA

variable (K : KrivineOCA.{u})

/-- Underlying ordered combinatory algebra of a `KrivineOCA`. -/
def toOCA : OrderedCombinatoryAlgebra.{u} := K.toImplicativeOCA.toOCA

/-- Definitional expansion of `KrivineOCA.toOCA`. -/
lemma toOCA_def : K.toOCA = K.toImplicativeOCA.toOCA := rfl
@[grind =] lemma toOCA_carrier : K.toOCA.carrier = K.carrier := rfl
@[simp, grind =] lemma toOCA_app (a b : K.carrier) : K.toOCA.app a b = K.app a b := rfl
@[simp, grind =] lemma toOCA_kComb : K.toOCA.kComb = K.kComb := rfl
@[simp, grind =] lemma toOCA_sComb : K.toOCA.sComb = K.sComb := rfl

/-- The distinguished filter of a `KrivineOCA` viewed as a `Filter K.toOCA`. -/
def toFilter : Filter K.toOCA := K.toImplicativeOCA.toFilter

/-- Definitional expansion of `KrivineOCA.toFilter`. -/
lemma toFilter_def : K.toFilter = K.toImplicativeOCA.toFilter := rfl
@[simp, grind =] lemma mem_toFilter_iff (a : K.carrier) : a ∈ K.toFilter ↔ a ∈ K.filter := Iff.rfl

/-- `K.cComb` belongs to `K.toFilter`. -/
lemma cComb_mem_toFilter : K.cComb ∈ K.toFilter := K.cComb_mem

end KrivineOCA

end ImplicativeAndKrivineOCAs

section ProperQuadruples

/-- Minimal quadruple `(carrier, ≤, imp, filter)` consisting of a complete lattice, a mixed-variant
implication `imp`, and a candidate filter subset `filter`. -/
structure ImplicativeQuadruple : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Complete lattice structure on `carrier`. -/
  [instCompleteLattice : CompleteLattice carrier]
  /-- Binary implication operation. -/
  imp : carrier → carrier → carrier
  /-- Mixed variance of `imp`: antitonic in the first argument and monotone in the second. -/
  imp_mono : ∀ ⦃a₁ a₂ b₁ b₂ : carrier⦄, a₂ ≤ a₁ → b₁ ≤ b₂ → imp a₁ b₁ ≤ imp a₂ b₂
  /-- Candidate filter subset. -/
  filter : Set carrier

attribute [scoped instance] ImplicativeQuadruple.instCompleteLattice

namespace ImplicativeQuadruple

/-- Constructs an `ImplicativeQuadruple` from a partial order in which every subset has a
greatest lower bound (`IsGLB`), matching the inf-complete poset formulation. -/
noncomputable def ofInfComplete (α : Type u) [PartialOrder α]
    (hinf : ∀ s : Set α, ∃ b : α, IsGLB s b)
    (imp : α → α → α)
    (imp_mono : ∀ ⦃a₁ a₂ b₁ b₂ : α⦄, a₂ ≤ a₁ → b₁ ≤ b₂ → imp a₁ b₁ ≤ imp a₂ b₂)
    (filter : Set α) : ImplicativeQuadruple.{u} :=
  let _instInf : InfSet α := ⟨fun s ↦ (hinf s).choose⟩
  let instCL : CompleteLattice α := completeLatticeOfInf α (fun s ↦ (hinf s).choose_spec)
  { carrier := α, instCompleteLattice := instCL, imp := imp, imp_mono := imp_mono,
    filter := filter }

section DerivedOperations
variable (Q : ImplicativeQuadruple.{u})

/-- Derived application in an `ImplicativeQuadruple`: $a b := \inf \{c \mid a \le b \to c\}$. -/
def app (a b : Q.carrier) : Q.carrier := sInf {c : Q.carrier | a ≤ Q.imp b c}

/-- Definitional expansion of `ImplicativeQuadruple.app`. -/
lemma app_def (a b : Q.carrier) : Q.app a b = sInf {c : Q.carrier | a ≤ Q.imp b c} := rfl
lemma app_le_of_le_imp {a b c : Q.carrier} (h : a ≤ Q.imp b c) : Q.app a b ≤ c := sInf_le h
lemma le_app_iff {x a b : Q.carrier} : x ≤ Q.app a b ↔ ∀ c, a ≤ Q.imp b c → x ≤ c := le_sInf_iff

lemma app_mono ⦃a₁ a₂ b₁ b₂ : Q.carrier⦄ (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Q.app a₁ b₁ ≤ Q.app a₂ b₂ :=
  le_sInf fun _ hc ↦ sInf_le (le_trans ha (le_trans hc (Q.imp_mono hb le_rfl)))

/-- Derived constant combinator $\mathsf{k} := \inf \{a \to (b \to a) \mid a, b \in A\}$. -/
def kComb : Q.carrier := sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp a (Q.imp b a)}

/-- Definitional expansion of `ImplicativeQuadruple.kComb`. -/
lemma kComb_def : Q.kComb = sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp a (Q.imp b a)} :=
  rfl
lemma kComb_le_imp (a b : Q.carrier) : Q.kComb ≤ Q.imp a (Q.imp b a) := sInf_le ⟨a, b, rfl⟩

/-- Derived substitution combinator
$\mathsf{s} := \inf \{a \to (b \to (c \to (a c) (b c))) \mid a, b, c \in A\}$. -/
def sComb : Q.carrier :=
  sInf {x : Q.carrier |
    ∃ a b c : Q.carrier, x = Q.imp a (Q.imp b (Q.imp c (Q.app (Q.app a c) (Q.app b c))))}

/-- Definitional expansion of `ImplicativeQuadruple.sComb`. -/
lemma sComb_def :
    Q.sComb = sInf {x : Q.carrier |
      ∃ a b c : Q.carrier, x = Q.imp a (Q.imp b (Q.imp c (Q.app (Q.app a c) (Q.app b c))))} :=
  rfl
lemma sComb_le_imp (a b c : Q.carrier) :
    Q.sComb ≤ Q.imp a (Q.imp b (Q.imp c (Q.app (Q.app a c) (Q.app b c)))) := sInf_le ⟨a, b, c, rfl⟩

/-- Derived adjunctor $\mathsf{e} := \inf \{a \to (b \to a b) \mid a, b \in A\}$. -/
def eComb : Q.carrier :=
  sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp a (Q.imp b (Q.app a b))}

/-- Definitional expansion of `ImplicativeQuadruple.eComb`. -/
lemma eComb_def :
    Q.eComb = sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp a (Q.imp b (Q.app a b))} := rfl
lemma eComb_le_imp (a b : Q.carrier) : Q.eComb ≤ Q.imp a (Q.imp b (Q.app a b)) :=
  sInf_le ⟨a, b, rfl⟩

/-- Derived Peirce combinator $\mathsf{c} := \inf \{((a \to b) \to a) \to a \mid a, b \in A\}$. -/
def cComb : Q.carrier :=
  sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp (Q.imp (Q.imp a b) a) a}

/-- Definitional expansion of `ImplicativeQuadruple.cComb`. -/
lemma cComb_def :
    Q.cComb = sInf {x : Q.carrier | ∃ a b : Q.carrier, x = Q.imp (Q.imp (Q.imp a b) a) a} := rfl
lemma cComb_le_imp (a b : Q.carrier) : Q.cComb ≤ Q.imp (Q.imp (Q.imp a b) a) a :=
  sInf_le ⟨a, b, rfl⟩

end DerivedOperations

/-- Properness condition on an `ImplicativeQuadruple`: `Q.filter` is closed under `Q.app` and
contains `Q.kComb`, `Q.sComb`, `Q.eComb`, and `Q.cComb`. -/
structure IsProper (Q : ImplicativeQuadruple.{u}) : Prop where
  /-- Closure of `Q.filter` under the derived application `Q.app`. -/
  app_mem : ∀ ⦃a b : Q.carrier⦄, a ∈ Q.filter → b ∈ Q.filter → Q.app a b ∈ Q.filter
  /-- Membership of the derived combinator `Q.kComb` in `Q.filter`. -/
  kComb_mem : Q.kComb ∈ Q.filter
  /-- Membership of the derived combinator `Q.sComb` in `Q.filter`. -/
  sComb_mem : Q.sComb ∈ Q.filter
  /-- Membership of the derived adjunctor `Q.eComb` in `Q.filter`. -/
  eComb_mem : Q.eComb ∈ Q.filter
  /-- Membership of the derived Peirce combinator `Q.cComb` in `Q.filter`. -/
  cComb_mem : Q.cComb ∈ Q.filter

/-- Every proper implicative quadruple `Q` induces a Krivine ordered combinatory algebra
`Q.toKrivineOCA`. -/
def toKrivineOCA (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) : KrivineOCA.{u} where
  carrier := Q.carrier
  instCompleteLattice := Q.instCompleteLattice
  app := Q.app
  app_mono := Q.app_mono
  imp := Q.imp
  imp_mono := Q.imp_mono
  filter := Q.filter
  filter_app := hQ.app_mem
  kComb := Q.kComb
  sComb := Q.sComb
  eComb := Q.eComb
  kComb_mem := hQ.kComb_mem
  sComb_mem := hQ.sComb_mem
  eComb_mem := hQ.eComb_mem
  kComb_app a b := Q.app_le_of_le_imp (Q.app_le_of_le_imp (Q.kComb_le_imp a b))
  sComb_app a b c :=
    Q.app_le_of_le_imp (Q.app_le_of_le_imp (Q.app_le_of_le_imp (Q.sComb_le_imp a b c)))
  halfAdj _ _ _ h := Q.app_le_of_le_imp h
  adjunctor_le a b _ h := Q.app_le_of_le_imp
    (le_trans (Q.eComb_le_imp a b) (Q.imp_mono le_rfl (Q.imp_mono le_rfl h)))
  cComb := Q.cComb
  cComb_mem := hQ.cComb_mem
  cComb_le := Q.cComb_le_imp

@[grind =] lemma toKrivineOCA_carrier (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).carrier = Q.carrier := rfl
@[simp, grind =] lemma toKrivineOCA_app (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper)
    (a b : Q.carrier) : (Q.toKrivineOCA hQ).app a b = Q.app a b := rfl
@[simp, grind =] lemma toKrivineOCA_imp (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper)
    (a b : Q.carrier) : (Q.toKrivineOCA hQ).imp a b = Q.imp a b := rfl
@[simp, grind =] lemma toKrivineOCA_filter (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).filter = Q.filter := rfl
@[simp, grind =] lemma toKrivineOCA_kComb (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).kComb = Q.kComb := rfl
@[simp, grind =] lemma toKrivineOCA_sComb (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).sComb = Q.sComb := rfl
@[simp, grind =] lemma toKrivineOCA_eComb (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).eComb = Q.eComb := rfl
@[simp, grind =] lemma toKrivineOCA_cComb (Q : ImplicativeQuadruple.{u}) (hQ : Q.IsProper) :
    (Q.toKrivineOCA hQ).cComb = Q.cComb := rfl

end ImplicativeQuadruple

section ConcreteWitnesses

/-- Any complete Boolean algebra `B` forms a Krivine ordered combinatory algebra with application
`⊓`, implication `⇨`, truth filter `{⊤}`, and all combinators equal to `⊤`. -/
def KrivineOCA.ofCompleteBooleanAlgebra (B : Type u) [CompleteBooleanAlgebra B] :
    KrivineOCA.{u} where
  carrier := B
  instCompleteLattice := inferInstance
  app a b := a ⊓ b
  app_mono _ _ _ _ ha hb := inf_le_inf ha hb
  imp a b := a ⇨ b
  imp_mono _ _ _ _ ha hb := himp_le_himp ha hb
  filter := {⊤}
  filter_app a b ha hb := by
    simp only [Set.mem_singleton_iff] at ha hb ⊢
    rw [ha, hb, inf_idem]
  kComb := ⊤
  sComb := ⊤
  eComb := ⊤
  kComb_mem := Set.mem_singleton ⊤
  sComb_mem := Set.mem_singleton ⊤
  eComb_mem := Set.mem_singleton ⊤
  kComb_app _ _ := by simp only [top_inf_eq]; exact inf_le_left
  sComb_app _ _ c := by
    simp only [top_inf_eq]
    exact le_inf (inf_le_inf_right c inf_le_left) (inf_le_inf_right c inf_le_right)
  halfAdj _ _ _ h := le_himp_iff.mp h
  adjunctor_le _ _ _ h := by simp only [top_inf_eq]; exact le_himp_iff.mpr h
  cComb := ⊤
  cComb_mem := Set.mem_singleton ⊤
  cComb_le a b := by
    refine le_himp_iff.mpr ?_
    rw [top_inf_eq, himp_eq, himp_eq, compl_sup, compl_compl]
    exact sup_le le_rfl inf_le_right

namespace KrivineOCA
variable (B : Type u) [CompleteBooleanAlgebra B]

@[grind =] lemma ofCompleteBooleanAlgebra_carrier :
    (ofCompleteBooleanAlgebra B).carrier = B := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_app (a b : B) :
    (ofCompleteBooleanAlgebra B).app a b = a ⊓ b := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_imp (a b : B) :
    (ofCompleteBooleanAlgebra B).imp a b = a ⇨ b := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_filter :
    (ofCompleteBooleanAlgebra B).filter = {⊤} := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_kComb :
    (ofCompleteBooleanAlgebra B).kComb = ⊤ := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_sComb :
    (ofCompleteBooleanAlgebra B).sComb = ⊤ := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_eComb :
    (ofCompleteBooleanAlgebra B).eComb = ⊤ := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_cComb :
    (ofCompleteBooleanAlgebra B).cComb = ⊤ := rfl

end KrivineOCA

/-- The canonical implicative quadruple associated with a complete Boolean algebra `B`, with
implication `⇨` and filter `{⊤}`. -/
def ImplicativeQuadruple.ofCompleteBooleanAlgebra (B : Type u) [CompleteBooleanAlgebra B] :
    ImplicativeQuadruple.{u} where
  carrier := B
  instCompleteLattice := inferInstance
  imp a b := a ⇨ b
  imp_mono _ _ _ _ ha hb := himp_le_himp ha hb
  filter := {⊤}

namespace ImplicativeQuadruple
variable (B : Type u) [CompleteBooleanAlgebra B]

@[grind =] lemma ofCompleteBooleanAlgebra_carrier :
    (ofCompleteBooleanAlgebra B).carrier = B := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_imp (a b : B) :
    (ofCompleteBooleanAlgebra B).imp a b = a ⇨ b := rfl
@[simp, grind =] lemma ofCompleteBooleanAlgebra_filter :
    (ofCompleteBooleanAlgebra B).filter = {⊤} := rfl

@[simp, grind =] lemma ofCompleteBooleanAlgebra_app (a b : B) :
    (ofCompleteBooleanAlgebra B).app a b = a ⊓ b := by
  refine le_antisymm ?_ ?_
  · exact app_le_of_le_imp (ofCompleteBooleanAlgebra B) (show a ≤ b ⇨ a ⊓ b from
      le_himp_iff.mpr le_rfl)
  · refine le_sInf fun (c : B) (hc : a ≤ b ⇨ c) ↦ le_himp_iff.mp hc

@[simp, grind =] lemma ofCompleteBooleanAlgebra_kComb :
    (ofCompleteBooleanAlgebra B).kComb = ⊤ := by
  refine top_le_iff.mp (le_sInf fun (x : B) ⟨(a : B), (b : B), hx⟩ ↦ ?_)
  change (⊤ : B) ≤ x
  rw [hx]
  exact le_himp_iff.mpr (le_himp_iff.mpr (by rw [top_inf_eq]; exact inf_le_left))

@[simp, grind =] lemma ofCompleteBooleanAlgebra_sComb :
    (ofCompleteBooleanAlgebra B).sComb = ⊤ := by
  refine top_le_iff.mp (le_sInf fun (x : B) ⟨(a : B), (b : B), (c : B), hx⟩ ↦ ?_)
  change (⊤ : B) ≤ x
  rw [hx]
  change (⊤ : B) ≤ a ⇨ b ⇨ c ⇨ ((ofCompleteBooleanAlgebra B).app
    ((ofCompleteBooleanAlgebra B).app a c) ((ofCompleteBooleanAlgebra B).app b c))
  rw [ofCompleteBooleanAlgebra_app, ofCompleteBooleanAlgebra_app, ofCompleteBooleanAlgebra_app]
  refine le_himp_iff.mpr (le_himp_iff.mpr (le_himp_iff.mpr ?_))
  simp only [top_inf_eq]
  exact le_inf (inf_le_inf_right c inf_le_left) (inf_le_inf_right c inf_le_right)

@[simp, grind =] lemma ofCompleteBooleanAlgebra_eComb :
    (ofCompleteBooleanAlgebra B).eComb = ⊤ := by
  refine top_le_iff.mp (le_sInf fun (x : B) ⟨(a : B), (b : B), hx⟩ ↦ ?_)
  change (⊤ : B) ≤ x
  rw [hx]
  change (⊤ : B) ≤ a ⇨ b ⇨ (ofCompleteBooleanAlgebra B).app a b
  rw [ofCompleteBooleanAlgebra_app]
  exact le_himp_iff.mpr (le_himp_iff.mpr (by rw [top_inf_eq]))

@[simp, grind =] lemma ofCompleteBooleanAlgebra_cComb :
    (ofCompleteBooleanAlgebra B).cComb = ⊤ := by
  refine top_le_iff.mp (le_sInf fun (x : B) ⟨(a : B), (b : B), hx⟩ ↦ ?_)
  change (⊤ : B) ≤ x
  rw [hx]
  change (⊤ : B) ≤ ((a ⇨ b) ⇨ a) ⇨ a
  refine le_himp_iff.mpr ?_
  rw [top_inf_eq, himp_eq, himp_eq, compl_sup, compl_compl]
  exact sup_le le_rfl inf_le_right

/-- For every complete Boolean algebra `B`, `ImplicativeQuadruple.ofCompleteBooleanAlgebra B` is
proper. -/
theorem ofCompleteBooleanAlgebra_isProper :
    (ofCompleteBooleanAlgebra B).IsProper where
  app_mem (a : B) (b : B) (ha : a ∈ ({⊤} : Set B)) (hb : b ∈ ({⊤} : Set B)) := by
    rw [Set.mem_singleton_iff] at ha hb
    change (ofCompleteBooleanAlgebra B).app a b ∈ ({⊤} : Set B)
    rw [ofCompleteBooleanAlgebra_app, ha, hb, inf_idem]
    exact Set.mem_singleton ⊤
  kComb_mem := by
    change (ofCompleteBooleanAlgebra B).kComb ∈ ({⊤} : Set B)
    rw [ofCompleteBooleanAlgebra_kComb]; exact Set.mem_singleton ⊤
  sComb_mem := by
    change (ofCompleteBooleanAlgebra B).sComb ∈ ({⊤} : Set B)
    rw [ofCompleteBooleanAlgebra_sComb]; exact Set.mem_singleton ⊤
  eComb_mem := by
    change (ofCompleteBooleanAlgebra B).eComb ∈ ({⊤} : Set B)
    rw [ofCompleteBooleanAlgebra_eComb]; exact Set.mem_singleton ⊤
  cComb_mem := by
    change (ofCompleteBooleanAlgebra B).cComb ∈ ({⊤} : Set B)
    rw [ofCompleteBooleanAlgebra_cComb]; exact Set.mem_singleton ⊤

end ImplicativeQuadruple

/-- Nontriviality witness on `Bool`: `KrivineOCA.ofCompleteBooleanAlgebra Bool` and
`ImplicativeQuadruple.ofCompleteBooleanAlgebra Bool` are nontrivial, proper, and have a strict
truth filter (`⊤ ∈ filter`, `⊥ ∉ filter`). -/
theorem exists_nontrivial_krivineOCA_bool :
    ∃ K : KrivineOCA.{0},
      Nontrivial K.carrier ∧ (⊤ : K.carrier) ∈ K.filter ∧ (⊥ : K.carrier) ∉ K.filter ∧
        K.app (⊤ : K.carrier) ⊥ = ⊥ ∧
        (ImplicativeQuadruple.ofCompleteBooleanAlgebra Bool).IsProper := by
  refine ⟨KrivineOCA.ofCompleteBooleanAlgebra Bool, ⟨⟨(⊥ : Bool), ⊤, Bool.false_ne_true⟩⟩, ?_,
    ?_, ?_, ImplicativeQuadruple.ofCompleteBooleanAlgebra_isProper Bool⟩
  · change (⊤ : Bool) ∈ ({⊤} : Set Bool); simp
  · change (⊥ : Bool) ∉ ({⊤} : Set Bool); simp
  · change (⊤ : Bool) ⊓ ⊥ = ⊥; simp

end ConcreteWitnesses

end ProperQuadruples

end Papers.arxiv_1410_5034
