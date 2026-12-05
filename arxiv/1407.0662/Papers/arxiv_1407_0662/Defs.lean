module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Section II: Chemical Reaction Networks, Monotone Kinetics, and Graphical Structure

Formalizes Section II of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`):
orthants, `realSign`, `vecSupport`, `ReactionNetwork`, stoichiometry matrix $\Gamma = \beta -
\alpha$, standing assumptions **AG1**--**AG2**, admissible monotone kinetics $\mathscr{K}_\Gamma$
(**A1--A4**, including mass-action kinetics), ODE solutions, stoichiometric compatibility classes
$\mathscr{C}_{x_0}$, equilibria $E_{x_0}$, conservation laws, bipartite species-reaction graphs,
ancestors $\mathscr{A}(\mathbf{R}_j)$, siphons, deadlocks, criticality, and siphon subnetworks.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## Notation, Orthants, Sign, and Support -/

/-- Closed nonnegative orthant $\bar{\mathbb{R}}_+^S = \{x \mid \forall i, 0 \le x_i\}$. -/
@[expose]
def nonnegOrthant (S : Type*) : Set (S → ℝ) := {x | ∀ i, 0 ≤ x i}

lemma nonnegOrthant_def (S : Type*) : nonnegOrthant S = {x | ∀ i, 0 ≤ x i} := by rfl

@[simp]
lemma mem_nonnegOrthant_iff {S : Type*} {x : S → ℝ} :
    x ∈ nonnegOrthant S ↔ ∀ i, 0 ≤ x i := by rfl

/-- Open positive orthant $\mathbb{R}_+^S = \{x \mid \forall i, 0 < x_i\}$ ($x \gg 0$). -/
@[expose]
def posOrthant (S : Type*) : Set (S → ℝ) := {x | ∀ i, 0 < x i}

lemma posOrthant_def (S : Type*) : posOrthant S = {x | ∀ i, 0 < x i} := by rfl

@[simp]
lemma mem_posOrthant_iff {S : Type*} {x : S → ℝ} :
    x ∈ posOrthant S ↔ ∀ i, 0 < x i := by rfl

lemma posOrthant_subset_nonnegOrthant (S : Type*) :
    posOrthant S ⊆ nonnegOrthant S := fun _ hx i ↦ (hx i).le

lemma isClosed_nonnegOrthant (S : Type*) : IsClosed (nonnegOrthant S) := by
  rw [nonnegOrthant_def]
  have h : {x : S → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : S, {x : S → ℝ | 0 ≤ x i} := by ext; simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

lemma isOpen_posOrthant (S : Type*) [Finite S] : IsOpen (posOrthant S) := by
  rw [posOrthant_def]
  have h : {x : S → ℝ | ∀ i, 0 < x i} = ⋂ i : S, {x : S → ℝ | 0 < x i} := by ext; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

lemma convex_nonnegOrthant (S : Type*) : Convex ℝ (nonnegOrthant S) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

lemma convex_posOrthant (S : Type*) : Convex ℝ (posOrthant S) := by
  intro x hx y hy a b ha hb hab i
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

lemma uniqueDiffOn_nonnegOrthant (S : Type*) [Finite S] :
    UniqueDiffOn ℝ (nonnegOrthant S) := by
  refine uniqueDiffOn_convex (convex_nonnegOrthant S) ?_
  have hsub : posOrthant S ⊆ interior (nonnegOrthant S) :=
    interior_maximal (posOrthant_subset_nonnegOrthant S) (isOpen_posOrthant S)
  exact ⟨fun _ ↦ 1, hsub fun _ ↦ zero_lt_one⟩

/-- Semipositivity $x > 0$ (Notation, p. 2): $x \ge 0$ with some $x_i > 0$. -/
def IsSemipositive {S : Type*} (x : S → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i

lemma isSemipositive_def {S : Type*} (x : S → ℝ) :
    IsSemipositive x ↔ (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i := by rfl

/-- Real sign function $\mathrm{sgn}(a) \in \{-1, 0, 1\}$. -/
noncomputable def realSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

lemma realSign_def (a : ℝ) :
    realSign a = if 0 < a then 1 else if a < 0 then -1 else 0 := by rfl

@[simp]
lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

lemma realSign_of_pos {a : ℝ} (ha : 0 < a) : realSign a = 1 := by
  rw [realSign]; split_ifs; rfl

lemma realSign_of_neg {a : ℝ} (ha : a < 0) : realSign a = -1 := by
  rw [realSign]; split_ifs with h1
  · exfalso; linarith
  · rfl

@[simp]
lemma realSign_neg (a : ℝ) : realSign (-a) = -realSign a := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · rw [realSign_of_pos ha, realSign_of_neg (neg_lt_zero.mpr ha)]
  · simp
  · rw [realSign_of_neg ha, realSign_of_pos (neg_pos.mpr ha), neg_neg]

lemma realSign_eq_zero_iff {a : ℝ} : realSign a = 0 ↔ a = 0 := by
  rw [realSign]; split_ifs with h1 h2 <;> constructor <;> intro h <;> linarith

lemma realSign_mul_self_nonneg (a : ℝ) : 0 ≤ realSign a * a := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · rw [realSign_of_pos ha, one_mul]; exact ha.le
  · simp
  · rw [realSign_of_neg ha]; linarith

/-- Coordinate support $\mathrm{supp}(x) = \{i \mid x_i \ne 0\}$. -/
def vecSupport {S : Type*} (x : S → ℝ) : Set S := {i | x i ≠ 0}

lemma vecSupport_def {S : Type*} (x : S → ℝ) : vecSupport x = {i | x i ≠ 0} := by rfl

@[simp]
lemma mem_vecSupport_iff {S : Type*} {x : S → ℝ} {i : S} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by rfl

/-! ## Section II.A: Chemical Reaction Networks, Stoichiometry, and Kinetics $\mathscr{K}_\Gamma$ -/

/-- A chemical reaction network $(\mathscr{S}, \mathscr{R})$ with reactant coefficients
$\alpha_{ij} \in \mathbb{N}$ and product coefficients $\beta_{ij} \in \mathbb{N}$
(`\eqref{e.reaction}`). -/
@[ext]
structure ReactionNetwork (S R : Type*) where
  /-- Reactant stoichiometric matrix $\alpha \in \mathbb{N}^{S \times R}$. -/
  alpha : Matrix S R ℕ
  /-- Product stoichiometric matrix $\beta \in \mathbb{N}^{S \times R}$. -/
  beta : Matrix S R ℕ

namespace ReactionNetwork

variable {S R : Type*} (N : ReactionNetwork S R)

/-- Real stoichiometry matrix $\Gamma_{ij} = \beta_{ij} - \alpha_{ij}$ (Section II.A). -/
def stoichMatrix : Matrix S R ℝ :=
  Matrix.of fun i j ↦ (N.beta i j : ℝ) - (N.alpha i j : ℝ)

lemma stoichMatrix_def :
    N.stoichMatrix = Matrix.of fun i j ↦ (N.beta i j : ℝ) - (N.alpha i j : ℝ) := by rfl

@[simp]
lemma stoichMatrix_apply (i : S) (j : R) :
    N.stoichMatrix i j = (N.beta i j : ℝ) - (N.alpha i j : ℝ) := by rfl

/-- Underlying `ReactionNetwork` of an upstream `ODE.MassActionNetwork`. -/
def ofMassActionNetwork {κ α : Type*} (M : ODE.MassActionNetwork S κ R α) :
    ReactionNetwork S R where
  alpha i j := M.complexMatrix i (M.sourceComplex j)
  beta i j := M.complexMatrix i (M.targetComplex j)

@[simp]
lemma ofMassActionNetwork_alpha {κ α : Type*} (M : ODE.MassActionNetwork S κ R α) (i : S) (j : R) :
    (ofMassActionNetwork M).alpha i j = M.complexMatrix i (M.sourceComplex j) := by rfl

@[simp]
lemma ofMassActionNetwork_beta {κ α : Type*} (M : ODE.MassActionNetwork S κ R α) (i : S) (j : R) :
    (ofMassActionNetwork M).beta i j = M.complexMatrix i (M.targetComplex j) := by rfl

lemma stoichMatrix_ofMassActionNetwork {κ α : Type*} (M : ODE.MassActionNetwork S κ R α) :
    (ofMassActionNetwork M).stoichMatrix = M.stoichiometricMatrixRing ℝ := by
  ext i j; simp

/-- Canonical upstream `ODE.MassActionNetwork` realization of `N` with rate constants `k`. -/
def toMassActionNetwork (k : R → ℝ) : ODE.MassActionNetwork S (R ⊕ R) R ℝ where
  complexMatrix := Matrix.of fun i u ↦ Sum.elim (N.alpha i) (N.beta i) u
  sourceComplex := Sum.inl
  targetComplex := Sum.inr
  rate := k

@[simp]
lemma ofMassActionNetwork_toMassActionNetwork (k : R → ℝ) :
    ofMassActionNetwork (N.toMassActionNetwork k) = N := by
  ext i j <;> rfl

@[simp]
lemma stoichiometricMatrixRing_toMassActionNetwork (k : R → ℝ) :
    (N.toMassActionNetwork k).stoichiometricMatrixRing ℝ = N.stoichMatrix := by
  rw [← stoichMatrix_ofMassActionNetwork, ofMassActionNetwork_toMassActionNetwork]

/-- Mass-action reaction rate vector $R_j(x) = k_j \prod_i x_i^{\alpha_{ij}}$
(`\eqref{e.mass_action}`). -/
@[expose]
def massActionKinetics [Fintype S] (k : R → ℝ) (x : S → ℝ) : R → ℝ :=
  (N.toMassActionNetwork k).massActionFlux x

lemma massActionKinetics_def [Fintype S] (k : R → ℝ) (x : S → ℝ) :
    N.massActionKinetics k x = (N.toMassActionNetwork k).massActionFlux x := by rfl

@[simp]
lemma massActionKinetics_apply [Fintype S] (k : R → ℝ) (x : S → ℝ) (j : R) :
    N.massActionKinetics k x j = k j * ∏ i : S, x i ^ N.alpha i j := by rfl

/-- **Assumption AG1** (no autocatalysis): $\alpha_{ij} \beta_{ij} = 0$ for all $i, j$. -/
def NoAutocatalysis : Prop := ∀ i j, N.alpha i j * N.beta i j = 0

lemma noAutocatalysis_def :
    N.NoAutocatalysis ↔ ∀ i j, N.alpha i j * N.beta i j = 0 := by rfl

/-- **Assumption AG2**: $\exists v \in \ker \Gamma$ with $v \gg 0$. -/
def HasPositiveFluxInKer [Fintype R] : Prop :=
  ∃ v ∈ posOrthant R, N.stoichMatrix *ᵥ v = 0

lemma hasPositiveFluxInKer_def [Fintype R] :
    N.HasPositiveFluxInKer ↔ ∃ v ∈ posOrthant R, N.stoichMatrix *ᵥ v = 0 := by rfl

/-- Standing structural assumptions **AG1** and **AG2** defining $\mathscr{N}_\Gamma$. -/
def IsWellPosedNetwork [Fintype R] : Prop :=
  N.NoAutocatalysis ∧ N.HasPositiveFluxInKer

lemma isWellPosedNetwork_def [Fintype R] :
    N.IsWellPosedNetwork ↔ N.NoAutocatalysis ∧ N.HasPositiveFluxInKer := by rfl

end ReactionNetwork

/-- Partial-derivative Jacobian $\frac{\partial R}{\partial x}(x) \in \mathbb{R}^{R \times S}$
within $\bar{\mathbb{R}}_+^S$. -/
noncomputable def rateJacobian {S R : Type*} [DecidableEq S]
    (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) : Matrix R S ℝ :=
  Matrix.of fun j i ↦
    fderivWithin ℝ (fun y ↦ R_rate y j) (nonnegOrthant S) x (Pi.single i 1)

lemma rateJacobian_def {S R : Type*} [DecidableEq S]
    (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) :
    rateJacobian R_rate x = Matrix.of fun j i ↦
      fderivWithin ℝ (fun y ↦ R_rate y j) (nonnegOrthant S) x (Pi.single i 1) := by rfl

@[simp]
lemma rateJacobian_apply {S R : Type*} [DecidableEq S]
    (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) (j : R) (i : S) :
    rateJacobian R_rate x j i =
      fderivWithin ℝ (fun y ↦ R_rate y j) (nonnegOrthant S) x (Pi.single i 1) := by rfl

lemma rateJacobian_apply_of_differentiableAt {S R : Type*} [Finite S] [DecidableEq S]
    {R_rate : (S → ℝ) → (R → ℝ)} {x : S → ℝ} (hx : x ∈ nonnegOrthant S) (j : R)
    (hd : DifferentiableAt ℝ (fun y ↦ R_rate y j) x) :
    rateJacobian R_rate x j = fun i ↦ fderiv ℝ (fun y ↦ R_rate y j) x (Pi.single i 1) := by
  ext i
  rw [rateJacobian_apply, hd.fderivWithin (uniqueDiffOn_nonnegOrthant S x hx)]

/-- Admissible reaction rate vector $R \in \mathscr{K}_\Gamma$ satisfying **A1--A4**
(Section II.A, L211--221). -/
structure IsAdmissibleKinetics {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) : Prop where
  /-- Reaction rates map $\bar{\mathbb{R}}_+^S$ into $\bar{\mathbb{R}}_+^R$. -/
  mapsTo_nonneg : ∀ x ∈ nonnegOrthant S, R_rate x ∈ nonnegOrthant R
  /-- **A1**: $R$ is $C^1$ on $\bar{\mathbb{R}}_+^S$. -/
  contDiffOn : ContDiffOn ℝ 1 R_rate (nonnegOrthant S)
  /-- **A2**: $x_i = 0 \implies R_j(x) = 0$ whenever $\alpha_{ij} > 0$. -/
  zero_of_reactant_zero :
    ∀ x ∈ nonnegOrthant S, ∀ i j, 0 < N.alpha i j → x i = 0 → R_rate x j = 0
  /-- **A3** (`\eqref{e.rate_mono}`): $\frac{\partial R_j}{\partial x_i}(x) \ge 0$ if
  $\alpha_{ij} > 0$, and $= 0$ if $\alpha_{ij} = 0$. -/
  monotone_reactants :
    ∀ x ∈ nonnegOrthant S, ∀ i j,
      (0 < N.alpha i j → 0 ≤ rateJacobian R_rate x j i) ∧
      (N.alpha i j = 0 → rateJacobian R_rate x j i = 0)
  /-- **A4**: $\frac{\partial R_j}{\partial x_i}(x) > 0$ on $\mathbb{R}_+^S$ whenever
  $\alpha_{ij} > 0$. -/
  strict_pos_interior :
    ∀ x ∈ posOrthant S, ∀ i j, 0 < N.alpha i j → 0 < rateJacobian R_rate x j i

/-! ## Section II.A--B: ODE Solutions, Compatibility Classes, Conservation Laws, and Graphs -/

namespace ReactionNetwork

variable {S R : Type*} (N : ReactionNetwork S R)

/-- Drift vector field $F(x) = \Gamma R(x)$ (`\eqref{e.ode}`). -/
def drift [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) : S → ℝ :=
  N.stoichMatrix *ᵥ R_rate x

lemma drift_def [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) :
    N.drift R_rate x = N.stoichMatrix *ᵥ R_rate x := by rfl

@[simp]
lemma drift_apply [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) (i : S) :
    N.drift R_rate x i = (N.stoichMatrix *ᵥ R_rate x) i := by rfl

/-- Forward-in-time solution $x \colon [0, \infty) \to \bar{\mathbb{R}}_+^S$ of
$\dot{x}(t) = \Gamma R(x(t))$ (`\eqref{e.ode}`). -/
def IsCRNSolution [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x : ℝ → S → ℝ) : Prop :=
  (∀ t ≥ 0, x t ∈ nonnegOrthant S) ∧
    ∀ t ≥ 0, HasDerivWithinAt x (N.drift R_rate (x t)) (Ici 0) t

lemma isCRNSolution_def [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x : ℝ → S → ℝ) :
    N.IsCRNSolution R_rate x ↔
      (∀ t ≥ 0, x t ∈ nonnegOrthant S) ∧
        ∀ t ≥ 0, HasDerivWithinAt x (N.drift R_rate (x t)) (Ici 0) t := by rfl

/-- Stoichiometric compatibility class
$\mathscr{C}_{x_0} = (\{x_0\} + \mathrm{Im}(\Gamma)) \cap \bar{\mathbb{R}}_+^S$. -/
def stoichClass [Fintype R] (x₀ : S → ℝ) : Set (S → ℝ) :=
  {x ∈ nonnegOrthant S | ∃ w : R → ℝ, x = x₀ + N.stoichMatrix *ᵥ w}

lemma stoichClass_def [Fintype R] (x₀ : S → ℝ) :
    N.stoichClass x₀ =
      {x ∈ nonnegOrthant S | ∃ w : R → ℝ, x = x₀ + N.stoichMatrix *ᵥ w} := by rfl

@[simp]
lemma mem_stoichClass_iff [Fintype R] {x₀ x : S → ℝ} :
    x ∈ N.stoichClass x₀ ↔
      x ∈ nonnegOrthant S ∧ ∃ w : R → ℝ, x = x₀ + N.stoichMatrix *ᵥ w := by rfl

/-- Equilibrium set $E_{x_0} = \{x \in \mathscr{C}_{x_0} \mid \Gamma R(x) = 0\}$. -/
def equilibriumSet [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) : Set (S → ℝ) :=
  {x ∈ N.stoichClass x₀ | N.drift R_rate x = 0}

lemma equilibriumSet_def [Fintype R] (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) :
    N.equilibriumSet R_rate x₀ = {x ∈ N.stoichClass x₀ | N.drift R_rate x = 0} := by rfl

@[simp]
lemma mem_equilibriumSet_iff [Fintype R] {R_rate : (S → ℝ) → (R → ℝ)} {x₀ x : S → ℝ} :
    x ∈ N.equilibriumSet R_rate x₀ ↔ x ∈ N.stoichClass x₀ ∧ N.drift R_rate x = 0 := by rfl

/-- A conservation law ($P$-semiflow): $d > 0$ (semipositive) with $d^T \Gamma = 0$. -/
def IsConservationLaw [Fintype S] (d : S → ℝ) : Prop :=
  IsSemipositive d ∧ d ᵥ* N.stoichMatrix = 0

lemma isConservationLaw_def [Fintype S] (d : S → ℝ) :
    N.IsConservationLaw d ↔ IsSemipositive d ∧ d ᵥ* N.stoichMatrix = 0 := by rfl

/-- Conservative network: $\exists d \gg 0$ with $d^T \Gamma = 0$ (L249). -/
def IsConservative [Fintype S] : Prop :=
  ∃ d ∈ posOrthant S, d ᵥ* N.stoichMatrix = 0

lemma isConservative_def [Fintype S] :
    N.IsConservative ↔ ∃ d ∈ posOrthant S, d ᵥ* N.stoichMatrix = 0 := by rfl

/-- Directed edges of the bipartite CRN graph $(\mathbf{V}_S, \mathbf{V}_R, \mathbf{E},
\mathbf{W})$ (`\S\ref{sec.graphical}`, L260--269). -/
@[expose]
def IsBipartiteEdge : S ⊕ R → S ⊕ R → Prop
  | Sum.inl i, Sum.inr j => 0 < N.alpha i j
  | Sum.inr j, Sum.inl i => 0 < N.beta i j
  | _, _ => False

/-- Edge weight function $W \colon \mathbf{V} \times \mathbf{V} \to \mathbb{N}$ (L269). -/
@[expose]
def bipartiteWeight : S ⊕ R → S ⊕ R → ℕ
  | Sum.inl i, Sum.inr j => N.alpha i j
  | Sum.inr j, Sum.inl i => N.beta i j
  | _, _ => 0

/-- Reactant species set $M_j = \{i \in S \mid \alpha_{ij} > 0\}$ of reaction $j$. -/
def reactantsOf (j : R) : Set S := {i | 0 < N.alpha i j}

lemma reactantsOf_def (j : R) : N.reactantsOf j = {i | 0 < N.alpha i j} := by rfl

@[simp]
lemma mem_reactantsOf_iff {j : R} {i : S} :
    i ∈ N.reactantsOf j ↔ 0 < N.alpha i j := by rfl

/-- Set of inflow reactions $\mathcal{I} = \{j \in R \mid M_j = \emptyset\}$ (L270). -/
def inflowReactions : Set R := {j | N.reactantsOf j = ∅}

lemma inflowReactions_def : N.inflowReactions = {j | N.reactantsOf j = ∅} := by rfl

@[simp]
lemma mem_inflowReactions_iff {j : R} :
    j ∈ N.inflowReactions ↔ N.reactantsOf j = ∅ := by rfl

/-- Output reactions $\Lambda(P) = \{j \in R \mid \exists i \in P, \alpha_{ij} > 0\}$ (L271). -/
def outputReactions (P : Set S) : Set R := {j | ∃ i ∈ P, 0 < N.alpha i j}

lemma outputReactions_def (P : Set S) :
    N.outputReactions P = {j | ∃ i ∈ P, 0 < N.alpha i j} := by rfl

@[simp]
lemma mem_outputReactions_iff {P : Set S} {j : R} :
    j ∈ N.outputReactions P ↔ ∃ i ∈ P, 0 < N.alpha i j := by rfl

/-- Input reactions $\{j \in R \mid \exists i \in P, \beta_{ij} > 0\}$ of $P$. -/
def inputReactions (P : Set S) : Set R := {j | ∃ i ∈ P, 0 < N.beta i j}

lemma inputReactions_def (P : Set S) :
    N.inputReactions P = {j | ∃ i ∈ P, 0 < N.beta i j} := by rfl

@[simp]
lemma mem_inputReactions_iff {P : Set S} {j : R} :
    j ∈ N.inputReactions P ↔ ∃ i ∈ P, 0 < N.beta i j := by rfl

/-- One-species directed reaction step: $\exists i \in S, \beta_{i j_2} > 0 \land \alpha_{i j_1} >
0$. -/
def IsReactionStep (j₂ j₁ : R) : Prop :=
  ∃ i : S, 0 < N.beta i j₂ ∧ 0 < N.alpha i j₁

lemma isReactionStep_def (j₂ j₁ : R) :
    N.IsReactionStep j₂ j₁ ↔ ∃ i : S, 0 < N.beta i j₂ ∧ 0 < N.alpha i j₁ := by rfl

/-- Ancestor set $\mathscr{A}(\mathbf{R}_j)$ of reaction $j$ (L270). -/
def ancestors (j : R) : Set R :=
  {j₂ | Relation.TransGen N.IsReactionStep j₂ j}

lemma ancestors_def (j : R) :
    N.ancestors j = {j₂ | Relation.TransGen N.IsReactionStep j₂ j} := by rfl

@[simp]
lemma mem_ancestors_iff {j j₂ : R} :
    j₂ ∈ N.ancestors j ↔ Relation.TransGen N.IsReactionStep j₂ j := by rfl

/-- A nonempty species subset $P \subseteq S$ is a *siphon* if every input reaction to $P$ is also
an output reaction from $P$ (L271--272). -/
def IsSiphon (P : Set S) : Prop :=
  P.Nonempty ∧ N.inputReactions P ⊆ N.outputReactions P

lemma isSiphon_def (P : Set S) :
    N.IsSiphon P ↔ P.Nonempty ∧ N.inputReactions P ⊆ N.outputReactions P := by rfl

/-- A siphon $P$ is a *deadlock* if $\Lambda(P) = R$ (L272). -/
def IsDeadlock (P : Set S) : Prop :=
  N.IsSiphon P ∧ N.outputReactions P = Set.univ

lemma isDeadlock_def (P : Set S) :
    N.IsDeadlock P ↔ N.IsSiphon P ∧ N.outputReactions P = Set.univ := by rfl

/-- A species subset $P$ is *critical* if it does not contain the support of any conservation law
(L272). -/
def IsCriticalSpeciesSet [Fintype S] (P : Set S) : Prop :=
  ¬ ∃ d : S → ℝ, N.IsConservationLaw d ∧ vecSupport d ⊆ P

lemma isCriticalSpeciesSet_def [Fintype S] (P : Set S) :
    N.IsCriticalSpeciesSet P ↔
      ¬ ∃ d : S → ℝ, N.IsConservationLaw d ∧ vecSupport d ⊆ P := by rfl

/-- A *critical siphon* is a siphon not containing the support of any conservation law. -/
def IsCriticalSiphon [Fintype S] (P : Set S) : Prop :=
  N.IsSiphon P ∧ N.IsCriticalSpeciesSet P

lemma isCriticalSiphon_def [Fintype S] (P : Set S) :
    N.IsCriticalSiphon P ↔ N.IsSiphon P ∧ N.IsCriticalSpeciesSet P := by rfl

/-- A *critical deadlock* is a deadlock not containing the support of any conservation law. -/
def IsCriticalDeadlock [Fintype S] (P : Set S) : Prop :=
  N.IsDeadlock P ∧ N.IsCriticalSpeciesSet P

lemma isCriticalDeadlock_def [Fintype S] (P : Set S) :
    N.IsCriticalDeadlock P ↔ N.IsDeadlock P ∧ N.IsCriticalSpeciesSet P := by rfl

/-- Boundary face $\Psi_P = \{x \in \mathscr{C}_{x_0} \mid \forall i \in P, x_i = 0\}$ (L506). -/
def siphonFace [Fintype R] (x₀ : S → ℝ) (P : Set S) : Set (S → ℝ) :=
  {x ∈ N.stoichClass x₀ | ∀ i ∈ P, x i = 0}

lemma siphonFace_def [Fintype R] (x₀ : S → ℝ) (P : Set S) :
    N.siphonFace x₀ P = {x ∈ N.stoichClass x₀ | ∀ i ∈ P, x i = 0} := by rfl

@[simp]
lemma mem_siphonFace_iff [Fintype R] {x₀ x : S → ℝ} {P : Set S} :
    x ∈ N.siphonFace x₀ P ↔ x ∈ N.stoichClass x₀ ∧ ∀ i ∈ P, x i = 0 := by rfl

/-- Reduced subnetwork deleting species in $P$ and output reactions $\Lambda(P)$ (L506). -/
def siphonSubnetwork (P : Set S) :
    ReactionNetwork {i : S // i ∉ P} {j : R // j ∉ N.outputReactions P} where
  alpha i j := N.alpha i.1 j.1
  beta i j := N.beta i.1 j.1

@[simp]
lemma siphonSubnetwork_alpha (P : Set S)
    (i : {i : S // i ∉ P}) (j : {j : R // j ∉ N.outputReactions P}) :
    (N.siphonSubnetwork P).alpha i j = N.alpha i.1 j.1 := by rfl

@[simp]
lemma siphonSubnetwork_beta (P : Set S)
    (i : {i : S // i ∉ P}) (j : {j : R // j ∉ N.outputReactions P}) :
    (N.siphonSubnetwork P).beta i j = N.beta i.1 j.1 := by rfl

/-- Zeroed-species sets defining $\mathscr{N}_\Gamma$ ($P = \emptyset$) and its transitively
iterated critical subnetworks (Section III.F, L506). -/
inductive IsIteratedCriticalSiphon [Fintype S] [DecidableEq S] : Set S → Prop
  | base : IsIteratedCriticalSiphon ∅
  | step {P : Set S} [DecidablePred (· ∈ P)]
      (hP : IsIteratedCriticalSiphon P)
      {Q : Set {i : S // i ∉ P}}
      (hQ : (N.siphonSubnetwork P).IsCriticalSiphon Q) :
      IsIteratedCriticalSiphon (P ∪ Subtype.val '' Q)

/-- Transitively iterated siphon sets (critical or non-critical) for boundary subnetworks. -/
inductive IsIteratedSiphon : Set S → Prop
  | base : IsIteratedSiphon ∅
  | step {P : Set S}
      (hP : IsIteratedSiphon P)
      {Q : Set {i : S // i ∉ P}}
      (hQ : (N.siphonSubnetwork P).IsSiphon Q) :
      IsIteratedSiphon (P ∪ Subtype.val '' Q)

end ReactionNetwork

end Papers.arxiv_1407_0662
