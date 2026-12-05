module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Bierkens,
   "Non-reversible Metropolis-Hastings", arXiv:1401.8087 (arXiv:1401.8087v3),
   https://arxiv.org/abs/1401.8087 (Stat. Comput. 26, 1213-1228, 2016,
   DOI: 10.1007/s11222-015-9598-x). Original paper copyright (c) 2014 Joris Bierkens,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Non-Reversible Metropolis–Hastings on Countable and Finite State Spaces

This module formalizes Section 2 of Joris Bierkens, *Non-reversible Metropolis–Hastings*
(`arXiv:1401.8087v3`), developing vorticity matrices and the discrete non-reversible
Metropolis–Hastings (NRMH) transition mechanism on countable (and general) and finite state spaces:

* **Section 2.1 — Non-reversible Markov chains and vorticity**: positive $\ell^1$ distributions
  `Papers.«arxiv-1401.8087».IsDiscreteDist` and `Papers.«arxiv-1401.8087».IsDiscreteProbDist`,
  transition matrices `Papers.«arxiv-1401.8087».IsDiscreteMarkovMatrix`, invariance
  `Papers.«arxiv-1401.8087».IsDiscreteInvariant`, detailed balance
  `Papers.«arxiv-1401.8087».IsDiscreteDetailedBalance`, reversibility
  `Papers.«arxiv-1401.8087».IsDiscreteReversible`, time reversal
  `Papers.«arxiv-1401.8087».discreteTimeReversed` and $\ell^2(\pi)$-adjointness, reversible part
  `Papers.«arxiv-1401.8087».discreteReversiblePart`, vorticity
  `Papers.«arxiv-1401.8087».vorticityMatrixOf` of $(P, \pi)$, abstract vorticity matrices
  `Papers.«arxiv-1401.8087».IsVorticityMatrix`, and direct perturbation
  `Papers.«arxiv-1401.8087».addVorticityMatrix`.
* **Sections 2.2 & 2.3 — Classical and non-reversible Metropolis–Hastings**: symmetric structure
  `Papers.«arxiv-1401.8087».HasSymmetricStructure`, classical MH
  (`Papers.«arxiv-1401.8087».discreteMHRatio`, `Papers.«arxiv-1401.8087».discreteMHAcceptProb`,
  `Papers.«arxiv-1401.8087».discreteMHMatrix`) and NRMH
  (`Papers.«arxiv-1401.8087».discreteNRMHRatio`,
  `Papers.«arxiv-1401.8087».discreteNRMHAcceptProb`,
  `Papers.«arxiv-1401.8087».discreteNRMHMatrix`), compatible combinations
  `Papers.«arxiv-1401.8087».IsCompatibleDiscreteVorticity`, Hastings-ratio swap asymmetry, exact
  vorticity realization, and stationarity.
* **Section 2.4 — General observations and equivalence of constructions**: universal self-recovery
  via `Papers.«arxiv-1401.8087».vorticityMatrixOf`, boundary vanishing versus strict-bound
  positivity and irreducibility preservation, equivalence between NRMH on a vorticity-shifted
  proposal and adding vorticity to classical MH, and an explicit irreducible non-reversible
  witness on `Fin 3`.

## Main declarations

* `Papers.«arxiv-1401.8087».IsDiscreteDist`, `Papers.«arxiv-1401.8087».IsDiscreteProbDist`,
  `Papers.«arxiv-1401.8087».IsDiscreteMarkovMatrix`,
  `Papers.«arxiv-1401.8087».IsDiscreteInvariant`,
  `Papers.«arxiv-1401.8087».IsDiscreteDetailedBalance`,
  `Papers.«arxiv-1401.8087».IsDiscreteReversible`,
  `Papers.«arxiv-1401.8087».discreteTimeReversed`,
  `Papers.«arxiv-1401.8087».discreteReversiblePart`,
  `Papers.«arxiv-1401.8087».vorticityMatrixOf`, `Papers.«arxiv-1401.8087».IsVorticityMatrix`,
  `Papers.«arxiv-1401.8087».addVorticityMatrix`.
* `Papers.«arxiv-1401.8087».HasSymmetricStructure`, `Papers.«arxiv-1401.8087».discreteMHRatio`,
  `Papers.«arxiv-1401.8087».discreteMHAcceptProb`, `Papers.«arxiv-1401.8087».discreteMHMatrix`,
  `Papers.«arxiv-1401.8087».isDiscreteDetailedBalance_discreteMHMatrix`,
  `Papers.«arxiv-1401.8087».isDiscreteInvariant_discreteMHMatrix`.
* `Papers.«arxiv-1401.8087».discreteNRMHRatio`,
  `Papers.«arxiv-1401.8087».discreteNRMHAcceptProb`,
  `Papers.«arxiv-1401.8087».discreteNRMHMatrix`,
  `Papers.«arxiv-1401.8087».IsCompatibleDiscreteVorticity`,
  `Papers.«arxiv-1401.8087».one_lt_discreteNRMHRatio_swap_iff`,
  `Papers.«arxiv-1401.8087».vorticityMatrixOf_discreteNRMHMatrix`,
  `Papers.«arxiv-1401.8087».isDiscreteInvariant_and_vorticityMatrixOf_discreteNRMHMatrix`.
* `Papers.«arxiv-1401.8087».discreteNRMHMatrix_self_eq`,
  `Papers.«arxiv-1401.8087».isIrreducible_discreteNRMHMatrix_of_lt`,
  `Papers.«arxiv-1401.8087».discreteNRMHMatrix_eq_addVorticityMatrix_discreteMHMatrix`,
  `Papers.«arxiv-1401.8087».exists_irreducible_nonreversible_discreteNRMH_fin_three`.

## Source correspondence

* Section 2:
  * Section 2.1:
    * Chains, invariance, detailed balance, time reversal, reversible part:
      `Papers.«arxiv-1401.8087».IsDiscreteDist`, `Papers.«arxiv-1401.8087».IsDiscreteProbDist`,
      `Papers.«arxiv-1401.8087».IsDiscreteMarkovMatrix`,
      `Papers.«arxiv-1401.8087».IsDiscreteInvariant`,
      `Papers.«arxiv-1401.8087».IsDiscreteDetailedBalance`,
      `Papers.«arxiv-1401.8087».IsDiscreteReversible`,
      `Papers.«arxiv-1401.8087».IsDiscreteDetailedBalance.isDiscreteInvariant`,
      `Papers.«arxiv-1401.8087».discreteTimeReversed`,
      `Papers.«arxiv-1401.8087».isDiscreteMarkovMatrix_discreteTimeReversed`,
      `Papers.«arxiv-1401.8087».isDiscreteInvariant_discreteTimeReversed`,
      `Papers.«arxiv-1401.8087».tsum_discreteTimeReversed_adjoint`,
      `Papers.«arxiv-1401.8087».sum_discreteTimeReversed_adjoint`,
      `Papers.«arxiv-1401.8087».discreteReversiblePart`,
      `Papers.«arxiv-1401.8087».isDiscreteMarkovMatrix_discreteReversiblePart`,
      `Papers.«arxiv-1401.8087».isDiscreteDetailedBalance_discreteReversiblePart`,
      `Papers.«arxiv-1401.8087».isDiscreteInvariant_discreteReversiblePart`.
    * Eq. (1), Lemma 2.1, Remark 2.2:
      `Papers.«arxiv-1401.8087».vorticityMatrixOf`,
      `Papers.«arxiv-1401.8087».vorticityMatrixOf_eq_mul_sub_discreteTimeReversed`,
      `Papers.«arxiv-1401.8087».vorticityMatrixOf_skewSymm`,
      `Papers.«arxiv-1401.8087».isDiscreteDetailedBalance_iff_vorticityMatrixOf_eq_zero`,
      `Papers.«arxiv-1401.8087».summable_vorticityMatrixOf_row`,
      `Papers.«arxiv-1401.8087».isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero`,
      `Papers.«arxiv-1401.8087».isDiscreteInvariant_iff_vorticityMatrixOf_mulVec_one_eq_zero`,
      `Papers.«arxiv-1401.8087».IsVorticityMatrix`,
      `Papers.«arxiv-1401.8087».isVorticityMatrix_fintype_iff`,
      `Papers.«arxiv-1401.8087».addVorticityMatrix`,
      `Papers.«arxiv-1401.8087».isDiscreteMarkovMatrix_addVorticityMatrix`,
      `Papers.«arxiv-1401.8087».vorticityMatrixOf_addVorticityMatrix`,
      `Papers.«arxiv-1401.8087».isDiscreteInvariant_addVorticityMatrix`,
      `Papers.«arxiv-1401.8087».addVorticityMatrix_discreteReversiblePart_vorticityMatrixOf`.
  * Section 2.2 (Eqs. (2)–(5)):
    `Papers.«arxiv-1401.8087».HasSymmetricStructure`,
    `Papers.«arxiv-1401.8087».hasSymmetricStructure_iff_symm`,
    `Papers.«arxiv-1401.8087».discreteMHRatio`, `Papers.«arxiv-1401.8087».discreteMHAcceptProb`,
    `Papers.«arxiv-1401.8087».discreteMHMatrix`,
    `Papers.«arxiv-1401.8087».discreteMHMatrix_diag_fintype`,
    `Papers.«arxiv-1401.8087».discreteMHRatio_le_one_iff_ge_one`,
    `Papers.«arxiv-1401.8087».isDiscreteMarkovMatrix_discreteMHMatrix`,
    `Papers.«arxiv-1401.8087».isDiscreteDetailedBalance_discreteMHMatrix`,
    `Papers.«arxiv-1401.8087».isDiscreteInvariant_discreteMHMatrix`.
  * Section 2.3 (Eqs. (6)–(9), Lemma 2.3, Lemma 2.4, Theorem 2.5):
    `Papers.«arxiv-1401.8087».discreteNRMHRatio`,
    `Papers.«arxiv-1401.8087».discreteNRMHAcceptProb`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix_zero`,
    `Papers.«arxiv-1401.8087».IsCompatibleDiscreteVorticity`,
    `Papers.«arxiv-1401.8087».vorticity_bounds_of_lower_bound`,
    `Papers.«arxiv-1401.8087».vorticity_eq_zero_of_proposal_eq_zero`,
    `Papers.«arxiv-1401.8087».one_lt_discreteNRMHRatio_swap_iff`,
    `Papers.«arxiv-1401.8087».discreteNRMHRatio_le_one_iff_one_le_swap`,
    `Papers.«arxiv-1401.8087».vorticityMatrixOf_discreteNRMHMatrix`,
    `Papers.«arxiv-1401.8087».isDiscreteMarkovMatrix_discreteNRMHMatrix`,
    `Papers.«arxiv-1401.8087».isDiscreteInvariant_and_vorticityMatrixOf_discreteNRMHMatrix`,
    `Papers.«arxiv-1401.8087».isDiscreteInvariant_discreteNRMHMatrix`.
  * Section 2.4 (Proposition 2.8, Remark 2.9 / Eq. (10), Proposition 2.10):
    `Papers.«arxiv-1401.8087».isCompatibleDiscreteVorticity_self`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix_self_eq`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix_eq_zero_of_vorticity_eq_neg`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix_pos_iff_of_lt`,
    `Papers.«arxiv-1401.8087».isIrreducible_discreteNRMHMatrix_of_lt`,
    `Papers.«arxiv-1401.8087».discreteNRMHMatrix_eq_addVorticityMatrix_discreteMHMatrix`,
    `Papers.«arxiv-1401.8087».exists_irreducible_nonreversible_discreteNRMH_fin_three`.

## Formalization Notes

* In Remark 2.9 (Eq. (10)), the strict bound $\Gamma(x, y) > -\pi(y)\,Q(y, x)$ cannot hold when
  $Q(x, y) = 0$ since compatibility forces $\Gamma(x, y) = 0 = -\pi(y)\,Q(y, x)$; restricting the
  strict inequality to pairs with $Q(x, y) \ne 0$ suffices for positivity and irreducibility
  preservation (`discreteNRMHMatrix_pos_iff_of_lt`, `isIrreducible_discreteNRMHMatrix_of_lt`).
-/

@[expose] public section

namespace Papers.arxiv_1401_8087

open Finset Matrix ProbabilityTheory Quiver
open scoped BigOperators Matrix

/-! ### Section 2.1: Countable distributions, Markov matrices, time reversal, and vorticity -/

section DiscreteVorticity

variable {S : Type*}

/-- Positive $\ell^1$ distribution on $S$: strictly positive summable weights
$\pi : S \to \mathbb{R}$. -/
def IsDiscreteDist (π : S → ℝ) : Prop := (∀ x, 0 < π x) ∧ Summable π

theorem isDiscreteDist_def (π : S → ℝ) : IsDiscreteDist π = ((∀ x, 0 < π x) ∧ Summable π) := rfl

@[simp, grind =]
theorem isDiscreteDist_iff {π : S → ℝ} : IsDiscreteDist π ↔ (∀ x, 0 < π x) ∧ Summable π := Iff.rfl

/-- Strict positivity of `IsDiscreteDist` at each state. -/
theorem IsDiscreteDist.pos {π : S → ℝ} (hπ : IsDiscreteDist π) (x : S) : 0 < π x := hπ.1 x

/-- Nonnegativity of `IsDiscreteDist` at each state. -/
theorem IsDiscreteDist.nonneg {π : S → ℝ} (hπ : IsDiscreteDist π) (x : S) : 0 ≤ π x :=
  (hπ.pos x).le

/-- Nonzeroness of `IsDiscreteDist` at each state. -/
theorem IsDiscreteDist.ne_zero {π : S → ℝ} (hπ : IsDiscreteDist π) (x : S) : π x ≠ 0 :=
  (hπ.pos x).ne'

/-- Summability of `IsDiscreteDist`. -/
theorem IsDiscreteDist.summable {π : S → ℝ} (hπ : IsDiscreteDist π) : Summable π := hπ.2

/-- Weighting $0 \le f(x) \le C$ by `IsDiscreteDist` preserves summability. -/
theorem IsDiscreteDist.summable_mul_of_nonneg_of_le {π f : S → ℝ} {C : ℝ}
    (hπ : IsDiscreteDist π) (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    Summable (fun x ↦ π x * f x) :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hπ.nonneg x) (hf₀ x))
    (fun x ↦ mul_le_mul_of_nonneg_left (hfC x) (hπ.nonneg x)) (hπ.summable.mul_right C)

/-- Positive scaling $c \cdot \pi$ ($c > 0$) preserves `IsDiscreteDist`. -/
theorem IsDiscreteDist.const_mul {π : S → ℝ} (hπ : IsDiscreteDist π) {c : ℝ} (hc : 0 < c) :
    IsDiscreteDist (fun x ↦ c * π x) :=
  ⟨fun x ↦ mul_pos hc (hπ.pos x), hπ.summable.mul_left c⟩

/-- On a finite state space, `IsDiscreteDist π` is equivalent to `∀ x, 0 < π x`. -/
theorem isDiscreteDist_finite_iff [Finite S] {π : S → ℝ} : IsDiscreteDist π ↔ ∀ x, 0 < π x := by
  let _ := Fintype.ofFinite S
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hasSum_fintype π).summable⟩⟩

/-- Discrete probability distribution on $S$: strictly positive summable weights summing to $1$. -/
def IsDiscreteProbDist (π : S → ℝ) : Prop := IsDiscreteDist π ∧ ∑' x, π x = 1

theorem isDiscreteProbDist_def (π : S → ℝ) :
    IsDiscreteProbDist π = (IsDiscreteDist π ∧ ∑' x, π x = 1) := rfl

@[simp, grind =]
theorem isDiscreteProbDist_iff {π : S → ℝ} :
    IsDiscreteProbDist π ↔ IsDiscreteDist π ∧ ∑' x, π x = 1 := Iff.rfl

/-- Underlying `IsDiscreteDist` of a discrete probability distribution. -/
theorem IsDiscreteProbDist.isDiscreteDist {π : S → ℝ} (hπ : IsDiscreteProbDist π) :
    IsDiscreteDist π := hπ.1

/-- Total mass one property of a discrete probability distribution. -/
theorem IsDiscreteProbDist.tsum_eq_one {π : S → ℝ} (hπ : IsDiscreteProbDist π) : ∑' x, π x = 1 :=
  hπ.2

/-- Bridge between `IsDiscreteProbDist` and `ProbabilityTheory.IsProbDist` on finite types. -/
theorem isDiscreteProbDist_iff_isProbDist_and_pos [Fintype S] {π : S → ℝ} :
    IsDiscreteProbDist π ↔ IsProbDist π ∧ ∀ x, 0 < π x := by
  rw [isDiscreteProbDist_iff, isDiscreteDist_finite_iff, tsum_fintype (L := .unconditional S),
    isProbDist_iff]
  exact ⟨fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun x ↦ (hpos x).le, hsum⟩, hpos⟩,
    fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩⟩

/-- Every `IsDiscreteProbDist` on a finite type satisfies `IsProbDist`. -/
theorem IsDiscreteProbDist.isProbDist [Fintype S] {π : S → ℝ} (hπ : IsDiscreteProbDist π) :
    IsProbDist π := (isDiscreteProbDist_iff_isProbDist_and_pos.mp hπ).1

/-- Transition probability matrix on $S$: nonnegative entries and summable rows summing to $1$. -/
def IsDiscreteMarkovMatrix (P : Matrix S S ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, Summable (P x) ∧ ∑' y, P x y = 1

theorem isDiscreteMarkovMatrix_def (P : Matrix S S ℝ) :
    IsDiscreteMarkovMatrix P = ((∀ x y, 0 ≤ P x y) ∧ ∀ x, Summable (P x) ∧ ∑' y, P x y = 1) := rfl

@[simp, grind =]
theorem isDiscreteMarkovMatrix_iff {P : Matrix S S ℝ} :
    IsDiscreteMarkovMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ ∀ x, Summable (P x) ∧ ∑' y, P x y = 1 :=
  Iff.rfl

/-- Entrywise nonnegativity of a discrete Markov matrix. -/
theorem IsDiscreteMarkovMatrix.nonneg {P : Matrix S S ℝ} (hP : IsDiscreteMarkovMatrix P)
    (x y : S) : 0 ≤ P x y := hP.1 x y

/-- Row summability of a discrete Markov matrix. -/
theorem IsDiscreteMarkovMatrix.summable_row {P : Matrix S S ℝ} (hP : IsDiscreteMarkovMatrix P)
    (x : S) : Summable (P x) := (hP.2 x).1

/-- Unit row sums of a discrete Markov matrix. -/
theorem IsDiscreteMarkovMatrix.tsum_row {P : Matrix S S ℝ} (hP : IsDiscreteMarkovMatrix P)
    (x : S) : ∑' y, P x y = 1 := (hP.2 x).2

/-- Every transition probability entry is at most $1$. -/
theorem IsDiscreteMarkovMatrix.le_one {P : Matrix S S ℝ} (hP : IsDiscreteMarkovMatrix P)
    (x y : S) : P x y ≤ 1 := by
  rw [← hP.tsum_row x]; exact (hP.summable_row x).le_tsum y fun z _ ↦ hP.nonneg x z

/-- Column-weighted summability of $x \mapsto \pi(x)\,P(x, y)$ for `IsDiscreteDist π`. -/
theorem IsDiscreteMarkovMatrix.summable_dist_mul {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (y : S) :
    Summable (fun x ↦ π x * P x y) :=
  hπ.summable_mul_of_nonneg_of_le (fun x ↦ hP.nonneg x y) (fun x ↦ hP.le_one x y)

/-- On a finite state space, `IsDiscreteMarkovMatrix` agrees with `IsStochasticMatrix`. -/
theorem isDiscreteMarkovMatrix_iff_isStochasticMatrix [Fintype S] {P : Matrix S S ℝ} :
    IsDiscreteMarkovMatrix P ↔ IsStochasticMatrix P := by
  rw [isDiscreteMarkovMatrix_iff, isStochasticMatrix_iff]
  simp_rw [tsum_fintype (L := .unconditional S)]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, fun x ↦ (h1 x).2⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, fun x ↦ ⟨(hasSum_fintype (P x)).summable, h1 x⟩⟩⟩

/-- Invariance of $\pi$ for $P$: $\sum'_{x \in S} \pi(x)\,P(x, y) = \pi(y)$ for all $y \in S$. -/
def IsDiscreteInvariant (P : Matrix S S ℝ) (π : S → ℝ) : Prop := ∀ y, ∑' x, π x * P x y = π y

theorem isDiscreteInvariant_def (P : Matrix S S ℝ) (π : S → ℝ) :
    IsDiscreteInvariant P π = ∀ y, ∑' x, π x * P x y = π y := rfl

@[simp, grind =]
theorem isDiscreteInvariant_iff {P : Matrix S S ℝ} {π : S → ℝ} :
    IsDiscreteInvariant P π ↔ ∀ y, ∑' x, π x * P x y = π y := Iff.rfl

/-- On a finite state space, `IsDiscreteInvariant` agrees with `IsStationaryMeasure`. -/
theorem isDiscreteInvariant_iff_isStationaryMeasure [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ} :
    IsDiscreteInvariant P π ↔ IsStationaryMeasure P π := by
  rw [isDiscreteInvariant_iff, isStationaryMeasure_iff, funext_iff]
  simp only [tsum_fintype (L := .unconditional S), Matrix.vecMul, dotProduct]

/-- Detailed balance of $\pi$ with respect to $P$: $\pi(x)\,P(x, y) = P(y, x)\,\pi(y)$. -/
def IsDiscreteDetailedBalance (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ x y, π x * P x y = P y x * π y

theorem isDiscreteDetailedBalance_def (P : Matrix S S ℝ) (π : S → ℝ) :
    IsDiscreteDetailedBalance P π = ∀ x y, π x * P x y = P y x * π y := rfl

@[simp, grind =]
theorem isDiscreteDetailedBalance_iff {P : Matrix S S ℝ} {π : S → ℝ} :
    IsDiscreteDetailedBalance P π ↔ ∀ x y, π x * P x y = P y x * π y := Iff.rfl

/-- Symmetric flux form of detailed balance: $\pi(x)\,P(x, y) = \pi(y)\,P(y, x)$. -/
theorem IsDiscreteDetailedBalance.flux_eq {P : Matrix S S ℝ} {π : S → ℝ}
    (hdb : IsDiscreteDetailedBalance P π) (x y : S) : π x * P x y = π y * P y x := by
  rw [hdb x y, mul_comm]

/-- Reversibility of $P$: existence of a positive $\ell^1$ distribution in detailed balance. -/
def IsDiscreteReversible (P : Matrix S S ℝ) : Prop :=
  ∃ π, IsDiscreteDist π ∧ IsDiscreteDetailedBalance P π

theorem isDiscreteReversible_def (P : Matrix S S ℝ) :
    IsDiscreteReversible P = ∃ π, IsDiscreteDist π ∧ IsDiscreteDetailedBalance P π := rfl

@[simp, grind =]
theorem isDiscreteReversible_iff {P : Matrix S S ℝ} :
    IsDiscreteReversible P ↔ ∃ π, IsDiscreteDist π ∧ IsDiscreteDetailedBalance P π := Iff.rfl

/-- Detailed balance with respect to a discrete Markov matrix $P$ implies invariance. -/
theorem IsDiscreteDetailedBalance.isDiscreteInvariant {P : Matrix S S ℝ} {π : S → ℝ}
    (hdb : IsDiscreteDetailedBalance P π) (hP : IsDiscreteMarkovMatrix P) :
    IsDiscreteInvariant P π := fun y ↦ by
  rw [show (fun x ↦ π x * P x y) = fun x ↦ π y * P y x from funext fun x ↦ hdb.flux_eq x y,
    tsum_mul_left, hP.tsum_row y, mul_one]

/-- Time-reversed transition matrix $\widehat{P}(x, y) = \pi(y)\,P(y, x) / \pi(x)$. -/
noncomputable def discreteTimeReversed (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y ↦ π y * P y x / π x

theorem discreteTimeReversed_def (π : S → ℝ) (P : Matrix S S ℝ) :
    discreteTimeReversed π P = fun x y ↦ π y * P y x / π x := rfl

@[simp, grind =]
theorem discreteTimeReversed_apply (π : S → ℝ) (P : Matrix S S ℝ) (x y : S) :
    discreteTimeReversed π P x y = π y * P y x / π x := rfl

@[simp]
theorem discreteTimeReversed_involutive {π : S → ℝ} (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ) :
    discreteTimeReversed π (discreteTimeReversed π P) = P := by
  ext x y; have hx := (hπ x).ne'; have hy := (hπ y).ne'
  simp only [discreteTimeReversed_apply]; field_simp

/-- If $\pi$ is a positive $\ell^1$ invariant distribution of $P$, $\widehat{P}$ is a discrete
Markov matrix. -/
theorem isDiscreteMarkovMatrix_discreteTimeReversed {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (hinv : IsDiscreteInvariant P π) :
    IsDiscreteMarkovMatrix (discreteTimeReversed π P) := by
  refine ⟨fun x y ↦ div_nonneg (mul_nonneg (hπ.nonneg y) (hP.nonneg y x)) (hπ.nonneg x),
    fun x ↦ ⟨?_, ?_⟩⟩
  · rw [show discreteTimeReversed π P x = fun y ↦ (π y * P y x) * (π x)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact (hP.summable_dist_mul hπ x).mul_right (π x)⁻¹
  · simp only [discreteTimeReversed_apply, div_eq_mul_inv]
    rw [tsum_mul_right, hinv x, mul_inv_cancel₀ (hπ.ne_zero x)]

/-- For a discrete Markov matrix $P$ and positive $\ell^1$ distribution $\pi$, $\pi$ is invariant
for $\widehat{P}$. -/
theorem isDiscreteInvariant_discreteTimeReversed {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) :
    IsDiscreteInvariant (discreteTimeReversed π P) π := fun y ↦ by
  rw [show (fun x ↦ π x * discreteTimeReversed π P x y) = fun x ↦ π y * P y x from
    funext fun x ↦ mul_div_cancel₀ _ (hπ.ne_zero x), tsum_mul_left, hP.tsum_row y, mul_one]

/-- Adjointness of $\widehat{P}$ in $\ell^2(\pi)$ on countable (or general) state spaces: for
bounded $f, g : S \to \mathbb{R}$,
$\sum'_x (P f)(x)\,g(x)\,\pi(x) = \sum'_x f(x)\,(\widehat{P} g)(x)\,\pi(x)$. -/
theorem tsum_discreteTimeReversed_adjoint {P : Matrix S S ℝ} {π f g : S → ℝ} {Cf Cg : ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π)
    (hf : ∀ x, |f x| ≤ Cf) (hg : ∀ x, |g x| ≤ Cg) :
    ∑' x, (∑' y, P x y * f y) * g x * π x =
      ∑' x, f x * (∑' y, discreteTimeReversed π P x y * g y) * π x := by
  by_cases hS : IsEmpty S
  · simp
  rw [not_isEmpty_iff] at hS; obtain ⟨x₀⟩ := hS
  have hCf : 0 ≤ Cf := (abs_nonneg (f x₀)).trans (hf x₀)
  have hCg : 0 ≤ Cg := (abs_nonneg (g x₀)).trans (hg x₀)
  have hdom : Summable (fun p : S × S ↦ Cf * Cg * (π p.1 * P p.1 p.2)) := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg hCf hCg)
      (mul_nonneg (hπ.nonneg p.1) (hP.nonneg p.1 p.2))).mpr
      ⟨fun x ↦ ((hP.summable_row x).mul_left (π x)).mul_left (Cf * Cg), ?_⟩
    rw [show (fun x ↦ ∑' y, Cf * Cg * (π x * P x y)) = fun x ↦ Cf * Cg * π x from
      funext fun x ↦ by rw [tsum_mul_left, tsum_mul_left, hP.tsum_row x, mul_one]]
    exact hπ.summable.mul_left (Cf * Cg)
  have hsum : Summable (fun p : S × S ↦ P p.1 p.2 * f p.2 * g p.1 * π p.1) := by
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (hP.nonneg p.1 p.2), abs_of_nonneg (hπ.nonneg p.1)]
    have h1 := mul_le_mul_of_nonneg_left (hf p.2) (hP.nonneg p.1 p.2)
    have h2 := mul_le_mul h1 (hg p.1) (abs_nonneg _) (mul_nonneg (hP.nonneg p.1 p.2) hCf)
    exact (mul_le_mul_of_nonneg_right h2 (hπ.nonneg p.1)).trans_eq (by ring)
  have hlhs : ∑' x, (∑' y, P x y * f y) * g x * π x = ∑' x, ∑' y, P x y * f y * g x * π x :=
    tsum_congr fun x ↦ by rw [mul_assoc, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  have hrhs : ∑' y, f y * (∑' x, discreteTimeReversed π P y x * g x) * π y =
      ∑' y, ∑' x, P x y * f y * g x * π x :=
    tsum_congr fun y ↦ calc
      f y * (∑' x, discreteTimeReversed π P y x * g x) * π y
        = (f y * π y) * ∑' x, discreteTimeReversed π P y x * g x := by ring
      _ = ∑' x, (f y * π y) * (discreteTimeReversed π P y x * g x) :=
          (tsum_mul_left (a := f y * π y)).symm
      _ = ∑' x, P x y * f y * g x * π x := tsum_congr fun x ↦ by
          have hy := hπ.ne_zero y; simp only [discreteTimeReversed_apply]; field_simp
  rw [hlhs, hrhs, ← hsum.tsum_comm]

/-- Finite-state $\ell^2(\pi)$-adjointness of `discreteTimeReversed`. -/
theorem sum_discreteTimeReversed_adjoint [Fintype S] {P : Matrix S S ℝ} {π f g : S → ℝ}
    (hπ : ∀ x, 0 < π x) :
    ∑ x, (P *ᵥ f) x * g x * π x = ∑ x, f x * (discreteTimeReversed π P *ᵥ g) x * π x := by
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ x, (∑ y, P x y * f y) * g x * π x
      = ∑ x, ∑ y, P x y * f y * g x * π x := sum_congr rfl fun _ _ ↦ by simp_rw [sum_mul]
    _ = ∑ y, ∑ x, f y * (π x * P x y / π y * g x) * π y := by
        rw [sum_comm]; refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
        have hy := (hπ y).ne'; field_simp
    _ = ∑ y, f y * (∑ x, discreteTimeReversed π P y x * g x) * π y :=
        sum_congr rfl fun y _ ↦ by
          simp_rw [discreteTimeReversed_apply, mul_assoc (f y), ← mul_sum, ← sum_mul]

/-- Reversible part $K = \frac{1}{2}(P + \widehat{P})$ of $P$ with respect to $\pi$. -/
noncomputable def discreteReversiblePart (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y ↦ (1 / 2 : ℝ) * (P x y + discreteTimeReversed π P x y)

theorem discreteReversiblePart_def (π : S → ℝ) (P : Matrix S S ℝ) :
    discreteReversiblePart π P =
      fun x y ↦ (1 / 2 : ℝ) * (P x y + discreteTimeReversed π P x y) := rfl

@[simp, grind =]
theorem discreteReversiblePart_apply (π : S → ℝ) (P : Matrix S S ℝ) (x y : S) :
    discreteReversiblePart π P x y = (1 / 2 : ℝ) * (P x y + discreteTimeReversed π P x y) := rfl

/-- When $\pi$ is invariant for $P$, $K = \frac{1}{2}(P + \widehat{P})$ is a discrete Markov
matrix. -/
theorem isDiscreteMarkovMatrix_discreteReversiblePart {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (hinv : IsDiscreteInvariant P π) :
    IsDiscreteMarkovMatrix (discreteReversiblePart π P) := by
  have hRev := isDiscreteMarkovMatrix_discreteTimeReversed hP hπ hinv
  refine ⟨fun x y ↦ mul_nonneg (by norm_num) (add_nonneg (hP.nonneg x y) (hRev.nonneg x y)),
    fun x ↦ ⟨((hP.summable_row x).add (hRev.summable_row x)).mul_left (1 / 2 : ℝ), ?_⟩⟩
  simp only [discreteReversiblePart_apply]
  rw [tsum_mul_left, (hP.summable_row x).tsum_add (hRev.summable_row x),
    hP.tsum_row x, hRev.tsum_row x]; norm_num

/-- Detailed balance of $K = \frac{1}{2}(P + \widehat{P})$ with respect to positive $\pi$. -/
theorem isDiscreteDetailedBalance_discreteReversiblePart {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (P : Matrix S S ℝ) : IsDiscreteDetailedBalance (discreteReversiblePart π P) π := fun x y ↦ by
  have hx := (hπ x).ne'; have hy := (hπ y).ne'
  simp only [discreteReversiblePart_apply, discreteTimeReversed_apply]; field_simp; ring

/-- Stationarity of $\pi$ for $K = \frac{1}{2}(P + \widehat{P})$ when $\pi$ is invariant for $P$. -/
theorem isDiscreteInvariant_discreteReversiblePart {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (hinv : IsDiscreteInvariant P π) :
    IsDiscreteInvariant (discreteReversiblePart π P) π :=
  (isDiscreteDetailedBalance_discreteReversiblePart hπ.pos P).isDiscreteInvariant
    (isDiscreteMarkovMatrix_discreteReversiblePart hP hπ hinv)

/-- Vorticity matrix $\Gamma(x, y) = \pi(x)\,P(x, y) - \pi(y)\,P(y, x)$ of $(P, \pi)$. -/
def vorticityMatrixOf (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y ↦ π x * P x y - π y * P y x

theorem vorticityMatrixOf_def (π : S → ℝ) (P : Matrix S S ℝ) :
    vorticityMatrixOf π P = fun x y ↦ π x * P x y - π y * P y x := rfl

@[simp, grind =]
theorem vorticityMatrixOf_apply (π : S → ℝ) (P : Matrix S S ℝ) (x y : S) :
    vorticityMatrixOf π P x y = π x * P x y - π y * P y x := rfl

/-- Every diagonal entry of `vorticityMatrixOf` vanishes. -/
theorem vorticityMatrixOf_self (π : S → ℝ) (P : Matrix S S ℝ) (x : S) :
    vorticityMatrixOf π P x x = 0 := sub_self _

/-- Identity $\Gamma(x, y) = \pi(x)\,(P(x, y) - \widehat{P}(x, y))$ when $\pi(x) \ne 0$. -/
theorem vorticityMatrixOf_eq_mul_sub_discreteTimeReversed {π : S → ℝ} (P : Matrix S S ℝ)
    {x : S} (hx : π x ≠ 0) (y : S) :
    vorticityMatrixOf π P x y = π x * (P x y - discreteTimeReversed π P x y) := by
  simp only [vorticityMatrixOf_apply, discreteTimeReversed_apply]; field_simp

/-- Skew-symmetry $\Gamma(x, y) = -\Gamma(y, x)$ of `vorticityMatrixOf`. -/
theorem vorticityMatrixOf_skewSymm (π : S → ℝ) (P : Matrix S S ℝ) (x y : S) :
    vorticityMatrixOf π P x y = -vorticityMatrixOf π P y x := by
  simp only [vorticityMatrixOf_apply]; ring

@[simp]
theorem transpose_vorticityMatrixOf (π : S → ℝ) (P : Matrix S S ℝ) :
    (vorticityMatrixOf π P)ᵀ = -vorticityMatrixOf π P :=
  Matrix.ext fun x y ↦ vorticityMatrixOf_skewSymm π P y x

/-- Detailed balance holds for $(P, \pi)$ if and only if `vorticityMatrixOf π P = 0`. -/
theorem isDiscreteDetailedBalance_iff_vorticityMatrixOf_eq_zero (P : Matrix S S ℝ) (π : S → ℝ) :
    IsDiscreteDetailedBalance P π ↔ vorticityMatrixOf π P = 0 := by
  rw [isDiscreteDetailedBalance_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun x y ↦ by
    rw [vorticityMatrixOf_apply, Matrix.zero_apply, sub_eq_zero, mul_comm (P y x) (π y)]

/-- Row summability of `vorticityMatrixOf` for `IsDiscreteMarkovMatrix P` and
`IsDiscreteDist π`. -/
theorem summable_vorticityMatrixOf_row {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (x : S) :
    Summable (vorticityMatrixOf π P x) :=
  ((hP.summable_row x).mul_left (π x)).sub (hP.summable_dist_mul hπ x)

/-- Formula for the $x$-row sum $\sum'_y \Gamma_{P,\pi}(x, y) = \pi(x) - \sum'_y \pi(y)\,P(y, x)$.
-/
theorem tsum_vorticityMatrixOf_row {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (x : S) :
    ∑' y, vorticityMatrixOf π P x y = π x - ∑' y, π y * P y x := by
  simp only [vorticityMatrixOf_apply]
  rw [((hP.summable_row x).mul_left (π x)).tsum_sub (hP.summable_dist_mul hπ x),
    tsum_mul_left, hP.tsum_row x, mul_one]

/-- $\pi$ is invariant for $P$ if and only if every row of `vorticityMatrixOf π P` sums to zero. -/
theorem isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) :
    IsDiscreteInvariant P π ↔ ∀ x, ∑' y, vorticityMatrixOf π P x y = 0 := by
  rw [isDiscreteInvariant_iff]
  exact forall_congr' fun x ↦ by rw [tsum_vorticityMatrixOf_row hP hπ x, sub_eq_zero, eq_comm]

/-- Finite-state characterization: $\pi$ is invariant for $P$ iff $\Gamma \mathbf{1} = 0$. -/
theorem isDiscreteInvariant_iff_vorticityMatrixOf_mulVec_one_eq_zero [Fintype S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) :
    IsDiscreteInvariant P π ↔ vorticityMatrixOf π P *ᵥ 1 = 0 := by
  rw [isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero hP hπ, funext_iff]
  exact forall_congr' fun x ↦ by simp [Matrix.mulVec, dotProduct]

/-- Abstract vorticity matrix on $S$: skew-symmetric with summable rows summing to zero. -/
def IsVorticityMatrix (Γ : Matrix S S ℝ) : Prop :=
  (∀ x y, Γ x y = -Γ y x) ∧ ∀ x, Summable (Γ x) ∧ ∑' y, Γ x y = 0

theorem isVorticityMatrix_def (Γ : Matrix S S ℝ) :
    IsVorticityMatrix Γ = ((∀ x y, Γ x y = -Γ y x) ∧ ∀ x, Summable (Γ x) ∧ ∑' y, Γ x y = 0) := rfl

@[simp, grind =]
theorem isVorticityMatrix_iff {Γ : Matrix S S ℝ} :
    IsVorticityMatrix Γ ↔ (∀ x y, Γ x y = -Γ y x) ∧ ∀ x, Summable (Γ x) ∧ ∑' y, Γ x y = 0 :=
  Iff.rfl

/-- Skew-symmetry $\Gamma(x, y) = -\Gamma(y, x)$ of a vorticity matrix. -/
theorem IsVorticityMatrix.skewSymm {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (x y : S) :
    Γ x y = -Γ y x := hΓ.1 x y

/-- Vanishing diagonal entries $\Gamma(x, x) = 0$ of a vorticity matrix. -/
theorem IsVorticityMatrix.diag_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (x : S) :
    Γ x x = 0 := by linarith [hΓ.skewSymm x x]

/-- Row summability of a vorticity matrix. -/
theorem IsVorticityMatrix.summable_row {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (x : S) :
    Summable (Γ x) := (hΓ.2 x).1

/-- Zero row sums $\sum'_y \Gamma(x, y) = 0$ of a vorticity matrix. -/
theorem IsVorticityMatrix.tsum_row_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (x : S) :
    ∑' y, Γ x y = 0 := (hΓ.2 x).2

/-- Zero column sums $\sum'_x \Gamma(x, y) = 0$ of a vorticity matrix. -/
theorem IsVorticityMatrix.tsum_col_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (y : S) :
    ∑' x, Γ x y = 0 := by
  rw [show (fun x ↦ Γ x y) = fun x ↦ -Γ y x from funext fun x ↦ hΓ.skewSymm x y,
    tsum_neg, hΓ.tsum_row_eq_zero y, neg_zero]

/-- The zero matrix is a vorticity matrix. -/
theorem isVorticityMatrix_zero : IsVorticityMatrix (0 : Matrix S S ℝ) :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ ⟨summable_zero, tsum_zero⟩⟩

/-- Scalar multiples preserve `IsVorticityMatrix`. -/
theorem IsVorticityMatrix.const_smul {Γ : Matrix S S ℝ} (hΓ : IsVorticityMatrix Γ) (c : ℝ) :
    IsVorticityMatrix (c • Γ) :=
  ⟨fun x y ↦ by simp [hΓ.skewSymm x y], fun x ↦ ⟨(hΓ.summable_row x).mul_left c,
    by simp [tsum_mul_left, hΓ.tsum_row_eq_zero x]⟩⟩

/-- For a $\pi$-invariant discrete Markov matrix $P$, `vorticityMatrixOf π P` is a vorticity
matrix. -/
theorem isVorticityMatrix_vorticityMatrixOf {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hπ : IsDiscreteDist π) (hinv : IsDiscreteInvariant P π) :
    IsVorticityMatrix (vorticityMatrixOf π P) :=
  ⟨vorticityMatrixOf_skewSymm π P, fun x ↦ ⟨summable_vorticityMatrixOf_row hP hπ x,
    (isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero hP hπ).mp hinv x⟩⟩

/-- Finite-state characterization: $\Gamma$ is a vorticity matrix iff $\Gamma = -\Gamma^\top$ and
$\Gamma \mathbf{1} = 0$. -/
theorem isVorticityMatrix_fintype_iff [Fintype S] {Γ : Matrix S S ℝ} :
    IsVorticityMatrix Γ ↔ (∀ x y, Γ x y = -Γ y x) ∧ Γ *ᵥ 1 = 0 := by
  rw [isVorticityMatrix_iff, funext_iff]
  refine and_congr_right' (forall_congr' fun x ↦ ?_)
  simp only [tsum_fintype (L := .unconditional S), Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hasSum_fintype (Γ x)).summable, h⟩⟩

/-- Direct vorticity perturbation $P(x, y) = K(x, y) + \frac{1}{2\pi(x)}\,\Gamma(x, y)$. -/
noncomputable def addVorticityMatrix (π : S → ℝ) (K Γ : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y ↦ K x y + 1 / (2 * π x) * Γ x y

theorem addVorticityMatrix_def (π : S → ℝ) (K Γ : Matrix S S ℝ) :
    addVorticityMatrix π K Γ = fun x y ↦ K x y + 1 / (2 * π x) * Γ x y := rfl

@[simp, grind =]
theorem addVorticityMatrix_apply (π : S → ℝ) (K Γ : Matrix S S ℝ) (x y : S) :
    addVorticityMatrix π K Γ x y = K x y + 1 / (2 * π x) * Γ x y := rfl

@[simp]
theorem addVorticityMatrix_zero (π : S → ℝ) (K : Matrix S S ℝ) :
    addVorticityMatrix π K 0 = K := by ext x y; simp [addVorticityMatrix_apply]

/-- Entrywise nonnegative `addVorticityMatrix π K Γ` is a discrete Markov matrix when $K$ is a
discrete Markov matrix and $\Gamma$ is a vorticity matrix. -/
theorem isDiscreteMarkovMatrix_addVorticityMatrix {K Γ : Matrix S S ℝ} {π : S → ℝ}
    (hK : IsDiscreteMarkovMatrix K) (hΓ : IsVorticityMatrix Γ)
    (hnonneg : ∀ x y, 0 ≤ addVorticityMatrix π K Γ x y) :
    IsDiscreteMarkovMatrix (addVorticityMatrix π K Γ) := by
  refine ⟨hnonneg, fun x ↦ ⟨(hK.summable_row x).add ((hΓ.summable_row x).mul_left _), ?_⟩⟩
  simp only [addVorticityMatrix_apply]
  rw [(hK.summable_row x).tsum_add ((hΓ.summable_row x).mul_left (1 / (2 * π x))),
    hK.tsum_row x, tsum_mul_left, hΓ.tsum_row_eq_zero x, mul_zero, add_zero]

/-- When $K$ satisfies detailed balance for $\pi > 0$ and $\Gamma$ is skew-symmetric, the vorticity
of `addVorticityMatrix π K Γ` equals $\Gamma$. -/
theorem vorticityMatrixOf_addVorticityMatrix {K Γ : Matrix S S ℝ} {π : S → ℝ}
    (hdb : IsDiscreteDetailedBalance K π) (hπ : ∀ x, 0 < π x)
    (hskew : ∀ x y, Γ x y = -Γ y x) :
    vorticityMatrixOf π (addVorticityMatrix π K Γ) = Γ := by
  ext x y; have hx := (hπ x).ne'; have hy := (hπ y).ne'
  have hflux := hdb.flux_eq x y; have hsy := hskew y x
  simp only [vorticityMatrixOf_apply, addVorticityMatrix_apply]; rw [hsy]; field_simp; linarith

/-- Adding a vorticity matrix $\Gamma$ to a $\pi$-reversible Markov matrix $K$ preserves invariance
of $\pi$ whenever the perturbed matrix is entrywise nonnegative. -/
theorem isDiscreteInvariant_addVorticityMatrix {K Γ : Matrix S S ℝ} {π : S → ℝ}
    (hK : IsDiscreteMarkovMatrix K) (hdb : IsDiscreteDetailedBalance K π)
    (hπ : IsDiscreteDist π) (hΓ : IsVorticityMatrix Γ)
    (hnonneg : ∀ x y, 0 ≤ addVorticityMatrix π K Γ x y) :
    IsDiscreteInvariant (addVorticityMatrix π K Γ) π := by
  have hP := isDiscreteMarkovMatrix_addVorticityMatrix hK hΓ hnonneg
  rw [isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero hP hπ,
    vorticityMatrixOf_addVorticityMatrix hdb hπ.pos hΓ.skewSymm]
  exact hΓ.tsum_row_eq_zero

/-- Canonical decomposition $P = K + \frac{1}{2}\mathrm{diag}(\pi)^{-1}\Gamma$ for $\pi > 0$. -/
theorem addVorticityMatrix_discreteReversiblePart_vorticityMatrixOf {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ) :
    addVorticityMatrix π (discreteReversiblePart π P) (vorticityMatrixOf π P) = P := by
  ext x y; have hx := (hπ x).ne'
  simp only [addVorticityMatrix_apply, discreteReversiblePart_apply,
    discreteTimeReversed_apply, vorticityMatrixOf_apply]; field_simp; ring

end DiscreteVorticity

/-! ### Sections 2.2 & 2.3: Classical and non-reversible Metropolis–Hastings -/

section DiscreteMHAndNRMH

variable {S : Type*}

/-- Symmetric structure condition on $Q$: $Q(y, x) = 0$ whenever $Q(x, y) = 0$. -/
def HasSymmetricStructure (Q : Matrix S S ℝ) : Prop := ∀ x y, Q x y = 0 → Q y x = 0

theorem hasSymmetricStructure_def (Q : Matrix S S ℝ) :
    HasSymmetricStructure Q = ∀ x y, Q x y = 0 → Q y x = 0 := rfl

@[simp, grind =]
theorem hasSymmetricStructure_iff {Q : Matrix S S ℝ} :
    HasSymmetricStructure Q ↔ ∀ x y, Q x y = 0 → Q y x = 0 := Iff.rfl

/-- Symmetric equivalence form $Q(x, y) = 0 \leftrightarrow Q(y, x) = 0$. -/
theorem hasSymmetricStructure_iff_symm {Q : Matrix S S ℝ} :
    HasSymmetricStructure Q ↔ ∀ x y, Q x y = 0 ↔ Q y x = 0 :=
  ⟨fun h x y ↦ ⟨h x y, h y x⟩, fun h x y ↦ (h x y).mp⟩

/-- Nonzero-entry equivalence $Q(x, y) \neq 0 \leftrightarrow Q(y, x) \neq 0$ under
`HasSymmetricStructure`. -/
theorem HasSymmetricStructure.ne_zero_iff {Q : Matrix S S ℝ} (hsym : HasSymmetricStructure Q)
    (x y : S) : Q x y ≠ 0 ↔ Q y x ≠ 0 :=
  not_congr ((hasSymmetricStructure_iff_symm.mp hsym) x y)

/-- Classical Hastings ratio $R_0(x, y) = \frac{\pi(y)\,Q(y, x)}{\pi(x)\,Q(x, y)}$ when
$\pi(x)\,Q(x, y) \ne 0$, and $1$ otherwise. -/
noncomputable def discreteMHRatio (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) : ℝ :=
  if π x * Q x y ≠ 0 then (π y * Q y x) / (π x * Q x y) else 1

theorem discreteMHRatio_def (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) :
    discreteMHRatio π Q x y =
      if π x * Q x y ≠ 0 then (π y * Q y x) / (π x * Q x y) else 1 := rfl

/-- Explicit fraction formula for `discreteMHRatio` when $\pi(x)\,Q(x, y) \neq 0$. -/
theorem discreteMHRatio_of_ne_zero {π : S → ℝ} {Q : Matrix S S ℝ} {x y : S}
    (h : π x * Q x y ≠ 0) : discreteMHRatio π Q x y = (π y * Q y x) / (π x * Q x y) := by
  simp [discreteMHRatio_def, h]

@[simp, grind =]
theorem discreteMHRatio_of_eq_zero {π : S → ℝ} {Q : Matrix S S ℝ} {x y : S}
    (h : π x * Q x y = 0) : discreteMHRatio π Q x y = 1 := by simp [discreteMHRatio_def, h]

@[simp, grind =]
theorem discreteMHRatio_self (π : S → ℝ) (Q : Matrix S S ℝ) (x : S) :
    discreteMHRatio π Q x x = 1 := by
  by_cases h : π x * Q x x = 0
  · exact discreteMHRatio_of_eq_zero h
  · rw [discreteMHRatio_of_ne_zero h, div_self h]

/-- Classical MH acceptance probability $A_0(x, y) = \min(1, R_0(x, y))$. -/
noncomputable def discreteMHAcceptProb (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) : ℝ :=
  min 1 (discreteMHRatio π Q x y)

theorem discreteMHAcceptProb_def (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) :
    discreteMHAcceptProb π Q x y = min 1 (discreteMHRatio π Q x y) := rfl

@[simp, grind =]
theorem discreteMHAcceptProb_self (π : S → ℝ) (Q : Matrix S S ℝ) (x : S) :
    discreteMHAcceptProb π Q x x = 1 := by simp [discreteMHAcceptProb_def]

/-- Classical MH acceptance probabilities are bounded above by $1$. -/
theorem discreteMHAcceptProb_le_one (π : S → ℝ) (Q : Matrix S S ℝ) (x y : S) :
    discreteMHAcceptProb π Q x y ≤ 1 := min_le_left _ _

/-- Classical MH transition matrix $P_0(x, y)$: off-diagonal $Q(x, y)\,A_0(x, y)$ and diagonal
$Q(x, x) + \sum'_{z \ne x} Q(x, z)(1 - A_0(x, z))$. -/
noncomputable def discreteMHMatrix [DecidableEq S] (π : S → ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y ↦
    if x = y then Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteMHAcceptProb π Q x z)
    else Q x y * discreteMHAcceptProb π Q x y

theorem discreteMHMatrix_def [DecidableEq S] (π : S → ℝ) (Q : Matrix S S ℝ) :
    discreteMHMatrix π Q = fun x y ↦
      if x = y then Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteMHAcceptProb π Q x z)
      else Q x y * discreteMHAcceptProb π Q x y := rfl

@[simp, grind =]
theorem discreteMHMatrix_of_ne [DecidableEq S] (π : S → ℝ) (Q : Matrix S S ℝ) {x y : S}
    (hxy : x ≠ y) : discreteMHMatrix π Q x y = Q x y * discreteMHAcceptProb π Q x y := by
  simp [discreteMHMatrix_def, hxy]

@[simp, grind =]
theorem discreteMHMatrix_diag [DecidableEq S] (π : S → ℝ) (Q : Matrix S S ℝ) (x : S) :
    discreteMHMatrix π Q x x =
      Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteMHAcceptProb π Q x z) := by
  simp [discreteMHMatrix_def]

/-- Finite-state formula for $P_0(x, x)$ over `Finset.univ.erase x`. -/
theorem discreteMHMatrix_diag_fintype [Fintype S] [DecidableEq S] (π : S → ℝ)
    (Q : Matrix S S ℝ) (x : S) :
    discreteMHMatrix π Q x x =
      Q x x + ∑ z ∈ univ.erase x, Q x z * (1 - discreteMHAcceptProb π Q x z) := by
  rw [discreteMHMatrix_diag, tsum_fintype (L := .unconditional S),
    ← sum_erase_add univ _ (mem_univ x)]
  simp only [↓reduceIte, add_zero]
  exact congrArg (Q x x + ·) (sum_congr rfl fun z hz ↦ ite_eq_right (ne_of_mem_erase hz))

/-- Reciprocal order equivalence $R_0(x, y) \le 1 \leftrightarrow 1 \le R_0(y, x)$ for classical MH.
-/
theorem discreteMHRatio_le_one_iff_ge_one {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q) (x y : S) :
    discreteMHRatio π Q x y ≤ 1 ↔ 1 ≤ discreteMHRatio π Q y x := by
  by_cases hxy : Q x y = 0
  · simp [hxy, hsym x y hxy]
  · have hpxy := mul_pos (hπ x) ((hQ x y).lt_of_ne' hxy)
    have hpyx := mul_pos (hπ y) ((hQ y x).lt_of_ne' ((hsym.ne_zero_iff x y).mp hxy))
    rw [discreteMHRatio_of_ne_zero hpxy.ne', discreteMHRatio_of_ne_zero hpyx.ne',
      div_le_one hpxy, one_le_div hpyx]

/-- Non-reversible Hastings ratio
$R_\Gamma(x, y) = \frac{\Gamma(x, y) + \pi(y)\,Q(y, x)}{\pi(x)\,Q(x, y)}$
when $\pi(x)\,Q(x, y) \ne 0$, and $1$ otherwise. -/
noncomputable def discreteNRMHRatio (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x y : S) : ℝ :=
  if π x * Q x y ≠ 0 then (Γ x y + π y * Q y x) / (π x * Q x y) else 1

theorem discreteNRMHRatio_def (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x y : S) :
    discreteNRMHRatio π Q Γ x y =
      if π x * Q x y ≠ 0 then (Γ x y + π y * Q y x) / (π x * Q x y) else 1 := rfl

/-- Explicit fraction formula for `discreteNRMHRatio` when $\pi(x)\,Q(x, y) \neq 0$. -/
theorem discreteNRMHRatio_of_ne_zero {π : S → ℝ} {Q : Matrix S S ℝ} (Γ : Matrix S S ℝ) {x y : S}
    (h : π x * Q x y ≠ 0) :
    discreteNRMHRatio π Q Γ x y = (Γ x y + π y * Q y x) / (π x * Q x y) := by
  simp [discreteNRMHRatio_def, h]

@[simp, grind =]
theorem discreteNRMHRatio_of_eq_zero {π : S → ℝ} {Q : Matrix S S ℝ} (Γ : Matrix S S ℝ) {x y : S}
    (h : π x * Q x y = 0) : discreteNRMHRatio π Q Γ x y = 1 := by simp [discreteNRMHRatio_def, h]

@[simp]
theorem discreteNRMHRatio_zero (π : S → ℝ) (Q : Matrix S S ℝ) :
    discreteNRMHRatio π Q 0 = discreteMHRatio π Q := by
  ext x y; simp [discreteNRMHRatio_def, discreteMHRatio_def]

/-- Non-reversible MH acceptance probability $A_\Gamma(x, y) = \min(1, R_\Gamma(x, y))$. -/
noncomputable def discreteNRMHAcceptProb (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x y : S) : ℝ :=
  min 1 (discreteNRMHRatio π Q Γ x y)

theorem discreteNRMHAcceptProb_def (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x y : S) :
    discreteNRMHAcceptProb π Q Γ x y = min 1 (discreteNRMHRatio π Q Γ x y) := rfl

/-- Non-reversible MH acceptance probabilities are bounded above by $1$. -/
theorem discreteNRMHAcceptProb_le_one (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x y : S) :
    discreteNRMHAcceptProb π Q Γ x y ≤ 1 := min_le_left _ _

@[simp]
theorem discreteNRMHAcceptProb_zero (π : S → ℝ) (Q : Matrix S S ℝ) :
    discreteNRMHAcceptProb π Q 0 = discreteMHAcceptProb π Q := by
  ext x y; simp [discreteNRMHAcceptProb_def, discreteMHAcceptProb_def]

/-- Non-reversible MH transition matrix $P_\Gamma(x, y)$: off-diagonal $Q(x, y)\,A_\Gamma(x, y)$
and diagonal $Q(x, x) + \sum'_{z \ne x} Q(x, z)(1 - A_\Gamma(x, z))$. -/
noncomputable def discreteNRMHMatrix [DecidableEq S] (π : S → ℝ) (Q Γ : Matrix S S ℝ) :
    Matrix S S ℝ :=
  fun x y ↦
    if x = y then Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteNRMHAcceptProb π Q Γ x z)
    else Q x y * discreteNRMHAcceptProb π Q Γ x y

theorem discreteNRMHMatrix_def [DecidableEq S] (π : S → ℝ) (Q Γ : Matrix S S ℝ) :
    discreteNRMHMatrix π Q Γ = fun x y ↦
      if x = y then
        Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteNRMHAcceptProb π Q Γ x z)
      else Q x y * discreteNRMHAcceptProb π Q Γ x y := rfl

@[simp, grind =]
theorem discreteNRMHMatrix_of_ne [DecidableEq S] (π : S → ℝ) (Q Γ : Matrix S S ℝ) {x y : S}
    (hxy : x ≠ y) : discreteNRMHMatrix π Q Γ x y = Q x y * discreteNRMHAcceptProb π Q Γ x y := by
  simp [discreteNRMHMatrix_def, hxy]

@[simp, grind =]
theorem discreteNRMHMatrix_diag [DecidableEq S] (π : S → ℝ) (Q Γ : Matrix S S ℝ) (x : S) :
    discreteNRMHMatrix π Q Γ x x =
      Q x x + ∑' z, if z = x then 0 else Q x z * (1 - discreteNRMHAcceptProb π Q Γ x z) := by
  simp [discreteNRMHMatrix_def]

/-- Finite-state formula for $P_\Gamma(x, x)$ over `Finset.univ.erase x`. -/
theorem discreteNRMHMatrix_diag_fintype [Fintype S] [DecidableEq S] (π : S → ℝ)
    (Q Γ : Matrix S S ℝ) (x : S) :
    discreteNRMHMatrix π Q Γ x x =
      Q x x + ∑ z ∈ univ.erase x, Q x z * (1 - discreteNRMHAcceptProb π Q Γ x z) := by
  rw [discreteNRMHMatrix_diag, tsum_fintype (L := .unconditional S),
    ← sum_erase_add univ _ (mem_univ x)]
  simp only [↓reduceIte, add_zero]
  exact congrArg (Q x x + ·) (sum_congr rfl fun z hz ↦ ite_eq_right (ne_of_mem_erase hz))

/-- Consistency at $\Gamma = 0$: `discreteNRMHMatrix π Q 0 = discreteMHMatrix π Q`. -/
@[simp]
theorem discreteNRMHMatrix_zero [DecidableEq S] (π : S → ℝ) (Q : Matrix S S ℝ) :
    discreteNRMHMatrix π Q 0 = discreteMHMatrix π Q := by
  ext x y; simp [discreteNRMHMatrix_def, discreteMHMatrix_def]

/-- Compatible discrete combination $(Q, \Gamma, \pi)$: symmetric structure of $Q$, vorticity of
$\Gamma$, and $\Gamma(x, y) \ge -\pi(y)\,Q(y, x)$ for all $x, y \in S$. -/
def IsCompatibleDiscreteVorticity (π : S → ℝ) (Q Γ : Matrix S S ℝ) : Prop :=
  HasSymmetricStructure Q ∧ IsVorticityMatrix Γ ∧ ∀ x y, -π y * Q y x ≤ Γ x y

theorem isCompatibleDiscreteVorticity_def (π : S → ℝ) (Q Γ : Matrix S S ℝ) :
    IsCompatibleDiscreteVorticity π Q Γ =
      (HasSymmetricStructure Q ∧ IsVorticityMatrix Γ ∧ ∀ x y, -π y * Q y x ≤ Γ x y) := rfl

@[simp, grind =]
theorem isCompatibleDiscreteVorticity_iff {π : S → ℝ} {Q Γ : Matrix S S ℝ} :
    IsCompatibleDiscreteVorticity π Q Γ ↔
      HasSymmetricStructure Q ∧ IsVorticityMatrix Γ ∧ ∀ x y, -π y * Q y x ≤ Γ x y := Iff.rfl

/-- Two-sided flux bound $-\pi(y)\,Q(y, x) \le \Gamma(x, y) \le \pi(x)\,Q(x, y)$ from skew-symmetry
and the lower bound. -/
theorem vorticity_bounds_of_lower_bound {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hskew : ∀ x y, Γ x y = -Γ y x) (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) (x y : S) :
    -π y * Q y x ≤ Γ x y ∧ Γ x y ≤ π x * Q x y :=
  ⟨hbound x y, by linarith [hskew x y, hbound y x]⟩

/-- Under symmetric structure of $Q$, skew-symmetry of $\Gamma$, and the vorticity lower bound,
$Q(x, y) = 0 \implies \Gamma(x, y) = 0$. -/
theorem vorticity_eq_zero_of_proposal_eq_zero {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hsym : HasSymmetricStructure Q) (hskew : ∀ x y, Γ x y = -Γ y x)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) {x y : S} (hQxy : Q x y = 0) :
    Γ x y = 0 := by
  have hQyx : Q y x = 0 := hsym x y hQxy
  have hbd := vorticity_bounds_of_lower_bound hskew hbound x y
  rw [hQxy, hQyx, mul_zero, mul_zero] at hbd; linarith

/-- Nonnegativity of the NRMH acceptance probability under $\pi \ge 0$, $Q \ge 0$, and the lower
vorticity bound $\Gamma(x, y) \ge -\pi(y)\,Q(y, x)$. -/
theorem discreteNRMHAcceptProb_nonneg {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) (x y : S) :
    0 ≤ discreteNRMHAcceptProb π Q Γ x y := by
  rw [discreteNRMHAcceptProb_def]; refine le_min zero_le_one ?_
  by_cases h : π x * Q x y = 0
  · rw [discreteNRMHRatio_of_eq_zero Γ h]; exact zero_le_one
  · rw [discreteNRMHRatio_of_ne_zero Γ h]
    exact div_nonneg (by linarith [hbound x y]) (mul_nonneg (hπ x) (hQ x y))

/-- Accepted-flux minimum identity: $\pi(x)\,Q(x, y)\,A_\Gamma(x, y) =
\min(\pi(x)\,Q(x, y), \Gamma(x, y) + \pi(y)\,Q(y, x))$. -/
theorem mul_discreteNRMHAcceptProb_eq_min {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q)
    (hskew : ∀ x y, Γ x y = -Γ y x) (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) (x y : S) :
    π x * (Q x y * discreteNRMHAcceptProb π Q Γ x y) =
      min (π x * Q x y) (Γ x y + π y * Q y x) := by
  by_cases hQxy : Q x y = 0
  · simp [hQxy, hsym x y hQxy, vorticity_eq_zero_of_proposal_eq_zero hsym hskew hbound hQxy]
  · have hpxy_pos : 0 < π x * Q x y := mul_pos (hπ x) ((hQ x y).lt_of_ne' hQxy)
    rw [← mul_assoc, discreteNRMHAcceptProb_def, discreteNRMHRatio_of_ne_zero Γ hpxy_pos.ne',
      mul_min_of_nonneg _ _ hpxy_pos.le, mul_one, mul_div_cancel₀ _ hpxy_pos.ne']

/-- Swap asymmetry of $R_\Gamma$: when $Q(x, y) \ne 0$,
$1 < R_\Gamma(y, x) \leftrightarrow R_\Gamma(x, y) < 1$. -/
theorem one_lt_discreteNRMHRatio_swap_iff {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q)
    (hskew : ∀ x y, Γ x y = -Γ y x) {x y : S} (hQxy : Q x y ≠ 0) :
    1 < discreteNRMHRatio π Q Γ y x ↔ discreteNRMHRatio π Q Γ x y < 1 := by
  have hpxy := mul_pos (hπ x) ((hQ x y).lt_of_ne' hQxy)
  have hpyx := mul_pos (hπ y) ((hQ y x).lt_of_ne' ((hsym.ne_zero_iff x y).mp hQxy))
  rw [discreteNRMHRatio_of_ne_zero Γ hpyx.ne', discreteNRMHRatio_of_ne_zero Γ hpxy.ne',
    one_lt_div hpyx, div_lt_one hpxy, hskew y x]
  constructor <;> intro h <;> linarith

/-- Weak-inequality swap equivalence $R_\Gamma(x, y) \le 1 \leftrightarrow 1 \le R_\Gamma(y, x)$. -/
theorem discreteNRMHRatio_le_one_iff_one_le_swap {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q)
    (hskew : ∀ x y, Γ x y = -Γ y x) (x y : S) :
    discreteNRMHRatio π Q Γ x y ≤ 1 ↔ 1 ≤ discreteNRMHRatio π Q Γ y x := by
  by_cases hQxy : Q x y = 0
  · simp [hQxy, hsym x y hQxy]
  · rw [← not_lt, ← not_lt]
    exact not_congr (one_lt_discreteNRMHRatio_swap_iff hπ hQ hsym hskew
      ((hsym.ne_zero_iff x y).mp hQxy))

private lemma summable_offDiag_mul [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q)
    (x : S) {w : S → ℝ} (hw₀ : ∀ z, 0 ≤ w z) (hw₁ : ∀ z, w z ≤ 1) :
    Summable (fun z ↦ if z = x then 0 else Q x z * w z) := by
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_) (hQ.summable_row x)
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hQ.nonneg x z) (hw₀ z)
  · split_ifs with hzx
    · subst hzx; exact hQ.nonneg z z
    · exact mul_le_of_le_one_right (hQ.nonneg x z) (hw₁ z)

/-- For a discrete Markov matrix $Q$, nonnegative weights $\pi$, and lower-bounded $\Gamma$,
`discreteNRMHMatrix π Q Γ` is a discrete Markov matrix. -/
theorem isDiscreteMarkovMatrix_discreteNRMHMatrix [DecidableEq S] {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hπ : ∀ x, 0 ≤ π x)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) :
    IsDiscreteMarkovMatrix (discreteNRMHMatrix π Q Γ) := by
  have hacc_nn (x z : S) := discreteNRMHAcceptProb_nonneg hπ hQ.nonneg hbound x z
  have hacc_le (x z : S) := discreteNRMHAcceptProb_le_one π Q Γ x z
  have hrej_sum (x : S) := summable_offDiag_mul hQ x
    (fun z ↦ sub_nonneg.mpr (hacc_le x z)) (fun z ↦ by linarith [hacc_nn x z])
  have hoff_sum (x : S) := summable_offDiag_mul hQ x (hacc_nn x) (hacc_le x)
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; rw [discreteNRMHMatrix_diag]
      refine add_nonneg (hQ.nonneg x x) (tsum_nonneg fun z ↦ ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hQ.nonneg x z) (sub_nonneg.mpr (hacc_le x z))
    · rw [discreteNRMHMatrix_of_ne π Q Γ hxy]; exact mul_nonneg (hQ.nonneg x y) (hacc_nn x y)
  · have hrow_eq : discreteNRMHMatrix π Q Γ x = fun y ↦
        (if y = x then discreteNRMHMatrix π Q Γ x x else 0) +
          (if y = x then 0 else Q x y * discreteNRMHAcceptProb π Q Γ x y) := by
      ext y; by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, discreteNRMHMatrix_of_ne π Q Γ (Ne.symm hyx)]
    have hsingle := (hasSum_ite_eq x (discreteNRMHMatrix π Q Γ x x)).summable
    refine ⟨hrow_eq ▸ hsingle.add (hoff_sum x), ?_⟩
    rw [hrow_eq, hsingle.tsum_add (hoff_sum x), tsum_ite_eq, discreteNRMHMatrix_diag, add_assoc,
      ← (hrej_sum x).tsum_add (hoff_sum x)]
    have hcomb : (fun z ↦
        (if z = x then 0 else Q x z * (1 - discreteNRMHAcceptProb π Q Γ x z)) +
          (if z = x then 0 else Q x z * discreteNRMHAcceptProb π Q Γ x z)) =
        fun z ↦ if z = x then 0 else Q x z * 1 := by ext z; split_ifs <;> ring
    have hQsplit : Q x = fun z ↦
        (if z = x then Q x x else 0) + (if z = x then 0 else Q x z * 1) := by
      ext z; by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    have hQsingle := (hasSum_ite_eq x (Q x x)).summable
    have hQoff := summable_offDiag_mul hQ x (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    have h1 := hQ.tsum_row x
    rw [hQsplit, hQsingle.tsum_add hQoff, tsum_ite_eq] at h1
    rwa [hcomb]

/-- Classical MH produces a discrete Markov matrix whenever $Q$ is a discrete Markov matrix and
$\pi \ge 0$. -/
theorem isDiscreteMarkovMatrix_discreteMHMatrix [DecidableEq S] {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hπ : ∀ x, 0 ≤ π x) :
    IsDiscreteMarkovMatrix (discreteMHMatrix π Q) := by
  rw [← discreteNRMHMatrix_zero]
  exact isDiscreteMarkovMatrix_discreteNRMHMatrix hQ hπ fun x y ↦ by
    simp only [Matrix.zero_apply, neg_mul, Left.neg_nonpos_iff]
    exact mul_nonneg (hπ y) (hQ.nonneg y x)

/-- Exact vorticity realization: `vorticityMatrixOf π (discreteNRMHMatrix π Q Γ) = Γ`. -/
theorem vorticityMatrixOf_discreteNRMHMatrix [DecidableEq S] {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q)
    (hskew : ∀ x y, Γ x y = -Γ y x) (hπ : ∀ x, 0 < π x)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) :
    vorticityMatrixOf π (discreteNRMHMatrix π Q Γ) = Γ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; rw [vorticityMatrixOf_self]; linarith [hskew x x]
  · rw [vorticityMatrixOf_apply, discreteNRMHMatrix_of_ne π Q Γ hxy,
      discreteNRMHMatrix_of_ne π Q Γ (Ne.symm hxy),
      mul_discreteNRMHAcceptProb_eq_min hπ hQ hsym hskew hbound x y,
      mul_discreteNRMHAcceptProb_eq_min hπ hQ hsym hskew hbound y x, hskew y x]
    rcases le_total (π x * Q x y) (Γ x y + π y * Q y x) with hle | hle
    · rw [min_eq_left hle, min_eq_right (by linarith)]; ring
    · rw [min_eq_right hle, min_eq_left (by linarith)]; ring

/-- Classical MH satisfies detailed balance with respect to $\pi > 0$. -/
theorem isDiscreteDetailedBalance_discreteMHMatrix [DecidableEq S] {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) (hsym : HasSymmetricStructure Q) (hπ : ∀ x, 0 < π x) :
    IsDiscreteDetailedBalance (discreteMHMatrix π Q) π := by
  rw [isDiscreteDetailedBalance_iff_vorticityMatrixOf_eq_zero, ← discreteNRMHMatrix_zero]
  exact vorticityMatrixOf_discreteNRMHMatrix hQ hsym (fun _ _ ↦ by simp) hπ fun x y ↦ by
    simp only [Matrix.zero_apply, neg_mul, Left.neg_nonpos_iff]
    exact mul_nonneg (hπ y).le (hQ y x)

/-- Classical MH leaves any positive $\ell^1$ distribution $\pi$ invariant. -/
theorem isDiscreteInvariant_discreteMHMatrix [DecidableEq S] {π : S → ℝ} {Q : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hsym : HasSymmetricStructure Q) (hπ : IsDiscreteDist π) :
    IsDiscreteInvariant (discreteMHMatrix π Q) π :=
  (isDiscreteDetailedBalance_discreteMHMatrix hQ.nonneg hsym hπ.pos).isDiscreteInvariant
    (isDiscreteMarkovMatrix_discreteMHMatrix hQ hπ.nonneg)

/-- Main discrete NRMH theorem: for a discrete Markov matrix $Q$, positive $\ell^1$ distribution
$\pi$, and compatible $\Gamma$, $P_\Gamma$ is a discrete Markov matrix with invariant distribution
$\pi$ and vorticity $\Gamma$. -/
theorem isDiscreteInvariant_and_vorticityMatrixOf_discreteNRMHMatrix [DecidableEq S]
    {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hπ : IsDiscreteDist π)
    (hcomp : IsCompatibleDiscreteVorticity π Q Γ) :
    IsDiscreteMarkovMatrix (discreteNRMHMatrix π Q Γ) ∧
      IsDiscreteInvariant (discreteNRMHMatrix π Q Γ) π ∧
      vorticityMatrixOf π (discreteNRMHMatrix π Q Γ) = Γ := by
  obtain ⟨hsym, hΓ, hbound⟩ := hcomp
  have hM := isDiscreteMarkovMatrix_discreteNRMHMatrix hQ hπ.nonneg hbound
  have hvort := vorticityMatrixOf_discreteNRMHMatrix hQ.nonneg hsym hΓ.skewSymm hπ.pos hbound
  refine ⟨hM, ?_, hvort⟩
  rw [isDiscreteInvariant_iff_tsum_vorticityMatrixOf_eq_zero hM hπ, hvort]
  exact hΓ.tsum_row_eq_zero

/-- Stationarity corollary: `discreteNRMHMatrix π Q Γ` leaves $\pi$ invariant. -/
theorem isDiscreteInvariant_discreteNRMHMatrix [DecidableEq S] {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hπ : IsDiscreteDist π)
    (hcomp : IsCompatibleDiscreteVorticity π Q Γ) :
    IsDiscreteInvariant (discreteNRMHMatrix π Q Γ) π :=
  (isDiscreteInvariant_and_vorticityMatrixOf_discreteNRMHMatrix hQ hπ hcomp).2.1

end DiscreteMHAndNRMH

/-! ### Section 2.4: General observations, irreducibility, and equivalence of constructions -/

section GeneralObservations

variable {S : Type*}

/-- Every discrete Markov chain $P$ with symmetric structure and positive $\ell^1$ invariant
distribution $\pi$ forms a compatible combination with `vorticityMatrixOf π P`. -/
theorem isCompatibleDiscreteVorticity_self {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsDiscreteMarkovMatrix P) (hsym : HasSymmetricStructure P)
    (hπ : IsDiscreteDist π) (hinv : IsDiscreteInvariant P π) :
    IsCompatibleDiscreteVorticity π P (vorticityMatrixOf π P) := by
  refine ⟨hsym, isVorticityMatrix_vorticityMatrixOf hP hπ hinv, fun x y ↦ ?_⟩
  rw [vorticityMatrixOf_apply]; linarith [mul_nonneg (hπ.nonneg x) (hP.nonneg x y)]

/-- Self-recovery: using $P$ as proposal and `vorticityMatrixOf π P` as vorticity in NRMH
reproduces $P$ identically. -/
theorem discreteNRMHMatrix_self_eq [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) :
    discreteNRMHMatrix π P (vorticityMatrixOf π P) = P := by
  have hacc_one (x y : S) : discreteNRMHAcceptProb π P (vorticityMatrixOf π P) x y = 1 := by
    rw [discreteNRMHAcceptProb_def]
    by_cases h : π x * P x y = 0
    · rw [discreteNRMHRatio_of_eq_zero _ h, min_self]
    · rw [discreteNRMHRatio_of_ne_zero _ h, vorticityMatrixOf_apply]
      rw [show π x * P x y - π y * P y x + π y * P y x = π x * P x y by ring, div_self h, min_self]
  ext x y
  by_cases hxy : x = y
  · subst hxy; rw [discreteNRMHMatrix_diag]; simp [hacc_one]
  · rw [discreteNRMHMatrix_of_ne π P _ hxy, hacc_one x y, mul_one]

/-- Boundary vanishing: when $\pi(x) > 0$, $x \ne y$, and $\Gamma(x, y) = -\pi(y)\,Q(y, x)$,
$P_\Gamma(x, y) = 0$ even when $Q(x, y) \ne 0$. -/
theorem discreteNRMHMatrix_eq_zero_of_vorticity_eq_neg [DecidableEq S] {π : S → ℝ}
    {Q Γ : Matrix S S ℝ} {x y : S} (hπx : 0 < π x) (hxy : x ≠ y) (heq : Γ x y = -π y * Q y x) :
    discreteNRMHMatrix π Q Γ x y = 0 := by
  rw [discreteNRMHMatrix_of_ne π Q Γ hxy]
  by_cases hQxy : Q x y = 0
  · rw [hQxy, zero_mul]
  · rw [discreteNRMHAcceptProb_def, discreteNRMHRatio_of_ne_zero Γ (mul_ne_zero hπx.ne' hQxy),
      heq, show -π y * Q y x + π y * Q y x = 0 by ring, zero_div, min_eq_right zero_le_one,
      mul_zero]

/-- Under the strict vorticity bound $-\pi(y)\,Q(y, x) < \Gamma(x, y)$ whenever $Q(x, y) \ne 0$,
off-diagonal positivity satisfies $0 < P_\Gamma(x, y) \leftrightarrow 0 < Q(x, y)$. -/
theorem discreteNRMHMatrix_pos_iff_of_lt [DecidableEq S] {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hQ : ∀ x y, 0 ≤ Q x y)
    (hlt : ∀ x y, Q x y ≠ 0 → -π y * Q y x < Γ x y) {x y : S} (hxy : x ≠ y) :
    0 < discreteNRMHMatrix π Q Γ x y ↔ 0 < Q x y := by
  rw [discreteNRMHMatrix_of_ne π Q Γ hxy]
  refine ⟨fun hpos ↦ ?_, fun hQpos ↦ ?_⟩
  · by_contra! hle
    rw [le_antisymm hle (hQ x y), zero_mul] at hpos; exact lt_irrefl 0 hpos
  · have hpxy : 0 < π x * Q x y := mul_pos (hπ x) hQpos
    refine mul_pos hQpos ?_
    rw [discreteNRMHAcceptProb_def, discreteNRMHRatio_of_ne_zero Γ hpxy.ne', lt_min_iff]
    exact ⟨zero_lt_one, div_pos (by linarith [hlt x y hQpos.ne']) hpxy⟩

private lemma exists_pos_path_quiver {Q₁ Q₂ : Quiver S}
    (himp : ∀ ⦃u v : S⦄, u ≠ v → Nonempty (@Quiver.Hom S Q₁ u v) →
      Nonempty (@Quiver.Hom S Q₂ u v))
    (hloop : ∀ u : S, Nonempty (@Quiver.Hom S Q₁ u u) →
      ∃ p : @Quiver.Path S Q₂ u u, 0 < @Quiver.Path.length S Q₂ u u p)
    {i j : S} (p : @Quiver.Path S Q₁ i j) (hp : 0 < @Quiver.Path.length S Q₁ i j p) :
    ∃ q : @Quiver.Path S Q₂ i j, 0 < @Quiver.Path.length S Q₂ i j q := by
  let _ : Quiver S := Q₁
  induction p with
  | nil => cases Nat.lt_irrefl 0 hp
  | @cons b c q e ih =>
    by_cases hq : @Quiver.Path.length S Q₁ i b q = 0
    · cases @Quiver.Path.eq_of_length_zero S Q₁ i b q hq
      by_cases hbc : i = c
      · subst hbc; exact hloop i ⟨e⟩
      · obtain ⟨e₂⟩ := himp hbc ⟨e⟩
        let _ : Quiver S := Q₂
        exact ⟨Quiver.Hom.toPath e₂, by simp⟩
    · obtain ⟨q₂, hq₂⟩ := ih (Nat.pos_of_ne_zero hq)
      by_cases hbc : b = c
      · subst hbc; exact ⟨q₂, hq₂⟩
      · obtain ⟨e₂⟩ := himp hbc ⟨e⟩
        let _ : Quiver S := Q₂
        exact ⟨q₂.cons e₂, by simp⟩

/-- Under compatibility and the strict vorticity bound $-\pi(y)\,Q(y, x) < \Gamma(x, y)$ whenever
$Q(x, y) \ne 0$, irreducibility of $Q$ implies irreducibility of `discreteNRMHMatrix π Q Γ`. -/
theorem isIrreducible_discreteNRMHMatrix_of_lt [DecidableEq S] {π : S → ℝ} {Q Γ : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hπ : ∀ x, 0 < π x)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y)
    (hlt : ∀ x y, Q x y ≠ 0 → -π y * Q y x < Γ x y)
    (hIrr : Q.IsIrreducible) :
    (discreteNRMHMatrix π Q Γ).IsIrreducible := by
  have hP := isDiscreteMarkovMatrix_discreteNRMHMatrix hQ (fun x ↦ (hπ x).le) hbound
  refine ⟨hP.nonneg, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hIrr.connected i j
  exact exists_pos_path_quiver (Q₁ := Q.toQuiver) (Q₂ := (discreteNRMHMatrix π Q Γ).toQuiver)
    (fun u v huv ⟨e⟩ ↦
      ⟨PLift.up ((discreteNRMHMatrix_pos_iff_of_lt hπ hQ.nonneg hlt huv).mpr e.down)⟩)
    (fun u ⟨e⟩ ↦ by
      have hduu : 0 < discreteNRMHMatrix π Q Γ u u := by
        rw [discreteNRMHMatrix_diag]
        refine add_pos_of_pos_of_nonneg e.down (tsum_nonneg fun z ↦ ?_)
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hQ.nonneg u z)
            (sub_nonneg.mpr (discreteNRMHAcceptProb_le_one π Q Γ u z))
      let _ : Quiver S := (discreteNRMHMatrix π Q Γ).toQuiver
      exact ⟨Quiver.Hom.toPath (PLift.up hduu), by simp⟩)
    p hp

/-- Equivalence of NRMH on a vorticity-shifted proposal $Q = H + \frac{1}{2\pi}\,\Gamma$ and adding
vorticity to classical MH:
`discreteNRMHMatrix π Q Γ = addVorticityMatrix π (discreteMHMatrix π H) Γ`. -/
theorem discreteNRMHMatrix_eq_addVorticityMatrix_discreteMHMatrix [DecidableEq S]
    {π : S → ℝ} {Q H Γ : Matrix S S ℝ}
    (hQ : IsDiscreteMarkovMatrix Q) (hH : IsDiscreteMarkovMatrix H)
    (hsymQ : HasSymmetricStructure Q) (hsymH : HasSymmetricStructure H)
    (hπ : ∀ x, 0 < π x) (hΓ : IsVorticityMatrix Γ)
    (hQH : Q = addVorticityMatrix π H Γ)
    (hbound : ∀ x y, -π y * Q y x ≤ Γ x y) :
    discreteNRMHMatrix π Q Γ = addVorticityMatrix π (discreteMHMatrix π H) Γ := by
  have hoff (x y : S) (hxy : x ≠ y) :
      discreteNRMHMatrix π Q Γ x y = addVorticityMatrix π (discreteMHMatrix π H) Γ x y := by
    have hH_min : π x * discreteMHMatrix π H x y = min (π x * H x y) (π y * H y x) := by
      rw [discreteMHMatrix_of_ne π H hxy, ← discreteNRMHAcceptProb_zero]
      exact (mul_discreteNRMHAcceptProb_eq_min hπ hH.nonneg hsymH (fun _ _ ↦ by simp)
        (fun u v ↦ by
          simp only [Matrix.zero_apply, neg_mul, Left.neg_nonpos_iff]
          exact mul_nonneg (hπ v).le (hH.nonneg v u)) x y).trans (by simp)
    have hpx := (hπ x).ne'; have hpy := (hπ y).ne'
    have hQxy_eq : π x * Q x y = π x * H x y + (1 / 2 : ℝ) * Γ x y := by
      rw [hQH, addVorticityMatrix_apply]; field_simp
    have hQyx_eq : π y * Q y x = π y * H y x - (1 / 2 : ℝ) * Γ x y := by
      rw [hQH, addVorticityMatrix_apply, hΓ.skewSymm y x]; field_simp; ring
    have hmin_shift :
        min (π x * H x y + (1 / 2 : ℝ) * Γ x y) (π y * H y x + (1 / 2 : ℝ) * Γ x y) =
          min (π x * H x y) (π y * H y x) + (1 / 2 : ℝ) * Γ x y :=
      min_add_add_right (π x * H x y) (π y * H y x) ((1 / 2 : ℝ) * Γ x y)
    refine mul_left_cancel₀ hpx ?_
    rw [discreteNRMHMatrix_of_ne π Q Γ hxy,
      mul_discreteNRMHAcceptProb_eq_min hπ hQ.nonneg hsymQ hΓ.skewSymm hbound x y,
      hQxy_eq, show Γ x y + π y * Q y x = π y * H y x + (1 / 2 : ℝ) * Γ x y by linarith,
      hmin_shift, ← hH_min, addVorticityMatrix_apply]
    field_simp
  have hP₁ := isDiscreteMarkovMatrix_discreteNRMHMatrix hQ (fun x ↦ (hπ x).le) hbound
  have hMH := isDiscreteMarkovMatrix_discreteMHMatrix hH (fun x ↦ (hπ x).le)
  have hP₂_sum (x : S) : Summable (addVorticityMatrix π (discreteMHMatrix π H) Γ x) :=
    (hMH.summable_row x).add ((hΓ.summable_row x).mul_left (1 / (2 * π x)))
  have hP₂_row (x : S) : ∑' y, addVorticityMatrix π (discreteMHMatrix π H) Γ x y = 1 := by
    simp only [addVorticityMatrix_apply]
    rw [(hMH.summable_row x).tsum_add ((hΓ.summable_row x).mul_left (1 / (2 * π x))),
      hMH.tsum_row x, tsum_mul_left, hΓ.tsum_row_eq_zero x, mul_zero, add_zero]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hdiff_zero :
        ∑' z, (discreteNRMHMatrix π Q Γ x z -
          addVorticityMatrix π (discreteMHMatrix π H) Γ x z) = 0 := by
      rw [(hP₁.summable_row x).tsum_sub (hP₂_sum x), hP₁.tsum_row x, hP₂_row x, sub_self]
    have hdiff_eq :
        (fun z ↦ discreteNRMHMatrix π Q Γ x z -
          addVorticityMatrix π (discreteMHMatrix π H) Γ x z) =
        fun z ↦ if z = x then
          discreteNRMHMatrix π Q Γ x x - addVorticityMatrix π (discreteMHMatrix π H) Γ x x
        else 0 := by
      ext z; by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx, hoff x z (Ne.symm hzx)]
    rw [hdiff_eq, tsum_ite_eq] at hdiff_zero
    exact sub_eq_zero.mp hdiff_zero
  · exact hoff x y hxy

/-! ### Explicit non-reversible irreducible witness on `Fin 3` -/

private noncomputable def finThreeUniformDist : Fin 3 → ℝ := fun _ ↦ 1 / 3

private noncomputable def finThreeUniformProposal : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1 / 3

private noncomputable def finThreeCyclicVorticity : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if j = i + 1 then (1 / 18 : ℝ) else if i = j + 1 then -(1 / 18 : ℝ) else 0

/-- Explicit intended-domain witness on `Fin 3`: compatible $(Q, \Gamma, \pi)$ satisfying the strict
irreducibility bound $-\pi(y)\,Q(y, x) < \Gamma(x, y)$ for all $x, y$, such that $P_\Gamma$ is an
irreducible discrete Markov matrix with invariant distribution $\pi$ and vorticity $\Gamma \ne 0$,
and fails detailed balance with respect to $\pi$. -/
theorem exists_irreducible_nonreversible_discreteNRMH_fin_three :
    ∃ (π : Fin 3 → ℝ) (Q Γ : Matrix (Fin 3) (Fin 3) ℝ),
      IsDiscreteProbDist π ∧ IsDiscreteMarkovMatrix Q ∧ Q.IsIrreducible ∧
      IsCompatibleDiscreteVorticity π Q Γ ∧ (∀ x y, -π y * Q y x < Γ x y) ∧ Γ ≠ 0 ∧
      IsDiscreteMarkovMatrix (discreteNRMHMatrix π Q Γ) ∧
      IsDiscreteInvariant (discreteNRMHMatrix π Q Γ) π ∧
      vorticityMatrixOf π (discreteNRMHMatrix π Q Γ) = Γ ∧
      (discreteNRMHMatrix π Q Γ).IsIrreducible ∧
      ¬ IsDiscreteDetailedBalance (discreteNRMHMatrix π Q Γ) π := by
  refine ⟨finThreeUniformDist, finThreeUniformProposal, finThreeCyclicVorticity, ?_⟩
  have hπ_prob : IsDiscreteProbDist finThreeUniformDist := by
    rw [isDiscreteProbDist_iff_isProbDist_and_pos, isProbDist_iff]
    exact ⟨⟨fun _ ↦ by norm_num [finThreeUniformDist],
      by norm_num [finThreeUniformDist, Fin.sum_univ_three]⟩,
      fun _ ↦ by norm_num [finThreeUniformDist]⟩
  have hQ_markov : IsDiscreteMarkovMatrix finThreeUniformProposal := by
    rw [isDiscreteMarkovMatrix_iff_isStochasticMatrix, isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [finThreeUniformProposal],
      fun _ ↦ by norm_num [finThreeUniformProposal, Fin.sum_univ_three]⟩
  have hQ_irr : finThreeUniformProposal.IsIrreducible := by
    refine Matrix.IsPrimitive.isIrreducible ⟨hQ_markov.nonneg, 1, zero_lt_one, fun i j ↦ ?_⟩
    rw [pow_one]; norm_num [finThreeUniformProposal]
  have hΓ_vort : IsVorticityMatrix finThreeCyclicVorticity := by
    rw [isVorticityMatrix_fintype_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finThreeCyclicVorticity], ?_⟩
    ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, finThreeCyclicVorticity]
  have hlt : ∀ x y : Fin 3,
      -finThreeUniformDist y * finThreeUniformProposal y x < finThreeCyclicVorticity x y := by
    intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [finThreeUniformDist, finThreeUniformProposal, finThreeCyclicVorticity]
  have hsymQ : HasSymmetricStructure finThreeUniformProposal :=
    fun _ _ h ↦ absurd h (by norm_num [finThreeUniformProposal])
  have hcomp : IsCompatibleDiscreteVorticity finThreeUniformDist finThreeUniformProposal
      finThreeCyclicVorticity := ⟨hsymQ, hΓ_vort, fun x y ↦ (hlt x y).le⟩
  have hΓ_ne : finThreeCyclicVorticity ≠ 0 := fun h0 ↦ by
    have h01 : finThreeCyclicVorticity 0 1 = 0 := by rw [h0]; rfl
    norm_num [finThreeCyclicVorticity] at h01
  have hmain := isDiscreteInvariant_and_vorticityMatrixOf_discreteNRMHMatrix
    hQ_markov hπ_prob.isDiscreteDist hcomp
  have hP_irr := isIrreducible_discreteNRMHMatrix_of_lt hQ_markov hπ_prob.isDiscreteDist.pos
    (fun x y ↦ (hlt x y).le) (fun x y _ ↦ hlt x y) hQ_irr
  have hnot_db : ¬ IsDiscreteDetailedBalance
      (discreteNRMHMatrix finThreeUniformDist finThreeUniformProposal finThreeCyclicVorticity)
      finThreeUniformDist := by
    rw [isDiscreteDetailedBalance_iff_vorticityMatrixOf_eq_zero, hmain.2.2]; exact hΓ_ne
  exact ⟨hπ_prob, hQ_markov, hQ_irr, hcomp, hlt, hΓ_ne,
    hmain.1, hmain.2.1, hmain.2.2, hP_irr, hnot_db⟩

end GeneralObservations

end Papers.arxiv_1401_8087
