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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Asymptotic Variance and Central Limit Theorem for Non-Reversible Finite Markov Chains

This module formalizes Section 3.1 of Joris Bierkens, *Non-reversible Metropolis–Hastings*
(`arXiv:1401.8087v3`), establishing the discrete Poisson equation, asymptotic variance,
unconditional finite-state Markov chain Central Limit Theorem (without assuming aperiodicity), and
strict asymptotic-variance reduction under non-zero vorticity perturbations:

1. **Irreducible finite Markov chains and harmonic constancy**: strict positivity and uniqueness of
   stationary probability distributions for irreducible row-stochastic matrices, and constancy of
   harmonic functions $(I - P)h = 0$.
2. **Discrete Poisson equation on $\ell^2_0(\mu)$**: the zero-mean subspace
   `Papers.«arxiv-1401.8087».meanZeroSubmodule`, bijectivity of $I - P$ on $\ell^2_0(\mu)$ for
   every irreducible Markov chain (including periodic chains), and the unique zero-mean Poisson
   solution `Papers.«arxiv-1401.8087».finitePoissonSol`.
3. **Asymptotic variance and inner-product identity**:
   `Papers.«arxiv-1401.8087».finiteAsymptoticVariance` defined as the stationary one-step
   conditional variance of the Poisson solution, together with its second-moment and
   $\ell^2(\mu)$ inner-product representations
   $\sigma_{f, P}^2 = 2\langle \bar{f}, g \rangle_\mu - \langle \bar{f}, \bar{f} \rangle_\mu$.
4. **Finite-state Markov chain Central Limit Theorem**: canonical bridge
   `Papers.«arxiv-1401.8087».stochasticToKernel` to Markov kernels, $L^1$ Cesàro Law of Large
   Numbers via orthogonal Poisson martingale increments (requiring no aperiodicity), and
   convergence in distribution (`MeasureTheory.TendstoInDistribution`) of normalized Birkhoff sums
   $n^{-1/2} \sum_{i=1}^n [f(X_i) - \mu(f)]$ under `TauCeti.Probability.markovChainLaw` from any
   initial probability measure $\mu_0$ to $\mathcal{N}(0, \sigma_{f, P}^2)$.
5. **Vorticity reduces asymptotic variance**: for any irreducible reversible Markov chain $K$ with
   invariant probability distribution $\mu$ and any non-zero vorticity matrix $\Gamma$
   (`Papers.«arxiv-1401.8087».IsFiniteVorticityMatrix`) such that
   $P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ is an irreducible transition matrix,
   $\sigma_{f, P}^2 \le \sigma_{f, K}^2$ for all $f : S \to \mathbb{R}$ and
   $\sigma_{f, P}^2 < \sigma_{f, K}^2$ for some $f : S \to \mathbb{R}$, complemented by an explicit
   three-state benchmark on `Fin 3` with $\sigma_{f, P}^2 = 22 / 39 < 2 / 3 = \sigma_{f, K}^2$.

## Main declarations

* `Papers.«arxiv-1401.8087».IsFiniteVorticityMatrix`,
  `Papers.«arxiv-1401.8087».eq_zero_of_isFiniteVorticityMatrix_of_card_le_two`.
* `Papers.«arxiv-1401.8087».pos_of_isStationaryMeasure_of_isIrreducible`,
  `Papers.«arxiv-1401.8087».eq_const_of_mulVec_eq_self_of_isIrreducible`,
  `Papers.«arxiv-1401.8087».eq_of_isStationaryMeasure_of_isIrreducible`.
* `Papers.«arxiv-1401.8087».meanZeroSubmodule`, `Papers.«arxiv-1401.8087».finitePoissonSol`,
  `Papers.«arxiv-1401.8087».existsUnique_finitePoissonSol`,
  `Papers.«arxiv-1401.8087».finitePoissonSol_sub_mulVec`,
  `Papers.«arxiv-1401.8087».finiteAsymptoticVariance`,
  `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_eq_two_mul_sub`,
  `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_eq_two_mul_l2Inner_sub`.
* `Papers.«arxiv-1401.8087».stochasticToKernel`,
  `Papers.«arxiv-1401.8087».tendsto_integral_abs_cesaro_markovChainLaw`,
  `Papers.«arxiv-1401.8087».tendstoInDistribution_range_markovChainLaw`,
  `Papers.«arxiv-1401.8087».tendstoInDistribution_Icc_markovChainLaw`.
* `Papers.«arxiv-1401.8087».isStationaryMeasure_add_vorticity`,
  `Papers.«arxiv-1401.8087».vorticity_finiteAsymptoticVariance_sub_eq`,
  `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_add_vorticity_le`,
  `Papers.«arxiv-1401.8087».exists_finiteAsymptoticVariance_add_vorticity_lt`,
  `Papers.«arxiv-1401.8087».vorticity_improves_finiteAsymptoticVariance`.
* `Papers.«arxiv-1401.8087».finThreeUniformDist`,
  `Papers.«arxiv-1401.8087».finThreeUniformMatrix`,
  `Papers.«arxiv-1401.8087».finThreeVorticity`, `Papers.«arxiv-1401.8087».finThreeNonrevMatrix`,
  `Papers.«arxiv-1401.8087».finThreeTestObs`,
  `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_finThree_strict_lt`.

## Source correspondence

* Section 3.1:
  * Finite-state Poisson equation, asymptotic variance $\sigma_{f, P}^2$, and Central Limit Theorem
    for $n^{-1/2} \sum_{i=1}^n [f(X_i) - \mu(f)]$:
    `Papers.«arxiv-1401.8087».finitePoissonSol`,
    `Papers.«arxiv-1401.8087».existsUnique_finitePoissonSol`,
    `Papers.«arxiv-1401.8087».finiteAsymptoticVariance`,
    `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_eq_two_mul_sub`,
    `Papers.«arxiv-1401.8087».tendstoInDistribution_range_markovChainLaw`,
    `Papers.«arxiv-1401.8087».tendstoInDistribution_Icc_markovChainLaw`.
  * Proposition 3.1:
    `Papers.«arxiv-1401.8087».IsFiniteVorticityMatrix`,
    `Papers.«arxiv-1401.8087».isStationaryMeasure_add_vorticity`,
    `Papers.«arxiv-1401.8087».vorticity_finiteAsymptoticVariance_sub_eq`,
    `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_add_vorticity_le`,
    `Papers.«arxiv-1401.8087».exists_finiteAsymptoticVariance_add_vorticity_lt`,
    `Papers.«arxiv-1401.8087».vorticity_improves_finiteAsymptoticVariance`,
    `Papers.«arxiv-1401.8087».finiteAsymptoticVariance_finThree_strict_lt`.
-/

@[expose] public section

namespace Papers.arxiv_1401_8087

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Finite vorticity matrices -/

section VorticityMatrix

variable {S : Type*} [Fintype S]

/-- A real matrix $\Gamma \in \mathbb{R}^{S \times S}$ on a finite state space $S$ is a vorticity
matrix if it is skew-symmetric ($\Gamma_{x, y} = -\Gamma_{y, x}$ for all $x, y \in S$) and has zero
row sums ($\Gamma \mathbf{1} = 0$). -/
def IsFiniteVorticityMatrix (Γ : Matrix S S ℝ) : Prop :=
  (∀ x y : S, Γ x y = -Γ y x) ∧ Γ *ᵥ 1 = 0

lemma isFiniteVorticityMatrix_def (Γ : Matrix S S ℝ) :
    IsFiniteVorticityMatrix Γ = ((∀ x y : S, Γ x y = -Γ y x) ∧ Γ *ᵥ 1 = 0) := rfl

@[simp, grind =]
lemma isFiniteVorticityMatrix_iff {Γ : Matrix S S ℝ} :
    IsFiniteVorticityMatrix Γ ↔ (∀ x y : S, Γ x y = -Γ y x) ∧ Γ *ᵥ 1 = 0 := Iff.rfl

/-- Skew-symmetry $\Gamma_{x, y} = -\Gamma_{y, x}$ of a vorticity matrix. -/
lemma IsFiniteVorticityMatrix.skew_symm {Γ : Matrix S S ℝ} (hΓ : IsFiniteVorticityMatrix Γ)
    (x y : S) : Γ x y = -Γ y x := hΓ.1 x y

/-- Zero-row-sum vector identity $\Gamma \mathbf{1} = 0$ for a vorticity matrix. -/
lemma IsFiniteVorticityMatrix.mulVec_one {Γ : Matrix S S ℝ} (hΓ : IsFiniteVorticityMatrix Γ) :
    Γ *ᵥ 1 = 0 := hΓ.2

/-- Every diagonal entry of a vorticity matrix vanishes. -/
lemma IsFiniteVorticityMatrix.diag_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsFiniteVorticityMatrix Γ)
    (x : S) : Γ x x = 0 := by linarith [hΓ.skew_symm x x]

/-- Every row of a vorticity matrix sums to zero. -/
lemma IsFiniteVorticityMatrix.row_sum_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsFiniteVorticityMatrix Γ)
    (x : S) : ∑ y : S, Γ x y = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hΓ.mulVec_one x

/-- Every column of a vorticity matrix sums to zero. -/
lemma IsFiniteVorticityMatrix.col_sum_eq_zero {Γ : Matrix S S ℝ} (hΓ : IsFiniteVorticityMatrix Γ)
    (y : S) : ∑ x : S, Γ x y = 0 := by
  calc ∑ x : S, Γ x y = ∑ x : S, -Γ y x := sum_congr rfl fun x _ ↦ hΓ.skew_symm x y
    _ = -∑ x : S, Γ y x := sum_neg_distrib _
    _ = 0 := by rw [hΓ.row_sum_eq_zero y, neg_zero]

/-- On any finite state space of cardinality at most $2$, every vorticity matrix vanishes
identically, showing that $|S| \ge 3$ is minimal for non-zero vorticity. -/
theorem eq_zero_of_isFiniteVorticityMatrix_of_card_le_two {Γ : Matrix S S ℝ}
    (hΓ : IsFiniteVorticityMatrix Γ) (hcard : Fintype.card S ≤ 2) : Γ = 0 := by
  classical
  ext x y; by_cases hxy : x = y
  · subst hxy; exact hΓ.diag_eq_zero x
  · have huniv : ({x, y} : Finset S) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ, card_pair hxy])
    have hrow := hΓ.row_sum_eq_zero x
    rw [← huniv, sum_pair hxy, hΓ.diag_eq_zero x, zero_add] at hrow; exact hrow

end VorticityMatrix

/-! ### 2. Positivity, uniqueness, and harmonic constancy for irreducible chains -/

section IrreducibleStationary

variable {S : Type*} [Fintype S]

/-- Every stationary probability distribution $\mu$ of an irreducible row-stochastic matrix $P$ on
a finite state space is strictly positive everywhere. -/
theorem pos_of_isStationaryMeasure_of_isIrreducible {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (y : S) : 0 < μ y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hμ.exists_pos; obtain ⟨m, _, hm⟩ := hirr.hasAccess x₀ y
  rw [← (isStationaryMeasure_iff _ _).mp (hstat.pow m)]
  change 0 < ∑ x : S, μ x * (P ^ m) x y
  exact lt_of_lt_of_le (mul_pos hx₀ hm)
    (single_le_sum (fun x _ ↦ mul_nonneg (hμ.nonneg x) ((hP.pow m).nonneg x y)) (mem_univ x₀))

private lemma pow_mulVec_eq_self [DecidableEq S] {P : Matrix S S ℝ} {h : S → ℝ} (hh : P *ᵥ h = h)
    (m : ℕ) : (P ^ m) *ᵥ h = h :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ, ← Matrix.mulVec_mulVec, hh, ih]) m

/-- Any harmonic function $h : S \to \mathbb{R}$ ($P h = h$) of an irreducible row-stochastic
matrix $P$ on a finite state space is constant. -/
theorem eq_const_of_mulVec_eq_self_of_isIrreducible {P : Matrix S S ℝ} {h : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hh : P *ᵥ h = h) (x y : S) :
    h x = h y := by
  classical
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, _, hx₀⟩ := exists_max_image univ h univ_nonempty
  have heq : ∀ z : S, h z = h x₀ := fun z ↦ by
    obtain ⟨m, _, hm⟩ := hirr.hasAccess x₀ z
    have hPm := hP.pow m
    have hsum : ∑ w : S, (P ^ m) x₀ w * (h x₀ - h w) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hPm.row_sum x₀, one_mul]
      simpa [Matrix.mulVec, dotProduct] using
        sub_eq_zero.mpr (congrFun (pow_mulVec_eq_self hh m) x₀).symm
    have hnn : ∀ w ∈ (univ : Finset S), 0 ≤ (P ^ m) x₀ w * (h x₀ - h w) := fun w _ ↦
      mul_nonneg (hPm.nonneg x₀ w) (sub_nonneg.mpr (hx₀ w (mem_univ w)))
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp hsum z (mem_univ z)) with hc | _
    · exact absurd hc hm.ne'
    · linarith
  rw [heq x, heq y]

/-- Uniqueness of the stationary probability distribution for an irreducible row-stochastic matrix
on a finite state space. -/
theorem eq_of_isStationaryMeasure_of_isIrreducible {P : Matrix S S ℝ} {μ₁ μ₂ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ₁ : IsProbDist μ₁)
    (hstat₁ : IsStationaryMeasure P μ₁) (hμ₂ : IsProbDist μ₂)
    (hstat₂ : IsStationaryMeasure P μ₂) : μ₁ = μ₂ := by
  classical
  have hpos₁ := pos_of_isStationaryMeasure_of_isIrreducible hP hirr hμ₁ hstat₁
  set Phat : Matrix S S ℝ := fun x y ↦ μ₁ y * P y x / μ₁ x
  have hPhat : IsStochasticMatrix Phat := isStochasticMatrix_iff _ |>.mpr
    ⟨fun x y ↦ div_nonneg (mul_nonneg (hpos₁ y).le (hP.nonneg y x)) (hpos₁ x).le, fun x ↦ by
      simp_rw [Phat, ← sum_div]
      have h1 : ∑ y : S, μ₁ y * P y x = μ₁ x :=
        congrFun ((isStationaryMeasure_iff P μ₁).mp hstat₁) x
      rw [h1, div_self (hpos₁ x).ne']⟩
  have hPhat_pow : ∀ m : ℕ, ∀ x y : S, (Phat ^ m) x y = μ₁ y * (P ^ m) y x / μ₁ x := fun m ↦ by
    induction m with
    | zero =>
      intro x y; by_cases hxy : x = y
      · subst hxy; simp [(hpos₁ x).ne']
      · simp [hxy, Ne.symm hxy]
    | succ m ih =>
      intro x y; rw [pow_succ, pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      have hterm : ∀ z : S, (Phat ^ m) x z * Phat z y = (μ₁ y * (P y z * (P ^ m) z x)) / μ₁ x :=
        fun z ↦ by rw [ih x z]; dsimp only [Phat]; have hz := (hpos₁ z).ne'; field_simp [hz]
      simp_rw [hterm, ← sum_div, ← mul_sum]
  have hPhat_irr : Phat.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hPhat.nonneg]
    intro x y; obtain ⟨m, hm1, hm⟩ := hirr.hasAccess y x
    exact ⟨m, hm1, by rw [hPhat_pow m x y]; exact div_pos (mul_pos (hpos₁ y) hm) (hpos₁ x)⟩
  set r : S → ℝ := fun x ↦ μ₂ x / μ₁ x
  have hr_harm : Phat *ᵥ r = r := funext fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, r]
    have hterm : ∀ y : S, Phat x y * (μ₂ y / μ₁ y) = (μ₂ y * P y x) / μ₁ x := fun y ↦ by
      dsimp only [Phat]; have hy := (hpos₁ y).ne'; field_simp [hy]
    have h2 : ∑ y : S, μ₂ y * P y x = μ₂ x := congrFun ((isStationaryMeasure_iff P μ₂).mp hstat₂) x
    simp_rw [hterm, ← sum_div, h2]
  obtain ⟨x₀⟩ := hμ₁.nonempty
  have hconst : ∀ x : S, μ₂ x = r x₀ * μ₁ x := fun x ↦
    (div_eq_iff (hpos₁ x).ne').mp
      (eq_const_of_mulVec_eq_self_of_isIrreducible hPhat hPhat_irr hr_harm x x₀)
  have hr1 : r x₀ = 1 := by
    have hsum : ∑ x : S, μ₂ x = r x₀ * ∑ x : S, μ₁ x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ hconst x
    rw [hμ₂.sum_eq_one, hμ₁.sum_eq_one, mul_one] at hsum; exact hsum.symm
  ext x; rw [hconst x, hr1, one_mul]

end IrreducibleStationary

/-! ### 3. Discrete Poisson equation on $\ell^2_0(\mu)$ and asymptotic variance -/

section PoissonAndAsymptoticVariance

variable {S : Type*} [Fintype S]

/-- The subspace $\ell^2_0(\mu) = \{h : S \to \mathbb{R} \mid \sum_{x \in S} \mu(x)\,h(x) = 0\}$
of real observables with zero $\mu$-expectation on a finite state space $S$. -/
def meanZeroSubmodule (μ : S → ℝ) : Submodule ℝ (S → ℝ) where
  carrier := {h : S → ℝ | ∑ x : S, μ x * h x = 0}
  add_mem' {a b} ha hb := by
    change ∑ x : S, μ x * (a x + b x) = 0
    have ha' : ∑ x : S, μ x * a x = 0 := ha; have hb' : ∑ x : S, μ x * b x = 0 := hb
    simp_rw [mul_add, sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ∑ x : S, μ x * (c * a x) = 0; have ha' : ∑ x : S, μ x * a x = 0 := ha
    rw [show (∑ x : S, μ x * (c * a x)) = c * ∑ x : S, μ x * a x by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, ha', mul_zero]

lemma meanZeroSubmodule_def (μ : S → ℝ) :
    (meanZeroSubmodule μ : Set (S → ℝ)) = {h : S → ℝ | ∑ x : S, μ x * h x = 0} := rfl

@[simp, grind =]
lemma mem_meanZeroSubmodule_iff {μ h : S → ℝ} :
    h ∈ meanZeroSubmodule μ ↔ ∑ x : S, μ x * h x = 0 := Iff.rfl

/-- Centering any observable $f : S \to \mathbb{R}$ by its expectation under a probability
distribution $\mu$ produces an element of `meanZeroSubmodule μ`. -/
lemma sub_expectation_mem_meanZeroSubmodule {μ : S → ℝ} (hμ : IsProbDist μ) (f : S → ℝ) :
    (fun x ↦ f x - ∑ y : S, μ y * f y) ∈ meanZeroSubmodule μ := by
  rw [mem_meanZeroSubmodule_iff]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul, sub_self]

/-- Stationarity of $\mu$ for $P$ preserves $\mu$-expectations under `P *ᵥ g`. -/
theorem sum_mul_mulVec_eq_of_isStationaryMeasure {P : Matrix S S ℝ} {μ : S → ℝ}
    (hstat : IsStationaryMeasure P μ) (g : S → ℝ) :
    ∑ x : S, μ x * (P *ᵥ g) x = ∑ y : S, μ y * g y := by
  simp only [Matrix.mulVec, dotProduct, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  calc ∑ x : S, μ x * (P x y * g y) = (∑ x : S, μ x * P x y) * g y := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm
    _ = μ y * g y := by
        simpa [Matrix.vecMul, dotProduct] using
          congrArg (· * g y) (congrFun ((isStationaryMeasure_iff P μ).mp hstat) y)

/-- For any stationary measure $\mu$ of $P$ and any $g : S \to \mathbb{R}$, the coboundary
$x \mapsto g(x) - (P g)(x)$ lies in `meanZeroSubmodule μ`. -/
lemma sub_mulVec_mem_meanZeroSubmodule {P : Matrix S S ℝ} {μ : S → ℝ}
    (hstat : IsStationaryMeasure P μ) (g : S → ℝ) :
    (fun x ↦ g x - (P *ᵥ g) x) ∈ meanZeroSubmodule μ := by
  rw [mem_meanZeroSubmodule_iff]
  simp_rw [mul_sub, sum_sub_distrib, sum_mul_mulVec_eq_of_isStationaryMeasure hstat g, sub_self]

/-- Canonical solution $g : S \to \mathbb{R}$ to the discrete Poisson equation
$g(x) - (P g)(x) = f(x) - \sum_{y \in S} \mu(y)\,f(y)$ with $\sum_{x \in S} \mu(x)\,g(x) = 0$,
defaulting to $0$ outside the domain of solvability. -/
noncomputable def finitePoissonSol (P : Matrix S S ℝ) (μ f : S → ℝ) : S → ℝ := by
  classical
  exact if h : ∃ g : S → ℝ, (∑ x : S, μ x * g x = 0) ∧
      ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y
    then Classical.choose h else 0

lemma finitePoissonSol_def (P : Matrix S S ℝ) (μ f : S → ℝ) :
    finitePoissonSol P μ f =
      @dite _ (∃ g : S → ℝ, (∑ x : S, μ x * g x = 0) ∧
        ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- For every irreducible row-stochastic matrix $P$ on a finite state space with stationary
probability distribution $\mu$ and every observable $f : S \to \mathbb{R}$, there exists a unique
zero-mean solution $g : S \to \mathbb{R}$ to the discrete Poisson equation
$(I - P) g = f - \mu(f)\mathbf{1}$. -/
theorem existsUnique_finitePoissonSol {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    ∃! g : S → ℝ, (∑ x : S, μ x * g x = 0) ∧
      ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y := by
  let L : Module.End ℝ (meanZeroSubmodule μ) :=
    { toFun := fun u ↦ ⟨fun x ↦ u.1 x - (P *ᵥ u.1) x, sub_mulVec_mem_meanZeroSubmodule hstat u.1⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun x ↦ by
        simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ Subtype.ext <| funext fun x ↦ by
        simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨h, hh_mean⟩ hh_ker
    have hh_harm : P *ᵥ h = h := funext fun x ↦ by
      have hx := congrFun (congrArg Subtype.val hh_ker) x
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Pi.zero_apply] at hx
      linarith
    obtain ⟨x₀⟩ := hμ.nonempty
    have hconst : ∀ x : S, h x = h x₀ := fun x ↦
      eq_const_of_mulVec_eq_self_of_isIrreducible hP hirr hh_harm x x₀
    have hx₀0 : h x₀ = 0 := by
      have h0 := mem_meanZeroSubmodule_iff.mp hh_mean
      simp_rw [hconst, ← sum_mul, hμ.sum_eq_one, one_mul] at h0; exact h0
    exact Subtype.ext (funext fun x ↦ (hconst x).trans hx₀0)
  obtain ⟨⟨g, hg_mean⟩, hg_eq⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ⟨fun x ↦ f x - ∑ y : S, μ y * f y, sub_expectation_mem_meanZeroSubmodule hμ f⟩
  refine ⟨g, ⟨mem_meanZeroSubmodule_iff.mp hg_mean, fun x ↦
    congrFun (congrArg Subtype.val hg_eq) x⟩, fun g' ⟨hg'_mean, hg'_eq⟩ ↦ ?_⟩
  have heq : L ⟨g', mem_meanZeroSubmodule_iff.mpr hg'_mean⟩ = L ⟨g, hg_mean⟩ :=
    Subtype.ext <| funext fun x ↦ (hg'_eq x).trans (congrFun (congrArg Subtype.val hg_eq) x).symm
  exact congrArg Subtype.val (hinj heq)

/-- The Poisson solution `finitePoissonSol P μ f` has zero $\mu$-expectation. -/
theorem sum_mul_finitePoissonSol_eq_zero {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    ∑ x : S, μ x * finitePoissonSol P μ f x = 0 := by
  obtain ⟨g, hg, _⟩ := existsUnique_finitePoissonSol hP hirr hμ hstat f
  have hex : ∃ g : S → ℝ, (∑ x : S, μ x * g x = 0) ∧
      ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y := ⟨g, hg⟩
  rw [finitePoissonSol_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1

/-- Membership of `finitePoissonSol P μ f` in `meanZeroSubmodule μ`. -/
lemma finitePoissonSol_mem_meanZeroSubmodule {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    finitePoissonSol P μ f ∈ meanZeroSubmodule μ :=
  mem_meanZeroSubmodule_iff.mpr (sum_mul_finitePoissonSol_eq_zero hP hirr hμ hstat f)

/-- Pointwise discrete Poisson equation satisfied by `finitePoissonSol P μ f`. -/
theorem finitePoissonSol_sub_mulVec {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) (x : S) :
    finitePoissonSol P μ f x - (P *ᵥ finitePoissonSol P μ f) x = f x - ∑ y : S, μ y * f y := by
  obtain ⟨g, hg, _⟩ := existsUnique_finitePoissonSol hP hirr hμ hstat f
  have hex : ∃ g : S → ℝ, (∑ x : S, μ x * g x = 0) ∧
      ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y := ⟨g, hg⟩
  rw [finitePoissonSol_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2 x

/-- Uniqueness characterization of `finitePoissonSol P μ f`. -/
theorem eq_finitePoissonSol_of_sub_mulVec {P : Matrix S S ℝ} {μ f g : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (hmean : ∑ x : S, μ x * g x = 0)
    (hpoiss : ∀ x : S, g x - (P *ᵥ g) x = f x - ∑ y : S, μ y * f y) :
    g = finitePoissonSol P μ f := by
  obtain ⟨_, _, huniq⟩ := existsUnique_finitePoissonSol hP hirr hμ hstat f
  exact (huniq g ⟨hmean, hpoiss⟩).trans
    (huniq (finitePoissonSol P μ f)
      ⟨sum_mul_finitePoissonSol_eq_zero hP hirr hμ hstat f,
        finitePoissonSol_sub_mulVec hP hirr hμ hstat f⟩).symm

/-- The Poisson solution of any constant observable vanishes identically. -/
theorem finitePoissonSol_const {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (c : ℝ) :
    finitePoissonSol P μ (fun _ ↦ c) = 0 :=
  (eq_finitePoissonSol_of_sub_mulVec hP hirr hμ hstat (by simp) fun _ ↦ by
    simp [← sum_mul, hμ.sum_eq_one]).symm

/-- Left-inverse property on `meanZeroSubmodule μ`: if $\sum_x \mu(x)\,g(x) = 0$, then the Poisson
solution for $x \mapsto g(x) - (P g)(x)$ recovers $g$. -/
theorem finitePoissonSol_sub_mulVec_self {P : Matrix S S ℝ} {μ g : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (hg : g ∈ meanZeroSubmodule μ) :
    finitePoissonSol P μ (fun x ↦ g x - (P *ᵥ g) x) = g :=
  (eq_finitePoissonSol_of_sub_mulVec hP hirr hμ hstat (mem_meanZeroSubmodule_iff.mp hg) fun _ ↦ by
    rw [mem_meanZeroSubmodule_iff.mp (sub_mulVec_mem_meanZeroSubmodule hstat g), sub_zero]).symm

/-- Asymptotic variance $\sigma_{f, P}^2$ of an observable $f : S \to \mathbb{R}$ for a
finite-state Markov chain with transition matrix $P$ and invariant distribution $\mu$, given by
the stationary one-step conditional variance of `finitePoissonSol P μ f`. -/
noncomputable def finiteAsymptoticVariance (P : Matrix S S ℝ) (μ f : S → ℝ) : ℝ :=
  ∑ x : S, μ x * ∑ y : S, P x y *
    (finitePoissonSol P μ f y - (P *ᵥ finitePoissonSol P μ f) x) ^ 2

lemma finiteAsymptoticVariance_def (P : Matrix S S ℝ) (μ f : S → ℝ) :
    finiteAsymptoticVariance P μ f =
      ∑ x : S, μ x * ∑ y : S, P x y *
        (finitePoissonSol P μ f y - (P *ᵥ finitePoissonSol P μ f) x) ^ 2 := rfl

lemma finiteAsymptoticVariance_apply (P : Matrix S S ℝ) (μ f : S → ℝ) :
    finiteAsymptoticVariance P μ f =
      ∑ x : S, μ x * ∑ y : S, P x y *
        (finitePoissonSol P μ f y - (P *ᵥ finitePoissonSol P μ f) x) ^ 2 := rfl

/-- Nonnegativity of `finiteAsymptoticVariance P μ f` for any row-stochastic matrix $P$ and
probability distribution $\mu$. -/
theorem finiteAsymptoticVariance_nonneg {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hμ : IsProbDist μ) (f : S → ℝ) :
    0 ≤ finiteAsymptoticVariance P μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) <|
    sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (sq_nonneg _)

private lemma sum_mul_sq_sub_mulVec_eq {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (g : S → ℝ) (x : S) :
    ∑ y : S, P x y * (g y - (P *ᵥ g) x) ^ 2 = (P *ᵥ fun y ↦ g y ^ 2) x - (P *ᵥ g) x ^ 2 := by
  have hexp : ∀ y : S, P x y * (g y - (P *ᵥ g) x) ^ 2 =
      P x y * g y ^ 2 - 2 * (P *ᵥ g) x * (P x y * g y) + P x y * (P *ᵥ g) x ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hP.row_sum x, one_mul]
  change (P *ᵥ fun y ↦ g y ^ 2) x - 2 * (P *ᵥ g) x * (P *ᵥ g) x + (P *ᵥ g) x ^ 2 = _; ring

/-- Second-moment representation of `finiteAsymptoticVariance`:
$\sigma_{f, P}^2 = \sum_x \mu(x)\,g(x)^2 - \sum_x \mu(x)\,((P g)(x))^2$ for
$g = \mathrm{finitePoissonSol}(P, \mu, f)$. -/
theorem finiteAsymptoticVariance_eq_sum_sq_sub {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    finiteAsymptoticVariance P μ f =
      (∑ x : S, μ x * finitePoissonSol P μ f x ^ 2) -
        ∑ x : S, μ x * (P *ᵥ finitePoissonSol P μ f) x ^ 2 := by
  set g := finitePoissonSol P μ f
  have h1 : finiteAsymptoticVariance P μ f =
      ∑ x : S, (μ x * (P *ᵥ fun y ↦ g y ^ 2) x - μ x * (P *ᵥ g) x ^ 2) := by
    rw [finiteAsymptoticVariance_def]
    exact sum_congr rfl fun x _ ↦ by rw [sum_mul_sq_sub_mulVec_eq hP g x, mul_sub]
  rw [h1, sum_sub_distrib, sum_mul_mulVec_eq_of_isStationaryMeasure hstat (fun y ↦ g y ^ 2)]

/-- Fundamental centered-observable identity for `finiteAsymptoticVariance`: for
$\bar{f}(x) = f(x) - \sum_y \mu(y)\,f(y)$ and $g = \mathrm{finitePoissonSol}(P, \mu, f)$,
$\sigma_{f, P}^2 = 2 \sum_x \mu(x)\,\bar{f}(x)\,g(x) - \sum_x \mu(x)\,\bar{f}(x)^2$. -/
theorem finiteAsymptoticVariance_eq_two_mul_sub {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    finiteAsymptoticVariance P μ f =
      2 * (∑ x : S, μ x * (f x - ∑ y : S, μ y * f y) * finitePoissonSol P μ f x) -
        ∑ x : S, μ x * (f x - ∑ y : S, μ y * f y) ^ 2 := by
  set g := finitePoissonSol P μ f; set fbar : S → ℝ := fun x ↦ f x - ∑ y : S, μ y * f y
  rw [finiteAsymptoticVariance_eq_sum_sq_sub hP hstat f, ← sum_sub_distrib, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show (P *ᵥ g) x = g x - fbar x by linarith [finitePoissonSol_sub_mulVec hP hirr hμ hstat f x]]
  ring

/-- Weighted $\ell^2(\mu)$ inner-product form of `finiteAsymptoticVariance`:
$\sigma_{f, P}^2 = 2\langle \bar{f}, g \rangle_\mu - \langle \bar{f}, \bar{f} \rangle_\mu$. -/
theorem finiteAsymptoticVariance_eq_two_mul_l2Inner_sub {P : Matrix S S ℝ}
    {μ : S → ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (f : S → ℝ) :
    finiteAsymptoticVariance P μ f =
      2 * l2Inner μ (fun x ↦ f x - ∑ y : S, μ y * f y) (finitePoissonSol P μ f) -
        l2Inner μ (fun x ↦ f x - ∑ y : S, μ y * f y) (fun x ↦ f x - ∑ y : S, μ y * f y) := by
  rw [finiteAsymptoticVariance_eq_two_mul_sub hP hirr hμ hstat f, l2Inner_def, l2Inner_def]
  congr 1
  · congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  · exact sum_congr rfl fun _ _ ↦ by ring

end PoissonAndAsymptoticVariance

/-! ### 4. Finite Markov chain Central Limit Theorem (without aperiodicity) -/

section FiniteMarkovCLT

section SupBounds

variable {S : Type*} [Fintype S]

private def l1SupBound (ψ : S → ℝ) : ℝ := ∑ x : S, |ψ x|

private lemma l1SupBound_nonneg (ψ : S → ℝ) : 0 ≤ l1SupBound ψ := sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_le_l1SupBound (ψ : S → ℝ) (x : S) : |ψ x| ≤ l1SupBound ψ :=
  single_le_sum (fun y _ ↦ abs_nonneg (ψ y)) (mem_univ x)

private lemma abs_mulVec_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {ψ : S → ℝ} {B : ℝ}
    (hB : ∀ y : S, |ψ y| ≤ B) (x : S) : |(P *ᵥ ψ) x| ≤ B := by
  calc |(P *ᵥ ψ) x| = |∑ y : S, P x y * ψ y| := rfl
    _ ≤ ∑ y : S, |P x y * ψ y| := abs_sum_le_sum_abs _ _
    _ = ∑ y : S, P x y * |ψ y| := sum_congr rfl fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg x y)]
    _ ≤ ∑ y : S, P x y * B := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hB y) (hP.nonneg x y)
    _ = B := by rw [← sum_mul, hP.row_sum x, one_mul]

private lemma sum_range_poisson_telescope {P : Matrix S S ℝ} {μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (hμ : IsProbDist μ)
    (hstat : IsStationaryMeasure P μ) (ψ : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    (∑ k ∈ range n, (ψ (ω k) - ∑ y : S, μ y * ψ y)) -
      ∑ j ∈ range n, (finitePoissonSol P μ ψ (ω (j + 1)) -
        (P *ᵥ finitePoissonSol P μ ψ) (ω j)) =
      finitePoissonSol P μ ψ (ω 0) - finitePoissonSol P μ ψ (ω n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [finitePoissonSol_sub_mulVec hP hirr hμ hstat ψ (ω n)]

end SupBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Conversion of a real square row-stochastic matrix $P$ into an element of
`Matrix.rowStochastic ℝ≥0 S`. -/
def stochasticToRowStochasticNNReal {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ (⟨P x y, hP.nonneg x y⟩ : ℝ≥0),
    (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun x ↦ by
      apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one]; exact hP.row_sum x⟩⟩

/-- Canonical Markov transition kernel on a finite measurable space associated to a real
row-stochastic matrix $P$. -/
noncomputable def stochasticToKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : Kernel S S :=
  Matrix.rowStochastic.toKernel (stochasticToRowStochasticNNReal hP)

/-- For every real row-stochastic matrix $P$, `stochasticToKernel hP` is a Markov kernel. -/
instance instIsMarkovKernelStochasticToKernel [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    IsMarkovKernel (stochasticToKernel hP) :=
  inferInstanceAs
    (IsMarkovKernel (Matrix.rowStochastic.toKernel (stochasticToRowStochasticNNReal hP)))

@[simp, grind =]
lemma stochasticToKernel_apply_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x y : S) :
    stochasticToKernel hP x {y} = ENNReal.ofReal (P x y) := by
  rw [stochasticToKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  exact (ENNReal.ofReal_eq_coe_nnreal (hP.nonneg x y)).symm

/-- Bochner integration of any observable $\psi : S \to \mathbb{R}$ against
`stochasticToKernel hP x` coincides with matrix-vector multiplication `(P *ᵥ ψ) x`. -/
theorem integral_stochasticToKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (ψ : S → ℝ) (x : S) :
    ∫ y, ψ y ∂(stochasticToKernel hP x) = (P *ᵥ ψ) x := by
  rw [integral_fintype (f := ψ) .of_finite]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, stochasticToKernel_apply_singleton, ENNReal.toReal_ofReal (hP.nonneg x y),
    smul_eq_mul]

private lemma integrable_eval_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (ψ : S → ℝ) (k : ℕ) :
    Integrable (fun ω : ℕ → S ↦ ψ (ω k)) (markovChainLaw μ₀ (stochasticToKernel hP)) :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := ψ)).comp (measurable_pi_apply k)).aestronglyMeasurable
    (l1SupBound ψ) (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_le_l1SupBound ψ (ω k))

private lemma condExp_eval_succ_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (ψ : S → ℝ) (j : ℕ) :
    (markovChainLaw μ₀ (stochasticToKernel hP))[fun ω ↦ ψ (ω (j + 1)) | Filtration.piLE j]
      =ᵐ[markovChainLaw μ₀ (stochasticToKernel hP)] fun ω ↦ (P *ᵥ ψ) (ω j) := by
  have hint : Integrable (fun y : ℕ → S ↦ ψ (y 1))
      (markovChainLaw (((stochasticToKernel hP) ^ j : Kernel S S) ∘ₘ μ₀)
        (stochasticToKernel hP)) :=
    Integrable.of_bound ((Measurable.of_discrete (f := ψ)).comp
      (measurable_pi_apply 1)).aestronglyMeasurable (l1SupBound ψ)
      (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using abs_le_l1SupBound ψ (y 1))
  have hce := Measure.condExp_shift_iterate_markovChainLaw μ₀ (stochasticToKernel hP) j hint
  rw [show (fun x : ℕ → S ↦ ψ (((shift S)^[j] x) 1)) = fun ω ↦ ψ (ω (j + 1)) by
    ext ω; rw [shift_iterate_apply, Nat.add_comm]] at hce
  refine hce.trans (.of_forall fun ω ↦ ?_); dsimp only
  have hmap := Measure.markovChainLaw_map_eval (Measure.dirac (ω j)) (stochasticToKernel hP) 1
  rw [pow_one, Measure.dirac_bind (stochasticToKernel hP).measurable] at hmap
  rw [← integral_stochasticToKernel hP ψ (ω j), ← hmap,
    integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.of_discrete (f := ψ)).aestronglyMeasurable]

private lemma isMartingaleDiffArray_poissonIncrement [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (u : S → ℝ) (scale : ℕ → ℝ) :
    IsMartingaleDiffArray
      (fun n j (ω : ℕ → S) ↦ scale n * (u (ω (j + 1)) - (P *ᵥ u) (ω j)))
      (fun _ ↦ Filtration.piLE) id (fun _ ↦ markovChainLaw μ₀ (stochasticToKernel hP)) := by
  set Q := markovChainLaw μ₀ (stochasticToKernel hP); set h := P *ᵥ u; set B := l1SupBound u
  rw [isMartingaleDiffArray_iff]; intro n j _
  have hsm1 : StronglyMeasurable[Filtration.piLE (j + 1)] (fun ω : ℕ → S ↦ u (ω (j + 1))) :=
    (Measurable.of_discrete (f := u)).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE (j + 1))
  have hsm0 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → S ↦ h (ω j)) :=
    (Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
  have hsm : StronglyMeasurable[Filtration.piLE (j + 1)]
      (fun ω : ℕ → S ↦ scale n * (u (ω (j + 1)) - h (ω j))) :=
    stronglyMeasurable_const.mul (hsm1.sub (hsm0.mono (Filtration.piLE.mono (Nat.le_succ j))))
  have hbdd : ∀ ω : ℕ → S, |u (ω (j + 1)) - h (ω j)| ≤ 2 * B := fun ω ↦
    (abs_sub _ _).trans (by
      linarith [abs_le_l1SupBound u (ω (j + 1)), abs_mulVec_le hP (abs_le_l1SupBound u) (ω j)])
  have hmem : MemLp (fun ω : ℕ → S ↦ scale n * (u (ω (j + 1)) - h (ω j))) 2 Q :=
    MemLp.of_bound (hsm.mono (Filtration.le _ (j + 1))).aestronglyMeasurable
      (|scale n| * (2 * B)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd ω) (abs_nonneg _))
  have hint_h := integrable_eval_markovChainLaw hP μ₀ h j
  have hce_h : Q[fun ω ↦ h (ω j) | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) :=
    .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ j) hsm0 hint_h) ω
  have hce0 : Q[fun ω ↦ scale n * (u (ω (j + 1)) - h (ω j)) | Filtration.piLE j] =ᵐ[Q] 0 := by
    have hsmul : Q[fun ω ↦ scale n * (u (ω (j + 1)) - h (ω j)) | Filtration.piLE j] =ᵐ[Q]
        scale n • Q[fun ω ↦ u (ω (j + 1)) - h (ω j) | Filtration.piLE j] :=
      condExp_smul (scale n) (fun ω : ℕ → S ↦ u (ω (j + 1)) - h (ω j)) (Filtration.piLE j)
    filter_upwards [hsmul,
        condExp_sub (integrable_eval_markovChainLaw hP μ₀ u (j + 1)) hint_h (Filtration.piLE j),
        condExp_eval_succ_markovChainLaw hP μ₀ u j, hce_h] with ω hsmul' hsub hu1 hh1
    change Q[fun ω ↦ u (ω (j + 1)) - h (ω j) | Filtration.piLE j] ω =
      Q[fun ω ↦ u (ω (j + 1)) | Filtration.piLE j] ω -
        Q[fun ω ↦ h (ω j) | Filtration.piLE j] ω at hsub
    have hu1' : Q[fun ω ↦ u (ω (j + 1)) | Filtration.piLE j] ω = h (ω j) := hu1
    rw [hsmul', Pi.smul_apply, smul_eq_mul, hsub, hu1', hh1, sub_self, mul_zero]; rfl
  exact ⟨hsm, hmem, hmem.integrable one_le_two, hce0⟩

private lemma condExp_sq_poissonIncrement [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (u : S → ℝ) (j : ℕ) :
    (markovChainLaw μ₀ (stochasticToKernel hP))[fun ω ↦ (u (ω (j + 1)) - (P *ᵥ u) (ω j)) ^ 2 |
        Filtration.piLE j] =ᵐ[markovChainLaw μ₀ (stochasticToKernel hP)]
    fun ω ↦ ∑ y : S, P (ω j) y * (u y - (P *ᵥ u) (ω j)) ^ 2 := by
  set Q := markovChainLaw μ₀ (stochasticToKernel hP); set h := P *ᵥ u; set B := l1SupBound u
  have hh_bdd : ∀ x : S, |h x| ≤ B := abs_mulVec_le hP (abs_le_l1SupBound u)
  have hsm0 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → S ↦ h (ω j)) :=
    (Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
  have hint_u := integrable_eval_markovChainLaw hP μ₀ u (j + 1)
  have hint_usq := integrable_eval_markovChainLaw hP μ₀ (fun y ↦ u y ^ 2) (j + 1)
  have hint_hsq := integrable_eval_markovChainLaw hP μ₀ (fun x ↦ h x ^ 2) j
  have hint_cross : Integrable (fun ω : ℕ → S ↦ (2 * h (ω j)) * u (ω (j + 1))) Q :=
    Integrable.of_bound (((Measurable.of_discrete (f := fun x ↦ 2 * h x)).comp
      (measurable_pi_apply j)).mul ((Measurable.of_discrete (f := u)).comp
        (measurable_pi_apply (j + 1)))).aestronglyMeasurable (2 * B * B)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hh_bdd _) zero_le_two)
          (abs_le_l1SupBound u _) (abs_nonneg _) (mul_nonneg zero_le_two (l1SupBound_nonneg u)))
  have hce_cross : Q[fun ω ↦ (2 * h (ω j)) * u (ω (j + 1)) | Filtration.piLE j] =ᵐ[Q]
      fun ω ↦ (2 * h (ω j)) * h (ω j) := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (Filtration.le _ j)
      (hsm0.const_mul 2) hint_u (2 * B) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (hh_bdd _) zero_le_two)
    simp only [ContinuousLinearMap.mul_apply'] at hpull
    filter_upwards [hpull, condExp_eval_succ_markovChainLaw hP μ₀ u j] with ω h1 h2; rw [h1, h2]
  have hce_hsq : Q[fun ω ↦ h (ω j) ^ 2 | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) ^ 2 :=
    .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ j)
      (hsm0.pow 2) hint_hsq) ω
  rw [show (fun ω : ℕ → S ↦ (u (ω (j + 1)) - h (ω j)) ^ 2) =
      ((fun ω ↦ u (ω (j + 1)) ^ 2) - fun ω ↦ (2 * h (ω j)) * u (ω (j + 1))) +
        fun ω ↦ h (ω j) ^ 2 by ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring]
  filter_upwards [condExp_add (hint_usq.sub hint_cross) hint_hsq (Filtration.piLE j),
    condExp_sub hint_usq hint_cross (Filtration.piLE j),
    condExp_eval_succ_markovChainLaw hP μ₀ (fun y ↦ u y ^ 2) j, hce_cross, hce_hsq]
    with ω hadd hsub h1 h2 h3
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, h1, h2, h3, sum_mul_sq_sub_mulVec_eq hP u (ω j)]; dsimp only [h]; ring

/-- Unconditional $L^1$ Cesàro Law of Large Numbers for any irreducible finite-state Markov chain
(periodic or aperiodic) from any initial probability measure $\mu_0$:
$\int |(n^{-1} \sum_{k=0}^{n-1} \psi(X_k)) - \mu(\psi)| \, d\mathbb{P}_{\mu_0} \to 0$. -/
theorem tendsto_integral_abs_cesaro_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} {μ : S → ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible)
    (hμ : IsProbDist μ) (hstat : IsStationaryMeasure P μ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (ψ : S → ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * (∑ k ∈ range n, ψ (ω k)) - ∑ x : S, μ x * ψ x|
        ∂markovChainLaw μ₀ (stochasticToKernel hP)) atTop (𝓝 0) := by
  set Q := markovChainLaw μ₀ (stochasticToKernel hP)
  set ψ₀ : S → ℝ := fun x ↦ ψ x - ∑ y : S, μ y * ψ y
  set u := finitePoissonSol P μ ψ; set B := l1SupBound u
  set ξ₁ : ℕ → ℕ → (ℕ → S) → ℝ := fun _ j ω ↦ u (ω (j + 1)) - (P *ᵥ u) (ω j)
  have hmda₁ : IsMartingaleDiffArray ξ₁ (fun _ ↦ Filtration.piLE) id (fun _ ↦ Q) := by
    simpa only [one_mul] using isMartingaleDiffArray_poissonIncrement hP μ₀ u (fun _ ↦ 1)
  have hξ₁_sq_le : ∀ j : ℕ, ∀ ω : ℕ → S, ξ₁ 0 j ω ^ 2 ≤ 4 * B ^ 2 := fun j ω ↦ by
    have habs : |ξ₁ 0 j ω| ≤ 2 * B := (abs_sub _ _).trans (by
      linarith [abs_le_l1SupBound u (ω (j + 1)), abs_mulVec_le hP (abs_le_l1SupBound u) (ω j)])
    exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring))
  set K : ℝ := 16 * B ^ 2
  have hL2 : ∀ n : ℕ, 0 < n →
      ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ range n, ψ₀ (ω k)) ^ 2 ∂Q ≤ K / (n : ℝ) := fun n hn ↦ by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmart_sq : ∫ ω, (∑ j ∈ range n, ξ₁ n j ω) ^ 2 ∂Q ≤ (n : ℝ) * (4 * B ^ 2) := by
      have hid := hmda₁.integral_sum_sq_eq n
      simp only [id_eq, rowPredictableQuadVar_def] at hid
      rw [hid, integral_finsetSum _ fun _ _ ↦ integrable_condExp]
      calc ∑ j ∈ range n, ∫ ω, (Q[fun ω' ↦ ξ₁ n j ω' ^ 2 | Filtration.piLE j]) ω ∂Q
          = ∑ j ∈ range n, ∫ ω, ξ₁ n j ω ^ 2 ∂Q :=
            sum_congr rfl fun j _ ↦ integral_condExp (Filtration.le Filtration.piLE j)
        _ ≤ ∑ _ ∈ range n, (4 * B ^ 2) := sum_le_sum fun j hj ↦
            (integral_mono (hmda₁.integrable_sq n (mem_range.mp hj)) (integrable_const _)
              fun ω ↦ hξ₁_sq_le j ω).trans_eq (by simp [probReal_univ])
        _ = (n : ℝ) * (4 * B ^ 2) := by simp
    have hrem_sq : ∀ ω : ℕ → S, (u (ω 0) - u (ω n)) ^ 2 ≤ 4 * B ^ 2 := fun ω ↦ by
      have habs : |u (ω 0) - u (ω n)| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [abs_le_l1SupBound u (ω 0), abs_le_l1SupBound u (ω n)])
      exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring))
    have hsum_m : Measurable (fun ω : ℕ → S ↦ (∑ k ∈ range n, ψ₀ (ω k)) ^ 2) :=
      (Finset.measurable_sum _ fun k _ ↦
        (Measurable.of_discrete (f := ψ₀)).comp (measurable_pi_apply k)).pow_const 2
    have hsum_int : Integrable (fun ω : ℕ → S ↦ (∑ k ∈ range n, ψ₀ (ω k)) ^ 2) Q :=
      Integrable.of_bound hsum_m.aestronglyMeasurable ((n * l1SupBound ψ₀) ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sum_le_sum_abs _ _).trans
              ((sum_le_sum fun k _ ↦ abs_le_l1SupBound ψ₀ (ω k)).trans_eq (by simp))) 2)
    have hmart_int : Integrable (fun ω : ℕ → S ↦ (∑ j ∈ range n, ξ₁ n j ω) ^ 2) Q := by
      have hsm : StronglyMeasurable (fun ω : ℕ → S ↦ ∑ j ∈ range n, ξ₁ n j ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          hmda₁.stronglyMeasurable_ambient n (mem_range.mp hj)
      exact Integrable.of_bound (hsm.pow 2).aestronglyMeasurable ((n * (2 * B)) ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
          exact (sum_le_sum (g := fun _ ↦ 2 * B) fun j _ ↦ (abs_sub _ _).trans
            (by linarith [abs_le_l1SupBound u (ω (j + 1)),
              abs_mulVec_le hP (abs_le_l1SupBound u) (ω j)])).trans_eq (by simp))
    have hpw : ∀ ω : ℕ → S, (∑ k ∈ range n, ψ₀ (ω k)) ^ 2 ≤
        2 * (∑ j ∈ range n, ξ₁ n j ω) ^ 2 + 8 * B ^ 2 := fun ω ↦ by
      have htel := sum_range_poisson_telescope hP hirr hμ hstat ψ n ω
      have heq : ∑ k ∈ range n, ψ₀ (ω k) = (∑ j ∈ range n, ξ₁ n j ω) + (u (ω 0) - u (ω n)) := by
        dsimp only [ψ₀, u, ξ₁] at htel ⊢; linarith
      linarith [hrem_sq ω, sq_nonneg ((∑ j ∈ range n, ξ₁ n j ω) - (u (ω 0) - u (ω n))),
        show (∑ k ∈ range n, ψ₀ (ω k)) ^ 2 = ((∑ j ∈ range n, ξ₁ n j ω) + (u (ω 0) - u (ω n))) ^ 2
          from congrArg (· ^ 2) heq]
    have hsq_tot : ∫ ω, (∑ k ∈ range n, ψ₀ (ω k)) ^ 2 ∂Q ≤ (n : ℝ) * K := by
      have hint_b := integral_mono hsum_int ((hmart_int.const_mul 2).add (integrable_const _)) hpw
      rw [integral_add' (hmart_int.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hint_b
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [K]; nlinarith [hmart_sq]
    rw [show (fun ω : ℕ → S ↦ ((n : ℝ)⁻¹ * ∑ k ∈ range n, ψ₀ (ω k)) ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (∑ k ∈ range n, ψ₀ (ω k)) ^ 2 by
      ext ω; rw [mul_pow, inv_pow], integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsq_tot (inv_nonneg.mpr (sq_pos_of_pos hnR).le)).trans_eq
      (by field_simp [hnR.ne'])
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (K / δ ^ 2)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hn)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrew (ω : ℕ → S) : (n : ℝ)⁻¹ * (∑ k ∈ range n, ψ (ω k)) - ∑ x : S, μ x * ψ x =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, ψ₀ (ω k) := by
    simp only [ψ₀, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hnR_pos.ne', one_mul]
  simp_rw [hrew]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  set X : (ℕ → S) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ range n, ψ₀ (ω k)
  have hX_meas : Measurable X := measurable_const.mul
    (Finset.measurable_sum _ fun k _ ↦
      (Measurable.of_discrete (f := ψ₀)).comp (measurable_pi_apply k))
  have hX_bdd : ∀ ω : ℕ → S, |X ω| ≤ l1SupBound ψ₀ := fun ω ↦ by
    dsimp only [X]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k _ ↦ abs_le_l1SupBound ψ₀ (ω k)))
      (inv_nonneg.mpr hnR_pos.le)).trans_eq (by simp [hnR_pos.ne'])
  have hX_int : Integrable (fun ω ↦ |X ω|) Q :=
    (Integrable.of_bound hX_meas.aestronglyMeasurable (l1SupBound ψ₀)
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hX_bdd ω)).abs
  have hXsq_int : Integrable (fun ω ↦ X ω ^ 2) Q :=
    Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable (l1SupBound ψ₀ ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd ω) 2)
  have hAMGM (ω : ℕ → S) : |X ω| ≤ δ / 2 + (2 * δ)⁻¹ * X ω ^ 2 := by
    rw [← div_eq_inv_mul, ← sub_nonneg,
      show δ / 2 + X ω ^ 2 / (2 * δ) - |X ω| = (δ - |X ω|) ^ 2 / (2 * δ) by
        rw [← sq_abs (X ω)]; field_simp [hδ.ne']; ring]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hbound := integral_mono hX_int ((integrable_const (δ / 2)).add (hXsq_int.const_mul _)) hAMGM
  rw [integral_add' (integrable_const _) (hXsq_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hbound
  have hKn : K / (n : ℝ) < δ ^ 2 := by
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    rw [div_lt_iff₀ hnR_pos]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN]
  have h2 : (2 * δ)⁻¹ * (K / (n : ℝ)) < δ / 2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]; nlinarith
  linarith [hbound, mul_le_mul_of_nonneg_left (hL2 n hn_pos)
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * δ))]

private lemma tendsto_sqrt_inv_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt * c) atTop (𝓝 0) := by
  have h := ((Real.continuous_sqrt.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const c
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using h

private lemma tendstoInDistribution_of_forall_eventually_dist_lt {Ω₀ Ω' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω'] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X Y : ℕ → Ω₀ → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ Q) P') (hY : ∀ n, AEMeasurable (Y n) Q)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ ω, dist (Y n ω) (X n ω) < δ) :
    TendstoInDistribution Y atTop Z (fun _ ↦ Q) P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hX hY fun δ hδ ↦
    tendsto_const_nhds.congr' <| (hsmall δ hδ).mono fun n hn ↦ by
      dsimp only
      rw [show {ω : Ω₀ | δ ≤ dist (Y n ω) (X n ω)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun ω hge ↦ not_lt_of_ge hge (hn ω), measureReal_empty]

/-- Finite-state Markov chain Central Limit Theorem ($0$-indexed Birkhoff sums `Finset.range n`),
holding unconditionally for every irreducible row-stochastic matrix $P$ (periodic or aperiodic)
and every initial probability measure $\mu_0$. -/
theorem tendstoInDistribution_range_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} {μ : S → ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible)
    (hμ : IsProbDist μ) (hstat : IsStationaryMeasure P μ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (f : S → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨finiteAsymptoticVariance P μ f, finiteAsymptoticVariance_nonneg hP hμ f⟩)
      P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ range n, (f (ω k) - ∑ x : S, μ x * f x))
      atTop Z (fun _ ↦ markovChainLaw μ₀ (stochasticToKernel hP)) P' := by
  set Q := markovChainLaw μ₀ (stochasticToKernel hP); set g := finitePoissonSol P μ f
  set h := P *ᵥ g; set B := l1SupBound g
  set ξ : ℕ → ℕ → (ℕ → S) → ℝ := fun n j ω ↦ ((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))
  set ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := fun _ ↦ Filtration.piLE
  have hξ_mda : IsMartingaleDiffArray ξ ℱ id (fun _ ↦ Q) :=
    isMartingaleDiffArray_poissonIncrement hP μ₀ g (fun n ↦ ((n : ℝ)⁻¹).sqrt)
  have hM_tendsto := tendsto_sqrt_inv_mul_const (2 * B)
  have hξ_bdd : ∀ n, ∀ j < id n, ∀ᵐ ω ∂Q, |ξ n j ω| ≤ ((n : ℝ)⁻¹).sqrt * (2 * B) := fun n j _ ↦
    .of_forall fun ω ↦ by
      dsimp only [ξ]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by
          linarith [abs_le_l1SupBound g (ω (j + 1)), abs_mulVec_le hP (abs_le_l1SupBound g) (ω j)]))
        (Real.sqrt_nonneg _)
  set ψ_var : S → ℝ := fun x ↦ ∑ y : S, P x y * (g y - h x) ^ 2
  set σ2 : ℝ≥0 := ⟨finiteAsymptoticVariance P μ f, finiteAsymptoticVariance_nonneg hP hμ f⟩
  have hV_l1 : Tendsto (fun n ↦
      ∫ ω, |rowPredictableQuadVar ξ ℱ id (fun _ ↦ Q) n ω - (σ2 : ℝ)| ∂Q) atTop (𝓝 0) := by
    have hlln := tendsto_integral_abs_cesaro_markovChainLaw hP hirr hμ hstat μ₀ ψ_var
    rw [show ∑ x : S, μ x * ψ_var x = (σ2 : ℝ) from rfl] at hlln
    refine hlln.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ integral_congr_ae ?_⟩)
    have hsq_inv : ((n : ℝ)⁻¹).sqrt ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
    have hterm : ∀ j ∈ range n,
        Q[fun ω' ↦ ξ n j ω' ^ 2 | Filtration.piLE j] =ᵐ[Q] fun ω ↦ (n : ℝ)⁻¹ * ψ_var (ω j) := by
      intro j _
      rw [show (fun ω' : ℕ → S ↦ ξ n j ω' ^ 2) =
          ((n : ℝ)⁻¹) • fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 by
        ext ω'; dsimp only [ξ, Pi.smul_apply, smul_eq_mul]; rw [mul_pow, hsq_inv]]
      filter_upwards [condExp_smul ((n : ℝ)⁻¹)
          (fun ω' : ℕ → S ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2) (Filtration.piLE j),
        condExp_sq_poissonIncrement hP μ₀ g j] with ω hsmul hω
      change Q[fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 | Filtration.piLE j] ω = ψ_var (ω j) at hω
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hω]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    rw [rowPredictableQuadVar_def, id_eq, sum_congr rfl hω, ← mul_sum]
  refine tendstoInDistribution_of_forall_eventually_dist_lt
    (hξ_mda.tendstoInDistribution_sum_of_tendsto_l1 hM_tendsto hξ_bdd hV_l1 hZ)
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      ((Measurable.of_discrete (f := f)).sub measurable_const).comp
        (measurable_pi_apply k))).aemeasurable) fun δ hδ ↦ ?_
  filter_upwards [(tendsto_order.mp hM_tendsto).2 δ hδ] with n hn ω
  rw [id_eq, Real.dist_eq, show ∑ j ∈ range n, ξ n j ω =
      ((n : ℝ)⁻¹).sqrt * ∑ j ∈ range n, (g (ω (j + 1)) - h (ω j)) by dsimp only [ξ]; rw [mul_sum],
    ← mul_sub, sum_range_poisson_telescope hP hirr hμ hstat f n ω, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith [abs_le_l1SupBound g (ω 0), abs_le_l1SupBound g (ω n)]))
    (Real.sqrt_nonneg _)).trans_lt hn

/-- Finite-state Markov chain Central Limit Theorem ($1$-indexed Birkhoff sums `Finset.Icc 1 n`):
for every irreducible row-stochastic matrix $P$ on a finite state space $S$ with invariant
probability distribution $\mu$, every initial probability measure $\mu_0$, and every observable
$f : S \to \mathbb{R}$, the normalized sums $n^{-1/2} \sum_{i=1}^n [f(X_i) - \mu(f)]$ converge in
distribution under `markovChainLaw μ₀ (stochasticToKernel hP)` to $\mathcal{N}(0, \sigma_{f, P}^2)$.
-/
theorem tendstoInDistribution_Icc_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} {μ : S → ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible)
    (hμ : IsProbDist μ) (hstat : IsStationaryMeasure P μ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (f : S → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨finiteAsymptoticVariance P μ f, finiteAsymptoticVariance_nonneg hP hμ f⟩)
      P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ i ∈ Icc 1 n, (f (ω i) - ∑ x : S, μ x * f x))
      atTop Z (fun _ ↦ markovChainLaw μ₀ (stochasticToKernel hP)) P' := by
  refine tendstoInDistribution_of_forall_eventually_dist_lt
    (tendstoInDistribution_range_markovChainLaw hP hirr hμ hstat μ₀ f hZ)
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      ((Measurable.of_discrete (f := f)).sub measurable_const).comp
        (measurable_pi_apply k))).aemeasurable) fun δ hδ ↦ ?_
  set fbar : S → ℝ := fun x ↦ f x - ∑ y : S, μ y * f y
  filter_upwards [(tendsto_order.mp (tendsto_sqrt_inv_mul_const (2 * l1SupBound fbar))).2 δ hδ,
    eventually_ge_atTop 1] with n hn _ ω
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_diff : (∑ i ∈ Icc 1 n, fbar (ω i)) - ∑ k ∈ range n, fbar (ω k) =
      fbar (ω n) - fbar (ω 0) := by
    have h1 : Icc 1 n = insert n (Ico 1 n) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have h2 : range n = insert 0 (Ico 1 n) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h1, h2, sum_insert (by simp), sum_insert (by simp)]; ring
  rw [hsum_diff]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith [abs_le_l1SupBound fbar (ω n), abs_le_l1SupBound fbar (ω 0)]))
    (Real.sqrt_nonneg _)).trans_lt hn

end FiniteMarkovCLT

/-! ### 5. Vorticity improves asymptotic variance -/

section VorticityImprovesVariance

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Inverse of `Matrix.diagonal μ` when every coordinate $\mu(x)$ is non-zero. -/
theorem inv_diagonal_of_ne_zero {μ : S → ℝ} (hμ : ∀ x : S, μ x ≠ 0) :
    (Matrix.diagonal μ)⁻¹ = Matrix.diagonal (fun x ↦ (μ x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hμ i)]
  · simp [hij]

/-- Adding $\frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ for any vorticity matrix $\Gamma$ to a
matrix $K$ with positive stationary distribution $\mu$ preserves stationarity of $\mu$. -/
theorem isStationaryMeasure_add_vorticity {K Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hstat : IsStationaryMeasure K μ) (hpos : ∀ x : S, 0 < μ x)
    (hΓ : IsFiniteVorticityMatrix Γ) :
    IsStationaryMeasure (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ := by
  rw [isStationaryMeasure_iff]
  have hinv := inv_diagonal_of_ne_zero (fun x ↦ (hpos x).ne')
  ext y
  simp only [Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    hinv, Matrix.diagonal_mul, smul_eq_mul, mul_add, sum_add_distrib]
  have hKy : ∑ x : S, μ x * K x y = μ y := congrFun ((isStationaryMeasure_iff K μ).mp hstat) y
  have hΓy : ∑ x : S, μ x * ((1 / 2 : ℝ) * ((μ x)⁻¹ * Γ x y)) = 0 := by
    calc ∑ x : S, μ x * ((1 / 2 : ℝ) * ((μ x)⁻¹ * Γ x y))
        = (1 / 2 : ℝ) * ∑ x : S, Γ x y := by
          rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
          have hx := (hpos x).ne'; field_simp [hx]
      _ = 0 := by rw [hΓ.col_sum_eq_zero y, mul_zero]
  rw [hKy, hΓy, add_zero]

/-- Dirichlet-form identity for a reversible row-stochastic matrix $K$:
$\langle u, (I - K) u \rangle_\mu = \frac{1}{2} \sum_{x, y} \mu(x)\,K_{x, y}\,(u(x) - u(y))^2$. -/
theorem l2Inner_sub_one_mulVec_eq_half_sum {K : Matrix S S ℝ} {μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hK_rev : IsReversibleMeasure K μ) (u : S → ℝ) :
    l2Inner μ u ((1 - K) *ᵥ u) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ x * K x y * (u x - u y) ^ 2 := by
  have hstat := hK_rev.isStationaryMeasure hK
  have hexp : ∀ x y : S, μ x * K x y * (u x - u y) ^ 2 =
      μ x * u x ^ 2 * K x y - 2 * (μ x * (u x * (K x y * u y))) + (μ x * K x y) * u y ^ 2 :=
    fun _ _ ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ x : S, ∑ y : S, μ x * u x ^ 2 * K x y = l2Inner μ u u := by
    rw [l2Inner_def]; refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sum, hK.row_sum x, mul_one]; ring
  have h2 : ∑ x : S, ∑ y : S, 2 * (μ x * (u x * (K x y * u y))) = 2 * l2Inner μ u (K *ᵥ u) := by
    rw [l2Inner_def, mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, mul_sum]
  have h3 : ∑ x : S, ∑ y : S, (μ x * K x y) * u y ^ 2 = l2Inner μ u u := by
    rw [sum_comm, l2Inner_def]; refine sum_congr rfl fun y _ ↦ ?_
    have hy : ∑ x : S, μ x * K x y = μ y := congrFun ((isStationaryMeasure_iff K μ).mp hstat) y
    rw [← sum_mul, hy]; ring
  have hsub : l2Inner μ u ((1 - K) *ᵥ u) = l2Inner μ u u - l2Inner μ u (K *ᵥ u) := by
    simp only [l2Inner_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp_rw [mul_sub, sum_sub_distrib]
  rw [h1, h2, h3, hsub]; ring

private lemma l2Inner_vorticity_skew {Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hpos : ∀ x : S, 0 < μ x) (hΓ : IsFiniteVorticityMatrix Γ) (u v : S → ℝ) :
    l2Inner μ u (((1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) *ᵥ v) =
      -l2Inner μ (((1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) *ᵥ u) v := by
  have hinv := inv_diagonal_of_ne_zero (fun x ↦ (hpos x).ne')
  have hentry : ∀ x y : S, ((1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) x y =
      (1 / 2 : ℝ) * ((μ x)⁻¹ * Γ x y) := fun x y ↦ by simp [hinv, Matrix.diagonal_mul]
  have hL : l2Inner μ u (((1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) *ᵥ v) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, u x * Γ x y * v y := by
    rw [l2Inner_def, mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, hentry, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
    have hx := (hpos x).ne'; field_simp [hx]
  have hR : l2Inner μ (((1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) *ᵥ u) v =
      (1 / 2 : ℝ) * ∑ y : S, ∑ x : S, v y * Γ y x * u x := by
    rw [l2Inner_def, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, hentry, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have hy := (hpos y).ne'; field_simp [hy]
  have hsum : ∑ x : S, ∑ y : S, u x * Γ x y * v y = -∑ y : S, ∑ x : S, v y * Γ y x * u x := by
    rw [sum_comm, ← sum_neg_distrib _]; refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_neg_distrib _]; refine sum_congr rfl fun x _ ↦ ?_; rw [hΓ.skew_symm x y]; ring
  rw [hL, hR, hsum, mul_neg]

/-- Exact asymptotic-variance reduction formula for
$P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ and $u = g_P - g_K$:
$\sigma_{f, K}^2 - \sigma_{f, P}^2 = \sum_{x, y \in S} \mu(x)\,K_{x, y}\,(u(x) - u(y))^2$. -/
theorem vorticity_finiteAsymptoticVariance_sub_eq {K Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hK_irr : K.IsIrreducible)
    (hμ : IsProbDist μ) (hK_rev : IsReversibleMeasure K μ) (hΓ : IsFiniteVorticityMatrix Γ)
    (hP : IsStochasticMatrix (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ))
    (hP_irr : (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ).IsIrreducible) (f : S → ℝ) :
    let P := K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ
    let u := finitePoissonSol P μ f - finitePoissonSol K μ f
    finiteAsymptoticVariance K μ f - finiteAsymptoticVariance P μ f =
      ∑ x : S, ∑ y : S, μ x * K x y * (u x - u y) ^ 2 := by
  dsimp only
  set A := (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ; set P := K + A
  have hK_stat := hK_rev.isStationaryMeasure hK
  have hpos := pos_of_isStationaryMeasure_of_isIrreducible hK hK_irr hμ hK_stat
  have hP_stat : IsStationaryMeasure P μ := isStationaryMeasure_add_vorticity hK_stat hpos hΓ
  set fbar : S → ℝ := fun x ↦ f x - ∑ y : S, μ y * f y
  set gK := finitePoissonSol K μ f; set gP := finitePoissonSol P μ f; set u := gP - gK
  have hpoissK : (1 - K) *ᵥ gK = fbar := funext fun x ↦ by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using
      finitePoissonSol_sub_mulVec hK hK_irr hμ hK_stat f x
  have hpoissP : (1 - P) *ᵥ gP = fbar := funext fun x ↦ by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using
      finitePoissonSol_sub_mulVec hP hP_irr hμ hP_stat f x
  have hu_eq : (1 - K) *ᵥ u = A *ᵥ gP := funext fun x ↦ by
    have h1 := congrFun hpoissK x; have h2 := congrFun hpoissP x
    simp only [P, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.add_apply] at h1 h2
    simp only [u, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply]; linarith
  have hsymm : l2Inner μ ((1 - K) *ᵥ gK) u = l2Inner μ gK ((1 - K) *ᵥ u) := by
    have h := l2Inner_mulVec_eq hK_rev gK u
    simp only [l2Inner_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h ⊢
    simp_rw [sub_mul, mul_sub, sum_sub_distrib]; linarith
  have hskew_self : l2Inner μ gP (A *ᵥ gP) = 0 := by
    have hsk := l2Inner_vorticity_skew hpos hΓ gP gP
    have hcomm := l2Inner_comm μ (A *ᵥ gP) gP
    change l2Inner μ gP (A *ᵥ gP) = -l2Inner μ (A *ᵥ gP) gP at hsk; linarith
  have hinner : l2Inner μ fbar u = -l2Inner μ u ((1 - K) *ᵥ u) := by
    rw [← hpoissK, hsymm]
    have hsplit : l2Inner μ gK ((1 - K) *ᵥ u) =
        l2Inner μ gP ((1 - K) *ᵥ u) - l2Inner μ u ((1 - K) *ᵥ u) := by
      simp only [u, l2Inner_def, Pi.sub_apply]
      simp_rw [sub_mul, mul_sub, sum_sub_distrib]; linarith
    rw [hsplit, hu_eq, hskew_self, ← hu_eq, zero_sub]
  rw [finiteAsymptoticVariance_eq_two_mul_l2Inner_sub hK hK_irr hμ hK_stat f,
    finiteAsymptoticVariance_eq_two_mul_l2Inner_sub hP hP_irr hμ hP_stat f]
  have hdiff : l2Inner μ fbar gK - l2Inner μ fbar gP = -l2Inner μ fbar u := by
    simp only [u, l2Inner_def, Pi.sub_apply]; simp_rw [mul_sub, sum_sub_distrib]; linarith
  have hdir := l2Inner_sub_one_mulVec_eq_half_sum hK hK_rev u
  change (2 * l2Inner μ fbar gK - l2Inner μ fbar fbar) -
    (2 * l2Inner μ fbar gP - l2Inner μ fbar fbar) = _
  linarith

/-- Adding any vorticity matrix $\Gamma$ to an irreducible reversible Markov chain $K$ so that
$P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ remains an irreducible transition matrix never
increases the asymptotic variance of any observable $f : S \to \mathbb{R}$. -/
theorem finiteAsymptoticVariance_add_vorticity_le {K Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hK_irr : K.IsIrreducible)
    (hμ : IsProbDist μ) (hK_rev : IsReversibleMeasure K μ) (hΓ : IsFiniteVorticityMatrix Γ)
    (hP : IsStochasticMatrix (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ))
    (hP_irr : (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ).IsIrreducible) (f : S → ℝ) :
    finiteAsymptoticVariance (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f ≤
      finiteAsymptoticVariance K μ f := by
  have hsub := vorticity_finiteAsymptoticVariance_sub_eq hK hK_irr hμ hK_rev hΓ hP hP_irr f
  have hnn : 0 ≤ ∑ x : S, ∑ y : S, μ x * K x y *
      ((finitePoissonSol (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f -
        finitePoissonSol K μ f) x -
       (finitePoissonSol (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f -
        finitePoissonSol K μ f) y) ^ 2 :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hμ.nonneg x) (hK.nonneg x y)) (sq_nonneg _)
  linarith

/-- When the vorticity matrix $\Gamma$ is non-zero, there is an observable $f : S \to \mathbb{R}$
whose asymptotic variance under $P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ is strictly
smaller than under $K$. -/
theorem exists_finiteAsymptoticVariance_add_vorticity_lt {K Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hK_irr : K.IsIrreducible)
    (hμ : IsProbDist μ) (hK_rev : IsReversibleMeasure K μ)
    (hΓ_ne : Γ ≠ 0) (hΓ : IsFiniteVorticityMatrix Γ)
    (hP : IsStochasticMatrix (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ))
    (hP_irr : (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ).IsIrreducible) :
    ∃ f : S → ℝ,
      finiteAsymptoticVariance (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f <
        finiteAsymptoticVariance K μ f := by
  set A := (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ; set P := K + A
  have hK_stat := hK_rev.isStationaryMeasure hK
  have hpos := pos_of_isStationaryMeasure_of_isIrreducible hK hK_irr hμ hK_stat
  have hP_stat : IsStationaryMeasure P μ := isStationaryMeasure_add_vorticity hK_stat hpos hΓ
  have hex : ∃ x₀ y₀ : S, Γ x₀ y₀ ≠ 0 := by by_contra! h0; exact hΓ_ne (Matrix.ext h0)
  obtain ⟨x₀, y₀, hΓxy⟩ := hex
  set v : S → ℝ := Pi.single y₀ 1; set g : S → ℝ := fun z ↦ v z - ∑ w : S, μ w * v w
  have hg_mean : g ∈ meanZeroSubmodule μ := sub_expectation_mem_meanZeroSubmodule hμ v
  have hA1 : A *ᵥ 1 = 0 := by
    dsimp only [A]; rw [← Matrix.mulVec_mulVec, hΓ.mulVec_one, Matrix.mulVec_zero]
  have hAg_x₀ : (A *ᵥ g) x₀ ≠ 0 := by
    have hg_eq : g = v - (∑ w : S, μ w * v w) • (1 : S → ℝ) := by ext z; simp [g]
    have hinv := inv_diagonal_of_ne_zero (fun x ↦ (hpos x).ne')
    rw [hg_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hA1, smul_zero, sub_zero]
    have hentry : (A *ᵥ v) x₀ = (1 / 2 : ℝ) * ((μ x₀)⁻¹ * Γ x₀ y₀) := by
      simp [A, v, hinv, Matrix.diagonal_mul]
    rw [hentry]; exact mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero (hpos x₀).ne') hΓxy)
  set f : S → ℝ := fun z ↦ g z - (P *ᵥ g) z
  refine ⟨f, ?_⟩
  have hgP : finitePoissonSol P μ f = g :=
    finitePoissonSol_sub_mulVec_self hP hP_irr hμ hP_stat hg_mean
  set gK := finitePoissonSol K μ f; set u := finitePoissonSol P μ f - gK
  have hsub := vorticity_finiteAsymptoticVariance_sub_eq hK hK_irr hμ hK_rev hΓ hP hP_irr f
  dsimp only at hsub; refine lt_of_sub_pos (hsub ▸ ?_); by_contra! hle
  have hnn : ∀ x ∈ (univ : Finset S), 0 ≤ ∑ y : S, μ x * K x y * (u x - u y) ^ 2 := fun x _ ↦
    sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hμ.nonneg x) (hK.nonneg x y)) (sq_nonneg _)
  have hsum0 : ∑ x : S, ∑ y : S, μ x * K x y * (u x - u y) ^ 2 = 0 :=
    le_antisymm hle (sum_nonneg hnn)
  have hpair : ∀ x y : S, K x y * u y = K x y * u x := fun x y ↦ by
    have hx := (sum_eq_zero_iff_of_nonneg hnn).mp hsum0 x (mem_univ x)
    have hxy := (sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hμ.nonneg x) (hK.nonneg x z)) (sq_nonneg _)).mp hx y (mem_univ y)
    rcases mul_eq_zero.mp hxy with hμK | hsq
    · rcases mul_eq_zero.mp hμK with hμ0 | hK0
      · exact absurd hμ0 (hpos x).ne'
      · rw [hK0, zero_mul, zero_mul]
    · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
  have hu_harm : K *ᵥ u = u := funext fun x ↦ by
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ y : S, K x y * u y = ∑ y : S, K x y * u x := sum_congr rfl fun y _ ↦ hpair x y
      _ = u x := by rw [← sum_mul, hK.row_sum x, one_mul]
  have hf_mean : ∑ y : S, μ y * f y = 0 :=
    mem_meanZeroSubmodule_iff.mp (sub_mulVec_mem_meanZeroSubmodule hP_stat g)
  have hpoissK := finitePoissonSol_sub_mulVec hK hK_irr hμ hK_stat f x₀
  have hpoissP := finitePoissonSol_sub_mulVec hP hP_irr hμ hP_stat f x₀
  rw [hf_mean, sub_zero] at hpoissK hpoissP
  have hKu : (K *ᵥ u) x₀ = u x₀ := congrFun hu_harm x₀
  have hdiff_poiss : u x₀ - (K *ᵥ u) x₀ = (A *ᵥ finitePoissonSol P μ f) x₀ := by
    have hexpP : (P *ᵥ finitePoissonSol P μ f) x₀ =
        (K *ᵥ finitePoissonSol P μ f) x₀ + (A *ᵥ finitePoissonSol P μ f) x₀ := by
      simp [P, Matrix.add_mulVec]
    have hexpKu : (K *ᵥ u) x₀ = (K *ᵥ finitePoissonSol P μ f) x₀ - (K *ᵥ gK) x₀ := by
      simp [u, Matrix.mulVec_sub]
    have hu_x₀ : u x₀ = finitePoissonSol P μ f x₀ - gK x₀ := rfl
    change gK x₀ - (K *ᵥ gK) x₀ = f x₀ at hpoissK; linarith
  rw [hKu, sub_self, hgP] at hdiff_poiss
  exact hAg_x₀ hdiff_poiss.symm

/-- Adding a non-zero vorticity matrix $\Gamma$ to an irreducible reversible Markov chain $K$ with
invariant probability distribution $\mu$ so that $P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$
is an irreducible Markov chain decreases asymptotic variance for all observables and strictly
decreases it for at least one observable. -/
theorem vorticity_improves_finiteAsymptoticVariance {K Γ : Matrix S S ℝ} {μ : S → ℝ}
    (hK : IsStochasticMatrix K) (hK_irr : K.IsIrreducible)
    (hμ : IsProbDist μ) (hK_rev : IsReversibleMeasure K μ)
    (hΓ_ne : Γ ≠ 0) (hΓ : IsFiniteVorticityMatrix Γ)
    (hP : IsStochasticMatrix (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ))
    (hP_irr : (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ).IsIrreducible) :
    (∀ f : S → ℝ,
      finiteAsymptoticVariance (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f ≤
        finiteAsymptoticVariance K μ f) ∧
    (∃ f : S → ℝ,
      finiteAsymptoticVariance (K + (1 / 2 : ℝ) • (Matrix.diagonal μ)⁻¹ * Γ) μ f <
        finiteAsymptoticVariance K μ f) :=
  ⟨finiteAsymptoticVariance_add_vorticity_le hK hK_irr hμ hK_rev hΓ hP hP_irr,
    exists_finiteAsymptoticVariance_add_vorticity_lt hK hK_irr hμ hK_rev hΓ_ne hΓ hP hP_irr⟩

end VorticityImprovesVariance

/-! ### 6. Explicit three-state non-vacuity and strict-improvement benchmark -/

section FinThreeBenchmark

/-- Uniform probability distribution $(1/3, 1/3, 1/3)$ on `Fin 3`. -/
noncomputable def finThreeUniformDist : Fin 3 → ℝ := fun _ ↦ 1 / 3

/-- Reversible i.i.d. uniform transition matrix on `Fin 3` with all entries equal to $1 / 3$. -/
noncomputable def finThreeUniformMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1 / 3

/-- Non-zero cyclic vorticity matrix on `Fin 3` with off-diagonal entries $\pm 1 / 9$. -/
noncomputable def finThreeVorticity : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 / 9 else if i = j + 1 then -(1 / 9) else 0

/-- Non-reversible transition matrix $P = K + \frac{1}{2}\mathrm{diag}(\mu)^{-1}\Gamma$ on
`Fin 3`. -/
noncomputable def finThreeNonrevMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeUniformMatrix + (1 / 2 : ℝ) • (Matrix.diagonal finThreeUniformDist)⁻¹ * finThreeVorticity

/-- Zero-mean test observable $(1, -1, 0)$ on `Fin 3`. -/
def finThreeTestObs : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0

/-- The uniform distribution on `Fin 3` is a probability distribution. -/
lemma isProbDist_finThreeUniformDist : IsProbDist finThreeUniformDist :=
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [finThreeUniformDist],
    by norm_num [finThreeUniformDist, Fin.sum_univ_three]⟩

/-- The `Fin 3` uniform transition matrix is row-stochastic. -/
lemma isStochasticMatrix_finThreeUniformMatrix : IsStochasticMatrix finThreeUniformMatrix := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ by norm_num [finThreeUniformMatrix],
    fun i ↦ by fin_cases i <;> norm_num [finThreeUniformMatrix, Fin.sum_univ_three]⟩

/-- The `Fin 3` uniform transition matrix is irreducible. -/
lemma isIrreducible_finThreeUniformMatrix : finThreeUniformMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess isStochasticMatrix_finThreeUniformMatrix.nonneg]
  exact fun _ _ ↦ Matrix.hasAccess_of_pos (by norm_num [finThreeUniformMatrix])

/-- The `Fin 3` uniform transition matrix is reversible for `finThreeUniformDist`. -/
lemma isReversibleMeasure_finThreeUniformMatrix :
    IsReversibleMeasure finThreeUniformMatrix finThreeUniformDist := by
  rw [isReversibleMeasure_iff]; intro _ _; norm_num [finThreeUniformMatrix, finThreeUniformDist]

/-- The cyclic vorticity matrix `finThreeVorticity` is non-zero. -/
lemma finThreeVorticity_ne_zero : finThreeVorticity ≠ 0 := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1; norm_num [finThreeVorticity] at h01

/-- `finThreeVorticity` is a finite vorticity matrix. -/
lemma isFiniteVorticityMatrix_finThreeVorticity : IsFiniteVorticityMatrix finThreeVorticity := by
  rw [isFiniteVorticityMatrix_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finThreeVorticity], ?_⟩
  ext i; fin_cases i <;> norm_num [finThreeVorticity, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma finThreeNonrevMatrix_eq :
    finThreeNonrevMatrix = Matrix.of fun i j : Fin 3 ↦
      if j = i + 1 then 1 / 2 else if i = j + 1 then 1 / 6 else 1 / 3 := by
  have hinv : (Matrix.diagonal finThreeUniformDist)⁻¹ =
      Matrix.diagonal (fun _ : Fin 3 ↦ (3 : ℝ)) := by
    rw [inv_diagonal_of_ne_zero (fun _ ↦ by norm_num [finThreeUniformDist])]
    congr 1; ext _; norm_num [finThreeUniformDist]
  ext i j
  simp only [finThreeNonrevMatrix, hinv, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.diagonal_mul, smul_eq_mul, finThreeUniformMatrix, finThreeVorticity, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The perturbed `Fin 3` transition matrix `finThreeNonrevMatrix` is row-stochastic. -/
lemma isStochasticMatrix_finThreeNonrevMatrix : IsStochasticMatrix finThreeNonrevMatrix := by
  rw [finThreeNonrevMatrix_eq, isStochasticMatrix_iff]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three]⟩

/-- The perturbed `Fin 3` transition matrix `finThreeNonrevMatrix` is irreducible. -/
lemma isIrreducible_finThreeNonrevMatrix : finThreeNonrevMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess isStochasticMatrix_finThreeNonrevMatrix.nonneg]
  intro i j; refine Matrix.hasAccess_of_pos ?_
  rw [finThreeNonrevMatrix_eq]; fin_cases i <;> fin_cases j <;> norm_num

/-- On `Fin 3`, the uniform chain has asymptotic variance $2 / 3$ on `finThreeTestObs`. -/
theorem finiteAsymptoticVariance_finThreeUniformMatrix :
    finiteAsymptoticVariance finThreeUniformMatrix finThreeUniformDist finThreeTestObs = 2 / 3 := by
  have hstat := isReversibleMeasure_finThreeUniformMatrix.isStationaryMeasure
    isStochasticMatrix_finThreeUniformMatrix
  have hsol : finitePoissonSol finThreeUniformMatrix finThreeUniformDist finThreeTestObs =
      finThreeTestObs :=
    (eq_finitePoissonSol_of_sub_mulVec isStochasticMatrix_finThreeUniformMatrix
      isIrreducible_finThreeUniformMatrix isProbDist_finThreeUniformDist hstat
      (by norm_num [finThreeUniformDist, finThreeTestObs, Fin.sum_univ_three]) fun i ↦ by
        fin_cases i <;> norm_num [finThreeUniformMatrix, finThreeUniformDist, finThreeTestObs,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]).symm
  rw [finiteAsymptoticVariance_eq_two_mul_sub isStochasticMatrix_finThreeUniformMatrix
    isIrreducible_finThreeUniformMatrix isProbDist_finThreeUniformDist hstat finThreeTestObs, hsol]
  norm_num [finThreeUniformDist, finThreeTestObs, Fin.sum_univ_three]

/-- On `Fin 3`, adding the cyclic vorticity matrix `finThreeVorticity` reduces the asymptotic
variance of `finThreeTestObs` to $22 / 39$. -/
theorem finiteAsymptoticVariance_finThreeNonrevMatrix :
    finiteAsymptoticVariance finThreeNonrevMatrix finThreeUniformDist finThreeTestObs =
      22 / 39 := by
  have hK_stat := isReversibleMeasure_finThreeUniformMatrix.isStationaryMeasure
    isStochasticMatrix_finThreeUniformMatrix
  have hstat : IsStationaryMeasure finThreeNonrevMatrix finThreeUniformDist :=
    isStationaryMeasure_add_vorticity hK_stat (fun _ ↦ by norm_num [finThreeUniformDist])
      isFiniteVorticityMatrix_finThreeVorticity
  let g₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 10 / 13 else if i = 1 then -(14 / 13) else 4 / 13
  have hsol : finitePoissonSol finThreeNonrevMatrix finThreeUniformDist finThreeTestObs = g₀ :=
    (eq_finitePoissonSol_of_sub_mulVec isStochasticMatrix_finThreeNonrevMatrix
      isIrreducible_finThreeNonrevMatrix isProbDist_finThreeUniformDist hstat
      (by norm_num [finThreeUniformDist, g₀, Fin.sum_univ_three]) fun i ↦ by
        rw [finThreeNonrevMatrix_eq]
        fin_cases i <;> norm_num [finThreeUniformDist, finThreeTestObs, g₀, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]).symm
  rw [finiteAsymptoticVariance_eq_two_mul_sub isStochasticMatrix_finThreeNonrevMatrix
    isIrreducible_finThreeNonrevMatrix isProbDist_finThreeUniformDist hstat finThreeTestObs, hsol]
  norm_num [finThreeUniformDist, finThreeTestObs, g₀, Fin.sum_univ_three]

/-- Explicit three-state verification of strict asymptotic-variance reduction:
`finiteAsymptoticVariance finThreeNonrevMatrix finThreeUniformDist finThreeTestObs <
finiteAsymptoticVariance finThreeUniformMatrix finThreeUniformDist finThreeTestObs`. -/
theorem finiteAsymptoticVariance_finThree_strict_lt :
    finiteAsymptoticVariance finThreeNonrevMatrix finThreeUniformDist finThreeTestObs <
      finiteAsymptoticVariance finThreeUniformMatrix finThreeUniformDist finThreeTestObs := by
  rw [finiteAsymptoticVariance_finThreeNonrevMatrix, finiteAsymptoticVariance_finThreeUniformMatrix]
  norm_num

end FinThreeBenchmark

end Papers.arxiv_1401_8087
