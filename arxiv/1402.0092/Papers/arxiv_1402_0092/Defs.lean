module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Mutual information of
   Contingency Tables and Related Inequalities", arXiv:1402.0092 (v1),
   https://arxiv.org/abs/1402.0092. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Distributions.BinomialTail.Okamoto
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Definitions for Mutual Information of Contingency Tables and Related Inequalities

Canonical definitions for Peter Harremoës, "Mutual information of Contingency Tables and Related
Inequalities" (`arXiv:1402.0092v1`, 2014).

## Main declarations

- `tau`, `phi`, `Phi`: circle constant `2 * π`, standard Gaussian density, and standard Gaussian
  cumulative distribution function (`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`).
- `rowSum`, `colSum`, `totalCount`, `tableProb`, `empMeasure`, `empiricalMutualInfo`,
  `pearsonChiSq`, `gSquared`, `csiszarDiv`: discrete contingency-table marginals, exact
  null-hypothesis cell probabilities, empirical joint probability measure, empirical mutual
  information, Pearson `χ²`-statistic, likelihood-ratio `G²`-statistic, and Csiszár `f`-divergence.
- `table2x2`, `signedLogLikelihood2x2`, `signedChi2x2`, `hypergeometricIntersectionConjecture`:
  `2 × 2` contingency table parameterization, signed log-likelihood `G(x)`, signed `χ`, and the
  hypergeometric intersection conjecture.
- `expFamilyMember`, `expFamilySignedLogLik`, `negBinSignedLogLik`, `gammaSignedLogLik`,
  `inverseGaussianSignedLogLik`, `binomialSignedLogLik`, `poissonSignedLogLik`: 1-dimensional
  natural exponential family `MeasureTheory.Measure.tilted` and signed log-likelihood transforms
  for negative binomial, Gamma, inverse Gaussian, binomial, and Poisson distributions.

## Source correspondence

- Section 1 (`mutualarXiv.tex`, lines 110–290): `csiszarDiv` (Eq. (1)), `pearsonChiSq` (Eq. (2)),
  `gSquared` (Eq. (3)), `tau`, `phi`, `Phi`.
- Section 2 (`mutualarXiv.tex`, lines 310–376): `rowSum`, `colSum`, `totalCount`, `tableProb`,
  `empiricalMutualInfo`.
- Section 3 (`mutualarXiv.tex`, lines 378–450): `table2x2`, `signedLogLikelihood2x2`
  (Definition 2), `hypergeometricIntersectionConjecture` (Conjecture 3).
- Section 4 (`mutualarXiv.tex`, lines 494–543): `expFamilyMember`, `expFamilySignedLogLik`
  (Definition 4).
- Section 5 (`mutualarXiv.tex`, lines 545–666): `negBinSignedLogLik`, `gammaSignedLogLik`,
  `inverseGaussianSignedLogLik`, `binomialSignedLogLik`, `poissonSignedLogLik`.
-/

open scoped ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory InformationTheory Real Set

namespace Papers.arxiv_1402_0092

@[expose] public section

/-! ### Circle Constant and Standard Gaussian Density / CDF -/

/-- The circle constant `τ = 2 * π`. -/
noncomputable def tau : ℝ := 2 * Real.pi

lemma tau_def : tau = 2 * Real.pi := rfl

lemma tau_pos : 0 < tau := Real.two_pi_pos

lemma tau_ne_zero : tau ≠ 0 := tau_pos.ne'

/-- The standard Gaussian probability density function `ϕ(x) = exp(-x² / 2) / √τ`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt tau

lemma phi_def (x : ℝ) : phi x = Real.exp (-(x ^ 2) / 2) / Real.sqrt tau := rfl

lemma phi_eq_gaussianPDFReal (x : ℝ) : phi x = gaussianPDFReal 0 1 x := by
  rw [phi_def, tau_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
  ring

@[simp]
lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  simp [phi_def]

lemma phi_pos (x : ℝ) : 0 < phi x := by
  rw [phi_eq_gaussianPDFReal]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := (phi_pos x).le

/-- The standard Gaussian cumulative distribution function `Φ(t) = P(Z ≤ t)`. -/
noncomputable def Phi (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

lemma Phi_def (t : ℝ) : Phi t = cdf (gaussianReal 0 1) t := rfl

lemma hasDerivAt_Phi (t : ℝ) : HasDerivAt Phi (phi t) t := by
  rw [phi_eq_gaussianPDFReal]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t

lemma Phi_neg (t : ℝ) : Phi (-t) = 1 - Phi t :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg t

@[simp]
lemma Phi_zero : Phi 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

lemma Phi_pos (t : ℝ) : 0 < Phi t :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t

lemma Phi_lt_one (t : ℝ) : Phi t < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t

lemma strictMono_Phi : StrictMono Phi :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

lemma monotone_Phi : Monotone Phi := strictMono_Phi.monotone

/-- Gaussian Mills-ratio / large-deviation upper bound: `Φ(-u) ≤ (1 / 2) * exp(-u² / 2)` for
`0 ≤ u`. -/
lemma Phi_neg_le_half_exp {u : ℝ} (hu : 0 ≤ u) :
    Phi (-u) ≤ (1 / 2 : ℝ) * Real.exp (-(u ^ 2) / 2) := by
  have h1 : Phi (-u) = ∫ t in Ioi u, gaussianPDFReal 0 1 t := by
    have h0 := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero u
    simpa [Phi_def] using h0.symm
  have h2 : Phi 0 = ∫ t in Ioi (0 : ℝ), gaussianPDFReal 0 1 t := by
    have h0 := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 0
    simpa [Phi_def] using h0.symm
  have hshift :
      ∫ t in Ioi u, gaussianPDFReal 0 1 (t - u) =
        ∫ s in Ioi (0 : ℝ), gaussianPDFReal 0 1 s := by
    have hs := (MeasureTheory.measurePreserving_sub_right volume u).setIntegral_preimage_emb
      (measurableEmbedding_subRight u) (gaussianPDFReal 0 1) (Ioi (0 : ℝ))
    have hpre : (fun t ↦ t - u) ⁻¹' Ioi (0 : ℝ) = Ioi u := by
      ext t; simp
    rw [hpre] at hs
    exact hs
  have hint_shift : IntegrableOn (fun t ↦ gaussianPDFReal 0 1 (t - u)) (Ioi u) :=
    (integrable_gaussianPDFReal 0 1).comp_sub_right u |>.integrableOn
  have hdom : ∀ t ∈ Ioi u,
      gaussianPDFReal 0 1 t ≤ Real.exp (-(u ^ 2) / 2) * gaussianPDFReal 0 1 (t - u) := by
    intro t ht
    rw [mem_Ioi] at ht
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-t ^ 2 / 2) ≤
        Real.exp (-u ^ 2 / 2) * Real.exp (-(t - u) ^ 2 / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have htu : 0 ≤ u * (t - u) := mul_nonneg hu (sub_nonneg.mpr ht.le)
      linarith [show -t ^ 2 / 2 - (-u ^ 2 / 2 + -(t - u) ^ 2 / 2) = -u * (t - u) by ring]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
        ≤ (√(2 * Real.pi))⁻¹ * (Real.exp (-u ^ 2 / 2) * Real.exp (-(t - u) ^ 2 / 2)) := by
          gcongr
      _ = Real.exp (-u ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(t - u) ^ 2 / 2)) := by
          ring
  have hle : ∫ t in Ioi u, gaussianPDFReal 0 1 t ≤
      ∫ t in Ioi u, Real.exp (-(u ^ 2) / 2) * gaussianPDFReal 0 1 (t - u) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hint_shift.const_mul _) measurableSet_Ioi hdom
  rw [integral_const_mul, hshift, ← h2, Phi_zero] at hle
  linarith

/-! ### Contingency Tables, Divergence Statistics, and Mutual Information -/

/-- Row marginal sum `R_i = ∑_j x_{i,j}` of a `k × l` contingency table. -/
def rowSum {k l : ℕ} (x : Fin k → Fin l → ℕ) (i : Fin k) : ℕ :=
  ∑ j : Fin l, x i j

lemma rowSum_def {k l : ℕ} (x : Fin k → Fin l → ℕ) (i : Fin k) :
    rowSum x i = ∑ j : Fin l, x i j := rfl

/-- Column marginal sum `S_j = ∑_i x_{i,j}` of a `k × l` contingency table. -/
def colSum {k l : ℕ} (x : Fin k → Fin l → ℕ) (j : Fin l) : ℕ :=
  ∑ i : Fin k, x i j

lemma colSum_def {k l : ℕ} (x : Fin k → Fin l → ℕ) (j : Fin l) :
    colSum x j = ∑ i : Fin k, x i j := rfl

/-- Total sample count `N = ∑_{i,j} x_{i,j}` of a `k × l` contingency table. -/
def totalCount {k l : ℕ} (x : Fin k → Fin l → ℕ) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin l, x i j

lemma totalCount_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    totalCount x = ∑ i : Fin k, ∑ j : Fin l, x i j := rfl

lemma sum_rowSum_eq_totalCount {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    ∑ i : Fin k, rowSum x i = totalCount x := rfl

lemma sum_colSum_eq_totalCount {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    ∑ j : Fin l, colSum x j = totalCount x :=
  Finset.sum_comm

/-- Exact null-hypothesis point probability `(∏_i R_i! ∏_j S_j!) / (N! ∏_{i,j} x_{i,j}!)` of a
contingency table with fixed marginals under independence. -/
noncomputable def tableProb {k l : ℕ} (x : Fin k → Fin l → ℕ) : ℝ :=
  ((∏ i : Fin k, (rowSum x i)! : ℕ) * (∏ j : Fin l, (colSum x j)! : ℕ) : ℝ) /
    (((totalCount x)! : ℕ) * (∏ i : Fin k, ∏ j : Fin l, (x i j)! : ℕ) : ℝ)

lemma tableProb_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    tableProb x =
      ((∏ i : Fin k, (rowSum x i)! : ℕ) * (∏ j : Fin l, (colSum x j)! : ℕ) : ℝ) /
        (((totalCount x)! : ℕ) * (∏ i : Fin k, ∏ j : Fin l, (x i j)! : ℕ) : ℝ) := rfl

/-- Empirical joint probability measure on `Fin k × Fin l` induced by a contingency table. -/
noncomputable def empMeasure {k l : ℕ} (x : Fin k → Fin l → ℕ) : Measure (Fin k × Fin l) :=
  Measure.sum fun p : Fin k × Fin l ↦
    ENNReal.ofReal ((x p.1 p.2 : ℝ) / (totalCount x : ℝ)) • Measure.dirac p

lemma empMeasure_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    empMeasure x = Measure.sum fun p : Fin k × Fin l ↦
      ENNReal.ofReal ((x p.1 p.2 : ℝ) / (totalCount x : ℝ)) • Measure.dirac p := rfl

/-- Empirical mutual information `I` of a `k × l` contingency table, defined via
`InformationTheory.mutualInfo (empMeasure x)`. -/
noncomputable def empiricalMutualInfo {k l : ℕ} (x : Fin k → Fin l → ℕ) : ℝ :=
  (InformationTheory.mutualInfo (empMeasure x)).toReal

lemma empiricalMutualInfo_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    empiricalMutualInfo x = (InformationTheory.mutualInfo (empMeasure x)).toReal := rfl

/-- Csiszár `f`-divergence `∑_{i,j} q_{ij} f(p_{ij} / q_{ij})` between empirical cell probabilities
`p_{ij} = x_{ij} / N` and independence product probabilities `q_{ij} = (R_i S_j) / N²`. -/
noncomputable def csiszarDiv {k l : ℕ} (f : ℝ → ℝ) (x : Fin k → Fin l → ℕ) : ℝ :=
  let N := (totalCount x : ℝ)
  ∑ i : Fin k, ∑ j : Fin l,
    let q := (rowSum x i : ℝ) * (colSum x j : ℝ) / N ^ 2
    let p := (x i j : ℝ) / N
    q * f (p / q)

lemma csiszarDiv_def {k l : ℕ} (f : ℝ → ℝ) (x : Fin k → Fin l → ℕ) :
    csiszarDiv f x =
      let N := (totalCount x : ℝ)
      ∑ i : Fin k, ∑ j : Fin l,
        let q := (rowSum x i : ℝ) * (colSum x j : ℝ) / N ^ 2
        let p := (x i j : ℝ) / N
        q * f (p / q) := rfl

/-- Pearson `χ²`-statistic `∑_{i,j} (x_{ij} - E_{ij})² / E_{ij}` where `E_{ij} = R_i S_j / N`. -/
noncomputable def pearsonChiSq {k l : ℕ} (x : Fin k → Fin l → ℕ) : ℝ :=
  let N := (totalCount x : ℝ)
  ∑ i : Fin k, ∑ j : Fin l,
    let e := (rowSum x i : ℝ) * (colSum x j : ℝ) / N
    ((x i j : ℝ) - e) ^ 2 / e

lemma pearsonChiSq_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    pearsonChiSq x =
      let N := (totalCount x : ℝ)
      ∑ i : Fin k, ∑ j : Fin l,
        let e := (rowSum x i : ℝ) * (colSum x j : ℝ) / N
        ((x i j : ℝ) - e) ^ 2 / e := rfl

/-- Likelihood-ratio `G²`-statistic `2 ∑_{i,j} x_{ij} log(N x_{ij} / (R_i S_j))`. -/
noncomputable def gSquared {k l : ℕ} (x : Fin k → Fin l → ℕ) : ℝ :=
  let N := (totalCount x : ℝ)
  2 * ∑ i : Fin k, ∑ j : Fin l,
    (x i j : ℝ) * Real.log (N * (x i j : ℝ) / ((rowSum x i : ℝ) * (colSum x j : ℝ)))

lemma gSquared_def {k l : ℕ} (x : Fin k → Fin l → ℕ) :
    gSquared x =
      let N := (totalCount x : ℝ)
      2 * ∑ i : Fin k, ∑ j : Fin l,
        (x i j : ℝ) * Real.log (N * (x i j : ℝ) / ((rowSum x i : ℝ) * (colSum x j : ℝ))) := rfl

/-! ### `2 × 2` Contingency Tables and Hypergeometric Signed Log-Likelihood -/

/-- The `2 × 2` contingency table with total `N`, row sums `(r, N - r)`, column sums `(n, N - n)`,
and upper-left count `x`. -/
def table2x2 (N r n x : ℕ) : Fin 2 → Fin 2 → ℕ
  | 0, 0 => x
  | 0, 1 => r - x
  | 1, 0 => n - x
  | 1, 1 => N + x - r - n

@[simp] lemma table2x2_zero_zero (N r n x : ℕ) : table2x2 N r n x 0 0 = x := rfl
@[simp] lemma table2x2_zero_one (N r n x : ℕ) : table2x2 N r n x 0 1 = r - x := rfl
@[simp] lemma table2x2_one_zero (N r n x : ℕ) : table2x2 N r n x 1 0 = n - x := rfl
@[simp] lemma table2x2_one_one (N r n x : ℕ) : table2x2 N r n x 1 1 = N + x - r - n := rfl

/-- Signed log-likelihood `G(x)` of a `2 × 2` contingency table with parameters `(N, r, n)`. -/
noncomputable def signedLogLikelihood2x2 (N r n x : ℕ) : ℝ :=
  let I := empiricalMutualInfo (table2x2 N r n x)
  if (x : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) then
    -Real.sqrt (2 * (N : ℝ) * I)
  else
    Real.sqrt (2 * (N : ℝ) * I)

lemma signedLogLikelihood2x2_def (N r n x : ℕ) :
    signedLogLikelihood2x2 N r n x =
      let I := empiricalMutualInfo (table2x2 N r n x)
      if (x : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) then
        -Real.sqrt (2 * (N : ℝ) * I)
      else
        Real.sqrt (2 * (N : ℝ) * I) := rfl

/-- Signed Pearson `χ` statistic of a `2 × 2` contingency table with parameters `(N, r, n)`. -/
noncomputable def signedChi2x2 (N r n x : ℕ) : ℝ :=
  let c2 := pearsonChiSq (table2x2 N r n x)
  if (x : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) then
    -Real.sqrt c2
  else
    Real.sqrt c2

lemma signedChi2x2_def (N r n x : ℕ) :
    signedChi2x2 N r n x =
      let c2 := pearsonChiSq (table2x2 N r n x)
      if (x : ℝ) < (n : ℝ) * (r : ℝ) / (N : ℝ) then
        -Real.sqrt c2
      else
        Real.sqrt c2 := rfl

/-- Harremoës' Hypergeometric Intersection Conjecture (`arXiv:1402.0092v1`, Conjecture 3): for every
non-degenerate `2 × 2` contingency table with parameters `(N, r, n)` and every integer `x` in the
hypergeometric support, `Pr(X < x) < Φ(G(x)) < Pr(X ≤ x)`. -/
def hypergeometricIntersectionConjecture : Prop :=
  ∀ (N r n x : ℕ), 0 < N → 0 < r → r < N → 0 < n → n < N →
    r + n - N ≤ x → x ≤ min r n →
      (TauCeti.Probability.hypergeometricMeasure N r n).real {j | j < x} <
        Phi (signedLogLikelihood2x2 N r n x) ∧
      Phi (signedLogLikelihood2x2 N r n x) <
        (TauCeti.Probability.hypergeometricMeasure N r n).real {j | j ≤ x}

lemma hypergeometricIntersectionConjecture_def :
    hypergeometricIntersectionConjecture ↔
      ∀ (N r n x : ℕ), 0 < N → 0 < r → r < N → 0 < n → n < N →
        r + n - N ≤ x → x ≤ min r n →
          (TauCeti.Probability.hypergeometricMeasure N r n).real {j | j < x} <
            Phi (signedLogLikelihood2x2 N r n x) ∧
          Phi (signedLogLikelihood2x2 N r n x) <
            (TauCeti.Probability.hypergeometricMeasure N r n).real {j | j ≤ x} :=
  Iff.rfl

/-! ### Exponential Families and Waiting-Time Signed Log-Likelihoods -/

/-- Element `P_β` of the 1-dimensional natural exponential family generated by `P₀ : Measure ℝ`,
with density proportional to `exp(β * x)`. -/
noncomputable def expFamilyMember (P₀ : Measure ℝ) (β : ℝ) : Measure ℝ :=
  P₀.tilted (fun x ↦ β * x)

lemma expFamilyMember_def (P₀ : Measure ℝ) (β : ℝ) :
    expFamilyMember P₀ β = P₀.tilted (fun x ↦ β * x) := rfl

/-- Signed log-likelihood `G(x)` for a 1-dimensional exponential family parameterized by mean `μ`,
given maximum-likelihood canonical parameter map `βHat : ℝ → ℝ` and null mean `μ₀`. -/
noncomputable def expFamilySignedLogLik (P₀ : Measure ℝ) (βHat : ℝ → ℝ) (x μ₀ : ℝ) : ℝ :=
  let D := (InformationTheory.klDiv
    (expFamilyMember P₀ (βHat x)) (expFamilyMember P₀ (βHat μ₀))).toReal
  if x < μ₀ then -Real.sqrt (2 * D) else Real.sqrt (2 * D)

lemma expFamilySignedLogLik_def (P₀ : Measure ℝ) (βHat : ℝ → ℝ) (x μ₀ : ℝ) :
    expFamilySignedLogLik P₀ βHat x μ₀ =
      let D := (InformationTheory.klDiv
        (expFamilyMember P₀ (βHat x)) (expFamilyMember P₀ (βHat μ₀))).toReal
      if x < μ₀ then -Real.sqrt (2 * D) else Real.sqrt (2 * D) := rfl

/-- Signed log-likelihood `G_{nb(p, l)}(k)` for the negative binomial distribution `nb(p, l)`
with failure count `k`, success count `l > 0`, and success probability `p ∈ (0, 1)`. -/
noncomputable def negBinSignedLogLik (l p : ℝ) (k : ℕ) : ℝ :=
  let pHat := l / ((k : ℝ) + l)
  let D := (l / pHat) *
    (pHat * Real.log (pHat / p) + (1 - pHat) * Real.log ((1 - pHat) / (1 - p)))
  if (k : ℝ) < l * (1 - p) / p then -Real.sqrt (2 * D) else Real.sqrt (2 * D)

lemma negBinSignedLogLik_def (l p : ℝ) (k : ℕ) :
    negBinSignedLogLik l p k =
      let pHat := l / ((k : ℝ) + l)
      let D := (l / pHat) *
        (pHat * Real.log (pHat / p) + (1 - pHat) * Real.log ((1 - pHat) / (1 - p)))
      if (k : ℝ) < l * (1 - p) / p then -Real.sqrt (2 * D) else Real.sqrt (2 * D) := rfl

/-- Signed log-likelihood `G_Γ(x)` for the Gamma distribution `Γ(a, r)` with shape `a > 0`,
rate `r > 0` (mean `a / r`), and `x > 0`. -/
noncomputable def gammaSignedLogLik (a r x : ℝ) : ℝ :=
  let u := r * x / a
  let D := a * (u - 1 - Real.log u)
  if x < a / r then -Real.sqrt (2 * D) else Real.sqrt (2 * D)

lemma gammaSignedLogLik_def (a r x : ℝ) :
    gammaSignedLogLik a r x =
      let u := r * x / a
      let D := a * (u - 1 - Real.log u)
      if x < a / r then -Real.sqrt (2 * D) else Real.sqrt (2 * D) := rfl

/-- Signed log-likelihood `G_{IG(μ, λ)}(x)` for the inverse Gaussian distribution `IG(μ, λ)`
with mean `μ > 0`, shape `λ > 0`, and `x > 0`. -/
noncomputable def inverseGaussianSignedLogLik (μ lam x : ℝ) : ℝ :=
  Real.sqrt lam * (x - μ) / (Real.sqrt x * μ)

lemma inverseGaussianSignedLogLik_def (μ lam x : ℝ) :
    inverseGaussianSignedLogLik μ lam x = Real.sqrt lam * (x - μ) / (Real.sqrt x * μ) := rfl

/-- Signed log-likelihood `G_{bin(n, p)}(k)` for the binomial distribution `Bin(n, p)` at count
`k ∈ {0, ..., n}`. -/
noncomputable def binomialSignedLogLik (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  let D := (n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) p
  if (k : ℝ) < (n : ℝ) * p then -Real.sqrt (2 * D) else Real.sqrt (2 * D)

lemma binomialSignedLogLik_def (n : ℕ) (p : ℝ) (k : ℕ) :
    binomialSignedLogLik n p k =
      let D := (n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) p
      if (k : ℝ) < (n : ℝ) * p then -Real.sqrt (2 * D) else Real.sqrt (2 * D) := rfl

/-- Signed log-likelihood `G_{Pois(r)}(k)` for the Poisson distribution `Pois(r)` with mean `r > 0`
at count `k ∈ ℕ`. -/
noncomputable def poissonSignedLogLik (r : ℝ) (k : ℕ) : ℝ :=
  let D := (k : ℝ) * Real.log ((k : ℝ) / r) - (k : ℝ) + r
  if (k : ℝ) < r then -Real.sqrt (2 * D) else Real.sqrt (2 * D)

lemma poissonSignedLogLik_def (r : ℝ) (k : ℕ) :
    poissonSignedLogLik r k =
      let D := (k : ℝ) * Real.log ((k : ℝ) / r) - (k : ℝ) + r
      if (k : ℝ) < r then -Real.sqrt (2 * D) else Real.sqrt (2 * D) := rfl

end

end Papers.arxiv_1402_0092
