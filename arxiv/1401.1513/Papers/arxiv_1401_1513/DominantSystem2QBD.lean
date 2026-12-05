module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim G. Seddik, "On the Stability of
   Random Multiple Access with Feedback Exploitation and Queue Priority", arXiv:1401.1513 (v1),
   https://arxiv.org/abs/1401.1513. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Papers.arxiv_1401_1513.DominantSystem2Chain
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Dominant System 2: QBD Spectral Analysis, Stationary Law, and `Q₁` Service Rate

This module formalizes Appendix B of Seddik (2014), `arXiv:1401.1513v1`, analyzing
the homogeneous discrete-time quasi-birth-and-death (QBD) Markov chain `dom2Q2Kernel` of `Q₂` in
Dominant System 2 via Neuts' matrix-geometric method (note that `paper.tex:557` executes
`\setcounter{equation}{40}`, producing a second occurrence of compiled Eqs. (41)–(43) before
continuing to Eqs. (44)–(50)).

## Main declarations

* `Papers.«arxiv-1401.1513».qbdB`, `qbdA₀`, `qbdA₁`, `qbdA₂`, `qbdA₂Paper`, `qbdR`,
  `qbdB_add_qbdA₂_colZeroSum`, `qbdB_add_qbdA₂_colOneSum`, `qbdB_add_qbdA₂_colOne_ne_one`,
  `qbd_matrix_quadratic`, `qbd_matrix_quadratic_transpose`, `qbdB_mulVec_add_qbdA₀_mulVec`:
  `2 × 2` QBD level transition blocks and explicit rate matrix `R` (Eq. (43) [2nd]).
* `Papers.«arxiv-1401.1513».qbdDiscriminant`, `qbdSpectralRadiusFormula`,
  `realSpectralRadius_qbdR_eq`, `qbdSpectralRadiusFormula_lt_one_iff`: Perron–Frobenius spectral
  radius `sp(R)` (Eq. (45)) and stability threshold `λ₂ < p₂(1 - p₁)/(1 + p₁ p₂)` (Eq. (46)).
* `Papers.«arxiv-1401.1513».qbdOneSubRInv`, `hasSum_qbdR_pow`, `dom2Pi0'`, `dom2Pi0'_pos_iff`,
  `dom2Pi'`, `dom2Eps'`, `hasSum_dom2Q2Stationary`, `tsum_dom2Q2Stationary_mul_transition`,
  `invariant_dom2Q2Kernel`, `dom2Eps'_two_eq`, `dom2Q1ServiceStep`,
  `sum_dom2SlotStep_q1_departure_eq_dom2Q1ServiceStep`, `dom2ServiceRate1`,
  `hasSum_dom2ServiceRate1`, `hasSum_dom2Q2Stationary_mul_dom2Q1ServiceStep`: Neumann series,
  matrix-geometric stationary distribution (Eq. (48)), one-slot `Q₁` service bridge, and
  stationary `Q₁` service rate `μ₁'` (Eq. (49)).
* `Papers.«arxiv-1401.1513».exists_nontrivial_dom2QBD`: unconditional non-degenerate parameter
  witness for spectral radius, stationary invariance, and the `Q₁` service rate.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Appendix B, QBD blocks, Fig. 7, Eq. (36), and Eq. (43) [2nd]:
  `qbdB`, `qbdA₀`, `qbdA₁`, `qbdA₂`, `qbdA₂Paper`, `qbdB_add_qbdA₂_colOneSum`, `qbdR`,
  `qbd_matrix_quadratic`.
* Eqs. (41) [2nd], (44)–(50): `qbdSpectralRadiusFormula`,
  `realSpectralRadius_qbdR_eq`, `qbdSpectralRadiusFormula_lt_one_iff`, `qbdOneSubRInv`,
  `hasSum_qbdR_pow`, `dom2Pi0'`, `dom2Pi0'_pos_iff`, `dom2Pi'`, `dom2Eps'`, `dom2Eps'_two_eq`,
  `dom2Q2StationaryMeasure`, `invariant_dom2Q2Kernel`, `dom2Q1ServiceStep`,
  `sum_dom2SlotStep_q1_departure_eq_dom2Q1ServiceStep`, `dom2ServiceRate1`,
  `hasSum_dom2ServiceRate1`, `hasSum_dom2Q2Stationary_mul_dom2Q1ServiceStep`.

## Formalization notes

* **Boundary block $\mathbf{B}$ and Fig. 7 (`paper.tex:461-486`,
  `arXiv:1401.1513v1`)**: The paper sets $B_{0,1} = 0$, so column `1` of $\mathbf{B} + \mathbf{A}_2$
  sums to $\lambda_2$ rather than `1` when $\lambda_2 < 1$ (`qbdB_add_qbdA₂_colOneSum`,
  `qbdB_add_qbdA₂_colOne_ne_one`). By contrast, `dom2Q2Transition` out of
  $0_{\mathrm{OFF}} = \langle 0, \mathrm{retransmit}\rangle$ includes the $(1 - \lambda_2)$
  transition to $0_{\mathrm{ON}}$ and sums to `1`. Stationary balance is unaffected because
  $0_{\mathrm{OFF}}$ has no incoming transitions and $\epsilon'_0 = 0$.
* **Block matrix $\mathbf{A}_2$ (`paper.tex:473-475`, `arXiv:1401.1513v1`)**: The printed block
  `qbdA₂Paper` has $\lambda_2$ at both $(1,1)$ and $(2,2)$, which does not preserve column
  stochasticity of $\mathbf{A}_0 + \mathbf{A}_1 + \mathbf{A}_2$ (`qbdA₂Paper_not_colStochastic`).
  From Section III-B (`paper.tex:129`) and column stochasticity, the $(1,1)$ entry is
  $\lambda_2(1 - p_2)$ and the $(2,2)$ entry is $0$ (`qbdA₂`, `qbdA₀_add_qbdA₁_add_qbdA₂_colSum`).
* **QBD quadratic equation (`paper.tex:495-497`, `arXiv:1401.1513v1`, Eq. (36))**: Because
  $\mathbf{v}'_k = [\pi'_k\ \epsilon'_k]^T = \mathbf{R}^k \mathbf{v}'_0$ is a column vector with
  $\mathbf{v} = \mathbf{\Phi}\mathbf{v}$, the level-$k$ balance equation yields
  $\mathbf{A}_2 + (\mathbf{A}_1 - \mathbf{I}_2)\mathbf{R} + \mathbf{A}_0\mathbf{R}^2 = \mathbf{0}$
  (and its transpose $\mathbf{A}_2^\top + \mathbf{R}^\top(\mathbf{A}_1^\top - \mathbf{I}_2) +
  (\mathbf{R}^\top)^2\mathbf{A}_0^\top = \mathbf{0}$; `qbd_matrix_quadratic`,
  `qbd_matrix_quadratic_transpose`), whereas the printed form
  $\mathbf{A}_0 + \mathbf{R}(\mathbf{A}_1 - \mathbf{I}_2) + \mathbf{R}^2\mathbf{A}_2 = \mathbf{0}$
  does not vanish for `qbdR` (`qbd_matrix_quadratic_printed_counterexample`).
* **Eq. (41) [2nd] (`paper.tex:558-560`, `arXiv:1401.1513v1`)**: The printed right-hand side reads
  $r_{21}\pi'_1 + r_{22}\epsilon'_2$ rather than $r_{21}\pi'_1 + r_{22}\epsilon'_1$
  (`dom2Eps'_two_eq`, `dom2Eps'_two_printed_counterexample`).
* **Eq. (49) (`paper.tex:605-612`, `arXiv:1401.1513v1`)**: The first line (`paper.tex:607`) prints
  the sums starting at $k = 2$ rather than $k = 1$
  (`hasSum_dom2ServiceRate1_printed_counterexample`), while the second line (`paper.tex:608`) uses
  the matching lower index $k = 1$ (`hasSum_dom2ServiceRate1`).
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology unitInterval

/-! ### 1. QBD block matrices and rate matrix `R` in Appendix B -/

/-- Boundary level-`0` QBD block $\mathbf{B}$ in Appendix B (`paper.tex`, line 461). -/
def qbdB (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 - lam2) + lam2 * (1 - p1) * p2 else 0

@[simp] lemma qbdB_apply (lam2 p1 p2 : ℝ) (i j : Fin 2) :
    qbdB lam2 p1 p2 i j = if i = 0 ∧ j = 0 then (1 - lam2) + lam2 * (1 - p1) * p2 else 0 := rfl

/-- Downward-level QBD block $\mathbf{A}_0$ (`(k+1) → k`) in Appendix B (`paper.tex`, line 465). -/
def qbdA₀ (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 - lam2) * (1 - p1) * p2 else 0

@[simp] lemma qbdA₀_apply (lam2 p1 p2 : ℝ) (i j : Fin 2) :
    qbdA₀ lam2 p1 p2 i j = if i = 0 ∧ j = 0 then (1 - lam2) * (1 - p1) * p2 else 0 := rfl

/-- Same-level QBD block $\mathbf{A}_1$ (`k → k`, `k ≥ 1`) in Appendix B (`paper.tex`, line 469). -/
def qbdA₁ (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => lam2 * p2 * (1 - p1) + (1 - lam2) * (1 - p2)
    | 0, 1 => 1 - lam2 | 1, 0 => (1 - lam2) * p1 * p2 | _, _ => 0

@[simp] lemma qbdA₁_apply_00 (lam2 p1 p2 : ℝ) :
    qbdA₁ lam2 p1 p2 0 0 = lam2 * p2 * (1 - p1) + (1 - lam2) * (1 - p2) := rfl
@[simp] lemma qbdA₁_apply_01 (lam2 p1 p2 : ℝ) : qbdA₁ lam2 p1 p2 0 1 = 1 - lam2 := rfl
@[simp] lemma qbdA₁_apply_10 (lam2 p1 p2 : ℝ) : qbdA₁ lam2 p1 p2 1 0 = (1 - lam2) * p1 * p2 := rfl
@[simp] lemma qbdA₁_apply_11 (lam2 p1 p2 : ℝ) : qbdA₁ lam2 p1 p2 1 1 = 0 := rfl

/-- Corrected upward-level QBD block $\mathbf{A}_2$ (`k → k+1`) matching Section III-B, Fig. 3,
and column stochasticity of $\mathbf{A}_0 + \mathbf{A}_1 + \mathbf{A}_2$. -/
def qbdA₂ (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => lam2 * (1 - p2) | 0, 1 => lam2 | 1, 0 => lam2 * p1 * p2 | _, _ => 0

@[simp] lemma qbdA₂_apply_00 (lam2 p1 p2 : ℝ) : qbdA₂ lam2 p1 p2 0 0 = lam2 * (1 - p2) := rfl
@[simp] lemma qbdA₂_apply_01 (lam2 p1 p2 : ℝ) : qbdA₂ lam2 p1 p2 0 1 = lam2 := rfl
@[simp] lemma qbdA₂_apply_10 (lam2 p1 p2 : ℝ) : qbdA₂ lam2 p1 p2 1 0 = lam2 * p1 * p2 := rfl
@[simp] lemma qbdA₂_apply_11 (lam2 p1 p2 : ℝ) : qbdA₂ lam2 p1 p2 1 1 = 0 := rfl

/-- Literal matrix $\mathbf{A}_2$ printed in `paper.tex` lines 473–475 (containing typos
`λ₂` instead of `λ₂(1 - p₂)` at `(0,0)` and `λ₂` instead of `0` at `(1,1)`). -/
def qbdA₂Paper (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => lam2 | 0, 1 => lam2 | 1, 0 => lam2 * p1 * p2 | _, _ => lam2

/-- Counterexample showing the literal printed block `qbdA₂Paper` in `paper.tex` lines 473–475
violates column stochasticity of `qbdA₀ + qbdA₁ + qbdA₂Paper` at both columns for subcritical
parameters $(\lambda_2, p_1, p_2) = (1/8, 1/2, 1/2)$ (`1/8 < 1/5`). -/
theorem qbdA₂Paper_not_colStochastic (j : Fin 2) :
    ∑ i : Fin 2, (qbdA₀ (1 / 8) (1 / 2) (1 / 2) + qbdA₁ (1 / 8) (1 / 2) (1 / 2) +
      qbdA₂Paper (1 / 8) (1 / 2) (1 / 2)) i j ≠ 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two, qbdA₂Paper]; norm_num

/-- Column stochasticity: every column of $\mathbf{A}_0 + \mathbf{A}_1 + \mathbf{A}_2$
sums to `1`. -/
theorem qbdA₀_add_qbdA₁_add_qbdA₂_colSum (lam2 p1 p2 : ℝ) (j : Fin 2) :
    ∑ i : Fin 2, (qbdA₀ lam2 p1 p2 + qbdA₁ lam2 p1 p2 + qbdA₂ lam2 p1 p2) i j = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two]
  ring

/-- Boundary column `0` stochasticity: column `0` of $\mathbf{B} + \mathbf{A}_2$ sums to `1`. -/
theorem qbdB_add_qbdA₂_colZeroSum (lam2 p1 p2 : ℝ) :
    ∑ i : Fin 2, (qbdB lam2 p1 p2 + qbdA₂ lam2 p1 p2) i 0 = 1 := by
  simp [Fin.sum_univ_two]; ring

/-- Boundary column `1` sum: for the paper's boundary block `qbdB` (`B_{0,1} = 0`,
`paper.tex:461-486`, Fig. 7), column `1` of $\mathbf{B} + \mathbf{A}_2$ sums to
$\lambda_2$, omitting the $(1 - \lambda_2)$ transition from $0_{\mathrm{OFF}}$ to $0_{\mathrm{ON}}$
present in `dom2Q2Transition`; stationary balance is unaffected because $\epsilon'_0 = 0$. -/
theorem qbdB_add_qbdA₂_colOneSum (lam2 p1 p2 : ℝ) :
    ∑ i : Fin 2, (qbdB lam2 p1 p2 + qbdA₂ lam2 p1 p2) i 1 = lam2 := by
  simp [Fin.sum_univ_two]

/-- For $\lambda_2 < 1$, column `1` of $\mathbf{B} + \mathbf{A}_2$ does not sum to `1`
(unlike `dom2Q2Transition` out of $\langle 0, \mathrm{retransmit}\rangle$, which sums to `1`). -/
theorem qbdB_add_qbdA₂_colOne_ne_one {lam2 : ℝ} (hl1 : lam2 < 1) (p1 p2 : ℝ) :
    ∑ i : Fin 2, (qbdB lam2 p1 p2 + qbdA₂ lam2 p1 p2) i 1 ≠ 1 := by
  rw [qbdB_add_qbdA₂_colOneSum]
  exact hl1.ne

/-- Explicit `2 × 2` QBD rate matrix $\mathbf{R}$ (Eq. (43) [2nd], `paper.tex:567-571`). -/
noncomputable def qbdR (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => lam2 * (1 - p2 + p1 * p2) / ((1 - lam2) * (1 - p1) * p2)
    | 0, 1 => lam2 / ((1 - lam2) * (1 - p1) * p2)
    | 1, 0 => lam2 * p1 / (1 - p1)
    | _, _ => lam2 * p1 / (1 - p1)

@[simp] lemma qbdR_apply_00 (lam2 p1 p2 : ℝ) :
    qbdR lam2 p1 p2 0 0 = lam2 * (1 - p2 + p1 * p2) / ((1 - lam2) * (1 - p1) * p2) := rfl
@[simp] lemma qbdR_apply_01 (lam2 p1 p2 : ℝ) :
    qbdR lam2 p1 p2 0 1 = lam2 / ((1 - lam2) * (1 - p1) * p2) := rfl
@[simp] lemma qbdR_apply_10 (lam2 p1 p2 : ℝ) : qbdR lam2 p1 p2 1 0 = lam2 * p1 / (1 - p1) := rfl
@[simp] lemma qbdR_apply_11 (lam2 p1 p2 : ℝ) : qbdR lam2 p1 p2 1 1 = lam2 * p1 / (1 - p1) := rfl

theorem qbdR_nonneg {lam2 p1 p2 : ℝ}
    (hl0 : 0 ≤ lam2) (hl1 : lam2 < 1) (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1) :
    ∀ i j : Fin 2, 0 ≤ qbdR lam2 p1 p2 i j := by
  have h1p : 0 < 1 - p1 := sub_pos.mpr hp1_1
  have hden : 0 < (1 - lam2) * (1 - p1) * p2 := mul_pos (mul_pos (sub_pos.mpr hl1) h1p) hp2_0
  have hnum : 0 ≤ 1 - p2 + p1 * p2 := by nlinarith
  intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    qbdR_apply_00, qbdR_apply_01, qbdR_apply_10, qbdR_apply_11]
  · exact div_nonneg (mul_nonneg hl0 hnum) hden.le
  · exact div_nonneg hl0 hden.le
  · exact div_nonneg (mul_nonneg hl0 hp1_0) h1p.le
  · exact div_nonneg (mul_nonneg hl0 hp1_0) h1p.le

theorem qbdR_pos {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1) :
    ∀ i j : Fin 2, 0 < qbdR lam2 p1 p2 i j := by
  have h1p : 0 < 1 - p1 := sub_pos.mpr hp1_1
  have hden : 0 < (1 - lam2) * (1 - p1) * p2 := mul_pos (mul_pos (sub_pos.mpr hl1) h1p) hp2_0
  have hnum : 0 < 1 - p2 + p1 * p2 := by nlinarith
  intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    qbdR_apply_00, qbdR_apply_01, qbdR_apply_10, qbdR_apply_11]
  · exact div_pos (mul_pos hl0 hnum) hden
  · exact div_pos hl0 hden
  · exact div_pos (mul_pos hl0 hp1_0) h1p
  · exact div_pos (mul_pos hl0 hp1_0) h1p

/-- **Column-vector QBD matrix quadratic equation** (Eq. (36), corrected for column vectors):
$\mathbf{A}_2 + (\mathbf{A}_1 - \mathbf{I}_2) \mathbf{R} + \mathbf{A}_0 \mathbf{R}^2 =
\mathbf{0}$. -/
theorem qbd_matrix_quadratic {lam2 p1 p2 : ℝ}
    (hl1 : lam2 ≠ 1) (hp1 : p1 ≠ 1) (hp2 : p2 ≠ 0) :
    qbdA₂ lam2 p1 p2 + (qbdA₁ lam2 p1 p2 - 1) * qbdR lam2 p1 p2 +
      qbdA₀ lam2 p1 p2 * qbdR lam2 p1 p2 ^ 2 = 0 := by
  have h1l : 1 - lam2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have h1p : 1 - p1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.zero_apply, sq, Fin.sum_univ_two, qbdA₀_apply, qbdA₁_apply_00,
      qbdA₁_apply_01, qbdA₁_apply_10, qbdA₁_apply_11, qbdA₂_apply_00, qbdA₂_apply_01,
      qbdA₂_apply_10, qbdA₂_apply_11, qbdR_apply_00, qbdR_apply_01, qbdR_apply_10, qbdR_apply_11,
      and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and] <;>
    field_simp [h1l, h1p, hp2] <;> ring

/-- **Row-vector QBD matrix quadratic equation** (transpose form):
$\mathbf{A}_2^\top + \mathbf{R}^\top (\mathbf{A}_1^\top - \mathbf{I}_2) + (\mathbf{R}^\top)^2
\mathbf{A}_0^\top = \mathbf{0}$. -/
theorem qbd_matrix_quadratic_transpose {lam2 p1 p2 : ℝ}
    (hl1 : lam2 ≠ 1) (hp1 : p1 ≠ 1) (hp2 : p2 ≠ 0) :
    (qbdA₂ lam2 p1 p2)ᵀ + (qbdR lam2 p1 p2)ᵀ * ((qbdA₁ lam2 p1 p2)ᵀ - 1) +
      ((qbdR lam2 p1 p2)ᵀ) ^ 2 * (qbdA₀ lam2 p1 p2)ᵀ = 0 := by
  rw [← transpose_inj]
  simp only [transpose_add, transpose_mul, transpose_sub, transpose_one, transpose_pow,
    transpose_transpose, transpose_zero]
  exact qbd_matrix_quadratic hl1 hp1 hp2

/-- Counterexample showing the printed Eq. (36) in `paper.tex:495-497`
($\mathbf{A}_0 + \mathbf{R}(\mathbf{A}_1 - \mathbf{I}_2) + \mathbf{R}^2 \mathbf{A}_2 = \mathbf{0}$)
fails for `qbdR` at subcritical parameters $(\lambda_2, p_1, p_2) = (1/8, 1/2, 1/2)$ (`1/8 < 1/5`,
even using corrected `qbdA₂`). -/
theorem qbd_matrix_quadratic_printed_counterexample :
    qbdA₀ (1 / 8) (1 / 2) (1 / 2) + qbdR (1 / 8) (1 / 2) (1 / 2) *
        (qbdA₁ (1 / 8) (1 / 2) (1 / 2) - 1) +
      qbdR (1 / 8) (1 / 2) (1 / 2) ^ 2 * qbdA₂ (1 / 8) (1 / 2) (1 / 2) ≠ 0 := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, sq, Fin.sum_univ_two] at h10
  norm_num at h10

/-- Boundary unit column vector $e_0 = [1, 0]^T$. -/
def qbdUnitVec0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

@[simp] lemma qbdUnitVec0_zero : qbdUnitVec0 0 = 1 := rfl
@[simp] lemma qbdUnitVec0_one : qbdUnitVec0 1 = 0 := rfl

/-- Boundary balance identity $\mathbf{B} e_0 + \mathbf{A}_0 (\mathbf{R} e_0) = e_0$. -/
theorem qbdB_mulVec_add_qbdA₀_mulVec {lam2 p1 p2 : ℝ}
    (hl1 : lam2 ≠ 1) (hp1 : p1 ≠ 1) (hp2 : p2 ≠ 0) :
    qbdB lam2 p1 p2 *ᵥ qbdUnitVec0 + qbdA₀ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 *ᵥ qbdUnitVec0) =
      qbdUnitVec0 := by
  have h1l : 1 - lam2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have h1p : 1 - p1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      qbdB_apply, qbdA₀_apply, qbdR_apply_00, qbdR_apply_10, qbdUnitVec0_zero, qbdUnitVec0_one,
      and_self, ↓reduceIte, one_ne_zero, and_false, false_and] <;>
    field_simp [h1l, h1p, hp2] <;> ring

/-! ### 2. Perron–Frobenius spectral radius (Eq. (45)), Neumann series, and `μ₁'` (Eq. (49)) -/

/-- Polynomial discriminant inside the square root of Eq. (45) (`paper.tex:581`). -/
def qbdDiscriminant (lam2 p1 p2 : ℝ) : ℝ :=
  1 - 2 * p2 + p2 ^ 2 + 4 * p1 * p2 - 2 * lam2 * p1 * p2 -
    2 * lam2 * p1 * p2 ^ 2 + lam2 ^ 2 * p1 ^ 2 * p2 ^ 2

lemma qbdDiscriminant_eq (lam2 p1 p2 : ℝ) :
    qbdDiscriminant lam2 p1 p2 =
      (1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2) ^ 2 + 4 * (1 - lam2) * (1 - p1) * p1 * p2 ^ 2 := by
  dsimp only [qbdDiscriminant]; ring

theorem qbdDiscriminant_pos {lam2 p1 p2 : ℝ}
    (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2) :
    0 < qbdDiscriminant lam2 p1 p2 := by
  rw [qbdDiscriminant_eq]
  have hsq : 0 ≤ (1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2) ^ 2 := sq_nonneg _
  have hpos : 0 < 4 * (1 - lam2) * (1 - p1) * p1 * p2 ^ 2 := by
    have := sub_pos.mpr hl1; have := sub_pos.mpr hp1_1; positivity
  linarith

/-- Closed-form spectral radius $\mathbf{sp}(\mathbf{R})$ (Eq. (45), `paper.tex:581`). -/
noncomputable def qbdSpectralRadiusFormula (lam2 p1 p2 : ℝ) : ℝ :=
  lam2 * (1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2 + Real.sqrt (qbdDiscriminant lam2 p1 p2)) /
    (2 * p2 * (1 - lam2 - p1 + lam2 * p1))

lemma qbdSpectralRadiusFormula_def (lam2 p1 p2 : ℝ) :
    qbdSpectralRadiusFormula lam2 p1 p2 =
      lam2 * (1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2 + Real.sqrt (qbdDiscriminant lam2 p1 p2)) /
        (2 * p2 * (1 - lam2 - p1 + lam2 * p1)) := rfl

/-- Explicit right eigenvector $v = [\rho - c,\ c]^T$ of $\mathbf{R}$ with $c = \lambda_2 p_1 /
(1 - p_1)$ and $\rho = \mathbf{sp}(\mathbf{R})$. -/
noncomputable def qbdEigenvector (lam2 p1 p2 : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then qbdSpectralRadiusFormula lam2 p1 p2 - lam2 * p1 / (1 - p1)
    else lam2 * p1 / (1 - p1)

@[simp] lemma qbdEigenvector_zero (lam2 p1 p2 : ℝ) :
    qbdEigenvector lam2 p1 p2 0 = qbdSpectralRadiusFormula lam2 p1 p2 - lam2 * p1 / (1 - p1) := rfl
@[simp] lemma qbdEigenvector_one (lam2 p1 p2 : ℝ) :
    qbdEigenvector lam2 p1 p2 1 = lam2 * p1 / (1 - p1) := rfl

theorem qbdEigenvector_pos {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1) :
    ∀ i : Fin 2, 0 < qbdEigenvector lam2 p1 p2 i := by
  have h1l : 0 < 1 - lam2 := sub_pos.mpr hl1
  have h1p : 0 < 1 - p1 := sub_pos.mpr hp1_1
  have hfac : 1 - lam2 - p1 + lam2 * p1 = (1 - lam2) * (1 - p1) := by ring
  have hden2 : 0 < 2 * p2 * (1 - lam2 - p1 + lam2 * p1) := by rw [hfac]; positivity
  have hdisc := qbdDiscriminant_pos hl1 hp1_0 hp1_1 hp2_0
  have hsqrt_sq : Real.sqrt (qbdDiscriminant lam2 p1 p2) ^ 2 = qbdDiscriminant lam2 p1 p2 :=
    Real.sq_sqrt hdisc.le
  set B := 1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2
  set S := Real.sqrt (qbdDiscriminant lam2 p1 p2)
  set A := 1 - p2 + lam2 * p1 * p2
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hdisc
  have hdiff_sq : S ^ 2 - A ^ 2 = 4 * (1 - lam2) * p1 * p2 := by
    dsimp only [S]; rw [hsqrt_sq]; dsimp only [qbdDiscriminant, A]; ring
  have hA_lt_S : -A < S := by nlinarith [mul_pos (mul_pos h1l hp1_0) hp2_0]
  have h0_pos : 0 < qbdEigenvector lam2 p1 p2 0 := by
    rw [qbdEigenvector_zero, qbdSpectralRadiusFormula_def]
    have hsub : lam2 * (B + S) / (2 * p2 * (1 - lam2 - p1 + lam2 * p1)) - lam2 * p1 / (1 - p1) =
        lam2 * (A + S) / (2 * p2 * (1 - lam2 - p1 + lam2 * p1)) := by
      dsimp only [B, A]; field_simp [h1l.ne', h1p.ne', hp2_0.ne', hfac]; ring
    rw [hsub]; exact div_pos (mul_pos hl0 (by linarith)) hden2
  intro i; fin_cases i
  · exact h0_pos
  · exact div_pos (mul_pos hl0 hp1_0) h1p

theorem qbdR_mulVec_qbdEigenvector {lam2 p1 p2 : ℝ}
    (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2) :
    qbdR lam2 p1 p2 *ᵥ qbdEigenvector lam2 p1 p2 =
      qbdSpectralRadiusFormula lam2 p1 p2 • qbdEigenvector lam2 p1 p2 := by
  have h1l : 1 - lam2 ≠ 0 := (sub_pos.mpr hl1).ne'
  have h1p : 1 - p1 ≠ 0 := (sub_pos.mpr hp1_1).ne'
  have hfac : 1 - lam2 - p1 + lam2 * p1 = (1 - lam2) * (1 - p1) := by ring
  have hdisc := qbdDiscriminant_pos hl1 hp1_0 hp1_1 hp2_0
  have hsqrt_sq : Real.sqrt (qbdDiscriminant lam2 p1 p2) ^ 2 = qbdDiscriminant lam2 p1 p2 :=
    Real.sq_sqrt hdisc.le
  ext i; fin_cases i
  · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, qbdR_apply_00,
      qbdR_apply_01, qbdEigenvector_zero, qbdEigenvector_one, Pi.smul_apply, smul_eq_mul,
      qbdSpectralRadiusFormula_def]
    rw [hfac]; field_simp [h1l, h1p, hp2_0.ne']
    ring_nf; rw [hsqrt_sq]; dsimp only [qbdDiscriminant]; ring
  · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, qbdR_apply_10,
      qbdR_apply_11, qbdEigenvector_zero, qbdEigenvector_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Perron–Frobenius spectral radius of `qbdR`**: for `λ₂ ∈ (0, 1)`, `p₁ ∈ (0, 1)`,
`p₂ ∈ (0, 1]`, `realSpectralRadius (qbdR lam2 p1 p2)` equals
`qbdSpectralRadiusFormula lam2 p1 p2` (Eq. (45)). -/
theorem realSpectralRadius_qbdR_eq {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1) :
    (qbdR lam2 p1 p2).realSpectralRadius = qbdSpectralRadiusFormula lam2 p1 p2 := by
  have hv_pos := qbdEigenvector_pos hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1
  have hsp := Matrix.spectralRadius_eq_of_mulVec_eq_smul
    (qbdR_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 hp2_1)
    hv_pos (qbdR_mulVec_qbdEigenvector hl1 hp1_0 hp1_1 hp2_0)
  have hρ_nn : 0 ≤ qbdSpectralRadiusFormula lam2 p1 p2 := by
    have h0 := mulVec_pos (qbdR_pos hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1)
      (fun i ↦ (hv_pos i).le) (fun h ↦ (hv_pos 0).ne' (congrFun h 0)) 0
    rw [qbdR_mulVec_qbdEigenvector hl1 hp1_0 hp1_1 hp2_0, Pi.smul_apply, smul_eq_mul] at h0
    exact (pos_of_mul_pos_left h0 (hv_pos 0).le).le
  rw [Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ ((qbdR lam2 p1 p2).map Complex.ofReal)).toReal = _
  rw [hsp, ENNReal.toReal_ofReal hρ_nn]

/-- **Spectral radius stability equivalence** (`paper.tex`, line 589):
$\mathbf{sp}(\mathbf{R}) < 1 \iff \lambda_2 < \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$. -/
theorem qbdSpectralRadiusFormula_lt_one_iff {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1) :
    qbdSpectralRadiusFormula lam2 p1 p2 < 1 ↔ lam2 < p2 * (1 - p1) / (1 + p1 * p2) := by
  have h1l : 0 < 1 - lam2 := sub_pos.mpr hl1
  have h1p : 0 < 1 - p1 := sub_pos.mpr hp1_1
  have hfac : 1 - lam2 - p1 + lam2 * p1 = (1 - lam2) * (1 - p1) := by ring
  have hden_pos : 0 < 2 * p2 * (1 - lam2 - p1 + lam2 * p1) := by rw [hfac]; positivity
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  have hdisc := qbdDiscriminant_pos hl1 hp1_0 hp1_1 hp2_0
  have hsqrt_pos : 0 < Real.sqrt (qbdDiscriminant lam2 p1 p2) := Real.sqrt_pos.mpr hdisc
  have hsqrt_sq : Real.sqrt (qbdDiscriminant lam2 p1 p2) ^ 2 = qbdDiscriminant lam2 p1 p2 :=
    Real.sq_sqrt hdisc.le
  set B := lam2 * (1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2)
  set S := lam2 * Real.sqrt (qbdDiscriminant lam2 p1 p2)
  set D := 2 * p2 * (1 - lam2 - p1 + lam2 * p1)
  have hS_pos : 0 < S := mul_pos hl0 hsqrt_pos
  have hS_sq : S ^ 2 = B ^ 2 + 2 * D * lam2 ^ 2 * p1 * p2 := by
    dsimp only [S]; calc
      (lam2 * Real.sqrt (qbdDiscriminant lam2 p1 p2)) ^ 2
          = lam2 ^ 2 * Real.sqrt (qbdDiscriminant lam2 p1 p2) ^ 2 := by ring
      _ = lam2 ^ 2 * qbdDiscriminant lam2 p1 p2 := by rw [hsqrt_sq]
      _ = _ := by dsimp only [qbdDiscriminant, B, D]; ring
  have hlin : D * (D - 2 * B - 2 * lam2 ^ 2 * p1 * p2) =
      4 * p2 * (1 - lam2) * (1 - p1) * (p2 * (1 - p1) - lam2 * (1 + p1 * p2)) := by
    dsimp only [D, B]; ring
  rw [qbdSpectralRadiusFormula_def, div_lt_one hden_pos, lt_div_iff₀ h1p1p2]
  dsimp only [B, S, D]
  constructor
  · intro hlt
    have hDB : 0 < D - B := by dsimp only [D, B] at *; linarith
    have hsq : S ^ 2 < (D - B) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hS_pos, abs_of_pos hDB]; dsimp only [S, D, B]; linarith)
    have hpos1 : 0 < D * (D - 2 * B - 2 * lam2 ^ 2 * p1 * p2) := by nlinarith
    rw [hlin] at hpos1
    have hdiff : 0 < p2 * (1 - p1) - lam2 * (1 + p1 * p2) :=
      pos_of_mul_pos_right hpos1 (by positivity : 0 ≤ 4 * p2 * (1 - lam2) * (1 - p1))
    linarith
  · intro hlt
    have hdiff : 0 < p2 * (1 - p1) - lam2 * (1 + p1 * p2) := sub_pos.mpr hlt
    have hpos1 : 0 < D * (D - 2 * B - 2 * lam2 ^ 2 * p1 * p2) := by rw [hlin]; positivity
    have hpos2 : 0 < D - 2 * B - 2 * lam2 ^ 2 * p1 * p2 :=
      pos_of_mul_pos_right hpos1 hden_pos.le
    have hDB : 0 < D - B := by
      have hB_nn : 0 ≤ B := by
        have h1 : 0 ≤ 1 - p2 := sub_nonneg.mpr hp2_1
        have h2 : 0 ≤ p1 * p2 * (2 - lam2) := by nlinarith [hl1, hp1_0, hp2_0]
        have h3 : 0 ≤ 1 - p2 - lam2 * p1 * p2 + 2 * p1 * p2 := by linarith
        exact mul_nonneg hl0.le h3
      have hsq_nn : 0 ≤ 2 * lam2 ^ 2 * p1 * p2 := by positivity
      linarith
    have habs := sq_lt_sq.mp (by nlinarith : S ^ 2 < (D - B) ^ 2)
    rw [abs_of_pos hS_pos, abs_of_pos hDB] at habs
    dsimp only [S, D, B] at habs; linarith

/-- Empty-queue stationary probability $\pi'_0$ (Eq. (48), `paper.tex:599`). -/
noncomputable def dom2Pi0' (lam2 p1 p2 : ℝ) : ℝ :=
  (p2 - lam2 - p1 * p2 - lam2 * p1 * p2) / ((1 - lam2) * (1 - p1) * p2)

lemma dom2Pi0'_def (lam2 p1 p2 : ℝ) :
    dom2Pi0' lam2 p1 p2 =
      (p2 - lam2 - p1 * p2 - lam2 * p1 * p2) / ((1 - lam2) * (1 - p1) * p2) := rfl

theorem dom2Pi0'_pos {lam2 p1 p2 : ℝ}
    (hl1 : lam2 < 1) (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    0 < dom2Pi0' lam2 p1 p2 := by
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  have hnum : 0 < p2 - lam2 - p1 * p2 - lam2 * p1 * p2 := by
    have := (lt_div_iff₀ h1p1p2).mp hstab; linarith
  exact div_pos hnum (mul_pos (mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hp1_1)) hp2_0)

/-- Positivity equivalence for $\pi'_0$ (Eq. (48), `paper.tex:601`):
$\pi'_0 > 0 \iff \lambda_2 < p_2(1 - p_1)/(1 + p_1 p_2)$. -/
theorem dom2Pi0'_pos_iff {lam2 p1 p2 : ℝ}
    (hl1 : lam2 < 1) (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2) :
    0 < dom2Pi0' lam2 p1 p2 ↔ lam2 < p2 * (1 - p1) / (1 + p1 * p2) := by
  have hden : 0 < (1 - lam2) * (1 - p1) * p2 :=
    mul_pos (mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hp1_1)) hp2_0
  have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
  rw [dom2Pi0'_def, div_pos_iff_of_pos_right hden, lt_div_iff₀ h1p1p2]
  constructor <;> intro h <;> linarith

/-- Explicit inverse $(\mathbf{I}_2 - \mathbf{R})^{-1}$ of $\mathbf{I}_2 - \mathbf{R}$. -/
noncomputable def qbdOneSubRInv (lam2 p1 p2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (dom2Pi0' lam2 p1 p2)⁻¹ •
    Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 - qbdR lam2 p1 p2 1 1 | 0, 1 => qbdR lam2 p1 p2 0 1
      | 1, 0 => qbdR lam2 p1 p2 1 0 | _, _ => 1 - qbdR lam2 p1 p2 0 0

/-- Multiplicative inverse identity $(\mathbf{I}_2 - \mathbf{R}) (\mathbf{I}_2 - \mathbf{R})^{-1}
= \mathbf{I}_2$. -/
theorem one_sub_qbdR_mul_qbdOneSubRInv {lam2 p1 p2 : ℝ}
    (hl1 : lam2 ≠ 1) (hp1 : p1 ≠ 1) (hp2 : p2 ≠ 0)
    (hdet : p2 - lam2 - p1 * p2 - lam2 * p1 * p2 ≠ 0) :
    (1 - qbdR lam2 p1 p2) * qbdOneSubRInv lam2 p1 p2 = 1 := by
  have h1l : 1 - lam2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have h1p : 1 - p1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hpi0 : dom2Pi0' lam2 p1 p2 ≠ 0 := by
    rw [dom2Pi0'_def]; exact div_ne_zero hdet (mul_ne_zero (mul_ne_zero h1l h1p) hp2)
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, qbdOneSubRInv,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      of_apply, qbdR_apply_00, qbdR_apply_01, qbdR_apply_10, qbdR_apply_11,
      smul_eq_mul, zero_ne_one, one_ne_zero, ↓reduceIte]
     field_simp [h1l, h1p, hp2, hpi0]
     rw [dom2Pi0'_def]; field_simp [h1l, h1p, hp2]; ring)

/-- **Matrix Neumann series for `qbdR`**: $\sum_{k=0}^\infty \mathbf{R}^k = (\mathbf{I}_2 -
\mathbf{R})^{-1}$ when $\lambda_2 < p_2(1 - p_1)/(1 + p_1 p_2)$. -/
theorem hasSum_qbdR_pow {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ k) (qbdOneSubRInv lam2 p1 p2) := by
  have hsp : (qbdR lam2 p1 p2).realSpectralRadius < 1 := by
    rw [realSpectralRadius_qbdR_eq hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1]
    exact (qbdSpectralRadiusFormula_lt_one_iff hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1).mpr hstab
  have hdet : p2 - lam2 - p1 * p2 - lam2 * p1 * p2 ≠ 0 := by
    have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
    have := (lt_div_iff₀ h1p1p2).mp hstab; linarith
  exact Matrix.hasSum_pow_of_realSpectralRadius_lt_one hsp
    (one_sub_qbdR_mul_qbdOneSubRInv hl1.ne hp1_1.ne hp2_0.ne' hdet)

/-- Level-`0` stationary column vector $\mathbf{v}'_0 = [\pi'_0,\ 0]^T$. -/
noncomputable def dom2Vec0' (lam2 p1 p2 : ℝ) : Fin 2 → ℝ := dom2Pi0' lam2 p1 p2 • qbdUnitVec0

/-- Level-`k` stationary probability $\pi'_k = (\mathbf{R}^k \mathbf{v}'_0)_0$
of $k_{\mathrm{ON}}$. -/
noncomputable def dom2Pi' (lam2 p1 p2 : ℝ) (k : ℕ) : ℝ :=
  (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) 0

/-- Level-`k` stationary probability $\epsilon'_k = (\mathbf{R}^k \mathbf{v}'_0)_1$
of $k_{\mathrm{OFF}}$. -/
noncomputable def dom2Eps' (lam2 p1 p2 : ℝ) (k : ℕ) : ℝ :=
  (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) 1

@[simp] lemma dom2Pi'_zero (lam2 p1 p2 : ℝ) : dom2Pi' lam2 p1 p2 0 = dom2Pi0' lam2 p1 p2 := by
  simp [dom2Pi', dom2Vec0']
@[simp] lemma dom2Eps'_zero (lam2 p1 p2 : ℝ) : dom2Eps' lam2 p1 p2 0 = 0 := by
  simp [dom2Eps', dom2Vec0']

/-- Stationary probability weight on `OneQueueState` for `dom2Q2Kernel` in the
subcritical regime. -/
noncomputable def dom2Q2Stationary (lam2 p1 p2 : ℝ) (s : OneQueueState) : ℝ :=
  match s.phase with
  | .firstTx => dom2Pi' lam2 p1 p2 s.len
  | .retransmit => dom2Eps' lam2 p1 p2 s.len

lemma dom2Q2Stationary_nonneg {lam2 p1 p2 : ℝ}
    (hl0 : 0 ≤ lam2) (hl1 : lam2 < 1) (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) (s : OneQueueState) :
    0 ≤ dom2Q2Stationary lam2 p1 p2 s := by
  have hpi0 := (dom2Pi0'_pos hl1 hp1_0 hp1_1 hp2_0 hstab).le
  have hR := qbdR_nonneg hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1
  have hpow (k : ℕ) : ∀ i j : Fin 2, 0 ≤ (qbdR lam2 p1 p2 ^ k) i j := by
    induction k with
    | zero => intro i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hR m j)
  have hv0 : ∀ j : Fin 2, 0 ≤ dom2Vec0' lam2 p1 p2 j := fun j ↦ by
    fin_cases j <;> simp [dom2Vec0', hpi0]
  cases hph : s.phase with
  | firstTx =>
    simp only [dom2Q2Stationary, hph, dom2Pi', mulVec, dotProduct]
    exact sum_nonneg fun j _ ↦ mul_nonneg (hpow s.len 0 j) (hv0 j)
  | retransmit =>
    simp only [dom2Q2Stationary, hph, dom2Eps', mulVec, dotProduct]
    exact sum_nonneg fun j _ ↦ mul_nonneg (hpow s.len 1 j) (hv0 j)

private def oneQueueStateSumEquiv : OneQueueState ≃ ℕ ⊕ ℕ where
  toFun | ⟨k, .firstTx⟩ => Sum.inl k | ⟨k, .retransmit⟩ => Sum.inr k
  invFun | Sum.inl k => ⟨k, .firstTx⟩ | Sum.inr k => ⟨k, .retransmit⟩
  left_inv | ⟨_, .firstTx⟩ => rfl | ⟨_, .retransmit⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

private lemma qbdOneSubRInv_mulVec_dom2Vec0'_sum {lam2 p1 p2 : ℝ}
    (hl1 : lam2 < 1) (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 0 +
      (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 1 = 1 := by
  have hpi0_ne := (dom2Pi0'_pos hl1 hp1_0 hp1_1 hp2_0 hstab).ne'
  simp only [Fin.val_zero, Fin.val_one, mulVec, dotProduct, Fin.sum_univ_two, qbdOneSubRInv,
    Matrix.smul_apply, of_apply, dom2Vec0', Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one,
    smul_eq_mul, mul_one, mul_zero, add_zero, qbdR_apply_10, qbdR_apply_11]
  field_simp [hpi0_ne]; ring

/-- Normalization (Eqs. (44) and (47), `paper.tex` lines 576 and 595):
$\sum_{s : \mathrm{OneQueueState}} \pi_{\mathrm{dom2}}(s) = 1$. -/
theorem hasSum_dom2Q2Stationary {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    HasSum (dom2Q2Stationary lam2 p1 p2) 1 := by
  have hR_sum := hasSum_qbdR_pow hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab
  have hvec_sum : HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2)
      (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) := by
    refine Pi.hasSum.mpr fun i ↦ ?_; simp only [mulVec, dotProduct, Fin.sum_univ_two]
    exact ((Pi.hasSum.mp (Pi.hasSum.mp hR_sum i) 0).mul_right _).add
      ((Pi.hasSum.mp (Pi.hasSum.mp hR_sum i) 1).mul_right _)
  have htot := qbdOneSubRInv_mulVec_dom2Vec0'_sum hl1 hp1_0.le hp1_1 hp2_0 hstab
  have h1 : HasSum (fun k : ℕ ↦ dom2Q2Stationary lam2 p1 p2 ⟨k, .firstTx⟩)
      ((qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 0) := Pi.hasSum.mp hvec_sum 0
  have h2 : HasSum (fun k : ℕ ↦ dom2Q2Stationary lam2 p1 p2 ⟨k, .retransmit⟩)
      ((qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 1) := Pi.hasSum.mp hvec_sum 1
  rw [← htot]
  exact oneQueueStateSumEquiv.symm.hasSum_iff.mp (HasSum.sum h1 h2)

/-- Pointwise balance equation for `dom2Q2Stationary` and `dom2Q2Transition`. -/
theorem tsum_dom2Q2Stationary_mul_transition {lam2 p1 p2 : ℝ}
    (hl1 : lam2 ≠ 1) (hp1_1 : p1 ≠ 1) (hp2_0 : p2 ≠ 0) (t : OneQueueState) :
    (∑' s : OneQueueState, dom2Q2Stationary lam2 p1 p2 s * dom2Q2Transition lam2 p1 p2 s t) =
      dom2Q2Stationary lam2 p1 p2 t := by
  have hquad := qbd_matrix_quadratic hl1 hp1_1 hp2_0
  have hbdry := qbdB_mulVec_add_qbdA₀_mulVec hl1 hp1_1 hp2_0
  have hstep_vec (k : ℕ) :
      qbdA₂ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) +
        qbdA₁ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2) +
        qbdA₀ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ (k + 2) *ᵥ dom2Vec0' lam2 p1 p2) =
      qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2 := by
    have h0 : (qbdA₂ lam2 p1 p2 + (qbdA₁ lam2 p1 p2 - 1) * qbdR lam2 p1 p2 +
        qbdA₀ lam2 p1 p2 * qbdR lam2 p1 p2 ^ 2) *ᵥ (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) =
        0 := by rw [hquad, zero_mulVec]
    simp only [add_mulVec] at h0
    have hpow1 : qbdR lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) =
        qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2 := by
      rw [mulVec_mulVec, ← pow_succ']
    have ha1_sub : ((qbdA₁ lam2 p1 p2 - 1) * qbdR lam2 p1 p2) *ᵥ
          (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) =
        qbdA₁ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2) -
          qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2 := by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hpow1]
    have ha0 : (qbdA₀ lam2 p1 p2 * qbdR lam2 p1 p2 ^ 2) *ᵥ
          (qbdR lam2 p1 p2 ^ k *ᵥ dom2Vec0' lam2 p1 p2) =
        qbdA₀ lam2 p1 p2 *ᵥ (qbdR lam2 p1 p2 ^ (k + 2) *ᵥ dom2Vec0' lam2 p1 p2) := by
      rw [← mulVec_mulVec (M := qbdA₀ lam2 p1 p2)]
      refine congrArg (qbdA₀ lam2 p1 p2 *ᵥ ·) ?_
      rw [mulVec_mulVec, ← pow_add, Nat.add_comm 2 k]
    rw [ha1_sub, ha0] at h0
    ext i; have hi := congrFun h0 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hsupp (S : Finset OneQueueState)
      (hS : ∀ s : OneQueueState, s ∉ S → dom2Q2Transition lam2 p1 p2 s t = 0) :
      (∑' s : OneQueueState, dom2Q2Stationary lam2 p1 p2 s * dom2Q2Transition lam2 p1 p2 s t) =
        ∑ s ∈ S, dom2Q2Stationary lam2 p1 p2 s * dom2Q2Transition lam2 p1 p2 s t :=
    tsum_eq_sum fun s hs ↦ by rw [hS s hs, mul_zero]
  have hpi0_val : dom2Q2Stationary lam2 p1 p2 ⟨0, .firstTx⟩ = dom2Pi0' lam2 p1 p2 :=
    dom2Pi'_zero lam2 p1 p2
  have hpi_val (k : ℕ) : dom2Q2Stationary lam2 p1 p2 ⟨k, .firstTx⟩ = dom2Pi' lam2 p1 p2 k := rfl
  have heps_val (k : ℕ) : dom2Q2Stationary lam2 p1 p2 ⟨k, .retransmit⟩ = dom2Eps' lam2 p1 p2 k :=
    rfl
  rcases t with ⟨n, ph⟩
  cases ph with
  | firstTx =>
    rcases n with _ | _ | k
    · rw [hsupp ({⟨0, .firstTx⟩, ⟨1, .firstTx⟩, ⟨0, .retransmit⟩} : Finset OneQueueState)
          fun s hs ↦ ?_]
      · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
          hpi0_val, hpi_val 1, heps_val 0, dom2Eps'_zero, zero_mul, add_zero,
          dom2Q2Transition_zero_firstTx, dom2Q2Transition_succ_firstTx]
        simp only [↓reduceIte]
        have h0 := congrFun hbdry 0
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, qbdB_apply, qbdA₀_apply,
          qbdUnitVec0_zero, qbdUnitVec0_one, and_self, ↓reduceIte, one_ne_zero, and_false,
          mul_one, mul_zero, add_zero] at h0
        have h1 : dom2Pi' lam2 p1 p2 1 = dom2Pi0' lam2 p1 p2 * qbdR lam2 p1 p2 0 0 := by
          simp [dom2Pi', dom2Vec0', mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1]; linear_combination dom2Pi0' lam2 p1 p2 * h0
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rcases s with ⟨m, sph⟩; cases sph with
        | retransmit =>
          rw [dom2Q2Transition_retransmit]
          rcases m with _ | m
          · exact absurd rfl hs.2.2
          · simp
        | firstTx =>
          rcases m with _ | _ | m
          · exact absurd rfl hs.1
          · exact absurd rfl hs.2.1
          · rw [dom2Q2Transition_succ_firstTx]
            simp
    · rw [hsupp ({⟨0, .firstTx⟩, ⟨1, .firstTx⟩, ⟨0, .retransmit⟩, ⟨1, .retransmit⟩,
          ⟨2, .firstTx⟩} : Finset OneQueueState) fun s hs ↦ ?_]
      · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
          hpi0_val, hpi_val 1, heps_val 0, heps_val 1, hpi_val 2, dom2Eps'_zero, zero_mul,
          zero_add, dom2Q2Transition_zero_firstTx, dom2Q2Transition_succ_firstTx,
          dom2Q2Transition_retransmit, dom2Q2Transition_succ_firstTx]
        simp only [↓reduceIte, OneQueueState.mk.injEq, and_true, Nat.reduceEqDiff]
        have h0 := congrFun (hstep_vec 0) 0
        have heq0 : qbdA₂ lam2 p1 p2 0 0 * (qbdR lam2 p1 p2 ^ 0 *ᵥ dom2Vec0' lam2 p1 p2) 0 +
            qbdA₂ lam2 p1 p2 0 1 * (qbdR lam2 p1 p2 ^ 0 *ᵥ dom2Vec0' lam2 p1 p2) 1 +
            (qbdA₁ lam2 p1 p2 0 0 * (qbdR lam2 p1 p2 ^ 1 *ᵥ dom2Vec0' lam2 p1 p2) 0 +
              qbdA₁ lam2 p1 p2 0 1 * (qbdR lam2 p1 p2 ^ 1 *ᵥ dom2Vec0' lam2 p1 p2) 1) +
            (qbdA₀ lam2 p1 p2 0 0 * (qbdR lam2 p1 p2 ^ 2 *ᵥ dom2Vec0' lam2 p1 p2) 0 +
              qbdA₀ lam2 p1 p2 0 1 * (qbdR lam2 p1 p2 ^ 2 *ᵥ dom2Vec0' lam2 p1 p2) 1) =
            (qbdR lam2 p1 p2 ^ 1 *ᵥ dom2Vec0' lam2 p1 p2) 0 := by
          simpa only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two] using h0
        have hx00 : (qbdR lam2 p1 p2 ^ 0 *ᵥ dom2Vec0' lam2 p1 p2) 0 = dom2Pi0' lam2 p1 p2 := by
          simp [dom2Vec0']
        have hx01 : (qbdR lam2 p1 p2 ^ 0 *ᵥ dom2Vec0' lam2 p1 p2) 1 = 0 := by
          simp [dom2Vec0']
        rw [hx00, hx01] at heq0
        change lam2 * (1 - p2) * dom2Pi0' lam2 p1 p2 + lam2 * 0 +
            ((lam2 * p2 * (1 - p1) + (1 - lam2) * (1 - p2)) * dom2Pi' lam2 p1 p2 1 +
              (1 - lam2) * dom2Eps' lam2 p1 p2 1) +
            ((1 - lam2) * (1 - p1) * p2 * dom2Pi' lam2 p1 p2 2 + 0 * dom2Eps' lam2 p1 p2 2) =
            dom2Pi' lam2 p1 p2 1 at heq0
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rcases s with ⟨m, sph⟩; cases sph with
        | firstTx =>
          rcases m with _ | _ | _ | m
          · exact absurd rfl hs.1
          · exact absurd rfl hs.2.1
          · exact absurd rfl hs.2.2.2.2
          · rw [dom2Q2Transition_succ_firstTx]; simp
        | retransmit =>
          rw [dom2Q2Transition_retransmit]
          rcases m with _ | _ | m
          · exact absurd rfl hs.2.2.1
          · exact absurd rfl hs.2.2.2.1
          · simp
    · rw [hsupp ({⟨k + 1, .firstTx⟩, ⟨k + 1, .retransmit⟩, ⟨k + 2, .firstTx⟩,
          ⟨k + 2, .retransmit⟩, ⟨k + 3, .firstTx⟩} : Finset OneQueueState) fun s hs ↦ ?_]
      · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
          hpi_val (k + 1), heps_val (k + 1), hpi_val (k + 2), heps_val (k + 2), hpi_val (k + 3),
          dom2Q2Transition_succ_firstTx, dom2Q2Transition_retransmit,
          dom2Q2Transition_succ_firstTx, dom2Q2Transition_retransmit,
          dom2Q2Transition_succ_firstTx]
        have hneq1 : (⟨k + 1 + 1, .firstTx⟩ : OneQueueState) ≠ ⟨k, .firstTx⟩ := by simp; omega
        have hneq3 : (⟨k + 1 + 1, .firstTx⟩ : OneQueueState) ≠ ⟨k + 1, .firstTx⟩ := by simp
        simp only [hneq1, hneq3, ↓reduceIte]
        have h0 := congrFun (hstep_vec (k + 1)) 0
        have heq0 : qbdA₂ lam2 p1 p2 0 0 * dom2Pi' lam2 p1 p2 (k + 1) +
            qbdA₂ lam2 p1 p2 0 1 * dom2Eps' lam2 p1 p2 (k + 1) +
            (qbdA₁ lam2 p1 p2 0 0 * dom2Pi' lam2 p1 p2 (k + 2) +
              qbdA₁ lam2 p1 p2 0 1 * dom2Eps' lam2 p1 p2 (k + 2)) +
            (qbdA₀ lam2 p1 p2 0 0 * dom2Pi' lam2 p1 p2 (k + 3) +
              qbdA₀ lam2 p1 p2 0 1 * dom2Eps' lam2 p1 p2 (k + 3)) =
            dom2Pi' lam2 p1 p2 (k + 2) := by
          simpa only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, dom2Pi',
            dom2Eps'] using h0
        change lam2 * (1 - p2) * dom2Pi' lam2 p1 p2 (k + 1) +
            lam2 * dom2Eps' lam2 p1 p2 (k + 1) +
            ((lam2 * p2 * (1 - p1) + (1 - lam2) * (1 - p2)) * dom2Pi' lam2 p1 p2 (k + 2) +
              (1 - lam2) * dom2Eps' lam2 p1 p2 (k + 2)) +
            ((1 - lam2) * (1 - p1) * p2 * dom2Pi' lam2 p1 p2 (k + 3) +
              0 * dom2Eps' lam2 p1 p2 (k + 3)) = dom2Pi' lam2 p1 p2 (k + 2) at heq0
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rcases s with ⟨m, sph⟩; cases sph with
        | firstTx =>
          rcases m with _ | m
          · rw [dom2Q2Transition_zero_firstTx]; simp
          · rw [dom2Q2Transition_succ_firstTx]
            simp only [OneQueueState.mk.injEq, and_true, reduceCtorEq, and_false, ↓reduceIte]
            split_ifs with h1 h2 h3
            · exact absurd (by rw [show m + 1 = k + 3 by omega] :
                (⟨m + 1, .firstTx⟩ : OneQueueState) = ⟨k + 3, .firstTx⟩) hs.2.2.2.2
            · exact absurd (by rw [show m + 1 = k + 2 by omega] :
                (⟨m + 1, .firstTx⟩ : OneQueueState) = ⟨k + 2, .firstTx⟩) hs.2.2.1
            · exact absurd (by rw [show m + 1 = k + 1 by omega] :
                (⟨m + 1, .firstTx⟩ : OneQueueState) = ⟨k + 1, .firstTx⟩) hs.1
            · rfl
        | retransmit =>
          rw [dom2Q2Transition_retransmit]
          simp only [OneQueueState.mk.injEq, and_true]
          split_ifs with h1 h2
          · exact absurd (by rw [show m = k + 2 by omega] :
              (⟨m, .retransmit⟩ : OneQueueState) = ⟨k + 2, .retransmit⟩) hs.2.2.2.1
          · exact absurd (by rw [show m = k + 1 by omega] :
              (⟨m, .retransmit⟩ : OneQueueState) = ⟨k + 1, .retransmit⟩) hs.2.1
          · rfl
  | retransmit =>
    rcases n with _ | k
    · rw [hsupp (∅ : Finset OneQueueState) fun s _ ↦ ?_]
      · simp [dom2Q2Stationary]
      · rcases s with ⟨m, sph⟩; cases sph with
        | firstTx =>
          rcases m with _ | m <;>
            [rw [dom2Q2Transition_zero_firstTx]; rw [dom2Q2Transition_succ_firstTx]] <;> simp
        | retransmit => rw [dom2Q2Transition_retransmit]; simp
    · rw [hsupp ({⟨k, .firstTx⟩, ⟨k + 1, .firstTx⟩} : Finset OneQueueState) fun s hs ↦ ?_]
      · rw [Finset.sum_insert (by simp), Finset.sum_singleton, heps_val (k + 1)]
        have h1 := congrFun (hstep_vec k) 1
        have heq1 : qbdA₂ lam2 p1 p2 1 0 * dom2Pi' lam2 p1 p2 k +
            qbdA₂ lam2 p1 p2 1 1 * dom2Eps' lam2 p1 p2 k +
            (qbdA₁ lam2 p1 p2 1 0 * dom2Pi' lam2 p1 p2 (k + 1) +
              qbdA₁ lam2 p1 p2 1 1 * dom2Eps' lam2 p1 p2 (k + 1)) +
            (qbdA₀ lam2 p1 p2 1 0 * dom2Pi' lam2 p1 p2 (k + 2) +
              qbdA₀ lam2 p1 p2 1 1 * dom2Eps' lam2 p1 p2 (k + 2)) =
            dom2Eps' lam2 p1 p2 (k + 1) := by
          simpa only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, dom2Pi',
            dom2Eps'] using h1
        change lam2 * p1 * p2 * dom2Pi' lam2 p1 p2 k + 0 * dom2Eps' lam2 p1 p2 k +
            ((1 - lam2) * p1 * p2 * dom2Pi' lam2 p1 p2 (k + 1) +
              0 * dom2Eps' lam2 p1 p2 (k + 1)) +
            (0 * dom2Pi' lam2 p1 p2 (k + 2) + 0 * dom2Eps' lam2 p1 p2 (k + 2)) =
            dom2Eps' lam2 p1 p2 (k + 1) at heq1
        rcases k with _ | k
        · rw [hpi0_val, hpi_val 1, dom2Q2Transition_zero_firstTx, dom2Q2Transition_succ_firstTx]
          simp only [reduceCtorEq, and_false, ↓reduceIte, OneQueueState.mk.injEq]
          change dom2Pi0' lam2 p1 p2 * (lam2 * p1 * p2) +
              dom2Pi' lam2 p1 p2 1 * ((1 - lam2) * p1 * p2) = dom2Eps' lam2 p1 p2 1
          rw [dom2Pi'_zero] at heq1; linarith
        · rw [hpi_val (k + 1), hpi_val (k + 2), dom2Q2Transition_succ_firstTx,
            dom2Q2Transition_succ_firstTx]
          simp only [reduceCtorEq, and_false, ↓reduceIte, OneQueueState.mk.injEq, and_true]
          have hne : k + 1 + 1 ≠ k + 1 := by omega
          simp only [hne, ↓reduceIte]
          linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rcases s with ⟨m, sph⟩; cases sph with
        | firstTx =>
          rcases m with _ | m
          · rw [dom2Q2Transition_zero_firstTx]
            simp only [OneQueueState.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, and_true]
            split_ifs with h1
            · exact absurd (by rw [show 0 = k by omega] :
                (⟨0, .firstTx⟩ : OneQueueState) = ⟨k, .firstTx⟩) hs.1
            · rfl
          · rw [dom2Q2Transition_succ_firstTx]
            simp only [OneQueueState.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, and_true]
            split_ifs with h1 h2
            · exact absurd (by rw [show m + 1 = k + 1 by omega] :
                (⟨m + 1, .firstTx⟩ : OneQueueState) = ⟨k + 1, .firstTx⟩) hs.2
            · exact absurd (by rw [show m + 1 = k by omega] :
                (⟨m + 1, .firstTx⟩ : OneQueueState) = ⟨k, .firstTx⟩) hs.1
            · rfl
        | retransmit => rw [dom2Q2Transition_retransmit]; simp

/-- Stationary `PMF OneQueueState` of `dom2Q2Kernel` in the subcritical regime. -/
noncomputable def dom2Q2StationaryPMF {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) : PMF OneQueueState :=
  ⟨fun s ↦ ENNReal.ofReal (dom2Q2Stationary lam2 p1 p2 s),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (dom2Q2Stationary_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 hp2_1 hstab)
        (hasSum_dom2Q2Stationary hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab).summable,
        (hasSum_dom2Q2Stationary hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab).tsum_eq,
        ENNReal.ofReal_one])⟩

/-- Stationary `Measure OneQueueState` of `dom2Q2Kernel` in the subcritical regime. -/
noncomputable def dom2Q2StationaryMeasure {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) : Measure OneQueueState :=
  (dom2Q2StationaryPMF hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab).toMeasure

/-- Stationarity (`Kernel.Invariant`) of `dom2Q2StationaryMeasure` under `dom2Q2Kernel`. -/
theorem invariant_dom2Q2Kernel {lam2 p1 p2 : unitInterval}
    (hl0 : 0 < (lam2 : ℝ)) (hl1 : (lam2 : ℝ) < 1) (hp1_0 : 0 < (p1 : ℝ)) (hp1_1 : (p1 : ℝ) < 1)
    (hp2_0 : 0 < (p2 : ℝ))
    (hstab : (lam2 : ℝ) < (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))) :
    (dom2Q2Kernel lam2 p1 p2).Invariant
      (dom2Q2StationaryMeasure hl0 hl1 hp1_0 hp1_1 hp2_0 p2.2.2 hstab) := by
  rw [dom2Q2Kernel_def, innovationKernel_def, dom2Q2StationaryMeasure,
    Kernel.invariant_ofPMF_toMeasure_iff]
  intro t
  have hL : (∑' s : OneQueueState, dom2Q2StationaryPMF hl0 hl1 hp1_0 hp1_1 hp2_0 p2.2.2 hstab s *
        innovationPMF dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2)
          (dom2Q2Weight_unitInterval_hyps lam2 p1 p2) s t) =
      ∑' s : OneQueueState, ENNReal.ofReal (dom2Q2Stationary lam2 p1 p2 s *
        dom2Q2Transition lam2 p1 p2 s t) :=
    tsum_congr fun s ↦ by
      have h1 : dom2Q2StationaryPMF hl0 hl1 hp1_0 hp1_1 hp2_0 p2.2.2 hstab s =
          ENNReal.ofReal (dom2Q2Stationary lam2 p1 p2 s) := rfl
      have h2 : innovationPMF dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2)
            (dom2Q2Weight_unitInterval_hyps lam2 p1 p2) s t =
          ENNReal.ofReal (dom2Q2Transition lam2 p1 p2 s t) := rfl
      rw [h1, h2, ← ENNReal.ofReal_mul
        (dom2Q2Stationary_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 p2.2.2 hstab s)]
  rw [hL]
  change _ = ENNReal.ofReal (dom2Q2Stationary lam2 p1 p2 t)
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun s ↦ dom2Q2Stationary lam2 p1 p2 s *
    dom2Q2Transition lam2 p1 p2 s t) (fun s ↦ mul_nonneg
    (dom2Q2Stationary_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 p2.2.2 hstab s)
    (innovationTransition_nonneg (dom2Q2Weight_unitInterval_hyps lam2 p1 p2).1 s t)) ?_]
  · rw [tsum_dom2Q2Stationary_mul_transition hl1.ne hp1_1.ne hp2_0.ne' t]
  · refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg
      (dom2Q2Stationary_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 p2.2.2 hstab s)
      (innovationTransition_nonneg (dom2Q2Weight_unitInterval_hyps lam2 p1 p2).1 s t))
      (fun s ↦ mul_le_of_le_one_right
        (dom2Q2Stationary_nonneg hl0.le hl1 hp1_0.le hp1_1 hp2_0 p2.2.2 hstab s) ?_)
      (hasSum_dom2Q2Stationary hl0 hl1 hp1_0 hp1_1 hp2_0 p2.2.2 hstab).summable
    have hts := hasSum_innovationTransition dom2Q2SlotStep (dom2Q2Weight lam2 p1 p2) s
    rw [sum_dom2Q2Weight] at hts; rw [← hts.tsum_eq]
    exact hts.summable.le_tsum t fun _ _ ↦
      innovationTransition_nonneg (dom2Q2Weight_unitInterval_hyps lam2 p1 p2).1 s _

/-- Exact Eq. (41) [2nd] balance relation $\epsilon'_2 = r_{21}\pi'_1 + r_{22}\epsilon'_1$
derived from $\mathbf{v}'_2 = \mathbf{R}\mathbf{v}'_1$. -/
theorem dom2Eps'_two_eq (lam2 p1 p2 : ℝ) :
    dom2Eps' lam2 p1 p2 2 =
      qbdR lam2 p1 p2 1 0 * dom2Pi' lam2 p1 p2 1 +
        qbdR lam2 p1 p2 1 1 * dom2Eps' lam2 p1 p2 1 := by
  rw [dom2Eps', dom2Pi', dom2Eps', pow_two, ← mulVec_mulVec, pow_one]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]

/-- Counterexample showing the printed RHS $r_{21}\pi'_1 + r_{22}\epsilon'_2$ of Eq. (41) [2nd]
(`paper.tex:558-560`) disagrees with $\epsilon'_2$ at valid subcritical QBD parameters
$(\lambda_2, p_1, p_2) = (1/8, 1/2, 1/2)$ (`1/8 < 1/5`, `dom2Pi0' > 0`, `sp(R) < 1`). -/
theorem dom2Eps'_two_printed_counterexample :
    dom2Eps' (1 / 8) (1 / 2) (1 / 2) 2 ≠
      qbdR (1 / 8) (1 / 2) (1 / 2) 1 0 * dom2Pi' (1 / 8) (1 / 2) (1 / 2) 1 +
        qbdR (1 / 8) (1 / 2) (1 / 2) 1 1 * dom2Eps' (1 / 8) (1 / 2) (1 / 2) 2 := by
  simp only [dom2Eps', dom2Pi', pow_two, pow_one, Matrix.mul_apply, mulVec, dotProduct,
    Fin.sum_univ_two, dom2Vec0', Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one, smul_eq_mul,
    dom2Pi0', qbdR_apply_00, qbdR_apply_01, qbdR_apply_10, qbdR_apply_11]
  norm_num

/-- Stationary service rate $\mu'_1$ of queue `Q₁` in Dominant System 2 (Eq. (49),
`paper.tex:610`). -/
noncomputable def dom2ServiceRate1 (lam2 p1 : ℝ) : ℝ :=
  p1 * (1 - p1 - lam2 * p1) / (1 - p1)

lemma dom2ServiceRate1_def (lam2 p1 : ℝ) :
    dom2ServiceRate1 lam2 p1 = p1 * (1 - p1 - lam2 * p1) / (1 - p1) := rfl

/-- Exact series evaluation (Eq. (49), `paper.tex:608-610`):
$p_1(1 - \lambda_2 p_2)\pi'_0 + \sum_{k=1}^\infty \bigl(p_1(1 - p_2)\pi'_k + \epsilon'_k\bigr)
= \mu'_1$. -/
theorem hasSum_dom2ServiceRate1 {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    HasSum (fun k : ℕ ↦ p1 * (1 - p2) * dom2Pi' lam2 p1 p2 (k + 1) + dom2Eps' lam2 p1 p2 (k + 1))
      (dom2ServiceRate1 lam2 p1 - p1 * (1 - lam2 * p2) * dom2Pi0' lam2 p1 p2) := by
  have h1l : 1 - lam2 ≠ 0 := (sub_pos.mpr hl1).ne'
  have h1p : 1 - p1 ≠ 0 := (sub_pos.mpr hp1_1).ne'
  have hdet : p2 - lam2 - p1 * p2 - lam2 * p1 * p2 ≠ 0 := by
    have h1p1p2 : 0 < 1 + p1 * p2 := by positivity
    have := (lt_div_iff₀ h1p1p2).mp hstab; linarith
  have hR_sum := hasSum_qbdR_pow hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab
  have hR_shift : HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ (k + 1))
      (qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) :=
    (hR_sum.mul_left (qbdR lam2 p1 p2)).congr_fun fun k ↦ by rw [pow_succ']
  have hvec_shift : HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2)
      ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) := by
    refine Pi.hasSum.mpr fun i ↦ ?_; simp only [mulVec, dotProduct, Fin.sum_univ_two]
    exact ((Pi.hasSum.mp (Pi.hasSum.mp hR_shift i) 0).mul_right _).add
      ((Pi.hasSum.mp (Pi.hasSum.mp hR_shift i) 1).mul_right _)
  have htot : (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 0 +
      (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 1 = 1 := by
    have hpi0_ne := (dom2Pi0'_pos hl1 hp1_0.le hp1_1 hp2_0 hstab).ne'
    simp only [Fin.val_zero, Fin.val_one, mulVec, dotProduct, Fin.sum_univ_two, qbdOneSubRInv,
      Matrix.smul_apply, of_apply, dom2Vec0', Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one,
      smul_eq_mul, mul_one, mul_zero, add_zero, qbdR_apply_10, qbdR_apply_11]
    field_simp [hpi0_ne]; ring
  have hrel : qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2 = qbdOneSubRInv lam2 p1 p2 - 1 := by
    have hinv := one_sub_qbdR_mul_qbdOneSubRInv hl1.ne hp1_1.ne hp2_0.ne' hdet
    rw [sub_mul, one_mul] at hinv
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq hinv).symm
  have halg : p1 * (1 - p2) *
        ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 0 +
      ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 1 =
      dom2ServiceRate1 lam2 p1 - p1 * (1 - lam2 * p2) * dom2Pi0' lam2 p1 p2 := by
    have hpi0_val : (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 0 =
        (1 - lam2 * p1 / (1 - p1)) := by
      have hpi0_ne := (dom2Pi0'_pos hl1 hp1_0.le hp1_1 hp2_0 hstab).ne'
      simp only [Fin.val_zero, Fin.val_one, mulVec, dotProduct, Fin.sum_univ_two, qbdOneSubRInv,
        Matrix.smul_apply, of_apply, dom2Vec0', Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one,
        smul_eq_mul, mul_one, mul_zero, add_zero, qbdR_apply_11]
      field_simp [hpi0_ne]
    have hsum_eps : (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 1 =
        lam2 * p1 / (1 - p1) := by linarith only [htot, hpi0_val]
    have hshift0 : ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 0 =
        (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 0 - dom2Pi0' lam2 p1 p2 := by
      rw [hrel, sub_mulVec, one_mulVec, Pi.sub_apply]
      simp [dom2Vec0']
    have hshift1 : ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 1 =
        (qbdOneSubRInv lam2 p1 p2 *ᵥ dom2Vec0' lam2 p1 p2) 1 := by
      rw [hrel, sub_mulVec, one_mulVec, Pi.sub_apply]
      simp [dom2Vec0']
    rw [hshift0, hshift1, hpi0_val, hsum_eps, dom2Pi0'_def, dom2ServiceRate1_def]
    field_simp [h1l, h1p, hp2_0.ne']; ring
  rw [← halg]; exact ((Pi.hasSum.mp hvec_shift 0).mul_left _).add (Pi.hasSum.mp hvec_shift 1)

/-- Counterexample showing the first line of Eq. (49) (`paper.tex:607`, where the two
sums are printed starting at `k = 2` instead of `k = 1`) yields a strictly smaller value than
$\mu'_1$ at $(\lambda_2, p_1, p_2) = (1/8, 1/2, 1/2)$. -/
theorem hasSum_dom2ServiceRate1_printed_counterexample :
    ∃ L : ℝ,
      HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 - 1 / 2) * dom2Pi' (1 / 8) (1 / 2) (1 / 2) (k + 2) +
          dom2Eps' (1 / 8) (1 / 2) (1 / 2) (k + 2)) L ∧
        (1 / 2 : ℝ) * (1 - 1 / 8 * (1 / 2)) * dom2Pi0' (1 / 8) (1 / 2) (1 / 2) + L ≠
          dom2ServiceRate1 (1 / 8) (1 / 2) := by
  have hsum := hasSum_dom2ServiceRate1 (lam2 := (1 / 8 : ℝ)) (p1 := (1 / 2 : ℝ)) (p2 := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 8 : ℝ) < (1 / 2) * (1 - 1 / 2) / (1 + (1 / 2) * (1 / 2)))
  let f : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 - 1 / 2) * dom2Pi' (1 / 8) (1 / 2) (1 / 2) (k + 1) +
    dom2Eps' (1 / 8) (1 / 2) (1 / 2) (k + 1)
  let S : ℝ := dom2ServiceRate1 (1 / 8) (1 / 2) -
    (1 / 2 : ℝ) * (1 - 1 / 8 * (1 / 2)) * dom2Pi0' (1 / 8) (1 / 2) (1 / 2)
  have hshift : HasSum (fun k : ℕ ↦ f (k + 1)) (S - ∑ i ∈ Finset.range 1, f i) := by
    refine (hasSum_nat_add_iff (f := f) 1).mpr ?_
    simpa only [sub_add_cancel] using hsum
  have hpi1 : 0 < dom2Pi' (1 / 8 : ℝ) (1 / 2) (1 / 2) 1 := by
    simp only [dom2Pi', pow_one, dom2Vec0', dom2Pi0', mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one, smul_eq_mul, mul_one, mul_zero,
      add_zero, qbdR_apply_00]
    norm_num
  have heps1 : 0 < dom2Eps' (1 / 8 : ℝ) (1 / 2) (1 / 2) 1 := by
    simp only [dom2Eps', pow_one, dom2Vec0', dom2Pi0', mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, qbdUnitVec0_zero, qbdUnitVec0_one, smul_eq_mul, mul_one, mul_zero,
      add_zero, qbdR_apply_10]
    norm_num
  refine ⟨S - ∑ i ∈ Finset.range 1, f i, hshift, ?_⟩
  simp only [Finset.sum_range_one, zero_add, f, S]
  intro heq
  linarith

/-! ### 3. Per-slot `Q₁` service bridge from `dom2SlotStep` to `dom2ServiceRate1` -/

/-- State-dependent one-slot service probability of `Q₁` in Dominant System 2 (Eq. (49),
`paper.tex:607-608`): $p_1(1 - \lambda_2 p_2)$ at $0_{\mathrm{ON}}$, $p_1(1 - p_2)$ at
$(k+1)_{\mathrm{ON}}$, and $1$ at $k_{\mathrm{OFF}}$. -/
def dom2Q1ServiceStep (lam2 p1 p2 : ℝ) (s : OneQueueState) : ℝ :=
  match s.phase, s.len with
  | .firstTx, 0 => p1 * (1 - lam2 * p2)
  | .firstTx, _ + 1 => p1 * (1 - p2)
  | .retransmit, _ => 1

@[simp]
lemma dom2Q1ServiceStep_zero_firstTx (lam2 p1 p2 : ℝ) :
    dom2Q1ServiceStep lam2 p1 p2 ⟨0, .firstTx⟩ = p1 * (1 - lam2 * p2) := rfl

@[simp]
lemma dom2Q1ServiceStep_succ_firstTx (lam2 p1 p2 : ℝ) (k : ℕ) :
    dom2Q1ServiceStep lam2 p1 p2 ⟨k + 1, .firstTx⟩ = p1 * (1 - p2) := rfl

@[simp]
lemma dom2Q1ServiceStep_retransmit (lam2 p1 p2 : ℝ) (k : ℕ) :
    dom2Q1ServiceStep lam2 p1 p2 ⟨k, .retransmit⟩ = 1 := rfl

/-- Bridge from the coupled two-queue dynamics `dom2SlotStep` to `dom2Q1ServiceStep`:
whenever `1 ≤ s.q1` and `s.phase ≠ .retransmitDummy`, the one-slot expected `Q₁` departure
indicator under `slotWeight` equals `dom2Q1ServiceStep lam2 p1 p2 s.toOneQueueState`. -/
theorem sum_dom2SlotStep_q1_departure_eq_dom2Q1ServiceStep (lam1 lam2 p1 p2 : ℝ)
    {s : Dom2State} (hq1 : 1 ≤ s.q1) (hnd : s.phase ≠ .retransmitDummy) :
    (∑ a : SlotInnovation,
      if (dom2SlotStep s a).q1 + 1 = s.q1 + (if a.1 then 1 else 0) then
        slotWeight lam1 lam2 p1 p2 a
      else 0) = dom2Q1ServiceStep lam2 p1 p2 s.toOneQueueState := by
  rcases s with ⟨q1, q2, ph⟩
  dsimp only at hq1 hnd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q1 ≠ 0)
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dom2SlotStep_def, slotWeight_def, bernoulliWeight_true,
    bernoulliWeight_false, Dom2State.toOneQueueState_def]
  cases ph with
  | retransmitDummy => exact absurd rfl hnd
  | retransmitReal =>
    change _ = dom2Q1ServiceStep lam2 p1 p2 ⟨q2, .retransmit⟩
    simp; ring
  | firstTx =>
    change _ = dom2Q1ServiceStep lam2 p1 p2 ⟨q2, .firstTx⟩
    cases q2 with
    | zero => simp; ring
    | succ k => simp; ring

/-- Full stationary expectation of the per-slot `Q₁` service probability `dom2Q1ServiceStep`
under `dom2Q2Stationary` equals `dom2ServiceRate1` (Eq. (49), `paper.tex:607-610`). -/
theorem hasSum_dom2Q2Stationary_mul_dom2Q1ServiceStep {lam2 p1 p2 : ℝ}
    (hl0 : 0 < lam2) (hl1 : lam2 < 1) (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 ≤ 1)
    (hstab : lam2 < p2 * (1 - p1) / (1 + p1 * p2)) :
    HasSum (fun s : OneQueueState ↦
      dom2Q2Stationary lam2 p1 p2 s * dom2Q1ServiceStep lam2 p1 p2 s)
      (dom2ServiceRate1 lam2 p1) := by
  have hR_sum := hasSum_qbdR_pow hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab
  have hR_shift : HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ (k + 1))
      (qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) :=
    (hR_sum.mul_left (qbdR lam2 p1 p2)).congr_fun fun k ↦ by rw [pow_succ']
  have hvec_shift : HasSum (fun k : ℕ ↦ qbdR lam2 p1 p2 ^ (k + 1) *ᵥ dom2Vec0' lam2 p1 p2)
      ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) := by
    refine Pi.hasSum.mpr fun i ↦ ?_; simp only [mulVec, dotProduct, Fin.sum_univ_two]
    exact ((Pi.hasSum.mp (Pi.hasSum.mp hR_shift i) 0).mul_right _).add
      ((Pi.hasSum.mp (Pi.hasSum.mp hR_shift i) 1).mul_right _)
  set L0 : ℝ := ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 0
  set L1 : ℝ := ((qbdR lam2 p1 p2 * qbdOneSubRInv lam2 p1 p2) *ᵥ dom2Vec0' lam2 p1 p2) 1
  have hF1 : HasSum (fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k + 1, .firstTx⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k + 1, .firstTx⟩)
      (p1 * (1 - p2) * L0) := by
    refine ((Pi.hasSum.mp hvec_shift 0).mul_left (p1 * (1 - p2))).congr_fun fun k ↦ ?_
    simp [dom2Q2Stationary, dom2Pi', mul_comm]
  have hR1 : HasSum (fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k + 1, .retransmit⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k + 1, .retransmit⟩) L1 := by
    refine (Pi.hasSum.mp hvec_shift 1).congr_fun fun k ↦ ?_
    simp [dom2Q2Stationary, dom2Eps']
  have hF : HasSum (fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k, .firstTx⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k, .firstTx⟩)
      (p1 * (1 - p2) * L0 + dom2Pi0' lam2 p1 p2 * (p1 * (1 - lam2 * p2))) := by
    have hF' := (hasSum_nat_add_iff (f := fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k, .firstTx⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k, .firstTx⟩) 1).mp hF1
    simpa only [Finset.sum_range_one, dom2Q2Stationary, dom2Pi'_zero,
      dom2Q1ServiceStep_zero_firstTx] using hF'
  have hR : HasSum (fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k, .retransmit⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k, .retransmit⟩) L1 := by
    have hR' := (hasSum_nat_add_iff (f := fun k : ℕ ↦
      dom2Q2Stationary lam2 p1 p2 ⟨k, .retransmit⟩ *
        dom2Q1ServiceStep lam2 p1 p2 ⟨k, .retransmit⟩) 1).mp hR1
    simpa only [Finset.sum_range_one, dom2Q2Stationary, dom2Eps'_zero, zero_mul, add_zero] using hR'
  have hsum_eq : p1 * (1 - p2) * L0 + L1 =
      dom2ServiceRate1 lam2 p1 - p1 * (1 - lam2 * p2) * dom2Pi0' lam2 p1 p2 := by
    have hadd := ((Pi.hasSum.mp hvec_shift 0).mul_left (p1 * (1 - p2))).add
      (Pi.hasSum.mp hvec_shift 1)
    exact hadd.unique (hasSum_dom2ServiceRate1 hl0 hl1 hp1_0 hp1_1 hp2_0 hp2_1 hstab)
  have htot : (p1 * (1 - p2) * L0 + dom2Pi0' lam2 p1 p2 * (p1 * (1 - lam2 * p2))) + L1 =
      dom2ServiceRate1 lam2 p1 := by linarith
  rw [← htot]
  exact oneQueueStateSumEquiv.symm.hasSum_iff.mp (HasSum.sum hF hR)

/-! ### 4. Unconditional non-degenerate parameter witness -/

/-- Unconditional non-degenerate witness at $(\lambda_2, p_1, p_2) = (1/8, 1/2, 1/2)$ showing
joint satisfiability of the QBD spectral radius bound $\mathbf{sp}(\mathbf{R}) < 1$,
positivity of $\pi'_0$, stationary invariance of `dom2Q2Kernel`, and the `Q₁` service-rate
series (`hasSum_dom2ServiceRate1` and `hasSum_dom2Q2Stationary_mul_dom2Q1ServiceStep`). -/
theorem exists_nontrivial_dom2QBD :
    ∃ (lam2 p1 p2 : unitInterval)
      (hl : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      (hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      (hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
      (hstab : (lam2 : ℝ) < (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ))),
      (qbdR lam2 p1 p2).realSpectralRadius < 1 ∧
      0 < dom2Pi0' lam2 p1 p2 ∧
      IsProbabilityMeasure
        (dom2Q2StationaryMeasure hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2 hstab) ∧
      (dom2Q2Kernel lam2 p1 p2).Invariant
        (dom2Q2StationaryMeasure hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2 hstab) ∧
      HasSum
        (fun k : ℕ ↦
          (p1 : ℝ) * (1 - (p2 : ℝ)) * dom2Pi' lam2 p1 p2 (k + 1) +
            dom2Eps' lam2 p1 p2 (k + 1))
        (dom2ServiceRate1 lam2 p1 -
          (p1 : ℝ) * (1 - (lam2 : ℝ) * (p2 : ℝ)) * dom2Pi0' lam2 p1 p2) ∧
      HasSum
        (fun s : OneQueueState ↦
          dom2Q2Stationary lam2 p1 p2 s * dom2Q1ServiceStep lam2 p1 p2 s)
        (dom2ServiceRate1 lam2 p1) := by
  let lam2 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hl : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hstab : (lam2 : ℝ) < (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) := by
    norm_num [lam2, p1, p2]
  have hsp : (qbdR lam2 p1 p2).realSpectralRadius < 1 := by
    rw [realSpectralRadius_qbdR_eq hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2]
    exact (qbdSpectralRadiusFormula_lt_one_iff hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2).mpr hstab
  refine ⟨lam2, p1, p2, hl, hp1, hp2, hstab, hsp,
    (dom2Pi0'_pos_iff hl.2 p1.2.1 hp1.2 hp2.1).mpr hstab,
    PMF.toMeasure.isProbabilityMeasure _,
    invariant_dom2Q2Kernel hl.1 hl.2 hp1.1 hp1.2 hp2.1 hstab,
    hasSum_dom2ServiceRate1 hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2 hstab,
    hasSum_dom2Q2Stationary_mul_dom2Q1ServiceStep hl.1 hl.2 hp1.1 hp1.2 hp2.1 p2.2.2 hstab⟩

end Papers.arxiv_1401_1513
