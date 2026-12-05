module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mainak Chowdhury, Andrea Goldsmith,
   "Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC", arXiv:1404.2352 (v1),
   https://arxiv.org/abs/1404.2352. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1404_2352.SystemModel

/-!
# General and Finite-Blocklength Constellations and Block-Fading Tail Bounds

This module formalizes Subsections VI.B ("General Constellations") and VI.C ("Finite Blocklength
Constellations") of Mainak Chowdhury and Andrea Goldsmith, *"Low-complexity Decoding is
Asymptotically Optimal in the SIMO MAC"*, `arXiv:1404.2352` (v1):

- the nearest-point constellation quantizer $\mathrm{Q}$ on `EuclideanSpace ℝ (Fin d)` (reducing
  to `scalarSgn` on 1D BPSK), the constellation search box $B_n$, and the block-fading channel
  action `blockMulVec`;
- convexity of the general / finite-blocklength least-squares objective and the generalized ISQ,
  r-ISQ, and $(\epsilon, \boldsymbol{\delta})$-ISQ decoders;
- $\ell_\infty$/$\ell_2$ symbol norm equivalence, general scalar grids, and explicit cardinality,
  covering, and separation proofs for the Figure 3 scalar grids (5-point BPSK and 25-point 4-PSK);
- minimum-distance squared-norm lower bound and the Chernoff and multi-dimensional block-fading
  tail probability bounds.

## Main declarations

- `IsNearestConstellationPoint`, `constellationQuantizer`, `vecConstellationQuantizer`,
  `bpskConstellation1D`, `constellationQuantizer_bpsk1D_eq_scalarSgn`
- `constellationMaxNorm`, `constellationBox`, `blockMulVec`, `blockSqNorm`,
  `generalLeastSquaresObj`, `convexOn_generalLeastSquaresObj`
- `generalIsqBoxMinimizerSet`, `generalIsqSolutionSet`, `generalLinfProjSet`,
  `generalRisqSolutionSet`, `generalRisqSolutionSet_mem_constellation`
- `symbolLinfNorm`, `symbolLinfNorm_le_norm`, `norm_le_sqrt_mul_symbolLinfNorm`,
  `IsGeneralScalarGrid`, `perturbedScalarGrid`, `perturbedProductGrid`,
  `generalGridIsqSolutionSet`
- `fig3BpskGrid`, `fig3BpskGrid_card`, `fig3BpskGrid_mem_Icc`, `fig3BpskGrid_cover`,
  `fig3BpskGrid_sep`, `fig3BpskGrid_sep_not_strict`, `fig3QpskGrid`, `fig3QpskGrid_card`,
  `fig3QpskGrid_norm_sq_le_one`, `fig3QpskGrid_cover`, `fig3QpskGrid_sep`, `qpskConstellation2D`,
  `fig3BpskGrid_isGeneralScalarGrid`, `fig3QpskGrid_isGeneralScalarGrid`
- `generalErrorSupport`, `generalNumSymbolErrors`, `HasMinDistance`,
  `sum_norm_sub_sq_ge_mul_dmin_sq`, `measureReal_sqNorm_mulVec_lt_le_exp_mul_rpow`,
  `generalConstellation_tail_bound`, `generalConstellation_error_tail_bound`,
  `exists_generalConstellation_error_tail_witness`

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`
(`arXiv:1404.2352v1`), Sections VI.B & VI.C (Definition 1, lines 641–749).

## Formalization notes

- In Section VI.B (`reliable_uncoded_transmission_low_complexity_decoder_journal.tex:670`), the
  displayed definition of $\mathcal{G}_{1, \epsilon}$ writes strict separation
  $\|g_i - g_j\|_\infty > \epsilon$, whereas the accompanying Figure 3 grids at $\epsilon = 1/3$
  (`fig3BpskGrid` and `fig3QpskGrid`, lines 672–723) have exact adjacent spacing $1/3 = \epsilon$
  (`fig3BpskGrid_sep_not_strict`). `IsGeneralScalarGrid` uses the non-strict separation
  $\epsilon \le \|g_1 - g_2\|_\infty$ so that the Figure 3 BPSK and 4-PSK grids satisfy
  `IsGeneralScalarGrid` (`fig3BpskGrid_isGeneralScalarGrid`, `fig3QpskGrid_isGeneralScalarGrid`).
  See `Papers/arxiv_1404_2352/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

open MeasureTheory Filter Set Finset

namespace Papers.arxiv_1404_2352

/-! ### Subsections VI.B & VI.C: General Constellations, Figure 3 Grids, and Block Fading -/

/-- Predicate asserting that $m \in \mathcal{M}$ is a nearest constellation point to $x$. -/
def IsNearestConstellationPoint {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (x m : EuclideanSpace ℝ (Fin d)) : Prop :=
  m ∈ M ∧ ∀ m' ∈ M, ‖x - m‖ ≤ ‖x - m'‖
/-- Unfolding equivalence for `IsNearestConstellationPoint`. -/
@[simp, grind =] theorem isNearestConstellationPoint_iff {d : ℕ}
    {M : Finset (EuclideanSpace ℝ (Fin d))} {x m : EuclideanSpace ℝ (Fin d)} :
    IsNearestConstellationPoint M x m ↔ m ∈ M ∧ ∀ m' ∈ M, ‖x - m‖ ≤ ‖x - m'‖ := by rfl
/-- Every nonempty finite constellation $\mathcal{M}$ has a nearest point to $x$. -/
theorem exists_isNearestConstellationPoint {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : EuclideanSpace ℝ (Fin d)) : ∃ m, IsNearestConstellationPoint M x m :=
  Finset.exists_min_image M (fun m ↦ ‖x - m‖) hM
/-- Nearest-point constellation quantizer
$\mathrm{Q}(x) = \mathrm{argmin}_{m_i \in \mathcal{M}} \|x - m_i\|_2$. -/
def constellationQuantizer {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Classical.choose (exists_isNearestConstellationPoint M hM x)
/-- Defining specification for `constellationQuantizer`. -/
theorem constellationQuantizer_spec {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    IsNearestConstellationPoint M x (constellationQuantizer M hM x) :=
  Classical.choose_spec (exists_isNearestConstellationPoint M hM x)
/-- The quantized point $\mathrm{Q}(x)$ belongs to the constellation $\mathcal{M}$. -/
theorem constellationQuantizer_mem {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    constellationQuantizer M hM x ∈ M := (constellationQuantizer_spec M hM x).1
/-- The quantized point $\mathrm{Q}(x)$ minimizes Euclidean distance to $x$ over $\mathcal{M}$. -/
theorem constellationQuantizer_dist_le {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : EuclideanSpace ℝ (Fin d)) {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ M) :
    ‖x - constellationQuantizer M hM x‖ ≤ ‖x - m‖ :=
  (constellationQuantizer_spec M hM x).2 m hm
/-- The constellation quantizer fixes every constellation point $m \in \mathcal{M}$. -/
@[simp] theorem constellationQuantizer_eq_self {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ M) :
    constellationQuantizer M hM m = m := by
  have hle := constellationQuantizer_dist_le M hM m hm
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm
/-- Coordinatewise vector constellation quantizer $(\mathrm{Q}(\mathbf{x}))_i = \mathrm{Q}(x_i)$. -/
def vecConstellationQuantizer {n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ constellationQuantizer M hM (x i)
/-- Defining formula for `vecConstellationQuantizer`. -/
theorem vecConstellationQuantizer_def {n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    vecConstellationQuantizer M hM x = fun i ↦ constellationQuantizer M hM (x i) := by rfl
/-- Coordinate evaluation of `vecConstellationQuantizer`. -/
@[simp, grind =] theorem vecConstellationQuantizer_apply {n d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    vecConstellationQuantizer M hM x i = constellationQuantizer M hM (x i) := by rfl
/-- Every coordinate of `vecConstellationQuantizer M hM x` belongs to $\mathcal{M}$. -/
theorem vecConstellationQuantizer_mem {n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    vecConstellationQuantizer M hM x i ∈ M := constellationQuantizer_mem M hM (x i)
/-- The 1D BPSK constellation $\{-1, +1\}$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def bpskConstellation1D : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)), WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))}
/-- The 1D BPSK constellation `bpskConstellation1D` is nonempty. -/
theorem bpskConstellation1D_nonempty : bpskConstellation1D.Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)), by simp [bpskConstellation1D]⟩
/-- For $x \in \mathbb{R}^1$ with $x_0 \ne 0$, the general nearest-point quantizer on
`bpskConstellation1D` coincides with `scalarSgn (x 0)`. -/
theorem constellationQuantizer_bpsk1D_eq_scalarSgn (x : EuclideanSpace ℝ (Fin 1)) (hx : x 0 ≠ 0) :
    (constellationQuantizer bpskConstellation1D bpskConstellation1D_nonempty x) 0 =
      scalarSgn (x 0) := by
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  let mNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  let mPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hmNeg : mNeg ∈ bpskConstellation1D := by simp [bpskConstellation1D, mNeg]
  have hmPos : mPos ∈ bpskConstellation1D := by simp [bpskConstellation1D, mPos]
  let q : EuclideanSpace ℝ (Fin 1) :=
    constellationQuantizer bpskConstellation1D bpskConstellation1D_nonempty x
  have hmem : q ∈ bpskConstellation1D :=
    constellationQuantizer_mem bpskConstellation1D bpskConstellation1D_nonempty x
  have hmem' : q = mNeg ∨ q = mPos := by
    simpa only [bpskConstellation1D, Finset.mem_insert, Finset.mem_singleton] using hmem
  change q 0 = scalarSgn (x 0)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hle : ‖x - q‖ ≤ ‖x - mNeg‖ :=
      constellationQuantizer_dist_le bpskConstellation1D bpskConstellation1D_nonempty x hmNeg
    rcases hmem' with hq | hq
    · rw [hq, scalarSgn_of_nonpos hneg.le]
    · rw [hq, hnorm1, hnorm1] at hle
      change |x 0 - 1| ≤ |x 0 - (-1)| at hle
      have hsq : (x 0 - 1) ^ 2 ≤ (x 0 - (-1)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
  · have hle : ‖x - q‖ ≤ ‖x - mPos‖ :=
      constellationQuantizer_dist_le bpskConstellation1D bpskConstellation1D_nonempty x hmPos
    rcases hmem' with hq | hq
    · rw [hq, hnorm1, hnorm1] at hle
      change |x 0 - (-1)| ≤ |x 0 - 1| at hle
      have hsq : (x 0 - (-1)) ^ 2 ≤ (x 0 - 1) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
    · rw [hq, scalarSgn_of_pos hpos]
/-- Maximum Euclidean symbol norm $\max_{m_i \in \mathcal{M}} \|m_i\|_2$ of $\mathcal{M}$. -/
def constellationMaxNorm {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty) : ℝ :=
  M.sup' hM (fun m ↦ ‖m‖)
/-- Defining formula for `constellationMaxNorm`. -/
theorem constellationMaxNorm_def {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) : constellationMaxNorm M hM = M.sup' hM (fun m ↦ ‖m‖) := by rfl
/-- Every point $m \in \mathcal{M}$ has norm at most `constellationMaxNorm M hM`. -/
theorem le_constellationMaxNorm {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ M) :
    ‖m‖ ≤ constellationMaxNorm M hM :=
  Finset.le_sup' (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) hm
/-- `constellationMaxNorm M hM` is always nonnegative. -/
theorem constellationMaxNorm_nonneg {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) : 0 ≤ constellationMaxNorm M hM := by
  obtain ⟨m, hm⟩ := hM
  exact (norm_nonneg m).trans (le_constellationMaxNorm M ⟨m, hm⟩ hm)
/-- The $n$-user search box
$B_n = \{\mathbf{x} \mid \forall i,\, \|x_i\|_2 \le \max_{m_j \in \mathcal{M}} \|m_j\|_2\}$. -/
def constellationBox (n : ℕ) {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin n, ‖x i‖ ≤ constellationMaxNorm M hM}
/-- Defining formula for `constellationBox`. -/
theorem constellationBox_def (n : ℕ) {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) : constellationBox n M hM =
      {x | ∀ i : Fin n, ‖x i‖ ≤ constellationMaxNorm M hM} := by rfl
/-- Membership in `constellationBox n M hM`. -/
@[simp, grind =] theorem mem_constellationBox_iff {n d : ℕ}
    {M : Finset (EuclideanSpace ℝ (Fin d))} {hM : M.Nonempty}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    x ∈ constellationBox n M hM ↔ ∀ i : Fin n, ‖x i‖ ≤ constellationMaxNorm M hM := by rfl
/-- The search box `constellationBox n M hM` is nonempty. -/
theorem constellationBox_nonempty (n : ℕ) {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) : (constellationBox n M hM).Nonempty :=
  ⟨0, fun _ ↦ by simpa using constellationMaxNorm_nonneg M hM⟩
/-- Block-fading / multi-dimensional channel action
$(\mathbf{H}\mathbf{x})_i = \sum_{j=1}^n H_{i,j} x_j$. -/
def blockMulVec {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin m → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ ∑ j : Fin n, H i j • x j
/-- Defining formula for `blockMulVec`. -/
theorem blockMulVec_def {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    blockMulVec H x = fun i ↦ ∑ j : Fin n, H i j • x j := by rfl
/-- Coordinate evaluation of `blockMulVec`. -/
@[simp, grind =] theorem blockMulVec_apply {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    blockMulVec H x i = ∑ j : Fin n, H i j • x j := by rfl
/-- Linearity of `blockMulVec` in addition. -/
theorem blockMulVec_add {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x z : Fin n → EuclideanSpace ℝ (Fin d)) :
    blockMulVec H (x + z) = blockMulVec H x + blockMulVec H z := by
  funext i; simp [blockMulVec, smul_add, Finset.sum_add_distrib]
/-- Linearity of `blockMulVec` in scalar multiplication. -/
theorem blockMulVec_smul {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (a : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : blockMulVec H (a • x) = a • blockMulVec H x := by
  funext i; simp only [blockMulVec_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm (H i j) a (x j)
/-- Squared Euclidean norm $\|\mathbf{v}\|_2^2 = \sum_{i=1}^m \|v_i\|_2^2$. -/
def blockSqNorm {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
/-- Defining formula for `blockSqNorm`. -/
theorem blockSqNorm_def {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    blockSqNorm v = ∑ i : Fin m, ‖v i‖ ^ 2 := by rfl
/-- Least-squares objective $g(\mathbf{x}) = \|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2$ for general
or finite-blocklength constellations. -/
def generalLeastSquaresObj {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  blockSqNorm (y - blockMulVec H x)
/-- Defining formula for `generalLeastSquaresObj`. -/
theorem generalLeastSquaresObj_def {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    generalLeastSquaresObj H y x = blockSqNorm (y - blockMulVec H x) := by rfl
/-- Convexity of the general / finite-blocklength least-squares objective
$g(\mathbf{x}) = \|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2$. -/
theorem convexOn_generalLeastSquaresObj {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (generalLeastSquaresObj H y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : y - blockMulVec H (a • u + b • v) =
      a • (y - blockMulVec H u) + b • (y - blockMulVec H v) := by
    funext i
    rw [blockMulVec_add, blockMulVec_smul, blockMulVec_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub]
    calc y i - (a • blockMulVec H u i + b • blockMulVec H v i)
        = (a + b) • y i - (a • blockMulVec H u i + b • blockMulVec H v i) := by rw [hab, one_smul]
      _ = a • y i - a • blockMulVec H u i + (b • y i - b • blockMulVec H v i) := by
          rw [add_smul]; abel
  simp only [generalLeastSquaresObj_def, blockSqNorm_def, haff, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let p := y i - blockMulVec H u i
  let q := y i - blockMulVec H v i
  have htri : ‖a • p + b • q‖ ≤ a * ‖p‖ + b * ‖q‖ := by
    calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
      _ = a * ‖p‖ + b * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • p + b • q‖ ^ 2 ≤ (a * ‖p‖ + b * ‖q‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - (a * ‖p‖ + b * ‖q‖) ^ 2 =
      (a + b) * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) - (a * ‖p‖ + b * ‖q‖) ^ 2 := by rw [hab, one_mul]
  have hring : (a + b) * (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) - (a * ‖p‖ + b * ‖q‖) ^ 2 =
      a * b * (‖p‖ - ‖q‖) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (‖p‖ - ‖q‖) ^ 2 := by positivity
  linarith
/-- The box-constrained least-squares minimizer set $S = \mathrm{argmin}_{\mathbf{x} \in B_n}
\|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2$. -/
def generalIsqBoxMinimizerSet {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x ∈ constellationBox n M hM | ∀ z ∈ constellationBox n M hM,
    generalLeastSquaresObj H y x ≤ generalLeastSquaresObj H y z}
/-- Defining formula for `generalIsqBoxMinimizerSet`. -/
theorem generalIsqBoxMinimizerSet_def {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    generalIsqBoxMinimizerSet M hM H y = {x ∈ constellationBox n M hM |
      ∀ z ∈ constellationBox n M hM,
        generalLeastSquaresObj H y x ≤ generalLeastSquaresObj H y z} := by rfl
/-- The generalized ISQ decoded output set $\mathrm{Q}(\mathrm{argmin}_{\mathbf{x} \in B_n}
\|\mathbf{y} - \mathbf{H}\mathbf{x}\|_2^2)$. -/
def generalIsqSolutionSet {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  vecConstellationQuantizer M hM '' generalIsqBoxMinimizerSet M hM H y
/-- Defining formula for `generalIsqSolutionSet`. -/
theorem generalIsqSolutionSet_def {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    generalIsqSolutionSet M hM H y =
      vecConstellationQuantizer M hM '' generalIsqBoxMinimizerSet M hM H y := by rfl
/-- The $\ell_\infty$-projection minimizer set $P_A(\mathbf{y})$ on
$(\text{EuclideanSpace } \mathbb{R} (\text{Fin } d))^n$. -/
def generalLinfProjSet {n d : ℕ} (A : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x ∈ A | ∀ z ∈ A, ‖y - x‖ ≤ ‖y - z‖}
/-- Defining formula for `generalLinfProjSet`. -/
theorem generalLinfProjSet_def {n d : ℕ} (A : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    generalLinfProjSet A y = {x ∈ A | ∀ z ∈ A, ‖y - x‖ ≤ ‖y - z‖} := by rfl
/-- The generalized randomized ISQ (r-ISQ) decoded output set $\mathrm{Q}(P_S(\mathbf{x}_r))$. -/
def generalRisqSolutionSet {n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (S : Set (Fin n → EuclideanSpace ℝ (Fin d))) (xr : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  vecConstellationQuantizer M hM '' generalLinfProjSet S xr
/-- Defining formula for `generalRisqSolutionSet`. -/
theorem generalRisqSolutionSet_def {n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (S : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (xr : Fin n → EuclideanSpace ℝ (Fin d)) : generalRisqSolutionSet M hM S xr =
      vecConstellationQuantizer M hM '' generalLinfProjSet S xr := by rfl
/-- Every generalized r-ISQ output takes coordinate values in $\mathcal{M}$. -/
theorem generalRisqSolutionSet_mem_constellation {n d : ℕ}
    (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (S : Set (Fin n → EuclideanSpace ℝ (Fin d))) (xr x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : x ∈ generalRisqSolutionSet M hM S xr) (i : Fin n) : x i ∈ M := by
  rcases hx with ⟨z, _, rfl⟩; exact vecConstellationQuantizer_mem M hM z i
/-- The $\ell_\infty$ (coordinatewise supremum) norm $\|v\|_\infty$ of a symbol vector. -/
def symbolLinfNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := ‖WithLp.ofLp v‖
/-- Defining formula for `symbolLinfNorm`. -/
theorem symbolLinfNorm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    symbolLinfNorm v = ‖WithLp.ofLp v‖ := by rfl
/-- Equivalence of $\ell_\infty$ and $\ell_2$ symbol norms (lower bound):
$\|v\|_\infty \le \|v\|_2$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem symbolLinfNorm_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : symbolLinfNorm v ≤ ‖v‖ := by
  rw [symbolLinfNorm_def, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  have hle : ‖v i‖ ^ 2 ≤ ∑ j : Fin d, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
  rw [← EuclideanSpace.norm_sq_eq] at hle
  exact (abs_le_of_sq_le_sq' hle (norm_nonneg v)).2
/-- Equivalence of $\ell_\infty$ and $\ell_2$ symbol norms (upper bound):
$\|v\|_2 \le \sqrt{d}\,\|v\|_\infty$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_le_sqrt_mul_symbolLinfNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ Real.sqrt (d : ℝ) * symbolLinfNorm v := by
  have hnn : 0 ≤ Real.sqrt (d : ℝ) * symbolLinfNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (abs_le_of_sq_le_sq' ?_ hnn).2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (symbolLinfNorm v) ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp v) i) 2
    _ = (d : ℝ) * (symbolLinfNorm v) ^ 2 := by simp
/-- Specification of a scalar grid $\mathcal{G}_{1,\epsilon}$ for a general constellation
$\mathcal{M}$. -/
def IsGeneralScalarGrid {d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d))) (hM : M.Nonempty)
    (ε : ℝ) (G : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ constellationMaxNorm M hM →
    ∃ g ∈ G, symbolLinfNorm (x - g) ≤ ε) ∧
  (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ε ≤ symbolLinfNorm (g₁ - g₂)) ∧
  (∀ g ∈ G, ‖g‖ ≤ constellationMaxNorm M hM)
/-- Unfolding equivalence for `IsGeneralScalarGrid`. -/
theorem isGeneralScalarGrid_iff {d : ℕ} {M : Finset (EuclideanSpace ℝ (Fin d))} {hM : M.Nonempty}
    {ε : ℝ} {G : Finset (EuclideanSpace ℝ (Fin d))} : IsGeneralScalarGrid M hM ε G ↔
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ constellationMaxNorm M hM →
        ∃ g ∈ G, symbolLinfNorm (x - g) ≤ ε) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ε ≤ symbolLinfNorm (g₁ - g₂)) ∧
      (∀ g ∈ G, ‖g‖ ≤ constellationMaxNorm M hM) := by rfl
/-- The perturbed 1-user grid $\mathcal{G}_{1,\epsilon,\delta} = \{g + \delta \mid g \in G\}$. -/
def perturbedScalarGrid {d : ℕ} (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ g ∈ G, x = g + δ}
/-- Defining formula for `perturbedScalarGrid`. -/
theorem perturbedScalarGrid_def {d : ℕ} (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : EuclideanSpace ℝ (Fin d)) : perturbedScalarGrid G δ = {x | ∃ g ∈ G, x = g + δ} := by rfl
/-- The $n$-user perturbed product grid $\mathcal{G}_{n,\epsilon,\boldsymbol{\delta}}$. -/
def perturbedProductGrid {n d : ℕ} (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin n, x i ∈ perturbedScalarGrid G (δ i)}
/-- Defining formula for `perturbedProductGrid`. -/
theorem perturbedProductGrid_def {n d : ℕ} (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) : perturbedProductGrid G δ =
      {x | ∀ i : Fin n, x i ∈ perturbedScalarGrid G (δ i)} := by rfl
/-- The generalized $(\epsilon, \boldsymbol{\delta})$-ISQ decoded output set
$\hat{\mathbf{x}}_{\epsilon,\boldsymbol{\delta}}$. -/
def generalGridIsqSolutionSet {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  vecConstellationQuantizer M hM '' {x ∈ perturbedProductGrid G δ | ∀ z ∈ perturbedProductGrid G δ,
      generalLeastSquaresObj H y x ≤ generalLeastSquaresObj H y z}
/-- Defining formula for `generalGridIsqSolutionSet`. -/
theorem generalGridIsqSolutionSet_def {m n d : ℕ} (M : Finset (EuclideanSpace ℝ (Fin d)))
    (hM : M.Nonempty) (G : Finset (EuclideanSpace ℝ (Fin d)))
    (δ : Fin n → EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) : generalGridIsqSolutionSet M hM G δ H y =
      vecConstellationQuantizer M hM '' {x ∈ perturbedProductGrid G δ |
        ∀ z ∈ perturbedProductGrid G δ,
          generalLeastSquaresObj H y x ≤ generalLeastSquaresObj H y z} := by rfl
/-- The 5-point 1D scalar grid $\{-2/3, -1/3, 0, 1/3, 2/3\}$ ($\epsilon = 1/3$) from Fig. 3(a). -/
def fig3BpskGrid : Finset ℝ := {-2 / 3, -1 / 3, 0, 1 / 3, 2 / 3}
/-- Defining formula for `fig3BpskGrid`. -/
theorem fig3BpskGrid_def : fig3BpskGrid = {-2 / 3, -1 / 3, 0, 1 / 3, 2 / 3} := by rfl
/-- The Figure 3(a) BPSK scalar grid has cardinality $5$. -/
theorem fig3BpskGrid_card : fig3BpskGrid.card = 5 := by
  rw [fig3BpskGrid_def]; repeat' rw [Finset.card_insert_of_notMem (by simp; norm_num)]
  simp
/-- Every point of `fig3BpskGrid` lies in $[-1, 1]$. -/
theorem fig3BpskGrid_mem_Icc {g : ℝ} (hg : g ∈ fig3BpskGrid) : g ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [fig3BpskGrid_def, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
/-- Every point $x \in [-1, 1]$ is within distance $\epsilon = 1/3$ of `fig3BpskGrid`. -/
theorem fig3BpskGrid_cover {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ g ∈ fig3BpskGrid, |x - g| ≤ 1 / 3 := by
  rcases hx with ⟨hx1, hx2⟩
  by_cases h1 : x ≤ -1 / 2
  · exact ⟨-2 / 3, by simp [fig3BpskGrid], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_cases h2 : x ≤ -1 / 6
  · exact ⟨-1 / 3, by simp [fig3BpskGrid], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_cases h3 : x ≤ 1 / 6
  · exact ⟨0, by simp [fig3BpskGrid], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_cases h4 : x ≤ 1 / 2
  · exact ⟨1 / 3, by simp [fig3BpskGrid], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨2 / 3, by simp [fig3BpskGrid], abs_le.mpr ⟨by linarith, by linarith⟩⟩
/-- Distinct grid points in `fig3BpskGrid` are separated by at least $\epsilon = 1/3$. -/
theorem fig3BpskGrid_sep {g₁ g₂ : ℝ} (hg₁ : g₁ ∈ fig3BpskGrid) (hg₂ : g₂ ∈ fig3BpskGrid)
    (hne : g₁ ≠ g₂) : (1 / 3 : ℝ) ≤ |g₁ - g₂| := by
  simp only [fig3BpskGrid_def, Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
  rcases hg₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hg₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | norm_num
/-- The 25-point 2D scalar grid $\{-2/3, -1/3, 0, 1/3, 2/3\}^2$ for 4-PSK from Fig. 3(b). -/
def fig3QpskGrid : Finset (ℝ × ℝ) := fig3BpskGrid ×ˢ fig3BpskGrid
/-- Defining formula for `fig3QpskGrid`. -/
theorem fig3QpskGrid_def : fig3QpskGrid = fig3BpskGrid ×ˢ fig3BpskGrid := by rfl
/-- The Figure 3(b) 4-PSK scalar grid has cardinality $25$. -/
theorem fig3QpskGrid_card : fig3QpskGrid.card = 25 := by
  rw [fig3QpskGrid_def, Finset.card_product, fig3BpskGrid_card]
/-- Every point $p \in [-1, 1]^2$ is within $\ell_\infty$-distance $1/3$ of `fig3QpskGrid`. -/
theorem fig3QpskGrid_cover {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1)
    (hp2 : p.2 ∈ Set.Icc (-1 : ℝ) 1) : ∃ g ∈ fig3QpskGrid, max |p.1 - g.1| |p.2 - g.2| ≤ 1 / 3 := by
  obtain ⟨g₁, hg₁, h1⟩ := fig3BpskGrid_cover hp1
  obtain ⟨g₂, hg₂, h2⟩ := fig3BpskGrid_cover hp2
  exact ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, max_le h1 h2⟩
/-- Distinct grid points in `fig3QpskGrid` have $\ell_\infty$-separation at least $1/3$. -/
theorem fig3QpskGrid_sep {g₁ g₂ : ℝ × ℝ} (hg₁ : g₁ ∈ fig3QpskGrid) (hg₂ : g₂ ∈ fig3QpskGrid)
    (hne : g₁ ≠ g₂) : (1 / 3 : ℝ) ≤ max |g₁.1 - g₂.1| |g₁.2 - g₂.2| := by
  rw [fig3QpskGrid_def, Finset.mem_product] at hg₁ hg₂
  by_cases h1 : g₁.1 = g₂.1
  · have h2 : g₁.2 ≠ g₂.2 := fun h ↦ hne (Prod.ext h1 h)
    exact (fig3BpskGrid_sep hg₁.2 hg₂.2 h2).trans (le_max_right _ _)
  · exact (fig3BpskGrid_sep hg₁.1 hg₂.1 h1).trans (le_max_left _ _)
/-- Adjacent points in `fig3BpskGrid` have distance exactly $1/3$, refuting strict separation
$|g_1 - g_2| > 1/3$. -/
theorem fig3BpskGrid_sep_not_strict :
    ∃ g₁ ∈ fig3BpskGrid, ∃ g₂ ∈ fig3BpskGrid, g₁ ≠ g₂ ∧ ¬ ((1 / 3 : ℝ) < |g₁ - g₂|) := by
  refine ⟨0, by simp [fig3BpskGrid], 1 / 3, by simp [fig3BpskGrid], by norm_num, by norm_num⟩
/-- Every point of `fig3QpskGrid` lies inside the closed unit Euclidean disk ($g_1^2 + g_2^2 \le 1$,
with maximum $8/9$ at $(\pm 2/3, \pm 2/3)$). -/
theorem fig3QpskGrid_norm_sq_le_one {g : ℝ × ℝ} (hg : g ∈ fig3QpskGrid) :
    g.1 ^ 2 + g.2 ^ 2 ≤ 1 := by
  rw [fig3QpskGrid_def, Finset.mem_product] at hg
  have hsq : ∀ t ∈ fig3BpskGrid, t ^ 2 ≤ 4 / 9 := fun t ht ↦ by
    simp only [fig3BpskGrid_def, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  linarith [hsq g.1 hg.1, hsq g.2 hg.2]
/-- Standard 2D 4-PSK constellation $\{(\pm 1, 0), (0, \pm 1)\} \subset \mathbb{R}^2$. -/
def qpskConstellation2D : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]}
/-- Defining formula for `qpskConstellation2D`. -/
theorem qpskConstellation2D_def : qpskConstellation2D =
    {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![0, -1]} := by
  rfl
/-- `qpskConstellation2D` is nonempty. -/
theorem qpskConstellation2D_nonempty : qpskConstellation2D.Nonempty := by
  rw [qpskConstellation2D_def]; exact Finset.insert_nonempty _ _
private lemma constellationMaxNorm_bpsk1D :
    constellationMaxNorm bpskConstellation1D bpskConstellation1D_nonempty = 1 := by
  refine le_antisymm ?_ ?_
  · rw [constellationMaxNorm_def]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    simp only [bpskConstellation1D, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;>
      simp [EuclideanSpace.norm_eq]
  · have hmem : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ bpskConstellation1D := by
      simp [bpskConstellation1D]
    have hle := le_constellationMaxNorm bpskConstellation1D bpskConstellation1D_nonempty hmem
    simpa [EuclideanSpace.norm_eq] using hle
private lemma constellationMaxNorm_qpsk2D :
    constellationMaxNorm qpskConstellation2D qpskConstellation2D_nonempty = 1 := by
  refine le_antisymm ?_ ?_
  · rw [constellationMaxNorm_def]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    simp only [qpskConstellation2D_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · have hmem : WithLp.toLp 2 ![1, 0] ∈ qpskConstellation2D := by simp [qpskConstellation2D_def]
    have hle := le_constellationMaxNorm qpskConstellation2D qpskConstellation2D_nonempty hmem
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two] using hle
/-- The embedded 5-point BPSK scalar grid satisfies `IsGeneralScalarGrid` at $\epsilon = 1/3$. -/
theorem fig3BpskGrid_isGeneralScalarGrid :
    IsGeneralScalarGrid bpskConstellation1D bpskConstellation1D_nonempty (1 / 3)
      (fig3BpskGrid.image (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) := by
  classical
  rw [isGeneralScalarGrid_iff, constellationMaxNorm_bpsk1D]
  refine ⟨fun x hx ↦ ?_, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_, fun g hg ↦ ?_⟩
  · have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : |x 0| ≤ 1 := by simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one] using hx
      exact abs_le.mp h1
    obtain ⟨t, ht, hdist⟩ := fig3BpskGrid_cover hx0
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [symbolLinfNorm_def, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i; simpa [Real.norm_eq_abs] using hdist
  · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hg₂
    have htne : t₁ ≠ t₂ := fun h ↦ hne (by subst h; rfl)
    have hle := norm_le_pi_norm (WithLp.ofLp (WithLp.toLp 2 (fun _ : Fin 1 ↦ t₁) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ t₂))) 0
    exact (fig3BpskGrid_sep ht₁ ht₂ htne).trans
      (by simpa [symbolLinfNorm_def, Real.norm_eq_abs] using hle)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have ht1 : |t| ≤ 1 := abs_le.mpr (fig3BpskGrid_mem_Icc ht)
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one] using ht1
/-- The embedded 25-point 4-PSK scalar grid satisfies `IsGeneralScalarGrid` at $\epsilon = 1/3$. -/
theorem fig3QpskGrid_isGeneralScalarGrid :
    IsGeneralScalarGrid qpskConstellation2D qpskConstellation2D_nonempty (1 / 3)
      (fig3QpskGrid.image (fun p ↦ WithLp.toLp 2 ![p.1, p.2])) := by
  classical
  rw [isGeneralScalarGrid_iff, constellationMaxNorm_qpsk2D]
  refine ⟨fun x hx ↦ ?_, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_, fun g hg ↦ ?_⟩
  · have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (WithLp.ofLp x) 0).trans
        ((symbolLinfNorm_le_norm x).trans hx)))
    have hx1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (WithLp.ofLp x) 1).trans
        ((symbolLinfNorm_le_norm x).trans hx)))
    obtain ⟨p, hp, hdist⟩ := fig3QpskGrid_cover (p := (x 0, x 1)) hx0 hx1
    refine ⟨WithLp.toLp 2 ![p.1, p.2], Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [symbolLinfNorm_def, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · simpa [Real.norm_eq_abs] using (le_max_left _ _).trans hdist
    · simpa [Real.norm_eq_abs] using (le_max_right _ _).trans hdist
  · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hg₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by subst h; rfl)
    have h0 : |p₁.1 - p₂.1| ≤ symbolLinfNorm (WithLp.toLp 2 ![p₁.1, p₁.2] -
        WithLp.toLp 2 ![p₂.1, p₂.2]) := by
      simpa [symbolLinfNorm_def, Real.norm_eq_abs] using
        norm_le_pi_norm (WithLp.ofLp (WithLp.toLp 2 ![p₁.1, p₁.2] - WithLp.toLp 2 ![p₂.1, p₂.2])) 0
    have h1 : |p₁.2 - p₂.2| ≤ symbolLinfNorm (WithLp.toLp 2 ![p₁.1, p₁.2] -
        WithLp.toLp 2 ![p₂.1, p₂.2]) := by
      simpa [symbolLinfNorm_def, Real.norm_eq_abs] using
        norm_le_pi_norm (WithLp.ofLp (WithLp.toLp 2 ![p₁.1, p₁.2] - WithLp.toLp 2 ![p₂.1, p₂.2])) 1
    exact (fig3QpskGrid_sep hp₁ hp₂ hpne).trans (max_le h0 h1)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_one.mpr (fig3QpskGrid_norm_sq_le_one hp)
/-- The symbol error support $\{j \in \mathrm{Fin}\, n \mid x_j \ne x_{0,j}\}$. -/
def generalErrorSupport {n d : ℕ} (x x0 : Fin n → EuclideanSpace ℝ (Fin d)) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ x j ≠ x0 j)
/-- Defining formula for `generalErrorSupport`. -/
theorem generalErrorSupport_def {n d : ℕ} (x x0 : Fin n → EuclideanSpace ℝ (Fin d)) :
    generalErrorSupport x x0 = Finset.univ.filter (fun j ↦ x j ≠ x0 j) := by rfl
/-- Membership in `generalErrorSupport x x0`. -/
@[simp, grind =] theorem mem_generalErrorSupport_iff {n d : ℕ}
    {x x0 : Fin n → EuclideanSpace ℝ (Fin d)} {j : Fin n} :
    j ∈ generalErrorSupport x x0 ↔ x j ≠ x0 j := by simp [generalErrorSupport]
/-- The number of symbol errors $\|\mathbf{x} - \mathbf{x}_0\|_0$. -/
def generalNumSymbolErrors {n d : ℕ} (x x0 : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (generalErrorSupport x x0).card
/-- Defining formula for `generalNumSymbolErrors`. -/
theorem generalNumSymbolErrors_def {n d : ℕ} (x x0 : Fin n → EuclideanSpace ℝ (Fin d)) :
    generalNumSymbolErrors x x0 = (generalErrorSupport x x0).card := by rfl
/-- Predicate stating that a constellation $\mathcal{C}$ has minimum Euclidean distance
$d_{\min}$. -/
def HasMinDistance {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (dmin : ℝ) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → dmin ≤ ‖c₁ - c₂‖
/-- Unfolding equivalence for `HasMinDistance`. -/
theorem hasMinDistance_iff {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {dmin : ℝ} :
    HasMinDistance C dmin ↔ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → dmin ≤ ‖c₁ - c₂‖ := by rfl
/-- Minimum-distance squared-norm lower bound
$\sum_{j=1}^n \|x_j - x_{0,j}\|_2^2 \ge k' n d_{\min}^2$. -/
theorem sum_norm_sub_sq_ge_mul_dmin_sq {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {dmin k' : ℝ} (hC : HasMinDistance C dmin) (hdmin : 0 ≤ dmin)
    {x x0 : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, x j ∈ C) (hx0 : ∀ j, x0 j ∈ C)
    (herr : k' * (n : ℝ) ≤ (generalNumSymbolErrors x x0 : ℝ)) :
    k' * (n : ℝ) * dmin ^ 2 ≤ ∑ j : Fin n, ‖x j - x0 j‖ ^ 2 := by
  calc k' * (n : ℝ) * dmin ^ 2 ≤ (generalNumSymbolErrors x x0 : ℝ) * dmin ^ 2 :=
      mul_le_mul_of_nonneg_right herr (sq_nonneg dmin)
    _ = ∑ _j ∈ generalErrorSupport x x0, dmin ^ 2 := by simp [generalNumSymbolErrors_def]
    _ ≤ ∑ j ∈ generalErrorSupport x x0, ‖x j - x0 j‖ ^ 2 := Finset.sum_le_sum fun j hj ↦
        pow_le_pow_left₀ hdmin (hC (x j) (hx j) (x0 j) (hx0 j)
          (mem_generalErrorSupport_iff.mp hj)) 2
    _ ≤ ∑ j : Fin n, ‖x j - x0 j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖x j - x0 j‖
/-- Measurability of $H \mapsto \|\mathbf{H}\mathbf{c}\|_2^2$. -/
private lemma measurable_sqNorm_mulVec {m n : ℕ} (c : Fin n → ℝ) :
    Measurable (fun H : Matrix (Fin m) (Fin n) ℝ ↦ sqNorm (H.mulVec c)) := by
  simp only [sqNorm_def, Matrix.mulVec, dotProduct]; fun_prop
/-- Chernoff / Markov upper bound on the lower tail of $\|\mathbf{H}\mathbf{c}\|_2^2$ under
`gaussianChannelMeasure m n` for any $t \ge 0$ and threshold $B \in \mathbb{R}$. -/
theorem measureReal_sqNorm_mulVec_lt_le_exp_mul_rpow (m n : ℕ) (c : Fin n → ℝ)
    {t B : ℝ} (ht : 0 ≤ t) : (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} ≤
      Real.exp (t * B) * (1 + 2 * t * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {H | sqNorm (H.mulVec c) < B}
  have hS : MeasurableSet S := measurableSet_lt (measurable_sqNorm_mulVec c) measurable_const
  have hind_le : ∀ H : Matrix (Fin m) (Fin n) ℝ,
      S.indicator (fun _ ↦ (1 : ℝ)) H ≤ Real.exp (t * B) * Real.exp (-t * sqNorm (H.mulVec c)) := by
    intro H
    by_cases hH : H ∈ S
    · rw [Set.indicator_of_mem hH, ← Real.exp_add]
      have hlt : sqNorm (H.mulVec c) < B := hH
      exact Real.one_le_exp (by nlinarith)
    · rw [Set.indicator_of_notMem hH]; positivity
  have hint_exp : Integrable (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-t * sqNorm (H.mulVec c))) (gaussianChannelMeasure m n) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((measurable_sqNorm_mulVec c).const_mul (-t)).exp.aestronglyMeasurable)
      (ae_of_all _ fun H ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := sqNorm_nonneg (H.mulVec c); nlinarith
  have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hS)
    (hint_exp.const_mul (Real.exp (t * B))) hind_le
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, integral_const_mul,
    integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure m n c ht] at hmono
  exact hmono
/-- Multi-dimensional tail bound for general and finite-blocklength constellations in
$\mathbb{R}^d$ ($d \ge 1$) with minimum distance $d_{\min} > 0$, proved via Pigeonhole across the
$d$ signal dimensions and the 1D Chernoff bound. -/
theorem generalConstellation_tail_bound {α k' dmin : ℝ} {d : ℕ} (hd : 1 ≤ d) (hα : 0 < α)
    (hk' : 0 < k') (hdmin : 0 < dmin) :
    ∃ a > 0, ∃ n0 : ℕ, ∀ n > n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → EuclideanSpace ℝ (Fin d),
        k' * (n : ℝ) * dmin ^ 2 ≤ ∑ j : Fin n, ‖c j‖ ^ 2 →
        (gaussianChannelMeasure m n).real
          {H | blockSqNorm (blockMulVec H c) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
            Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let a : ℝ := α / 8
  have ha : 0 < a := by dsimp [a]; positivity
  let kEff : ℝ := k' * dmin ^ 2 / (d : ℝ)
  have hkEff : 0 < kEff := by dsimp [kEff]; positivity
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max ((2 * kEff)⁻¹ ^ 2) 1)
  refine ⟨a, ha, n0, fun n hn m hm c hc ↦ ?_⟩
  have hsum_eq : ∑ j : Fin n, ‖c j‖ ^ 2 = ∑ r : Fin d, ∑ j : Fin n, (c j r) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hex_r : ∃ r₀ : Fin d, kEff * (n : ℝ) ≤ ∑ j : Fin n, (c j r₀) ^ 2 := by
    by_contra! hlt
    have htot : ∑ r : Fin d, ∑ j : Fin n, (c j r) ^ 2 < ∑ _r : Fin d, kEff * (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun r _ ↦ hlt r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hprod : (d : ℝ) * (kEff * (n : ℝ)) = k' * (n : ℝ) * dmin ^ 2 := by
      dsimp [kEff]; field_simp [hd_pos.ne']
    linarith
  obtain ⟨r₀, hr₀⟩ := hex_r
  let c0 : Fin n → ℝ := fun j ↦ c j r₀
  have hdom : ∀ H : Matrix (Fin m) (Fin n) ℝ,
      sqNorm (H.mulVec c0) ≤ blockSqNorm (blockMulVec H c) := fun H ↦ by
    rw [sqNorm_def, blockSqNorm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : (blockMulVec H c i) r₀ = H.mulVec c0 i := by
      rw [blockMulVec_apply]; simp [Matrix.mulVec, dotProduct, c0]
    rw [← hcoord, EuclideanSpace.norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun r : Fin d ↦ ‖(blockMulVec H c i).ofLp r‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
    simpa [Real.norm_eq_abs, sq_abs] using hle
  have hsub : {H : Matrix (Fin m) (Fin n) ℝ |
      blockSqNorm (blockMulVec H c) < a * (n : ℝ) * Real.log (n : ℝ)} ⊆
      {H | sqNorm (H.mulVec c0) < a * (n : ℝ) * Real.log (n : ℝ)} :=
    fun H hH ↦ lt_of_le_of_lt (hdom H) hH
  have hgt : max ((2 * kEff)⁻¹ ^ 2) 1 < (n : ℝ) := hn0.trans (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hgt
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hsqrt_le : (2 * kEff)⁻¹ ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * kEff)⁻¹)]
    exact Real.sqrt_le_sqrt ((le_max_left _ _).trans_lt hgt).le
  have hbase_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c0 j) ^ 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hmul : 1 ≤ 2 * kEff * Real.sqrt (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * kEff)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hsq := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hn_pos.le] at hsq
    change kEff * (n : ℝ) ≤ ∑ j : Fin n, (c0 j) ^ 2 at hr₀
    linarith
  have hm_nonpos : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two
  have hrpow : (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c0 j) ^ 2) ^ (-(m : ℝ) / 2) ≤
      Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) := by
    calc (1 + 2 * (1 : ℝ) * ∑ j : Fin n, (c0 j) ^ 2) ^ (-(m : ℝ) / 2)
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(m : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hbase_ge hm_nonpos
      _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-α * (n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn1.le (by norm_num)) (by linarith)
      _ = Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]; dsimp [a]; ring_nf
  refine (measureReal_mono hsub).trans
    ((measureReal_sqNorm_mulVec_lt_le_exp_mul_rpow m n c0 zero_le_one).trans ?_)
  calc Real.exp (1 * (a * (n : ℝ) * Real.log (n : ℝ))) *
        (1 + 2 * 1 * ∑ j : Fin n, (c0 j) ^ 2) ^ (-(m : ℝ) / 2)
      ≤ Real.exp (1 * (a * (n : ℝ) * Real.log (n : ℝ))) *
          Real.exp (-2 * a * (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_nonneg _)
    _ = Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
/-- End-to-end constellation error tail bound: for any constellation $\mathcal{C} \subseteq
\mathbb{R}^d$ ($d \ge 1$) with minimum Euclidean distance $d_{\min} > 0$, any transmitted and
decoded symbol vectors $\mathbf{x}_0, \mathbf{x} \in \mathcal{C}^n$ differing in at least $k' n$
positions satisfy $P(\|\mathbf{H}(\mathbf{x} - \mathbf{x}_0)\|_2^2 < a n \log n) \le
\exp(-a n \log n)$. -/
theorem generalConstellation_error_tail_bound {α k' dmin : ℝ} {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d) (hα : 0 < α) (hk' : 0 < k')
    (hdmin : 0 < dmin) (hC : HasMinDistance C dmin) :
    ∃ a > 0, ∃ n0 : ℕ, ∀ n > n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ x x0 : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, x j ∈ C) → (∀ j, x0 j ∈ C) →
        k' * (n : ℝ) ≤ (generalNumSymbolErrors x x0 : ℝ) →
        (gaussianChannelMeasure m n).real
          {H | blockSqNorm (blockMulVec H (x - x0)) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
            Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨a, ha, n0, htail⟩ := generalConstellation_tail_bound hd hα hk' hdmin
  refine ⟨a, ha, n0, fun n hn m hm x x0 hx hx0 herr ↦
    htail n hn m hm (x - x0) (sum_norm_sub_sq_ge_mul_dmin_sq hC hdmin.le hx hx0 herr)⟩
/-- Unconditional non-degenerate joint-hypothesis witness for `HasMinDistance` and
`generalConstellation_error_tail_bound` using the 2D 4-PSK constellation `qpskConstellation2D`
with minimum distance $\sqrt{2}$, $d = 2$, $n = 2$, $m = 1$, $\alpha = 1/2$, and $k' = 1/2$. -/
theorem exists_generalConstellation_error_tail_witness :
    ∃ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) (α k' dmin : ℝ) (n m : ℕ)
      (x x0 : Fin n → EuclideanSpace ℝ (Fin d)),
      2 ≤ d ∧ 2 ≤ n ∧ 1 ≤ m ∧ 0 < α ∧ 0 < k' ∧ 0 < dmin ∧ HasMinDistance C dmin ∧
        α * (n : ℝ) ≤ (m : ℝ) ∧ (∀ j, x j ∈ C) ∧ (∀ j, x0 j ∈ C) ∧
        1 ≤ generalNumSymbolErrors x x0 ∧
        k' * (n : ℝ) ≤ (generalNumSymbolErrors x x0 : ℝ) := by
  have hmin : HasMinDistance (qpskConstellation2D : Set (EuclideanSpace ℝ (Fin 2)))
      (Real.sqrt 2) := by
    intro c₁ hc₁ c₂ hc₂ hne
    simp only [Finset.mem_coe, qpskConstellation2D_def, Finset.mem_insert,
      Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl | rfl | rfl <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | (rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; apply Real.sqrt_le_sqrt; norm_num)
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he12 : e1 ≠ e2 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [e1, e2] at h0
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e1, e1]
  let x0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e2, e1]
  have hcard : 1 ≤ generalNumSymbolErrors x x0 := by
    have hmem : (0 : Fin 2) ∈ generalErrorSupport x x0 := by
      rw [mem_generalErrorSupport_iff]; exact he12
    rw [generalNumSymbolErrors_def]; exact Finset.card_pos.mpr ⟨0, hmem⟩
  have herr : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) ≤ (generalNumSymbolErrors x x0 : ℝ) := by
    have hcast : (1 : ℝ) ≤ (generalNumSymbolErrors x x0 : ℝ) := by exact_mod_cast hcard
    linarith
  refine ⟨2, (qpskConstellation2D : Set (EuclideanSpace ℝ (Fin 2))), 1 / 2, 1 / 2, Real.sqrt 2,
    2, 1, x, x0, by omega, by omega, by omega, by norm_num, by norm_num,
    Real.sqrt_pos.mpr (by norm_num), hmin, by norm_num, fun j ↦ ?_, fun j ↦ ?_, hcard, herr⟩
  · fin_cases j <;> simp [x, e1, qpskConstellation2D_def]
  · fin_cases j <;> simp [x0, e1, e2, qpskConstellation2D_def]

end Papers.arxiv_1404_2352
end
