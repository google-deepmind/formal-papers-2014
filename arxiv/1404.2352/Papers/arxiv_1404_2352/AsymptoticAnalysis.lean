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
# Asymptotic Analysis of the $(\epsilon, \boldsymbol{\delta})$-Grid and Lemma 1 / Lemma 2

This module formalizes the sound Section V ingredients of Mainak Chowdhury and Andrea Goldsmith,
*"Low-complexity Decoding is Asymptotically Optimal in the SIMO MAC"*, `arXiv:1404.2352v1`, under
standard Lean axioms:

## Main declarations

- **Section V.A — The $(\epsilon, \boldsymbol{\delta})$-Grid and Decoder**:
  `epsDeltaScalarGrid`, `epsDeltaScalarGrid_zero_iff`, `exists_mem_epsDeltaScalarGrid_abs_sub_le`,
  `epsDeltaGrid`, `exists_mem_epsDeltaGrid_norm_sub_le`, `epsDeltaGridMinimizerSet`,
  `epsDeltaISQSolutionSet`.
- **Section V.B — Chi-Squared Tail Bound (Lemma 1) and Grid Laplace Bound**:
  `measureReal_sqNorm_mulVec_lt_le_exp_mul_integral`, `measureReal_sqNorm_mulVec_lt_le_rpow`,
  `measureReal_sqNorm_mulVec_lt_le_of_sum_sq_ge`, `lemma1_sqNorm_mulVec_tail_bound`,
  `lemma1_errorCoeffBox_tail_bound`, `exists_integral_exp_neg_sqNorm_mulVec_le`.
- **Section V.C — Grid Union Bound and Randomized Grid Shift**:
  `gridUnionBoundTerm`, `gridUnionBound`, `gridUnionBound_le_mul_two_rpow`,
  `exists_gridUnionBound_le_two_rpow_neg`, `integral_randomizedGridError_le`.
- **Section V.D — Projection Distance (Lemma 2), Counterexamples, Orthogonal-Column Repair, and
  Sign Preservation**:
  `counterexampleH`, `counterexampleY`, `counterexampleXStar`,
  `exists_gridMinimizer_linfDist_gt_eps`, `not_surjective_linfProj_of_nonempty_nullspace`,
  `exists_mem_epsDeltaGrid_linfDist_le_eps`, `HasOrthogonalCols`,
  `sqNorm_mulVec_eq_sum_of_hasOrthogonalCols`,
  `exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols`,
  `scalarSgn_eq_of_abs_sub_le_of_lt`, `vecSgn_apply_eq_of_norm_sub_le`, `smallCoordSet`,
  `numSymbolErrors_vecSgn_le_add_smallCoordSet`.
- **Section V.E — Near-Zero Coordinate Error Coefficient Box**:
  `smallCoordCoeffBox`, `sub_neg_one_mem_smallCoordCoeffBox`,
  `card_mul_sq_le_sum_sq_of_mem_smallCoordCoeffBox`.

## Source correspondence

`reliable_uncoded_transmission_low_complexity_decoder_journal.tex`:
- Section V, $(\epsilon, \boldsymbol{\delta})$-grid and decoder (`\label{eq:3a}`, lines 385–413):
  `epsDeltaScalarGrid`, `epsDeltaScalarGrid_zero_iff`, `epsDeltaGrid`, `epsDeltaGridMinimizerSet`,
  `epsDeltaISQSolutionSet`.
- Section V, Lemma 1 (`\label{lemma1}`, lines 414–462):
  `measureReal_sqNorm_mulVec_lt_le_exp_mul_integral`, `measureReal_sqNorm_mulVec_lt_le_rpow`,
  `measureReal_sqNorm_mulVec_lt_le_of_sum_sq_ge`, `lemma1_sqNorm_mulVec_tail_bound`,
  `exists_integral_exp_neg_sqNorm_mulVec_le`.
- Section V, grid union bound (`\label{eq:11}`, lines 468–483):
  `gridUnionBoundTerm`, `gridUnionBound`, `gridUnionBound_le_mul_two_rpow`,
  `exists_gridUnionBound_le_two_rpow_neg`, `integral_randomizedGridError_le`.
- Section V, Lemma 2, Figure 2 (`tikzPlotsEpsDelta2.pdf`), and sign preservation
  (`\label{def:projection}`, lines 485–555):
  `exists_gridMinimizer_linfDist_gt_eps`, `not_surjective_linfProj_of_nonempty_nullspace`,
  `exists_mem_epsDeltaGrid_linfDist_le_eps`,
  `exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols`,
  `numSymbolErrors_vecSgn_le_add_smallCoordSet`, `smallCoordCoeffBox`.

## Formalization notes

See `Papers/arxiv_1404_2352/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
and `Papers/arxiv_1404_2352/RISQRefutation.lean`:
1. Lemma 2 (`\label{lemma2}`, lines 502–516): for general non-orthogonal channel matrices
   $\mathbf{H}$, the unquantized grid minimizer $\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}}$
   need not lie within $\ell_\infty$ distance $\epsilon$ of the continuous box-constrained solution
   set $S$ (`exists_gridMinimizer_linfDist_gt_eps`). We prove the two valid statements: every point
   of $S \cap [-1, 1]^n$ lies within $\ell_\infty$ distance $\epsilon$ of a grid point
   (`exists_mem_epsDeltaGrid_linfDist_le_eps`), and when $\mathbf{H}$ has pairwise orthogonal
   columns, a grid minimizer lies within $\ell_\infty$ distance $\epsilon$ of $S$
   (`exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols`).
2. Line 550 surjectivity claim: when $\mathbf{H}$ is underdetermined ($m < n$), the affine solution
   subspace $S = \{\mathbf{x} \mid \mathbf{H}\mathbf{x} = \mathbf{H}\hat{\mathbf{x}}\}$ is
   unbounded, whereas the $\ell_\infty$ projection $P_S(\mathbf{g})$ of any point
   $\mathbf{g} \in [-1, 1]^n$ onto $S$ is uniformly bounded in $\ell_\infty$ norm, so the map
   $\boldsymbol{\delta} \mapsto P_S(\hat{\mathbf{x}}_{\epsilon, \boldsymbol{\delta}})$ cannot be
   surjective onto $S$ (`not_surjective_linfProj_of_nonempty_nullspace`).
3. Theorems 2 and 3 for the actual r-ISQ decoder are
   refuted in `Papers/arxiv_1404_2352/RISQRefutation.lean`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_1404_2352

/-! ### Section V.A: The $(\epsilon, \boldsymbol{\delta})$-Grid and Decoder -/

/-- Shifted 1D grid $\{x \in [-1, 1] \mid \exists z \in \mathbb{Z}, x = z\epsilon + \delta\}$. -/
def epsDeltaScalarGrid (ε δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 | ∃ z : ℤ, x = (z : ℝ) * ε + δ}
/-- Defining formula for `epsDeltaScalarGrid`. -/
theorem epsDeltaScalarGrid_def (ε δ : ℝ) :
    epsDeltaScalarGrid ε δ = {x ∈ Set.Icc (-1 : ℝ) 1 | ∃ z : ℤ, x = (z : ℝ) * ε + δ} := by rfl
/-- Characterization of membership in `epsDeltaScalarGrid ε δ`. -/
@[simp, grind =] theorem mem_epsDeltaScalarGrid_iff {ε δ x : ℝ} :
    x ∈ epsDeltaScalarGrid ε δ ↔ x ∈ Set.Icc (-1 : ℝ) 1 ∧ ∃ z : ℤ, x = (z : ℝ) * ε + δ := by rfl
/-- Every point of `epsDeltaScalarGrid ε δ` lies in $[-1, 1]$. -/
theorem epsDeltaScalarGrid_subset_Icc (ε δ : ℝ) :
    epsDeltaScalarGrid ε δ ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ hx.1
/-- When $\delta \in [-1, 1]$, the shift $\delta$ itself belongs to `epsDeltaScalarGrid ε δ`. -/
theorem delta_mem_epsDeltaScalarGrid (ε : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) :
    δ ∈ epsDeltaScalarGrid ε δ := ⟨hδ, 0, by simp⟩
/-- When $\delta \in [-1, 1]$, `epsDeltaScalarGrid ε δ` is nonempty. -/
theorem epsDeltaScalarGrid_nonempty (ε : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) :
    (epsDeltaScalarGrid ε δ).Nonempty := ⟨δ, delta_mem_epsDeltaScalarGrid ε hδ⟩
/-- For $\delta = 0$ and $M \epsilon = 1$, the grid is $\{z \epsilon \mid z \in [-M, M]\}$. -/
theorem epsDeltaScalarGrid_zero_iff {ε : ℝ} {M : ℕ} (hε : 0 < ε) (hM : (M : ℝ) * ε = 1) {x : ℝ} :
    x ∈ epsDeltaScalarGrid ε 0 ↔ ∃ z ∈ Set.Icc (-(M : ℤ)) (M : ℤ), x = (z : ℝ) * ε := by
  rw [mem_epsDeltaScalarGrid_iff]; constructor
  · rintro ⟨⟨hx1, hx2⟩, z, rfl⟩; rw [add_zero] at hx1 hx2 ⊢; refine ⟨z, ⟨?_, ?_⟩, rfl⟩
    · have h1 : ((-(M : ℤ) : ℤ) : ℝ) * ε ≤ (z : ℝ) * ε := by push_cast; linarith
      exact Int.cast_le.mp (le_of_mul_le_mul_right h1 hε)
    · have h2 : (z : ℝ) * ε ≤ ((M : ℤ) : ℝ) * ε := by push_cast; linarith
      exact Int.cast_le.mp (le_of_mul_le_mul_right h2 hε)
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; refine ⟨⟨?_, ?_⟩, z, by ring⟩
    · have h2 := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hz1) hε.le; push_cast at h2; linarith
    · have h2 := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hz2) hε.le; push_cast at h2; linarith
/-- For $0 < \epsilon \le 2$, $\delta \in \mathbb{R}$, and $x \in [-1, 1]$, there exists
$g \in \mathrm{epsDeltaScalarGrid}\, \epsilon\, \delta$ with $|x - g| \le \epsilon$. -/
theorem exists_mem_epsDeltaScalarGrid_abs_sub_le_of_le_two {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (δ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ g ∈ epsDeltaScalarGrid ε δ, |x - g| ≤ ε := by
  let z : ℤ := ⌊(x - δ) / ε⌋
  let g1 : ℝ := (z : ℝ) * ε + δ
  let g2 : ℝ := ((z + 1 : ℤ) : ℝ) * ε + δ
  have hz_le : (z : ℝ) ≤ (x - δ) / ε := Int.floor_le ((x - δ) / ε)
  have hz_lt : (x - δ) / ε < (z : ℝ) + 1 := Int.lt_floor_add_one ((x - δ) / ε)
  have hg1_le : g1 ≤ x := by have := (le_div_iff₀ hε).mp hz_le; dsimp [g1]; linarith
  have hx_lt_g2 : x < g2 := by have := (div_lt_iff₀ hε).mp hz_lt; dsimp [g2]; push_cast; linarith
  have hg2_eq : g2 = g1 + ε := by dsimp [g1, g2]; push_cast; ring
  by_cases hg1 : -1 ≤ g1
  · refine ⟨g1, ⟨⟨hg1, hg1_le.trans hx.2⟩, z, rfl⟩, ?_⟩; rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at hg1; refine ⟨g2, ⟨⟨hx.1.trans hx_lt_g2.le, by linarith⟩, z + 1, rfl⟩, ?_⟩
    rw [abs_of_nonpos (by linarith)]; linarith
/-- For $\epsilon > 0$ and $\delta, x \in [-1, 1]$, there exists a grid point
$g \in \mathrm{epsDeltaScalarGrid}\, \epsilon\, \delta$ satisfying $|x - g| \le \epsilon$. -/
theorem exists_mem_epsDeltaScalarGrid_abs_sub_le {ε δ x : ℝ} (hε : 0 < ε)
    (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ g ∈ epsDeltaScalarGrid ε δ, |x - g| ≤ ε := by
  by_cases hε2 : ε ≤ 2
  · exact exists_mem_epsDeltaScalarGrid_abs_sub_le_of_le_two hε hε2 δ hx
  · push Not at hε2; refine ⟨δ, delta_mem_epsDeltaScalarGrid ε hδ, ?_⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hδ.1, hδ.2]
/-- For $\epsilon > 0$, the 1-dimensional grid `epsDeltaScalarGrid ε δ` is finite. -/
theorem epsDeltaScalarGrid_finite {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    (epsDeltaScalarGrid ε δ).Finite := by
  refine ((Set.finite_Icc ⌊(-1 - δ) / ε⌋ ⌈(1 - δ) / ε⌉).image
    (fun z : ℤ ↦ (z : ℝ) * ε + δ)).subset ?_
  rintro x ⟨⟨hx1, hx2⟩, z, rfl⟩; refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · exact Int.floor_le_iff.mpr (by
      have := (div_le_iff₀ hε).mpr (by linarith : -1 - δ ≤ z * ε); linarith)
  · exact Int.le_ceil_iff.mpr (by
      have := (le_div_iff₀ hε).mpr (by linarith : (z : ℝ) * ε ≤ 1 - δ); linarith)
/-- The $n$-dimensional $(\epsilon, \boldsymbol{\delta})$-grid inside $[-1, 1]^n$. -/
def epsDeltaGrid (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i ∈ epsDeltaScalarGrid ε (δ i)}
/-- Defining formula for `epsDeltaGrid`. -/
theorem epsDeltaGrid_def (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaGrid n ε δ = {x | ∀ i : Fin n, x i ∈ epsDeltaScalarGrid ε (δ i)} := by rfl
/-- Characterization of membership in `epsDeltaGrid n ε δ`. -/
@[simp, grind =] theorem mem_epsDeltaGrid_iff {n : ℕ} {ε : ℝ} {δ x : Fin n → ℝ} :
    x ∈ epsDeltaGrid n ε δ ↔ ∀ i : Fin n, x i ∈ epsDeltaScalarGrid ε (δ i) := by rfl
/-- The $(\epsilon, \boldsymbol{\delta})$-grid is contained in the unit hypercube $[-1, 1]^n$. -/
theorem epsDeltaGrid_subset_unitCube (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaGrid n ε δ ⊆ unitCube n := fun _ hx ↦ mem_unitCube_iff.mpr fun i ↦ (hx i).1
/-- When $\boldsymbol{\delta} \in [-1, 1]^n$, $\boldsymbol{\delta}$ belongs to `epsDeltaGrid`. -/
theorem delta_mem_epsDeltaGrid {n : ℕ} (ε : ℝ) {δ : Fin n → ℝ} (hδ : δ ∈ unitCube n) :
    δ ∈ epsDeltaGrid n ε δ := fun i ↦ delta_mem_epsDeltaScalarGrid ε (mem_unitCube_iff.mp hδ i)
/-- When $\boldsymbol{\delta} \in [-1, 1]^n$, `epsDeltaGrid n ε δ` is nonempty. -/
theorem epsDeltaGrid_nonempty {n : ℕ} (ε : ℝ) {δ : Fin n → ℝ} (hδ : δ ∈ unitCube n) :
    (epsDeltaGrid n ε δ).Nonempty := ⟨δ, delta_mem_epsDeltaGrid ε hδ⟩
/-- For $\epsilon > 0$, the $n$-dimensional grid `epsDeltaGrid n ε δ` is finite. -/
theorem epsDeltaGrid_finite {n : ℕ} {ε : ℝ} (hε : 0 < ε) (δ : Fin n → ℝ) :
    (epsDeltaGrid n ε δ).Finite :=
  (Set.Finite.pi fun i : Fin n ↦ epsDeltaScalarGrid_finite hε (δ i)).subset fun _ hx i _ ↦ hx i
/-- For $\epsilon > 0$ and $\boldsymbol{\delta}, \mathbf{x} \in [-1, 1]^n$, there exists
$\mathbf{g} \in \mathcal{G}_{n, \epsilon, \boldsymbol{\delta}}$ with
$\|\mathbf{x} - \mathbf{g}\|_\infty \le \epsilon$. -/
theorem exists_mem_epsDeltaGrid_norm_sub_le {n : ℕ} {ε : ℝ} {δ x : Fin n → ℝ} (hε : 0 < ε)
    (hδ : δ ∈ unitCube n) (hx : x ∈ unitCube n) :
    ∃ g ∈ epsDeltaGrid n ε δ, ‖x - g‖ ≤ ε := by
  choose g hg_mem hg_dist using fun i : Fin n ↦
    exists_mem_epsDeltaScalarGrid_abs_sub_le hε
      (mem_unitCube_iff.mp hδ i) (mem_unitCube_iff.mp hx i)
  refine ⟨g, hg_mem, (pi_norm_le_iff_of_nonneg hε.le).mpr fun i ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hg_dist i
/-- The unquantized $(\epsilon, \boldsymbol{\delta})$-grid least-squares minimizer set. -/
def epsDeltaGridMinimizerSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ epsDeltaGrid n ε δ | ∀ z ∈ epsDeltaGrid n ε δ, leastSquaresObj H y x ≤ leastSquaresObj H y z}
/-- Defining formula for `epsDeltaGridMinimizerSet`. -/
theorem epsDeltaGridMinimizerSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (δ : Fin n → ℝ) : epsDeltaGridMinimizerSet H y ε δ =
      {x ∈ epsDeltaGrid n ε δ | ∀ z ∈ epsDeltaGrid n ε δ,
        leastSquaresObj H y x ≤ leastSquaresObj H y z} := by rfl
/-- Characterization of membership in `epsDeltaGridMinimizerSet H y ε δ`. -/
@[simp, grind =] theorem mem_epsDeltaGridMinimizerSet_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {ε : ℝ} {δ x : Fin n → ℝ} :
    x ∈ epsDeltaGridMinimizerSet H y ε δ ↔
      x ∈ epsDeltaGrid n ε δ ∧
        ∀ z ∈ epsDeltaGrid n ε δ, leastSquaresObj H y x ≤ leastSquaresObj H y z := by rfl
/-- Every $(\epsilon, \boldsymbol{\delta})$-grid minimizer belongs to `epsDeltaGrid n ε δ`. -/
theorem epsDeltaGridMinimizerSet_subset_epsDeltaGrid {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaGridMinimizerSet H y ε δ ⊆ epsDeltaGrid n ε δ := fun _ hx ↦ hx.1
/-- Every $(\epsilon, \boldsymbol{\delta})$-grid minimizer lies in the unit hypercube. -/
theorem epsDeltaGridMinimizerSet_subset_unitCube {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaGridMinimizerSet H y ε δ ⊆ unitCube n :=
  (epsDeltaGridMinimizerSet_subset_epsDeltaGrid H y ε δ).trans (epsDeltaGrid_subset_unitCube n ε δ)
/-- For $\epsilon > 0$ and $\boldsymbol{\delta} \in [-1, 1]^n$, the grid minimizer set is
nonempty. -/
theorem epsDeltaGridMinimizerSet_nonempty {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) {δ : Fin n → ℝ} (hδ : δ ∈ unitCube n) :
    (epsDeltaGridMinimizerSet H y ε δ).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := (epsDeltaGrid_finite hε δ).isCompact.exists_isMinOn
    (epsDeltaGrid_nonempty ε hδ) (continuous_leastSquaresObj H y).continuousOn
  exact ⟨x, hx, fun z hz ↦ isMinOn_iff.mp hmin z hz⟩
/-- The quantized $(\epsilon, \boldsymbol{\delta})$-ISQ decoded codeword set. -/
def epsDeltaISQSolutionSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  vecSgn '' epsDeltaGridMinimizerSet H y ε δ
/-- Defining formula for `epsDeltaISQSolutionSet`. -/
theorem epsDeltaISQSolutionSet_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaISQSolutionSet H y ε δ = vecSgn '' epsDeltaGridMinimizerSet H y ε δ := by rfl
/-- Every $(\epsilon, \boldsymbol{\delta})$-ISQ solution belongs to $\{-1, +1\}^n$. -/
theorem epsDeltaISQSolutionSet_subset_bpskSet {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (δ : Fin n → ℝ) :
    epsDeltaISQSolutionSet H y ε δ ⊆ bpskSet n := by
  rintro _ ⟨x, _, rfl⟩; exact vecSgn_mem_bpskSet x

/-! ### Section V.B: Chi-Squared Tail Bound (Lemma 1) and Grid Laplace Bound -/

/-- Measurability of $H \mapsto \|\mathbf{H}\mathbf{c}\|_2^2$. -/
private lemma measurable_sqNorm_mulVec (m n : ℕ) (c : Fin n → ℝ) :
    Measurable (fun H : Matrix (Fin m) (Fin n) ℝ ↦ sqNorm (H.mulVec c)) := by
  have hmul : Measurable (fun H : Matrix (Fin m) (Fin n) ℝ ↦ H.mulVec c) := by
    change Measurable fun (H : Fin m → Fin n → ℝ) (i : Fin m) ↦ ∑ j : Fin n, H i j * c j; fun_prop
  exact (continuous_sqNorm m).measurable.comp hmul
/-- Exponential Markov inequality for $\|\mathbf{H}\mathbf{c}\|_2^2 < B$ under
`gaussianChannelMeasure m n`. -/
theorem measureReal_sqNorm_mulVec_lt_le_exp_mul_integral (m n : ℕ) (c : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (B : ℝ) :
    (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} ≤
      Real.exp (t * B) * ∫ H, Real.exp (-t * sqNorm (H.mulVec c))
        ∂(gaussianChannelMeasure m n) := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {H | sqNorm (H.mulVec c) < B}
  have hX_meas := measurable_sqNorm_mulVec m n c
  have hS : MeasurableSet S := measurableSet_lt hX_meas measurable_const
  have hint_exp : Integrable (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-t * sqNorm (H.mulVec c))) (gaussianChannelMeasure m n) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable
      (ae_of_all _ fun H ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sqNorm_nonneg (H.mulVec c)]
  have hle : ∀ H : Matrix (Fin m) (Fin n) ℝ,
      S.indicator (fun _ ↦ (1 : ℝ)) H ≤
        Real.exp (t * B) * Real.exp (-t * sqNorm (H.mulVec c)) := fun H ↦ by
    by_cases hH : H ∈ S
    · rw [Set.indicator_of_mem hH, ← Real.exp_add]
      have hlt : sqNorm (H.mulVec c) < B := hH; exact Real.one_le_exp (by nlinarith)
    · rw [Set.indicator_of_notMem hH]; positivity
  calc
    (gaussianChannelMeasure m n).real S
      = ∫ H, S.indicator (fun _ ↦ (1 : ℝ)) H ∂(gaussianChannelMeasure m n) := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
    _ ≤ ∫ H, Real.exp (t * B) * Real.exp (-t * sqNorm (H.mulVec c))
          ∂(gaussianChannelMeasure m n) :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hS) (hint_exp.const_mul _) hle
    _ = Real.exp (t * B) * ∫ H, Real.exp (-t * sqNorm (H.mulVec c))
          ∂(gaussianChannelMeasure m n) := integral_const_mul _ _
/-- Exact chi-squared MGF evaluation in the exponential Markov tail bound. -/
theorem measureReal_sqNorm_mulVec_lt_le_rpow (m n : ℕ) (c : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (B : ℝ) :
    (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} ≤
      Real.exp (t * B) * (1 + 2 * t * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) := by
  refine (measureReal_sqNorm_mulVec_lt_le_exp_mul_integral m n c ht B).trans_eq ?_
  rw [integral_exp_neg_mul_sqNorm_mulVec_gaussianChannelMeasure m n c ht.le]
/-- Monotonicity of the chi-squared MGF bound when $\sum_{j=1}^n c_j^2 \ge k' n$ and
$m \ge \alpha n$. -/
theorem measureReal_sqNorm_mulVec_lt_le_of_sum_sq_ge {m n : ℕ} {c : Fin n → ℝ} {α k' t : ℝ}
    (hk' : 0 < k') (ht : 0 < t) (hm : α * (n : ℝ) ≤ (m : ℝ))
    (hc : k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2) (B : ℝ) :
    (gaussianChannelMeasure m n).real {H | sqNorm (H.mulVec c) < B} ≤
      Real.exp (t * B) * (1 + 2 * t * (k' * (n : ℝ))) ^ (-α * (n : ℝ) / 2) := by
  refine (measureReal_sqNorm_mulVec_lt_le_rpow m n c ht B).trans ?_
  have hbase1 : 1 ≤ 1 + 2 * t * (k' * (n : ℝ)) := le_add_of_nonneg_right (by positivity)
  have hbase_le : 1 + 2 * t * (k' * (n : ℝ)) ≤ 1 + 2 * t * ∑ j : Fin n, (c j) ^ 2 := by nlinarith
  have hm_nonpos : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two
  have hpow : (1 + 2 * t * ∑ j : Fin n, (c j) ^ 2) ^ (-(m : ℝ) / 2) ≤
      (1 + 2 * t * (k' * (n : ℝ))) ^ (-α * (n : ℝ) / 2) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le hm_nonpos).trans
      (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith))
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
/-- Super-exponential tail bound on $\|\mathbf{H}\mathbf{c}\|_2^2$ when $\sum_j c_j^2 \ge k' n$. -/
theorem lemma1_sqNorm_mulVec_tail_bound {α k' : ℝ} (hα : 0 < α) (hk' : 0 < k') :
    ∃ n0 : ℕ, ∃ a > 0, ∀ n > n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → ℝ, k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 →
        (gaussianChannelMeasure m n).real
          {H | sqNorm (H.mulVec c) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
            Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  let t : ℝ := 1 / (2 * k')
  have ht : 0 < t := by positivity
  let a : ℝ := α / (4 * (t + 1))
  refine ⟨1, a, by positivity, fun n hn m hm c hc ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.le)
  have hstep := measureReal_sqNorm_mulVec_lt_le_of_sum_sq_ge hk' ht hm hc
    (a * (n : ℝ) * Real.log (n : ℝ))
  have h2tk : 2 * t * (k' * (n : ℝ)) = (n : ℝ) := by dsimp [t]; field_simp [hk'.ne']
  rw [h2tk] at hstep
  have hpow : (1 + (n : ℝ)) ^ (-α * (n : ℝ) / 2) ≤
      Real.exp (-(α / 2) * (n : ℝ) * Real.log (n : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by nlinarith)).trans_eq ?_
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hexp_le : Real.exp (t * (a * (n : ℝ) * Real.log (n : ℝ))) *
      Real.exp (-(α / 2) * (n : ℝ) * Real.log (n : ℝ)) ≤
        Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hta : (t + 1) * a = α / 4 := by dsimp [a]; field_simp [(by positivity : t + 1 ≠ 0)]
    nlinarith [mul_nonneg hn_pos.le hlog_nonneg]
  exact hstep.trans ((mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans hexp_le)
/-- Tail bound for $b$ with $|b| \ge k' n$ and $\mathbf{c} \in \mathrm{errorCoeffBox}\, b$. -/
theorem lemma1_errorCoeffBox_tail_bound {α k' : ℝ} (hα : 0 < α) (hk' : 0 < k') :
    ∃ n0 : ℕ, ∃ a > 0, ∀ n > n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ b : Finset (Fin n), k' * (n : ℝ) ≤ (b.card : ℝ) →
        ∀ c ∈ errorCoeffBox b,
          (gaussianChannelMeasure m n).real
            {H | sqNorm (H.mulVec c) < a * (n : ℝ) * Real.log (n : ℝ)} ≤
              Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨n0, a, ha, hlem⟩ := lemma1_sqNorm_mulVec_tail_bound hα hk'
  exact ⟨n0, a, ha, fun n hn m hm b hb c hc ↦
    hlem n hn m hm c (hb.trans (card_le_sum_sq_of_mem_errorCoeffBox hc))⟩
/-- Laplace transform decay bound when $\sum_{j=1}^n c_j^2 \ge k' n$ and $m \ge \alpha n$. -/
theorem exists_integral_exp_neg_sqNorm_mulVec_le {α k' σ : ℝ} (hα : 0 < α) (hk' : 0 < k')
    (hσ : 0 < σ) :
    ∃ a > 0, ∃ n0 : ℕ, ∀ n > n0, ∀ m : ℕ, α * (n : ℝ) ≤ (m : ℝ) →
      ∀ c : Fin n → ℝ, k' * (n : ℝ) ≤ ∑ j : Fin n, (c j) ^ 2 →
        ∫ H, Real.exp (-sqNorm (H.mulVec c) / (8 * σ ^ 2)) ∂(gaussianChannelMeasure m n) ≤
          Real.exp (-a * (n : ℝ) * Real.log (n : ℝ)) := by
  let k1 : ℝ := k' / (8 * σ ^ 2)
  obtain ⟨n1, a0, ha0, hlem⟩ := lemma1_sqNorm_mulVec_tail_bound hα (by positivity : 0 < k1)
  let a : ℝ := a0 / 2
  obtain ⟨n2, hn2⟩ := exists_nat_gt (2 * Real.log 2 / a0 + Real.exp 1)
  refine ⟨a, half_pos ha0, max n1 n2, fun n hn m hm c hc ↦ ?_⟩
  have hn1 : n1 < n := (le_max_left n1 n2).trans_lt hn
  have hn2' : n2 < n := (le_max_right n1 n2).trans_lt hn
  let s : ℝ := 1 / (Real.sqrt 8 * σ)
  have hs2 : s ^ 2 = 1 / (8 * σ ^ 2) := by
    dsimp [s]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  let c' : Fin n → ℝ := fun j ↦ s * c j
  have hc'_sum : k1 * (n : ℝ) ≤ ∑ j : Fin n, (c' j) ^ 2 := by
    have hsum : (∑ j : Fin n, (c' j) ^ 2) = s ^ 2 * ∑ j : Fin n, (c j) ^ 2 := by
      simp only [c', mul_pow, ← Finset.mul_sum]
    rw [hsum, hs2]; dsimp [k1]
    calc
      k' / (8 * σ ^ 2) * (n : ℝ) = (1 / (8 * σ ^ 2)) * (k' * (n : ℝ)) := by ring
      _ ≤ (1 / (8 * σ ^ 2)) * ∑ j : Fin n, (c j) ^ 2 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
  have hsq_eq : ∀ H : Matrix (Fin m) (Fin n) ℝ,
      sqNorm (H.mulVec c) / (8 * σ ^ 2) = sqNorm (H.mulVec c') := fun H ↦ by
    have hmul : H.mulVec c' = s • H.mulVec c := by
      ext i; simp [c', Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hmul, sqNorm_def, sqNorm_def]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hs2]; ring
  have hX_meas := measurable_sqNorm_mulVec m n c'
  have hn_cast : (n2 : ℝ) < (n : ℝ) := by exact_mod_cast hn2'
  have hexp1_lt : Real.exp 1 < (n : ℝ) := by
    have : 0 < 2 * Real.log 2 / a0 := by positivity
    linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1_lt.le
  have hn_pos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd0_nonneg : 0 ≤ a0 * (n : ℝ) * Real.log (n : ℝ) := by positivity
  have htail : (gaussianChannelMeasure m n).real
      {H | sqNorm (H.mulVec c') < a0 * (n : ℝ) * Real.log (n : ℝ)} ≤
        Real.exp (-(a0 * (n : ℝ) * Real.log (n : ℝ))) := by
    simpa [neg_mul] using hlem n hn1 m hm c' hc'_sum
  have h2exp := integral_exp_neg_le_two_mul_exp_neg (gaussianChannelMeasure m n) hX_meas
    (fun H ↦ sqNorm_nonneg (H.mulVec c')) hd0_nonneg htail
  have hrew : (fun H : Matrix (Fin m) (Fin n) ℝ ↦
      Real.exp (-sqNorm (H.mulVec c) / (8 * σ ^ 2))) =
        fun H ↦ Real.exp (-sqNorm (H.mulVec c')) := by ext H; rw [neg_div, hsq_eq H]
  rw [hrew]; refine h2exp.trans ?_
  rw [← Real.exp_log zero_lt_two, ← Real.exp_add, Real.exp_le_exp]
  have hn_gt : 2 * Real.log 2 / a0 < (n : ℝ) := by linarith [Real.exp_pos 1]
  have ha0n : 2 * Real.log 2 < a0 * (n : ℝ) := by linarith [(div_lt_iff₀ ha0).mp hn_gt]
  have ha0n_log : 2 * Real.log 2 ≤ a0 * (n : ℝ) * Real.log (n : ℝ) :=
    ha0n.le.trans (le_mul_of_one_le_right (by positivity) hlog_ge1)
  dsimp [a]; linarith

/-! ### Section V.C: Grid Union Bound and Randomized Grid Shift -/

/-- Summand $\binom{n}{i} (1/\epsilon)^n P_{\mathrm{grid}}(i)$ of the grid union bound. -/
def gridUnionBoundTerm (n : ℕ) (ε : ℝ) (P_grid : ℕ → ℝ) (i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (1 / ε) ^ n * P_grid i
/-- Defining formula for `gridUnionBoundTerm`. -/
theorem gridUnionBoundTerm_def (n : ℕ) (ε : ℝ) (P_grid : ℕ → ℝ) (i : ℕ) :
    gridUnionBoundTerm n ε P_grid i = (n.choose i : ℝ) * (1 / ε) ^ n * P_grid i := by rfl
/-- The $(\epsilon, \boldsymbol{\delta})$-grid union bound over $i \in [k_{\mathrm{idx}}, n]$. -/
def gridUnionBound (n k_idx : ℕ) (ε : ℝ) (P_grid : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc k_idx n, gridUnionBoundTerm n ε P_grid i
/-- Defining formula for `gridUnionBound`. -/
theorem gridUnionBound_def (n k_idx : ℕ) (ε : ℝ) (P_grid : ℕ → ℝ) :
    gridUnionBound n k_idx ε P_grid =
      ∑ i ∈ Finset.Icc k_idx n, gridUnionBoundTerm n ε P_grid i := by rfl
/-- Binary-entropy step of the grid union bound. -/
theorem gridUnionBound_le_mul_two_rpow {n k_idx : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k_idx) {ε a : ℝ}
    (hε : 0 < ε) {P_grid : ℕ → ℝ}
    (hP : ∀ i ∈ Finset.Icc k_idx n,
      P_grid i ≤ (2 : ℝ) ^ (-a * (n : ℝ) * Real.logb 2 (n : ℝ))) :
    gridUnionBound n k_idx ε P_grid ≤
      (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ i ∈ Finset.Icc k_idx n,
      gridUnionBoundTerm n ε P_grid i ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi.2
    have hch : (n.choose i : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) :=
      (choose_le_two_rpow_binaryEntropy hn hi.2).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_right hn_pos.le
          (binaryEntropy_le_one (by positivity) ((div_le_one hn_pos).mpr hin))))
    have heps : (1 / ε) ^ n = (2 : ℝ) ^ (-(n : ℝ) * Real.logb 2 ε) := by
      rw [← Real.rpow_natCast,
        ← Real.rpow_logb zero_lt_two one_lt_two.ne' (by positivity : 0 < 1 / ε),
        ← Real.rpow_mul zero_le_two, one_div, Real.logb_inv]; ring_nf
    calc
      gridUnionBoundTerm n ε P_grid i
        ≤ (n.choose i : ℝ) * (1 / ε) ^ n *
            (2 : ℝ) ^ (-a * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hP i (Finset.mem_Icc.mpr hi)) (by positivity)
      _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Real.logb 2 ε) *
            (2 : ℝ) ^ (-a * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
          rw [heps]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; ring_nf
  have hcard : ((Finset.Icc k_idx n).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le_of_le_add (by omega)
  calc
    gridUnionBound n k_idx ε P_grid
      ≤ ∑ _i ∈ Finset.Icc k_idx n,
          (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc k_idx n).card : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) := by simp
    _ ≤ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
/-- Asymptotic decay of the grid union bound when $P_{\mathrm{grid}}(i) \le \exp(-a n \log n)$. -/
theorem exists_gridUnionBound_le_two_rpow_neg {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ d > 0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ k_idx : ℕ, 1 ≤ k_idx →
      ∀ P_grid : ℕ → ℝ,
        (∀ i ∈ Finset.Icc k_idx n, P_grid i ≤ Real.exp (-a * (n : ℝ) * Real.log (n : ℝ))) →
          gridUnionBound n k_idx ε P_grid ≤ (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) := by
  let d : ℝ := a / 2
  have hd : 0 < d := half_pos ha
  let C : ℝ := 2 - Real.logb 2 ε
  obtain ⟨n0, hn0⟩ := exists_nat_gt (Real.exp (|C| / d) + 2)
  refine ⟨d, hd, max n0 2, fun n hn k_idx hk P_grid hP ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((le_max_left n0 2).trans hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hP2 : ∀ i ∈ Finset.Icc k_idx n,
      P_grid i ≤ (2 : ℝ) ^ (-a * (n : ℝ) * Real.logb 2 (n : ℝ)) := fun i hi ↦ by
    refine (hP i hi).trans ?_
    rw [Real.rpow_def_of_pos zero_lt_two, Real.logb, Real.exp_le_exp]
    have hrew : Real.log 2 * (-a * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2)) =
        -a * (n : ℝ) * Real.log (n : ℝ) := by field_simp [hlog2_pos.ne']
    rw [hrew]
  have hstep1 := gridUnionBound_le_mul_two_rpow hn1 hk hε hP2
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    have hnat : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    exact (by exact_mod_cast hnat : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ)).trans_eq (by simp)
  have hlogb_ge : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    exact (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  have hlog_gt : |C| / d < Real.log (n : ℝ) := by
    have hexp_lt : Real.exp (|C| / d) < (n : ℝ) := by linarith
    rw [← Real.log_exp (|C| / d)]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hC_le : C ≤ d * Real.log (n : ℝ) := by
    have := (le_abs_self C).trans ((div_lt_iff₀ hd).mp hlog_gt).le; linarith
  calc
    gridUnionBound n k_idx ε P_grid
      ≤ (2 : ℝ) ^ (n : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) * (1 - Real.logb 2 ε - a * Real.logb 2 (n : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_right hn_le_pow (by positivity))
    _ = (2 : ℝ) ^ ((n : ℝ) * (C - a * Real.logb 2 (n : ℝ))) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp [C]; ring
    _ ≤ (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : C - a * Real.logb 2 (n : ℝ) ≤ -d * Real.log (n : ℝ) := by
          dsimp [d] at hC_le ⊢; nlinarith
        nlinarith
/-- Randomizing the grid shift $\boldsymbol{\delta} \sim \mu_\delta$ preserves any uniform upper
bound $2^{-d n \log n}$ on the grid decoding error probability. -/
theorem integral_randomizedGridError_le {n : ℕ} (μ_δ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ_δ] {B : (Fin n → ℝ) → ℝ} (hB_int : Integrable B μ_δ) {d : ℝ}
    (hB_le : ∀ δ : Fin n → ℝ, B δ ≤ (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ))) :
    ∫ δ, B δ ∂μ_δ ≤ (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) := by
  calc
    ∫ δ, B δ ∂μ_δ ≤ ∫ _δ, (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) ∂μ_δ :=
      integral_mono hB_int (integrable_const _) hB_le
    _ = (2 : ℝ) ^ (-d * (n : ℝ) * Real.log (n : ℝ)) := by simp

/-! ### Section V.D: Lemma 2, Counterexamples, Orthogonal-Column Repair, and Sign Preservation -/

/-- Concrete $2 \times 3$ non-orthogonal channel matrix with $m = 2, n = 3$. -/
def counterexampleH : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then -10 else 0)
    else (if j.val = 1 then 1 else 0)
/-- Received signal vector $\mathbf{y} = (0, 1/20)^\top \in \mathbb{R}^2$. -/
def counterexampleY : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0 else (1 / 20 : ℝ)
/-- Exact zero-residual box solution $\mathbf{x}^* = (1/2, 1/20, 0)^\top \in [-1, 1]^3$. -/
def counterexampleXStar : Fin 3 → ℝ :=
  fun j ↦ if j.val = 0 then (1 / 2 : ℝ) else if j.val = 1 then (1 / 20 : ℝ) else 0
/-- Explicit quadratic formula for `leastSquaresObj counterexampleH counterexampleY x`. -/
theorem leastSquaresObj_counterexample (x : Fin 3 → ℝ) :
    leastSquaresObj counterexampleH counterexampleY x =
      (x 0 - 10 * x 1) ^ 2 + (x 1 - 1 / 20) ^ 2 := by
  rw [leastSquaresObj_def, sqNorm_def, Fin.sum_univ_two]
  have h0 : (counterexampleY - counterexampleH.mulVec x) 0 = -(x 0 - 10 * x 1) := by
    simp only [Pi.sub_apply, counterexampleY, counterexampleH, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1)]; ring
  have h1 : (counterexampleY - counterexampleH.mulVec x) 1 = -(x 1 - 1 / 20) := by
    simp only [Pi.sub_apply, counterexampleY, counterexampleH, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      one_ne_zero, zero_ne_one, (by decide : (2 : ℕ) ≠ 1)]; ring
  rw [h0, h1]; ring
/-- The point `counterexampleXStar` lies in `unitCube 3`. -/
theorem counterexampleXStar_mem_unitCube : counterexampleXStar ∈ unitCube 3 := by
  rw [mem_unitCube_iff]; intro j; fin_cases j <;> simp [counterexampleXStar] <;> norm_num
/-- `counterexampleXStar` belongs to `isqBoxMinimizerSet counterexampleH counterexampleY`. -/
theorem counterexampleXStar_mem_isqBoxMinimizerSet :
    counterexampleXStar ∈ isqBoxMinimizerSet counterexampleH counterexampleY := by
  have hobj0 : leastSquaresObj counterexampleH counterexampleY counterexampleXStar = 0 := by
    rw [leastSquaresObj_counterexample]
    change ((1 / 2 : ℝ) - 10 * (1 / 20)) ^ 2 + ((1 / 20 : ℝ) - 1 / 20) ^ 2 = 0; norm_num
  rw [mem_isqBoxMinimizerSet_iff]
  exact ⟨counterexampleXStar_mem_unitCube, fun z _ ↦ hobj0.symm ▸ leastSquaresObj_nonneg _ _ z⟩
/-- Every zero-residual solution for `counterexampleH` and `counterexampleY` has $p_0 = 1/2$ and
$p_1 = 1/20$. -/
theorem counterexample_coords_of_leastSquaresObj_eq_zero {p : Fin 3 → ℝ}
    (hp : leastSquaresObj counterexampleH counterexampleY p ≤ 0) :
    p 0 = 1 / 2 ∧ p 1 = 1 / 20 := by
  rw [leastSquaresObj_counterexample] at hp
  have h1 : (p 0 - 10 * p 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p 0 - 10 * p 1), sq_nonneg (p 1 - 1 / 20)]
  have h2 : (p 1 - 1 / 20) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p 0 - 10 * p 1), sq_nonneg (p 1 - 1 / 20)]
  have hp0 := sq_eq_zero_iff.mp h1; have hp1 := sq_eq_zero_iff.mp h2
  constructor <;> linarith
/-- On the $(\epsilon = 1/5, \boldsymbol{\delta} = \mathbf{0})$-grid, every grid point $\mathbf{g}$
has least-squares objective at least $1 / 400$, with equality only when $g_0 = 0$ and $g_1 = 0$. -/
private lemma counterexample_grid_obj_ge {g : Fin 3 → ℝ}
    (hg : g ∈ epsDeltaGrid 3 (1 / 5) 0) :
    (1 / 400 : ℝ) ≤ leastSquaresObj counterexampleH counterexampleY g ∧
      (leastSquaresObj counterexampleH counterexampleY g ≤ 1 / 400 → g 0 = 0 ∧ g 1 = 0) := by
  obtain ⟨_, z0, hz0⟩ := hg 0; obtain ⟨_, z1, hz1⟩ := hg 1
  simp only [Pi.zero_apply, add_zero] at hz0 hz1
  rw [leastSquaresObj_counterexample]
  rcases lt_trichotomy z1 0 with hneg | rfl | hpos
  · have hz1_le : (z1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hg1 : g 1 - 1 / 20 ≤ -1 / 4 := by linarith
    have hsq : (1 / 16 : ℝ) ≤ (g 1 - 1 / 20) ^ 2 := by nlinarith
    have hpos0 : 0 ≤ (g 0 - 10 * g 1) ^ 2 := sq_nonneg _
    exact ⟨by linarith, fun hle ↦ by linarith⟩
  · simp only [Int.cast_zero, zero_mul] at hz1
    have hpos0 : 0 ≤ (g 0) ^ 2 := sq_nonneg _
    refine ⟨by rw [hz1]; nlinarith, fun hle ↦ ?_⟩
    rw [hz1] at hle; have hg0_sq : (g 0) ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp hg0_sq, hz1⟩
  · have hz1_ge : (1 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hpos
    have hg1 : (3 / 20 : ℝ) ≤ g 1 - 1 / 20 := by linarith
    have hsq : (9 / 400 : ℝ) ≤ (g 1 - 1 / 20) ^ 2 := by nlinarith
    have hpos0 : 0 ≤ (g 0 - 10 * g 1) ^ 2 := sq_nonneg _
    exact ⟨by linarith, fun hle ↦ by linarith⟩
/-- Counterexample to grid-minimizer $\epsilon$-proximity for non-orthogonal $\mathbf{H}$: for
$\epsilon = 1/5$ and $\boldsymbol{\delta} = \mathbf{0}$, every grid minimizer $\hat{\mathbf{x}}$ and
box solution $\mathbf{p}$ satisfy $\|\hat{\mathbf{x}} - \mathbf{p}\|_\infty \ge 1/2 > \epsilon$. -/
theorem exists_gridMinimizer_linfDist_gt_eps :
    (0 : Fin 3 → ℝ) ∈ epsDeltaGridMinimizerSet counterexampleH counterexampleY (1 / 5) 0 ∧
      counterexampleXStar ∈ isqBoxMinimizerSet counterexampleH counterexampleY ∧
      ∀ xHat ∈ epsDeltaGridMinimizerSet counterexampleH counterexampleY (1 / 5) 0,
        ∀ p ∈ isqBoxMinimizerSet counterexampleH counterexampleY,
          (1 / 5 : ℝ) < ‖xHat - p‖ ∧ (1 / 2 : ℝ) ≤ ‖xHat - p‖ := by
  have h0_cube : (0 : Fin 3 → ℝ) ∈ unitCube 3 :=
    mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h0_grid : (0 : Fin 3 → ℝ) ∈ epsDeltaGrid 3 (1 / 5) 0 :=
    delta_mem_epsDeltaGrid (1 / 5) h0_cube
  have h0_obj : leastSquaresObj counterexampleH counterexampleY 0 = 1 / 400 := by
    rw [leastSquaresObj_counterexample]; norm_num
  have h0_min : (0 : Fin 3 → ℝ) ∈
      epsDeltaGridMinimizerSet counterexampleH counterexampleY (1 / 5) 0 :=
    ⟨h0_grid, fun z hz ↦ h0_obj.symm ▸ (counterexample_grid_obj_ge hz).1⟩
  refine ⟨h0_min, counterexampleXStar_mem_isqBoxMinimizerSet, fun xHat hxHat p hp ↦ ?_⟩
  have hxHat0 : (xHat 0 = 0 ∧ xHat 1 = 0) :=
    (counterexample_grid_obj_ge hxHat.1).2 (h0_obj ▸ hxHat.2 0 h0_grid)
  have hstar_obj : leastSquaresObj counterexampleH counterexampleY counterexampleXStar = 0 := by
    rw [leastSquaresObj_counterexample]
    change ((1 / 2 : ℝ) - 10 * (1 / 20)) ^ 2 + ((1 / 20 : ℝ) - 1 / 20) ^ 2 = 0; norm_num
  have hp_le0 : leastSquaresObj counterexampleH counterexampleY p ≤ 0 := by
    have hp_min := (mem_isqBoxMinimizerSet_iff.mp hp).2
      counterexampleXStar counterexampleXStar_mem_unitCube
    linarith
  have hp_coords := counterexample_coords_of_leastSquaresObj_eq_zero hp_le0
  have hnorm : (1 / 2 : ℝ) ≤ ‖xHat - p‖ := by
    have h0 := norm_le_pi_norm (xHat - p) 0
    simp only [Pi.sub_apply, Real.norm_eq_abs, hxHat0.1, hp_coords.1] at h0
    norm_num at h0 ⊢; exact h0
  exact ⟨by linarith, hnorm⟩
/-- Non-surjectivity of $\ell_\infty$ projection from $[-1, 1]^3$ onto the unbounded affine solution
subspace $\mathrm{affineSolutionSet}\, \mathrm{counterexampleH}\, \mathrm{counterexampleXStar}$. -/
theorem not_surjective_linfProj_of_nonempty_nullspace :
    (∀ p : Fin 3 → ℝ,
      (∃ g ∈ unitCube 3,
        p ∈ linfProjSet (affineSolutionSet counterexampleH counterexampleXStar) g) →
        ‖p‖ ≤ 3) ∧
      ∃ x ∈ affineSolutionSet counterexampleH counterexampleXStar, (3 : ℝ) < ‖x‖ := by
  constructor
  · rintro p ⟨g, hg, hp⟩
    have hg_norm : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact mem_unitCube_iff.mp hg i
    have hstar_norm : ‖counterexampleXStar‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact mem_unitCube_iff.mp counterexampleXStar_mem_unitCube i
    have hgp : ‖g - p‖ ≤ ‖g - counterexampleXStar‖ :=
      (mem_linfProjSet_iff.mp hp).2 counterexampleXStar (self_mem_affineSolutionSet _ _)
    have hgs : ‖g - counterexampleXStar‖ ≤ 2 :=
      (norm_sub_le g counterexampleXStar).trans (by linarith)
    have hp_eq : p = g - (g - p) := by abel
    rw [hp_eq]; exact (norm_sub_le g (g - p)).trans (by linarith)
  · let x4 : Fin 3 → ℝ :=
      fun j ↦ if j.val = 0 then (1 / 2 : ℝ) else if j.val = 1 then (1 / 20 : ℝ) else 4
    refine ⟨x4, ?_, ?_⟩
    · rw [mem_affineSolutionSet_iff]; ext i; fin_cases i <;>
        simp [x4, counterexampleH, counterexampleXStar, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    · have h2 : |x4 2| ≤ ‖x4‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x4 2
      have hx4 : |x4 2| = 4 := by change |(4 : ℝ)| = 4; norm_num
      linarith
/-- Grid $\epsilon$-covering of the solution set $S$: for any $\epsilon > 0$,
$\boldsymbol{\delta} \in [-1, 1]^n$, and $\mathbf{x}^* \in S \cap [-1, 1]^n$, there exists a grid
point $\mathbf{g} \in \mathcal{G}_{n, \epsilon, \boldsymbol{\delta}}$ such that every
$\mathbf{p} \in P_S(\mathbf{g})$ satisfies $\|\mathbf{g} - \mathbf{p}\|_\infty \le \epsilon$. -/
theorem exists_mem_epsDeltaGrid_linfDist_le_eps {n : ℕ} {S : Set (Fin n → ℝ)} {ε : ℝ}
    {δ xStar : Fin n → ℝ} (hε : 0 < ε) (hδ : δ ∈ unitCube n) (hxS : xStar ∈ S)
    (hxCube : xStar ∈ unitCube n) :
    ∃ g ∈ epsDeltaGrid n ε δ,
      ‖g - xStar‖ ≤ ε ∧ ∀ p ∈ linfProjSet S g, ‖g - p‖ ≤ ε := by
  obtain ⟨g, hg_mem, hg_dist⟩ := exists_mem_epsDeltaGrid_norm_sub_le hε hδ hxCube
  rw [norm_sub_rev] at hg_dist
  exact ⟨g, hg_mem, hg_dist, fun p hp ↦ ((mem_linfProjSet_iff.mp hp).2 xStar hxS).trans hg_dist⟩
/-- Predicate stating that the columns of $\mathbf{H} \in \mathbb{R}^{m \times n}$ are pairwise
orthogonal. -/
def HasOrthogonalCols {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → dotProduct (channelCol H j₁) (channelCol H j₂) = 0
/-- Unfolding theorem for `HasOrthogonalCols`. -/
theorem hasOrthogonalCols_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    HasOrthogonalCols H ↔
      ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → dotProduct (channelCol H j₁) (channelCol H j₂) = 0 := by rfl
/-- Orthogonal columns give $\|\mathbf{H}\mathbf{v}\|_2^2 = \sum_j \|\mathbf{h}_j\|_2^2 v_j^2$. -/
theorem sqNorm_mulVec_eq_sum_of_hasOrthogonalCols {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (horth : HasOrthogonalCols H) (v : Fin n → ℝ) :
    sqNorm (H.mulVec v) = ∑ j : Fin n, sqNorm (channelCol H j) * (v j) ^ 2 := by
  have hexp : ∀ i : Fin m,
      (H.mulVec v i) ^ 2 = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        (v j₁ * v j₂) * (H i j₁ * H i j₂) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [sqNorm_def]; simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j₂ : Fin n,
      (∑ i : Fin m, (v j₁ * v j₂) * (H i j₁ * H i j₂)) =
        if j₂ = j₁ then sqNorm (channelCol H j₁) * (v j₁) ^ 2 else 0 := fun j₂ ↦ by
    rw [← Finset.mul_sum]
    by_cases h : j₂ = j₁
    · subst h; simp only [↓reduceIte, sqNorm_def, channelCol_apply]; ring_nf
    · simp only [h, ↓reduceIte]
      have hdot : (∑ i : Fin m, H i j₁ * H i j₂) = 0 := by
        simpa [dotProduct, channelCol_apply] using horth j₁ j₂ (Ne.symm h)
      rw [hdot, mul_zero]
  simp_rw [hinner]; simp
/-- Orthogonal-column grid proximity: when `HasOrthogonalCols H` holds and
$\mathbf{y} = \mathbf{H}\mathbf{x}^*$ for some $\mathbf{x}^* \in [-1, 1]^n$, there exists an
$(\epsilon, \boldsymbol{\delta})$-grid minimizer $\hat{\mathbf{x}}$ within $\ell_\infty$ distance
$\epsilon$ of $\mathbf{x}^* \in \mathrm{isqBoxMinimizerSet}\, H\, y$. -/
theorem exists_epsDeltaGridMinimizer_norm_sub_le_eps_of_hasOrthogonalCols {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} (horth : HasOrthogonalCols H) {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ unitCube n) {ε : ℝ} (hε : 0 < ε) {δ : Fin n → ℝ} (hδ : δ ∈ unitCube n) :
    xStar ∈ isqBoxMinimizerSet H (H.mulVec xStar) ∧
      ∃ xHat ∈ epsDeltaGridMinimizerSet H (H.mulVec xStar) ε δ,
        ‖xHat - xStar‖ ≤ ε ∧
          ∀ p ∈ linfProjSet (isqBoxMinimizerSet H (H.mulVec xStar)) xHat, ‖xHat - p‖ ≤ ε := by
  have hxStar_min : xStar ∈ isqBoxMinimizerSet H (H.mulVec xStar) := by
    rw [mem_isqBoxMinimizerSet_iff]; refine ⟨hxStar, fun z _ ↦ ?_⟩
    have h0 : leastSquaresObj H (H.mulVec xStar) xStar = 0 := by simp [leastSquaresObj_def]
    rw [h0]; exact leastSquaresObj_nonneg _ _ z
  have h1d : ∀ j : Fin n,
      ∃ g ∈ epsDeltaScalarGrid ε (δ j),
        |xStar j - g| ≤ ε ∧
          ∀ u ∈ epsDeltaScalarGrid ε (δ j), (g - xStar j) ^ 2 ≤ (u - xStar j) ^ 2 := fun j ↦ by
    obtain ⟨g0, hg0_mem, hg0_dist⟩ :=
      exists_mem_epsDeltaScalarGrid_abs_sub_le hε
        (mem_unitCube_iff.mp hδ j) (mem_unitCube_iff.mp hxStar j)
    obtain ⟨g, hg_mem, hg_min⟩ := (epsDeltaScalarGrid_finite hε (δ j)).isCompact.exists_isMinOn
      ⟨g0, hg0_mem⟩ (by fun_prop : Continuous fun u : ℝ ↦ (u - xStar j) ^ 2).continuousOn
    have hle : ∀ u ∈ epsDeltaScalarGrid ε (δ j), (g - xStar j) ^ 2 ≤ (u - xStar j) ^ 2 :=
      fun u hu ↦ isMinOn_iff.mp hg_min u hu
    have hdist_sq : (xStar j - g) ^ 2 ≤ ε ^ 2 := by
      calc
        (xStar j - g) ^ 2 = (g - xStar j) ^ 2 := by ring
        _ ≤ (g0 - xStar j) ^ 2 := hle g0 hg0_mem
        _ = |xStar j - g0| ^ 2 := by rw [sq_abs]; ring
        _ ≤ ε ^ 2 := by gcongr
    have hdist : |xStar j - g| ≤ ε := by simpa [abs_of_pos hε] using (sq_le_sq.mp hdist_sq)
    exact ⟨g, hg_mem, hdist, hle⟩
  choose xHat hxHat_mem hxHat_dist hxHat_min using h1d
  have hobj_eq : ∀ x : Fin n → ℝ,
      leastSquaresObj H (H.mulVec xStar) x =
        ∑ j : Fin n, sqNorm (channelCol H j) * (x j - xStar j) ^ 2 := fun x ↦ by
    rw [leastSquaresObj_def, ← Matrix.mulVec_sub,
      sqNorm_mulVec_eq_sum_of_hasOrthogonalCols horth (xStar - x)]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
  have hxHat_gridMin : xHat ∈ epsDeltaGridMinimizerSet H (H.mulVec xStar) ε δ := by
    refine ⟨hxHat_mem, fun z hz ↦ ?_⟩
    rw [hobj_eq xHat, hobj_eq z]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hxHat_min j (z j) (hz j)) (sqNorm_nonneg _)
  have hnorm : ‖xHat - xStar‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε.le).mpr fun j ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]; exact hxHat_dist j
  exact ⟨hxStar_min, xHat, hxHat_gridMin, hnorm,
    fun p hp ↦ ((mem_linfProjSet_iff.mp hp).2 xStar hxStar_min).trans hnorm⟩
/-- Scalar sign preservation when $|z - p| \le \epsilon < |z|$. -/
theorem scalarSgn_eq_of_abs_sub_le_of_lt {z p ε : ℝ} (hdist : |z - p| ≤ ε) (hgt : ε < |z|) :
    scalarSgn p = scalarSgn z := by
  rw [abs_le] at hdist
  rcases lt_abs.mp hgt with hpos | hneg
  · rw [scalarSgn_of_pos (by linarith), scalarSgn_of_pos (by linarith)]
  · rw [scalarSgn_of_nonpos (by linarith), scalarSgn_of_nonpos (by linarith)]
/-- Coordinate sign preservation when $\|\mathbf{z} - \mathbf{p}\|_\infty \le \epsilon < |z_i|$. -/
theorem vecSgn_apply_eq_of_norm_sub_le {n : ℕ} {z p : Fin n → ℝ} {ε : ℝ} (hdist : ‖z - p‖ ≤ ε)
    {i : Fin n} (hgt : ε < |z i|) : vecSgn p i = vecSgn z i := by
  have hi : |z i - p i| ≤ ε := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z - p) i).trans hdist
  rw [vecSgn_apply, vecSgn_apply]; exact scalarSgn_eq_of_abs_sub_le_of_lt hi hgt
/-- The set of coordinate indices $\{i \mid |z_i| \le \epsilon\}$ near the threshold $0$. -/
def smallCoordSet {n : ℕ} (ε : ℝ) (z : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ |z i| ≤ ε)
/-- Defining formula for `smallCoordSet`. -/
theorem smallCoordSet_def {n : ℕ} (ε : ℝ) (z : Fin n → ℝ) :
    smallCoordSet ε z = Finset.univ.filter (fun i : Fin n ↦ |z i| ≤ ε) := by rfl
/-- Characterization of membership in `smallCoordSet ε z`. -/
@[simp, grind =] theorem mem_smallCoordSet_iff {n : ℕ} {ε : ℝ} {z : Fin n → ℝ} {i : Fin n} :
    i ∈ smallCoordSet ε z ↔ |z i| ≤ ε := by simp [smallCoordSet]
/-- Error-support inclusion under $\epsilon$-$\ell_\infty$ perturbation. -/
theorem errorSupport_vecSgn_subset_union_smallCoordSet {n : ℕ} {z p x0 : Fin n → ℝ} {ε : ℝ}
    (hdist : ‖z - p‖ ≤ ε) :
    errorSupport (vecSgn p) x0 ⊆ errorSupport (vecSgn z) x0 ∪ smallCoordSet ε z := by
  intro i hi
  rw [Finset.mem_union, mem_errorSupport_iff, mem_smallCoordSet_iff]
  rw [mem_errorSupport_iff] at hi
  by_cases hsmall : |z i| ≤ ε
  · exact Or.inr hsmall
  · push Not at hsmall; exact Or.inl (vecSgn_apply_eq_of_norm_sub_le hdist hsmall ▸ hi)
/-- Hamming error decomposition under $\epsilon$-$\ell_\infty$ perturbation. -/
theorem numSymbolErrors_vecSgn_le_add_smallCoordSet {n : ℕ} {z p x0 : Fin n → ℝ} {ε : ℝ}
    (hdist : ‖z - p‖ ≤ ε) :
    numSymbolErrors (vecSgn p) x0 ≤ numSymbolErrors (vecSgn z) x0 + (smallCoordSet ε z).card := by
  rw [numSymbolErrors_def, numSymbolErrors_def]
  exact (Finset.card_le_card (errorSupport_vecSgn_subset_union_smallCoordSet hdist)).trans
    (Finset.card_union_le _ _)

/-! ### Section V.E: Near-Zero Coordinate Error Coefficient Box -/

/-- Near-zero coordinate error coefficient box for subset $b$:
$c_j \in [1 - \epsilon, 1 + \epsilon]$ for $j \in b$ and $c_j \in [0, 2]$ for $j \notin b$. -/
def smallCoordCoeffBox {n : ℕ} (ε : ℝ) (b : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {c | (∀ j ∈ b, c j ∈ Set.Icc (1 - ε) (1 + ε)) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 2)}
/-- Defining formula for `smallCoordCoeffBox`. -/
theorem smallCoordCoeffBox_def {n : ℕ} (ε : ℝ) (b : Finset (Fin n)) :
    smallCoordCoeffBox ε b =
      {c | (∀ j ∈ b, c j ∈ Set.Icc (1 - ε) (1 + ε)) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 2)} := by
  rfl
/-- Characterization of membership in `smallCoordCoeffBox ε b`. -/
@[simp, grind =] theorem mem_smallCoordCoeffBox_iff {n : ℕ} {ε : ℝ} {b : Finset (Fin n)}
    {c : Fin n → ℝ} :
    c ∈ smallCoordCoeffBox ε b ↔
      (∀ j ∈ b, c j ∈ Set.Icc (1 - ε) (1 + ε)) ∧ (∀ j ∉ b, c j ∈ Set.Icc (0 : ℝ) 2) := by rfl
/-- For $\mathbf{x} \in [-1, 1]^n$, $\mathbf{x} - (-\mathbf{1})$ belongs to
`smallCoordCoeffBox ε (smallCoordSet ε x)`. -/
theorem sub_neg_one_mem_smallCoordCoeffBox {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    x - (fun _ : Fin n ↦ (-1 : ℝ)) ∈ smallCoordCoeffBox ε (smallCoordSet ε x) := by
  refine ⟨fun j hj ↦ ?_, fun j _ ↦ ?_⟩
  · have habs := abs_le.mp (mem_smallCoordSet_iff.mp hj)
    simp only [Pi.sub_apply, Set.mem_Icc]; constructor <;> linarith
  · have hcube := mem_unitCube_iff.mp hx j
    simp only [Pi.sub_apply, Set.mem_Icc] at hcube ⊢; constructor <;> linarith
/-- For $\epsilon \le 1$, every $\mathbf{c} \in \mathrm{smallCoordCoeffBox}\, \epsilon\, b$
satisfies $\sum_{j=1}^n c_j^2 \ge (1 - \epsilon)^2 |b|$. -/
theorem card_mul_sq_le_sum_sq_of_mem_smallCoordCoeffBox {n : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    {b : Finset (Fin n)} {c : Fin n → ℝ} (hc : c ∈ smallCoordCoeffBox ε b) :
    (b.card : ℝ) * (1 - ε) ^ 2 ≤ ∑ j : Fin n, (c j) ^ 2 := by
  calc
    (b.card : ℝ) * (1 - ε) ^ 2 = ∑ _j ∈ b, (1 - ε) ^ 2 := by simp
    _ ≤ ∑ j ∈ b, (c j) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
        have hj1 : 1 - ε ≤ c j := (hc.1 j hj).1; have h1e : 0 ≤ 1 - ε := by linarith
        nlinarith
    _ ≤ ∑ j : Fin n, (c j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (c j)

end Papers.arxiv_1404_2352
end
