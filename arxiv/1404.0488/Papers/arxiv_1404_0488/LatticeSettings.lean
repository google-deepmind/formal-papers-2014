module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu and Yangrong Li, "Sufficient
   Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with
   Deterministic Non-autonomous Terms", arXiv:1404.0488 (v1), https://arxiv.org/abs/1404.0488.
   Original paper copyright (c) 2014 Anhui Gu and Yangrong Li, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Random.RandomAttractor.TemperedLattice
public import PaperLib.Probability.BrownianMotion.TwoSidedWiener.Ergodic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Stochastic Lattice Dynamical System Settings in $\ell^2(\mathbb{Z})$

Formalizes the lattice operators, standing hypotheses $(\mathbf{A1})$–$(\mathbf{A4})$, ergodic
Wiener shift flow, and non-degenerate witnesses from Section 5.1 (`Mathematical Settings`) of
Gu and Li (`arXiv:1404.0488v1`) on `lp (fun _ : ℤ ↦ ℝ) 2`.

## Main declarations

- **Lattice operators & barriers**: `diffOp`, `diffOp_def`, `diffOp_apply`, `norm_diffOp_le`,
  `diffOpAdj`, `diffOpAdj_def`, `diffOpAdj_apply`, `norm_diffOpAdj_le`,
  `inner_diffOp_eq_inner_diffOpAdj`, `discreteLaplacian`, `discreteLaplacian_def`,
  `discreteLaplacian_apply`, `discreteLaplacian_eq_diffOpAdj_comp_diffOp`,
  `norm_discreteLaplacian_le`, `inner_discreteLaplacian_eq_inner_diffOp`,
  `inner_discreteLaplacian_self_eq_norm_diffOp_sq`, `inner_discreteLaplacian_self_nonneg`,
  `inner_smul_discreteLaplacian_self_nonneg`, `siteMul`, `siteMul_def`, `siteMul_apply`,
  `norm_siteMul_le`, `norm_siteMul_apply_le`, `aestronglyMeasurable_siteMul`,
  `intervalIntegrable_siteMul`, `exists_sitewise_diffusivity_inner_discreteLaplacian_neg`,
  `exists_exp_lattice_barrier`.
- **Assumptions $(\mathbf{A1})$–$(\mathbf{A4})$ & Nemytskii**: `IsBoundedLatticeCoeff`,
  `isBoundedLatticeCoeff_def`, `isBoundedLatticeCoeff_iff`, `IsDissipativeLatticeNonlinearity`,
  `isDissipativeLatticeNonlinearity_def`, `isDissipativeLatticeNonlinearity_iff`, `nemytskiiLp`,
  `nemytskiiLp_def`, `nemytskiiLp_apply`, `nemytskiiLp_zero`, `norm_nemytskiiLp_sub_le`,
  `norm_nemytskiiLp_le`, `neg_norm_sq_alpha_le_inner_nemytskiiLp`,
  `neg_beta_mul_norm_sq_le_inner_nemytskiiLp`, `inner_nemytskiiLp_le`,
  `continuous_nemytskiiLp_uncurry`, `continuous_nemytskiiLp`, `aestronglyMeasurable_nemytskiiLp`.
- **Wiener shift & witnesses**: `isMeasurableParametricFlow_ergodicTemperedWienerShift`,
  `exampleNu`, `isBoundedLatticeCoeff_exampleNu`, `exampleLam`,
  `isBoundedLatticeCoeff_exampleLam`, `exampleAlpha`, `exampleZeta`, `exampleNonlin`,
  `isDissipativeLatticeNonlinearity_exampleNonlin`, `exampleForcing`,
  `exampleLam0_sub_beta_sub_two_div_sqrt_pi_pos`.

## Source correspondence

- **Section 5, Subsection 5.1**: Eqs. `(5.1)`, `(5.3)` (`discreteLaplacian`, `siteMul`,
  `nemytskiiLp`); Eqs. `(5.5)`–`(5.7)` (`isMeasurableParametricFlow_ergodicTemperedWienerShift`
  bridging `ErgodicTemperedWienerPath`, `ergodicTemperedWienerShift`,
  `ergodicTemperedWienerMeasure`, `ergodicOuVar`); $(\mathbf{A1})$ (`IsBoundedLatticeCoeff`);
  $(\mathbf{A2})$–$(\mathbf{A3})$ (`IsDissipativeLatticeNonlinearity`); $(\mathbf{A4})$
  (`BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)`).
- **Formalization notes**:
  1. **Scalar vs. $\ell^2$ Wiener space**: Line 803 writes $\Omega = \{\omega \in
     C(\mathbb{R}, \ell^2) : \omega(0) = 0\}$, whereas Eqs. `(5.1)`, `(5.6)`–`(5.8)`, and
     $1/\sqrt{\pi}$ treat $w(t)$ and $\omega(r)$ as scalar trajectories $\mathbb{R} \to \mathbb{R}$,
     matching `ProbabilityTheory.ErgodicTemperedWienerPath`.
  2. **Site-dependent diffusivity sign**: Uniform $\nu(t) \ge 0$ gives
     $\langle \nu(t)Av, v\rangle = \nu(t)\|Bv\|^2 \ge 0$, whereas site-dependent
     $\nu_i(t) \in [\nu_0, \nu^0]$ under $(\mathbf{A1})$ can yield
     $\sum_i \nu_i(t)(Av)_i v_i < 0$ (`exists_sitewise_diffusivity_inner_discreteLaplacian_neg`);
     `exists_exp_lattice_barrier` supplies an $\ell^1(\mathbb{Z})$ exponential supersolution barrier
     for sitewise $\nu_i(t)$.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1404_0488

/-! ### 1. Discrete Lattice Difference, Laplacian, and Sitewise Operators -/

section LatticeOperators

private lemma summable_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) : Summable (fun i : ℤ ↦ (u i) ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2

private lemma norm_sq_eq_tsum_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private lemma abs_apply_le_norm (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : |u i| ≤ ‖u‖ :=
  lp.norm_apply_le_norm (by norm_num) u i

private noncomputable def shiftIntLp (k : ℤ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun i ↦ u (i + k), memℓp_gen <| by
    have hs : Summable fun i : ℤ ↦ (u (i + k)) ^ 2 := by
      simpa only [Function.comp_def, Equiv.coe_addRight] using
        (Equiv.addRight k).summable_iff.mpr (summable_sq_of_lp u)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs⟩

private lemma norm_shiftIntLp (k : ℤ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : ‖shiftIntLp k u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_tsum_sq_of_lp, norm_sq_eq_tsum_sq_of_lp]
  exact (Equiv.addRight k).tsum_eq (fun i ↦ (u i) ^ 2)

private lemma norm_sq_le_box_add_tail_bound (N : ℕ) (w u : lp (fun _ : ℤ ↦ ℝ) 2) (C : ℝ)
    (hw : ∀ i : ℤ, (N : ℤ) < |i| → |w i| ≤ C * |u i|) :
    ‖w‖ ^ 2 ≤ (∑ i ∈ Finset.Icc (-(N : ℤ)) N, (w i) ^ 2) +
      C ^ 2 * Dynamics.tailSqEnergy N u := by
  rw [← Dynamics.sum_Icc_sq_add_tailSqEnergy N w, Dynamics.tailSqEnergy_def,
    Dynamics.tailSqEnergy_def]
  gcongr; rw [← tsum_mul_left]
  have hsL : Summable fun i : ℤ ↦ if (N : ℤ) < |i| then (w i) ^ 2 else 0 :=
    (summable_sq_of_lp w).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsR : Summable fun i : ℤ ↦ C ^ 2 * (if (N : ℤ) < |i| then (u i) ^ 2 else 0) :=
    ((summable_sq_of_lp u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; positivity])).mul_left (C ^ 2)
  refine hsL.tsum_le_tsum (fun i ↦ ?_) hsR
  split_ifs with hgt
  · calc (w i) ^ 2 = |w i| ^ 2 := (sq_abs _).symm
      _ ≤ (C * |u i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw i hgt) 2
      _ = C ^ 2 * (u i) ^ 2 := by rw [mul_pow, sq_abs]
  · norm_num

/-- Forward discrete difference operator `(diffOp u) i = u (i + 1) - u i` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def diffOp : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ u (i + 1) - u i, by exact (shiftIntLp 1 u - u).2⟩
      map_add' := fun u v ↦ by ext i; simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    2 fun u ↦ by
      change ‖shiftIntLp 1 u - u‖ ≤ 2 * ‖u‖
      exact (norm_sub_le (shiftIntLp 1 u) u).trans_eq (by rw [norm_shiftIntLp]; ring)

theorem diffOp_def (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (diffOp u : ℤ → ℝ) = fun i ↦ u (i + 1) - u i := rfl
@[simp, grind =]
theorem diffOp_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : diffOp u i = u (i + 1) - u i := rfl
theorem norm_diffOp_le : ‖diffOp‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

private lemma memℓp_diffOpAdj (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (fun i : ℤ ↦ u (i - 1) - u i) 2 := by
  have h : (fun i : ℤ ↦ u (i - 1) - u i) = ⇑(shiftIntLp (-1) u - u) := by
    ext i; rw [lp.coeFn_sub, Pi.sub_apply]; simp [shiftIntLp, sub_eq_add_neg]
  rw [h]; exact (shiftIntLp (-1) u - u).2

/-- Backward adjoint discrete difference `(diffOpAdj u) i = u (i - 1) - u i` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def diffOpAdj : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ u (i - 1) - u i, by exact memℓp_diffOpAdj u⟩
      map_add' := fun u v ↦ by ext i; simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    2 fun u ↦ by
      have heq : (⟨fun i ↦ u (i - 1) - u i, memℓp_diffOpAdj u⟩ : lp (fun _ : ℤ ↦ ℝ) 2) =
          shiftIntLp (-1) u - u := by
        ext i; rw [lp.coeFn_sub, Pi.sub_apply]; simp [shiftIntLp, sub_eq_add_neg]
      change ‖(⟨fun i ↦ u (i - 1) - u i, memℓp_diffOpAdj u⟩ : lp (fun _ : ℤ ↦ ℝ) 2)‖ ≤ 2 * ‖u‖
      rw [heq]; exact (norm_sub_le _ _).trans_eq (by rw [norm_shiftIntLp]; ring)

theorem diffOpAdj_def (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (diffOpAdj u : ℤ → ℝ) = fun i ↦ u (i - 1) - u i := rfl
@[simp, grind =]
theorem diffOpAdj_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    diffOpAdj u i = u (i - 1) - u i := rfl
theorem norm_diffOpAdj_le : ‖diffOpAdj‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Adjoint identity `⟪diffOp u, v⟫_ℝ = ⟪u, diffOpAdj v⟫_ℝ` on `ℓ²(ℤ, ℝ)`. -/
theorem inner_diffOp_eq_inner_diffOpAdj (u v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ⟪diffOp u, v⟫_ℝ = ⟪u, diffOpAdj v⟫_ℝ := by
  have h1 : Summable fun i : ℤ ↦ u (i + 1) * v i := by
    simpa only [shiftIntLp, RCLike.inner_apply, conj_trivial, mul_comm] using
      lp.summable_inner (𝕜 := ℝ) (shiftIntLp 1 u) v
  have h2 : Summable fun i : ℤ ↦ u i * v i := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using lp.summable_inner (𝕜 := ℝ) u v
  have h3 : Summable fun i : ℤ ↦ u i * v (i - 1) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mp <| by
      simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using h1
  have hshift : (∑' i : ℤ, u (i + 1) * v i) = ∑' i : ℤ, u i * v (i - 1) := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      (Equiv.addRight (1 : ℤ)).tsum_eq (fun i : ℤ ↦ u i * v (i - 1))
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial, diffOp_apply, diffOpAdj_apply]
  rw [show (fun i : ℤ ↦ v i * (u (i + 1) - u i)) = fun i ↦ u (i + 1) * v i - u i * v i from
      funext fun _ ↦ by ring,
    show (fun i : ℤ ↦ (v (i - 1) - v i) * u i) = fun i ↦ u i * v (i - 1) - u i * v i from
      funext fun _ ↦ by ring,
    h1.tsum_sub h2, h3.tsum_sub h2, hshift]

/-- Discrete 1D lattice Laplacian `discreteLaplacian = diffOpAdj.comp diffOp` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def discreteLaplacian : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  diffOpAdj.comp diffOp
theorem discreteLaplacian_eq_diffOpAdj_comp_diffOp :
    discreteLaplacian = diffOpAdj.comp diffOp := rfl
@[simp, grind =]
theorem discreteLaplacian_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    discreteLaplacian u i = -u (i - 1) + 2 * u i - u (i + 1) := by
  simp only [discreteLaplacian, ContinuousLinearMap.comp_apply, diffOpAdj_apply, diffOp_apply,
    sub_add_cancel]; ring
theorem discreteLaplacian_def (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (discreteLaplacian u : ℤ → ℝ) = fun i ↦ -u (i - 1) + 2 * u i - u (i + 1) :=
  funext (discreteLaplacian_apply u)
theorem norm_discreteLaplacian_le : ‖discreteLaplacian‖ ≤ 4 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul norm_diffOpAdj_le norm_diffOp_le (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
/-- Weak-form identity `⟪discreteLaplacian u, v⟫_ℝ = ⟪diffOp u, diffOp v⟫_ℝ`. -/
theorem inner_discreteLaplacian_eq_inner_diffOp (u v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ⟪discreteLaplacian u, v⟫_ℝ = ⟪diffOp u, diffOp v⟫_ℝ := by
  rw [discreteLaplacian_eq_diffOpAdj_comp_diffOp, ContinuousLinearMap.comp_apply,
    real_inner_comm, ← inner_diffOp_eq_inner_diffOpAdj, real_inner_comm]
theorem inner_discreteLaplacian_self_eq_norm_diffOp_sq (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ⟪discreteLaplacian u, u⟫_ℝ = ‖diffOp u‖ ^ 2 := by
  rw [inner_discreteLaplacian_eq_inner_diffOp, real_inner_self_eq_norm_sq]
theorem inner_discreteLaplacian_self_nonneg (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    0 ≤ ⟪discreteLaplacian u, u⟫_ℝ := by
  rw [inner_discreteLaplacian_self_eq_norm_diffOp_sq]; positivity
theorem inner_smul_discreteLaplacian_self_nonneg {c : ℝ} (hc : 0 ≤ c)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : 0 ≤ ⟪c • discreteLaplacian u, u⟫_ℝ := by
  rw [inner_smul_left]; exact mul_nonneg hc (inner_discreteLaplacian_self_nonneg u)

private lemma memℓp_siteMul (d : ℤ → ℝ) {M : ℝ} (hd : ∀ i : ℤ, |d i| ≤ M)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : Memℓp (fun i : ℤ ↦ d i * u i) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((summable_sq_of_lp u).mul_left (M ^ 2))
  rw [mul_pow, ← sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

/-- Bounded sitewise multiplication `(siteMul d hM hd u) i = d i * u i` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def siteMul (d : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i : ℤ, |d i| ≤ M) :
    lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ d i * u i, by exact memℓp_siteMul d hd u⟩
      map_add' := fun u v ↦ by ext i; simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    M fun u ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hM (norm_nonneg u)) ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      have h_le : ∀ i : ℤ, (d i * u i) ^ 2 ≤ M ^ 2 * (u i) ^ 2 := fun i ↦ by
        rw [mul_pow, ← sq_abs (d i)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
      have hsum : Summable fun i : ℤ ↦ (d i * u i) ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (memℓp_siteMul d hd u).summable (by norm_num)
      calc ∑' i : ℤ, (d i * u i) ^ 2 ≤ ∑' i : ℤ, M ^ 2 * (u i) ^ 2 :=
            hsum.tsum_le_tsum h_le ((summable_sq_of_lp u).mul_left (M ^ 2))
        _ = (M * ‖u‖) ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_tsum_sq_of_lp, mul_pow]

theorem siteMul_def (d : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i : ℤ, |d i| ≤ M)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : (siteMul d hM hd u : ℤ → ℝ) = fun i ↦ d i * u i := rfl
@[simp, grind =]
theorem siteMul_apply (d : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i : ℤ, |d i| ≤ M)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : siteMul d hM hd u i = d i * u i := rfl
theorem norm_siteMul_le (d : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i : ℤ, |d i| ≤ M) :
    ‖siteMul d hM hd‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM _
theorem norm_siteMul_apply_le (d : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i : ℤ, |d i| ≤ M)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : ‖siteMul d hM hd u‖ ≤ M * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_siteMul_le d hM hd) (norm_nonneg u))

/-- Strong measurability of `t ↦ siteMul (fun i ↦ d i t) hM (hd t) u`. -/
theorem aestronglyMeasurable_siteMul {μ : Measure ℝ} {d : ℤ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd_meas : ∀ i : ℤ, AEStronglyMeasurable (d i) μ)
    (hd : ∀ (t : ℝ) (i : ℤ), |d i t| ≤ M) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    AEStronglyMeasurable (fun t ↦ siteMul (fun i ↦ d i t) hM (hd t) u) μ := by
  let S : ℕ → ℝ → lp (fun _ : ℤ ↦ ℝ) 2 := fun N t ↦
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (d i t * u i)
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) μ := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 i).continuous.comp_aestronglyMeasurable
        ((hd_meas i).mul_const (u i))
  refine aestronglyMeasurable_of_tendsto_ae atTop hS_meas (Eventually.of_forall fun t ↦ ?_)
  have h_bound (N : ℕ) :
      ‖S N t - siteMul (fun i ↦ d i t) hM (hd t) u‖ ^ 2 ≤ M ^ 2 * Dynamics.tailSqEnergy N u := by
    let w := S N t - siteMul (fun i ↦ d i t) hM (hd t) u
    have hbox0 : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (w i) ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp only [w, lp.coeFn_sub, Pi.sub_apply, siteMul_apply, S, lp.coeFn_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          simp [lp.single_apply, Pi.single_eq_of_ne hji.symm]) (fun hnot ↦ absurd hi hnot),
        lp.single_apply, Pi.single_eq_same, sub_self, zero_pow two_ne_zero]
    have htail : ∀ i : ℤ, (N : ℤ) < |i| → |w i| ≤ M * |u i| := fun i hgt ↦ by
      have hi_not : i ∉ Finset.Icc (-(N : ℤ)) N := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le]
        rcases lt_abs.mp hgt with h | h <;> [right; left] <;> omega
      have hS0 : S N t i = 0 := by
        dsimp [S]; rw [lp.coeFn_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp [lp.single_apply, Pi.single_eq_of_ne (fun heq : i = j ↦ hi_not (heq ▸ hj))]
      rw [show w i = S N t i - d i t * u i from rfl, hS0, zero_sub, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right (hd t i) (abs_nonneg _)
    simpa only [hbox0, zero_add] using norm_sq_le_box_add_tail_bound N w u M htail
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N ↦ Real.sqrt (M ^ 2 * Dynamics.tailSqEnergy N u))
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_const_nhds.mul (Dynamics.tendsto_tailSqEnergy_atTop u)).sqrt)
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (h_bound N)

/-- Interval integrability of `t ↦ siteMul (fun i ↦ d i t) hM (hd t) u`. -/
theorem intervalIntegrable_siteMul {d : ℤ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd_loc : ∀ i : ℤ, LocallyIntegrable (d i) volume)
    (hd : ∀ (t : ℝ) (i : ℤ), |d i t| ≤ M) (u : lp (fun _ : ℤ ↦ ℝ) 2) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ siteMul (fun i ↦ d i t) hM (hd t) u) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M * ‖u‖))
    (aestronglyMeasurable_siteMul hM (fun i ↦ (hd_loc i).aestronglyMeasurable) hd u).restrict
    (Eventually.of_forall fun t ↦ norm_siteMul_apply_le (fun i ↦ d i t) hM (hd t) u)

/-- Counterexample to sitewise diffusivity inner-product nonnegativity. -/
theorem exists_sitewise_diffusivity_inner_discreteLaplacian_neg :
    ∃ (d : ℤ → ℝ) (v : lp (fun _ : ℤ ↦ ℝ) 2),
      (∀ i : ℤ, 1 ≤ d i ∧ d i ≤ 15) ∧
        (∑' i : ℤ, d i * discreteLaplacian v i * v i) = -2 := by
  let d : ℤ → ℝ := fun i ↦ if i = 0 then 15 else 1
  let v : lp (fun _ : ℤ ↦ ℝ) 2 :=
    lp.single (E := fun _ : ℤ ↦ ℝ) 2 0 1 + lp.single (E := fun _ : ℤ ↦ ℝ) 2 1 4
  refine ⟨d, v, fun i ↦ by dsimp [d]; split_ifs <;> norm_num, ?_⟩
  have htsum : (∑' i : ℤ, d i * discreteLaplacian v i * v i) =
      ∑ i ∈ ({0, 1} : Finset ℤ), d i * discreteLaplacian v i * v i := by
    refine tsum_eq_sum fun i hi ↦ ?_
    have h0 : i ≠ 0 := fun h ↦ hi (by simp [h])
    have h1 : i ≠ 1 := fun h ↦ hi (by simp [h])
    have hv0 : v i = 0 := by simp [v, lp.single_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
    rw [hv0, mul_zero]
  have hm1 : v (-1) = 0 := by simp [v, lp.single_apply]
  have h0v : v 0 = 1 := by simp [v, lp.single_apply]
  have h1v : v 1 = 4 := by simp [v, lp.single_apply]
  have h2v : v 2 = 0 := by simp [v, lp.single_apply]
  rw [htsum, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [d, ↓reduceIte, (by decide : (1 : ℤ) ≠ 0), discreteLaplacian_apply,
    show (0 : ℤ) - 1 = -1 by decide, show (0 : ℤ) + 1 = 1 by decide,
    show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = 2 by decide, hm1, h0v, h1v, h2v]
  norm_num

/-- **Exponential lattice barrier lemma**: summable weight `W(k) = exp (-α * |k|)` giving any
dissipation rate `-(lam₀ - δ)` under arbitrary bounded nonnegative sitewise diffusivities. -/
theorem exists_exp_lattice_barrier {νmax : ℝ} (hν : 0 < νmax) (lam₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α > 0, (Summable fun k : ℤ ↦ Real.exp (-α * (k.natAbs : ℝ))) ∧
      ∀ (j i : ℤ) {ν_i lam_i : ℝ}, 0 ≤ ν_i → ν_i ≤ νmax → lam₀ ≤ lam_i →
        ν_i * (Real.exp (-α * ((i - 1 - j).natAbs : ℝ)) -
          2 * Real.exp (-α * ((i - j).natAbs : ℝ)) +
          Real.exp (-α * ((i + 1 - j).natAbs : ℝ))) -
          lam_i * Real.exp (-α * ((i - j).natAbs : ℝ)) ≤
            -(lam₀ - δ) * Real.exp (-α * ((i - j).natAbs : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2
  have hg_cont : ContinuousAt g 0 := ((Real.continuous_exp.add
    (Real.continuous_exp.comp continuous_neg)).sub continuous_const).continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (δ / νmax) (div_pos hδ hν)
  let α : ℝ := r / 2; have hα_pos : 0 < α := half_pos hr_pos
  have hν_g : νmax * g α ≤ δ := by
    have hres := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]; dsimp [α]; linarith)
    rw [Real.dist_eq, show g 0 = 0 by simp [g]; norm_num, sub_zero] at hres
    rw [mul_comm]; exact (le_div_iff₀ hν).mp ((le_abs_self (g α)).trans_lt hres).le
  have hsum_nat : Summable fun n : ℕ ↦ Real.exp (-α * (n : ℝ)) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos))).congr fun n ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨α, hα_pos, summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.natAbs_natCast] using hsum_nat,
     by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hsum_nat⟩,
    fun j i ν_i lam_i hν_lo hν_hi hlam_lo ↦ ?_⟩
  let W : ℤ → ℝ := fun k ↦ Real.exp (-α * (k.natAbs : ℝ))
  have hW_neg (k : ℤ) : W (-k) = W k := by simp [W]
  have hstep_pos {m : ℤ} (hm : 0 < m) : W (m - 1) - 2 * W m + W (m + 1) = g α * W m := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    have hL : W ((n : ℤ) + 1 - 1) = Real.exp α * W ((n : ℤ) + 1) := by
      simp only [W, show ((n : ℤ) + 1 - 1).natAbs = n by omega,
        show ((n : ℤ) + 1).natAbs = n + 1 by omega, ← Real.exp_add]; congr 1; push_cast; ring
    have hR : W ((n : ℤ) + 1 + 1) = Real.exp (-α) * W ((n : ℤ) + 1) := by
      simp only [W, show ((n : ℤ) + 1 + 1).natAbs = n + 2 by omega,
        show ((n : ℤ) + 1).natAbs = n + 1 by omega, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hL, hR]; dsimp [g]; ring
  have hg_nonneg : 0 ≤ g α := by
    have hid : g α = (Real.exp (α / 2) - Real.exp (-(α / 2))) ^ 2 := by
      dsimp [g]
      rw [show Real.exp α = Real.exp (α / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        show Real.exp (-α) = Real.exp (-(α / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        sub_sq, mul_assoc, show Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
      ring
    rw [hid]; positivity
  have hlap_le : ν_i * (W (i - 1 - j) - 2 * W (i - j) + W (i + 1 - j)) ≤ δ * W (i - j) := by
    let m : ℤ := i - j
    rw [show i - 1 - j = m - 1 by ring, show i + 1 - j = m + 1 by ring]; dsimp only [m]
    change ν_i * (W (m - 1) - 2 * W m + W (m + 1)) ≤ δ * W m
    rcases lt_trichotomy m 0 with hm_neg | hm0 | hm_pos
    · rw [show W (m - 1) - 2 * W m + W (m + 1) = W (-m - 1) - 2 * W (-m) + W (-m + 1) by
          rw [← hW_neg (m - 1), ← hW_neg m, ← hW_neg (m + 1),
            show -(m - 1) = -m + 1 by ring, show -(m + 1) = -m - 1 by ring]; ring,
        hstep_pos (by omega : 0 < -m), hW_neg m, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hν_hi hg_nonneg).trans hν_g) (Real.exp_pos _).le
    · rw [hm0, show W (0 - 1) - 2 * W 0 + W (0 + 1) = 2 * (Real.exp (-α) - 1) by simp [W]; ring]
      have hexp_le : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα_pos.le)
      exact (mul_nonpos_of_nonneg_of_nonpos hν_lo (by linarith)).trans
        (mul_nonneg hδ.le (Real.exp_pos _).le)
    · rw [hstep_pos hm_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hν_hi hg_nonneg).trans hν_g) (Real.exp_pos _).le
  have hlam_term : -lam_i * W (i - j) ≤ -lam₀ * W (i - j) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hlam_lo) (Real.exp_pos _).le
  change ν_i * (W (i - 1 - j) - 2 * W (i - j) + W (i + 1 - j)) - lam_i * W (i - j) ≤
    -(lam₀ - δ) * W (i - j)
  linarith

end LatticeOperators

/-! ### 2. Standing Assumptions $(\mathbf{A1})$–$(\mathbf{A4})$ and Nemytskii Operator -/

section HypothesesAndNemytskii

/-- Assumption $(\mathbf{A1})$ for bounded locally integrable lattice coefficients
`lam : ℤ → ℝ → ℝ` with uniform bounds `0 < lam₀ ≤ lam i t ≤ lamMax`. -/
@[expose] def IsBoundedLatticeCoeff (lam₀ lamMax : ℝ) (lam : ℤ → ℝ → ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ lamMax ∧ (∀ i : ℤ, LocallyIntegrable (lam i) volume) ∧
    ∀ (i : ℤ) (t : ℝ), lam₀ ≤ lam i t ∧ lam i t ≤ lamMax

theorem isBoundedLatticeCoeff_def (lam₀ lamMax : ℝ) (lam : ℤ → ℝ → ℝ) :
    IsBoundedLatticeCoeff lam₀ lamMax lam =
      (0 < lam₀ ∧ lam₀ ≤ lamMax ∧ (∀ i : ℤ, LocallyIntegrable (lam i) volume) ∧
        ∀ (i : ℤ) (t : ℝ), lam₀ ≤ lam i t ∧ lam i t ≤ lamMax) := rfl

@[simp, grind =]
theorem isBoundedLatticeCoeff_iff {lam₀ lamMax : ℝ} {lam : ℤ → ℝ → ℝ} :
    IsBoundedLatticeCoeff lam₀ lamMax lam ↔
      0 < lam₀ ∧ lam₀ ≤ lamMax ∧ (∀ i : ℤ, LocallyIntegrable (lam i) volume) ∧
        ∀ (i : ℤ) (t : ℝ), lam₀ ≤ lam i t ∧ lam i t ≤ lamMax := Iff.rfl

section BoundedCoeffAPI
variable {lam₀ lamMax : ℝ} {lam : ℤ → ℝ → ℝ}
lemma IsBoundedLatticeCoeff.pos (h : IsBoundedLatticeCoeff lam₀ lamMax lam) : 0 < lam₀ := h.1
lemma IsBoundedLatticeCoeff.le (h : IsBoundedLatticeCoeff lam₀ lamMax lam) : lam₀ ≤ lamMax := h.2.1
lemma IsBoundedLatticeCoeff.max_pos (h : IsBoundedLatticeCoeff lam₀ lamMax lam) :
    0 < lamMax := h.1.trans_le h.2.1
lemma IsBoundedLatticeCoeff.locallyIntegrable (h : IsBoundedLatticeCoeff lam₀ lamMax lam)
    (i : ℤ) : LocallyIntegrable (lam i) volume := h.2.2.1 i
lemma IsBoundedLatticeCoeff.lower_le (h : IsBoundedLatticeCoeff lam₀ lamMax lam)
    (i : ℤ) (t : ℝ) : lam₀ ≤ lam i t := (h.2.2.2 i t).1
lemma IsBoundedLatticeCoeff.le_upper (h : IsBoundedLatticeCoeff lam₀ lamMax lam)
    (i : ℤ) (t : ℝ) : lam i t ≤ lamMax := (h.2.2.2 i t).2
lemma IsBoundedLatticeCoeff.abs_le (h : IsBoundedLatticeCoeff lam₀ lamMax lam)
    (i : ℤ) (t : ℝ) : |lam i t| ≤ lamMax :=
  _root_.abs_le.mpr ⟨by linarith [h.pos, h.le, h.lower_le i t], h.le_upper i t⟩
end BoundedCoeffAPI

/-- Assumptions $(\mathbf{A2})$–$(\mathbf{A3})$ for dissipative locally Lipschitz lattice
nonlinearities `f : ℤ → ℝ → ℝ → ℝ`. -/
@[expose] def IsDissipativeLatticeNonlinearity
    (α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (β : ℝ) (ζ : ℝ → ℝ → ℝ) (f : ℤ → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ β ∧ (∀ (i : ℤ) (t : ℝ), Differentiable ℝ (fun x ↦ f i x t)) ∧
    (∀ (i : ℤ) (x : ℝ), Continuous (fun t ↦ f i x t)) ∧ (∀ (i : ℤ) (t : ℝ), f i 0 t = 0) ∧
    (∀ (i : ℤ) (x t : ℝ), -(α t i) ^ 2 ≤ x * f i x t) ∧
    (∀ (i : ℤ) (x t : ℝ), -β ≤ deriv (fun y ↦ f i y t) x) ∧
    ContinuousOn (Function.uncurry ζ) {p : ℝ × ℝ | 0 < p.1} ∧
    (∀ ⦃ι : ℝ⦄, 0 < ι → ∀ t : ℝ, 0 < ζ ι t) ∧
    ∀ ⦃ι : ℝ⦄, 0 < ι → ∀ (i : ℤ) (t : ℝ) {x : ℝ}, x ∈ Set.Icc (-ι) ι →
      |deriv (fun y ↦ f i y t) x| ≤ ζ ι t

theorem isDissipativeLatticeNonlinearity_def
    (α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) (β : ℝ) (ζ : ℝ → ℝ → ℝ)
    (f : ℤ → ℝ → ℝ → ℝ) : IsDissipativeLatticeNonlinearity α β ζ f =
      (0 ≤ β ∧ (∀ (i : ℤ) (t : ℝ), Differentiable ℝ (fun x ↦ f i x t)) ∧
        (∀ (i : ℤ) (x : ℝ), Continuous (fun t ↦ f i x t)) ∧ (∀ (i : ℤ) (t : ℝ), f i 0 t = 0) ∧
        (∀ (i : ℤ) (x t : ℝ), -(α t i) ^ 2 ≤ x * f i x t) ∧
        (∀ (i : ℤ) (x t : ℝ), -β ≤ deriv (fun y ↦ f i y t) x) ∧
        ContinuousOn (Function.uncurry ζ) {p : ℝ × ℝ | 0 < p.1} ∧
        (∀ ⦃ι : ℝ⦄, 0 < ι → ∀ t : ℝ, 0 < ζ ι t) ∧
        ∀ ⦃ι : ℝ⦄, 0 < ι → ∀ (i : ℤ) (t : ℝ) {x : ℝ}, x ∈ Set.Icc (-ι) ι →
          |deriv (fun y ↦ f i y t) x| ≤ ζ ι t) := rfl

@[simp, grind =]
theorem isDissipativeLatticeNonlinearity_iff
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} : IsDissipativeLatticeNonlinearity α β ζ f ↔
      0 ≤ β ∧ (∀ (i : ℤ) (t : ℝ), Differentiable ℝ (fun x ↦ f i x t)) ∧
        (∀ (i : ℤ) (x : ℝ), Continuous (fun t ↦ f i x t)) ∧ (∀ (i : ℤ) (t : ℝ), f i 0 t = 0) ∧
        (∀ (i : ℤ) (x t : ℝ), -(α t i) ^ 2 ≤ x * f i x t) ∧
        (∀ (i : ℤ) (x t : ℝ), -β ≤ deriv (fun y ↦ f i y t) x) ∧
        ContinuousOn (Function.uncurry ζ) {p : ℝ × ℝ | 0 < p.1} ∧
        (∀ ⦃ι : ℝ⦄, 0 < ι → ∀ t : ℝ, 0 < ζ ι t) ∧
        ∀ ⦃ι : ℝ⦄, 0 < ι → ∀ (i : ℤ) (t : ℝ) {x : ℝ}, x ∈ Set.Icc (-ι) ι →
          |deriv (fun y ↦ f i y t) x| ≤ ζ ι t := Iff.rfl

section NonlinAPI
variable {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ}
lemma IsDissipativeLatticeNonlinearity.beta_nonneg
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) : 0 ≤ β := hf.1
lemma IsDissipativeLatticeNonlinearity.diff_x (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (i : ℤ) (t : ℝ) : Differentiable ℝ (fun x ↦ f i x t) := hf.2.1 i t
lemma IsDissipativeLatticeNonlinearity.cont_t (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (i : ℤ) (x : ℝ) : Continuous (fun t ↦ f i x t) := hf.2.2.1 i x
lemma IsDissipativeLatticeNonlinearity.map_zero (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (i : ℤ) (t : ℝ) : f i 0 t = 0 := hf.2.2.2.1 i t
lemma IsDissipativeLatticeNonlinearity.coercive (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (i : ℤ) (x t : ℝ) : -(α t i) ^ 2 ≤ x * f i x t := hf.2.2.2.2.1 i x t
lemma IsDissipativeLatticeNonlinearity.deriv_lower
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (i : ℤ) (x t : ℝ) :
    -β ≤ deriv (fun y ↦ f i y t) x := hf.2.2.2.2.2.1 i x t
lemma IsDissipativeLatticeNonlinearity.zeta_continuousOn
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) :
    ContinuousOn (Function.uncurry ζ) {p : ℝ × ℝ | 0 < p.1} := hf.2.2.2.2.2.2.1
lemma IsDissipativeLatticeNonlinearity.zeta_pos (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    {ι : ℝ} (hι : 0 < ι) (t : ℝ) : 0 < ζ ι t := hf.2.2.2.2.2.2.2.1 hι t
lemma IsDissipativeLatticeNonlinearity.deriv_abs_le
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) {ι : ℝ} (hι : 0 < ι) (i : ℤ) (t : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-ι) ι) : |deriv (fun y ↦ f i y t) x| ≤ ζ ι t :=
  hf.2.2.2.2.2.2.2.2 hι i t hx

/-- Coordinatewise local Lipschitz bound `|f i x t - f i y t| ≤ ζ R t * |x - y|` on `[-R, R]`. -/
theorem IsDissipativeLatticeNonlinearity.abs_sub_le_of_mem_Icc
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) {R : ℝ} (hR : 0 < R) (i : ℤ) (t : ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    |f i x t - f i y t| ≤ ζ R t * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf.diff_x i t z)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hf.deriv_abs_le hR i t hz) hy hx

/-- Coordinatewise linear growth bound `|f i x t| ≤ ζ R t * |x|` on `[-R, R]`. -/
theorem IsDissipativeLatticeNonlinearity.abs_le_of_mem_Icc
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) {R : ℝ} (hR : 0 < R) (i : ℤ) (t : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-R) R) : |f i x t| ≤ ζ R t * |x| := by
  simpa only [hf.map_zero i t, sub_zero] using
    hf.abs_sub_le_of_mem_Icc hR i t hx ⟨neg_nonpos.mpr hR.le, hR.le⟩

/-- Pointwise quadratic lower bound `-β * x ^ 2 ≤ x * f i x t`. -/
theorem IsDissipativeLatticeNonlinearity.neg_beta_mul_sq_le_mul
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (i : ℤ) (x t : ℝ) :
    -β * x ^ 2 ≤ x * f i x t := by
  have hB {b : ℝ} : ContinuousOn (fun y : ℝ ↦ β * y) (Set.Icc 0 b) ∧
      ∀ y ∈ Set.Ico (0 : ℝ) b, HasDerivWithinAt (fun z : ℝ ↦ β * z) β (Set.Ici y) y :=
    ⟨continuousOn_const.mul continuousOn_id, fun y _ ↦
      (by simpa using (hasDerivAt_id y).const_mul β :
        HasDerivAt (fun z ↦ β * z) β y).hasDerivWithinAt⟩
  rcases le_total 0 x with hx | hx
  · have hm := image_le_of_deriv_right_le_deriv_boundary (f := fun y ↦ -f i y t)
      (f' := fun y ↦ -deriv (fun z ↦ f i z t) y) ((hf.diff_x i t).continuous.neg.continuousOn)
      (fun y _ ↦ (hf.diff_x i t y).hasDerivAt.neg.hasDerivWithinAt) (by simp [hf.map_zero i t])
      hB.1 hB.2 (fun y _ ↦ neg_le.mpr (hf.deriv_lower i y t)) (right_mem_Icc.mpr hx)
    have hmul := mul_le_mul_of_nonneg_left (show -β * x ≤ f i x t by linarith) hx; linarith
  · have hneg : 0 ≤ -x := neg_nonneg.mpr hx
    have hm := image_le_of_deriv_right_le_deriv_boundary (f := fun y ↦ f i (-y) t)
      (f' := fun y ↦ -deriv (fun z ↦ f i z t) (-y))
      ((hf.diff_x i t).continuous.comp continuous_neg).continuousOn
      (fun y _ ↦ by
        change HasDerivWithinAt ((fun z ↦ f i z t) ∘ Neg.neg) _ _ _
        simpa only [mul_neg_one] using
          ((hf.diff_x i t (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).hasDerivWithinAt)
      (by simp [hf.map_zero i t]) hB.1 hB.2 (fun y _ ↦ neg_le.mpr (hf.deriv_lower i (-y) t))
      (right_mem_Icc.mpr hneg)
    have hmul := mul_le_mul_of_nonneg_left (by simpa only [neg_neg] using hm) hneg; linarith

/-- Joint continuity of `(x, t) ↦ f i x t` for every `i : ℤ`. -/
theorem IsDissipativeLatticeNonlinearity.continuous_uncurry
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (i : ℤ) :
    Continuous (Function.uncurry (f i)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
  let R : ℝ := |x₀| + 1; have hR : 0 < R := by positivity
  have hζ_cont : ContinuousAt (fun t ↦ ζ R t) t₀ := (hf.zeta_continuousOn.continuousAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hR)).comp
    (continuous_const.prodMk continuous_id).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := ζ R t₀ + 1; have hM_pos : 0 < M := by linarith [hf.zeta_pos hR t₀]
  have h_x_near : ∀ᶠ x in 𝓝 x₀, |x - x₀| < min 1 (ε / (2 * M)) :=
    Metric.tendsto_nhds.mp continuousAt_id _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [h_x_near.prod_nhds ((hζ_cont.eventually (gt_mem_nhds
    (by linarith : ζ R t₀ < M))).and
    (Metric.tendsto_nhds.mp (hf.cont_t i x₀).continuousAt (ε / 2) (half_pos hε)))]
    with ⟨x, t⟩ ⟨hx, hζt, hft⟩
  have htri : |x| ≤ |x - x₀| + |x₀| := by simpa only [sub_add_cancel] using abs_add_le (x - x₀) x₀
  have hx_mem : x ∈ Set.Icc (-R) R :=
    Set.mem_Icc.mpr (_root_.abs_le.mp (by dsimp [R]; linarith [hx.le.trans (min_le_left _ _)]))
  have hx0_mem : x₀ ∈ Set.Icc (-R) R :=
    Set.mem_Icc.mpr (_root_.abs_le.mp (by dsimp [R]; linarith [abs_nonneg x₀]))
  have h1 : |f i x t - f i x₀ t| < ε / 2 := calc
    |f i x t - f i x₀ t| ≤ ζ R t * |x - x₀| := hf.abs_sub_le_of_mem_Icc hR i t hx_mem hx0_mem
    _ ≤ M * |x - x₀| := mul_le_mul_of_nonneg_right hζt.le (abs_nonneg _)
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hM_pos
    _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq, Function.uncurry_apply_pair]
  exact (abs_sub_le (f i x t) (f i x₀ t) (f i x₀ t₀)).trans_lt
    (by rw [Real.dist_eq] at hft; linarith)

theorem IsDissipativeLatticeNonlinearity.continuous_comp
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (i : ℤ) {y : ℝ → ℝ} (hy : Continuous y) :
    Continuous (fun t ↦ f i (y t) t) := (hf.continuous_uncurry i).comp (hy.prodMk continuous_id)
end NonlinAPI

section NemytskiiOp

private lemma memℓp_nemytskii {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)}
    {β : ℝ} {ζ : ℝ → ℝ → ℝ} {f : ℤ → ℝ → ℝ → ℝ}
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (t : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (fun i : ℤ ↦ f i (u i) t) 2 := by
  let R : ℝ := max ‖u‖ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((summable_sq_of_lp u).mul_left (ζ R t ^ 2))
  have hui : u i ∈ Set.Icc (-R) R :=
    Set.mem_Icc.mpr (_root_.abs_le.mp ((abs_apply_le_norm u i).trans (le_max_left _ _)))
  calc (f i (u i) t) ^ 2 = |f i (u i) t| ^ 2 := (sq_abs _).symm
    _ ≤ (ζ R t * |u i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf.abs_le_of_mem_Icc hR i t hui) 2
    _ = ζ R t ^ 2 * (u i) ^ 2 := by rw [mul_pow, sq_abs]

/-- Nemytskii operator `(nemytskiiLp f hf t u) i = f i (u i) t` on `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def nemytskiiLp {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)}
    {β : ℝ} {ζ : ℝ → ℝ → ℝ} (f : ℤ → ℝ → ℝ → ℝ)
    (hf : IsDissipativeLatticeNonlinearity α β ζ f) (t : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun i ↦ f i (u i) t, by exact memℓp_nemytskii hf t u⟩

variable {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ}

theorem nemytskiiLp_def (hf : IsDissipativeLatticeNonlinearity α β ζ f) (t : ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : (nemytskiiLp f hf t u : ℤ → ℝ) = fun i ↦ f i (u i) t := rfl
@[simp, grind =]
theorem nemytskiiLp_apply (hf : IsDissipativeLatticeNonlinearity α β ζ f) (t : ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : nemytskiiLp f hf t u i = f i (u i) t := rfl
@[simp]
theorem nemytskiiLp_zero (hf : IsDissipativeLatticeNonlinearity α β ζ f) (t : ℝ) :
    nemytskiiLp f hf t 0 = 0 := by ext i; simp [hf.map_zero i t]

/-- Local Lipschitz estimate on closed balls of radius `R > 0`. -/
theorem norm_nemytskiiLp_sub_le (hf : IsDissipativeLatticeNonlinearity α β ζ f) {R : ℝ}
    (hR : 0 < R) (t : ℝ) {u v : lp (fun _ : ℤ ↦ ℝ) 2} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖nemytskiiLp f hf t u - nemytskiiLp f hf t v‖ ≤ ζ R t * ‖u - v‖ := by
  refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg (hf.zeta_pos hR t).le (norm_nonneg _)) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, nemytskiiLp_apply,
    Real.norm_eq_abs, sq_abs]
  have h_le : ∀ i : ℤ, (f i (u i) t - f i (v i) t) ^ 2 ≤ ζ R t ^ 2 * ((u - v) i) ^ 2 := fun i ↦ by
    have hui : u i ∈ Set.Icc (-R) R :=
      Set.mem_Icc.mpr (_root_.abs_le.mp ((abs_apply_le_norm u i).trans hu))
    have hvi : v i ∈ Set.Icc (-R) R :=
      Set.mem_Icc.mpr (_root_.abs_le.mp ((abs_apply_le_norm v i).trans hv))
    calc (f i (u i) t - f i (v i) t) ^ 2 = |f i (u i) t - f i (v i) t| ^ 2 := (sq_abs _).symm
      _ ≤ (ζ R t * |u i - v i|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hf.abs_sub_le_of_mem_Icc hR i t hui hvi) 2
      _ = ζ R t ^ 2 * ((u - v) i) ^ 2 := by rw [mul_pow, sq_abs]; rfl
  calc ∑' i : ℤ, (f i (u i) t - f i (v i) t) ^ 2
      ≤ ∑' i : ℤ, ζ R t ^ 2 * ((u - v) i) ^ 2 :=
        (summable_sq_of_lp (nemytskiiLp f hf t u - nemytskiiLp f hf t v)).tsum_le_tsum h_le
          ((summable_sq_of_lp (u - v)).mul_left (ζ R t ^ 2))
    _ = (ζ R t * ‖u - v‖) ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_tsum_sq_of_lp, mul_pow]

theorem norm_nemytskiiLp_le (hf : IsDissipativeLatticeNonlinearity α β ζ f) {R : ℝ}
    (hR : 0 < R) (t : ℝ) {u : lp (fun _ : ℤ ↦ ℝ) 2} (hu : ‖u‖ ≤ R) :
    ‖nemytskiiLp f hf t u‖ ≤ ζ R t * ‖u‖ := by
  simpa only [nemytskiiLp_zero, sub_zero] using
    norm_nemytskiiLp_sub_le hf hR t hu (v := 0) (by simpa only [norm_zero] using hR.le)

/-- Coercive inner-product lower bound `-‖α t‖ ^ 2 ≤ ⟪nemytskiiLp f hf t u, u⟫_ℝ`. -/
theorem neg_norm_sq_alpha_le_inner_nemytskiiLp (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (t : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : -‖α t‖ ^ 2 ≤ ⟪nemytskiiLp f hf t u, u⟫_ℝ := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial]
  rw [norm_sq_eq_tsum_sq_of_lp (α t), ← tsum_neg]
  have h2 : Summable fun i : ℤ ↦ u i * f i (u i) t := by
    simpa only [nemytskiiLp_apply, RCLike.inner_apply, conj_trivial] using
      lp.summable_inner (𝕜 := ℝ) (nemytskiiLp f hf t u) u
  exact (summable_sq_of_lp (α t)).neg.tsum_le_tsum (fun i ↦ hf.coercive i (u i) t) h2

/-- Quadratic inner-product lower bound `-β * ‖u‖ ^ 2 ≤ ⟪nemytskiiLp f hf t u, u⟫_ℝ`. -/
theorem neg_beta_mul_norm_sq_le_inner_nemytskiiLp (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (t : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : -β * ‖u‖ ^ 2 ≤ ⟪nemytskiiLp f hf t u, u⟫_ℝ := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial]
  rw [norm_sq_eq_tsum_sq_of_lp u, ← tsum_mul_left]
  have h2 : Summable fun i : ℤ ↦ u i * f i (u i) t := by
    simpa only [nemytskiiLp_apply, RCLike.inner_apply, conj_trivial] using
      lp.summable_inner (𝕜 := ℝ) (nemytskiiLp f hf t u) u
  exact ((summable_sq_of_lp u).mul_left (-β)).tsum_le_tsum
    (fun i ↦ hf.neg_beta_mul_sq_le_mul i (u i) t) h2

theorem inner_nemytskiiLp_le (hf : IsDissipativeLatticeNonlinearity α β ζ f) {R : ℝ}
    (hR : 0 < R) (t : ℝ) {u : lp (fun _ : ℤ ↦ ℝ) 2} (hu : ‖u‖ ≤ R) :
    ⟪nemytskiiLp f hf t u, u⟫_ℝ ≤ ζ R t * ‖u‖ ^ 2 := calc
  ⟪nemytskiiLp f hf t u, u⟫_ℝ ≤ ‖nemytskiiLp f hf t u‖ * ‖u‖ := real_inner_le_norm _ _
  _ ≤ (ζ R t * ‖u‖) * ‖u‖ :=
    mul_le_mul_of_nonneg_right (norm_nemytskiiLp_le hf hR t hu) (norm_nonneg u)
  _ = ζ R t * ‖u‖ ^ 2 := by ring

/-- Joint continuity of `(t, u) ↦ nemytskiiLp f hf t u` on `ℝ × ℓ²(ℤ, ℝ)`. -/
theorem continuous_nemytskiiLp_uncurry (hf : IsDissipativeLatticeNonlinearity α β ζ f) :
    Continuous (fun p : ℝ × lp (fun _ : ℤ ↦ ℝ) 2 ↦ nemytskiiLp f hf p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  let R : ℝ := ‖u₀‖ + 1; have hR : 0 < R := by positivity
  have hζ_cont : ContinuousAt (fun t ↦ ζ R t) t₀ :=
    (hf.zeta_continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hR)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  let M : ℝ := ζ R t₀ + 1; have hM_pos : 0 < M := by linarith [hf.zeta_pos hR t₀]
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_order.mp (Dynamics.tendsto_tailSqEnergy_atTop u₀)).2
    ((ε / 4) ^ 2 / (4 * M ^ 2)) (by positivity)).exists
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have h_fin_cont : Continuous (fun t : ℝ ↦ ∑ i ∈ s, (f i (u₀ i) t - f i (u₀ i) t₀) ^ 2) :=
    continuous_finsetSum s fun i _ ↦ ((hf.cont_t i (u₀ i)).sub continuous_const).pow 2
  have h_fin_lt : ∀ᶠ t in 𝓝 t₀, ∑ i ∈ s, (f i (u₀ i) t - f i (u₀ i) t₀) ^ 2 < (ε / 4) ^ 2 := by
    have h0 : ∑ i ∈ s, (f i (u₀ i) t₀ - f i (u₀ i) t₀) ^ 2 = 0 := by simp
    exact h_fin_cont.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h0]; positivity))
  have h_u_near : ∀ᶠ u in 𝓝 u₀, dist u u₀ < min 1 (ε / (2 * M)) :=
    Metric.tendsto_nhds.mp continuousAt_id _ (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [((hζ_cont.eventually (gt_mem_nhds (by linarith : ζ R t₀ < M))).and
    h_fin_lt).prod_nhds h_u_near] with ⟨t, u⟩ ⟨⟨hζt, hfin⟩, hu⟩
  have hu_le : ‖u‖ ≤ R := by
    have h1 : ‖u - u₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact hu.le.trans (min_le_left _ _)
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have hu0_le : ‖u₀‖ ≤ R := by dsimp [R]; linarith
  have h_lip_term : dist (nemytskiiLp f hf t u) (nemytskiiLp f hf t u₀) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖nemytskiiLp f hf t u - nemytskiiLp f hf t u₀‖
        ≤ ζ R t * ‖u - u₀‖ := norm_nemytskiiLp_sub_le hf hR t hu_le hu0_le
      _ ≤ M * dist u u₀ := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hζt.le (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h_time_term : dist (nemytskiiLp f hf t u₀) (nemytskiiLp f hf t₀ u₀) < ε / 2 := by
    let w := nemytskiiLp f hf t u₀ - nemytskiiLp f hf t₀ u₀
    have hu0i : ∀ i : ℤ, u₀ i ∈ Set.Icc (-R) R := fun i ↦
      Set.mem_Icc.mpr (_root_.abs_le.mp ((abs_apply_le_norm u₀ i).trans hu0_le))
    have h_bd := norm_sq_le_box_add_tail_bound N w u₀ (2 * M) fun i _ ↦ by
      have ht1 := (hf.abs_le_of_mem_Icc hR i t (hu0i i)).trans
        (mul_le_mul_of_nonneg_right hζt.le (abs_nonneg _))
      have ht0 := (hf.abs_le_of_mem_Icc hR i t₀ (hu0i i)).trans
        (mul_le_mul_of_nonneg_right (by linarith : ζ R t₀ ≤ M) (abs_nonneg _))
      exact (abs_sub (f i (u₀ i) t) (f i (u₀ i) t₀)).trans (by linarith)
    have htail_le : (2 * M) ^ 2 * Dynamics.tailSqEnergy N u₀ ≤ (ε / 4) ^ 2 := by
      calc (2 * M) ^ 2 * Dynamics.tailSqEnergy N u₀ = 4 * M ^ 2 * Dynamics.tailSqEnergy N u₀ := by
            ring
        _ ≤ 4 * M ^ 2 * ((ε / 4) ^ 2 / (4 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left hN.le (by positivity)
        _ = (ε / 4) ^ 2 := by field_simp [hM_pos.ne']
    rw [dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    change ‖w‖ ^ 2 < (ε / 2) ^ 2
    have hbox : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (w i) ^ 2 < (ε / 4) ^ 2 := hfin
    nlinarith
  exact (dist_triangle _ (nemytskiiLp f hf t u₀) _).trans_lt (by linarith)

@[continuity, fun_prop]
theorem continuous_nemytskiiLp (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : Continuous (fun t : ℝ ↦ nemytskiiLp f hf t u) :=
  (continuous_nemytskiiLp_uncurry hf).comp (continuous_id.prodMk continuous_const)

theorem aestronglyMeasurable_nemytskiiLp (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (μ : Measure ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    AEStronglyMeasurable (fun t : ℝ ↦ nemytskiiLp f hf t u) μ :=
  (continuous_nemytskiiLp hf u).aestronglyMeasurable

end NemytskiiOp

end HypothesesAndNemytskii

/-! ### 3. Ergodic Tempered Wiener Shift Bridge -/

section WienerShiftBridge

/-- **Equations (5.5)–(5.7)** (`Noncompact_DCDS_arXiv_.tex:L848-872`): the restricted two-sided
Wiener shift is a measurable measure-preserving parametric flow. -/
theorem isMeasurableParametricFlow_ergodicTemperedWienerShift :
    Dynamics.IsMeasurableParametricFlow ProbabilityTheory.ergodicTemperedWienerShift
      ProbabilityTheory.ergodicTemperedWienerMeasure :=
  ⟨⟨funext ProbabilityTheory.ergodicTemperedWienerShift_zero,
      ProbabilityTheory.ergodicTemperedWienerShift_add⟩,
    ProbabilityTheory.measurable_ergodicTemperedWienerShift_uncurry,
    ProbabilityTheory.measurePreserving_ergodicTemperedWienerShift⟩

end WienerShiftBridge

/-! ### 4. Concrete Non-Degenerate Witness for $(\mathbf{A1})$–$(\mathbf{A4})$ -/

section IntendedDomainWitness

/-- Non-autonomous site-dependent diffusivity `1 + (1 / 2) * sin (t + i) ^ 2`. -/
@[expose] noncomputable def exampleNu (i : ℤ) (t : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.sin (t + (i : ℝ)) ^ 2
@[simp, grind =]
theorem exampleNu_apply (i : ℤ) (t : ℝ) :
    exampleNu i t = 1 + (1 / 2 : ℝ) * Real.sin (t + (i : ℝ)) ^ 2 := rfl
theorem isBoundedLatticeCoeff_exampleNu : IsBoundedLatticeCoeff 1 (3 / 2) exampleNu := by
  refine ⟨zero_lt_one, by norm_num, fun i ↦ (continuous_const.add (continuous_const.mul
    ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow 2))).locallyIntegrable,
    fun i t ↦ ?_⟩
  have hsin : Real.sin (t + (i : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (t + (i : ℝ)), sq_nonneg (Real.cos (t + (i : ℝ)))]
  exact ⟨by dsimp [exampleNu]; linarith [sq_nonneg (Real.sin (t + (i : ℝ)))],
    by dsimp [exampleNu]; linarith⟩

/-- Non-autonomous site-dependent damping `3 + (1 / 2) * cos (t - i) ^ 2`. -/
@[expose] noncomputable def exampleLam (i : ℤ) (t : ℝ) : ℝ :=
  3 + (1 / 2 : ℝ) * Real.cos (t - (i : ℝ)) ^ 2
@[simp, grind =]
theorem exampleLam_apply (i : ℤ) (t : ℝ) :
    exampleLam i t = 3 + (1 / 2 : ℝ) * Real.cos (t - (i : ℝ)) ^ 2 := rfl
theorem isBoundedLatticeCoeff_exampleLam : IsBoundedLatticeCoeff 3 (7 / 2) exampleLam := by
  refine ⟨by norm_num, by norm_num, fun i ↦ (continuous_const.add (continuous_const.mul
    ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2))).locallyIntegrable,
    fun i t ↦ ?_⟩
  have hcos : Real.cos (t - (i : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (t - (i : ℝ)), sq_nonneg (Real.sin (t - (i : ℝ)))]
  exact ⟨by dsimp [exampleLam]; linarith [sq_nonneg (Real.cos (t - (i : ℝ)))],
    by dsimp [exampleLam]; linarith⟩

/-- Time-dependent bounded continuous coercivity envelope `(1 + cos t / 2) • geomHalfSeq`. -/
noncomputable def exampleAlpha : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ (1 + Real.cos t / 2) • Dynamics.geomHalfSeq)
    ((continuous_const.add (Real.continuous_cos.div_const 2)).smul continuous_const)
    ((3 / 2 : ℝ) * ‖Dynamics.geomHalfSeq‖) fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.neg_one_le_cos t])]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.cos_le_one t]) (norm_nonneg _)
@[simp, grind =]
theorem exampleAlpha_apply (t : ℝ) (i : ℤ) :
    exampleAlpha t i = (1 + Real.cos t / 2) * (1 / 2 : ℝ) ^ i.natAbs := by simp [exampleAlpha]

/-- Positive continuous derivative bound `3 * ι ^ 2 + 1`. -/
@[expose] def exampleZeta (ι _t : ℝ) : ℝ := 3 * ι ^ 2 + 1
@[simp, grind =]
theorem exampleZeta_apply (ι t : ℝ) : exampleZeta ι t = 3 * ι ^ 2 + 1 := rfl

/-- Non-monotone site- and time-dependent dissipative nonlinearity. -/
@[expose] noncomputable def exampleNonlin (i : ℤ) (x t : ℝ) : ℝ :=
  x ^ 3 - (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * Real.sin x
@[simp, grind =]
theorem exampleNonlin_apply (i : ℤ) (x t : ℝ) :
    exampleNonlin i x t =
      x ^ 3 - (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * Real.sin x := rfl

theorem isDissipativeLatticeNonlinearity_exampleNonlin :
    IsDissipativeLatticeNonlinearity exampleAlpha (1 / 2) exampleZeta exampleNonlin := by
  have hc_bounds (i : ℤ) (t : ℝ) :
      let c := (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2)
      0 ≤ c ∧ c ≤ 3 / 8 ∧ c ≤ (exampleAlpha t i) ^ 2 := by
    dsimp only
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ i.natAbs := one_le_pow₀ (by norm_num)
    have hr_lo : (1 / 2 : ℝ) ≤ 1 + Real.cos t / 2 := by linarith [Real.neg_one_le_cos t]
    have hr_hi : 1 + Real.cos t / 2 ≤ 3 / 2 := by linarith [Real.cos_le_one t]
    have h14 : 1 / (4 * (4 : ℝ) ^ i.natAbs) ≤ 1 / 4 :=
      (one_div_le_one_div (by positivity) (by norm_num)).mpr (by linarith)
    refine ⟨by positivity, by nlinarith, ?_⟩
    rw [exampleAlpha_apply, mul_pow, ← pow_mul, mul_comm i.natAbs 2, pow_mul,
      show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_div_pow,
      show (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) =
        ((1 + Real.cos t / 2) / 4) * (1 / (4 : ℝ) ^ i.natAbs) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hhasDeriv (i : ℤ) (x t : ℝ) : HasDerivAt (fun y ↦ exampleNonlin i y t)
      (3 * x ^ 2 - (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * Real.cos x) x := by
    simpa only [exampleNonlin_apply, Nat.cast_ofNat, mul_one] using
      (hasDerivAt_pow 3 x).fun_sub ((Real.hasDerivAt_sin x).const_mul _)
  refine ⟨by norm_num, fun i t x ↦ (hhasDeriv i x t).differentiableAt, fun i x ↦
    continuous_const.sub ((continuous_const.mul
      (continuous_const.add (Real.continuous_cos.div_const 2))).mul continuous_const),
    fun i t ↦ by simp [exampleNonlin_apply], fun i x t ↦ ?_, fun i x t ↦ ?_,
    ((continuous_const.mul (continuous_fst.pow 2)).add continuous_const).continuousOn,
    fun ι _ t ↦ by dsimp [exampleZeta]; positivity, fun ι _ i t x hx ↦ ?_⟩
  · rcases hc_bounds i t with ⟨hc0, _, hca⟩
    have hxsin : x * Real.sin x ≤ |x| := by
      have h1 : |x * Real.sin x| ≤ |x| * 1 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg x)
      linarith [le_abs_self (x * Real.sin x)]
    rw [exampleNonlin_apply]
    have hmul : x * (x ^ 3 - (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) *
        Real.sin x) = x ^ 4 - (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) *
          (x * Real.sin x) := by ring
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hc_prod : (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * (x * Real.sin x) ≤
          (exampleAlpha t i) ^ 2 :=
        (mul_le_mul_of_nonneg_left (hxsin.trans hx1) hc0).trans (by linarith)
      linarith [sq_nonneg (x ^ 2)]
    · have hxsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hx4 : |x| ≤ x ^ 4 := calc
        |x| ≤ |x| * x ^ 2 := le_mul_of_one_le_right (abs_nonneg x) hxsq
        _ ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_abs x]) (sq_nonneg x)
        _ = x ^ 4 := by ring
      have hc_prod : (1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * (x * Real.sin x) ≤
          x ^ 4 := (mul_le_mul_of_nonneg_left (hxsin.trans hx4) hc0).trans
        (mul_le_of_le_one_left (by positivity) (by linarith))
      linarith [sq_nonneg (exampleAlpha t i)]
  · rw [(hhasDeriv i x t).deriv]; rcases hc_bounds i t with ⟨hc0, hc38, _⟩
    have hcos_le := (mul_le_of_le_one_right hc0 (Real.cos_le_one x)).trans hc38
    linarith [sq_nonneg x]
  · rw [(hhasDeriv i x t).deriv, exampleZeta_apply]; rcases hc_bounds i t with ⟨hc0, hc38, _⟩
    have hx_sq : x ^ 2 ≤ ι ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) (_root_.abs_le.mpr hx) 2
    have hcos_abs : |(1 / (4 * (4 : ℝ) ^ i.natAbs)) * (1 + Real.cos t / 2) * Real.cos x| ≤
        3 / 8 := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (Real.abs_cos_le_one x)).trans hc38
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg x)]
      linarith)

/-- Non-zero, non-autonomous external forcing `Real.cos t • geomHalfSeq` in `C_b(ℝ, ℓ²(ℤ))`. -/
noncomputable def exampleForcing : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ Real.cos t • Dynamics.geomHalfSeq) (Real.continuous_cos.smul continuous_const)
    ‖Dynamics.geomHalfSeq‖ fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)

@[simp, grind =]
theorem exampleForcing_apply (t : ℝ) (i : ℤ) :
    exampleForcing t i = Real.cos t * (1 / 2 : ℝ) ^ i.natAbs := by simp [exampleForcing]

/-- Verification of the dissipativity margin `λ₀ - β - 2 / √π > 0` for `(λ₀ = 3, β = 1 / 2)`. -/
theorem exampleLam0_sub_beta_sub_two_div_sqrt_pi_pos :
    (0 : ℝ) < 3 - 1 / 2 - 2 / Real.sqrt Real.pi := by
  have hsqrt : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hdiv : 2 / Real.sqrt Real.pi < 2 := by rw [div_lt_iff₀ (zero_lt_one.trans hsqrt)]; linarith
  linarith

end IntendedDomainWitness

end Papers.arxiv_1404_0488
