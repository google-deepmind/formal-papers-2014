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

public import Papers.arxiv_1404_0488.PullbackAttractor

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Asymptotic Nullity and Pullback Attractors for Non-Autonomous SLDS in $\ell^2(\mathbb{Z})$

Formalizes Sections 5.4 (`Asymptotically Null of the Solutions`, Lemma 5.3, Eqs. `(5.26)`–`(5.33)`)
and 5.5 (`Existence of Pullback Attractors`, Theorem 5.4) of Gu and Li (`arXiv:1404.0488v1`) on
`lp (fun _ : ℤ ↦ ℝ) 2`, establishing:

1. **Spatial cutoff energy & differential inequality (`cutoffRho`, `cutoffOp`, `cutoffEnergy`)**:
   piecewise-linear cutoff $\rho(s) = \max(0, \min(1, s - 1))$ with Lipschitz constant $1$,
   bounded symmetric cutoff operator on $\ell^2(\mathbb{Z}, \mathbb{R})$, and the tail energy
   differential inequality Eq. `(5.29)` under $(\mathbf{A1})$–$(\mathbf{A4})$ and spatially uniform
   diffusivity $\nu_i(t) = \nu(t)$.
2. **Asymptotic nullity (`lemma_asymptotically_null`, `lemma_asymptotically_null_sharp`)**:
   integrating-factor Grönwall estimate `(5.30)`–`(5.31)`, weighted $L^1$ absorbing bound
   `(5.32)`, and dominated-convergence tail vanishing `(5.33)` showing that `sldsCocycle` is
   `Dynamics.IsAsymptoticallyNullOn` on `absorbingSet lam₀ (lam₀ - β) α g` (under
   $\lambda_0 - \beta - 2/\sqrt{\pi} > 0$) and sharply on `absorbingSet lam₀ lam₀ α g` for all
   $\lambda_0 > 0$ and $\beta \ge 0$.
3. **Existence, uniqueness & Kolmogorov $\varepsilon$-entropy of the pullback attractor
   (`theorem_existence_pullback_attractor`)**: unique existence of the
   $\mathcal{D}(\ell^2)$-pullback attractor `A = pullbackRandomOmegaLimit ...`, truncated
   $\omega$-limit representation, and Kolmogorov $\varepsilon$-entropy upper bound without any extra
   margin hypothesis on $\lambda_0 - \beta$, together with non-degenerate instantiations
   `theorem_existence_pullback_attractor_example` and
   `theorem_existence_pullback_attractor_small_lam₀_example`.

## Main declarations

- **Cutoff operator & energy**: `cutoffRho`, `cutoffRho_def`, `cutoffRho_nonneg`,
  `cutoffRho_le_one`, `cutoffRho_eq_zero`, `cutoffRho_eq_one`, `abs_cutoffRho_sub_le`,
  `cutoffOp`, `cutoffOp_apply`, `cutoffEnergy`, `cutoffEnergy_def`,
  `tailSqEnergy_two_mul_le_cutoffEnergy`, `cutoffEnergy_le_norm_sq`.
- **Main results (Sections 5.4–5.5)**: `lemma_asymptotically_null`,
  `lemma_asymptotically_null_sharp`, `theorem_existence_pullback_attractor`,
  `theorem_existence_pullback_attractor_example`,
  `theorem_existence_pullback_attractor_small_lam₀_example`.

## Source correspondence

- **Section 5.4 (Lemma 5.3, Eqs. `(5.26)`–`(5.33)`)**: `cutoffRho`, `cutoffOp`,
  `cutoffEnergy`, `lemma_asymptotically_null`, `lemma_asymptotically_null_sharp`.
- **Section 5.5 (Theorem 5.4, `Noncompact_DCDS_arXiv_.tex:L1444-1449`)**:
  `theorem_existence_pullback_attractor`.
- **Formalization notes**:
  1. Equations `(5.4)`, `(5.9)`, and `(5.26)`–`(5.29)` treat $\nu(t)$ as spatially uniform
     ($\nu_i(t) = \nu(t)$), yielding $(A v, x) \ge -(2 c_0 / N) \|v\|^2$ in `(5.27)`.
  2. Equation `(5.32)` divides by $\beta$ ($\frac{4 \nu^0 c_0}{\beta N} R^2(\omega)$) even though
     $(\mathbf{A2})$ allows $\beta \ge 0$, and Lemma 5.2 introduces
     $\lambda_0 - \beta - 2/\sqrt{\pi} > 0$. Using the $(\mathbf{A2})$ coercivity bound
     $x f_i(x, t) \ge -\alpha_i^2(t)$ and
     $\lim_{t \to -\infty} \frac{1}{t}\int_0^t z(\theta_s\omega)\,ds = 0$ directly avoids both
     $\beta$-division and the margin assumption, yielding `theorem_existence_pullback_attractor` for
     all $\lambda_0 > 0, \beta \ge 0$.
  3. Equation `(5.33)` writes $\alpha_i^2(t) + g_i^2(t)$ outside the $s$-integral on $(-\infty, 0]$;
     keeping $\alpha_i^2(s + \tau) + g_i^2(s + \tau)$ inside the integral and applying Lebesgue's
     dominated convergence theorem on $(-\infty, 0]$ yields the exact limit $0$ as $N \to \infty$
     under $(\mathbf{A3})$–$(\mathbf{A4})$ alone.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1404_0488

private noncomputable abbrev ouShift
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) : ℝ :=
  ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω)

private lemma continuous_ouShift (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Continuous (ouShift ω) := ProbabilityTheory.continuous_ergodicOuVar_shift ω

private lemma continuous_integral_ouShift_to_zero
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Continuous (fun u : ℝ ↦ ∫ r in u..0, ouShift ω r) := by
  have houc := continuous_ouShift ω
  have hfn : (fun u : ℝ ↦ ∫ r in u..0, ouShift ω r) =
      fun u : ℝ ↦ -(∫ r in (0 : ℝ)..u, ouShift ω r) :=
    funext fun u ↦ intervalIntegral.integral_symm 0 u
  rw [hfn]; exact (intervalIntegral.continuous_primitive (houc.intervalIntegrable · ·) 0).neg

private lemma summable_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) : Summable fun i : ℤ ↦ (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2

private lemma norm_sq_eq_tsum_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private lemma continuous_tailSqEnergy_shift (N : ℕ) (τ : ℝ)
    (φ : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    Continuous (fun u : ℝ ↦ Dynamics.tailSqEnergy N (φ (u + τ))) := by
  have heq : (fun u : ℝ ↦ Dynamics.tailSqEnergy N (φ (u + τ))) =
      fun u : ℝ ↦ ‖siteMul (fun i : ℤ ↦ if (N : ℤ) < |i| then (1 : ℝ) else 0) zero_le_one
        (fun _ ↦ by split_ifs <;> norm_num) (φ (u + τ))‖ ^ 2 := by
    ext u; rw [norm_sq_eq_tsum_sq_of_lp, Dynamics.tailSqEnergy_def]
    congr 1; ext i; simp only [siteMul_apply]; split_ifs <;> ring
  rw [heq]; fun_prop

/-! ### 1. Spatial Cutoff Function, Operator, and Tail Energy (Section 5.4) -/

section SpatialCutoff

/-- Piecewise-linear spatial cutoff `ρ(s) = max 0 (min 1 (s - 1))` with `ρ(s) = 0` for `s ≤ 1`,
`ρ(s) = 1` for `s ≥ 2`, and Lipschitz constant `1`. -/
@[expose] def cutoffRho (s : ℝ) : ℝ := max 0 (min 1 (s - 1))

theorem cutoffRho_def (s : ℝ) : cutoffRho s = max 0 (min 1 (s - 1)) := rfl

theorem cutoffRho_nonneg (s : ℝ) : 0 ≤ cutoffRho s := le_max_left 0 _

theorem cutoffRho_le_one (s : ℝ) : cutoffRho s ≤ 1 := max_le zero_le_one (min_le_left 1 _)

theorem cutoffRho_eq_zero {s : ℝ} (hs : s ≤ 1) : cutoffRho s = 0 := by
  dsimp [cutoffRho]; exact max_eq_left ((min_le_right 1 (s - 1)).trans (by linarith))

theorem cutoffRho_eq_one {s : ℝ} (hs : 2 ≤ s) : cutoffRho s = 1 := by
  have hmin : min 1 (s - 1) = 1 := min_eq_left (by linarith)
  dsimp [cutoffRho]; rw [hmin]; exact max_eq_right zero_le_one

theorem abs_cutoffRho_sub_le (s₁ s₂ : ℝ) : |cutoffRho s₁ - cutoffRho s₂| ≤ |s₁ - s₂| := by
  have h1 : |min 1 (s₁ - 1) - min 1 (s₂ - 1)| ≤ |(s₁ - 1) - (s₂ - 1)| := by
    rcases le_total 1 (s₁ - 1) with ha | ha <;> rcases le_total 1 (s₂ - 1) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have h2 : |max 0 (min 1 (s₁ - 1)) - max 0 (min 1 (s₂ - 1))| ≤
      |min 1 (s₁ - 1) - min 1 (s₂ - 1)| := by
    set x := min 1 (s₁ - 1); set y := min 1 (s₂ - 1)
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  dsimp [cutoffRho]; linarith [show |(s₁ - 1) - (s₂ - 1)| = |s₁ - s₂| by ring_nf]

/-- Spatial cutoff weight `ρ(|i| / N)` supported on `|i| > N` and equal to `1` for `|i| ≥ 2N`. -/
@[expose] noncomputable def cutoffWeight (N : ℕ) (i : ℤ) : ℝ :=
  cutoffRho ((|i| : ℝ) / (N : ℝ))

theorem cutoffWeight_nonneg (N : ℕ) (i : ℤ) : 0 ≤ cutoffWeight N i :=
  cutoffRho_nonneg _

theorem cutoffWeight_le_one (N : ℕ) (i : ℤ) : cutoffWeight N i ≤ 1 :=
  cutoffRho_le_one _

theorem abs_cutoffWeight_le_one (N : ℕ) (i : ℤ) : |cutoffWeight N i| ≤ 1 := by
  rw [abs_of_nonneg (cutoffWeight_nonneg N i)]; exact cutoffWeight_le_one N i

private lemma cutoffWeight_eq_one_of_two_mul_lt {N : ℕ} (hN : 1 ≤ N) {i : ℤ}
    (hi : ((2 * N : ℕ) : ℤ) < |i|) : cutoffWeight N i = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  refine cutoffRho_eq_one ?_
  rw [le_div_iff₀ hN_pos]
  have hi_r : (2 * (N : ℝ)) < (|i| : ℝ) := by exact_mod_cast hi
  linarith

private lemma abs_cutoffWeight_sub_succ_le {N : ℕ} (hN : 1 ≤ N) (i : ℤ) :
    |cutoffWeight N (i + 1) - cutoffWeight N i| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  refine (abs_cutoffRho_sub_le _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hN_pos]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  have h1r : |(i : ℝ) + 1| ≤ |(i : ℝ)| + 1 := by
    simpa only [abs_one] using abs_add_le (i : ℝ) 1
  have h2r : |(i : ℝ)| ≤ |(i : ℝ) + 1| + 1 := by
    simpa only [add_neg_cancel_right, abs_neg, abs_one] using abs_add_le ((i : ℝ) + 1) (-1)
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Bounded symmetric spatial cutoff operator `(cutoffOp N u) i = cutoffRho (|i| / N) * u i` on
`ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def cutoffOp (N : ℕ) :
    lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  siteMul (cutoffWeight N) zero_le_one (abs_cutoffWeight_le_one N)

@[simp, grind =]
theorem cutoffOp_apply (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    cutoffOp N u i = cutoffRho ((|i| : ℝ) / (N : ℝ)) * u i := by
  simp [cutoffOp, siteMul_apply, cutoffWeight]

private lemma inner_cutoffOp_symm (N : ℕ) (u v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ⟪u, cutoffOp N v⟫_ℝ = ⟪cutoffOp N u, v⟫_ℝ := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial, cutoffOp_apply]
  congr 1; ext i; ring

/-- Smoothly weighted tail energy `cutoffEnergy N u = ⟪u, cutoffOp N u⟫_ℝ = ∑' i, ρ(|i|/N) u_i²`. -/
@[expose] noncomputable def cutoffEnergy (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : ℝ :=
  ⟪u, cutoffOp N u⟫_ℝ

theorem cutoffEnergy_def (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    cutoffEnergy N u = ⟪u, cutoffOp N u⟫_ℝ := rfl

private lemma cutoffEnergy_eq_tsum (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    cutoffEnergy N u = ∑' i : ℤ, cutoffWeight N i * (u i) ^ 2 := by
  rw [cutoffEnergy_def, lp.inner_eq_tsum]
  congr 1; ext i; rw [RCLike.inner_apply, conj_trivial, cutoffOp_apply]; dsimp [cutoffWeight]; ring

private lemma summable_cutoffWeight_mul_sq (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun i : ℤ ↦ cutoffWeight N i * (u i) ^ 2 :=
  (summable_sq_of_lp u).of_nonneg_of_le
    (fun i ↦ mul_nonneg (cutoffWeight_nonneg N i) (sq_nonneg _))
    (fun i ↦ mul_le_of_le_one_left (sq_nonneg _) (cutoffWeight_le_one N i))

/-- `Dynamics.tailSqEnergy (2 * N) u ≤ cutoffEnergy N u` for `1 ≤ N`. -/
theorem tailSqEnergy_two_mul_le_cutoffEnergy {N : ℕ} (hN : 1 ≤ N) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Dynamics.tailSqEnergy (2 * N) u ≤ cutoffEnergy N u := by
  rw [Dynamics.tailSqEnergy_def, cutoffEnergy_eq_tsum]
  have hsL : Summable fun i : ℤ ↦ if ((2 * N : ℕ) : ℤ) < |i| then (u i) ^ 2 else 0 :=
    (summable_sq_of_lp u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  refine hsL.tsum_le_tsum (fun i ↦ ?_) (summable_cutoffWeight_mul_sq N u)
  split_ifs with hgt
  · rw [cutoffWeight_eq_one_of_two_mul_lt hN hgt, one_mul]
  · exact mul_nonneg (cutoffWeight_nonneg N i) (sq_nonneg _)

/-- `cutoffEnergy N u ≤ ‖u‖ ^ 2`. -/
theorem cutoffEnergy_le_norm_sq (N : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    cutoffEnergy N u ≤ ‖u‖ ^ 2 := by
  rw [cutoffEnergy_eq_tsum, norm_sq_eq_tsum_sq_of_lp]
  exact (summable_cutoffWeight_mul_sq N u).tsum_le_tsum
    (fun i ↦ mul_le_of_le_one_left (sq_nonneg _) (cutoffWeight_le_one N i))
    (summable_sq_of_lp u)

end SpatialCutoff

/-! ### 2. Cut-off Differential Inequality and Asymptotic Nullity (Section 5.4) -/

section AsymptoticNullSection

private lemma summable_abs_diffOp_mul (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun i : ℤ ↦ |diffOp u i| * |u i| :=
  (lp.summable_inner (𝕜 := ℝ) u (diffOp u)).abs.congr fun i ↦ by
    simp [RCLike.inner_apply, abs_mul]

private lemma tsum_abs_diffOp_mul_le (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (∑' i : ℤ, |diffOp u i| * |u i|) ≤ 2 * ‖u‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (∑' i : ℤ, |diffOp u i| * |u i|) ≤ ‖diffOp u‖ * ‖u‖ := by
    have hu_mem : Memℓp (fun j : ℤ ↦ |u j|) 2 := by
      rw [memℓp_gen_iff hp]
      simpa only [Real.norm_eq_abs, abs_abs] using (memℓp_gen_iff hp).mp u.2
    have hd_mem : Memℓp (fun j : ℤ ↦ |diffOp u j|) 2 := by
      rw [memℓp_gen_iff hp]
      simpa only [Real.norm_eq_abs, abs_abs] using (memℓp_gen_iff hp).mp (diffOp u).2
    let uAbs : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨fun j ↦ |u j|, hu_mem⟩
    let dAbs : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨fun j ↦ |diffOp u j|, hd_mem⟩
    have hpos : (∑' i : ℤ, |diffOp u i| * |u i|) = ⟪uAbs, dAbs⟫_ℝ :=
      (lp.inner_eq_tsum uAbs dAbs).symm
    rw [hpos]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm uAbs dAbs).trans ?_)
    have hn1 : ‖uAbs‖ = ‖u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_tsum_sq_of_lp, norm_sq_eq_tsum_sq_of_lp]
      congr 1; ext j; exact sq_abs (u j)
    have hn2 : ‖dAbs‖ = ‖diffOp u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_tsum_sq_of_lp, norm_sq_eq_tsum_sq_of_lp]
      congr 1; ext j; exact sq_abs (diffOp u j)
    rw [hn1, hn2, mul_comm]
  have hlap : ‖diffOp u‖ ≤ 2 * ‖u‖ :=
    (diffOp.le_opNorm u).trans (mul_le_mul_of_nonneg_right norm_diffOp_le (norm_nonneg u))
  nlinarith [norm_nonneg u]

private lemma neg_two_div_le_inner_discreteLaplacian_cutoffOp {N : ℕ} (hN : 1 ≤ N)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    -(2 / (N : ℝ)) * ‖u‖ ^ 2 ≤ ⟪discreteLaplacian u, cutoffOp N u⟫_ℝ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  rw [inner_discreteLaplacian_eq_inner_diffOp, lp.inner_eq_tsum]
  have hsum_err : Summable fun i : ℤ ↦ -(1 / (N : ℝ)) * (|diffOp u i| * |u i|) :=
    (summable_abs_diffOp_mul u).mul_left _
  have hle_tsum : (∑' i : ℤ, -(1 / (N : ℝ)) * (|diffOp u i| * |u i|)) ≤
      ∑' i : ℤ, ⟪diffOp u i, diffOp (cutoffOp N u) i⟫_ℝ := by
    refine hsum_err.tsum_le_tsum (fun i ↦ ?_)
      (lp.summable_inner (diffOp u) (diffOp (cutoffOp N u)))
    rw [RCLike.inner_apply, conj_trivial, diffOp_apply, diffOp_apply,
      cutoffOp_apply, cutoffOp_apply]
    have hid : (cutoffWeight N (i + 1) * u (i + 1) - cutoffWeight N i * u i) * (u (i + 1) - u i) =
        cutoffWeight N (i + 1) * (u (i + 1) - u i) ^ 2 +
          (cutoffWeight N (i + 1) - cutoffWeight N i) * u i * (u (i + 1) - u i) := by ring
    change -(1 / (N : ℝ)) * (|u (i + 1) - u i| * |u i|) ≤
      (cutoffWeight N (i + 1) * u (i + 1) - cutoffWeight N i * u i) * (u (i + 1) - u i)
    rw [hid]
    have hsq : 0 ≤ cutoffWeight N (i + 1) * (u (i + 1) - u i) ^ 2 :=
      mul_nonneg (cutoffWeight_nonneg N (i + 1)) (sq_nonneg _)
    have hcross_abs : |(cutoffWeight N (i + 1) - cutoffWeight N i) * u i * (u (i + 1) - u i)| ≤
        (1 / (N : ℝ)) * (|u (i + 1) - u i| * |u i|) := by
      rw [abs_mul, abs_mul]
      calc |cutoffWeight N (i + 1) - cutoffWeight N i| * |u i| * |u (i + 1) - u i|
          ≤ (1 / (N : ℝ)) * |u i| * |u (i + 1) - u i| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_cutoffWeight_sub_succ_le hN i) (abs_nonneg _))
              (abs_nonneg _)
        _ = (1 / (N : ℝ)) * (|u (i + 1) - u i| * |u i|) := by ring
    linarith [neg_le_of_abs_le hcross_abs]
  rw [tsum_mul_left] at hle_tsum
  have hpos_coef : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hmul_cs : -(1 / (N : ℝ)) * (2 * ‖u‖ ^ 2) ≤
      -(1 / (N : ℝ)) * ∑' i : ℤ, |diffOp u i| * |u i| :=
    mul_le_mul_of_nonpos_left (tsum_abs_diffOp_mul_le u) (by linarith)
  linarith [show -(2 / (N : ℝ)) * ‖u‖ ^ 2 = -(1 / (N : ℝ)) * (2 * ‖u‖ ^ 2) by ring]

private lemma two_mul_inner_cutoffOp_sldsDrift_le
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {N : ℕ} (hN : 1 ≤ N)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    2 * ⟪cutoffOp N u, sldsDrift hν hlam hf g ω s u⟫_ℝ ≤
      (-lam₀ + 2 * ouShift ω s) * cutoffEnergy N u + (4 * νMax / (N : ℝ)) * ‖u‖ ^ 2 +
        (2 + 1 / lam₀) * Real.exp (-2 * ouShift ω s) *
          (Dynamics.tailSqEnergy N (α s) + Dynamics.tailSqEnergy N (g s)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  let z := ouShift ω s
  let w := cutoffOp N u
  let t₁ := siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian u)
  let t₂ := siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) u
  let t₃ := nemytskiiLp f hf s (Real.exp z • u)
  have hinner_eq : ⟪w, sldsDrift hν hlam hf g ω s u⟫_ℝ =
      -⟪w, t₁⟫_ℝ - ⟪w, t₂⟫_ℝ - Real.exp (-z) * ⟪w, t₃⟫_ℝ +
        Real.exp (-z) * ⟪w, g s⟫_ℝ + z * ⟪w, u⟫_ℝ := by
    change ⟪w, -t₁ - t₂ - Real.exp (-z) • t₃ + Real.exp (-z) • g s + z • u⟫_ℝ = _
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  have h1 : -2 * ⟪w, t₁⟫_ℝ ≤ (4 * νMax / (N : ℝ)) * ‖u‖ ^ 2 := by
    have ht1_eq : t₁ = ν 0 s • discreteLaplacian u := by
      ext i; simp [t₁, siteMul_apply, hν_unif i 0 s]
    have hν0 : 0 ≤ ν 0 s := hν.pos.le.trans (hν.lower_le 0 s)
    have hν_hi : ν 0 s ≤ νMax := hν.le_upper 0 s
    rw [ht1_eq, inner_smul_right, real_inner_comm]
    have hlap := neg_two_div_le_inner_discreteLaplacian_cutoffOp hN u
    have hmul1 : -(2 / (N : ℝ)) * ‖u‖ ^ 2 * ν 0 s ≤
        ⟪discreteLaplacian u, w⟫_ℝ * ν 0 s :=
      mul_le_mul_of_nonneg_right hlap hν0
    have hneg_coef : -(2 / (N : ℝ)) * ‖u‖ ^ 2 ≤ 0 := by
      have : 0 ≤ (2 / (N : ℝ)) * ‖u‖ ^ 2 := by positivity
      linarith
    have hmul2 : -(2 / (N : ℝ)) * ‖u‖ ^ 2 * νMax ≤ -(2 / (N : ℝ)) * ‖u‖ ^ 2 * ν 0 s :=
      mul_le_mul_of_nonpos_left hν_hi hneg_coef
    linarith [show (4 * νMax / (N : ℝ)) * ‖u‖ ^ 2 = -2 * (-(2 / (N : ℝ)) * ‖u‖ ^ 2 * νMax) by
      ring]
  have h2 : lam₀ * cutoffEnergy N u ≤ ⟪w, t₂⟫_ℝ := by
    rw [cutoffEnergy_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
    refine ((summable_cutoffWeight_mul_sq N u).mul_left lam₀).tsum_le_tsum (fun i ↦ ?_)
      (lp.summable_inner w t₂)
    rw [RCLike.inner_apply, conj_trivial]; simp only [w, t₂, cutoffOp_apply, siteMul_apply]
    dsimp [cutoffWeight]
    have hw_nn : 0 ≤ cutoffRho ((|i| : ℝ) / (N : ℝ)) := cutoffRho_nonneg _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlam.lower_le i s) hw_nn) (sq_nonneg (u i))
    have heq1 : lam₀ * (cutoffRho ((|i| : ℝ) / (N : ℝ)) * (u i) ^ 2) =
        lam₀ * cutoffRho ((|i| : ℝ) / (N : ℝ)) * (u i) ^ 2 := by ring
    have heq2 : lam i s * u i * (cutoffRho ((|i| : ℝ) / (N : ℝ)) * u i) =
        lam i s * cutoffRho ((|i| : ℝ) / (N : ℝ)) * (u i) ^ 2 := by ring
    linarith
  have hrho_zero_of_le {i : ℤ} (hi : ¬((N : ℤ) < |i|)) : cutoffWeight N i = 0 := by
    refine cutoffRho_eq_zero ?_
    rw [div_le_one hN_pos]
    have hi' : |i| ≤ (N : ℤ) := not_lt.mp hi
    exact_mod_cast hi'
  have h3 : -2 * (Real.exp (-z) * ⟪w, t₃⟫_ℝ) ≤
      2 * Real.exp (-2 * z) * Dynamics.tailSqEnergy N (α s) := by
    have hsumL : Summable fun i : ℤ ↦
        -2 * (Real.exp (-z) * (f i (Real.exp z * u i) s * (cutoffWeight N i * u i))) :=
      ((lp.summable_inner (𝕜 := ℝ) w t₃).mul_left (-2 * Real.exp (-z))).congr fun i ↦ by
        simp only [w, t₃, RCLike.inner_apply, conj_trivial, cutoffOp_apply, nemytskiiLp_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        dsimp [cutoffWeight]; ring
    have hsumR : Summable fun i : ℤ ↦
        2 * Real.exp (-2 * z) * (if (N : ℤ) < |i| then (α s i) ^ 2 else 0) :=
      ((summable_sq_of_lp (α s)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mul_left _
    have htsum_eq : -2 * (Real.exp (-z) * ⟪w, t₃⟫_ℝ) =
        ∑' i : ℤ, -2 * (Real.exp (-z) * (f i (Real.exp z * u i) s * (cutoffWeight N i * u i))) := by
      rw [lp.inner_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
    rw [htsum_eq, Dynamics.tailSqEnergy_def, ← tsum_mul_left]
    refine hsumL.tsum_le_tsum (fun i ↦ ?_) hsumR
    by_cases hgt : (N : ℤ) < |i|
    · simp only [hgt, ↓reduceIte]
      have hcoer := hf.coercive i (Real.exp z * u i) s
      have hw_nn : 0 ≤ cutoffWeight N i := cutoffWeight_nonneg N i
      have hw_le1 : cutoffWeight N i ≤ 1 := cutoffWeight_le_one N i
      have hprod : -(cutoffWeight N i * ((Real.exp z * u i) * f i (Real.exp z * u i) s)) ≤
          (α s i) ^ 2 := by
        have h1' : -((Real.exp z * u i) * f i (Real.exp z * u i) s) ≤ (α s i) ^ 2 := by linarith
        rcases le_or_gt 0 ((Real.exp z * u i) * f i (Real.exp z * u i) s) with hp | hp
        · have : 0 ≤ cutoffWeight N i * ((Real.exp z * u i) * f i (Real.exp z * u i) s) :=
            mul_nonneg hw_nn hp
          nlinarith [sq_nonneg (α s i)]
        · nlinarith
      have hexp2 : Real.exp (-2 * z) * Real.exp z = Real.exp (-z) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul_exp := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two
        (Real.exp_pos (-2 * z)).le)
      calc -2 * (Real.exp (-z) * (f i (Real.exp z * u i) s * (cutoffWeight N i * u i)))
          = 2 * Real.exp (-2 * z) *
              (-(cutoffWeight N i * ((Real.exp z * u i) * f i (Real.exp z * u i) s))) := by
            rw [← hexp2]; ring
        _ ≤ 2 * Real.exp (-2 * z) * (α s i) ^ 2 := hmul_exp
    · simp [hrho_zero_of_le hgt, hgt]
  have h4 : 2 * (Real.exp (-z) * ⟪w, g s⟫_ℝ) ≤
      lam₀ * cutoffEnergy N u + (1 / lam₀) * Real.exp (-2 * z) * Dynamics.tailSqEnergy N (g s) := by
    have hsumL : Summable fun i : ℤ ↦
        2 * (Real.exp (-z) * (g s i * (cutoffWeight N i * u i))) :=
      ((lp.summable_inner (𝕜 := ℝ) w (g s)).mul_left (2 * Real.exp (-z))).congr fun i ↦ by
        simp only [w, RCLike.inner_apply, conj_trivial, cutoffOp_apply]
        dsimp [cutoffWeight]; ring
    have hsumR : Summable fun i : ℤ ↦
        lam₀ * (cutoffWeight N i * (u i) ^ 2) +
          (1 / lam₀) * Real.exp (-2 * z) * (if (N : ℤ) < |i| then (g s i) ^ 2 else 0) :=
      ((summable_cutoffWeight_mul_sq N u).mul_left lam₀).add
        (((summable_sq_of_lp (g s)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mul_left _)
    have htsum_eq : 2 * (Real.exp (-z) * ⟪w, g s⟫_ℝ) =
        ∑' i : ℤ, 2 * (Real.exp (-z) * (g s i * (cutoffWeight N i * u i))) := by
      rw [lp.inner_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
    rw [htsum_eq, cutoffEnergy_eq_tsum, Dynamics.tailSqEnergy_def, ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_cutoffWeight_mul_sq N u).mul_left lam₀).tsum_add
        (((summable_sq_of_lp (g s)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mul_left _)]
    refine hsumL.tsum_le_tsum (fun i ↦ ?_) hsumR
    by_cases hgt : (N : ℤ) < |i|
    · simp only [hgt, ↓reduceIte]
      have hw_nn : 0 ≤ cutoffWeight N i := cutoffWeight_nonneg N i
      have hw_le1 : cutoffWeight N i ≤ 1 := cutoffWeight_le_one N i
      have hexp2 : (Real.exp (-z)) ^ 2 = Real.exp (-2 * z) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hsq : 2 * lam₀ * (Real.exp (-z) * g s i * u i) ≤
          lam₀ ^ 2 * (u i) ^ 2 + Real.exp (-2 * z) * (g s i) ^ 2 := by
        nlinarith [sq_nonneg (lam₀ * u i - Real.exp (-z) * g s i), hexp2]
      have hyoung : 2 * (Real.exp (-z) * (g s i * u i)) ≤
          lam₀ * (u i) ^ 2 + (1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2 := by
        have hdiv : (2 * lam₀ * (Real.exp (-z) * g s i * u i)) / lam₀ ≤
            (lam₀ ^ 2 * (u i) ^ 2 + Real.exp (-2 * z) * (g s i) ^ 2) / lam₀ :=
          div_le_div_of_nonneg_right hsq hlam.pos.le
        have hrewL : (2 * lam₀ * (Real.exp (-z) * g s i * u i)) / lam₀ =
            2 * (Real.exp (-z) * (g s i * u i)) := by field_simp [hlam.pos.ne']
        have hrewR : (lam₀ ^ 2 * (u i) ^ 2 + Real.exp (-2 * z) * (g s i) ^ 2) / lam₀ =
            lam₀ * (u i) ^ 2 + (1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2 := by
          field_simp [hlam.pos.ne']
        linarith
      have hmul_w := mul_le_mul_of_nonneg_left hyoung hw_nn
      have htail_w : cutoffWeight N i * ((1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2) ≤
          (1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2 :=
        mul_le_of_le_one_left (by have := hlam.pos; positivity) hw_le1
      calc 2 * (Real.exp (-z) * (g s i * (cutoffWeight N i * u i)))
          = cutoffWeight N i * (2 * (Real.exp (-z) * (g s i * u i))) := by ring
        _ ≤ cutoffWeight N i * (lam₀ * (u i) ^ 2 +
              (1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2) := hmul_w
        _ ≤ lam₀ * (cutoffWeight N i * (u i) ^ 2) +
              (1 / lam₀) * Real.exp (-2 * z) * (g s i) ^ 2 := by linarith
    · simp [hrho_zero_of_le hgt, hgt]
  have h5 : z * ⟪w, u⟫_ℝ = z * cutoffEnergy N u := by
    rw [cutoffEnergy_def, real_inner_comm]
  simp only [z] at hinner_eq h1 h2 h3 h4 h5 ⊢
  rw [hinner_eq, h5]
  have htail_split : (2 + 1 / lam₀) * Real.exp (-2 * ouShift ω s) *
      (Dynamics.tailSqEnergy N (α s) + Dynamics.tailSqEnergy N (g s)) =
      2 * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (α s) +
        (1 / lam₀) * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (g s) +
        ((1 / lam₀) * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (α s) +
          2 * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (g s)) := by ring
  have htail_nn1 : 0 ≤ (1 / lam₀) * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (α s) :=
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr hlam.pos.le) (Real.exp_pos _).le)
      (Dynamics.tailSqEnergy_nonneg N _)
  have htail_nn2 : 0 ≤ 2 * Real.exp (-2 * ouShift ω s) * Dynamics.tailSqEnergy N (g s) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
      (Dynamics.tailSqEnergy_nonneg N _)
  linarith

private lemma continuous_mildSol
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (a : ℝ)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Continuous (mildSol hν hlam hf a ω v_τ g) := by
  have hIic : ContinuousOn (mildSol hν hlam hf a ω v_τ g) (Set.Iic a) :=
    (continuousOn_const (c := v_τ)).congr fun s (hs : s ≤ a) ↦ by
      rcases lt_or_eq_of_le hs with hlt | h_eq
      · exact mildSol_of_lt hν hlam hf a ω v_τ (g := g) hlt
      · subst h_eq; exact mildSol_initial hν hlam hf g s ω v_τ
  have huniv : ContinuousOn (mildSol hν hlam hf a ω v_τ g) (Set.Iic a ∪ Set.Ici a) :=
    hIic.union_of_isClosed (continuousOn_mildSol hν hlam hf g ω a v_τ) isClosed_Iic isClosed_Ici
  rwa [Set.Iic_union_Ici, continuousOn_univ] at huniv

private lemma cutoffEnergy_mildSol_pullback_le
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {N : ℕ} (hN : 1 ≤ N)
    (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (t : ℝ≥0)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    cutoffEnergy N (sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ) ≤
      Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2 +
        (4 * νMax / (N : ℝ)) * (∫ u in (-(t : ℝ))..0,
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            ‖mildSol hν hlam hf (τ - (t : ℝ))
              (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g (u + τ)‖ ^ 2) +
        (2 + 1 / lam₀) * ∫ u in (-(t : ℝ))..0,
          Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
            (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) := by
  let a : ℝ := τ - (t : ℝ)
  have hab : a ≤ τ := sub_le_self τ t.coe_nonneg
  let ω' := ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω
  have hshift_eq : ProbabilityTheory.ergodicTemperedWienerShift (-detShift (-(t : ℝ)) τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) = ω' := by
    dsimp [ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add]; congr 1; ring
  have hcoc_eq : sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ =
      mildSol hν hlam hf a ω' v_τ g τ := by
    rw [sldsCocycle_def, hshift_eq, detShift_apply]; congr 1; ring
  rw [hcoc_eq]
  let v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 := mildSol hν hlam hf a ω' v_τ g
  have hy_ac : _root_.AbsolutelyContinuousOnInterval (fun s ↦ cutoffEnergy N (v s)) a τ :=
    (absolutelyContinuousOnInterval_mildSol hν hlam hf g ω' hab v_τ).comp_of_contDiffAt
      (φ := fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ ⟪x, cutoffOp N x⟫_ℝ) fun _ _ ↦
        (ContDiff.inner (𝕜 := ℝ) contDiff_id (cutoffOp N).contDiff).contDiffAt
  let h : ℝ → ℝ := fun s ↦ (4 * νMax / (N : ℝ)) * ‖v s‖ ^ 2 +
    (2 + 1 / lam₀) * Real.exp (-2 * ouShift ω' s) *
      (Dynamics.tailSqEnergy N (α s) + Dynamics.tailSqEnergy N (g s))
  have htail_cont (φ : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
      Continuous (fun s : ℝ ↦ Dynamics.tailSqEnergy N (φ s)) := by
    have heq : (fun s : ℝ ↦ Dynamics.tailSqEnergy N (φ s)) =
        fun s : ℝ ↦ ‖siteMul (fun i : ℤ ↦ if (N : ℤ) < |i| then (1 : ℝ) else 0) zero_le_one
          (fun _ ↦ by split_ifs <;> norm_num) (φ s)‖ ^ 2 := by
      ext s; rw [norm_sq_eq_tsum_sq_of_lp, Dynamics.tailSqEnergy_def]
      congr 1; ext i; simp only [siteMul_apply]; split_ifs <;> ring
    rw [heq]; fun_prop
  have hh_cont : Continuous h := by
    have hv_cont : Continuous v := continuous_mildSol hν hlam hf g ω' a v_τ
    have hα_cont := htail_cont α
    have hg_cont := htail_cont g
    have hou_cont := continuous_ouShift ω'
    dsimp [h]; fun_prop
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a τ),
      deriv (fun u ↦ cutoffEnergy N (v u)) s ≤ (-lam₀ + 2 * ouShift ω' s) * cutoffEnergy N (v s) +
        h s := by
    filter_upwards [ae_hasDerivAt_mildSol hν hlam hf g ω' hab v_τ] with s hs
    have hder_op : HasDerivAt (fun u ↦ cutoffOp N (v u))
        (cutoffOp N (sldsDrift hν hlam hf g ω' s (v s))) s :=
      (cutoffOp N).hasFDerivAt.comp_hasDerivAt s hs
    have hder_en : HasDerivAt (fun u ↦ cutoffEnergy N (v u))
        (2 * ⟪cutoffOp N (v s), sldsDrift hν hlam hf g ω' s (v s)⟫_ℝ) s := by
      have h0 := HasDerivAt.inner (𝕜 := ℝ) hs hder_op
      have hsym : ⟪v s, cutoffOp N (sldsDrift hν hlam hf g ω' s (v s))⟫_ℝ +
          ⟪sldsDrift hν hlam hf g ω' s (v s), cutoffOp N (v s)⟫_ℝ =
          2 * ⟪cutoffOp N (v s), sldsDrift hν hlam hf g ω' s (v s)⟫_ℝ := by
        rw [inner_cutoffOp_symm, real_inner_comm (sldsDrift hν hlam hf g ω' s (v s))]; ring
      exact h0.congr_deriv hsym
    rw [hder_en.deriv]; dsimp [h]
    exact (two_mul_inner_cutoffOp_sldsDrift_le hν hν_unif hlam hf g hN ω' s (v s)).trans_eq
      (by ring)
  have hgron := integrating_factor_gronwall_bound hab (continuous_ouShift ω') hy_ac
    (hh_cont.intervalIntegrable a τ) hderiv
  have hva : cutoffEnergy N (v a) ≤ ‖v_τ‖ ^ 2 := by
    dsimp [v]; rw [mildSol_initial]; exact cutoffEnergy_le_norm_sq N v_τ
  have hτ_sub_a : τ - a = (t : ℝ) := by dsimp [a]; ring
  have hou_shift (q : ℝ) : ouShift ω' q = ouShift ω (q - τ) := by
    dsimp [ouShift, ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add, neg_add_eq_sub]
  have hint_a_τ : (∫ r in a..τ, ouShift ω' r) = ∫ r in (-(t : ℝ))..0, ouShift ω r := by
    have hcongr : (∫ r in a..τ, ouShift ω' r) = ∫ r in a..τ, ouShift ω (r - τ) :=
      intervalIntegral.integral_congr fun r _ ↦ hou_shift r
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
    congr 1 <;> [dsimp [a]; skip] <;> ring
  have hint_s_τ (s : ℝ) : (∫ r in s..τ, ouShift ω' r) = ∫ r in (s - τ)..0, ouShift ω r := by
    have hcongr : (∫ r in s..τ, ouShift ω' r) = ∫ r in s..τ, ouShift ω (r - τ) :=
      intervalIntegral.integral_congr fun r _ ↦ hou_shift r
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
    congr 1; ring
  have h_shift_int : (∫ s in a..τ,
      Real.exp (-lam₀ * (τ - s) + 2 * ∫ r in s..τ, ouShift ω' r) * h s) =
      ∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * h (u + τ) := by
    have h1 : (∫ s in a..τ,
        Real.exp (-lam₀ * (τ - s) + 2 * ∫ r in s..τ, ouShift ω' r) * h s) =
        ∫ s in a..τ,
          Real.exp (lam₀ * (s - τ) + 2 * ∫ r in (s - τ)..0, ouShift ω r) * h ((s - τ) + τ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hint_s_τ s, sub_add_cancel]; congr 2; ring
    rw [h1, intervalIntegral.integral_comp_sub_right
      (fun u ↦ Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * h (u + τ)) τ]
    congr 1 <;> [dsimp [a]; skip] <;> ring
  have h_split_h : (∫ u in (-(t : ℝ))..0,
      Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * h (u + τ)) =
      (4 * νMax / (N : ℝ)) * (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * ‖v (u + τ)‖ ^ 2) +
      (2 + 1 / lam₀) * (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
          (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))) := by
    have hi1 : IntervalIntegrable (fun u ↦
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
          ((4 * νMax / (N : ℝ)) * ‖v (u + τ)‖ ^ 2)) volume (-(t : ℝ)) 0 := by
      have hc : Continuous (fun u ↦
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            ((4 * νMax / (N : ℝ)) * ‖v (u + τ)‖ ^ 2)) := by
        have hvc : Continuous v := continuous_mildSol hν hlam hf g ω' a v_τ
        have hintc := continuous_integral_ouShift_to_zero ω
        fun_prop
      exact hc.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
          ((2 + 1 / lam₀) * Real.exp (-2 * ouShift ω' (u + τ)) *
            (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))))
        volume (-(t : ℝ)) 0 := by
      have hc : Continuous (fun u ↦
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            ((2 + 1 / lam₀) * Real.exp (-2 * ouShift ω' (u + τ)) *
              (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))))) := by
        have houc' : Continuous (fun u : ℝ ↦ ouShift ω' (u + τ)) :=
          (continuous_ouShift ω').comp (continuous_id.add continuous_const)
        have hintc := continuous_integral_ouShift_to_zero ω
        have h1 : Continuous fun u : ℝ ↦ Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) := by
          fun_prop
        have h2 : Continuous fun u : ℝ ↦ (2 + 1 / lam₀) * Real.exp (-2 * ouShift ω' (u + τ)) := by
          fun_prop
        have h3 : Continuous fun u : ℝ ↦
            Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)) :=
          (continuous_tailSqEnergy_shift N τ α).add (continuous_tailSqEnergy_shift N τ g)
        exact h1.mul (h2.mul h3)
      exact hc.intervalIntegrable _ _
    have hcongr_sum : (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * h (u + τ)) =
        ∫ u in (-(t : ℝ))..0,
          (Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              ((4 * νMax / (N : ℝ)) * ‖v (u + τ)‖ ^ 2) +
            Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              ((2 + 1 / lam₀) * Real.exp (-2 * ouShift ω' (u + τ)) *
                (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))))) :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp [h]; ring
    rw [hcongr_sum, intervalIntegral.integral_add hi1 hi2]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hou_shift (u + τ), add_sub_cancel_right]
      calc Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            ((2 + 1 / lam₀) * Real.exp (-2 * ouShift ω u) *
              (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))))
          = (2 + 1 / lam₀) * ((Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              Real.exp (-2 * ouShift ω u)) *
              (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))) := by
            ring
        _ = (2 + 1 / lam₀) *
              (Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
                (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))) := by
            rw [← Real.exp_add]; congr 3; ring
  have hterm1_le : Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) *
      cutoffEnergy N (v a) ≤
      Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hva (Real.exp_pos _).le
  rw [hτ_sub_a, hint_a_τ, h_shift_int, h_split_h, ← add_assoc] at hgron
  dsimp [v, a, ω'] at hgron hterm1_le ⊢
  exact hgron.trans (add_le_add (add_le_add hterm1_le le_rfl) le_rfl)

private lemma integral_exp_neg_mul_sub_le {a b δ : ℝ} (_hab : a ≤ b) (hδ : 0 < δ) :
    (∫ s in a..b, Real.exp (-δ * (b - s))) ≤ 1 / δ := by
  have hderiv (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ (1 / δ) * Real.exp (-δ * (b - u))) (Real.exp (-δ * (b - s))) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -δ * (b - u)) δ s := by
      simpa using ((hasDerivAt_id s).const_sub b |>.const_mul (-δ))
    exact ((h1.exp).const_mul (1 / δ)).congr_deriv (by field_simp [hδ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((by fun_prop : Continuous fun s ↦ Real.exp (-δ * (b - s))).intervalIntegrable a b)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (1 / δ) * Real.exp (-δ * (b - a)) := by positivity
  linarith

private lemma integral_exp_mul_norm_mildSol_sq_le_of_bound
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {lamEff : ℝ} (hlamEff : 0 < lamEff) (hlamEff_le : lamEff ≤ lam₀)
    (hdrift : ∀ (ω' : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
      (u : lp (fun _ : ℤ ↦ ℝ) 2), 2 * ⟪u, sldsDrift hν hlam hf g ω' s u⟫_ℝ ≤
        (-lamEff + 2 * ouShift ω' s) * ‖u‖ ^ 2 +
          (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * Real.exp (-2 * ouShift ω' s))
    (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    ∃ (T₁ : ℝ≥0) (M₁ : ℝ), 0 ≤ M₁ ∧ ∀ ⦃t : ℝ≥0⦄, T₁ ≤ t →
      ∀ v_τ ∈ absorbingSet lam₀ lamEff α g (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω),
        (∫ u in (-(t : ℝ))..0,
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            ‖mildSol hν hlam hf (τ - (t : ℝ))
              (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g (u + τ)‖ ^ 2) ≤ M₁ := by
  let δ : ℝ := lamEff / 2
  have hδ : 0 < δ := half_pos hlamEff
  let lam₁ : ℝ := lamEff / 2
  have hlam₁_pos : 0 < lam₁ := half_pos hlamEff
  have hcesaro : Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..(-t), ouShift ω r) / (-t)) atTop (𝓝 0) :=
    (ProbabilityTheory.tendsto_integral_ergodicOuVar_div_atBot ω).comp
      (tendsto_neg_atTop_atBot.comp tendsto_id)
  obtain ⟨T_c, hT_c⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hcesaro (lam₁ / 4) (by positivity))
  have hR_temp := (Dynamics.mem_temperedUniverse_iff.mp
    (absorbingSet_mem_temperedUniverse hlam.pos hlamEff α g)).2.2 (lam₁ / 2)
      (by positivity) τ ω
  obtain ⟨T_r, hT_r⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hR_temp (1 / 2) (by norm_num))
  let T₁ : ℝ≥0 := ⟨max 1 (max T_c T_r), zero_le_one.trans (le_max_left 1 _)⟩
  let C : ℝ := 2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀
  have hC_nn : 0 ≤ C := by have := hlam.pos; positivity
  let R₁ : ℝ := 1 + C * ∫ w in Set.Iic (0 : ℝ),
    Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r)
  have hR₁_pos : 1 ≤ R₁ := by
    have hint_nn : 0 ≤ ∫ w in Set.Iic (0 : ℝ),
        Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) :=
      setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
    dsimp [R₁]; linarith [mul_nonneg hC_nn hint_nn]
  refine ⟨T₁, R₁ / δ, by positivity, fun t ht v_τ hv_τ ↦ ?_⟩
  let a : ℝ := τ - (t : ℝ)
  let ω' := ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω
  let v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 := mildSol hν hlam hf a ω' v_τ g
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := (le_max_left 1 _).trans ht
  have ht_geTc : T_c ≤ (t : ℝ) := ((le_max_left T_c T_r).trans (le_max_right 1 _)).trans ht
  have ht_geTr : T_r ≤ (t : ℝ) := ((le_max_right T_c T_r).trans (le_max_right 1 _)).trans ht
  have hces_bd : 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r ≤ (lam₁ / 2) * (t : ℝ) := by
    have hd := hT_c (t : ℝ) ht_geTc
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (t : ℝ)),
      div_lt_iff₀ (by linarith)] at hd
    have hsym : (∫ r in (-(t : ℝ))..0, ouShift ω r) = -(∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r) :=
      intervalIntegral.integral_symm 0 (-(t : ℝ))
    have habs_le := le_abs_self (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    have hneg_le := neg_le_abs (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    dsimp [ouShift] at hd hsym habs_le hneg_le ⊢
    linarith
  have hv_norm : ‖v_τ‖ ^ 2 ≤
      Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (Dynamics.norm_le_familyNorm
        (Dynamics.isBounded_of_mem_temperedUniverse
          (absorbingSet_mem_temperedUniverse hlam.pos hlamEff α g) _ _) hv_τ) 2
  have hR_bd : Real.exp (-(lam₁ / 2) * (t : ℝ)) *
      Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 ≤ 1 := by
    have hd := hT_r (t : ℝ) ht_geTr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    linarith
  have hterm1_init : Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) *
      ‖v_τ‖ ^ 2 ≤ 1 := by
    have hexp_le : Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) ≤
        Real.exp (-(lam₁ / 2) * (t : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2
        ≤ Real.exp (-(lam₁ / 2) * (t : ℝ)) *
            Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
              (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
          mul_le_mul hexp_le hv_norm (sq_nonneg _) (Real.exp_pos _).le
      _ ≤ 1 := hR_bd
  have hpointwise (u : ℝ) (hu : u ∈ Set.Icc (-(t : ℝ)) 0) :
      Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * ‖v (u + τ)‖ ^ 2 ≤
        R₁ * Real.exp (-δ * (-u)) := by
    have has_le : a ≤ u + τ := by dsimp [a]; linarith [hu.1]
    have huτ_le : u + τ ≤ τ := by linarith [hu.2]
    have hy_ac : _root_.AbsolutelyContinuousOnInterval (fun s ↦ ‖v s‖ ^ 2) a (u + τ) :=
      _root_.AbsolutelyContinuousOnInterval.comp_of_contDiffAt
        (absolutelyContinuousOnInterval_mildSol hν hlam hf g ω' has_le v_τ)
        (φ := fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
    have hh_int : IntervalIntegrable
        (fun s : ℝ ↦ C * Real.exp (-2 * ouShift ω' s)) volume a (u + τ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_ouShift ω')))).intervalIntegrable a (u + τ)
    have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a (u + τ)),
        deriv (fun r ↦ ‖v r‖ ^ 2) s ≤ (-lam₁ + 2 * ouShift ω' s) * ‖v s‖ ^ 2 +
          C * Real.exp (-2 * ouShift ω' s) := by
      filter_upwards [ae_hasDerivAt_mildSol hν hlam hf g ω' has_le v_τ] with s hs
      rw [hs.norm_sq.deriv]
      have h0 := hdrift ω' s (v s)
      have hcoeff : -lamEff + 2 * ouShift ω' s ≤ -lam₁ + 2 * ouShift ω' s := by
        dsimp [lam₁]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v s‖)
      dsimp [C, ouShift] at h0 hmul ⊢
      linarith
    have hgron :=
      integrating_factor_gronwall_bound has_le (continuous_ouShift ω') hy_ac hh_int hderiv
    have hva : ‖v a‖ ^ 2 = ‖v_τ‖ ^ 2 := by dsimp [v]; rw [mildSol_initial]
    have hou_shift (q : ℝ) : ouShift ω' q = ouShift ω (q - τ) := by
      dsimp [ouShift, ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add, neg_add_eq_sub]
    have hint1 : (∫ r in a..(u + τ), ouShift ω' r) = ∫ r in (-(t : ℝ))..u, ouShift ω r := by
      have hcongr : (∫ r in a..(u + τ), ouShift ω' r) = ∫ r in a..(u + τ), ouShift ω (r - τ) :=
        intervalIntegral.integral_congr fun r _ ↦ hou_shift r
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
      congr 1 <;> [dsimp [a]; skip] <;> ring
    have hint2 (s : ℝ) : (∫ r in s..(u + τ), ouShift ω' r) = ∫ r in (s - τ)..u, ouShift ω r := by
      have hcongr : (∫ r in s..(u + τ), ouShift ω' r) = ∫ r in s..(u + τ), ouShift ω (r - τ) :=
        intervalIntegral.integral_congr fun r _ ↦ hou_shift r
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
      congr 1; ring
    have h_int_shift : (∫ s in a..(u + τ),
        Real.exp (-lam₁ * ((u + τ) - s) + 2 * ∫ r in s..(u + τ), ouShift ω' r) *
          (C * Real.exp (-2 * ouShift ω' s))) =
        C * ∫ w in (-(t : ℝ))..u,
          Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r) := by
      have h1 : (∫ s in a..(u + τ),
          Real.exp (-lam₁ * ((u + τ) - s) + 2 * ∫ r in s..(u + τ), ouShift ω' r) *
            (C * Real.exp (-2 * ouShift ω' s))) =
          C * ∫ s in a..(u + τ),
            Real.exp (lam₁ * ((s - τ) - u) - 2 * ouShift ω (s - τ) +
              2 * ∫ r in (s - τ)..u, ouShift ω r) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hou_shift s, hint2 s]
        calc Real.exp (-lam₁ * (u + τ - s) + 2 * ∫ r in s - τ..u, ouShift ω r) *
              (C * Real.exp (-2 * ouShift ω (s - τ)))
            = C * (Real.exp (-lam₁ * (u + τ - s) + 2 * ∫ r in s - τ..u, ouShift ω r) *
                Real.exp (-2 * ouShift ω (s - τ))) := by ring
          _ = C * Real.exp (lam₁ * (s - τ - u) - 2 * ouShift ω (s - τ) +
                2 * ∫ r in s - τ..u, ouShift ω r) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [h1, intervalIntegral.integral_comp_sub_right
        (fun w ↦ Real.exp (lam₁ * (w - u) - 2 * ouShift ω w +
          2 * ∫ r in w..u, ouShift ω r)) τ]
      congr 2 <;> [dsimp [a]; skip] <;> ring
    rw [hva, hint1, h_int_shift] at hgron
    have hmul_gron := mul_le_mul_of_nonneg_left hgron
      (Real.exp_pos (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r)).le
    have h_add_int1 : (∫ r in (-(t : ℝ))..u, ouShift ω r) + (∫ r in u..0, ouShift ω r) =
        ∫ r in (-(t : ℝ))..0, ouShift ω r :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_ouShift ω).intervalIntegrable _ _)
        ((continuous_ouShift ω).intervalIntegrable _ _)
    have hdiff_u : (lam₀ - lamEff) * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlamEff_le) hu.2
    have h_p1 : Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
        (Real.exp (-lam₁ * (u + τ - a) +
          2 * ∫ r in (-(t : ℝ))..u, ouShift ω r) * ‖v_τ‖ ^ 2) ≤
        Real.exp (-δ * (-u)) *
          (Real.exp (-lam₁ * (t : ℝ) +
            2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2) := by
      have hexp : Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
          Real.exp (-lam₁ * (u + τ - a) + 2 * ∫ r in (-(t : ℝ))..u, ouShift ω r) ≤
          Real.exp (-δ * (-u)) *
            Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        dsimp [a, lam₁, δ]; ring_nf; linarith [h_add_int1, hdiff_u]
      calc Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            (Real.exp (-lam₁ * (u + τ - a) +
              2 * ∫ r in (-(t : ℝ))..u, ouShift ω r) * ‖v_τ‖ ^ 2)
          = (Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              Real.exp (-lam₁ * (u + τ - a) + 2 * ∫ r in (-(t : ℝ))..u, ouShift ω r)) *
              ‖v_τ‖ ^ 2 := by ring
        _ ≤ (Real.exp (-δ * (-u)) *
              Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r)) *
              ‖v_τ‖ ^ 2 := mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
        _ = _ := by ring
    have h_p2 : Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
        (C * ∫ w in (-(t : ℝ))..u,
          Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r)) ≤
        Real.exp (-δ * (-u)) * (C * ∫ w in Set.Iic (0 : ℝ),
          Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r)) := by
      rw [mul_left_comm (Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r)) C,
        mul_left_comm (Real.exp (-δ * (-u))) C]
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      rw [← intervalIntegral.integral_const_mul
        (Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r))]
      have hcongr_w : (∫ w in (-(t : ℝ))..u,
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r)) =
          (Real.exp ((lam₀ - lamEff) * u) * Real.exp (-δ * (-u))) * ∫ w in (-(t : ℝ))..u,
            Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) := by
        rw [← intervalIntegral.integral_const_mul
          (Real.exp ((lam₀ - lamEff) * u) * Real.exp (-δ * (-u)))]
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        have h_add_w : (∫ r in w..u, ouShift ω r) + (∫ r in u..0, ouShift ω r) =
            ∫ r in w..0, ouShift ω r :=
          intervalIntegral.integral_add_adjacent_intervals
            ((continuous_ouShift ω).intervalIntegrable _ _)
            ((continuous_ouShift ω).intervalIntegrable _ _)
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
        dsimp [lam₁, δ]; ring_nf; linarith [h_add_w]
      have hint_w_le : (∫ w in (-(t : ℝ))..u,
          Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r)) ≤
          ∫ w in Set.Iic (0 : ℝ),
            Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) := by
        rw [intervalIntegral.integral_of_le (by linarith [hu.1, hu.2])]
        have hint_full : IntegrableOn (fun w : ℝ ↦
            Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r))
            (Set.Iic (0 : ℝ)) volume := by
          simpa only [sub_eq_add_neg, neg_mul] using
            ProbabilityTheory.integrableOn_exp_add_ergodicOuVar_Iic ω hlam₁_pos (-2) 2 0
        exact setIntegral_mono_set hint_full
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun w hw ↦ hw.2.trans hu.2)
      have hint_w_nn : 0 ≤ ∫ w in (-(t : ℝ))..u,
          Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) :=
        intervalIntegral.integral_nonneg (by linarith [hu.1, hu.2]) fun _ _ ↦ (Real.exp_pos _).le
      calc (∫ w in (-(t : ℝ))..u,
            Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r))
          = (Real.exp ((lam₀ - lamEff) * u) * Real.exp (-δ * (-u))) * ∫ w in (-(t : ℝ))..u,
              Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) :=
            hcongr_w
        _ ≤ (1 * Real.exp (-δ * (-u))) * ∫ w in (-(t : ℝ))..u,
              Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hdiff_u) (Real.exp_pos _).le)
              hint_w_nn
        _ ≤ Real.exp (-δ * (-u)) * ∫ w in Set.Iic (0 : ℝ),
              Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hint_w_le (Real.exp_pos _).le
    have h1' : Real.exp (-δ * (-u)) *
        (Real.exp (-lam₁ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2) ≤
        Real.exp (-δ * (-u)) * 1 :=
      mul_le_mul_of_nonneg_left hterm1_init (Real.exp_pos _).le
    calc Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * ‖v (u + τ)‖ ^ 2
        ≤ Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            (Real.exp (-lam₁ * (u + τ - a) + 2 * ∫ r in (-(t : ℝ))..u, ouShift ω r) *
                ‖v_τ‖ ^ 2 +
              C * ∫ w in (-(t : ℝ))..u,
                Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r)) :=
          hmul_gron
      _ = Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
            (Real.exp (-lam₁ * (u + τ - a) + 2 * ∫ r in (-(t : ℝ))..u, ouShift ω r) *
              ‖v_τ‖ ^ 2) +
            Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
              (C * ∫ w in (-(t : ℝ))..u,
                Real.exp (lam₁ * (w - u) - 2 * ouShift ω w + 2 * ∫ r in w..u, ouShift ω r)) :=
          mul_add _ _ _
      _ ≤ Real.exp (-δ * (-u)) * 1 + Real.exp (-δ * (-u)) * (C * ∫ w in Set.Iic (0 : ℝ),
            Real.exp (lam₁ * w - 2 * ouShift ω w + 2 * ∫ r in w..0, ouShift ω r)) :=
          add_le_add (h_p1.trans h1') h_p2
      _ = R₁ * Real.exp (-δ * (-u)) := by dsimp [R₁]; ring
  have hint_mono : (∫ u in (-(t : ℝ))..0,
      Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * ‖v (u + τ)‖ ^ 2) ≤
      ∫ u in (-(t : ℝ))..0, R₁ * Real.exp (-δ * (0 - u)) := by
    refine intervalIntegral.integral_mono_on (neg_nonpos.mpr t.coe_nonneg) ?_
      ((by fun_prop : Continuous fun u ↦ R₁ * Real.exp (-δ * (0 - u))).intervalIntegrable
        (-(t : ℝ)) 0)
      fun u hu ↦ ?_
    · have hc : Continuous (fun u ↦
          Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) * ‖v (u + τ)‖ ^ 2) := by
        have hvc : Continuous v := continuous_mildSol hν hlam hf g ω' a v_τ
        have hintc := continuous_integral_ouShift_to_zero ω
        fun_prop
      exact hc.intervalIntegrable _ _
    · simpa only [zero_sub] using hpointwise u hu
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have h_exp_bd := mul_le_mul_of_nonneg_left
    (integral_exp_neg_mul_sub_le (neg_nonpos.mpr t.coe_nonneg) hδ)
    (zero_le_one.trans hR₁_pos)
  calc (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
          ‖mildSol hν hlam hf (τ - (t : ℝ))
            (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g (u + τ)‖ ^ 2)
      ≤ R₁ * ∫ u in (-(t : ℝ))..0, Real.exp (-δ * (0 - u)) := hint_mono
    _ ≤ R₁ * (1 / δ) := h_exp_bd
    _ = R₁ / δ := by ring

private lemma tendsto_integral_exp_mul_tailSqEnergy_atTop
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Tendsto (fun N : ℕ ↦ ∫ u in Set.Iic (0 : ℝ),
      Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
        (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))))
      atTop (𝓝 0) := by
  let E : ℝ → ℝ := fun u ↦
    Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r)
  have hE_int : IntegrableOn E (Set.Iic (0 : ℝ)) volume := by
    simpa only [E, sub_eq_add_neg, neg_mul] using
      ProbabilityTheory.integrableOn_exp_add_ergodicOuVar_Iic ω hlam₀ (-2) 2 0
  let B : ℝ := ‖α‖ ^ 2 + ‖g‖ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hE_cont : Continuous E := by
    have houc := continuous_ouShift ω
    have hintc := continuous_integral_ouShift_to_zero ω
    dsimp [E]; fun_prop
  have h_dom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ B * E u)
    (fun N ↦ by
      have hαc := continuous_tailSqEnergy_shift N τ α
      have hgc := continuous_tailSqEnergy_shift N τ g
      exact (by fun_prop : Continuous fun u ↦ E u *
        (Dynamics.tailSqEnergy N (α (u + τ)) +
          Dynamics.tailSqEnergy N (g (u + τ)))).aestronglyMeasurable)
    (hE_int.const_mul B)
    (fun N ↦ Eventually.of_forall fun u ↦ by
      have hα_le : Dynamics.tailSqEnergy N (α (u + τ)) ≤ ‖α‖ ^ 2 :=
        (Dynamics.tailSqEnergy_le_norm_sq N _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm α _) 2)
      have hg_le : Dynamics.tailSqEnergy N (g (u + τ)) ≤ ‖g‖ ^ 2 :=
        (Dynamics.tailSqEnergy_le_norm_sq N _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm g _) 2)
      have hnonneg : 0 ≤ E u *
          (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) :=
        mul_nonneg (Real.exp_pos _).le
          (add_nonneg (Dynamics.tailSqEnergy_nonneg N _) (Dynamics.tailSqEnergy_nonneg N _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc E u * (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))
          ≤ E u * B := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (Real.exp_pos _).le
        _ = B * E u := mul_comm _ _)
    (Eventually.of_forall fun u ↦ by
      simpa only [add_zero, mul_zero] using
        ((Dynamics.tendsto_tailSqEnergy_atTop (α (u + τ))).add
          (Dynamics.tendsto_tailSqEnergy_atTop (g (u + τ)))).const_mul (E u))
  simpa only [integral_zero] using h_dom

private lemma lemma_asymptotically_null_of_bound
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {lamEff : ℝ} (hlamEff : 0 < lamEff) (hlamEff_le : lamEff ≤ lam₀)
    (hdrift : ∀ (ω' : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
      (u : lp (fun _ : ℤ ↦ ℝ) 2), 2 * ⟪u, sldsDrift hν hlam hf g ω' s u⟫_ℝ ≤
        (-lamEff + 2 * ouShift ω' s) * ‖u‖ ^ 2 +
          (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * Real.exp (-2 * ouShift ω' s)) :
    Dynamics.IsAsymptoticallyNullOn detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g) (absorbingSet lam₀ lamEff α g) := by
  rw [Dynamics.isAsymptoticallyNullOn_iff_sq]
  intro τ ω ε hε
  have hcesaro : Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..(-t), ouShift ω r) / (-t)) atTop (𝓝 0) :=
    (ProbabilityTheory.tendsto_integral_ergodicOuVar_div_atBot ω).comp
      (tendsto_neg_atTop_atBot.comp tendsto_id)
  obtain ⟨T_c, hT_c⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hcesaro (lam₀ / 4) (by have := hlam.pos; positivity))
  have hR_temp := (Dynamics.mem_temperedUniverse_iff.mp
    (absorbingSet_mem_temperedUniverse hlam.pos hlamEff α g)).2.2 (lam₀ / 2)
      (by have := hlam.pos; positivity) τ ω
  obtain ⟨T_r, hT_r⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hR_temp (ε ^ 2 / 3) (by positivity))
  obtain ⟨T₁, M₁, hM₁_nn, hM₁⟩ :=
    integral_exp_mul_norm_mildSol_sq_le_of_bound hν hlam hf g hlamEff hlamEff_le hdrift τ ω
  let C_g : ℝ := 2 + 1 / lam₀
  have hCg_pos : 0 < C_g := by have := hlam.pos; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp
      (tendsto_integral_exp_mul_tailSqEnergy_atTop hlam.pos α g τ ω)
      ((ε ^ 2 / 3) / C_g) (by positivity))
  let N₂ : ℕ := ⌈(4 * νMax * M₁) / (ε ^ 2 / 3)⌉₊ + 1
  let N : ℕ := max 1 (max N₁ N₂)
  have hN_ge1 : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN_ge1)
  let T₂ : ℝ≥0 := ⟨max 1 (max T_c T_r), zero_le_one.trans (le_max_left 1 _)⟩
  let T : ℝ≥0 := max T₁ T₂
  have hT₂ : (1 : ℝ) ≤ (T₂ : ℝ) := le_max_left 1 _
  refine ⟨T, lt_of_lt_of_le zero_lt_one (hT₂.trans (NNReal.coe_le_coe.mpr (le_max_right T₁ T₂))),
    2 * N, fun t ht v_τ hv_τ ↦ ?_⟩
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := (le_max_left 1 _).trans ((le_max_right T₁ T₂).trans ht)
  have ht_geTc : T_c ≤ (t : ℝ) :=
    ((le_max_left T_c T_r).trans (le_max_right 1 _)).trans ((le_max_right T₁ T₂).trans ht)
  have ht_geTr : T_r ≤ (t : ℝ) :=
    ((le_max_right T_c T_r).trans (le_max_right 1 _)).trans ((le_max_right T₁ T₂).trans ht)
  have hces_bd : 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r ≤ (lam₀ / 2) * (t : ℝ) := by
    have hd := hT_c (t : ℝ) ht_geTc
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (t : ℝ)),
      div_lt_iff₀ (by linarith)] at hd
    have hsym : (∫ r in (-(t : ℝ))..0, ouShift ω r) = -(∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r) :=
      intervalIntegral.integral_symm 0 (-(t : ℝ))
    have habs_le := le_abs_self (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    have hneg_le := neg_le_abs (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    dsimp [ouShift] at hd hsym habs_le hneg_le ⊢
    linarith
  have hv_norm : ‖v_τ‖ ^ 2 ≤
      Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (Dynamics.norm_le_familyNorm
        (Dynamics.isBounded_of_mem_temperedUniverse
          (absorbingSet_mem_temperedUniverse hlam.pos hlamEff α g) _ _) hv_τ) 2
  have hR_bd : Real.exp (-(lam₀ / 2) * (t : ℝ)) *
      Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 ≤ ε ^ 2 / 3 := by
    have hd := hT_r (t : ℝ) ht_geTr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    linarith
  have hterm1 : Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) *
      ‖v_τ‖ ^ 2 ≤ ε ^ 2 / 3 := by
    have hexp_le : Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) ≤
        Real.exp (-(lam₀ / 2) * (t : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-lam₀ * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2
        ≤ Real.exp (-(lam₀ / 2) * (t : ℝ)) *
            Dynamics.familyNorm (absorbingSet lam₀ lamEff α g) (detShift (-(t : ℝ)) τ)
              (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
          mul_le_mul hexp_le hv_norm (sq_nonneg _) (Real.exp_pos _).le
      _ ≤ ε ^ 2 / 3 := hR_bd
  have hterm2 : (4 * νMax / (N : ℝ)) * ∫ u in (-(t : ℝ))..0,
      Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
        ‖mildSol hν hlam hf (τ - (t : ℝ))
          (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g (u + τ)‖ ^ 2 ≤
      ε ^ 2 / 3 := by
    have hint_le := hM₁ ((le_max_left T₁ _).trans ht) v_τ hv_τ
    have hmul : (4 * νMax / (N : ℝ)) * (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u + 2 * ∫ r in u..0, ouShift ω r) *
          ‖mildSol hν hlam hf (τ - (t : ℝ))
            (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g (u + τ)‖ ^ 2) ≤
        (4 * νMax * M₁) / (N : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_left hint_le
        (by have := hν.max_pos; positivity : 0 ≤ 4 * νMax / (N : ℝ))
      have h_eq : (4 * νMax / (N : ℝ)) * M₁ = (4 * νMax * M₁) / (N : ℝ) := by ring
      exact h1'.trans_eq h_eq
    have hN2_le : (4 * νMax * M₁) / (ε ^ 2 / 3) ≤ (N : ℝ) := by
      have hceil : (4 * νMax * M₁) / (ε ^ 2 / 3) ≤ (N₂ : ℝ) := by
        dsimp [N₂]; push_cast; linarith [Nat.le_ceil ((4 * νMax * M₁) / (ε ^ 2 / 3))]
      exact hceil.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_right 1 _)))
    have hdiv_le : (4 * νMax * M₁) / (N : ℝ) ≤ ε ^ 2 / 3 := by
      rw [div_le_iff₀ hN_pos]
      exact ((div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 / 3)).mp hN2_le).trans_eq (by ring)
    exact hmul.trans hdiv_le
  have hterm3 : C_g * ∫ u in (-(t : ℝ))..0,
      Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
        (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) ≤
      ε ^ 2 / 3 := by
    have hint_Iic : (∫ u in (-(t : ℝ))..0,
        Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
          (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))) ≤
        ∫ u in Set.Iic (0 : ℝ),
          Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
            (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) := by
      rw [intervalIntegral.integral_of_le (neg_nonpos.mpr t.coe_nonneg)]
      have hE_int : IntegrableOn (fun u : ℝ ↦
          Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r))
          (Set.Iic (0 : ℝ)) volume := by
        simpa only [sub_eq_add_neg, neg_mul] using
          ProbabilityTheory.integrableOn_exp_add_ergodicOuVar_Iic ω hlam.pos (-2) 2 0
      have hint_dom : IntegrableOn (fun u : ℝ ↦
          Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
            (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))))
          (Set.Iic (0 : ℝ)) volume := by
        have hE_cont : Continuous (fun u : ℝ ↦
            Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r)) := by
          have houc := continuous_ouShift ω
          have hintc := continuous_integral_ouShift_to_zero ω
          fun_prop
        have hαc := continuous_tailSqEnergy_shift N τ α
        have hgc := continuous_tailSqEnergy_shift N τ g
        have hcont_prod : Continuous fun u : ℝ ↦
            Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
              (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) := by
          fun_prop
        refine (hE_int.const_mul (‖α‖ ^ 2 + ‖g‖ ^ 2)).mono' hcont_prod.aestronglyMeasurable
          (Eventually.of_forall fun u ↦ ?_)
        have hα_le : Dynamics.tailSqEnergy N (α (u + τ)) ≤ ‖α‖ ^ 2 :=
          (Dynamics.tailSqEnergy_le_norm_sq N _).trans
            (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm α _) 2)
        have hg_le : Dynamics.tailSqEnergy N (g (u + τ)) ≤ ‖g‖ ^ 2 :=
          (Dynamics.tailSqEnergy_le_norm_sq N _).trans
            (pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm g _) 2)
        have hnn : 0 ≤ Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
            (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ))) :=
          mul_nonneg (Real.exp_pos _).le
            (add_nonneg (Dynamics.tailSqEnergy_nonneg N _) (Dynamics.tailSqEnergy_nonneg N _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
              (Dynamics.tailSqEnergy N (α (u + τ)) + Dynamics.tailSqEnergy N (g (u + τ)))
            ≤ Real.exp (lam₀ * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) *
                (‖α‖ ^ 2 + ‖g‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = _ := mul_comm _ _
      exact setIntegral_mono_set hint_dom
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (Dynamics.tailSqEnergy_nonneg N _) (Dynamics.tailSqEnergy_nonneg N _)))
        (Eventually.of_forall fun _ hu ↦ hu.2)
    have hd := hN₁ N ((le_max_left N₁ N₂).trans (le_max_right 1 _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le
        (add_nonneg (Dynamics.tailSqEnergy_nonneg N _) (Dynamics.tailSqEnergy_nonneg N _)))] at hd
    have hmul := mul_le_mul_of_nonneg_left (hint_Iic.trans hd.le) hCg_pos.le
    exact hmul.trans_eq (mul_div_cancel₀ _ hCg_pos.ne')
  have hcut := cutoffEnergy_mildSol_pullback_le hν hν_unif hlam hf g hN_ge1 τ ω t v_τ
  calc Dynamics.tailSqEnergy (2 * N)
        (sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
          (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ)
      ≤ cutoffEnergy N (sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
          (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ) :=
        tailSqEnergy_two_mul_le_cutoffEnergy hN_ge1 _
    _ ≤ ε ^ 2 := by
        dsimp [C_g] at hterm3
        have hsum : _ ≤ (ε ^ 2 / 3 + ε ^ 2 / 3) + ε ^ 2 / 3 :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
        have hring : (ε ^ 2 / 3 + ε ^ 2 / 3) + ε ^ 2 / 3 = ε ^ 2 := by ring
        exact (hcut.trans hsum).trans_eq hring

/-- **Lemma 5.3** (`Noncompact_DCDS_arXiv_.tex:L1260-1275`): under $(\mathbf{A1})$–$(\mathbf{A4})$,
spatially uniform diffusivity $\nu_i(t) = \nu(t)$, and
$\tilde{\lambda} = \lambda_0 - \beta - 2 / \sqrt{\pi} > 0$, `sldsCocycle` is asymptotically null
on `absorbingSet lam₀ (lam₀ - β) α g`. -/
theorem lemma_asymptotically_null
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (hmargin : 0 < lam₀ - β - 2 / Real.sqrt Real.pi) :
    Dynamics.IsAsymptoticallyNullOn detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g) (absorbingSet lam₀ (lam₀ - β) α g) := by
  have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
  exact lemma_asymptotically_null_of_bound hν hν_unif hlam hf g (by linarith)
    (sub_le_self lam₀ hf.beta_nonneg) (two_mul_inner_sldsDrift_le_uniform hν hν_unif hlam hf g)

/-- Sharp asymptotic nullity without the $\lambda_0 - \beta - 2 / \sqrt{\pi} > 0$ margin: under
$(\mathbf{A1})$–$(\mathbf{A4})$ and spatially uniform diffusivity $\nu_i(t) = \nu(t)$, `sldsCocycle`
is asymptotically null on `absorbingSet lam₀ lam₀ α g` for all $\lambda_0 > 0$ and $\beta \ge 0$. -/
theorem lemma_asymptotically_null_sharp
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    Dynamics.IsAsymptoticallyNullOn detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g) (absorbingSet lam₀ lam₀ α g) :=
  lemma_asymptotically_null_of_bound hν hν_unif hlam hf g hlam.pos le_rfl
    (two_mul_inner_sldsDrift_le_uniform_sharp hν hν_unif hlam hf g)

end AsymptoticNullSection

/-! ### 3. Main Pullback Attractor Theorem and Concrete Witnesses (Section 5.5) -/

section MainTheorem

/-- **Theorem 5.4** (`Noncompact_DCDS_arXiv_.tex:L1444-1449`): under $(\mathbf{A1})$–$(\mathbf{A4})$
and spatially uniform diffusivity $\nu_i(t) = \nu(t)$ (for all $\lambda_0 > 0$ and $\beta \ge 0$),
the continuous cocycle `sldsCocycle` generated by the non-autonomous stochastic lattice dynamical
system in $\ell^2(\mathbb{Z}, \mathbb{R})$ possesses a unique $\mathcal{D}(\ell^2)$-pullback
attractor `A = Dynamics.pullbackRandomOmegaLimit detShift ergodicTemperedWienerShift
(sldsCocycle hν hlam hf g) (absorbingSet lam₀ lam₀ α g)`, together with its truncated
$\omega$-limit intersection representation and Kolmogorov $\varepsilon$-entropy upper bound. -/
theorem theorem_existence_pullback_attractor
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    let P := ProbabilityTheory.ergodicTemperedWienerMeasure
    let θ₂ := ProbabilityTheory.ergodicTemperedWienerShift
    let Φ := sldsCocycle hν hlam hf g
    let K := absorbingSet lam₀ lam₀ α g
    let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
    let A := Dynamics.pullbackRandomOmegaLimit detShift θ₂ Φ K
    Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A ∧
      (∀ A', Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A' → A' = A) ∧
      (∀ (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (T_K : ℝ≥0), A τ ω =
        ⋂ (s : ℝ≥0) (_ : T_K ≤ s), closure (⋃ (t : ℝ≥0) (_ : s ≤ t),
          Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) '' K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω))) ∧
      (∀ (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {ε : ℝ}, 0 < ε →
        (∃ (T₀ : ℝ≥0) (_ : 0 < T₀) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T₀ ≤ t →
          ∀ u ∈ K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω),
            Dynamics.tailSqEnergy I₀ (Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) u) ≤ (ε / 2) ^ 2) ∧
        ∀ (T₀ : ℝ≥0) (I₀ : ℕ),
          (∀ ⦃t : ℝ≥0⦄, T₀ ≤ t → ∀ u ∈ K (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω),
            Dynamics.tailSqEnergy I₀ (Φ t (τ - (t : ℝ)) (θ₂ (-(t : ℝ)) ω) u) ≤ (ε / 2) ^ 2) →
          Metric.kolmogorovEpsilonEntropy ε (A τ ω) ≤
            ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) * Real.log
              ((⌊2 * Dynamics.familyNorm K τ ω * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ))) :=
  existsUnique_pullbackAttractor_nonautonomous_lp_and_entropy
    isMeasurableParametricFlow_ergodicTemperedWienerShift
    (isContinuousCocycle_sldsCocycle hν hlam hf g)
    (lemma_pullback_absorbing_set_sharp hν hν_unif hlam hf g)
    (isNullMeasurableRandomSet_absorbingSet hlam.pos hlam.pos α g)
    (lemma_asymptotically_null_sharp hν hν_unif hlam hf g)

/-- Non-degenerate concrete instantiation of `theorem_existence_pullback_attractor` for uniform
diffusivity `ν(i, t) = 1`, non-autonomous damping `exampleLam`, cubic-sine nonlinearity
`exampleNonlin`, and non-zero forcing `exampleForcing`. -/
theorem theorem_existence_pullback_attractor_example :
    let ν : ℤ → ℝ → ℝ := fun _ _ ↦ 1
    have hν : IsBoundedLatticeCoeff 1 1 ν :=
      ⟨zero_lt_one, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
        fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    let P := ProbabilityTheory.ergodicTemperedWienerMeasure
    let θ₂ := ProbabilityTheory.ergodicTemperedWienerShift
    let Φ := sldsCocycle hν isBoundedLatticeCoeff_exampleLam
      isDissipativeLatticeNonlinearity_exampleNonlin exampleForcing
    let K := absorbingSet 3 3 exampleAlpha exampleForcing
    let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
    let A := Dynamics.pullbackRandomOmegaLimit detShift θ₂ Φ K
    Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A ∧
      ∀ A', Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A' → A' = A := by
  let ν : ℤ → ℝ → ℝ := fun _ _ ↦ 1
  have hν : IsBoundedLatticeCoeff 1 1 ν :=
    ⟨zero_lt_one, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨hA, huniq, _, _⟩ := theorem_existence_pullback_attractor
    hν (fun _ _ _ ↦ rfl) isBoundedLatticeCoeff_exampleLam
    isDissipativeLatticeNonlinearity_exampleNonlin exampleForcing
  exact ⟨hA, huniq⟩

/-- Concrete instantiation of `theorem_existence_pullback_attractor` in the regime
`0 < λ₀ ≤ β + 2 / √π` (with `λ₀ = 1 / 2` and `β = 1 / 2`, so `λ₀ - β - 2 / √π < 0`). -/
theorem theorem_existence_pullback_attractor_small_lam₀_example :
    let ν : ℤ → ℝ → ℝ := fun _ _ ↦ 1
    let lam : ℤ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    have hν : IsBoundedLatticeCoeff 1 1 ν :=
      ⟨zero_lt_one, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
        fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    have hlam : IsBoundedLatticeCoeff (1 / 2) (1 / 2) lam :=
      ⟨by norm_num, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
        fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    let P := ProbabilityTheory.ergodicTemperedWienerMeasure
    let θ₂ := ProbabilityTheory.ergodicTemperedWienerShift
    let Φ := sldsCocycle hν hlam isDissipativeLatticeNonlinearity_exampleNonlin exampleForcing
    let K := absorbingSet (1 / 2) (1 / 2) exampleAlpha exampleForcing
    let 𝒟 := Dynamics.temperedUniverse (X := lp (fun _ : ℤ ↦ ℝ) 2) detShift θ₂
    let A := Dynamics.pullbackRandomOmegaLimit detShift θ₂ Φ K
    (1 / 2 : ℝ) - (1 / 2 : ℝ) - 2 / Real.sqrt Real.pi < 0 ∧
      Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A ∧
      ∀ A', Dynamics.IsPullbackAttractor P detShift θ₂ Φ 𝒟 A' → A' = A := by
  let ν : ℤ → ℝ → ℝ := fun _ _ ↦ 1
  let lam : ℤ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  have hν : IsBoundedLatticeCoeff 1 1 ν :=
    ⟨zero_lt_one, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hlam : IsBoundedLatticeCoeff (1 / 2) (1 / 2) lam :=
    ⟨by norm_num, le_rfl, fun _ ↦ continuous_const.locallyIntegrable,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨hA, huniq, _, _⟩ := theorem_existence_pullback_attractor
    hν (fun _ _ _ ↦ rfl) hlam isDissipativeLatticeNonlinearity_exampleNonlin exampleForcing
  exact ⟨by have hpi : (0 : ℝ) < 2 / Real.sqrt Real.pi := by positivity
            linarith,
    hA, huniq⟩

end MainTheorem

end Papers.arxiv_1404_0488
