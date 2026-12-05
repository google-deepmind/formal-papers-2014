module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Herzet, Angélique Drémeau, Charles
   Soussen, "Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay",
   arXiv:1401.7533, https://arxiv.org/abs/1401.7533. Original paper copyright (c) 2014–2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7533.ProjectedAtoms

/-!
# Parameter Monotonicity Laws and Fundamental One-Step Greedy Selection Criterion

Proves the simplification and monotonicity laws for the unified OMP/OLS parameters `α_g`, `μ_g`,
`γ_k`, and `horizonDecayFactor`, and establishes the fundamental one-step greedy support-selection
criterion in the noisy compressible observation model.

## Main declarations

- `Papers.arxiv_1401_7533.muG_eq_of_le_inv_succ`,
  `Papers.arxiv_1401_7533.alphaG_sub_muG_eq`,
  `Papers.arxiv_1401_7533.alphaG_sub_muG_pos`,
  `Papers.arxiv_1401_7533.muG_div_alphaG_sub_muG`,
  `Papers.arxiv_1401_7533.inv_alphaG_sub_muG_pred_eq_gammaK`,
  `Papers.arxiv_1401_7533.inv_alphaG_sub_muG_le_gammaK`: algebraic simplification and
  monotonicity bounds for `α_g`, `μ_g`, and `γ_k`.
- `Papers.arxiv_1401_7533.horizonDecayFactor_anti_of_lt_inv`,
  `Papers.arxiv_1401_7533.horizonDecayFactor_mono_of_ge_inv`: opposite monotonicity regimes of
  `horizonDecayFactor` for `μ < 1 / k` and `1 / k ≤ μ`.
- `Papers.arxiv_1401_7533.exists_support_inner_gt_outside_of_main_ineq`,
  `Papers.arxiv_1401_7533.oxxStep_mem_sdiff_of_main_ineq`: sufficient condition guaranteeing
  that `Oxx` selects an unselected support atom `j ∈ Qstar \ Q` at iteration `g + 1`.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `lemma:alphabetaa` / `eq:mudef_simpl` (lines 1730–1751) and `eq:34` (lines 2040–2076):
  `muG_eq_of_le_inv_succ`, `alphaG_sub_muG_eq`, `alphaG_sub_muG_pos`, `muG_div_alphaG_sub_muG`,
  `inv_alphaG_sub_muG_pred_eq_gammaK`, `inv_alphaG_sub_muG_le_gammaK`,
  `horizonDecayFactor_anti_of_lt_inv`, `horizonDecayFactor_mono_of_ge_inv`.
- `lem:mainlemma` / `eq:mainlemma0`–`eq:mainlemma` (lines 1756–1846):
  `exists_support_inner_gt_outside_of_main_ineq`, `oxxStep_mem_sdiff_of_main_ineq`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

/-! ### Section 1: Simplification and Monotonicity of `α_g`, `μ_g`, `γ_k`, and Decay Factors -/

section ParameterMonotonicity

/-- Simplification `μ_g = (μ / (1 - g * μ)) * α_g` whenever `0 ≤ μ ≤ 1 / (g + 1)`. -/
theorem muG_eq_of_le_inv_succ (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / ((g : ℝ) + 1)) :
    muG alg μ g = (μ / (1 - (g : ℝ) * μ)) * alphaG alg μ g := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hmul_le : ((g : ℝ) + 1) * μ ≤ 1 := (le_div_iff₀' hg1_pos).mp hμ
  rcases Nat.eq_zero_or_pos g with rfl | hg_pos
  · have hμ1 : μ ≤ 1 := by simpa using hμ
    simp [muG_zero alg hμ0 hμ1, alphaG_zero alg hμ0]
  · have hg_lt : (g : ℝ) * μ < 1 := by
      have hg_ge1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr hg_pos
      by_cases hμz : μ = 0
      · simp [hμz]
      · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
        nlinarith
    have h1g : 0 < 1 - (g : ℝ) * μ := by linarith
    have hratio : μ / (1 - (g : ℝ) * μ) ≤ 1 := (div_le_one h1g).mpr (by linarith)
    have ha_pos : 0 ≤ alphaG alg μ g := (alphaG_pos alg hμ0 hg_lt).le
    have ha_le : alphaG alg μ g ≤ 1 := alphaG_le_one alg hμ0 hg_lt
    rw [muG_def, min_eq_right]
    nlinarith

/-- Difference formula `α_g - μ_g = α_g * ((1 - (g + 1) * μ) / (1 - g * μ))` when
`0 ≤ μ ≤ 1 / (g + 1)`. -/
theorem alphaG_sub_muG_eq (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / ((g : ℝ) + 1)) :
    alphaG alg μ g - muG alg μ g =
      alphaG alg μ g * ((1 - ((g : ℝ) + 1) * μ) / (1 - (g : ℝ) * μ)) := by
  rw [muG_eq_of_le_inv_succ alg hμ0 hμ]
  have h1g : 1 - (g : ℝ) * μ ≠ 0 := by
    rcases Nat.eq_zero_or_pos g with rfl | hg_pos
    · simp
    · have hg1_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
      have hmul_le : ((g : ℝ) + 1) * μ ≤ 1 := (le_div_iff₀' hg1_pos).mp hμ
      have hg_ge1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr hg_pos
      by_cases hμz : μ = 0
      · simp [hμz]
      · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
        linarith
  have hsub : 1 - μ / (1 - (g : ℝ) * μ) =
      (1 - ((g : ℝ) + 1) * μ) / (1 - (g : ℝ) * μ) := by
    refine (eq_div_iff h1g).mpr ?_
    calc
      (1 - μ / (1 - (g : ℝ) * μ)) * (1 - (g : ℝ) * μ)
        = (1 - (g : ℝ) * μ) - (μ / (1 - (g : ℝ) * μ)) * (1 - (g : ℝ) * μ) := by ring
      _ = (1 - (g : ℝ) * μ) - μ := by rw [div_mul_cancel₀ _ h1g]
      _ = 1 - ((g : ℝ) + 1) * μ := by ring
  calc
    alphaG alg μ g - (μ / (1 - (g : ℝ) * μ)) * alphaG alg μ g
      = alphaG alg μ g * (1 - μ / (1 - (g : ℝ) * μ)) := by ring
    _ = alphaG alg μ g * ((1 - ((g : ℝ) + 1) * μ) / (1 - (g : ℝ) * μ)) := by rw [hsub]

/-- Strict positivity `0 < α_g - μ_g` when `0 ≤ μ < 1 / (g + 1)`. -/
theorem alphaG_sub_muG_pos (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1 / ((g : ℝ) + 1)) :
    0 < alphaG alg μ g - muG alg μ g := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hmul_lt : ((g : ℝ) + 1) * μ < 1 := (lt_div_iff₀' hg1_pos).mp hμ
  have hg_lt : (g : ℝ) * μ < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
  rw [alphaG_sub_muG_eq alg hμ0 hμ.le]
  have ha : 0 < alphaG alg μ g := alphaG_pos alg hμ0 hg_lt
  have hnum : 0 < 1 - ((g : ℝ) + 1) * μ := by linarith
  have hden : 0 < 1 - (g : ℝ) * μ := by linarith
  positivity

/-- Ratio identity `μ_g / (α_g - μ_g) = μ / (1 - (g + 1) * μ)` when `0 ≤ μ < 1 / (g + 1)`. -/
theorem muG_div_alphaG_sub_muG (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1 / ((g : ℝ) + 1)) :
    muG alg μ g / (alphaG alg μ g - muG alg μ g) = μ / (1 - ((g : ℝ) + 1) * μ) := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hmul_lt : ((g : ℝ) + 1) * μ < 1 := (lt_div_iff₀' hg1_pos).mp hμ
  have hg_lt : (g : ℝ) * μ < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have ha_ne : alphaG alg μ g ≠ 0 := (alphaG_pos alg hμ0 hg_lt).ne'
  have h1g_ne : 1 - (g : ℝ) * μ ≠ 0 := by linarith
  have h1g1_ne : 1 - ((g : ℝ) + 1) * μ ≠ 0 := by linarith
  rw [alphaG_sub_muG_eq alg hμ0 hμ.le, muG_eq_of_le_inv_succ alg hμ0 hμ.le,
    div_eq_iff (mul_ne_zero ha_ne (div_ne_zero h1g1_ne h1g_ne))]
  simp only [div_eq_mul_inv]
  calc
    (μ * (1 - (g : ℝ) * μ)⁻¹) * alphaG alg μ g
      = ((1 - ((g : ℝ) + 1) * μ) * (1 - ((g : ℝ) + 1) * μ)⁻¹) *
          ((μ * (1 - (g : ℝ) * μ)⁻¹) * alphaG alg μ g) := by
          rw [mul_inv_cancel₀ h1g1_ne, one_mul]
    _ = (μ * (1 - ((g : ℝ) + 1) * μ)⁻¹) *
          (alphaG alg μ g * ((1 - ((g : ℝ) + 1) * μ) * (1 - (g : ℝ) * μ)⁻¹)) := by ring

/-- Exact reciprocal identity `1 / (α_{k-1} - μ_{k-1}) = γ_k` for `1 ≤ k` and `0 ≤ μ < 1 / k`. -/
theorem inv_alphaG_sub_muG_pred_eq_gammaK (alg : OxxAlg) {μ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hμ0 : 0 ≤ μ) (hμ : μ < 1 / (k : ℝ)) :
    1 / (alphaG alg μ (k - 1) - muG alg μ (k - 1)) = gammaK alg μ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_mul : (k : ℝ) * μ < 1 := (lt_div_iff₀' hk_pos).mp hμ
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  have hμ_succ : μ < 1 / (((k - 1 : ℕ) : ℝ) + 1) := by rwa [hcast]
  have hdiff_pos : 0 < alphaG alg μ (k - 1) - muG alg μ (k - 1) :=
    alphaG_sub_muG_pos alg hμ0 hμ_succ
  rw [div_eq_iff hdiff_pos.ne', alphaG_sub_muG_eq alg hμ0 hμ_succ.le]
  symm
  have h1 : 0 < μ + 1 := by linarith
  have h2 : 0 < 1 - ((k : ℝ) - 1) * μ := by linarith
  have h3 : 0 < 1 - ((k : ℝ) - 2) * μ := by linarith
  have h4 : 0 < 1 - (k : ℝ) * μ := by linarith
  have hsub2 : (k : ℝ) - 1 - 1 = (k : ℝ) - 2 := by ring
  cases alg
  · rw [alphaG_omp, gammaK_def, hcast, hcast_sub, hsub2]
    simp only [div_eq_mul_inv, mul_inv]
    calc
      (1 - ((k : ℝ) - 2) * μ) * ((μ + 1)⁻¹ * (1 - (k : ℝ) * μ)⁻¹) *
          (((μ + 1) * (1 - ((k : ℝ) - 1) * μ) * (1 - ((k : ℝ) - 2) * μ)⁻¹) *
            ((1 - (k : ℝ) * μ) * (1 - ((k : ℝ) - 1) * μ)⁻¹))
        = ((μ + 1) * (μ + 1)⁻¹) *
            ((1 - ((k : ℝ) - 1) * μ) * (1 - ((k : ℝ) - 1) * μ)⁻¹) *
            ((1 - ((k : ℝ) - 2) * μ) * (1 - ((k : ℝ) - 2) * μ)⁻¹) *
            ((1 - (k : ℝ) * μ) * (1 - (k : ℝ) * μ)⁻¹) := by ring
      _ = 1 := by
          rw [mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ h2.ne', mul_inv_cancel₀ h3.ne',
            mul_inv_cancel₀ h4.ne']
          ring
  · rw [alphaG_ols, alphaG_omp, gammaK_def, hcast, hcast_sub, hsub2]
    have hsqrt_prod :
        Real.sqrt ((1 - ((k : ℝ) - 2) * μ) / (μ + 1)) *
            Real.sqrt (((μ + 1) * (1 - ((k : ℝ) - 1) * μ)) / (1 - ((k : ℝ) - 2) * μ)) =
          Real.sqrt (1 - ((k : ℝ) - 1) * μ) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      simp only [div_eq_mul_inv]
      calc
        ((1 - ((k : ℝ) - 2) * μ) * (μ + 1)⁻¹) *
            (((μ + 1) * (1 - ((k : ℝ) - 1) * μ)) * (1 - ((k : ℝ) - 2) * μ)⁻¹)
          = ((μ + 1) * (μ + 1)⁻¹) *
              ((1 - ((k : ℝ) - 2) * μ) * (1 - ((k : ℝ) - 2) * μ)⁻¹) *
              (1 - ((k : ℝ) - 1) * μ) := by ring
        _ = 1 - ((k : ℝ) - 1) * μ := by
            rw [mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ h3.ne', one_mul, one_mul]
    calc
      (Real.sqrt ((1 - ((k : ℝ) - 2) * μ) / (μ + 1)) *
          (Real.sqrt (1 - ((k : ℝ) - 1) * μ) / (1 - (k : ℝ) * μ))) *
          (Real.sqrt (((μ + 1) * (1 - ((k : ℝ) - 1) * μ)) / (1 - ((k : ℝ) - 2) * μ)) *
            ((1 - (k : ℝ) * μ) / (1 - ((k : ℝ) - 1) * μ)))
        = (Real.sqrt ((1 - ((k : ℝ) - 2) * μ) / (μ + 1)) *
            Real.sqrt (((μ + 1) * (1 - ((k : ℝ) - 1) * μ)) / (1 - ((k : ℝ) - 2) * μ))) *
            (Real.sqrt (1 - ((k : ℝ) - 1) * μ) / (1 - (k : ℝ) * μ)) *
            ((1 - (k : ℝ) * μ) / (1 - ((k : ℝ) - 1) * μ)) := by ring
      _ = Real.sqrt (1 - ((k : ℝ) - 1) * μ) *
            (Real.sqrt (1 - ((k : ℝ) - 1) * μ) / (1 - (k : ℝ) * μ)) *
            ((1 - (k : ℝ) * μ) / (1 - ((k : ℝ) - 1) * μ)) := by rw [hsqrt_prod]
      _ = ((Real.sqrt (1 - ((k : ℝ) - 1) * μ) * Real.sqrt (1 - ((k : ℝ) - 1) * μ)) *
            (1 - ((k : ℝ) - 1) * μ)⁻¹) *
            ((1 - (k : ℝ) * μ) * (1 - (k : ℝ) * μ)⁻¹) := by
            simp only [div_eq_mul_inv]
            ring
      _ = 1 := by
          rw [Real.mul_self_sqrt h2.le, mul_inv_cancel₀ h2.ne', mul_inv_cancel₀ h4.ne', one_mul]

/-- Upper bound `1 / (α_g - μ_g) ≤ γ_k` for all `g ≤ k - 1` when `1 ≤ k` and `0 ≤ μ < 1 / k`. -/
theorem inv_alphaG_sub_muG_le_gammaK (alg : OxxAlg) {μ : ℝ} {k g : ℕ} (hk : 1 ≤ k)
    (hg : g ≤ k - 1) (hμ0 : 0 ≤ μ) (hμ : μ < 1 / (k : ℝ)) :
    1 / (alphaG alg μ g - muG alg μ g) ≤ gammaK alg μ k := by
  rw [← inv_alphaG_sub_muG_pred_eq_gammaK alg hk hμ0 hμ]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_mul : (k : ℝ) * μ < 1 := (lt_div_iff₀' hk_pos).mp hμ
  have hcast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  have hgk : (g : ℝ) ≤ (k : ℝ) - 1 := by
    have hle : (g : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hg
    rwa [hcast_sub] at hle
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hμ_g : μ < 1 / ((g : ℝ) + 1) := by
    rw [lt_div_iff₀' (by positivity)]
    nlinarith
  have hμ_k1 : μ < 1 / (((k - 1 : ℕ) : ℝ) + 1) := by rwa [hcast]
  have hpos_k1 : 0 < alphaG alg μ (k - 1) - muG alg μ (k - 1) :=
    alphaG_sub_muG_pos alg hμ0 hμ_k1
  refine one_div_le_one_div_of_le hpos_k1 ?_
  rw [alphaG_sub_muG_eq alg hμ0 hμ_g.le, alphaG_sub_muG_eq alg hμ0 hμ_k1.le]
  have hd_g : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  have hd_k : 0 < 1 - (((k - 1 : ℕ) : ℝ) - 1) * μ := by rw [hcast_sub]; nlinarith
  have h1_g : 0 < 1 - (g : ℝ) * μ := by nlinarith
  have h1_k : 0 < 1 - ((k - 1 : ℕ) : ℝ) * μ := by rw [hcast_sub]; nlinarith
  have hnum_k : 0 < 1 - (((k - 1 : ℕ) : ℝ) + 1) * μ := by rw [hcast]; linarith
  have homp_ge : alphaG .omp μ (k - 1) ≤ alphaG .omp μ g := by
    rw [alphaG_omp, alphaG_omp, div_le_div_iff₀ hd_k hd_g, hcast_sub]
    refine sub_nonneg.mp ?_
    have hfac : ((μ + 1) * (1 - (g : ℝ) * μ)) * (1 - ((k : ℝ) - 1 - 1) * μ) -
        ((μ + 1) * (1 - ((k : ℝ) - 1) * μ)) * (1 - ((g : ℝ) - 1) * μ) =
        (μ + 1) * μ ^ 2 * ((k : ℝ) - 1 - (g : ℝ)) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg μ)) (by linarith)
  have ha_ge : alphaG alg μ (k - 1) ≤ alphaG alg μ g := by
    cases alg
    · exact homp_ge
    · rw [alphaG_ols, alphaG_ols]
      exact Real.sqrt_le_sqrt homp_ge
  have hfrac_ge : (1 - (((k - 1 : ℕ) : ℝ) + 1) * μ) / (1 - ((k - 1 : ℕ) : ℝ) * μ) ≤
      (1 - ((g : ℝ) + 1) * μ) / (1 - (g : ℝ) * μ) := by
    rw [div_le_div_iff₀ h1_k h1_g, hcast, hcast_sub]
    refine sub_nonneg.mp ?_
    have hfac : (1 - ((g : ℝ) + 1) * μ) * (1 - ((k : ℝ) - 1) * μ) -
        (1 - (k : ℝ) * μ) * (1 - (g : ℝ) * μ) =
        ((k : ℝ) - 1 - (g : ℝ)) * μ ^ 2 := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (sq_nonneg μ)
  exact mul_le_mul ha_ge hfrac_ge (div_nonneg hnum_k.le h1_k.le)
    (alphaG_pos alg hμ0 (by nlinarith)).le

/-- For `0 ≤ μ < 1 / k`, `horizonDecayFactor μ k i` is nonincreasing in `i ∈ [0, k]`. -/
theorem horizonDecayFactor_anti_of_lt_inv {μ : ℝ} {k i₁ i₂ : ℕ} (hμ0 : 0 ≤ μ)
    (hμ : μ < 1 / (k : ℝ)) (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ k) :
    horizonDecayFactor μ k i₂ ≤ horizonDecayFactor μ k i₁ := by
  by_cases hk0 : k = 0
  · subst hk0
    have hi20 : i₂ = 0 := Nat.eq_zero_of_le_zero hi₂
    have hi10 : i₁ = 0 := Nat.eq_zero_of_le_zero (h12.trans hi₂)
    subst hi20 hi10
    exact le_rfl
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hk_mul : (k : ℝ) * μ < 1 := (lt_div_iff₀' hk_pos).mp hμ
    have hi₂_le : (i₂ : ℝ) ≤ k := Nat.cast_le.mpr hi₂
    have hi₁_le : (i₁ : ℝ) ≤ i₂ := Nat.cast_le.mpr h12
    have hd₂ : 0 < 1 - (i₂ : ℝ) * μ := by nlinarith
    have hd₁ : 0 < 1 - (i₁ : ℝ) * μ := by nlinarith
    rw [horizonDecayFactor_def, horizonDecayFactor_def, div_le_div_iff₀ hd₂ hd₁]
    refine sub_nonneg.mp ?_
    have hfac : (2 * μ * ((k : ℝ) - (i₁ : ℝ))) * (1 - (i₂ : ℝ) * μ) -
        (2 * μ * ((k : ℝ) - (i₂ : ℝ))) * (1 - (i₁ : ℝ) * μ) =
        2 * μ * ((i₂ : ℝ) - (i₁ : ℝ)) * (1 - (k : ℝ) * μ) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hi₁_le))
      (sub_nonneg.mpr hk_mul.le)

/-- For `1 ≤ k`, `1 / k ≤ μ`, and `(i₂ : ℝ) * μ < 1`, `horizonDecayFactor μ k i` is nondecreasing
in `i`. -/
theorem horizonDecayFactor_mono_of_ge_inv {μ : ℝ} {k i₁ i₂ : ℕ} (hk : 1 ≤ k)
    (hμ : 1 / (k : ℝ) ≤ μ) (h12 : i₁ ≤ i₂) (hi₂ : (i₂ : ℝ) * μ < 1) :
    horizonDecayFactor μ k i₁ ≤ horizonDecayFactor μ k i₂ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hμ0 : 0 ≤ μ := (by positivity : (0 : ℝ) ≤ 1 / k).trans hμ
  have hk_mul : 1 ≤ (k : ℝ) * μ := (div_le_iff₀' hk_pos).mp hμ
  have hi₁_le : (i₁ : ℝ) ≤ i₂ := Nat.cast_le.mpr h12
  have hd₂ : 0 < 1 - (i₂ : ℝ) * μ := by linarith
  have hd₁ : 0 < 1 - (i₁ : ℝ) * μ := by nlinarith
  rw [horizonDecayFactor_def, horizonDecayFactor_def, div_le_div_iff₀ hd₁ hd₂]
  refine sub_nonneg.mp ?_
  have hfac : (2 * μ * ((k : ℝ) - (i₂ : ℝ))) * (1 - (i₁ : ℝ) * μ) -
      (2 * μ * ((k : ℝ) - (i₁ : ℝ))) * (1 - (i₂ : ℝ) * μ) =
      2 * μ * ((i₂ : ℝ) - (i₁ : ℝ)) * ((k : ℝ) * μ - 1) := by ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hi₁_le))
    (sub_nonneg.mpr hk_mul)

end ParameterMonotonicity

/-! ### Section 2: Fundamental One-Step Greedy Selection Criterion -/

section MainStepLemma

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Under `(Q.card : ℝ) * μ < 1` and
`(α_g + μ_g) * ‖x_{Qstar \ Q}‖_∞ - 2 * μ_g * ‖x_{Qstar \ Q}‖_1 > 2 * (ε + ‖x_{Qstarᶜ}‖_1)`,
there is an unselected support atom `j ∈ Qstar \ Q` whose projected residual correlation strictly
dominates that of every non-support atom `l ∉ Qstar`. -/
theorem exists_support_inner_gt_outside_of_main_ineq [DecidableEq n] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ} {w : EuclideanSpace ℝ m}
    {ε : ℝ} (hw : ‖w‖ ≤ ε) {Q Qstar : Finset n} (hQQ : Q ⊂ Qstar)
    (hg : (Q.card : ℝ) * A.mutualCoherence < 1)
    (hineq :
      (alphaG alg A.mutualCoherence Q.card + muG alg A.mutualCoherence Q.card) *
          linftyNormOn (Qstar \ Q) x -
        2 * muG alg A.mutualCoherence Q.card * l1NormOn (Qstar \ Q) x >
      2 * (ε + l1NormCompl Qstar x)) :
    ∃ j ∈ Qstar \ Q, ∀ l : n, l ∉ Qstar →
      |⟪oxxAtom alg A Q l, residual A Q (linearMeasurement A x w)⟫_ℝ| <
        |⟪oxxAtom alg A Q j, residual A Q (linearMeasurement A x w)⟫_ℝ| := by
  set μ := A.mutualCoherence
  set g := Q.card
  set αg := alphaG alg μ g
  set μg := muG alg μ g
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hμg_le1 : μg ≤ 1 := muG_le_one alg μ g
  have hSne : (Qstar \ Q).Nonempty := by
    obtain ⟨x₀, hx₀1, hx₀2⟩ := Finset.exists_of_ssubset hQQ
    exact ⟨x₀, Finset.mem_sdiff.mpr ⟨hx₀1, hx₀2⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := exists_mem_eq_linftyNormOn hSne x
  have hj_notQ : j ∉ Q := (Finset.mem_sdiff.mp hj_mem).2
  set sQ : EuclideanSpace ℝ m := ∑ i ∈ Qᶜ, x i • projectedAtom A Q i
  set wQ : EuclideanSpace ℝ m := orthProjCompl A Q w
  have hr_eq : residual A Q (linearMeasurement A x w) = sQ + wQ :=
    residual_linearMeasurement_eq A Q x w
  have hwQ_norm : ‖wQ‖ ≤ ε := by
    have hproj : ‖wQ‖ ≤ ‖w‖ := by
      simp only [wQ, orthProjCompl_def]
      exact Submodule.norm_starProjection_apply_le _ w
    exact hproj.trans hw
  have hnoise_bd : ∀ i : n, |⟪oxxAtom alg A Q i, wQ⟫_ℝ| ≤ ε := fun i ↦
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_oxxAtom_le_one alg hA Q i) (norm_nonneg wQ)).trans
        (by simpa using hwQ_norm)
  have hpart : Qᶜ = (Qstar \ Q) ∪ Qstarᶜ := by
    ext z
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hz : z ∈ Qstar
    · exact ⟨fun hQ ↦ Or.inl ⟨hz, hQ⟩, fun h ↦ h.elim And.right (fun hnot ↦ (hnot hz).elim)⟩
    · exact ⟨fun _ ↦ Or.inr hz, fun _ hQ ↦ hz (hQQ.1 hQ)⟩
  have hdisj : Disjoint (Qstar \ Q) Qstarᶜ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_compl.mp hz2) (Finset.mem_sdiff.mp hz1).1
  have hj_compl : j ∈ Qᶜ := Finset.mem_compl.mpr hj_notQ
  have hsum_erase_j : l1NormOn (Qᶜ.erase j) x =
      (l1NormOn (Qstar \ Q) x - |x j|) + l1NormCompl Qstar x := by
    rw [l1NormOn_erase hj_compl, hpart, l1NormOn_def, Finset.sum_union hdisj, ← l1NormOn_def,
      ← l1NormOn_def, ← l1NormCompl_eq_l1NormOn_compl]
    ring
  have hj_lower : (αg + μg) * |x j| - μg * l1NormOn (Qstar \ Q) x - μg * l1NormCompl Qstar x ≤
      |⟪oxxAtom alg A Q j, sQ⟫_ℝ| := by
    have hsplit : ⟪oxxAtom alg A Q j, sQ⟫_ℝ =
        x j * ⟪oxxAtom alg A Q j, projectedAtom A Q j⟫_ℝ +
          ∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ := by
      simp only [sQ, inner_sum, inner_smul_right]
      rw [← Finset.add_sum_erase _ _ hj_compl]
    have h1 : αg * |x j| ≤ |x j * ⟪oxxAtom alg A Q j, projectedAtom A Q j⟫_ℝ| := by
      rw [abs_mul, mul_comm |x j|]
      have hge := inner_oxxAtom_projectedAtom_ge_alphaG hA alg hg hj_notQ
      exact mul_le_mul_of_nonneg_right (hge.trans (le_abs_self _)) (abs_nonneg _)
    have h2 : |∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ| ≤
        μg * l1NormOn (Qᶜ.erase j) x := by
      calc
        |∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ|
          ≤ ∑ i ∈ Qᶜ.erase j, |x i| * |⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ i ∈ Qᶜ.erase j, |x i| * μg := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (abs_inner_oxxAtom_projectedAtom_le_muG hA alg hg (Finset.ne_of_mem_erase hi))
              (abs_nonneg _)
        _ = μg * l1NormOn (Qᶜ.erase j) x := by rw [l1NormOn_def, ← Finset.sum_mul, mul_comm]
    have hrev : |x j * ⟪oxxAtom alg A Q j, projectedAtom A Q j⟫_ℝ| -
          |∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ| ≤
        |⟪oxxAtom alg A Q j, sQ⟫_ℝ| := by
      rw [hsplit]
      have := abs_sub_abs_le_abs_sub
        (x j * ⟪oxxAtom alg A Q j, projectedAtom A Q j⟫_ℝ)
        (-(∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ))
      simpa [sub_neg_eq_add] using this
    rw [hsum_erase_j] at h2
    calc
      (αg + μg) * |x j| - μg * l1NormOn (Qstar \ Q) x - μg * l1NormCompl Qstar x
        = αg * |x j| - μg * ((l1NormOn (Qstar \ Q) x - |x j|) + l1NormCompl Qstar x) := by ring
      _ ≤ |x j * ⟪oxxAtom alg A Q j, projectedAtom A Q j⟫_ℝ| -
            |∑ i ∈ Qᶜ.erase j, x i * ⟪oxxAtom alg A Q j, projectedAtom A Q i⟫_ℝ| :=
          sub_le_sub h1 h2
      _ ≤ |⟪oxxAtom alg A Q j, sQ⟫_ℝ| := hrev
  refine ⟨j, hj_mem, fun l hl_notQstar ↦ ?_⟩
  have hl_notQ : l ∉ Q := fun hlQ ↦ hl_notQstar (hQQ.1 hlQ)
  have hl_compl : l ∈ Qᶜ := Finset.mem_compl.mpr hl_notQ
  have hl_compl_star : l ∈ Qstarᶜ := Finset.mem_compl.mpr hl_notQstar
  have hsum_erase_l : l1NormOn (Qᶜ.erase l) x =
      l1NormOn (Qstar \ Q) x + (l1NormCompl Qstar x - |x l|) := by
    rw [l1NormOn_erase hl_compl, hpart, l1NormOn_def, Finset.sum_union hdisj, ← l1NormOn_def,
      ← l1NormOn_def, ← l1NormCompl_eq_l1NormOn_compl]
    ring
  have hl_upper : |⟪oxxAtom alg A Q l, sQ⟫_ℝ| ≤
      (1 - μg) * |x l| + μg * l1NormOn (Qstar \ Q) x + μg * l1NormCompl Qstar x := by
    have hsplit : ⟪oxxAtom alg A Q l, sQ⟫_ℝ =
        x l * ⟪oxxAtom alg A Q l, projectedAtom A Q l⟫_ℝ +
          ∑ i ∈ Qᶜ.erase l, x i * ⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ := by
      simp only [sQ, inner_sum, inner_smul_right]
      rw [← Finset.add_sum_erase _ _ hl_compl]
    have hself : |x l * ⟪oxxAtom alg A Q l, projectedAtom A Q l⟫_ℝ| ≤ |x l| := by
      rw [abs_mul]
      have hle1 : |⟪oxxAtom alg A Q l, projectedAtom A Q l⟫_ℝ| ≤ 1 :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul (norm_oxxAtom_le_one alg hA Q l) (norm_projectedAtom_le_one hA Q l)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)).trans_eq (mul_one _)
    have hoff : |∑ i ∈ Qᶜ.erase l, x i * ⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ| ≤
        μg * l1NormOn (Qᶜ.erase l) x := by
      calc
        |∑ i ∈ Qᶜ.erase l, x i * ⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ|
           ≤ ∑ i ∈ Qᶜ.erase l, |x i| * |⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ i ∈ Qᶜ.erase l, |x i| * μg := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (abs_inner_oxxAtom_projectedAtom_le_muG hA alg hg (Finset.ne_of_mem_erase hi))
              (abs_nonneg _)
        _ = μg * l1NormOn (Qᶜ.erase l) x := by rw [l1NormOn_def, ← Finset.sum_mul, mul_comm]
    have htri : |⟪oxxAtom alg A Q l, sQ⟫_ℝ| ≤
        |x l * ⟪oxxAtom alg A Q l, projectedAtom A Q l⟫_ℝ| +
          |∑ i ∈ Qᶜ.erase l, x i * ⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ| := by
      rw [hsplit]
      exact abs_add_le _ _
    rw [hsum_erase_l] at hoff
    calc
      |⟪oxxAtom alg A Q l, sQ⟫_ℝ|
        ≤ |x l * ⟪oxxAtom alg A Q l, projectedAtom A Q l⟫_ℝ| +
            |∑ i ∈ Qᶜ.erase l, x i * ⟪oxxAtom alg A Q l, projectedAtom A Q i⟫_ℝ| := htri
      _ ≤ |x l| + μg * (l1NormOn (Qstar \ Q) x + (l1NormCompl Qstar x - |x l|)) :=
          add_le_add hself hoff
      _ = (1 - μg) * |x l| + μg * l1NormOn (Qstar \ Q) x + μg * l1NormCompl Qstar x := by ring
  have hxl_le_tail : |x l| ≤ l1NormCompl Qstar x := by
    rw [l1NormCompl_eq_l1NormOn_compl, l1NormOn_def]
    exact Finset.single_le_sum (f := fun i ↦ |x i|) (fun i _ ↦ abs_nonneg (x i)) hl_compl_star
  have htail_bd : (1 - μg) * |x l| + 2 * μg * l1NormCompl Qstar x ≤ 2 * l1NormCompl Qstar x := by
    calc
      (1 - μg) * |x l| + 2 * μg * l1NormCompl Qstar x
        ≤ (1 - μg) * l1NormCompl Qstar x + 2 * μg * l1NormCompl Qstar x :=
          add_le_add (mul_le_mul_of_nonneg_left hxl_le_tail (sub_nonneg.mpr hμg_le1)) le_rfl
      _ = (1 + μg) * l1NormCompl Qstar x := by ring
      _ ≤ (1 + 1) * l1NormCompl Qstar x :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hμg_le1) (l1NormCompl_nonneg Qstar x)
      _ = 2 * l1NormCompl Qstar x := by ring
  have hsQ_gap : 2 * ε < |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - |⟪oxxAtom alg A Q l, sQ⟫_ℝ| := by
    have hineq' : 2 * ε + 2 * l1NormCompl Qstar x <
        (αg + μg) * |x j| - 2 * μg * l1NormOn (Qstar \ Q) x := by
      have h0 : 2 * (ε + l1NormCompl Qstar x) = 2 * ε + 2 * l1NormCompl Qstar x := by ring
      rw [← h0, hj_max]
      exact hineq
    calc
      2 * ε
        = (2 * ε + 2 * l1NormCompl Qstar x) - 2 * l1NormCompl Qstar x := by ring
      _ < ((αg + μg) * |x j| - 2 * μg * l1NormOn (Qstar \ Q) x) -
            ((1 - μg) * |x l| + 2 * μg * l1NormCompl Qstar x) := by
          simpa only [sub_eq_add_neg] using add_lt_add_of_lt_of_le hineq' (neg_le_neg htail_bd)
      _ = ((αg + μg) * |x j| - μg * l1NormOn (Qstar \ Q) x - μg * l1NormCompl Qstar x) -
            ((1 - μg) * |x l| + μg * l1NormOn (Qstar \ Q) x + μg * l1NormCompl Qstar x) := by
          ring
      _ ≤ |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - |⟪oxxAtom alg A Q l, sQ⟫_ℝ| :=
          sub_le_sub hj_lower hl_upper
  have hr_j : |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - ε ≤
      |⟪oxxAtom alg A Q j, residual A Q (linearMeasurement A x w)⟫_ℝ| := by
    rw [hr_eq, inner_add_right]
    have hrev := abs_sub_abs_le_abs_sub
      (⟪oxxAtom alg A Q j, sQ⟫_ℝ) (-(⟪oxxAtom alg A Q j, wQ⟫_ℝ))
    simp only [sub_neg_eq_add, abs_neg] at hrev
    exact (sub_le_sub_left (hnoise_bd j) _).trans hrev
  have hr_l : |⟪oxxAtom alg A Q l, residual A Q (linearMeasurement A x w)⟫_ℝ| ≤
      |⟪oxxAtom alg A Q l, sQ⟫_ℝ| + ε := by
    rw [hr_eq, inner_add_right]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hnoise_bd l))
  have hmid : |⟪oxxAtom alg A Q l, sQ⟫_ℝ| + ε < |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - ε := by
    calc
      |⟪oxxAtom alg A Q l, sQ⟫_ℝ| + ε
        = |⟪oxxAtom alg A Q j, sQ⟫_ℝ| -
            (|⟪oxxAtom alg A Q j, sQ⟫_ℝ| - |⟪oxxAtom alg A Q l, sQ⟫_ℝ|) + ε := by ring
      _ < |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - 2 * ε + ε :=
          add_lt_add_of_lt_of_le (sub_lt_sub_left hsQ_gap _) le_rfl
      _ = |⟪oxxAtom alg A Q j, sQ⟫_ℝ| - ε := by ring
  exact hr_l.trans_lt (hmid.trans_le hr_j)

/-- Fundamental one-step greedy selection lemma: under `(Q.card : ℝ) * μ < 1` and
`(α_g + μ_g) * ‖x_{Qstar \ Q}‖_∞ - 2 * μ_g * ‖x_{Qstar \ Q}‖_1 > 2 * (ε + ‖x_{Qstarᶜ}‖_1)`,
every valid `Oxx` step from `Q` selects an unselected support atom in `Qstar \ Q`. -/
theorem oxxStep_mem_sdiff_of_main_ineq [DecidableEq n] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) (alg : OxxAlg) {x : n → ℝ} {w : EuclideanSpace ℝ m}
    {ε : ℝ} (hw : ‖w‖ ≤ ε) {Q Qstar : Finset n} (hQQ : Q ⊂ Qstar)
    (hg : (Q.card : ℝ) * A.mutualCoherence < 1)
    (hineq :
      (alphaG alg A.mutualCoherence Q.card + muG alg A.mutualCoherence Q.card) *
          linftyNormOn (Qstar \ Q) x -
        2 * muG alg A.mutualCoherence Q.card * l1NormOn (Qstar \ Q) x >
      2 * (ε + l1NormCompl Qstar x))
    {i₀ : n} (hstep : IsOxxStep alg A (linearMeasurement A x w) Q i₀) :
    i₀ ∈ Qstar \ Q := by
  obtain ⟨j, hj_mem, hj_gt⟩ :=
    exists_support_inner_gt_outside_of_main_ineq hA alg hw hQQ hg hineq
  obtain ⟨hi₀_notQ, hi₀_max⟩ := (isOxxStep_iff_oxxAtom alg A _ Q i₀).mp hstep
  refine Finset.mem_sdiff.mpr ⟨?_, hi₀_notQ⟩
  by_contra hi₀_notQstar
  exact ((hj_gt i₀ hi₀_notQstar).trans_le (hi₀_max j (Finset.mem_sdiff.mp hj_mem).2)).false

end MainStepLemma

end Papers.arxiv_1401_7533
