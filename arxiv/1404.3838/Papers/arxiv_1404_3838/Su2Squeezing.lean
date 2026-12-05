module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs

/-!
# Higher-Order `su(2)` Quadrature Squeezing (`arXiv:1404.3838v1`, Section 4)

Formalization of Section 4, Part 2 (`Text.TEX:483-602`, Eqs. 27–31 and compiled Eq. 58
[intended Eqs. 32a–d]) and the mode-`b` number moments (`Text.TEX:624-635`, compiled Eq. 60
[intended Eqs. 34a–b]) for generalized `su(2)` coherent states `|z⟩ᵣ`:
* Commutation relation `[X₁, X₂] = -i K₃`, Robertson–Schrödinger uncertainty relation
  `⟨(ΔX₁)²⟩ ⟨(ΔX₂)²⟩ ≥ |⟨K₃⟩|² / 4`, and variance formulas `⟨(ΔX₁)²⟩, ⟨(ΔX₂)²⟩` (Eqs. 27–31).
* Exact generalized hypergeometric expectations `⟨K₊⟩ᵣ`, `⟨K₊²⟩ᵣ`, `⟨K₊ K₋⟩ᵣ`, `⟨K₃⟩ᵣ`
  (compiled Eq. 58 [intended Eqs. 32a–d]), along with `⟨N_b⟩ᵣ` and `⟨N_b²⟩ᵣ`
  (compiled Eq. 60 [intended Eqs. 34a–b]).
* Higher-order `su(2)` squeezing `S₁ < 0` for `n = 1`, `1 ≤ r`, and positive real `z = (x₀ : ℂ)`
  away from the node `pochhammerRatio 1 r 1 * x₀ = 1`.
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson Finset Polynomial

noncomputable section

public section

private theorem csqrt_eq_ofReal_sqrt (m : ℕ) :
    csqrt m = ((Real.sqrt m : ℝ) : ℂ) := rfl

/-! ### 1. `su(2)` Quadrature Operators, Uncertainty & Variance Identities -/

/-- Commutation relation `[X₁, X₂] = -i K₃` for the `su(2)` quadrature operators (Eq. 27). -/
theorem su2QuadX1_comm_su2QuadX2 (n : ℕ) :
    su2QuadX1 n ∘ₗ su2QuadX2 n - su2QuadX2 n ∘ₗ su2QuadX1 n = (-Complex.I) • genThird n := by
  have hcomm := comm_schwingerPlus_schwingerMinus n
  ext u j
  have hcomm_uj := congrArg (fun v : LandauSubspace n ↦ v j) (LinearMap.congr_fun hcomm u)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, su2QuadX1_def, su2QuadX2_def,
    genPlus_def, genMinus_def, genThird_def, map_add, map_sub, map_smul] at hcomm_uj ⊢
  trans (1 / (2 * Complex.I)) * ((schwingerPlus n (schwingerMinus n u)) j -
      (schwingerMinus n (schwingerPlus n u)) j)
  · ring
  · rw [hcomm_uj]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring

private theorem inner_genPlus_left_local (n : ℕ) (u v : LandauSubspace n) :
    ⟪genPlus n u, v⟫_ℂ = ⟪u, genMinus n v⟫_ℂ :=
  inner_schwingerPlus_left n u v

private theorem inner_genMinus_left_local (n : ℕ) (u v : LandauSubspace n) :
    ⟪genMinus n u, v⟫_ℂ = ⟪u, genPlus n v⟫_ℂ := by
  rw [← inner_conj_symm (genMinus n u) v, ← inner_genPlus_left_local n v u, inner_conj_symm]

private theorem inner_su2QuadX1_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪su2QuadX1 n u, v⟫_ℂ = ⟪u, su2QuadX1 n v⟫_ℂ := by
  simp only [su2QuadX1_def, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, inner_genPlus_left_local,
    inner_genMinus_left_local, map_div₀, map_one, map_ofNat]
  ring

private theorem inner_su2QuadX2_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪su2QuadX2 n u, v⟫_ℂ = ⟪u, su2QuadX2 n v⟫_ℂ := by
  simp only [su2QuadX2_def, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, inner_genPlus_left_local,
    inner_genMinus_left_local, map_div₀, map_mul, map_one, map_ofNat, Complex.conj_I]
  ring

private theorem expectOp_self_real (n : ℕ) (T : LandauSubspace n →ₗ[ℂ] LandauSubspace n)
    (hT : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) (ψ : LandauSubspace n) :
    ((expectOp n T ψ).re : ℂ) = expectOp n T ψ := by
  have hconj : (starRingEnd ℂ) (expectOp n T ψ) = expectOp n T ψ := by
    rw [expectOp_def, inner_conj_symm, hT]
  exact Complex.conj_eq_iff_re.mp hconj

private theorem norm_sub_expect_sq (n : ℕ) (T : LandauSubspace n →ₗ[ℂ] LandauSubspace n)
    (hT : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    ‖T ψ - ((expectOp n T ψ).re : ℂ) • ψ‖ ^ 2 =
      (expectOp n (T ∘ₗ T) ψ).re - (expectOp n T ψ).re ^ 2 := by
  have hinner1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hμ := expectOp_self_real n T hT ψ
  set μ : ℝ := (expectOp n T ψ).re
  have h1 : ⟪T ψ - (μ : ℂ) • ψ, T ψ - (μ : ℂ) • ψ⟫_ℂ = expectOp n (T ∘ₗ T) ψ - (μ : ℂ) ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hinner1, mul_one, hT ψ (T ψ), hT ψ ψ]
    simp only [expectOp_def, LinearMap.comp_apply] at hμ ⊢
    rw [← hμ]; ring
  have hre := congrArg Complex.re h1
  have hnorm : (⟪T ψ - (μ : ℂ) • ψ, T ψ - (μ : ℂ) • ψ⟫_ℂ).re = ‖T ψ - (μ : ℂ) • ψ‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T ψ - (μ : ℂ) • ψ)
  rw [hnorm] at hre
  simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simpa [μ] using hre

/-- Robertson–Schrödinger uncertainty relation `⟨(ΔX₁)²⟩ ⟨(ΔX₂)²⟩ ≥ |⟨K₃⟩|² / 4` (Eq. 28). -/
theorem su2_uncertainty_relation (n : ℕ) {ψ : LandauSubspace n} (hψ : ‖ψ‖ = 1) :
    su2VarX1 n ψ * su2VarX2 n ψ ≥ |(expectOp n (genThird n) ψ).re| ^ 2 / 4 := by
  have hinner1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hμ1 := expectOp_self_real n (su2QuadX1 n) (inner_su2QuadX1_left n) ψ
  have hμ2 := expectOp_self_real n (su2QuadX2 n) (inner_su2QuadX2_left n) ψ
  set μ1 : ℝ := (expectOp n (su2QuadX1 n) ψ).re
  set μ2 : ℝ := (expectOp n (su2QuadX2 n) ψ).re
  let u1 : LandauSubspace n := su2QuadX1 n ψ - (μ1 : ℂ) • ψ
  let u2 : LandauSubspace n := su2QuadX2 n ψ - (μ2 : ℂ) • ψ
  have hcomm_inner : ⟪u1, u2⟫_ℂ - ⟪u2, u1⟫_ℂ = (-Complex.I) * expectOp n (genThird n) ψ := by
    have h12 : ⟪u1, u2⟫_ℂ = ⟪su2QuadX1 n ψ, su2QuadX2 n ψ⟫_ℂ - (μ1 : ℂ) * (μ2 : ℂ) := by
      simp only [u1, u2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hinner1, mul_one]
      rw [inner_su2QuadX1_left n ψ (su2QuadX2 n ψ), inner_su2QuadX1_left n ψ ψ]
      simp only [expectOp_def] at hμ1 hμ2
      rw [← hμ1, ← hμ2, ← inner_su2QuadX1_left]; ring
    have h21 : ⟪u2, u1⟫_ℂ = ⟪su2QuadX2 n ψ, su2QuadX1 n ψ⟫_ℂ - (μ1 : ℂ) * (μ2 : ℂ) := by
      simp only [u1, u2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hinner1, mul_one]
      rw [inner_su2QuadX2_left n ψ (su2QuadX1 n ψ), inner_su2QuadX2_left n ψ ψ]
      simp only [expectOp_def] at hμ1 hμ2
      rw [← hμ1, ← hμ2, ← inner_su2QuadX2_left]; ring
    rw [h12, h21, sub_sub_sub_cancel_right, inner_su2QuadX1_left, inner_su2QuadX2_left,
      ← inner_sub_right, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.sub_apply,
      su2QuadX1_comm_su2QuadX2, LinearMap.smul_apply, inner_smul_right, expectOp_def]
  have him : 2 * (⟪u1, u2⟫_ℂ).im = -(expectOp n (genThird n) ψ).re := by
    have him' := congrArg Complex.im hcomm_inner
    rw [(inner_conj_symm u2 u1).symm] at him'
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, neg_mul, Complex.neg_im,
      Complex.I_mul_im] at him'; linarith
  have habs_k3 : |(expectOp n (genThird n) ψ).re| ≤ 2 * ‖u1‖ * ‖u2‖ := by
    rw [← abs_neg, ← him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_im_le_norm ⟪u1, u2⟫_ℂ, norm_inner_le_norm (𝕜 := ℂ) u1 u2]
  have hsq : |(expectOp n (genThird n) ψ).re| ^ 2 ≤ 4 * su2VarX1 n ψ * su2VarX2 n ψ := by
    rw [su2VarX1_def, su2VarX2_def,
      ← norm_sub_expect_sq n (su2QuadX1 n) (inner_su2QuadX1_left n) hψ,
      ← norm_sub_expect_sq n (su2QuadX2 n) (inner_su2QuadX2_left n) hψ]
    calc
      _ ≤ (2 * ‖u1‖ * ‖u2‖) ^ 2 := by gcongr
      _ = 4 * ‖u1‖ ^ 2 * ‖u2‖ ^ 2 := by ring
  linarith

private theorem genMinus_comp_genPlus (n : ℕ) :
    genMinus n ∘ₗ genPlus n = genPlus n ∘ₗ genMinus n - (2 : ℂ) • genThird n := by
  have h := comm_schwingerPlus_schwingerMinus n
  rw [genMinus_def, genPlus_def, genThird_def]
  ext u j
  have huj := congrArg (fun v : LandauSubspace n ↦ v j) (LinearMap.congr_fun h u)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] at huj ⊢
  linear_combination -huj

/-- Variance identity for `su2VarX1` in terms of `su(2)` generator expectations (Eq. 31). -/
theorem su2VarX1_eq (n : ℕ) (ψ : LandauSubspace n) :
    su2VarX1 n ψ =
      ((2 * expectOp n (genPlus n ∘ₗ genMinus n) ψ - 2 * expectOp n (genThird n) ψ +
          expectOp n (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n) ψ -
          (expectOp n (genMinus n + genPlus n) ψ) ^ 2) / 4).re := by
  have hsq_op :
      su2QuadX1 n ∘ₗ su2QuadX1 n =
        ((1 / 4 : ℂ)) • ((2 : ℂ) • (genPlus n ∘ₗ genMinus n) - (2 : ℂ) • genThird n +
          (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n)) := by
    ext u j
    have hc := congrArg (fun v : LandauSubspace n ↦ v j)
      (LinearMap.congr_fun (genMinus_comp_genPlus n) u)
    simp only [su2QuadX1_def, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
      map_add, map_smul] at hc ⊢
    linear_combination (1 / 4 : ℂ) * hc
  have hreal2 := expectOp_self_real n (su2QuadX1 n ∘ₗ su2QuadX1 n)
    (fun u v ↦ by simp only [LinearMap.comp_apply]; rw [inner_su2QuadX1_left,
      inner_su2QuadX1_left]) ψ
  have hre :
      ((expectOp n (su2QuadX1 n ∘ₗ su2QuadX1 n) ψ).re : ℂ) -
        ((expectOp n (su2QuadX1 n) ψ).re : ℂ) ^ 2 =
        (2 * expectOp n (genPlus n ∘ₗ genMinus n) ψ - 2 * expectOp n (genThird n) ψ +
          expectOp n (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n) ψ -
          (expectOp n (genMinus n + genPlus n) ψ) ^ 2) / 4 := by
    rw [hreal2, expectOp_self_real n (su2QuadX1 n) (inner_su2QuadX1_left n) ψ, hsq_op]
    simp only [expectOp_def, su2QuadX1_def, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, inner_smul_right, inner_add_right, inner_sub_right]; ring
  have hre' := congrArg Complex.re hre
  simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre'
  rw [su2VarX1_def]
  exact hre'

/-- Variance identity for `su2VarX2` in terms of `su(2)` generator expectations (Eq. 31). -/
theorem su2VarX2_eq (n : ℕ) (ψ : LandauSubspace n) :
    su2VarX2 n ψ =
      ((2 * expectOp n (genPlus n ∘ₗ genMinus n) ψ - 2 * expectOp n (genThird n) ψ -
          expectOp n (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n) ψ +
          (expectOp n (genMinus n - genPlus n) ψ) ^ 2) / 4).re := by
  have hsq_op :
      su2QuadX2 n ∘ₗ su2QuadX2 n =
        ((1 / 4 : ℂ)) • ((2 : ℂ) • (genPlus n ∘ₗ genMinus n) - (2 : ℂ) • genThird n -
          (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n)) := by
    ext u j
    have hc := congrArg (fun v : LandauSubspace n ↦ v j)
      (LinearMap.congr_fun (genMinus_comp_genPlus n) u)
    simp only [su2QuadX2_def, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
      map_sub, map_smul] at hc ⊢
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq, hc]; ring
  have hreal2 := expectOp_self_real n (su2QuadX2 n ∘ₗ su2QuadX2 n)
    (fun u v ↦ by simp only [LinearMap.comp_apply]; rw [inner_su2QuadX2_left,
      inner_su2QuadX2_left]) ψ
  have hre :
      ((expectOp n (su2QuadX2 n ∘ₗ su2QuadX2 n) ψ).re : ℂ) -
        ((expectOp n (su2QuadX2 n) ψ).re : ℂ) ^ 2 =
        (2 * expectOp n (genPlus n ∘ₗ genMinus n) ψ - 2 * expectOp n (genThird n) ψ -
          expectOp n (genPlus n ∘ₗ genPlus n + genMinus n ∘ₗ genMinus n) ψ +
          (expectOp n (genMinus n - genPlus n) ψ) ^ 2) / 4 := by
    rw [hreal2, expectOp_self_real n (su2QuadX2 n) (inner_su2QuadX2_left n) ψ, hsq_op]
    simp only [expectOp_def, su2QuadX2_def, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, inner_smul_right, inner_sub_right, inner_add_right]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hre' := congrArg Complex.re hre
  simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre'
  rw [su2VarX2_def]
  exact hre'

/-! ### 2. Hypergeometric Expectations for `su(2)` Generators and Mode-`b` Number Moments -/

/-- Lower parameter tuple `[n, n+1, n+1, ..., n+r-2, n+r-2, n+r-1]` of length `2(r - 1)`. -/
def lowerParamsKPlus (n r : ℕ) : Fin (2 * (r - 1)) → ℝ :=
  fun i ↦ ((n + (i.1 + 1) / 2 : ℕ) : ℝ)

@[simp]
theorem lowerParamsKPlus_apply (n r : ℕ) (i : Fin (2 * (r - 1))) :
    lowerParamsKPlus n r i = ((n + (i.1 + 1) / 2 : ℕ) : ℝ) := by rfl

private theorem real_gamma_add_nat_eq_mul_ascPochhammer {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = Real.Gamma x * (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]; ring

private theorem pochhammerRatio_eq_inv_prod {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    pochhammerRatio n r k =
      (∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ))⁻¹ := by
  simp only [pochhammerRatio_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hm_pos : (0 : ℝ) < ((n + l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n + k + l - 1 : ℕ) : ℝ) = ((n + l - 1 : ℕ) : ℝ) + (k : ℝ) := by
    rw [show n + k + l - 1 = (n + l - 1) + k by omega, Nat.cast_add]
  rw [hcast, real_gamma_add_nat_eq_mul_ascPochhammer hm_pos k,
    div_mul_cancel_left₀ (Real.Gamma_pos_of_pos hm_pos).ne']

private theorem pochhammerRatio_pos {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) : 0 < pochhammerRatio n r k := by
  rw [pochhammerRatio_eq_inv_prod hn]
  refine inv_pos.mpr (Finset.prod_pos fun l hl ↦ ?_)
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  exact ascPochhammer_pos k _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < n + l)))

private theorem prod_fin_two_mul (f : ℕ → ℝ) (m : ℕ) :
    (∏ j : Fin (2 * m), f j.1) = ∏ l ∈ Finset.Icc 1 m, f (2 * l - 2) * f (2 * l - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ f k),
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ← Fin.prod_univ_eq_prod_range (fun k ↦ f k), ih,
      Finset.prod_Icc_succ_top (by omega)]
    simp [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

private theorem prod_lowerParamsM_ascPochhammer (n r k : ℕ) :
    (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsM n r j)) =
      (∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ)) ^ 2 := by
  simp_rw [lowerParamsM_def]
  rw [prod_fin_two_mul (fun i ↦ (ascPochhammer ℝ k).eval ((n + i / 2 : ℕ) : ℝ)) (r - 1),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [show (2 * l - 2) / 2 = l - 1 by omega, show (2 * l - 1) / 2 = l - 1 by omega,
    show n + (l - 1) = n + l - 1 by omega, sq]

private theorem prod_lowerParamsKPlus_ascPochhammer (n r k : ℕ) :
    (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsKPlus n r j)) =
      ∏ l ∈ Finset.Icc 1 (r - 1),
        (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ) *
          (ascPochhammer ℝ k).eval ((n + l : ℕ) : ℝ) := by
  simp_rw [lowerParamsKPlus_apply]
  rw [prod_fin_two_mul (fun i ↦ (ascPochhammer ℝ k).eval ((n + (i + 1) / 2 : ℕ) : ℝ)) (r - 1)]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [show (2 * l - 2 + 1) / 2 = l - 1 by omega, show (2 * l - 1 + 1) / 2 = l by omega,
    show n + (l - 1) = n + l - 1 by omega]

private theorem gamma_div_gamma_add_eq_inv_prod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ) =
      (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ))⁻¹ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction s with
  | zero => simp [div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).ne']
  | succ s ih =>
    rw [show s + 1 + 1 - 1 = s + 1 by omega, Finset.prod_Icc_succ_top (by omega), mul_inv,
      ← show (∏ l ∈ Finset.Icc 1 (s + 1 - 1), ((n + l - 1 : ℕ) : ℝ))⁻¹ =
        (∏ l ∈ Finset.Icc 1 s, ((n + l - 1 : ℕ) : ℝ))⁻¹ by rfl, ← ih]
    have hcast1 : ((n + (s + 1 + 1) - 1 : ℕ) : ℝ) = ((n + s : ℕ) : ℝ) + 1 := by
      rw [show n + (s + 1 + 1) - 1 = (n + s) + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hcast2 : ((n + (s + 1) - 1 : ℕ) : ℝ) = ((n + s : ℕ) : ℝ) := by
      rw [show n + (s + 1) - 1 = n + s by omega]
    have hne : ((n + s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast1, hcast2, Real.Gamma_add_one hne]
    field_simp [hne, (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n + s))).ne']

private theorem gamma_succ_div_gamma_add_eq_inv_prod {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ) =
      (n : ℝ) * (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ))⁻¹ := by
  rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one (Nat.cast_ne_zero.mpr (by omega)),
    mul_div_assoc, gamma_div_gamma_add_eq_inv_prod hn hr]

private theorem ascPochhammer_eval_neg_natCast {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ)) * (((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ n := Nat.le_of_succ_le hk
    have hfac : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * (((n - (k + 1)).factorial : ℝ)) := by
      conv_lhs => rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ,
        show n - (k + 1) + 1 = n - k by omega, Nat.cast_mul]
    rw [ascPochhammer_succ_eval, show -(n : ℝ) + (k : ℝ) = -((n - k : ℕ) : ℝ) by
      rw [Nat.cast_sub hle]; ring, pow_succ]
    calc
      ((-1 : ℝ) ^ k * -1) * ((ascPochhammer ℝ k).eval (-(n : ℝ)) * -((n - k : ℕ) : ℝ)) *
          (((n - (k + 1)).factorial : ℝ))
        = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ)) *
            (((n - k : ℕ) : ℝ) * (((n - (k + 1)).factorial : ℝ))) := by ring
      _ = _ := by rw [← hfac, ih hle]

private theorem binom_eq_ascPochhammer {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ) =
      ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-(n : ℝ))) / (k.factorial : ℝ) := by
  rw [Nat.cast_mul, ← ascPochhammer_eval_neg_natCast hk]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private theorem sq_genCoherentCoeff_mul_pow {n r k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : ℝ) :
    (genCoherentCoeff n r k) ^ 2 * x ^ k =
      Hypergeometric.generalizedCoeff ![- (n : ℝ)] (lowerParamsM n r) (-x) k := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, genCoherentCoeff_def, mul_pow, pochhammerRatio_eq_inv_prod hn,
    prod_lowerParamsM_ascPochhammer, inv_pow, neg_pow x k]
  rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    binom_eq_ascPochhammer hk]; ring

private theorem normConstM_pos {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < normConstM n r x := by
  rw [normConstM_def, Finset.sum_range_succ']
  have h0 : (genCoherentCoeff n r 0) ^ 2 * x ^ 0 = 1 := by
    have hp0 : pochhammerRatio n r 0 = 1 := by
      rw [pochhammerRatio_def]
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [Nat.add_zero]
      exact div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
    simp only [genCoherentCoeff_def, hp0, Nat.sub_zero, Nat.factorial_zero, mul_one, one_mul,
      pow_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Real.sqrt_one, one_pow]
  rw [h0]
  linarith [Finset.sum_nonneg (s := Finset.range n)
    fun k _ ↦ mul_nonneg (sq_nonneg (genCoherentCoeff n r (k + 1))) (pow_nonneg hx (k + 1))]

private theorem normConstM_rpow_neg_half_sq {n r : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    (((normConstM n r x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((normConstM n r x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      ((normConstM n r x : ℝ)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (normConstM_pos hn r hx),
    show (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]

private theorem ascPochhammer_eval_shift_one (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
  induction k with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval,
      show x + ((s + 1 : ℕ) : ℝ) = (x + 1) + (s : ℝ) by push_cast; ring]; ring

private theorem prod_lowerParamsM_ne_zero {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsM n r j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (ascPochhammer_pos k _ (by
    rw [lowerParamsM_def]; exact Nat.cast_pos.mpr (by omega)))

private theorem sqrt_binom_step1 {n k : ℕ} (hk : k < n) :
    Real.sqrt ((n.factorial : ℝ) / (((n - (k + 1)).factorial * (k + 1).factorial : ℕ) : ℝ)) *
        Real.sqrt ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) *
        (Real.sqrt (n + 1 - (k + 1)) * Real.sqrt (k + 1)) =
      (n.factorial : ℝ) / (((n - 1 - k).factorial * k.factorial : ℕ) : ℝ) := by
  have hfac_nk : ((n - k).factorial : ℝ) =
      ((n - k : ℕ) : ℝ) * (((n - 1 - k).factorial : ℝ)) := by
    conv_lhs => rw [show n - k = (n - 1 - k) + 1 by omega, Nat.factorial_succ,
      show n - 1 - k + 1 = n - k by omega, Nat.cast_mul]
  have hsub : (n : ℝ) + 1 - ((k : ℝ) + 1) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk.le]; ring
  have hmul1 :
      Real.sqrt ((n.factorial : ℝ) / (((n - (k + 1)).factorial * (k + 1).factorial : ℕ) : ℝ)) *
          Real.sqrt ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) =
        (n.factorial : ℝ) / (((n - 1 - k).factorial * k.factorial : ℕ) : ℝ) /
          Real.sqrt (((n - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      show n - (k + 1) = n - 1 - k by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      hfac_nk, Nat.factorial_succ, Nat.cast_mul]
    have hprod_eq :
        ((n.factorial : ℝ) / (((n - 1 - k).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) *
            (k.factorial : ℝ)))) *
          ((n.factorial : ℝ) / ((((n - k : ℕ) : ℝ) * ((n - 1 - k).factorial : ℝ)) *
            (k.factorial : ℝ))) =
          ((n.factorial : ℝ) / (((n - 1 - k).factorial : ℝ) * (k.factorial : ℝ))) ^ 2 /
            (((n - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    rw [hprod_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))]
  rw [hmul1, hsub, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega))))

private theorem inner_genSu2_shift {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) (d k : ℕ)
    (hk : k + d ≤ n) :
    ⟪genSu2CoherentState n r z ⟨k + d, Nat.lt_succ_of_le hk⟩,
        genSu2CoherentState n r z ⟨k, Nat.lt_succ_of_le (by omega)⟩⟫_ℂ =
      ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) * (star z) ^ d *
        ((genCoherentCoeff n r (k + d) * genCoherentCoeff n r k * (‖z‖ ^ 2) ^ k : ℝ) : ℂ) := by
  have hMsq := normConstM_rpow_neg_half_sq (r := r) hn (‖z‖ ^ 2) (sq_nonneg _)
  simp only [genSu2CoherentState_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_pow]
  have hz : (starRingEnd ℂ) z ^ (k + d) * z ^ k =
      (starRingEnd ℂ) z ^ d * (((‖z‖ ^ 2) ^ k : ℝ) : ℂ) := by
    rw [add_comm, pow_add, mul_assoc, ← mul_pow, mul_comm ((starRingEnd ℂ) z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  calc
    _ = ((((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((starRingEnd ℂ) z ^ (k + d) * z ^ k) *
          ((genCoherentCoeff n r (k + d) * genCoherentCoeff n r k : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hMsq, hz, RCLike.star_def]; simp only [Complex.ofReal_mul]; ring

private theorem norm_genSu2CoherentState {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) :
    ‖genSu2CoherentState n r z‖ = 1 := by
  have hMpos : 0 < normConstM n r (‖z‖ ^ 2) := normConstM_pos hn r (sq_nonneg _)
  have hinner : ⟪genSu2CoherentState n r z, genSu2CoherentState n r z⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin (n + 1),
        ⟪genSu2CoherentState n r z j, genSu2CoherentState n r z j⟫_ℂ =
          ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) *
            (((genCoherentCoeff n r j.1) ^ 2 * (‖z‖ ^ 2) ^ j.1 : ℝ) : ℂ) := by
      intro j; simpa [sq] using inner_genSu2_shift hn r z 0 j.1 (Nat.lt_succ_iff.mp j.2)
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((genCoherentCoeff n r k) ^ 2 *
      (‖z‖ ^ 2) ^ k : ℝ) : ℂ)), ← Complex.ofReal_sum, ← normConstM_def,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hMpos.ne')]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; simp

private theorem expectOp_genSu2_of_diag {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ)
    (T : LandauSubspace n →ₗ[ℂ] LandauSubspace n) (d : ℕ → ℂ)
    (hT : ∀ j : Fin (n + 1), T (genSu2CoherentState n r z) j =
      d j.1 * genSu2CoherentState n r z j) :
    expectOp n T (genSu2CoherentState n r z) =
      ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          (((genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k : ℝ) : ℂ) * d k := by
  rw [expectOp_def, PiLp.inner_apply]
  have hterm : ∀ j : Fin (n + 1),
      ⟪genSu2CoherentState n r z j, T (genSu2CoherentState n r z) j⟫_ℂ =
        ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) *
          ((((genCoherentCoeff n r j.1) ^ 2 * (‖z‖ ^ 2) ^ j.1 : ℝ) : ℂ) * d j.1) := by
    intro j; rw [hT, ← smul_eq_mul, inner_smul_right]
    have h0 := inner_genSu2_shift hn r z 0 j.1 (Nat.lt_succ_iff.mp j.2)
    simp only [add_zero, pow_zero, mul_one, ← sq] at h0; rw [h0]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (((genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k : ℝ) : ℂ) * d k)]

private theorem binom_shift1 {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (n.factorial : ℝ) / (((n - 1 - k).factorial * k.factorial : ℕ) : ℝ) =
      (n : ℝ) * ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 - (n : ℝ))) /
        (k.factorial : ℝ) := by
  have h1n : (1 - (n : ℝ)) = -(((n - 1 : ℕ) : ℝ)) := by rw [Nat.cast_sub hn]; push_cast; ring
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (((n - 1).factorial : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ,
      Nat.sub_add_cancel hn, Nat.cast_mul]
  rw [Nat.cast_mul, hfac_n, h1n,
    ← ascPochhammer_eval_neg_natCast (n := n - 1) (k := k) (Nat.le_pred_of_lt hk)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Expectation value `⟨K₊⟩ᵣ` in terms of generalized hypergeometric series (compiled Eq. 58,
first line [intended Eq. 32a]). -/
theorem expect_genPlus_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    expectOp n (genPlus n) (genSu2CoherentState n r z) =
      ((Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ) *
        Hypergeometric.generalized ![1 - (n : ℝ)] (lowerParamsKPlus n r) (-‖z‖ ^ 2) /
          normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) * star z := by
  have h1n : (![1 - (n : ℝ)] : Fin 1 → ℝ) 0 = -(((n - 1 : ℕ) : ℝ)) := by
    simp only [Matrix.cons_val_zero]; rw [Nat.cast_sub hn]; push_cast; ring
  rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [genPlus_def, schwingerPlus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
    Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, inner_zero_right, zero_add]
  have hterm :
      ∀ k : Fin n,
        ⟪(genSu2CoherentState n r z).ofLp k.succ,
            csqrt (n + 1 - (k.1 + 1)) * csqrt (k.1 + 1) *
              (genSu2CoherentState n r z).ofLp ⟨k.1, Nat.lt_succ_of_lt k.2⟩⟫_ℂ =
          ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) * star z *
            (((Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) *
              Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsKPlus n r)
                (-‖z‖ ^ 2) k.1 : ℝ) : ℂ) := by
    intro k
    have hpoch_step :
        (∏ l ∈ Finset.Icc 1 (r - 1),
            (ascPochhammer ℝ (k.1 + 1)).eval ((n + l - 1 : ℕ) : ℝ)) =
          (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ)) *
            ∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k.1).eval ((n + l : ℕ) : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [ascPochhammer_eval_shift_one,
        show ((n + l - 1 : ℕ) : ℝ) + 1 = ((n + l : ℕ) : ℝ) by
          exact_mod_cast (by omega : n + l - 1 + 1 = n + l)]
    have hreal_coeff :
        genCoherentCoeff n r (k.1 + 1) * genCoherentCoeff n r k.1 *
            (Real.sqrt (n + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1)) =
          (Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ k.1 * (ascPochhammer ℝ k.1).eval (1 - (n : ℝ))) /
              ((k.1.factorial : ℝ) *
                ∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k.1).eval (lowerParamsKPlus n r j)) := by
      simp only [genCoherentCoeff_def]
      calc
        _ = pochhammerRatio n r (k.1 + 1) * pochhammerRatio n r k.1 *
              (Real.sqrt ((n.factorial : ℝ) /
                (((n - (k.1 + 1)).factorial * (k.1 + 1).factorial : ℕ) : ℝ)) *
                Real.sqrt ((n.factorial : ℝ) / (((n - k.1).factorial * k.1.factorial : ℕ) : ℝ)) *
                (Real.sqrt (n + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1))) := by ring
        _ = _ := by
              rw [sqrt_binom_step1 k.2, binom_shift1 hn k.2, pochhammerRatio_eq_inv_prod hn,
                pochhammerRatio_eq_inv_prod hn, hpoch_step, prod_lowerParamsKPlus_ascPochhammer,
                gamma_succ_div_gamma_add_eq_inv_prod hn hr, mul_inv, Finset.prod_mul_distrib]; ring
    have hc_eq : csqrt (n + 1 - (k.1 + 1)) * csqrt (k.1 + 1) =
        ((Real.sqrt (n + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1) : ℝ) : ℂ) := by
      simp only [csqrt_eq_ofReal_sqrt, Nat.cast_sub (by omega : k.1 + 1 ≤
        n + 1), Nat.cast_add, Nat.cast_one,
        Complex.ofReal_mul]
    rw [hc_eq, ← smul_eq_mul, inner_smul_right]
    have hfin_k : k.succ = ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ := rfl
    rw [hfin_k, inner_genSu2_shift hn r z 1 k.1 k.2,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, neg_pow (‖z‖ ^ 2) k.1, pow_one]
    calc
      _ = ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) * star z *
            ((genCoherentCoeff n r (k.1 + 1) * genCoherentCoeff n r k.1 *
              (Real.sqrt (n + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1)) *
              (‖z‖ ^ 2) ^ k.1 : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hreal_coeff]; push_cast; ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦
      (((Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) *
        Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsKPlus n r)
          (-‖z‖ ^ 2) k : ℝ) : ℂ)),
    ← Complex.ofReal_sum, ← Finset.mul_sum]
  have hterm_eq := Hypergeometric.terminatingGeneralized_eq_generalized (m := n - 1) (i₀ := 0)
    (lowerParamsKPlus n r) (-‖z‖ ^ 2) h1n
  rw [← hterm_eq, Hypergeometric.terminatingGeneralized_def, Nat.sub_add_cancel hn]; push_cast; ring

/-- Lower parameter tuple `[n, n+2, n+1, n+3, ..., n+r-2, n+r]` of length `2(r - 1)` for
`⟨K₊²⟩ᵣ`. -/
def lowerParamsKPlusSq (n r : ℕ) : Fin (2 * (r - 1)) → ℝ :=
  fun i ↦ ((n + i.1 / 2 + 2 * (i.1 % 2) : ℕ) : ℝ)

@[simp]
theorem lowerParamsKPlusSq_apply (n r : ℕ) (i : Fin (2 * (r - 1))) :
    lowerParamsKPlusSq n r i = ((n + i.1 / 2 + 2 * (i.1 % 2) : ℕ) : ℝ) := by rfl

private theorem prod_lowerParamsKPlusSq_ascPochhammer (n r k : ℕ) :
    (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsKPlusSq n r j)) =
      ∏ l ∈ Finset.Icc 1 (r - 1),
        (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ) *
          (ascPochhammer ℝ k).eval ((n + l + 1 : ℕ) : ℝ) := by
  simp_rw [lowerParamsKPlusSq_apply]
  rw [prod_fin_two_mul
    (fun i ↦ (ascPochhammer ℝ k).eval ((n + i / 2 + 2 * (i % 2) : ℕ) : ℝ)) (r - 1)]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [show (2 * l - 2) / 2 = l - 1 by omega, show (2 * l - 2) % 2 = 0 by omega,
    show (2 * l - 1) / 2 = l - 1 by omega, show (2 * l - 1) % 2 = 1 by omega,
    show n + (l - 1) + 2 * 0 = n + l - 1 by omega,
    show n + (l - 1) + 2 * 1 = n + l + 1 by omega]

private theorem prod_consecutive_mul_eq {n r : ℕ} (hr : 1 ≤ r) :
    (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ) * ((n + l : ℕ) : ℝ)) * (n : ℝ) =
      ((n : ℝ) + (r : ℝ) - 1) * (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show s + 1 + 1 - 1 = s + 1 by omega, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), show n + (s + 1) - 1 = n + s by omega]
    calc
      _ = ((∏ l ∈ Finset.Icc 1 (s + 1 - 1), ((n + l - 1 : ℕ) : ℝ) * ((n + l : ℕ) : ℝ)) *
            (n : ℝ)) * ((n + s : ℕ) : ℝ) * ((n + (s + 1) : ℕ) : ℝ) := by
          rw [show s + 1 - 1 = s by omega]; ring
      _ = _ := by rw [ih]; push_cast; ring

private theorem sqrt_binom_step2 {m k : ℕ} (hk : k ≤ m) :
    Real.sqrt (((m + 2).factorial : ℝ) /
        (((m + 2 - (k + 2)).factorial * (k + 2).factorial : ℕ) : ℝ)) *
      Real.sqrt (((m + 2).factorial : ℝ) /
        (((m + 2 - k).factorial * k.factorial : ℕ) : ℝ)) *
      (Real.sqrt (m + 2 + 1 - (k + 2)) * Real.sqrt (k + 2) *
        (Real.sqrt (m + 2 + 1 - (k + 1)) * Real.sqrt (k + 1))) =
      ((m + 2).factorial : ℝ) / (((m - k).factorial * k.factorial : ℕ) : ℝ) := by
  have hfac_nk : ((m + 2 - k).factorial : ℝ) =
      ((m + 2 - k : ℕ) : ℝ) * ((m + 1 - k : ℕ) : ℝ) * (((m - k).factorial : ℝ)) := by
    have h1 : (m + 2 - k).factorial = (m + 2 - k) * (m + 1 - k).factorial := by
      conv_lhs => rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Nat.factorial_succ,
        show m + 1 - k + 1 = m + 2 - k by omega]
    have h2 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
      conv_lhs => rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ,
        show m - k + 1 = m + 1 - k by omega]
    rw [h1, h2, Nat.cast_mul, Nat.cast_mul]; ring
  have hsub1 : (m : ℝ) + 2 + 1 - ((k : ℝ) + 2) = ((m + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub2 : (m : ℝ) + 2 + 1 - ((k : ℝ) + 1) = ((m + 2 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hmul1 :
      Real.sqrt (((m + 2).factorial : ℝ) /
          (((m + 2 - (k + 2)).factorial * (k + 2).factorial : ℕ) : ℝ)) *
        Real.sqrt (((m + 2).factorial : ℝ) /
          (((m + 2 - k).factorial * k.factorial : ℕ) : ℝ)) =
        ((m + 2).factorial : ℝ) / (((m - k).factorial * k.factorial : ℕ) : ℝ) /
          Real.sqrt (((m + 1 - k : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
            (((m + 2 - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      show m + 2 - (k + 2) = m - k by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      hfac_nk, Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    have hprod_eq :
        (((m + 2).factorial : ℝ) / (((m - k).factorial : ℝ) *
            (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))))) *
          (((m + 2).factorial : ℝ) / (((((m + 2 - k : ℕ) : ℝ) * ((m + 1 - k : ℕ) : ℝ)) *
            ((m - k).factorial : ℝ)) * (k.factorial : ℝ))) =
          (((m + 2).factorial : ℝ) / (((m - k).factorial : ℝ) * (k.factorial : ℝ))) ^ 2 /
            (((m + 1 - k : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
              (((m + 2 - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (by omega : m + 2 - k ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : m + 1 - k ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : k + 2 ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0)]
    rw [hprod_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))]
  rw [hmul1, hsub1, hsub2, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (mul_pos
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))))

/-- Expectation value `⟨K₊²⟩ᵣ` in terms of generalized hypergeometric series (compiled Eq. 58,
second line [intended Eq. 32b]). -/
theorem expect_genPlus_sq_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    expectOp n (genPlus n ∘ₗ genPlus n) (genSu2CoherentState n r z) =
      ((((n : ℝ) - 1) / ((n : ℝ) + (r : ℝ) - 1) *
        (Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2 *
        Hypergeometric.generalized ![2 - (n : ℝ)] (lowerParamsKPlusSq n r) (-‖z‖ ^ 2) /
          normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) * (star z) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : genPlus 1 ∘ₗ genPlus 1 = 0 := by
      ext u j; fin_cases j <;> simp [genPlus_def, schwingerPlus_apply]
    simp [expectOp_def, h0]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn2).symm⟩
  have h2n : (![2 - ((m + 2 : ℕ) : ℝ)] : Fin 1 → ℝ) 0 = -((m : ℕ) : ℝ) := by
    simp only [Matrix.cons_val_zero]; push_cast; ring
  rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have ht0 : ⟪(genSu2CoherentState (m + 2) r z).ofLp 0,
      ((genPlus (m + 2) ∘ₗ genPlus (m + 2)) (genSu2CoherentState (m + 2) r z)).ofLp 0⟫_ℂ =
      0 := by
    simp [genPlus_def, schwingerPlus_apply]
  have ht1 : ⟪(genSu2CoherentState (m + 2) r z).ofLp (0 : Fin (m + 2)).succ,
      ((genPlus (m + 2) ∘ₗ genPlus (m + 2)) (genSu2CoherentState (m + 2) r z)).ofLp
        (0 : Fin (m + 2)).succ⟫_ℂ = 0 := by
    simp [genPlus_def, schwingerPlus_apply]
  have hstep :
      ∀ k : Fin (m + 1),
        ((genPlus (m + 2) ∘ₗ genPlus (m + 2)) (genSu2CoherentState (m + 2) r z)).ofLp
            k.succ.succ =
          csqrt (m + 2 + 1 - (k.1 + 2)) * csqrt (k.1 + 2) *
            (csqrt (m + 2 + 1 - (k.1 + 1)) * csqrt (k.1 + 1) *
              (genSu2CoherentState (m + 2) r z).ofLp ⟨k.1, by omega⟩) := by
    intro k
    simp only [genPlus_def, LinearMap.comp_apply, schwingerPlus_apply, Fin.val_succ,
      Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  have hterm :
      ∀ k : Fin (m + 1),
        ⟪(genSu2CoherentState (m + 2) r z).ofLp k.succ.succ,
            ((genPlus (m + 2) ∘ₗ genPlus (m + 2)) (genSu2CoherentState (m + 2) r z)).ofLp
              k.succ.succ⟫_ℂ =
          ((normConstM (m + 2) r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) * (star z) ^ 2 *
            (((((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) + (r : ℝ) - 1) *
              (Real.Gamma ((m + 2 + 1 : ℕ) : ℝ) /
                Real.Gamma ((m + 2 + r - 1 : ℕ) : ℝ)) ^ 2 *
              Hypergeometric.generalizedCoeff ![2 - ((m + 2 : ℕ) : ℝ)]
                (lowerParamsKPlusSq (m + 2) r) (-‖z‖ ^ 2) k.1 : ℝ) : ℂ) := by
    intro k
    have hpoch_step :
        (∏ l ∈ Finset.Icc 1 (r - 1),
            (ascPochhammer ℝ (k.1 + 2)).eval ((m + 2 + l - 1 : ℕ) : ℝ)) =
          (∏ l ∈ Finset.Icc 1 (r - 1), ((m + 2 + l - 1 : ℕ) : ℝ) *
            ((m + 2 + l : ℕ) : ℝ)) *
            ∏ l ∈ Finset.Icc 1 (r - 1),
              (ascPochhammer ℝ k.1).eval ((m + 2 + l + 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [ascPochhammer_eval_shift_one,
        show ((m + 2 + l - 1 : ℕ) : ℝ) + 1 = ((m + 2 + l : ℕ) : ℝ) by
          exact_mod_cast (by omega : m + 2 + l - 1 + 1 = m + 2 + l),
        ascPochhammer_eval_shift_one,
        show ((m + 2 + l : ℕ) : ℝ) + 1 = ((m + 2 + l + 1 : ℕ) : ℝ) by push_cast; ring]; ring
    have hbinom_step :
        ((m + 2).factorial : ℝ) / (((m - k.1).factorial * k.1.factorial : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) *
            ((-1 : ℝ) ^ k.1 * (ascPochhammer ℝ k.1).eval (2 - ((m + 2 : ℕ) : ℝ))) /
            (k.1.factorial : ℝ) := by
      have hb := binom_shift1 (n := m + 1) (k := k.1) (by omega) k.2
      rw [show m + 1 - 1 - k.1 = m - k.1 by omega,
        show 1 - ((m + 1 : ℕ) : ℝ) = 2 - ((m + 2 : ℕ) : ℝ) by push_cast; ring] at hb
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_div_assoc, hb]; push_cast; ring
    have hreal_coeff :
        genCoherentCoeff (m + 2) r (k.1 + 2) * genCoherentCoeff (m + 2) r k.1 *
            (Real.sqrt (m + 2 + 1 - (k.1 + 2)) * Real.sqrt (k.1 + 2) *
              (Real.sqrt (m + 2 + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1))) =
          (((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) + (r : ℝ) - 1) *
            (Real.Gamma ((m + 2 + 1 : ℕ) : ℝ) / Real.Gamma ((m + 2 + r - 1 : ℕ) : ℝ)) ^ 2 *
            ((-1 : ℝ) ^ k.1 * (ascPochhammer ℝ k.1).eval (2 - ((m + 2 : ℕ) : ℝ))) /
              ((k.1.factorial : ℝ) *
                ∏ j : Fin (2 * (r - 1)),
                  (ascPochhammer ℝ k.1).eval (lowerParamsKPlusSq (m + 2) r j)) := by
      have hne_nr : (((m + 2 : ℕ) : ℝ) + (r : ℝ) - 1) ≠ 0 := by
        have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith
      have hne_p1 : (∏ l ∈ Finset.Icc 1 (r - 1), ((m + 2 + l - 1 : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      have hm_eq := (eq_div_iff (Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0))).mpr
        (prod_consecutive_mul_eq (n := m + 2) hr)
      have hpref_eq :
          (∏ l ∈ Finset.Icc 1 (r - 1),
              ((m + 2 + l - 1 : ℕ) : ℝ) * ((m + 2 + l : ℕ) : ℝ))⁻¹ *
              (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) =
            (((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) + (r : ℝ) - 1) *
              (((m + 2 : ℕ) : ℝ) *
                (∏ l ∈ Finset.Icc 1 (r - 1), ((m + 2 + l - 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
        rw [hm_eq]; field_simp [hne_nr, hne_p1]
      have hprod_rhs :
          (∏ l ∈ Finset.Icc 1 (r - 1),
              (ascPochhammer ℝ k.1).eval ((m + 2 + l - 1 : ℕ) : ℝ) *
                (ascPochhammer ℝ k.1).eval ((m + 2 + l + 1 : ℕ) : ℝ)) =
            (∏ l ∈ Finset.Icc 1 (r - 1),
              (ascPochhammer ℝ k.1).eval ((m + 2 + l - 1 : ℕ) : ℝ)) *
              ∏ l ∈ Finset.Icc 1 (r - 1),
                (ascPochhammer ℝ k.1).eval ((m + 2 + l + 1 : ℕ) : ℝ) :=
        Finset.prod_mul_distrib
      simp only [genCoherentCoeff_def]
      calc
        _ = pochhammerRatio (m + 2) r (k.1 + 2) * pochhammerRatio (m + 2) r k.1 *
              (Real.sqrt (((m + 2).factorial : ℝ) /
                (((m + 2 - (k.1 + 2)).factorial * (k.1 + 2).factorial : ℕ) : ℝ)) *
                Real.sqrt (((m + 2).factorial : ℝ) /
                  (((m + 2 - k.1).factorial * k.1.factorial : ℕ) : ℝ)) *
                (Real.sqrt (m + 2 + 1 - (k.1 + 2)) * Real.sqrt (k.1 + 2) *
                  (Real.sqrt (m + 2 + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1)))) := by ring
        _ = _ := by
              rw [sqrt_binom_step2 (Nat.lt_succ_iff.mp k.2), hbinom_step,
                pochhammerRatio_eq_inv_prod (by omega), pochhammerRatio_eq_inv_prod (by omega),
                hpoch_step, prod_lowerParamsKPlusSq_ascPochhammer, hprod_rhs,
                gamma_succ_div_gamma_add_eq_inv_prod (by omega) hr, mul_inv]
              calc
                _ = ((∏ l ∈ Finset.Icc 1 (r - 1),
                      ((m + 2 + l - 1 : ℕ) : ℝ) * ((m + 2 + l : ℕ) : ℝ))⁻¹ *
                      (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) *
                      ((-1 : ℝ) ^ k.1 * (ascPochhammer ℝ k.1).eval (2 - ((m + 2 : ℕ) : ℝ))) /
                      ((k.1.factorial : ℝ) *
                        ((∏ l ∈ Finset.Icc 1 (r - 1),
                          (ascPochhammer ℝ k.1).eval ((m + 2 + l - 1 : ℕ) : ℝ)) *
                          ∏ l ∈ Finset.Icc 1 (r - 1),
                            (ascPochhammer ℝ k.1).eval ((m + 2 + l + 1 : ℕ) : ℝ))) := by ring
                _ = _ := by rw [hpref_eq]
    have hc_eq :
        csqrt (m + 2 + 1 - (k.1 + 2)) * csqrt (k.1 + 2) *
            (csqrt (m + 2 + 1 - (k.1 + 1)) * csqrt (k.1 + 1)) =
          ((Real.sqrt (m + 2 + 1 - (k.1 + 2)) * Real.sqrt (k.1 + 2) *
            (Real.sqrt (m + 2 + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1)) : ℝ) : ℂ) := by
      simp only [csqrt_eq_ofReal_sqrt, Nat.cast_sub (by omega : k.1 + 2 ≤ m + 2 + 1),
        Nat.cast_sub (by omega : k.1 + 1 ≤ m + 2 + 1)]
      push_cast; ring
    rw [hstep, ← mul_assoc _ _ ((genSu2CoherentState (m + 2) r z).ofLp ⟨k.1, by omega⟩),
      hc_eq, ← smul_eq_mul, inner_smul_right]
    have hfin_k : (k.succ.succ : Fin (m + 3)) = ⟨k.1 + 2, by omega⟩ := by ext; dsimp
    rw [hfin_k, inner_genSu2_shift (by omega) r z 2 k.1 (by omega),
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, neg_pow (‖z‖ ^ 2) k.1]
    calc
      _ = ((normConstM (m + 2) r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) * (star z) ^ 2 *
            ((genCoherentCoeff (m + 2) r (k.1 + 2) * genCoherentCoeff (m + 2) r k.1 *
              (Real.sqrt (m + 2 + 1 - (k.1 + 2)) * Real.sqrt (k.1 + 2) *
                (Real.sqrt (m + 2 + 1 - (k.1 + 1)) * Real.sqrt (k.1 + 1))) *
              (‖z‖ ^ 2) ^ k.1 : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hreal_coeff]; push_cast; ring
  rw [ht0, ht1, zero_add, zero_add]
  have hterm_eq := Hypergeometric.terminatingGeneralized_eq_generalized (m := m) (i₀ := 0)
    (lowerParamsKPlusSq (m + 2) r) (-‖z‖ ^ 2) h2n
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦
      (((((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) + (r : ℝ) - 1) *
        (Real.Gamma ((m + 2 + 1 : ℕ) : ℝ) / Real.Gamma ((m + 2 + r - 1 : ℕ) : ℝ)) ^ 2 *
        Hypergeometric.generalizedCoeff ![2 - ((m + 2 : ℕ) : ℝ)]
          (lowerParamsKPlusSq (m + 2) r) (-‖z‖ ^ 2) k : ℝ) : ℂ)),
    ← Complex.ofReal_sum, ← Finset.mul_sum, ← hterm_eq, Hypergeometric.terminatingGeneralized_def]
  push_cast; ring

private theorem weight_succ_eq_generalizedCoeff {n r m : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m < n)
    (x : ℝ) :
    (genCoherentCoeff n r (m + 1)) ^ 2 * x ^ (m + 1) * ((m + 1 : ℕ) : ℝ) =
      ((n : ℝ) * x * (Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2) *
        Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsM (n + 1) r) (-x) m := by
  have hpoch_split :
      (∏ l ∈ Finset.Icc 1 (r - 1),
          (ascPochhammer ℝ (m + 1)).eval ((n + l - 1 : ℕ) : ℝ)) =
        (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ)) *
          ∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ m).eval ((n + 1 + l - 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [ascPochhammer_eval_shift_one,
      show ((n + l - 1 : ℕ) : ℝ) + 1 = ((n + 1 + l - 1 : ℕ) : ℝ) by
        exact_mod_cast (by omega : n + l - 1 + 1 = n + 1 + l - 1)]
  have h1n : (1 - (n : ℝ)) = -(((n - 1 : ℕ) : ℝ)) := by rw [Nat.cast_sub hn]; push_cast; ring
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * (((n - 1).factorial : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ,
      Nat.sub_add_cancel hn, Nat.cast_mul]
  have hbinom :
      (n.factorial : ℝ) / (((n - (m + 1)).factorial * (m + 1).factorial : ℕ) : ℝ) *
          ((m + 1 : ℕ) : ℝ) =
        (n : ℝ) * ((-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (1 - (n : ℝ))) /
          (m.factorial : ℝ) := by
    rw [show n - (m + 1) = n - 1 - m by omega, Nat.cast_mul, hfac_n, Nat.factorial_succ,
      Nat.cast_mul, h1n, ← ascPochhammer_eval_neg_natCast (n := n - 1) (k := m)
        (Nat.le_pred_of_lt hm)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - m)),
      (Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, pow_succ x m]
  simp only [Matrix.cons_val_zero, genCoherentCoeff_def, mul_pow, pochhammerRatio_eq_inv_prod hn,
    hpoch_split, prod_lowerParamsM_ascPochhammer, gamma_div_gamma_add_eq_inv_prod hn hr,
    inv_pow, mul_inv, neg_pow x m]
  rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hne_prod :
      (∏ l ∈ Finset.Icc 1 (r - 1),
        (ascPochhammer ℝ m).eval ((n + 1 + l - 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    exact ne_of_gt (ascPochhammer_pos _ _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < n +
      1 + l))))
  calc
    _ = ((∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 : ℕ) : ℝ))⁻¹) ^ 2 * x *
          (((n.factorial : ℝ) / (((n - (m + 1)).factorial * (m + 1).factorial : ℕ) : ℝ)) *
            ((m + 1 : ℕ) : ℝ)) * x ^ m *
          ((∏ l ∈ Finset.Icc 1 (r - 1),
            (ascPochhammer ℝ m).eval ((n + 1 + l - 1 : ℕ) : ℝ))⁻¹) ^ 2 := by ring
    _ = _ := by
        rw [hbinom]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), hne_prod]

/-- Expectation value `⟨N_b⟩ᵣ` in terms of generalized hypergeometric series (compiled Eq. 60,
first line [intended Eq. 34a]). -/
theorem expect_numB_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    expectOp n (numB n) (genSu2CoherentState n r z) =
      ((((n : ℝ) * ‖z‖ ^ 2 * (Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2) *
        Hypergeometric.generalized ![1 - (n : ℝ)] (lowerParamsM (n + 1) r) (-‖z‖ ^ 2) /
          normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [expectOp_genSu2_of_diag hn r z (numB n) (fun k ↦ (k : ℂ)) (fun j ↦ by simp [numB_def]),
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  have h1n : (![1 - (n : ℝ)] : Fin 1 → ℝ) 0 = -(((n - 1 : ℕ) : ℝ)) := by
    simp only [Matrix.cons_val_zero]; rw [Nat.cast_sub hn]; push_cast; ring
  have hhg := Hypergeometric.terminatingGeneralized_eq_generalized (m := n - 1) (i₀ := 0)
    (lowerParamsM (n + 1) r) (-‖z‖ ^ 2) h1n
  rw [Finset.sum_congr rfl (fun m hm ↦ weight_succ_eq_generalizedCoeff hn hr
      (Finset.mem_range.mp hm) (‖z‖ ^ 2)),
    ← Finset.mul_sum, ← hhg, Hypergeometric.terminatingGeneralized_def,
    Nat.sub_add_cancel hn, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; ring_nf

/-- Expectation value `⟨N_b²⟩ᵣ` in terms of generalized hypergeometric series (compiled Eq. 60,
second line [intended Eq. 34b]). -/
theorem expect_numB_sq_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z) =
      ((((n : ℝ) * ‖z‖ ^ 2 * (Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2) *
        Hypergeometric.generalized ![2, 1 - (n : ℝ)] (Fin.cons 1 (lowerParamsM (n + 1) r))
          (-‖z‖ ^ 2) / normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [expectOp_genSu2_of_diag hn r z (numB n ∘ₗ numB n) (fun k ↦ (k : ℂ) ^ 2)
      (fun j ↦ by simp [numB_def]; ring),
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  have h1n : (![2, 1 - (n : ℝ)] : Fin 2 → ℝ) 1 = -(((n - 1 : ℕ) : ℝ)) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Nat.cast_sub hn]; push_cast; ring
  have hpoch_ratio :
      ∀ m : ℕ,
        Hypergeometric.generalizedCoeff ![2, 1 - (n : ℝ)]
            (Fin.cons 1 (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) m =
          ((m + 1 : ℕ) : ℝ) *
            Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsM (n + 1) r)
              (-‖z‖ ^ 2) m := by
    intro m
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, Fin.cons_succ]
    have h2m : (ascPochhammer ℝ m).eval (2 : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (1 : ℝ) := by
      have hs := ascPochhammer_eval_shift_one (1 : ℝ) m
      rw [ascPochhammer_succ_eval] at hs
      have hs1 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [hs1, one_mul] at hs; push_cast; linarith
    have hpos1 : (0 : ℝ) < (ascPochhammer ℝ m).eval (1 : ℝ) :=
      ascPochhammer_pos m _ (by norm_num : (0 : ℝ) < 1)
    rw [h2m]; field_simp [hpos1.ne']
  have hterm :
      ∀ m ∈ Finset.range n,
        (genCoherentCoeff n r (m + 1)) ^ 2 * (‖z‖ ^ 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 2 =
          ((n : ℝ) * ‖z‖ ^ 2 * (Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2) *
            Hypergeometric.generalizedCoeff ![2, 1 - (n : ℝ)]
              (Fin.cons 1 (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) m := by
    intro m hm
    calc
      _ = ((genCoherentCoeff n r (m + 1)) ^ 2 * (‖z‖ ^ 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) *
            ((m + 1 : ℕ) : ℝ) := by ring
      _ = _ := by rw [weight_succ_eq_generalizedCoeff hn hr (Finset.mem_range.mp hm),
        hpoch_ratio]; ring
  have hhg := Hypergeometric.terminatingGeneralized_eq_generalized (m := n - 1) (i₀ := 1)
    (Fin.cons 1 (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) h1n
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hhg,
    Hypergeometric.terminatingGeneralized_def,
    Nat.sub_add_cancel hn, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; ring_nf

/-- Expectation value `⟨K₊ K₋⟩ᵣ` in terms of generalized hypergeometric series (compiled Eq. 58,
third line [intended Eq. 32c]). -/
theorem expect_genPlus_genMinus_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    expectOp n (genPlus n ∘ₗ genMinus n) (genSu2CoherentState n r z) =
      (((Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2 * ‖z‖ ^ 2 *
        Hypergeometric.generalized ![1 - (n : ℝ), 1 - (n : ℝ)]
          (Fin.cons (-(n : ℝ)) (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) /
          normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hdiag : ∀ j : Fin (n + 1),
      (genPlus n ∘ₗ genMinus n) (genSu2CoherentState n r z) j =
        (((n + 1 - j.1 : ℕ) * j.1 : ℕ) : ℂ) * genSu2CoherentState n r z j := by
    intro j
    simp only [genPlus_def, genMinus_def, LinearMap.comp_apply, schwingerPlus_apply,
      schwingerMinus_apply]
    by_cases hj : 0 < j.1
    · have h1 : j.1 - 1 < n := by omega
      have hc : csqrt (n + 1 - j.1) * csqrt j.1 * csqrt (n + 1 - j.1) * csqrt j.1 =
          (((n + 1 - j.1) * j.1 : ℕ) : ℂ) := by
        have hreal : Real.sqrt ((n + 1 - j.1 : ℕ) : ℝ) * Real.sqrt ((j.1 : ℕ) : ℝ) *
            Real.sqrt ((n + 1 - j.1 : ℕ) : ℝ) * Real.sqrt ((j.1 : ℕ) : ℝ) =
            (((n + 1 - j.1) * j.1 : ℕ) : ℝ) := by
          calc
            _ = (Real.sqrt ((n + 1 - j.1 : ℕ) : ℝ) * Real.sqrt ((n + 1 - j.1 : ℕ) : ℝ)) *
                  (Real.sqrt ((j.1 : ℕ) : ℝ) * Real.sqrt ((j.1 : ℕ) : ℝ)) := by ring
            _ = _ := by
                  rw [Real.mul_self_sqrt (Nat.cast_nonneg _),
                    Real.mul_self_sqrt (Nat.cast_nonneg _),
                    Nat.cast_mul]
        simp only [csqrt_eq_ofReal_sqrt, ← Complex.ofReal_mul, ← Complex.ofReal_natCast]
        exact congrArg ((↑) : ℝ → ℂ) hreal
      simp only [hj, h1, ↓reduceDIte, show n - (j.1 - 1) = n + 1 - j.1 by omega,
        show j.1 - 1 + 1 = j.1 by omega, ← mul_assoc]
      rw [hc]
    · simp [Nat.eq_zero_of_not_pos hj]
  rw [expectOp_genSu2_of_diag hn r z (genPlus n ∘ₗ genMinus n)
      (fun k ↦ (((n + 1 - k : ℕ) * k : ℕ) : ℂ)) hdiag,
    Finset.sum_range_succ']
  simp only [mul_zero, Nat.cast_zero, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  have h1n : (![1 - (n : ℝ), 1 - (n : ℝ)] : Fin 2 → ℝ) 0 = -(((n - 1 : ℕ) : ℝ)) := by
    simp only [Matrix.cons_val_zero]; rw [Nat.cast_sub hn]; push_cast; ring
  have hterm :
      ∀ m ∈ Finset.range n,
        (genCoherentCoeff n r (m + 1)) ^ 2 * (‖z‖ ^ 2) ^ (m + 1) *
            (((n + 1 - (m + 1)) * (m + 1) : ℕ) : ℝ) =
          ((Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2 * ‖z‖ ^ 2) *
            Hypergeometric.generalizedCoeff ![1 - (n : ℝ), 1 - (n : ℝ)]
              (Fin.cons (-(n : ℝ)) (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) m := by
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    have hnm : (ascPochhammer ℝ m).eval (-(n : ℝ)) * ((n - m : ℕ) : ℝ) =
        (ascPochhammer ℝ m).eval (1 - (n : ℝ)) * (n : ℝ) := by
      have hs := ascPochhammer_eval_shift_one (-(n : ℝ)) m
      rw [ascPochhammer_succ_eval,
        show -(n : ℝ) + (m : ℝ) = -((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn.le]; ring,
        show -(n : ℝ) + 1 = 1 - (n : ℝ) by ring] at hs; linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnm_ne : (ascPochhammer ℝ m).eval (-(n : ℝ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul, show 1 - (n : ℝ) = -(((n - 1 : ℕ) : ℝ)) by
        rw [Nat.cast_sub hn]; push_cast; ring] at hnm
      have hp := ascPochhammer_eval_neg_natCast (n := n - 1) (k := m) (Nat.le_pred_of_lt hmn)
      rw [(mul_eq_zero.mp hnm.symm).resolve_right hn0, mul_zero, zero_mul] at hp
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)) hp.symm
    have hcoeff_rel :
        ((n - m : ℕ) : ℝ) *
            Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsM (n + 1) r)
              (-‖z‖ ^ 2) m =
          (n : ℝ) *
            Hypergeometric.generalizedCoeff ![1 - (n : ℝ), 1 - (n : ℝ)]
              (Fin.cons (-(n : ℝ)) (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) m := by
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_succ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, Fin.cons_succ]
      field_simp [hnm_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        prod_lowerParamsM_ne_zero (by omega : 1 ≤ n + 1) r m]
      calc
        _ = (ascPochhammer ℝ m).eval (1 - (n : ℝ)) * (-‖z‖ ^ 2) ^ m *
              ((ascPochhammer ℝ m).eval (-(n : ℝ)) * ((n - m : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hnm]; ring
    calc
      _ = ((genCoherentCoeff n r (m + 1)) ^ 2 * (‖z‖ ^ 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) *
            ((n - m : ℕ) : ℝ) := by
          rw [show n + 1 - (m + 1) = n - m by omega, Nat.cast_mul]; ring
      _ = ((n : ℝ) * ‖z‖ ^ 2 * (Real.Gamma (n : ℝ) / Real.Gamma ((n + r - 1 : ℕ) : ℝ)) ^ 2) *
            (((n - m : ℕ) : ℝ) *
              Hypergeometric.generalizedCoeff ![1 - (n : ℝ)] (lowerParamsM (n + 1) r)
                (-‖z‖ ^ 2) m) := by
          rw [weight_succ_eq_generalizedCoeff hn hr hmn]; ring
      _ = _ := by
          rw [hcoeff_rel, gamma_succ_div_gamma_add_eq_inv_prod hn hr,
            gamma_div_gamma_add_eq_inv_prod hn hr]; ring
  have hhg := Hypergeometric.terminatingGeneralized_eq_generalized (m := n - 1) (i₀ := 0)
    (Fin.cons (-(n : ℝ)) (lowerParamsM (n + 1) r)) (-‖z‖ ^ 2) h1n
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hhg,
    Hypergeometric.terminatingGeneralized_def, Nat.sub_add_cancel hn,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]; ring_nf

/-- Universal expectation value identity `⟨K₃⟩ᵣ = ⟨N_b⟩ᵣ - n / 2` for all `1 ≤ n`. -/
theorem expect_genThird_eq {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (z : ℂ) :
    expectOp n (genThird n) (genSu2CoherentState n r z) =
      expectOp n (numB n) (genSu2CoherentState n r z) - (((n : ℝ) / 2 : ℝ) : ℂ) := by
  have hop : genThird n = numB n - ((n : ℂ) / 2) • LinearMap.id := by
    ext u j
    simp only [genThird_def, numB_def, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, schwingerThird_apply,
      numberB_apply]
    ring
  have hnorm1 : ⟪genSu2CoherentState n r z, genSu2CoherentState n r z⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_genSu2CoherentState hn r z]; norm_num
  simp only [expectOp_def, hop, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, hnorm1, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]

/-- Hypergeometric expectation value `⟨K₃⟩ᵣ` for odd `n` (compiled Eq. 58, fourth line
[intended Eq. 32d]). -/
theorem expect_genThird_eq_of_odd {n r : ℕ} (hn : 1 ≤ n) (hodd : Odd n) (_hr : 1 ≤ r) (z : ℂ) :
    expectOp n (genThird n) (genSu2CoherentState n r z) =
      ((-((n : ℝ) / 2) *
        Hypergeometric.generalized ![- (n : ℝ), 1 - (n : ℝ) / 2]
          (Fin.cons (-(n : ℝ) / 2) (lowerParamsM n r)) (-‖z‖ ^ 2) /
          normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [expectOp_genSu2_of_diag hn r z (genThird n) (fun k ↦ (k : ℂ) - (n : ℂ) / 2)
    (fun j ↦ by simp [genThird_def, schwingerThird_apply])]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hodd_ne : ∀ j : ℕ, -(n : ℝ) / 2 + (j : ℝ) ≠ 0 := by
    intro j h0; obtain ⟨m, rfl⟩ := hodd
    have h2 : 2 * m + 1 = 2 * j := by exact_mod_cast (by push_cast at h0; linarith :
      (2 * m + 1 : ℝ) = 2 * (j : ℝ))
    omega
  have hden_ne : ∀ k : ℕ, (ascPochhammer ℝ k).eval (-(n : ℝ) / 2) ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ s ihs => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ihs (hodd_ne s)
  have hpoch_k3 :
      ∀ k : ℕ,
        (ascPochhammer ℝ k).eval (1 - (n : ℝ) / 2) * (-(n : ℝ) / 2) =
          (ascPochhammer ℝ k).eval (-(n : ℝ) / 2) * ((k : ℝ) - (n : ℝ) / 2) := by
    intro k; have hs := ascPochhammer_eval_shift_one (-(n : ℝ) / 2) k
    rw [ascPochhammer_succ_eval, show -(n : ℝ) / 2 + 1 = 1 - (n : ℝ) / 2 by ring] at hs; linarith
  have hterm :
      ∀ k ∈ Finset.range (n + 1),
        (genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k * ((k : ℝ) - (n : ℝ) / 2) =
          (-((n : ℝ) / 2)) *
            Hypergeometric.generalizedCoeff ![- (n : ℝ), 1 - (n : ℝ) / 2]
              (Fin.cons (-(n : ℝ) / 2) (lowerParamsM n r)) (-‖z‖ ^ 2) k := by
    intro k hk
    rw [sq_genCoherentCoeff_mul_pow hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (‖z‖ ^ 2),
      Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, Fin.cons_succ]
    rw [show 1 - (n : ℝ) / 2 = (2 - (n : ℝ)) / 2 by ring,
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
    have hpoch_k3' :
        (ascPochhammer ℝ k).eval ((2 - (n : ℝ)) / 2) * (-((n : ℝ) / 2)) =
          (ascPochhammer ℝ k).eval (-((n : ℝ) / 2)) * ((k : ℝ) - (n : ℝ) / 2) := by
      simpa [show (2 - (n : ℝ)) / 2 = 1 - (n : ℝ) / 2 by ring, neg_div] using hpoch_k3 k
    have hden' : (ascPochhammer ℝ k).eval (-((n : ℝ) / 2)) ≠ 0 := by
      simpa [neg_div] using hden_ne k
    have hcoeff_k3 :
        ((k : ℝ) - (n : ℝ) / 2) =
          (-((n : ℝ) / 2)) * ((ascPochhammer ℝ k).eval ((2 - (n : ℝ)) / 2) /
            (ascPochhammer ℝ k).eval (-((n : ℝ) / 2))) := by
      rw [← mul_div_assoc, eq_div_iff hden']; linarith [hpoch_k3']
    rw [hcoeff_k3]; simp only [div_eq_mul_inv, mul_inv]; ring
  have ha0 : (![- (n : ℝ), 1 - (n : ℝ) / 2] : Fin 2 → ℝ) 0 = -(n : ℝ) := rfl
  have hhg := Hypergeometric.terminatingGeneralized_eq_generalized (m := n) (i₀ := 0)
    (Fin.cons (-(n : ℝ) / 2) (lowerParamsM n r)) (-‖z‖ ^ 2) ha0
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hhg,
    Hypergeometric.terminatingGeneralized_def, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; ring_nf

/-- Higher-order `su(2)` squeezing `S₁ < 0` for `n = 1`, `1 ≤ r`, and `x₀ > 0` away from
`pochhammerRatio 1 r 1 * x₀ = 1`. -/
theorem su2Squeezing1_neg_of_n_one {r : ℕ} (_hr : 1 ≤ r) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hnode : pochhammerRatio 1 r 1 * x₀ ≠ 1) :
    su2Squeezing1 1 (genSu2CoherentState 1 r (x₀ : ℂ)) < 0 := by
  let c : ℝ := pochhammerRatio 1 r 1
  have hc_pos : 0 < c := pochhammerRatio_pos (le_refl 1) r 1
  have hc0 : genCoherentCoeff 1 r 0 = 1 := by
    have hp0 : pochhammerRatio 1 r 0 = 1 := by
      rw [pochhammerRatio_def]
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [Nat.add_zero]
      exact div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
    simp [genCoherentCoeff_def, hp0]
  have hc1 : genCoherentCoeff 1 r 1 = c := by simp [genCoherentCoeff_def, c]
  have hznorm : ‖(x₀ : ℂ)‖ ^ 2 = x₀ ^ 2 := by
    simp [Complex.norm_real, Real.norm_of_nonneg hx₀.le]
  have hM : normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) = 1 + c ^ 2 * x₀ ^ 2 := by
    rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hznorm]; ring
  have hMpos : 0 < normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) := normConstM_pos (le_refl 1) r (sq_nonneg _)
  have hexp_kp :
      expectOp 1 (genPlus 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        ((c * x₀ / normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [genPlus_def, schwingerPlus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      Fin.val_one, Nat.lt_add_one, Nat.add_sub_cancel_left, Nat.sub_self, csqrt_eq_ofReal_sqrt,
        Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, one_mul]
    have h10 := inner_genSu2_shift (le_refl 1) r (x₀ : ℂ) 1 0 (le_refl 1)
    simp only [zero_add, pow_one, pow_zero, mul_one, hc0, hc1] at h10
    rw [inner_zero_right, zero_add]
    change ⟪genSu2CoherentState 1 r (x₀ : ℂ) ⟨1, Nat.one_lt_two⟩,
      genSu2CoherentState 1 r (x₀ : ℂ) ⟨0, Nat.zero_lt_two⟩⟫_ℂ = _
    rw [h10, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  have hexp_km :
      expectOp 1 (genMinus 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        ((c * x₀ / normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    have hconj : expectOp 1 (genMinus 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        (starRingEnd ℂ) (expectOp 1 (genPlus 1) (genSu2CoherentState 1 r (x₀ : ℂ))) := by
      simp only [expectOp_def, genMinus_def, genPlus_def]
      rw [← inner_schwingerPlus_left, inner_conj_symm]
    rw [hconj, hexp_kp, Complex.conj_ofReal]
  have hexp_kp2 :
      expectOp 1 (genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1)
          (genSu2CoherentState 1 r (x₀ : ℂ)) = 0 := by
    have h0 : genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1 = 0 := by
      ext u j; fin_cases j <;> simp [genPlus_def, genMinus_def, schwingerPlus_apply,
        schwingerMinus_apply]
    simp [expectOp_def, h0]
  have hexp_kpkm :
      expectOp 1 (genPlus 1 ∘ₗ genMinus 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        ((c ^ 2 * x₀ ^ 2 / normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    rw [expectOp_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [genPlus_def, genMinus_def, LinearMap.comp_apply, schwingerPlus_apply,
      schwingerMinus_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_one,
      Nat.add_sub_cancel, Nat.lt_add_one, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
        csqrt_eq_ofReal_sqrt,
      Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have h11 := inner_genSu2_shift (le_refl 1) r (x₀ : ℂ) 0 1 (le_refl 1)
    simp only [add_zero, pow_zero, pow_one, hc1, hznorm] at h11
    rw [inner_zero_right, zero_add]
    change ⟪genSu2CoherentState 1 r (x₀ : ℂ) ⟨1, Nat.one_lt_two⟩,
      genSu2CoherentState 1 r (x₀ : ℂ) ⟨1, Nat.one_lt_two⟩⟫_ℂ = _
    rw [h11, hznorm]; push_cast; ring
  have hexp_k3 :
      expectOp 1 (genThird 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        (((c ^ 2 * x₀ ^ 2 - 1) / (2 * normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) : ℝ) : ℂ) := by
    rw [expectOp_genSu2_of_diag (le_refl 1) r (x₀ : ℂ) (genThird 1)
        (fun k ↦ (k : ℂ) - (1 : ℂ) / 2)
        (fun j ↦ by simp [genThird_def, schwingerThird_apply]),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc0, hc1, hznorm, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one]
    push_cast; ring
  have hvar :
      su2VarX1 1 (genSu2CoherentState 1 r (x₀ : ℂ)) =
        (1 - c ^ 2 * x₀ ^ 2) ^ 2 / (4 * (normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) ^ 2) := by
    rw [su2VarX1_eq]
    have hlin : expectOp 1 (genMinus 1 + genPlus 1) (genSu2CoherentState 1 r (x₀ : ℂ)) =
        ((2 * c * x₀ / normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
      simp only [expectOp_def, LinearMap.add_apply, inner_add_right]
      rw [← expectOp_def, ← expectOp_def, hexp_km, hexp_kp]; push_cast; ring
    rw [hexp_kpkm, hexp_k3, hexp_kp2, hlin, hznorm]
    norm_cast
    have hM' : normConstM 1 r (x₀ ^ 2) = 1 + c ^ 2 * x₀ ^ 2 := by rw [hznorm] at hM; exact hM
    have hMpos' : 0 < normConstM 1 r (x₀ ^ 2) := by rw [hznorm] at hMpos; exact hMpos
    field_simp [hMpos'.ne']
    rw [hM']; ring
  have hhalf :
      |(expectOp 1 (genThird 1) (genSu2CoherentState 1 r (x₀ : ℂ))).re| / 2 =
        |1 - c ^ 2 * x₀ ^ 2| / (4 * normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) := by
    rw [hexp_k3, Complex.ofReal_re, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hMpos, abs_sub_comm]; ring
  have hdiff_ne : 1 - c ^ 2 * x₀ ^ 2 ≠ 0 := by
    intro h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination -h0 : (c * x₀) ^ 2 = 1 ^ 2) with
      hpos | hneg
    · exact hnode hpos
    · linarith [mul_pos hc_pos hx₀]
  have habs_pos : 0 < |1 - c ^ 2 * x₀ ^ 2| := abs_pos.mpr hdiff_ne
  rw [su2Squeezing1_def]
  refine (div_lt_iff₀ (by rw [hhalf]; positivity)).mpr ?_
  rw [zero_mul, hvar, hhalf, sub_lt_zero, ← sq_abs (1 - c ^ 2 * x₀ ^ 2)]
  have hlt : |1 - c ^ 2 * x₀ ^ 2| < normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2) := by
    rw [hM, abs_lt]; constructor <;> nlinarith [mul_pos hc_pos hx₀]
  have h1 : |1 - c ^ 2 * x₀ ^ 2| ^ 2 / (4 * (normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) ^ 2) <
      (|1 - c ^ 2 * x₀ ^ 2| * normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) /
        (4 * (normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) ^ 2) := by rw [sq]; gcongr
  have h2 :
      (|1 - c ^ 2 * x₀ ^ 2| * normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) /
          (4 * (normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) ^ 2) =
        |1 - c ^ 2 * x₀ ^ 2| / (4 * normConstM 1 r (‖(x₀ : ℂ)‖ ^ 2)) := by field_simp [hMpos.ne']
  linarith

/-! ### 3. Counterexamples for Eq. (31) and Compiled Eq. (58) [Intended 32b, 32d] -/

/-- Concrete counterexample at `n = 1`, `r = 1`, `z = I` showing that the literal Eq. (31) formula
for `⟨(ΔX₂)²⟩` (with `- ⟨K₋ - K₊⟩²` instead of `+ ⟨K₋ - K₊⟩²`) evaluates to `1 / 2`, whereas the
true variance `su2VarX2 1 |I⟩₁` vanishes. -/
theorem eq31_X2_literal_sign_counterexample :
    let ψ := genSu2CoherentState 1 1 Complex.I
    su2VarX2 1 ψ = 0 ∧
      ((2 * expectOp 1 (genPlus 1 ∘ₗ genMinus 1) ψ - 2 * expectOp 1 (genThird 1) ψ -
        expectOp 1 (genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1) ψ -
        (expectOp 1 (genMinus 1 - genPlus 1) ψ) ^ 2) / 4).re = 1 / 2 ∧
      su2VarX2 1 ψ ≠
        ((2 * expectOp 1 (genPlus 1 ∘ₗ genMinus 1) ψ - 2 * expectOp 1 (genThird 1) ψ -
          expectOp 1 (genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1) ψ -
          (expectOp 1 (genMinus 1 - genPlus 1) ψ) ^ 2) / 4).re := by
  dsimp only
  set ψ := genSu2CoherentState 1 1 Complex.I
  have hnormI : ‖Complex.I‖ ^ 2 = 1 := by simp
  have hc0 : genCoherentCoeff 1 1 0 = 1 := by simp [genCoherentCoeff_def, pochhammerRatio_def]
  have hc1 : genCoherentCoeff 1 1 1 = 1 := by simp [genCoherentCoeff_def, pochhammerRatio_def]
  have hM : normConstM 1 1 1 = 2 := by
    rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]; norm_num
  have hF1 : Hypergeometric.generalized ![1 - ((1 : ℕ) : ℝ)] (lowerParamsKPlus 1 1) (-1) = 1 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 0) (i₀ := 0) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def]
  have hF2 :
      Hypergeometric.generalized ![1 - ((1 : ℕ) : ℝ), 1 - ((1 : ℕ) : ℝ)]
        (Fin.cons (-((1 : ℕ) : ℝ)) (lowerParamsM (1 + 1) 1)) (-1) = 1 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 0) (i₀ := 0) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def]
  have hexp_kp : expectOp 1 (genPlus 1) ψ = (-Complex.I) / 2 := by
    have h := expect_genPlus_eq (n := 1) (r := 1) (le_refl 1) (le_refl 1) Complex.I
    simp only [hnormI, hF1, hM, Nat.reduceAdd, Nat.reduceSub, RCLike.star_def,
      Complex.conj_I] at h
    have h' : expectOp 1 (genPlus 1) ψ = (1 / 2 : ℂ) * -Complex.I := by simpa [ψ] using h
    rw [h']; ring
  have hexp_km : expectOp 1 (genMinus 1) ψ = Complex.I / 2 := by
    have hconj : expectOp 1 (genMinus 1) ψ = (starRingEnd ℂ) (expectOp 1 (genPlus 1) ψ) := by
      simp only [expectOp_def, genMinus_def, genPlus_def]
      rw [← inner_schwingerPlus_left, inner_conj_symm]
    rw [hconj, hexp_kp, map_div₀, map_neg, Complex.conj_I, map_ofNat, neg_neg]
  have hexp_diff : expectOp 1 (genMinus 1 - genPlus 1) ψ = Complex.I := by
    simp only [expectOp_def, LinearMap.sub_apply, inner_sub_right]
    rw [← expectOp_def, ← expectOp_def, hexp_km, hexp_kp]; ring
  have hexp_kp2 : expectOp 1 (genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1) ψ = 0 := by
    have h0 : genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1 = 0 := by
      ext u j; fin_cases j <;> simp [genPlus_def, genMinus_def, schwingerPlus_apply,
        schwingerMinus_apply]
    simp [expectOp_def, h0]
  have hexp_kpkm : expectOp 1 (genPlus 1 ∘ₗ genMinus 1) ψ = 1 / 2 := by
    have h := expect_genPlus_genMinus_eq (n := 1) (r := 1) (le_refl 1) (le_refl 1) Complex.I
    simp only [hnormI, hF2, hM, Nat.reduceAdd, Nat.reduceSub, mul_one] at h
    simpa [ψ] using h
  have hexp_k3 : expectOp 1 (genThird 1) ψ = 0 := by
    rw [expectOp_genSu2_of_diag (le_refl 1) 1 Complex.I (genThird 1)
        (fun k ↦ (k : ℂ) - (1 : ℂ) / 2)
        (fun j ↦ by simp [genThird_def, schwingerThird_apply]),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc0, hc1, hnormI, hM, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one]
    norm_num
  have hvar : su2VarX2 1 ψ = 0 := by
    rw [su2VarX2_eq, hexp_kpkm, hexp_k3, hexp_kp2, hexp_diff, Complex.I_sq]; norm_num
  have hlit :
      ((2 * expectOp 1 (genPlus 1 ∘ₗ genMinus 1) ψ - 2 * expectOp 1 (genThird 1) ψ -
        expectOp 1 (genPlus 1 ∘ₗ genPlus 1 + genMinus 1 ∘ₗ genMinus 1) ψ -
        (expectOp 1 (genMinus 1 - genPlus 1) ψ) ^ 2) / 4).re = 1 / 2 := by
    rw [hexp_kpkm, hexp_k3, hexp_kp2, hexp_diff, Complex.I_sq]; norm_num
  exact ⟨hvar, hlit, by rw [hvar, hlit]; norm_num⟩

/-- Concrete counterexample at `n = 3`, `r = 2`, `z = 1` showing that the literal ellipsis in
compiled Eq. (58), second line [intended Eq. 32b] (`[n, n, ..., n+r-1, n+r-1]`, length `2r = 4`,
i.e. `![3, 3, 4, 4]`) disagrees with `Re ⟨K₊²⟩₂`, which instead matches the `2r + 2 = 6`-parameter
denominator `![3, 3, 4, 4, 5, 5]`. -/
theorem eq32b_literal_lower_params_counterexample :
    (expectOp 3 (genPlus 3 ∘ₗ genPlus 3) (genSu2CoherentState 3 2 1)).re =
        (((3 : ℝ) - 1) / ((3 : ℝ) + (2 : ℝ) - 1) *
          (Real.Gamma ((3 + 1 : ℕ) : ℝ) / Real.Gamma ((3 + 2 - 1 : ℕ) : ℝ)) ^ 2 *
          Hypergeometric.generalized ![-1, 3, 4, 4, 5] ![3, 3, 4, 4, 5, 5] (-1) /
          normConstM 3 2 1) ∧
      (expectOp 3 (genPlus 3 ∘ₗ genPlus 3) (genSu2CoherentState 3 2 1)).re ≠
        (((3 : ℝ) - 1) / ((3 : ℝ) + (2 : ℝ) - 1) *
          (Real.Gamma ((3 + 1 : ℕ) : ℝ) / Real.Gamma ((3 + 2 - 1 : ℕ) : ℝ)) ^ 2 *
          Hypergeometric.generalized ![-1, 3, 4, 4, 5] ![3, 3, 4, 4] (-1) /
          normConstM 3 2 1) := by
  have hF_true :
      Hypergeometric.generalized ![2 - (3 : ℝ)] (lowerParamsKPlusSq 3 2) (-1) = 16 / 15 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, lowerParamsKPlusSq_apply]
    norm_num
  have hF_2r2 :
      Hypergeometric.generalized ![(-1 : ℝ), 3, 4, 4, 5] ![3, 3, 4, 4, 5, 5] (-1) = 16 / 15 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_six]
    norm_num
  have hF_2r :
      Hypergeometric.generalized ![(-1 : ℝ), 3, 4, 4, 5] ![3, 3, 4, 4] (-1) = 8 / 3 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_four]
    norm_num
  have hexp := congrArg Complex.re
    (expect_genPlus_sq_eq (n := 3) (r := 2) (by omega) (by omega) 1)
  simp only [norm_one, one_pow, RCLike.star_def, map_one, mul_one, Complex.ofReal_re,
    Nat.cast_ofNat] at hexp
  have hG4 : Real.Gamma ((3 + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < ((3 + 1 : ℕ) : ℝ))).ne'
  have hMpos : 0 < normConstM 3 2 1 := normConstM_pos (by omega) 2 (by norm_num)
  refine ⟨by rw [hexp, hF_true, hF_2r2], ?_⟩
  rw [hexp, hF_true, hF_2r]
  intro heq
  have hnum := (div_left_inj₀ hMpos.ne').mp heq
  have hGdiv : Real.Gamma ((3 + 1 : ℕ) : ℝ) / Real.Gamma ((3 + 2 - 1 : ℕ) : ℝ) = 1 := by
    simpa [Nat.reduceAdd, Nat.reduceSub] using div_self hG4
  rw [hGdiv] at hnum
  norm_num at hnum

/-- Concrete counterexample at even `n = 2`, `r = 1`, `z = 1` showing that `Re ⟨K₃⟩₁ = 0`,
whereas the literal hypergeometric formula in compiled Eq. (58), fourth line [intended Eq. 32d]
evaluates to `-1 / 4` because the lower parameter `-n / 2 = -1` introduces a pole `(-1)₂ = 0` that
drops the `k = 2` term. -/
theorem eq32d_even_n_pole_counterexample :
    (expectOp 2 (genThird 2) (genSu2CoherentState 2 1 1)).re = 0 ∧
      (-((2 : ℝ) / 2) *
        Hypergeometric.generalized ![-2, 1 - (2 : ℝ) / 2]
          (Fin.cons (-(2 : ℝ) / 2) (lowerParamsM 2 1)) (-1) /
        normConstM 2 1 1) = -(1 / 4 : ℝ) ∧
      (expectOp 2 (genThird 2) (genSu2CoherentState 2 1 1)).re ≠
        (-((2 : ℝ) / 2) *
          Hypergeometric.generalized ![-2, 1 - (2 : ℝ) / 2]
            (Fin.cons (-(2 : ℝ) / 2) (lowerParamsM 2 1)) (-1) /
          normConstM 2 1 1) := by
  have hc0 : genCoherentCoeff 2 1 0 = 1 := by simp [genCoherentCoeff_def, pochhammerRatio_def]
  have hc1 : genCoherentCoeff 2 1 1 = Real.sqrt 2 := by
    simp [genCoherentCoeff_def, pochhammerRatio_def]
  have hc2 : genCoherentCoeff 2 1 2 = 1 := by simp [genCoherentCoeff_def, pochhammerRatio_def]
  have hM : normConstM 2 1 1 = 4 := by
    rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2]
    norm_num
  have hk3 : (expectOp 2 (genThird 2) (genSu2CoherentState 2 1 1)).re = 0 := by
    have h := expectOp_genSu2_of_diag (by omega : 1 ≤ 2) 1 1 (genThird 2)
      (fun k ↦ (k : ℂ) - (2 : ℂ) / 2)
      (fun j ↦ by simp [genThird_def, schwingerThird_apply])
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [hc0, hc1, hc2, norm_one, one_pow, hM, pow_zero, pow_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at h
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsq] at h
    have hre := congrArg Complex.re h
    norm_num at hre
    exact hre
  have hF :
      Hypergeometric.generalized ![-2, 1 - (2 : ℝ) / 2]
        (Fin.cons (-(2 : ℝ) / 2) (lowerParamsM 2 1)) (-1) = 1 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 0) (i₀ := 1) _ _ (by norm_num),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_one]
    simp [Hypergeometric.generalizedCoeff_def]
  have hlit :
      (-((2 : ℝ) / 2) *
        Hypergeometric.generalized ![-2, 1 - (2 : ℝ) / 2]
          (Fin.cons (-(2 : ℝ) / 2) (lowerParamsM 2 1)) (-1) /
        normConstM 2 1 1) = -(1 / 4 : ℝ) := by
    rw [hF, hM]; norm_num
  exact ⟨hk3, hlit, by rw [hk3, hlit]; norm_num⟩

end

end

end Papers.arxiv_1404_3838
