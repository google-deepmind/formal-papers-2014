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
import Papers.arxiv_1404_3838.Su2Squeezing

/-!
# Photon Statistics (Mandel Parameters) & Anti-Correlation (`arXiv:1404.3838v1`, Section 4)

Formalization of Section 4, Part 3 (`Text.TEX:604-696`, compiled Eqs. 59–63 [intended Eqs. 33–37])
for generalized `su(2)` coherent states `|z⟩ᵣ`:
* Mode-`a` photon number moments `⟨Nₐ⟩ᵣ = n - ⟨N_b⟩ᵣ` and `⟨Nₐ²⟩ᵣ = ⟨N_b²⟩ᵣ - 2n⟨N_b⟩ᵣ + n²`
  (compiled Eq. 60 [intended Eqs. 34c–d]).
* Sub-Poissonian photon statistics `Qₐ^(r) < 0` and `Q_b^(r) < 0` for all `1 ≤ n`, `1 ≤ r`, and
  `z ≠ 0` (compiled Eq. 59 [intended Eq. 33]), together with the boundary value `Qₐ^(r)(0) = -1`
  (`Text.TEX:654`).
* Cross-mode photon number expectation `⟨N_b Nₐ⟩ᵣ = n⟨N_b⟩ᵣ - ⟨N_b²⟩ᵣ`
  (compiled Eq. 62 [intended Eq. 36]) and strict mode anti-correlation `Gᵣ^(2) < 1` for `1 ≤ n`,
  `1 ≤ r`, and `z ≠ 0` (compiled Eqs. 61, 63 [intended Eqs. 35, 37]).
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson Finset Polynomial

noncomputable section

public section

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
  have hm_pos : (0 : ℝ) < ((n + l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + l - 1)
  have hcast : ((n + k + l - 1 : ℕ) : ℝ) = ((n + l - 1 : ℕ) : ℝ) + (k : ℝ) := by
    rw [show n + k + l - 1 = (n + l - 1) + k by omega, Nat.cast_add]
  rw [hcast, real_gamma_add_nat_eq_mul_ascPochhammer hm_pos k,
    div_mul_cancel_left₀ (Real.Gamma_pos_of_pos hm_pos).ne']

private theorem pochhammerRatio_pos {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) : 0 < pochhammerRatio n r k := by
  rw [pochhammerRatio_eq_inv_prod hn]
  refine inv_pos.mpr (Finset.prod_pos fun l hl ↦ ?_)
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  exact ascPochhammer_pos k _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < n + l)))

private theorem genCoherentCoeff_pos {n k : ℕ} (hn : 1 ≤ n) (_hk : k ≤ n) (r : ℕ) :
    0 < genCoherentCoeff n r k := by
  rw [genCoherentCoeff_def]
  exact mul_pos (pochhammerRatio_pos hn r k) (Real.sqrt_pos.mpr (div_pos
    (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))))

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

private theorem inner_genSu2_diag {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) (j : Fin (n + 1)) :
    ⟪genSu2CoherentState n r z j, genSu2CoherentState n r z j⟫_ℂ =
      ((normConstM n r (‖z‖ ^ 2) : ℝ)⁻¹ : ℂ) *
        (((genCoherentCoeff n r j.1) ^ 2 * (‖z‖ ^ 2) ^ j.1 : ℝ) : ℂ) := by
  have hMsq := normConstM_rpow_neg_half_sq (r := r) hn (‖z‖ ^ 2) (sq_nonneg _)
  simp only [genSu2CoherentState_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_pow]
  have hz : (starRingEnd ℂ) z ^ j.1 * z ^ j.1 = (((‖z‖ ^ 2) ^ j.1 : ℝ) : ℂ) := by
    rw [← mul_pow, mul_comm ((starRingEnd ℂ) z), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow]
  calc
    _ = ((((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((starRingEnd ℂ) z ^ j.1 * z ^ j.1) * (((genCoherentCoeff n r j.1) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hMsq, hz]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring

private theorem norm_genSu2CoherentState {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) :
    ‖genSu2CoherentState n r z‖ = 1 := by
  have hMpos : 0 < normConstM n r (‖z‖ ^ 2) := normConstM_pos hn r (sq_nonneg _)
  have hinner : ⟪genSu2CoherentState n r z, genSu2CoherentState n r z⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    simp_rw [inner_genSu2_diag hn r z, ← Finset.mul_sum]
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
    intro j; rw [hT, ← smul_eq_mul, inner_smul_right, inner_genSu2_diag hn r z j]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (((genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k : ℝ) : ℂ) * d k)]

/-- Mode-`a` mean photon number `⟨Nₐ⟩ᵣ = n - ⟨N_b⟩ᵣ` (compiled Eq. 60, third line
[intended Eq. 34c]). -/
theorem expect_numA_eq {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (z : ℂ) :
    expectOp n (numA n) (genSu2CoherentState n r z) =
      (n : ℂ) - expectOp n (numB n) (genSu2CoherentState n r z) := by
  have hop : numA n = (n : ℂ) • LinearMap.id - numB n := by
    rw [numA_def, numB_def]
    exact eq_sub_of_add_eq (numberA_add_numberB n)
  have hnorm1 : ⟪genSu2CoherentState n r z, genSu2CoherentState n r z⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_genSu2CoherentState hn r z]; norm_num
  simp only [expectOp_def, hop, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, hnorm1, mul_one]

/-- Mode-`a` second moment `⟨Nₐ²⟩ᵣ = ⟨N_b²⟩ᵣ - 2n⟨N_b⟩ᵣ + n²` (compiled Eq. 60, fourth line
[intended Eq. 34d]). -/
theorem expect_numA_sq_eq {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (z : ℂ) :
    expectOp n (numA n ∘ₗ numA n) (genSu2CoherentState n r z) =
      expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z) -
        2 * (n : ℂ) * expectOp n (numB n) (genSu2CoherentState n r z) + (n : ℂ) ^ 2 := by
  have hop : numA n ∘ₗ numA n =
      numB n ∘ₗ numB n - (2 * (n : ℂ)) • numB n + ((n : ℂ) ^ 2) • LinearMap.id := by
    ext u j
    simp only [numA_def, numB_def, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, numberA_apply, numberB_apply, Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]; ring
  have hnorm1 : ⟪genSu2CoherentState n r z, genSu2CoherentState n r z⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_genSu2CoherentState hn r z]; norm_num
  simp only [expectOp_def, hop, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_add_right, inner_sub_right, inner_smul_right, hnorm1, mul_one]

private theorem sum_chebyshev_identity (m : ℕ) (u a b : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, u j * u k * (a j - a k) * (b j - b k) =
      2 * ((∑ k ∈ Finset.range m, u k) * (∑ k ∈ Finset.range m, u k * a k * b k) -
        (∑ k ∈ Finset.range m, u k * a k) * (∑ k ∈ Finset.range m, u k * b k)) := by
  have h1 : ∀ j k : ℕ, u j * u k * (a j - a k) * (b j - b k) =
      (u j * (u k * a k * b k) + (u j * a j * b j) * u k) -
        ((u j * a j) * (u k * b k) + (u j * b j) * (u k * a k)) := fun j k ↦ by ring
  simp_rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem chebyshev_anti_sum_le {m : ℕ} {u a b : ℕ → ℝ}
    (hu : ∀ k ∈ Finset.range m, 0 ≤ u k)
    (ha : ∀ j ∈ Finset.range m, ∀ k ∈ Finset.range m, j ≤ k → a k ≤ a j)
    (hb : ∀ j ∈ Finset.range m, ∀ k ∈ Finset.range m, j ≤ k → b j ≤ b k) :
    (∑ k ∈ Finset.range m, u k) * (∑ k ∈ Finset.range m, u k * a k * b k) ≤
      (∑ k ∈ Finset.range m, u k * a k) * (∑ k ∈ Finset.range m, u k * b k) := by
  have hnonpos :
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, u j * u k * (a j - a k) * (b j - b k) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ Finset.sum_nonpos fun k hk ↦ ?_
    have hu_jk : 0 ≤ u j * u k := mul_nonneg (hu j hj) (hu k hk)
    rw [mul_assoc]
    rcases le_total j k with hjk | hkj
    · exact mul_nonpos_of_nonneg_of_nonpos hu_jk (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (ha j hj k hk hjk)) (sub_nonpos.mpr (hb j hj k hk hjk)))
    · exact mul_nonpos_of_nonneg_of_nonpos hu_jk (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (ha k hk j hj hkj)) (sub_nonneg.mpr (hb k hk j hj hkj)))
  linarith [sum_chebyshev_identity m u a b]

private theorem prod_shift_sq_mono {n r j k : ℕ} (hjk : j ≤ k) :
    (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + j : ℕ) : ℝ) ^ 2) ≤
      ∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ) ^ 2 := by
  induction Finset.Icc 1 (r - 1) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hle : ((n + a - 1 + j : ℕ) : ℝ) ≤ ((n + a - 1 + k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hsq : ((n + a - 1 + j : ℕ) : ℝ) ^ 2 ≤ ((n + a - 1 + k : ℕ) : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((n + a - 1 + j : ℕ) : ℝ) from Nat.cast_nonneg _]
    exact mul_le_mul hsq ih (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

private theorem weight_succ_div_weight {n r k : ℕ} (hn : 1 ≤ n) (hk : k < n) {x : ℝ}
    (hx : 0 < x) :
    ((genCoherentCoeff n r (k + 1)) ^ 2 * x ^ (k + 1)) /
        ((genCoherentCoeff n r k) ^ 2 * x ^ k) =
      x * (((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
        ∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ) ^ 2 := by
  have hpoch_ratio :
      pochhammerRatio n r (k + 1) / pochhammerRatio n r k =
        (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ))⁻¹ := by
    rw [pochhammerRatio_eq_inv_prod hn, pochhammerRatio_eq_inv_prod hn, div_eq_mul_inv, inv_inv]
    have hinv :
        (∏ l ∈ Finset.Icc 1 (r - 1),
            (ascPochhammer ℝ (k + 1)).eval ((n + l - 1 : ℕ) : ℝ))⁻¹ *
          (∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ)) =
        ∏ l ∈ Finset.Icc 1 (r - 1),
          ((ascPochhammer ℝ (k + 1)).eval ((n + l - 1 : ℕ) : ℝ))⁻¹ *
            (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hinv_rhs :
        (∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ))⁻¹ =
          ∏ l ∈ Finset.Icc 1 (r - 1), (((n + l - 1 + k : ℕ) : ℝ))⁻¹ := by
      rw [Finset.prod_inv_distrib]
    rw [hinv, hinv_rhs]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hpos_p : 0 < (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ) :=
      ascPochhammer_pos k _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < n + l)))
    have hpos_d : (0 : ℝ) < ((n + l - 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [ascPochhammer_succ_eval,
      show ((n + l - 1 : ℕ) : ℝ) + (k : ℝ) = ((n + l - 1 + k : ℕ) : ℝ) by push_cast; ring]
    field_simp [hpos_p.ne', hpos_d.ne']
  have hbinom_ratio :
      ((n.factorial : ℝ) / (((n - (k + 1)).factorial * (k + 1).factorial : ℕ) : ℝ)) /
          ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) =
        ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hfac_nk : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * (((n - (k + 1)).factorial : ℝ)) := by
      conv_lhs => rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ,
        show n - (k + 1) + 1 = n - k by omega, Nat.cast_mul]
    rw [Nat.cast_mul, Nat.cast_mul, hfac_nk, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (k + 1))),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      (Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0))]
  simp only [genCoherentCoeff_def, mul_pow]
  rw [pow_succ x k, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hdiv1 :
      ((pochhammerRatio n r (k + 1)) ^ 2 *
          ((n.factorial : ℝ) / (((n - (k + 1)).factorial * (k + 1).factorial : ℕ) : ℝ)) *
          (x ^ k * x)) /
        ((pochhammerRatio n r k) ^ 2 *
          ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) * x ^ k) =
      (pochhammerRatio n r (k + 1) / pochhammerRatio n r k) ^ 2 *
        (((n.factorial : ℝ) / (((n - (k + 1)).factorial * (k + 1).factorial : ℕ) : ℝ)) /
          ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ))) * x := by
    field_simp [(ne_of_gt (pochhammerRatio_pos hn r k)), hx.ne']
  rw [hdiv1, hpoch_ratio, hbinom_ratio, inv_pow, Finset.prod_pow]; ring

private theorem expect_numB_re_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) :
    (expectOp n (numB n) (genSu2CoherentState n r z)).re =
      (∑ k ∈ Finset.range (n + 1),
          (genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k * (k : ℝ)) /
        normConstM n r (‖z‖ ^ 2) := by
  rw [expectOp_genSu2_of_diag hn r z (numB n) (fun k ↦ (k : ℂ)) (fun j ↦ by simp [numB_def])]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_inv, Complex.ofReal_re, div_eq_inv_mul]

private theorem expect_numB_sq_re_eq_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (z : ℂ) :
    (expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z)).re =
      (∑ k ∈ Finset.range (n + 1),
          (genCoherentCoeff n r k) ^ 2 * (‖z‖ ^ 2) ^ k * (k : ℝ) ^ 2) /
        normConstM n r (‖z‖ ^ 2) := by
  rw [expectOp_genSu2_of_diag hn r z (numB n ∘ₗ numB n) (fun k ↦ (k : ℂ) ^ 2)
    (fun j ↦ by simp [numB_def]; ring)]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_inv, Complex.ofReal_re, div_eq_inv_mul]

private def coherentWeight (n r k : ℕ) (x : ℝ) : ℝ :=
  (genCoherentCoeff n r k) ^ 2 * x ^ k

private theorem coherentWeight_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (r : ℕ) {x : ℝ}
    (hx : 0 < x) : 0 < coherentWeight n r k x :=
  mul_pos (sq_pos_of_pos (genCoherentCoeff_pos hn hk r)) (pow_pos hx k)

private theorem expect_numB_bounds {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    0 < (expectOp n (numB n) (genSu2CoherentState n r z)).re ∧
      (expectOp n (numB n) (genSu2CoherentState n r z)).re < (n : ℝ) := by
  have hx : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hMpos : 0 < normConstM n r (‖z‖ ^ 2) := normConstM_pos hn r hx.le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [expect_numB_re_eq_sum hn r z]
  refine ⟨div_pos ?_ hMpos, (div_lt_iff₀ hMpos).mpr ?_⟩
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.zero_add, Nat.cast_one]
    have hw1 : 0 < genCoherentCoeff (m + 1) r 1 ^ 2 * (‖z‖ ^ 2) ^ 1 * (1 : ℝ) := by
      rw [mul_one]; exact coherentWeight_pos hn hn r hx
    linarith [hw1, Finset.sum_nonneg (s := Finset.range m)
      fun k _ ↦ show 0 ≤ genCoherentCoeff (m + 1) r (k + 1 + 1) ^ 2 *
        (‖z‖ ^ 2) ^ (k + 1 + 1) * ((k + 1 + 1 : ℕ) : ℝ) by positivity]
  · rw [normConstM_def, mul_comm, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        (coherentWeight_pos hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) r hx).le)
      ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.cast_zero, mul_zero]
    exact mul_pos (coherentWeight_pos hn (Nat.zero_le (m + 1)) r hx) (Nat.cast_pos.mpr hn)

/-- Sub-Poissonian photon statistics `Q_b^(r) < 0` for mode `b` for all `1 ≤ n`, `1 ≤ r`, `z ≠ 0`
(compiled Eq. 59 [intended Eq. 33]). -/
theorem mandelParamB_neg {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    mandelParamB n r z < 0 := by
  let x : ℝ := ‖z‖ ^ 2
  have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let w : ℕ → ℝ := fun k ↦ coherentWeight n r k x
  have hw_pos : ∀ k ≤ n, 0 < w k := fun k hk ↦ coherentWeight_pos hn hk r hx
  let M : ℝ := normConstM n r x
  have hMpos : 0 < M := normConstM_pos hn r hx.le
  let ρ : ℕ → ℝ := fun k ↦ if k < n then ((k + 1 : ℕ) : ℝ) * (w (k + 1) / w k) else 0
  have hρ_formula : ∀ k < n,
      ρ k = x * ((n - k : ℕ) : ℝ) /
        ∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ) ^ 2 := by
    intro k hk; simp only [ρ, hk, ↓reduceIte, w, coherentWeight, weight_succ_div_weight hn hk hx]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0))]
  have hρ_anti : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1), j ≤ k → ρ k ≤ ρ j := by
    intro j hj k hk hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · by_cases hkn : k < n
      · rw [hρ_formula j (Nat.lt_trans hlt hkn), hρ_formula k hkn]
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hx.le)
          (Finset.prod_pos fun l hl ↦ sq_pos_of_pos (show (0 : ℝ) < ((n + l - 1 + j : ℕ) : ℝ) by
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            exact_mod_cast (by omega : 0 < n + l - 1 + j)))
          (prod_shift_sq_mono hjk)
      · have hkeq : k = n := by have := Finset.mem_range.mp hk; omega
        subst hkeq
        rw [hρ_formula j (by omega)]
        simp only [ρ, lt_self_iff_false, ↓reduceIte]
        exact div_nonneg (mul_nonneg hx.le (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hstrict_sum :
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          w j * w k * (ρ j - ρ k) * ((j : ℝ) - (k : ℝ)) < 0 := by
    have hnonpos : ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1),
        w j * w k * (ρ j - ρ k) * ((j : ℝ) - (k : ℝ)) ≤ 0 := by
      intro j hj k hk
      have hwjk : 0 ≤ w j * w k := mul_nonneg
        (hw_pos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).le
        (hw_pos k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
      rw [mul_assoc]
      rcases le_total j k with hjk | hkj
      · exact mul_nonpos_of_nonneg_of_nonpos hwjk (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hρ_anti j hj k hk hjk)) (sub_nonpos.mpr (Nat.cast_le.mpr hjk)))
      · exact mul_nonpos_of_nonneg_of_nonpos hwjk (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hρ_anti k hk j hj hkj)) (sub_nonneg.mpr (Nat.cast_le.mpr hkj)))
    have h0n : w 0 * w n * (ρ 0 - ρ n) * (((0 : ℕ) : ℝ) - (n : ℝ)) < 0 := by
      have hw0 := hw_pos 0 (Nat.zero_le n)
      have hwn := hw_pos n (le_refl n)
      have hρ0 : 0 < ρ 0 := by
        rw [hρ_formula 0 hn]
        refine div_pos (mul_pos hx (Nat.cast_pos.mpr (by omega)))
          (Finset.prod_pos fun l hl ↦ sq_pos_of_pos ?_)
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        exact Nat.cast_pos.mpr (by omega)
      have hρn : ρ n = 0 := by simp [ρ]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [hρn, sub_zero, Nat.cast_zero, zero_sub, mul_neg]
      exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hw0 hwn) hρ0) hn_pos)
    have hinner :
        ∑ k ∈ Finset.range (n + 1), w 0 * w k * (ρ 0 - ρ k) * (((0 : ℕ) : ℝ) - (k : ℝ)) < 0 := by
      have heq := Finset.add_sum_erase (Finset.range (n + 1))
        (fun k ↦ w 0 * w k * (ρ 0 - ρ k) * (((0 : ℕ) : ℝ) - (k : ℝ)))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hrest : ∑ k ∈ (Finset.range (n + 1)).erase n,
          w 0 * w k * (ρ 0 - ρ k) * (((0 : ℕ) : ℝ) - (k : ℝ)) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ hnonpos 0 (Finset.mem_range.mpr (by omega)) k
          (Finset.mem_of_mem_erase hk)
      linarith
    have houter := Finset.add_sum_erase (Finset.range (n + 1))
      (fun j ↦ ∑ k ∈ Finset.range (n + 1), w j * w k * (ρ j - ρ k) * ((j : ℝ) - (k : ℝ)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have hrest_out : ∑ j ∈ (Finset.range (n + 1)).erase 0,
        ∑ k ∈ Finset.range (n + 1), w j * w k * (ρ j - ρ k) * ((j : ℝ) - (k : ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ Finset.sum_nonpos fun k hk ↦
        hnonpos j (Finset.mem_of_mem_erase hj) k hk
    linarith
  have hcheb_lt :
      (∑ k ∈ Finset.range (n + 1), w k) * (∑ k ∈ Finset.range (n + 1), w k * ρ k * (k : ℝ)) <
        (∑ k ∈ Finset.range (n + 1), w k * ρ k) * (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) := by
    linarith [sum_chebyshev_identity (n + 1) w ρ (fun k ↦ (k : ℝ))]
  have hsum_wρ :
      ∑ k ∈ Finset.range (n + 1), w k * ρ k = ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, ρ, lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [hkn, ↓reduceIte]; field_simp [(hw_pos k hkn.le).ne']
  have hsum_wρk :
      ∑ k ∈ Finset.range (n + 1), w k * ρ k * (k : ℝ) =
        ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2 -
          ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) := by
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, ρ, lt_self_iff_false, ↓reduceIte, zero_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [hkn, ↓reduceIte]; field_simp [(hw_pos k hkn.le).ne']; push_cast; ring
  have hsum_w : ∑ k ∈ Finset.range (n + 1), w k = M := (normConstM_def n r x).symm
  rw [hsum_w, hsum_wρ, hsum_wρk] at hcheb_lt
  obtain ⟨hm1_pos, _⟩ := expect_numB_bounds hn r hz
  set m1 := (expectOp n (numB n) (genSu2CoherentState n r z)).re
  set m2 := (expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z)).re
  have hm1_def : m1 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) / M :=
    expect_numB_re_eq_sum hn r z
  have hm2_def : m2 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) / M :=
    expect_numB_sq_re_eq_sum hn r z
  have hvar_lt : m2 - m1 ^ 2 < m1 := by
    rw [hm2_def, hm1_def, div_pow, sub_lt_iff_lt_add,
      ← mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hMpos)]
    have h1 : (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) / M * M ^ 2 =
        M * ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2 := by field_simp [hMpos.ne']
    have h2 : ((∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) / M +
        (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) ^ 2 / M ^ 2) * M ^ 2 =
        M * (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) +
        (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) ^ 2 := by field_simp [hMpos.ne']
    have hsq1 : (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) ^ 2 =
        (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) *
          (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) := sq _
    rw [h1, h2, hsq1]; linarith
  rw [mandelParamB_def]
  change (m2 - m1 ^ 2) / m1 - 1 < 0
  rw [sub_lt_zero, div_lt_one hm1_pos]; exact hvar_lt

/-- Sub-Poissonian photon statistics `Qₐ^(r) < 0` for mode `a` for all `1 ≤ n`, `1 ≤ r`, `z ≠ 0`
(compiled Eq. 59 [intended Eq. 33]). -/
theorem mandelParamA_neg {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    mandelParamA n r z < 0 := by
  let x : ℝ := ‖z‖ ^ 2
  have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let w : ℕ → ℝ := fun k ↦ coherentWeight n r k x
  have hw_pos : ∀ k ≤ n, 0 < w k := fun k hk ↦ coherentWeight_pos hn hk r hx
  let M : ℝ := normConstM n r x
  have hMpos : 0 < M := normConstM_pos hn r hx.le
  let σ : ℕ → ℝ := fun k ↦ ((n - k : ℕ) : ℝ) * (w k / w (k + 1))
  have hσ_formula : ∀ k < n,
      σ k = x⁻¹ * ((k + 1 : ℕ) : ℝ) *
        ∏ l ∈ Finset.Icc 1 (r - 1), ((n + l - 1 + k : ℕ) : ℝ) ^ 2 := by
    intro k hk; dsimp only [σ]; rw [← inv_div]; dsimp only [w, coherentWeight]
    rw [weight_succ_div_weight hn hk hx]
    field_simp [(Nat.cast_ne_zero.mpr (by omega : n - k ≠ 0)),
      (Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0)), hx.ne']
  have hσ_mono : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, j ≤ k → σ j ≤ σ k := by
    intro j hj k hk hjk
    rw [hσ_formula j (Finset.mem_range.mp hj), hσ_formula k (Finset.mem_range.mp hk)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (inv_nonneg.mpr hx.le))
      (prod_shift_sq_mono hjk) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hcheb := chebyshev_anti_sum_le (m := n) (u := fun k ↦ w (k + 1))
    (a := fun k ↦ ((n - k - 1 : ℕ) : ℝ)) (b := σ)
    (fun k hk ↦ (hw_pos (k + 1) (Finset.mem_range.mp hk)).le)
    (fun _ _ _ _ hjk ↦ Nat.cast_le.mpr (by omega)) hσ_mono
  have hsum_u : ∑ k ∈ Finset.range n, w (k + 1) = M - w 0 := by
    have hM := normConstM_def n r x; rw [Finset.sum_range_succ'] at hM
    change M = (∑ k ∈ Finset.range n, w (k + 1)) + w 0 at hM; linarith
  have hsum_uσ :
      ∑ k ∈ Finset.range n, w (k + 1) * σ k =
        ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [σ]; field_simp [(hw_pos (k + 1) (Finset.mem_range.mp hk)).ne']
  have hsum_ua :
      ∑ k ∈ Finset.range n, w (k + 1) * ((n - k - 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ)) - w 0 * (n : ℝ) := by
    rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
    have hsub1 : ∑ k ∈ Finset.range n, w (k + 1) * ((n - (k + 1) : ℕ) : ℝ) =
        ∑ k ∈ Finset.range n, w (k + 1) * ((n - k - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show n - (k + 1) = n - k - 1 by omega]
    rw [hsub1]; ring
  have hsum_uaσ :
      ∑ k ∈ Finset.range n, w (k + 1) * ((n - k - 1 : ℕ) : ℝ) * σ k =
        ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [σ]; field_simp [(hw_pos (k + 1) (Finset.mem_range.mp hk)).ne']
  rw [hsum_u, hsum_uσ, hsum_ua, hsum_uaσ] at hcheb
  obtain ⟨_, hb_lt⟩ := expect_numB_bounds hn r hz
  set mb1 := (expectOp n (numB n) (genSu2CoherentState n r z)).re
  set mb2 := (expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z)).re
  set ma1 := (expectOp n (numA n) (genSu2CoherentState n r z)).re
  set ma2 := (expectOp n (numA n ∘ₗ numA n) (genSu2CoherentState n r z)).re
  have hma1_eq : ma1 = (n : ℝ) - mb1 := by
    have := congrArg Complex.re (expect_numA_eq hn hr z); simpa [ma1, mb1] using this
  have hma2_eq : ma2 = mb2 - 2 * (n : ℝ) * mb1 + (n : ℝ) ^ 2 := by
    have := congrArg Complex.re (expect_numA_sq_eq hn hr z)
    simpa [ma2, mb2, mb1, ← Complex.ofReal_natCast, ← Complex.ofReal_pow] using this
  have hmb1_sum : ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) = M * mb1 := by
    have := expect_numB_re_eq_sum hn r z
    change mb1 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) / M at this
    rw [mul_comm]; exact (div_eq_iff hMpos.ne').mp this.symm
  have hmb2_sum : ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2 = M * mb2 := by
    have := expect_numB_sq_re_eq_sum hn r z
    change mb2 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) / M at this
    rw [mul_comm]; exact (div_eq_iff hMpos.ne').mp this.symm
  have hsum_w : ∑ k ∈ Finset.range (n + 1), w k = M := (normConstM_def n r x).symm
  have hsum_a_eq : ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) = M * ma1 := by
    have h1 : ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (n + 1), w k) * (n : ℝ) -
          ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [h1, hsum_w, hmb1_sum, hma1_eq]; ring
  have hsum_a2_eq :
      ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) =
        M * (ma2 - ma1) := by
    have h1 :
        ∑ k ∈ Finset.range (n + 1), w k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) =
          (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) -
            (2 * (n : ℝ) - 1) * (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) +
            ((n : ℝ) ^ 2 - (n : ℝ)) * (∑ k ∈ Finset.range (n + 1), w k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkn : k < n
      · have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hle
        have hnk1 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n - k), hnk]; norm_num
        rw [hnk, hnk1]; ring
      · have hkeq : k = n := by omega
        subst hkeq; simp; ring
    rw [h1, hmb2_sum, hmb1_sum, hsum_w, hma2_eq, hma1_eq]; ring
  rw [hsum_a_eq, hsum_a2_eq] at hcheb
  have hMw0_pos : 0 < M - w 0 := by
    rw [← hsum_u]
    exact Finset.sum_pos (fun k hk ↦ hw_pos (k + 1) (Finset.mem_range.mp hk))
      ⟨0, Finset.mem_range.mpr hn⟩
  have hw0_pos : 0 < w 0 := hw_pos 0 (Nat.zero_le n)
  have hma1_pos : 0 < ma1 := by linarith
  have hma1_lt : ma1 < (n : ℝ) := by linarith
  have hgap : (M * ma1 - w 0 * (n : ℝ)) * (M * ma1) < (M - w 0) * (M * ma1 ^ 2) := by
    nlinarith [mul_pos (mul_pos hw0_pos (sub_pos.mpr hma1_lt)) (mul_pos hMpos hma1_pos)]
  have hstrict : (M - w 0) * (M * (ma2 - ma1)) < (M - w 0) * (M * ma1 ^ 2) :=
    lt_of_le_of_lt hcheb hgap
  have hvar_lt : ma2 - ma1 < ma1 ^ 2 :=
    lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hstrict (by positivity)) hMpos.le
  rw [mandelParamA_def]
  change (ma2 - ma1 ^ 2) / ma1 - 1 < 0
  rw [sub_lt_zero, div_lt_one hma1_pos]; linarith

/-- At `z = 0`, mode `a` is in `|n, 0⟩` and achieves `Qₐ^(r)(0) = -1` (`Text.TEX:654`). -/
theorem mandelParamA_zero_eq_neg_one {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    mandelParamA n r 0 = -1 := by
  have hz0 : (‖(0 : ℂ)‖ ^ 2) = 0 := by simp
  have hc0 : genCoherentCoeff n r 0 = 1 := by
    simp only [genCoherentCoeff_def, pochhammerRatio_def, Nat.add_zero, Nat.sub_zero,
      Nat.factorial_zero, mul_one]
    have hp1 : (∏ l ∈ Finset.Icc 1 (r - 1),
        Real.Gamma ((n + l - 1 : ℕ) : ℝ) / Real.Gamma ((n + l - 1 : ℕ) : ℝ)) = 1 :=
      Finset.prod_eq_one fun l hl ↦ div_self (Real.Gamma_pos_of_pos (by
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        exact Nat.cast_pos.mpr (by omega))).ne'
    have hs1 : Real.sqrt ((n.factorial : ℝ) / (n.factorial : ℝ)) = 1 := by
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Real.sqrt_one]
    rw [hp1, hs1, mul_one]
  have hM0 : normConstM n r 0 = 1 := by
    rw [normConstM_def, Finset.sum_eq_single 0]
    · simp [hc0]
    · intro k _ hk; simp [zero_pow hk]
    · simp
  have hstate : genSu2CoherentState n r 0 = landauKet n 0 := by
    ext j
    simp only [genSu2CoherentState_apply, hz0, hM0, Real.one_rpow, Complex.ofReal_one, one_mul,
      landauKet_def, fockKet_apply]
    by_cases hj : j = 0
    · subst hj; simp [hc0]
    · simp [hj, zero_pow (fun h ↦ hj (Fin.ext h))]
  have hm1 : (expectOp n (numA n) (genSu2CoherentState n r 0)).re = (n : ℝ) := by
    rw [hstate, expectOp_def, PiLp.inner_apply, Finset.sum_eq_single 0]
    · simp [numA_def, landauKet_def, fockKet_apply]
    · intro b _ hb; simp [numA_def, landauKet_def, fockKet_apply, hb]
    · simp
  have hm2 : (expectOp n (numA n ∘ₗ numA n) (genSu2CoherentState n r 0)).re = (n : ℝ) ^ 2 := by
    rw [hstate, expectOp_def, PiLp.inner_apply, Finset.sum_eq_single 0]
    · simp [numA_def, landauKet_def, fockKet_apply, sq]
    · intro b _ hb; simp [numA_def, landauKet_def, fockKet_apply, hb]
    · simp
  rw [mandelParamA_def]
  change ((expectOp n (numA n ∘ₗ numA n) (genSu2CoherentState n r 0)).re -
      (expectOp n (numA n) (genSu2CoherentState n r 0)).re ^ 2) /
      (expectOp n (numA n) (genSu2CoherentState n r 0)).re - 1 = -1
  rw [hm1, hm2, sub_self, zero_div, zero_sub]

/-- Cross-mode photon number expectation `⟨N_b Nₐ⟩ᵣ = n⟨N_b⟩ᵣ - ⟨N_b²⟩ᵣ` (compiled Eq. 62
[intended Eq. 36]). -/
theorem expect_numB_numA_eq {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (z : ℂ) :
    expectOp n (numB n ∘ₗ numA n) (genSu2CoherentState n r z) =
      (n : ℂ) * expectOp n (numB n) (genSu2CoherentState n r z) -
        expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z) := by
  have hop : numB n ∘ₗ numA n = (n : ℂ) • numB n - numB n ∘ₗ numB n := by
    ext u j
    simp only [numA_def, numB_def, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, numberA_apply, numberB_apply,
      Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]; ring
  simp only [expectOp_def, hop, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right]

/-- Normalized cross-correlation function `Gᵣ^(2)` in terms of `⟨N_b⟩ᵣ` and `⟨N_b²⟩ᵣ`
(compiled Eq. 63 [intended Eq. 37]). -/
theorem crossCorrelationG2_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    crossCorrelationG2 n r z =
      ((n : ℝ) * (expectOp n (numB n) (genSu2CoherentState n r z)).re -
          (expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z)).re) /
        ((expectOp n (numB n) (genSu2CoherentState n r z)).re *
          ((n : ℝ) - (expectOp n (numB n) (genSu2CoherentState n r z)).re)) := by
  have hma := congrArg Complex.re (expect_numA_eq hn hr z)
  have hmab := congrArg Complex.re (expect_numB_numA_eq hn hr z)
  simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im, zero_mul,
    sub_zero] at hma hmab
  rw [crossCorrelationG2_def]
  change (expectOp n (numB n ∘ₗ numA n) (genSu2CoherentState n r z)).re /
      ((expectOp n (numB n) (genSu2CoherentState n r z)).re *
        (expectOp n (numA n) (genSu2CoherentState n r z)).re) = _
  rw [hma, hmab]

/-- Mode anti-correlation `Gᵣ^(2) < 1` for `1 ≤ n`, `1 ≤ r`, `z ≠ 0` (`Text.TEX:688-690`). -/
theorem crossCorrelationG2_lt_one {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    crossCorrelationG2 n r z < 1 := by
  obtain ⟨hb_pos, hb_lt⟩ := expect_numB_bounds hn r hz
  set mb1 := (expectOp n (numB n) (genSu2CoherentState n r z)).re
  set mb2 := (expectOp n (numB n ∘ₗ numB n) (genSu2CoherentState n r z)).re
  have hden_pos : 0 < mb1 * ((n : ℝ) - mb1) := mul_pos hb_pos (sub_pos.mpr hb_lt)
  have hvar_pos : 0 < mb2 - mb1 ^ 2 := by
    let x : ℝ := ‖z‖ ^ 2
    have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hz)
    let w : ℕ → ℝ := fun k ↦ (genCoherentCoeff n r k) ^ 2 * x ^ k
    have hw_pos : ∀ k ≤ n, 0 < w k := fun k hk ↦
      mul_pos (sq_pos_of_pos (genCoherentCoeff_pos hn hk r)) (pow_pos hx k)
    let M : ℝ := normConstM n r x
    have hMpos : 0 < M := normConstM_pos hn r hx.le
    have hdouble := sum_chebyshev_identity (n + 1) w (fun k ↦ (k : ℝ)) (fun k ↦ (k : ℝ))
    have hlhs :
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            w j * w k * ((j : ℝ) - (k : ℝ)) ^ 2 =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            w j * w k * ((j : ℝ) - (k : ℝ)) * ((j : ℝ) - (k : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs1 :
        ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) * (k : ℝ) =
          ∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← hlhs, hrhs1, ← sq] at hdouble
    have hsum_pos :
        0 < ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          w j * w k * ((j : ℝ) - (k : ℝ)) ^ 2 := by
      refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by positivity)
        ⟨0, Finset.mem_range.mpr (by omega), Finset.sum_pos'
          (fun k _ ↦ by positivity) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩⟩
      have hw0 := hw_pos 0 (Nat.zero_le n); have hw1 := hw_pos 1 hn
      simp only [Nat.cast_zero, Nat.cast_one]; nlinarith
    have hmb1_d : mb1 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) / M :=
      expect_numB_re_eq_sum hn r z
    have hmb2_d : mb2 = (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) / M :=
      expect_numB_sq_re_eq_sum hn r z
    have hdiff : mb2 - mb1 ^ 2 =
        (M * (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ) ^ 2) -
          (∑ k ∈ Finset.range (n + 1), w k * (k : ℝ)) ^ 2) / M ^ 2 := by
      rw [hmb2_d, hmb1_d]; field_simp [hMpos.ne']
    rw [hdiff, div_pos_iff_of_pos_right (sq_pos_of_pos hMpos)]
    have hsum_w : ∑ k ∈ Finset.range (n + 1), w k = M := (normConstM_def n r x).symm
    rw [hsum_w] at hdouble
    linarith
  rw [crossCorrelationG2_eq hn hr z]
  change ((n : ℝ) * mb1 - mb2) / (mb1 * ((n : ℝ) - mb1)) < 1
  rw [div_lt_one hden_pos]; nlinarith

end

end

end Papers.arxiv_1404_3838
