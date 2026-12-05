module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the strong
   convergence of two-dimensional Walsh-Fourier series", arXiv:1410.7634 (v1),
   https://arxiv.org/abs/1410.7634v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7634.AtomBounds
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Theorem G (Goginava--Gogoladze Strong Convergence) for `arXiv:1410.7634v1`

Formalizes Theorem G (Eq. (6)) from George Tephnadze, *A note on the strong convergence of
two-dimensional Walsh-Fourier series* (`arXiv:1410.7634v1`), showing that there exists an absolute
constant `c > 0` such that every `f ∈ H_1(G^2)` satisfies
`∑' n, ‖S_{n+1, n+1} f‖_1 / ((n + 1) * (log (n + 2))^2) ≤ c * ‖f‖_{H_1}`,
along with the non-vacuity check `goginava_gogoladze_constOne_nonvacuous`.

## Main declarations

- `goginava_gogoladze`: uniform Goginava--Gogoladze strong-convergence inequality on `H_1(G²)`.
- `goginava_gogoladze_constOne_nonvacuous`: joint non-vacuity check on `fun _ ↦ 1`.

## Source correspondence

Corresponds to `main.tex` (L223--228, Eq. (6)).
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1410_7634

private noncomputable def termH (f : WalshGroup × WalshGroup → ℂ) (n : ℕ) : ℝ :=
  (∫ p, ‖partialSum2D (n + 1) (n + 1) f p‖ ∂walshHaar2) / logWeight (n + 1)

private lemma termH_nonneg (f : WalshGroup × WalshGroup → ℂ) (n : ℕ) : 0 ≤ termH f n :=
  div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (logWeight_pos (Nat.succ_pos n)).le

private lemma goginava_gogoladze_summable {f : WalshGroup × WalshGroup → ℂ}
    (hf : MemHardy2D 1 f) : Summable (termH f) := by
  obtain ⟨a, μ, _, _, ha, hμ_sum, _, hrecon⟩ :=
    Vilenkin.exists_atomicDecomp2D_one walshBase_ge_two walshBase_isBounded
      (by rw [← memHardy2D_def]; exact hf)
  obtain ⟨C_atom, _, hC_atom⟩ := exists_const_forall_isPAtom2D
  have hM_bound : ∀ n : ℕ, ENNReal.ofReal (termH f n) ≤
      ∑' k : ℕ, ‖μ k‖ₑ * ENNReal.ofReal (termH (a k) n) := fun n ↦ by
    let M := n + 1
    have hsum_k : ∀ p, Summable fun k ↦ ‖μ k‖ * ‖partialSum2D M M (a k) p‖ := fun p ↦
      (hμ_sum.mul_right ((M : ℝ) * (M : ℝ))).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦
          mul_le_mul_of_nonneg_left ((norm_partialSum2D_le_of_integral_norm_le M M p).trans
            (mul_le_of_le_one_right (by positivity)
              (by rw [walshHaar2_def]; exact (ha k).integral_norm_le_one))) (norm_nonneg _)
    have hpt : ∀ p, ‖partialSum2D M M f p‖ₑ ≤ ∑' k : ℕ, ‖μ k‖ₑ * ‖partialSum2D M M (a k) p‖ₑ :=
      fun p ↦ by
        have hnorm : ‖partialSum2D M M f p‖ ≤ ∑' k, ‖μ k‖ * ‖partialSum2D M M (a k) p‖ := by
          rw [show partialSum2D M M f p = ∑' k, μ k * partialSum2D M M (a k) p by
            simpa only [partialSum2D_def] using hrecon M M p]
          exact (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hsum_k p)).trans_eq
            (by simp_rw [norm_mul])
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (hsum_k p)]
        simp_rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    have ha_int : ∀ k, Integrable (partialSum2D M M (a k)) walshHaar2 :=
      fun k ↦ integrable_partialSum2D M M (a k)
    have hint_le : ENNReal.ofReal (∫ p, ‖partialSum2D M M f p‖ ∂walshHaar2) ≤
        ∑' k, ‖μ k‖ₑ * ENNReal.ofReal (∫ p, ‖partialSum2D M M (a k) p‖ ∂walshHaar2) :=
      calc ENNReal.ofReal (∫ p, ‖partialSum2D M M f p‖ ∂walshHaar2)
          = ∫⁻ p, ‖partialSum2D M M f p‖ₑ ∂walshHaar2 :=
            ofReal_integral_norm_eq_lintegral_eNorm (integrable_partialSum2D M M f)
        _ ≤ ∫⁻ p, ∑' k, ‖μ k‖ₑ * ‖partialSum2D M M (a k) p‖ₑ ∂walshHaar2 := lintegral_mono hpt
        _ = ∑' k, ∫⁻ p, ‖μ k‖ₑ * ‖partialSum2D M M (a k) p‖ₑ ∂walshHaar2 :=
            lintegral_tsum fun k ↦ ((ha_int k).aestronglyMeasurable.eNorm).const_mul _
        _ = ∑' k, ‖μ k‖ₑ * ENNReal.ofReal (∫ p, ‖partialSum2D M M (a k) p‖ ∂walshHaar2) :=
            tsum_congr fun k ↦ by
              rw [lintegral_const_mul' _ _ eNorm_ne_top,
                ← ofReal_integral_norm_eq_lintegral_eNorm (ha_int k)]
    dsimp only [termH]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ENNReal.ofReal (∫ p, ‖partialSum2D M M f p‖ ∂walshHaar2) * ENNReal.ofReal (logWeight M)⁻¹
        ≤ (∑' k, ‖μ k‖ₑ * ENNReal.ofReal (∫ p, ‖partialSum2D M M (a k) p‖ ∂walshHaar2)) *
            ENNReal.ofReal (logWeight M)⁻¹ := mul_le_mul_of_nonneg_right hint_le (by positivity)
      _ = ∑' k, ‖μ k‖ₑ * ENNReal.ofReal
            ((∫ p, ‖partialSum2D M M (a k) p‖ ∂walshHaar2) / logWeight M) := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun k ↦ by
            rw [mul_assoc, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _),
              ← div_eq_mul_inv]
  have htsum_lt : ∑' n : ℕ, ENNReal.ofReal (termH f n) < ⊤ :=
    calc ∑' n : ℕ, ENNReal.ofReal (termH f n)
        ≤ ∑' n : ℕ, ∑' k : ℕ, ‖μ k‖ₑ * ENNReal.ofReal (termH (a k) n) := tsum_le_tsum hM_bound
      _ = ∑' k : ℕ, ∑' n : ℕ, ‖μ k‖ₑ * ENNReal.ofReal (termH (a k) n) := tsum_comm
      _ = ∑' k : ℕ, ‖μ k‖ₑ * ∑' n : ℕ, ENNReal.ofReal (termH (a k) n) :=
          tsum_congr fun k ↦ ENNReal.tsum_mul_left
      _ ≤ ∑' k : ℕ, ‖μ k‖ₑ * ENNReal.ofReal C_atom := tsum_le_tsum fun k ↦
          mul_le_mul_of_nonneg_left (by
            obtain ⟨hs_k, hle_k⟩ := hC_atom (a k) (ha k)
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ termH_nonneg (a k) n) hs_k]
            exact ENNReal.ofReal_le_ofReal hle_k) (by positivity)
      _ = (∑' k : ℕ, ‖μ k‖ₑ) * ENNReal.ofReal C_atom := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (by
          have hne := hμ_sum.tsum_ofReal_ne_top; simp_rw [ofReal_norm] at hne; exact hne))
          ENNReal.ofReal_lt_top
  let g_nn : ℕ → ℝ≥0 := fun n ↦ ⟨termH f n, termH_nonneg f n⟩
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1
    (by simpa only [g_nn, ENNReal.ofReal_eq_coe_nnreal (termH_nonneg f _)] using htsum_lt.ne))

private lemma partialSum2D_finsetSum {m M N : ℕ} (c : Fin m → ℂ)
    (h : Fin m → WalshGroup × WalshGroup → ℂ) (hh : ∀ k, Integrable (h k) walshHaar2)
    (q : WalshGroup × WalshGroup) :
    partialSum2D M N (fun p ↦ ∑ k : Fin m, c k * h k p) q =
      ∑ k : Fin m, c k * partialSum2D M N (h k) q := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [partialSum2D_def, Vilenkin.partialSum2D_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [show (fun _ : WalshGroup × WalshGroup ↦ (0 : ℂ)) = 0 from rfl,
        Vilenkin.fourierCoeff2D_zero, zero_mul]
  | succ m ih =>
    have hf : Integrable (fun p ↦ ∑ k : Fin m, c k.castSucc * h k.castSucc p) walshHaar2 :=
      integrable_finsetSum _ fun k _ ↦ (hh _).const_mul _
    have hg : Integrable (c (Fin.last m) • h (Fin.last m)) walshHaar2 := (hh _).const_mul _
    have heq : (fun p ↦ ∑ k : Fin (m + 1), c k * h k p) =
        (fun p ↦ ∑ k : Fin m, c k.castSucc * h k.castSucc p) + c (Fin.last m) • h (Fin.last m) :=
      funext fun p ↦ by simp [Fin.sum_univ_castSucc]
    rw [heq, partialSum2D_def, Vilenkin.partialSum2D_add walshBase_ge_two M N
      (by rw [← walshHaar2_def]; exact hf) (by rw [← walshHaar2_def]; exact hg),
      ← partialSum2D_def, ← partialSum2D_def, ih (fun k ↦ c k.castSucc) (fun k ↦ h k.castSucc)
      (fun k ↦ hh _), partialSum2D_smul, Fin.sum_univ_castSucc]

private lemma memHardy2D_tsum_of_summable {α : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : Summable α) {h : ℕ → WalshGroup × WalshGroup → ℂ}
    (hh_mem : ∀ k, MemHardy2D 1 (h k)) (hh_norm : ∀ k, hardyNorm2D 1 (h k) = 1) :
    let F : WalshGroup × WalshGroup → ℂ := fun p ↦ ∑' k, (α k : ℂ) * h k p
    MemHardy2D 1 F ∧
      ∀ M N q, partialSum2D M N F q = ∑' k, (α k : ℂ) * partialSum2D M N (h k) q := by
  intro F
  let g : ℕ → WalshGroup × WalshGroup → ℂ := fun k p ↦ (α k : ℂ) * h k p
  have hg_int : ∀ k, Integrable (g k) walshHaar2 := fun k ↦
    (memHardy2D_integrable (hh_mem k)).const_mul (α k : ℂ)
  have hh_l1 : ∀ k, ∫ p, ‖h k p‖ ∂walshHaar2 ≤ 1 := fun k ↦
    (integral_norm_le_hardyNorm2D_one (hh_mem k)).trans_eq (hh_norm k)
  have hg_int_norm : ∀ k, ∫ p, ‖g k p‖ ∂walshHaar2 ≤ α k := fun k ↦ by
    have h1 : ∫ p, ‖g k p‖ ∂walshHaar2 = α k * ∫ p, ‖h k p‖ ∂walshHaar2 := by
      simp_rw [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα_nn k)]
      exact integral_const_mul _ _
    rw [h1]; exact mul_le_of_le_one_right (hα_nn k) (hh_l1 k)
  have hg_sum : Summable fun k ↦ ∫ p, ‖g k p‖ ∂walshHaar2 :=
    hα_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_int_norm
  have hnorm_sum : ∑' k, eLpNorm (g k) 1 walshHaar2 ≠ ∞ := by
    simp_rw [fun k ↦ eLpNorm_one_eq_lintegral_eNorm (hg_int k).aestronglyMeasurable,
      ← fun k ↦ ofReal_integral_norm_eq_lintegral_eNorm (hg_int k)]
    exact hg_sum.tsum_ofReal_ne_top
  have hae_summable : ∀ᵐ p ∂walshHaar2, Summable fun k ↦ ‖g k p‖ :=
    MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top (μ := walshHaar2) le_rfl hnorm_sum
  have hF_meas : AEStronglyMeasurable F walshHaar2 :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        (hg_int k).aestronglyMeasurable)
      (hae_summable.mono fun p hp ↦ (Summable.of_norm hp).tendsto_sum_tsum_nat)
  have hF_fin : HasFiniteIntegral F walshHaar2 := by
    rw [hasFiniteIntegral_iff_norm]
    have hpt_ae : ∀ᵐ p ∂walshHaar2, ‖F p‖ₑ ≤ ∑' k, ‖g k p‖ₑ :=
      hae_summable.mono fun p hp ↦ by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hp)).trans_eq ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hp]; simp_rw [ofReal_norm]
    have hlt : ∫⁻ p, ‖F p‖ₑ ∂walshHaar2 < ⊤ :=
      (lintegral_mono_ae hpt_ae).trans_lt (by
        rw [lintegral_tsum fun k ↦ (hg_int k).aestronglyMeasurable.eNorm, tsum_congr fun k ↦
          (eLpNorm_one_eq_lintegral_eNorm (hg_int k).aestronglyMeasurable).symm]
        exact lt_top_iff_ne_top.2 hnorm_sum)
    simpa only [← ofReal_norm] using hlt
  have hF_int : Integrable F walshHaar2 := ⟨hF_meas, hF_fin⟩
  have hfc_eq : ∀ i j, walshCoeff2D F i j = ∑' k, (α k : ℂ) * walshCoeff2D (h k) i j :=
    fun i j ↦ by
      rw [walshCoeff2D_def, Vilenkin.fourierCoeff2D_tsum walshBase_ge_two
        (fun k ↦ by rw [← walshHaar2_def]; exact hg_int k)
        (by simpa only [← walshHaar2_def] using hg_sum) i j]
      exact tsum_congr fun k ↦ by
        change Vilenkin.fourierCoeff2D walshBase walshBase_ge_two ((α k : ℂ) • h k) i j = _
        rw [Vilenkin.fourierCoeff2D_smul, walshCoeff2D_def]
  have hrecon : ∀ M N q, partialSum2D M N F q = ∑' k, (α k : ℂ) * partialSum2D M N (h k) q :=
    fun M N q ↦ by
      have hsum_fc : ∀ i j, Summable fun k ↦ (α k : ℂ) * walshCoeff2D (h k) i j := fun i j ↦
        hg_sum.of_norm_bounded fun k ↦ by
          have hle : ‖walshCoeff2D (h k) i j‖ ≤ ∫ p, ‖h k p‖ ∂walshHaar2 := by
            rw [walshCoeff2D_def, walshHaar2_def]
            exact Vilenkin.norm_fourierCoeff2D_le walshBase walshBase_ge_two (h k) i j
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq ?_
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only [g]; rw [norm_mul])
      have hsum_ij : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
          Summable fun k ↦ (α k : ℂ) * walshCoeff2D (h k) i j * (walsh i q.1 * walsh j q.2) :=
        fun i _ j _ ↦ (hsum_fc i j).mul_right _
      rw [partialSum2D_eq_sum]
      have hstep1 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
            walshCoeff2D F i j * (walsh i q.1 * walsh j q.2) =
          ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
            ∑' k, (α k : ℂ) * walshCoeff2D (h k) i j * (walsh i q.1 * walsh j q.2) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hfc_eq i j, (hsum_fc i j).tsum_mul_right]
      rw [hstep1, Finset.sum_congr rfl fun i hi ↦ (Summable.tsum_finsetSum (hsum_ij i hi)).symm,
        ← Summable.tsum_finsetSum fun i hi ↦ summable_sum fun j hj ↦ hsum_ij i hi j hj]
      refine tsum_congr fun k ↦ ?_
      rw [partialSum2D_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have heHardy : eHardyNorm2D 1 F < ⊤ := by
    rw [eHardyNorm2D_one_eq_lintegral_sup_partialSum2D hF_int]
    have hpt_sup : ∀ q, (⨆ j : ℕ, ‖partialSum2D (2 ^ j) (2 ^ j) F q‖ₑ) ≤
        ∑' k, ⨆ j' : ℕ, ‖partialSum2D (2 ^ j') (2 ^ j') (g k) q‖ₑ := fun q ↦ iSup_le fun j ↦ by
      have hsum_j : Summable fun k ↦ ‖(α k : ℂ) * partialSum2D (2 ^ j) (2 ^ j) (h k) q‖ :=
        (hα_sum.mul_right (((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ))).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα_nn k)]
            exact mul_le_mul_of_nonneg_left
              ((norm_partialSum2D_le_of_integral_norm_le (2 ^ j) (2 ^ j) q).trans
                (mul_le_of_le_one_right (by positivity) (hh_l1 k))) (hα_nn k)
      have hnorm_j : ‖partialSum2D (2 ^ j) (2 ^ j) F q‖ₑ ≤
          ∑' k, ‖partialSum2D (2 ^ j) (2 ^ j) (g k) q‖ₑ := by
        rw [← ofReal_norm, hrecon (2 ^ j) (2 ^ j) q]
        refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum_j)).trans_eq ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_j]
        exact tsum_congr fun k ↦ by
          rw [show partialSum2D (2 ^ j) (2 ^ j) (g k) q =
            (α k : ℂ) * partialSum2D (2 ^ j) (2 ^ j) (h k) q from
              partialSum2D_smul (2 ^ j) (2 ^ j) (α k : ℂ) (h k) q, ofReal_norm]
      exact hnorm_j.trans (tsum_le_tsum fun k ↦ le_iSup
        (fun j' ↦ ‖partialSum2D (2 ^ j') (2 ^ j') (g k) q‖ₑ) j)
    have he_gk : ∀ k, eHardyNorm2D 1 (g k) = ENNReal.ofReal (α k) := fun k ↦ by
      have he_hk : eHardyNorm2D 1 (h k) = 1 := by
        have hlt : eHardyNorm2D 1 (h k) ≠ ⊤ := ((memHardy2D_iff).1 (hh_mem k)).2.2.ne
        have hto : (eHardyNorm2D 1 (h k)).toReal = 1 :=
          (congrArg ENNReal.toReal (eHardyNorm2D_def 1 (h k))).trans
            (by rw [← Vilenkin.hardyNorm2D_def, ← hardyNorm2D_def, hh_norm k])
        rw [← ENNReal.ofReal_toReal hlt, hto, ENNReal.ofReal_one]
      change eHardyNorm2D 1 ((α k : ℂ) • h k) = ENNReal.ofReal (α k)
      rw [eHardyNorm2D_def, Vilenkin.eHardyNorm2D_const_smul walshBase_ge_two zero_lt_one,
        ← eHardyNorm2D_def, he_hk, mul_one, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (hα_nn k)]
    refine (lintegral_mono hpt_sup).trans_lt ?_
    rw [lintegral_tsum fun k ↦ AEMeasurable.iSup fun j' ↦
        (measurable_partialSum2D (2 ^ j') (2 ^ j') (g k)).aemeasurable.eNorm,
      tsum_congr fun k ↦ (eHardyNorm2D_one_eq_lintegral_sup_partialSum2D (hg_int k)).symm,
      tsum_congr he_gk]
    exact lt_top_iff_ne_top.2 hα_sum.tsum_ofReal_ne_top
  exact ⟨(memHardy2D_iff).2 ⟨zero_lt_one, hF_int, heHardy⟩, hrecon⟩

private lemma hardyNorm2D_one_eq_zero_imp_termH_eq_zero {f : WalshGroup × WalshGroup → ℂ}
    (hf : MemHardy2D 1 f) (hf0 : hardyNorm2D 1 f = 0) (n : ℕ) : termH f n = 0 := by
  have hint0 : ∫ p, ‖f p‖ ∂walshHaar2 = 0 :=
    le_antisymm ((integral_norm_le_hardyNorm2D_one hf).trans_eq hf0)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hps0 : ∀ p, partialSum2D (n + 1) (n + 1) f p = 0 := fun p ↦ by
    rw [partialSum2D_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hfc0 : ‖walshCoeff2D f i j‖ ≤ 0 := by
      rw [← hint0, walshCoeff2D_def, walshHaar2_def]
      exact Vilenkin.norm_fourierCoeff2D_le walshBase walshBase_ge_two f i j
    rw [norm_le_zero_iff.1 hfc0, zero_mul]
  simp [termH, hps0]

private noncomputable def partSumH (N : ℕ) (f : WalshGroup × WalshGroup → ℂ) : ℝ :=
  ∑ n ∈ Finset.range N, termH f n

private noncomputable def capH (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ 2 / logWeight (n + 1)

private lemma capH_nonneg (N : ℕ) : 0 ≤ capH N :=
  Finset.sum_nonneg fun n _ ↦ div_nonneg (by positivity) (logWeight_pos (Nat.succ_pos n)).le

private lemma memHardy2D_one_sum_fin {m : ℕ} (c : Fin m → ℂ)
    (h : Fin m → WalshGroup × WalshGroup → ℂ) (hh : ∀ k, MemHardy2D 1 (h k)) :
    MemHardy2D 1 (fun p ↦ ∑ k : Fin m, c k * h k p) := by
  induction m with
  | zero =>
    rw [show (fun p ↦ ∑ k : Fin 0, c k * h k p) = 0 by ext p; simp, memHardy2D_iff]
    refine ⟨zero_lt_one, integrable_zero _ _ _, ?_⟩
    rw [eHardyNorm2D_one_eq_lintegral_sup_partialSum2D (integrable_zero _ _ _)]
    have h0 : ∀ q, (⨆ k : ℕ,
        ‖partialSum2D (2 ^ k) (2 ^ k) (0 : WalshGroup × WalshGroup → ℂ) q‖ₑ) = 0 := fun q ↦
      le_antisymm (iSup_le fun k ↦ by
        rw [partialSum2D_def, Vilenkin.partialSum2D_def, Finset.sum_eq_zero fun i _ ↦
          Finset.sum_eq_zero fun j _ ↦ by rw [Vilenkin.fourierCoeff2D_zero, zero_mul],
          eNorm_zero]) zero_le
    simp [h0]
  | succ m ih =>
    have heq : (fun p ↦ ∑ k : Fin (m + 1), c k * h k p) =
        (fun p ↦ ∑ k : Fin m, c k.castSucc * h k.castSucc p) + c (Fin.last m) • h (Fin.last m) :=
      funext fun p ↦ by simp [Fin.sum_univ_castSucc]
    rw [heq, memHardy2D_def]
    exact Vilenkin.MemHardy2D.add_one (by rw [← memHardy2D_def]; exact ih _ _ fun k ↦ hh _)
      (Vilenkin.MemHardy2D.const_smul (by rw [← memHardy2D_def]; exact hh _) _)

private abbrev GlidingStep : Type :=
  { d : ℕ × (WalshGroup × WalshGroup → ℂ) × ℝ // MemHardy2D 1 d.2.1 ∧ hardyNorm2D 1 d.2.1 = 1 }

private noncomputable def glidingStepOf
    (hex : ∀ M : ℝ, ∃ N : ℕ, ∃ h : WalshGroup × WalshGroup → ℂ,
      MemHardy2D 1 h ∧ hardyNorm2D 1 h = 1 ∧ M < partSumH N h)
    (m : ℕ) (prev : ∀ k < m, GlidingStep) : GlidingStep :=
  let Fprev : WalshGroup × WalshGroup → ℂ :=
    fun p ↦ ∑ k : Fin m, ((prev k.1 k.2).1.2.2 : ℂ) * (prev k.1 k.2).1.2.1 p
  let αm : ℝ := (2 : ℝ)⁻¹ ^ m * (1 + ∑ k : Fin m, capH (prev k.1 k.2).1.1)⁻¹
  let M : ℝ := ((m : ℝ) + ∑' n : ℕ, termH Fprev n + 1) / αm
  ⟨((hex M).choose, (hex M).choose_spec.choose, αm),
    ⟨(hex M).choose_spec.choose_spec.1, (hex M).choose_spec.choose_spec.2.1⟩⟩

private lemma glidingStepOf_spec
    (hex : ∀ M : ℝ, ∃ N : ℕ, ∃ h : WalshGroup × WalshGroup → ℂ,
      MemHardy2D 1 h ∧ hardyNorm2D 1 h = 1 ∧ M < partSumH N h)
    (m : ℕ) (prev : ∀ k < m, GlidingStep) :
    let s := glidingStepOf hex m prev
    s.1.2.2 = (2 : ℝ)⁻¹ ^ m * (1 + ∑ k : Fin m, capH (prev k.1 k.2).1.1)⁻¹ ∧ 0 < s.1.2.2 ∧
      (m : ℝ) + ∑' n : ℕ, termH (fun p ↦ ∑ k : Fin m,
        ((prev k.1 k.2).1.2.2 : ℂ) * (prev k.1 k.2).1.2.1 p) n + 1 <
          s.1.2.2 * partSumH s.1.1 s.1.2.1 := by
  dsimp only [glidingStepOf]
  set αm : ℝ := (2 : ℝ)⁻¹ ^ m * (1 + ∑ k : Fin m, capH (prev k.1 k.2).1.1)⁻¹
  have hden_pos : 0 < 1 + ∑ k : Fin m, capH (prev k.1 k.2).1.1 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ capH_nonneg _)
  have hα_pos : 0 < αm := mul_pos (by positivity) (inv_pos.2 hden_pos)
  set M : ℝ := ((m : ℝ) + ∑' n : ℕ, termH (fun p ↦ ∑ k : Fin m,
    ((prev k.1 k.2).1.2.2 : ℂ) * (prev k.1 k.2).1.2.1 p) n + 1) / αm
  exact ⟨rfl, hα_pos, (div_lt_iff₀ hα_pos).1 (hex M).choose_spec.choose_spec.2.2 |>.trans_eq
    (mul_comm _ _)⟩

/-- Goginava--Gogoladze strong-convergence inequality on the 2D dyadic Hardy space `H_1(G^2)`:
there is an absolute constant `c > 0` such that
`∑' n, ‖S_{n+1, n+1} f‖_1 / ((n + 1) * (log (n + 2))^2) ≤ c * ‖f‖_{H_1}` for all
`f ∈ H_1(G^2)`. -/
theorem goginava_gogoladze :
    ∃ c : ℝ, 0 < c ∧
      ∀ f : WalshGroup × WalshGroup → ℂ, MemHardy2D 1 f →
        Summable (fun n : ℕ ↦ (∫ p, ‖partialSum2D (n + 1) (n + 1) f p‖ ∂walshHaar2) /
          (((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + 1) ^ 2)) ∧
        (∑' n : ℕ, (∫ p, ‖partialSum2D (n + 1) (n + 1) f p‖ ∂walshHaar2) /
          (((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + 1) ^ 2)) ≤
          c * hardyNorm2D 1 f := by
  by_contra hno
  push Not at hno
  have hex : ∀ M : ℝ, ∃ N : ℕ, ∃ h : WalshGroup × WalshGroup → ℂ,
      MemHardy2D 1 h ∧ hardyNorm2D 1 h = 1 ∧ M < partSumH N h := fun M ↦ by
    let M' := max M 0 + 1
    have hmem : ∃ f, MemHardy2D 1 f ∧ M' * hardyNorm2D 1 f < ∑' n, termH f n := by
      obtain ⟨f, hf, hnot⟩ := hno M' (by positivity)
      simp_rw [← logWeight_def] at hnot
      exact ⟨f, hf, hnot (goginava_gogoladze_summable hf)⟩
    obtain ⟨f, hf, hlt⟩ := hmem
    have hf0 : hardyNorm2D 1 f ≠ 0 := fun h0 ↦ by
      have ht0 := hardyNorm2D_one_eq_zero_imp_termH_eq_zero hf h0
      simp [ht0, h0] at hlt
    have hf_pos : 0 < hardyNorm2D 1 f := lt_of_le_of_ne (hardyNorm2D_nonneg 1 f) (Ne.symm hf0)
    let h : WalshGroup × WalshGroup → ℂ := ((hardyNorm2D 1 f : ℂ)⁻¹) • f
    have hh_mem : MemHardy2D 1 h := by
      rw [memHardy2D_def]
      exact Vilenkin.MemHardy2D.const_smul (by rw [← memHardy2D_def]; exact hf) _
    have hh_norm : hardyNorm2D 1 h = 1 := by
      rw [hardyNorm2D_def, Vilenkin.hardyNorm2D_const_smul walshBase_ge_two zero_lt_one,
        ← hardyNorm2D_def, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
        inv_mul_cancel₀ hf_pos.ne']
    have hterm_h : ∀ n, termH h n = (hardyNorm2D 1 f)⁻¹ * termH f n := fun n ↦ by
      dsimp only [termH, h]
      simp_rw [partialSum2D_smul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hf_pos.le, integral_const_mul, mul_div_assoc]
    have htsum_gt : M < ∑' n, termH h n := by
      rw [show ∑' n, termH h n = (hardyNorm2D 1 f)⁻¹ * ∑' n, termH f n by
        simp_rw [hterm_h]; exact tsum_mul_left]
      have h1 : M' < (hardyNorm2D 1 f)⁻¹ * ∑' n, termH f n :=
        (show M' = (hardyNorm2D 1 f)⁻¹ * (M' * hardyNorm2D 1 f) by field_simp).trans_lt
          (mul_lt_mul_of_pos_left hlt (inv_pos.2 hf_pos))
      exact (lt_of_le_of_lt (le_max_left M 0) (by dsimp only [M']; linarith)).trans h1
    obtain ⟨N, hN⟩ := ((goginava_gogoladze_summable hh_mem).tendsto_sum_tsum_nat.eventually
      (lt_mem_nhds htsum_gt)).exists
    exact ⟨N, h, hh_mem, hh_norm, hN⟩
  let seq : ℕ → GlidingStep := Nat.lt_wfRel.wf.fix (glidingStepOf hex)
  have hseq_eq : ∀ m, seq m = glidingStepOf hex m (fun k _ ↦ seq k) := fun m ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf (glidingStepOf hex) m
  let α : ℕ → ℝ := fun k ↦ (seq k).1.2.2
  let h : ℕ → WalshGroup × WalshGroup → ℂ := fun k ↦ (seq k).1.2.1
  let N : ℕ → ℕ := fun k ↦ (seq k).1.1
  have hh_mem : ∀ k, MemHardy2D 1 (h k) := fun k ↦ (seq k).2.1
  have hh_norm : ∀ k, hardyNorm2D 1 (h k) = 1 := fun k ↦ (seq k).2.2
  have hα_def : ∀ k, α k = (2 : ℝ)⁻¹ ^ k * (1 + ∑ j : Fin k, capH (N j.1))⁻¹ := fun k ↦ by
    dsimp only [α, N]; rw [hseq_eq k]; exact (glidingStepOf_spec hex k (fun j _ ↦ seq j)).1
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    dsimp only [α]; rw [hseq_eq k]; exact (glidingStepOf_spec hex k (fun j _ ↦ seq j)).2.1
  have hα_le : ∀ k, α k ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    rw [hα_def k]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ capH_nonneg _)))
  have hgeom2 : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k := by
    simpa only [one_div] using summable_geometric_two
  have hα_sum : Summable α := hgeom2.of_nonneg_of_le (fun k ↦ (hα_pos k).le) hα_le
  obtain ⟨hF_mem, hrecon⟩ :=
    memHardy2D_tsum_of_summable (fun k ↦ (hα_pos k).le) hα_sum hh_mem hh_norm
  let F : WalshGroup × WalshGroup → ℂ := fun p ↦ ∑' k, (α k : ℂ) * h k p
  have hF_sum : Summable (termH F) := goginava_gogoladze_summable hF_mem
  have hm_lt : ∀ m : ℕ, (m : ℝ) < ∑' n, termH F n := fun m ↦ by
    let Fprev : WalshGroup × WalshGroup → ℂ := fun p ↦ ∑ k : Fin m, (α k.1 : ℂ) * h k.1 p
    have hFprev_sum : Summable (termH Fprev) := goginava_gogoladze_summable
      (memHardy2D_one_sum_fin (fun k ↦ (α k.1 : ℂ)) (fun k ↦ h k.1) fun k ↦ hh_mem k.1)
    have hchoice : (m : ℝ) + ∑' n, termH Fprev n + 1 < α m * partSumH (N m) (h m) := by
      have hspec := (glidingStepOf_spec hex m (fun j _ ↦ seq j)).2.2
      dsimp only [α, h, N, Fprev]; rwa [hseq_eq m]
    have htail_cap : ∑' j : ℕ, α (m + 1 + j) * capH (N m) ≤ (2 : ℝ)⁻¹ ^ m := by
      have hterm : ∀ j : ℕ, α (m + 1 + j) * capH (N m) ≤ (2 : ℝ)⁻¹ ^ (m + 1 + j) := fun j ↦ by
        rw [hα_def (m + 1 + j)]
        have hcap_le : capH (N m) ≤ 1 + ∑ i : Fin (m + 1 + j), capH (N i.1) := by
          have h1 := Finset.single_le_sum (f := fun i : Fin (m + 1 + j) ↦ capH (N i.1))
            (fun i _ ↦ capH_nonneg (N i.1)) (Finset.mem_univ ⟨m, by omega⟩)
          linarith
        have hden_pos : 0 < 1 + ∑ i : Fin (m + 1 + j), capH (N i.1) :=
          add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ capH_nonneg _)
        calc (2 : ℝ)⁻¹ ^ (m + 1 + j) * (1 + ∑ i : Fin (m + 1 + j), capH (N i.1))⁻¹ * capH (N m)
            = (2 : ℝ)⁻¹ ^ (m + 1 + j) *
                (capH (N m) / (1 + ∑ i : Fin (m + 1 + j), capH (N i.1))) := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ (m + 1 + j) :=
              mul_le_of_le_one_right (by positivity) ((div_le_one hden_pos).2 hcap_le)
      exact (Summable.tsum_le_tsum hterm
        (by simpa only [add_comm (m + 1)] using
          ((summable_nat_add_iff (m + 1)).2 hα_sum).mul_right _)
        (by simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).2 hgeom2)).trans_eq
        (by simp_rw [pow_add, tsum_mul_left, show ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 by
          simpa only [one_div] using tsum_geometric_two, pow_succ]; ring)
    have hsplit_n : ∀ n : ℕ, α m * termH (h m) n ≤
        termH F n + termH Fprev n +
          (∑' j : ℕ, α (m + 1 + j)) * (((n + 1 : ℕ) : ℝ) ^ 2 / logWeight (n + 1)) := fun n ↦ by
      have hps_tri : ∀ q, α m * ‖partialSum2D (n + 1) (n + 1) (h m) q‖ ≤
          ‖partialSum2D (n + 1) (n + 1) F q‖ + ‖partialSum2D (n + 1) (n + 1) Fprev q‖ +
            ∑' j : ℕ, α (m + 1 + j) * ((n + 1 : ℕ) : ℝ) ^ 2 := fun q ↦ by
        have hbd : ∀ k, ‖(α k : ℂ) * partialSum2D (n + 1) (n + 1) (h k) q‖ ≤
            α k * ((n + 1 : ℕ) : ℝ) ^ 2 := fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα_pos k).le]
          refine mul_le_mul_of_nonneg_left ?_ (hα_pos k).le
          have hk_l1 := (integral_norm_le_hardyNorm2D_one (hh_mem k)).trans_eq (hh_norm k)
          exact (norm_partialSum2D_le_of_integral_norm_le (n + 1) (n + 1) q).trans
            (by rw [← sq]; exact mul_le_of_le_one_right (by positivity) hk_l1)
        have hsum_q : Summable fun k ↦ (α k : ℂ) * partialSum2D (n + 1) (n + 1) (h k) q :=
          (hα_sum.mul_right (((n + 1 : ℕ) : ℝ) ^ 2)).of_norm_bounded hbd
        have hsplit := hsum_q.sum_add_tsum_nat_add (m + 1)
        rw [← hrecon (n + 1) (n + 1) q, Finset.sum_range_succ] at hsplit
        have hFprev_ps : partialSum2D (n + 1) (n + 1) Fprev q =
            ∑ k ∈ Finset.range m, (α k : ℂ) * partialSum2D (n + 1) (n + 1) (h k) q := by
          rw [partialSum2D_finsetSum (fun k ↦ (α k.1 : ℂ)) (fun k ↦ h k.1)
            (fun k ↦ memHardy2D_integrable (hh_mem k.1)) q,
            Fin.sum_univ_eq_sum_range
              (fun k ↦ (α k : ℂ) * partialSum2D (n + 1) (n + 1) (h k) q) m]
        have heq_m : (α m : ℂ) * partialSum2D (n + 1) (n + 1) (h m) q =
            partialSum2D (n + 1) (n + 1) F q - partialSum2D (n + 1) (n + 1) Fprev q -
              ∑' j : ℕ, (α (m + 1 + j) : ℂ) *
                partialSum2D (n + 1) (n + 1) (h (m + 1 + j)) q := by
          rw [← hsplit, hFprev_ps, tsum_congr fun j ↦ by rw [add_comm j (m + 1)]]; ring
        have htail_norm : ‖∑' j : ℕ,
              (α (m + 1 + j) : ℂ) * partialSum2D (n + 1) (n + 1) (h (m + 1 + j)) q‖ ≤
            ∑' j : ℕ, α (m + 1 + j) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
          (norm_tsum_le_tsum_norm (by simpa only [add_comm (m + 1)] using
            ((summable_nat_add_iff (m + 1)).2 hsum_q).norm)).trans
            (Summable.tsum_le_tsum (fun j ↦ hbd _) (by simpa only [add_comm (m + 1)] using
              ((summable_nat_add_iff (m + 1)).2 hsum_q).norm) (by simpa only [add_comm (m + 1)]
              using ((summable_nat_add_iff (m + 1)).2 hα_sum).mul_right _))
        calc α m * ‖partialSum2D (n + 1) (n + 1) (h m) q‖
            = ‖(α m : ℂ) * partialSum2D (n + 1) (n + 1) (h m) q‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα_pos m).le]
          _ ≤ ‖partialSum2D (n + 1) (n + 1) F q‖ + ‖partialSum2D (n + 1) (n + 1) Fprev q‖ +
                ∑' j : ℕ, α (m + 1 + j) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
              rw [heq_m]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) htail_norm)
      have hint_F := (integrable_partialSum2D (n + 1) (n + 1) F).norm
      have hint_Fp := (integrable_partialSum2D (n + 1) (n + 1) Fprev).norm
      have hint_12 : Integrable (fun q ↦ ‖partialSum2D (n + 1) (n + 1) F q‖ +
          ‖partialSum2D (n + 1) (n + 1) Fprev q‖) walshHaar2 := hint_F.add hint_Fp
      have hint_123 : Integrable (fun q ↦ (‖partialSum2D (n + 1) (n + 1) F q‖ +
          ‖partialSum2D (n + 1) (n + 1) Fprev q‖) +
          ∑' j : ℕ, α (m + 1 + j) * ((n + 1 : ℕ) : ℝ) ^ 2) walshHaar2 :=
        hint_12.add (integrable_const _)
      have hint_all : α m * ∫ q, ‖partialSum2D (n + 1) (n + 1) (h m) q‖ ∂walshHaar2 ≤
          ∫ q, ‖partialSum2D (n + 1) (n + 1) F q‖ ∂walshHaar2 +
            ∫ q, ‖partialSum2D (n + 1) (n + 1) Fprev q‖ ∂walshHaar2 +
            (∑' j : ℕ, α (m + 1 + j)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← integral_const_mul]
        refine (integral_mono ((integrable_partialSum2D (n + 1) (n + 1) (h m)).norm.const_mul _)
          hint_123 hps_tri).trans_eq ?_
        rw [integral_add hint_12 (integrable_const _), integral_add hint_F hint_Fp,
          integral_const, smul_eq_mul,
          show walshHaar2.real Set.univ = 1 by simp [Measure.real_def], one_mul, tsum_mul_right]
      dsimp only [termH]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hint_all (logWeight_pos (Nat.succ_pos n)).le
    have hsum_part : α m * partSumH (N m) (h m) ≤
        partSumH (N m) F + partSumH (N m) Fprev + (∑' j : ℕ, α (m + 1 + j)) * capH (N m) := by
      dsimp only [partSumH, capH]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ by simpa only [mul_div_assoc'] using hsplit_n n
    have hF_le : partSumH (N m) F ≤ ∑' n, termH F n :=
      hF_sum.sum_le_tsum (Finset.range (N m)) fun n _ ↦ termH_nonneg F n
    have hFp_le : partSumH (N m) Fprev ≤ ∑' n, termH Fprev n :=
      hFprev_sum.sum_le_tsum (Finset.range (N m)) fun n _ ↦ termH_nonneg Fprev n
    have htail_le : (∑' j : ℕ, α (m + 1 + j)) * capH (N m) ≤ 1 := by
      rw [← tsum_mul_right]; exact htail_cap.trans (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [hchoice, hsum_part, hF_le, hFp_le, htail_le]
  obtain ⟨m, hm⟩ := exists_nat_gt (∑' n : ℕ, termH F n)
  exact absurd (hm_lt m) (not_lt.2 hm.le)

/-- Non-vacuity witness for `goginava_gogoladze`: the constant function `1` lies in `MemHardy2D 1`
and has Hardy norm `hardyNorm2D 1 (fun _ ↦ 1) = 1`. -/
theorem goginava_gogoladze_constOne_nonvacuous :
    MemHardy2D 1 (fun _ ↦ (1 : ℂ)) ∧ hardyNorm2D 1 (fun _ ↦ (1 : ℂ)) = 1 := by
  have hatom : Vilenkin.IsPAtom2D walshBase walshBase_ge_two 1 (fun _ ↦ (1 : ℂ)) :=
    Vilenkin.IsPAtom2D.const_one walshBase walshBase_ge_two zero_lt_one
  have hmem : MemHardy2D 1 (fun _ ↦ (1 : ℂ)) := by
    rw [memHardy2D_def]; exact Vilenkin.IsPAtom2D.memHardy2D_of_bounded walshBase_ge_two hatom
  refine ⟨hmem, ?_⟩
  rw [hardyNorm2D_one_eq_integral_sup_partialSum2D hmem]
  have hps : ∀ q k, ‖partialSum2D (2 ^ k) (2 ^ k) (fun _ ↦ (1 : ℂ)) q‖ = 1 := fun q k ↦ by
    rw [partialSum2D_const_one Nat.one_le_two_pow Nat.one_le_two_pow q, norm_one]
  simp [hps]

end Papers.arxiv_1410_7634
