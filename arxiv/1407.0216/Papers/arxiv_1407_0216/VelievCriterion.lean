module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.VelievCore

import Mathlib.Analysis.PSeries
import Papers.arxiv_1407_0216.FourierAsymptotics

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Shkalikov–Veliev Criterion

Proof of the Shkalikov–Veliev Riesz-basis equivalence theorem (`arXiv:1407.0216v1`, Theorem 2,
lines 207–219) for normal systems of root functions of periodic ($\nu = 0$)
and antiperiodic ($\nu = 1$) Sturm–Liouville (Hill) operators on $L^2([0, 1]; \mathbb{C})$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_tfae`,
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_iff`: the Shkalikov–Veliev criterion
  (Theorem 2), proving the equivalence between:
  (i) $\Phi$ forming a Riesz basis of $L^2([0, 1]; \mathbb{C})$,
  (ii) finiteness of Jordan chains together with $u_{m, j} \sim v_{m, j}$ on simple pairs for both
  $j \in \{0, 1\}$, and
  (iii) finiteness of Jordan chains together with $u_{m, j} \sim v_{m, j}$ on simple pairs for at
  least one $j \in \{0, 1\}$.

## Source correspondence

* Theorem 2 (lines 207–219):
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_tfae`,
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Forward implications `(i) ⇒ (ii) ⇒ (iii)` -/

private lemma hasFiniteJordanChains_of_isRieszBasis {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) {A B : ℝ}
    (hriesz : IsRieszBasis ℂ Φ A B) :
    HasFiniteJordanChains ν q := by
  obtain ⟨b, T, hTb⟩ := isRieszBasis_iff_exists_hilbertBasis_cle.mp ⟨A, B, hriesz⟩
  let T_clm : HillSpace →L[ℂ] HillSpace := (T : HillSpace →L[ℂ] HillSpace)
  have hΦ_le : ∀ i : ι, ‖Φ i‖ ≤ ‖T_clm‖ := fun i ↦ by
    rw [← hTb i]
    calc
      ‖T (b i)‖ = ‖T_clm (b i)‖ := rfl
      _ ≤ ‖T_clm‖ * ‖b i‖ := T_clm.le_opNorm (b i)
      _ = ‖T_clm‖ := by rw [b.orthonormal.1 i, mul_one]
  let q₀ : ℂ := potentialFourierCoeff q 0
  let q' : ℝ → ℂ := meanZeroPotential q
  have hq' : IntegrableOn q' (Icc (0 : ℝ) 1) volume := integrableOn_meanZeroPotential hq
  have hrad'_pos : 0 < localizationRadius q' := localizationRadius_pos q'
  obtain ⟨N_dec, C_dec, hC_dec, hN_dec, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  obtain ⟨N_L1, C_L1, hC_L1, hN_L1, hL1⟩ :=
    exists_norm_eigenvalue_sub_le_oscillatoryModulus ν hq (localizationRadius q)
  obtain ⟨N_J, hN_J, hJ_small⟩ :=
    exists_potentialModeInner_jordan_small hν hq' (potentialFourierCoeff_meanZeroPotential_zero hq)
      (norm_nonneg T_clm) (by norm_num : (0 : ℝ) < 1 / 4)
  let eps_osc : ℝ := min (1 / (4 * C_L1 * (‖T_clm‖ + 1))) (localizationRadius q' / C_L1)
  obtain ⟨N_osc, hN_osc⟩ := Metric.tendsto_atTop.mp (tendsto_oscillatoryModulus_zero hq)
    eps_osc (by positivity)
  let N_all : ℕ := max (normalCutoff hΦ + 1)
    (max N_dec (max N_L1 (max N_J (max N_osc (Nat.ceil (4 * C_dec) + 4)))))
  rw [hasFiniteJordanChains_iff_eventually, Filter.eventually_atTop]
  refine ⟨N_all, fun m hm hJ ↦ ?_⟩
  have hm_cut : normalCutoff hΦ < m := by
    have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm
    omega
  have hm_thresh : spectralThreshold ν q ≤ m :=
    (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
  have hm_dec : N_dec ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_L1 : N_L1 ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hm_J : N_J ≤ m :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hm
  have hm_osc : N_osc ≤ m :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hm_ceil : Nat.ceil (4 * C_dec) + 4 ≤ m :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  let Ψ₀ := normalPairVec hΦ 0 m
  let Ψ₁ := normalPairVec hΦ 1 m
  have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
  obtain ⟨lam, hd₀, hd₁, hΨ₀_norm, _, heig₀, hchain⟩ :=
    ((hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).1).mp hJ
  rw [isPairNormalBasis_def] at hpair
  have hΨ₀_mem : Ψ₀ ∈ LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
    have h1 : Ψ₀ ∈ Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) :=
      Submodule.subset_span (Set.mem_insert Ψ₀ _)
    rw [hpair.2.1, pairProjection_def] at h1
    exact h1
  let v₀ : LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
    ⟨Ψ₀, hΨ₀_mem⟩
  have hlam_rad : ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
    refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
      (Module.End.hasEigenvalue_of_hasEigenvector (x := v₀) ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff]
      exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v₀ lam).mpr heig₀
    · intro hv0
      have : Ψ₀ = 0 := congrArg Subtype.val hv0
      dsimp only [Ψ₀] at this
      rw [this, norm_zero] at hΨ₀_norm
      exact zero_ne_one hΨ₀_norm
  obtain ⟨_, _, _, hsq_diff⟩ := hdec m hm_dec lam hlam_rad.le ⟨Ψ₀, hd₀⟩ heig₀ hΨ₀_norm
  let u₀ : ℂ := ⟪hillMode ν (m : ℤ), Ψ₀⟫_ℂ
  let w₀ : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), Ψ₀⟫_ℂ
  have hsq_ge : 3 / 4 ≤ ‖u₀‖ ^ 2 + ‖w₀‖ ^ 2 := by
    have h1 := (abs_le.mp hsq_diff).1
    have h2 : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 := by
      have hm_ge : 4 * C_dec ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hmax_ge : 1 / 2 ≤ ‖u₀‖ ∨ 1 / 2 ≤ ‖w₀‖ := by
    by_contra! hlt
    nlinarith [norm_nonneg u₀, norm_nonneg w₀]
  have hosc_lt : oscillatoryModulus q (2 * m + ν) < eps_osc := by
    have h := hN_osc (2 * m + ν) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (oscillatoryModulus_nonneg q _)] at h
    exact h
  have hL1_bnd := hL1 m hm_L1 lam hlam_rad.le ⟨Ψ₀, hd₀⟩ heig₀ hΨ₀_norm
  have hlam_shift_sub :
      ‖(lam - q₀) - unperturbedEigenvalue ν (m : ℤ)‖ ≤ C_L1 * oscillatoryModulus q (2 * m + ν) := by
    have heq : (lam - q₀) - unperturbedEigenvalue ν (m : ℤ) =
        lam - (unperturbedEigenvalue ν (m : ℤ) + q₀) := by ring
    rw [heq]; exact hL1_bnd
  have hlam_shift_rad :
      ‖(lam - q₀) - unperturbedEigenvalue ν (m : ℤ)‖ ≤ localizationRadius q' := by
    calc
      ‖(lam - q₀) - unperturbedEigenvalue ν (m : ℤ)‖
          ≤ C_L1 * oscillatoryModulus q (2 * m + ν) := hlam_shift_sub
      _ ≤ C_L1 * eps_osc := mul_le_mul_of_nonneg_left hosc_lt.le hC_L1.le
      _ ≤ C_L1 * (localizationRadius q' / C_L1) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_L1.le
      _ = localizationRadius q' := mul_div_cancel₀ _ hC_L1.ne'
  have hq_eq : q = fun x ↦ q' x + q₀ := by
    ext x; simp [q', q₀]
  have hdom_shift : Ψ₁ ∈ (hillOperator q' ((-1 : ℂ) ^ ν)).domain := by
    rw [← hillOperator_add_const_domain q' q₀ ((-1 : ℂ) ^ ν), ← hq_eq]
    exact hd₁
  have hdom₀_shift : Ψ₀ ∈ (hillOperator q' ((-1 : ℂ) ^ ν)).domain := by
    rw [← hillOperator_add_const_domain q' q₀ ((-1 : ℂ) ^ ν), ← hq_eq]
    exact hd₀
  have hchain_shift : hillOperator q' ((-1 : ℂ) ^ ν) ⟨Ψ₁, hdom_shift⟩ -
      (lam - q₀) • Ψ₁ = Ψ₀ := by
    have hop : hillOperator q ((-1 : ℂ) ^ ν) =
        hillOperator (fun x ↦ q' x + q₀) ((-1 : ℂ) ^ ν) :=
      congrArg (fun f ↦ hillOperator f ((-1 : ℂ) ^ ν)) hq_eq
    have h1 : hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, hd₁⟩ =
        hillOperator (fun x ↦ q' x + q₀) ((-1 : ℂ) ^ ν)
          ⟨Ψ₁, (congrArg (Ψ₁ ∈ ·) (hillOperator_add_const_domain q' q₀ ((-1 : ℂ) ^ ν))).mpr
            hdom_shift⟩ := by
      revert hd₁
      rw [hop]
      intro hd₁ _
      rfl
    rw [h1, hillOperator_add_const_apply] at hchain
    calc
      hillOperator q' ((-1 : ℂ) ^ ν) ⟨Ψ₁, hdom_shift⟩ - (lam - q₀) • Ψ₁
          = (hillOperator q' ((-1 : ℂ) ^ ν) ⟨Ψ₁, hdom_shift⟩ + q₀ • Ψ₁) - lam • Ψ₁ := by
            rw [sub_smul]; abel
      _ = Ψ₀ := hchain
  have hΨ₁_norm : ‖Ψ₁‖ ≤ ‖T_clm‖ := by
    dsimp only [Ψ₁]; rw [normalPairVec_of_gt hΦ 1 hm_cut]; exact hΦ_le _
  have hmode_lt : ∀ k : ℤ, k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) →
      ‖⟪hillMode ν k, Ψ₀⟫_ℂ‖ < 1 / 2 := fun k hk ↦ by
    have hibp := inner_hillMode_hillOperator_apply ν hq' ⟨Ψ₁, hdom_shift⟩ k
    have hL : hillOperator q' ((-1 : ℂ) ^ ν) ⟨Ψ₁, hdom_shift⟩ =
        (lam - q₀) • Ψ₁ + Ψ₀ := sub_eq_iff_eq_add'.mp hchain_shift
    rw [hL, inner_add_right, inner_smul_right, ← unperturbedEigenvalue_def,
      ← potentialModeInner_def] at hibp
    have hmu_eq : unperturbedEigenvalue ν k = unperturbedEigenvalue ν (m : ℤ) := by
      rcases hk with rfl | rfl
      · rfl
      · exact unperturbedEigenvalue_neg_sub ν (m : ℤ)
    have hpot_lt := hJ_small m hm_J (lam - q₀) hlam_shift_rad
      ⟨Ψ₀, hdom₀_shift⟩ ⟨Ψ₁, hdom_shift⟩ hΨ₀_norm.le hΨ₁_norm hchain_shift k hk
    have hterm1_lt : ‖(unperturbedEigenvalue ν k - (lam - q₀)) *
        ⟪hillMode ν k, Ψ₁⟫_ℂ‖ < 1 / 4 := by
      rw [norm_mul, hmu_eq, norm_sub_rev]
      have hinner_le : ‖⟪hillMode ν k, Ψ₁⟫_ℂ‖ ≤ ‖T_clm‖ + 1 := by
        calc
          ‖⟪hillMode ν k, Ψ₁⟫_ℂ‖ ≤ ‖hillMode ν k‖ * ‖Ψ₁‖ := norm_inner_le_norm _ _
          _ = ‖Ψ₁‖ := by rw [norm_hillMode, one_mul]
          _ ≤ ‖T_clm‖ + 1 := by linarith
      calc
        ‖(lam - q₀) - unperturbedEigenvalue ν (m : ℤ)‖ * ‖⟪hillMode ν k, Ψ₁⟫_ℂ‖
            ≤ (C_L1 * oscillatoryModulus q (2 * m + ν)) * (‖T_clm‖ + 1) :=
              mul_le_mul hlam_shift_sub hinner_le (norm_nonneg _)
                (mul_nonneg hC_L1.le (oscillatoryModulus_nonneg q _))
        _ < (C_L1 * eps_osc) * (‖T_clm‖ + 1) := by
              have hpos : 0 < C_L1 * (‖T_clm‖ + 1) := by positivity
              nlinarith
        _ ≤ (C_L1 * (1 / (4 * C_L1 * (‖T_clm‖ + 1)))) * (‖T_clm‖ + 1) := by
              have h1 := min_le_left (1 / (4 * C_L1 * (‖T_clm‖ + 1))) (localizationRadius q' / C_L1)
              have hpos : 0 ≤ C_L1 * (‖T_clm‖ + 1) := by positivity
              nlinarith
        _ = 1 / 4 := by field_simp [hC_L1.ne', (show ‖T_clm‖ + 1 ≠ 0 by positivity)]
    have hdiff : ⟪hillMode ν k, Ψ₀⟫_ℂ =
        (unperturbedEigenvalue ν k - (lam - q₀)) * ⟪hillMode ν k, Ψ₁⟫_ℂ +
          potentialModeInner ν ⟨Ψ₁, hdom_shift⟩ k := by
      linear_combination hibp
    rw [hdiff]
    calc
      ‖(unperturbedEigenvalue ν k - (lam - q₀)) * ⟪hillMode ν k, Ψ₁⟫_ℂ +
          potentialModeInner ν ⟨Ψ₁, hdom_shift⟩ k‖
          ≤ ‖(unperturbedEigenvalue ν k - (lam - q₀)) * ⟪hillMode ν k, Ψ₁⟫_ℂ‖ +
              ‖potentialModeInner ν ⟨Ψ₁, hdom_shift⟩ k‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hterm1_lt hpot_lt
      _ = 1 / 2 := by norm_num
  rcases hmax_ge with hu | hw
  · linarith [hmode_lt (m : ℤ) (Or.inl rfl)]
  · linarith [hmode_lt (-(m : ℤ) - (ν : ℤ)) (Or.inr rfl)]

private lemma det_lower_bound_of_anti_and_gram {u₀ v₀ u₁ v₁ : ℂ} {r : ℝ} (hr : 0 < r)
    (hanti : ‖u₀ * v₁ + v₀ * u₁‖ ≤ r / 4)
    (hlow : 4 * r ^ 2 ≤ (‖u₀ * v₁ - u₁ * v₀‖ + r / 8) ^ 2 + (‖u₀ * v₁ - u₁ * v₀‖ + r / 8) ^ 2) :
    r / 4 ≤ ‖u₀‖ * ‖v₁‖ ∧ r / 4 ≤ ‖v₀‖ * ‖u₁‖ := by
  set Δ : ℂ := u₀ * v₁ - u₁ * v₀
  have hΔ_add : r ≤ ‖Δ‖ + r / 8 := by nlinarith [norm_nonneg Δ]
  have hΔ_ge : (3 / 4) * r ≤ ‖Δ‖ := by linarith
  refine ⟨?_, ?_⟩
  · have hid : 2 * (u₀ * v₁) = Δ + (u₀ * v₁ + v₀ * u₁) := by dsimp only [Δ]; ring
    have h1 : 2 * (‖u₀‖ * ‖v₁‖) = ‖Δ + (u₀ * v₁ + v₀ * u₁)‖ := by
      rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2 : ‖Δ‖ ≤ ‖Δ + (u₀ * v₁ + v₀ * u₁)‖ + ‖u₀ * v₁ + v₀ * u₁‖ := by
      simpa using norm_sub_le (Δ + (u₀ * v₁ + v₀ * u₁)) (u₀ * v₁ + v₀ * u₁)
    linarith
  · have hid : 2 * (v₀ * u₁) = (u₀ * v₁ + v₀ * u₁) - Δ := by dsimp only [Δ]; ring
    have h1 : 2 * (‖v₀‖ * ‖u₁‖) = ‖(u₀ * v₁ + v₀ * u₁) - Δ‖ := by
      rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2 : ‖Δ‖ ≤ ‖(u₀ * v₁ + v₀ * u₁) - Δ‖ + ‖u₀ * v₁ + v₀ * u₁‖ := by
      calc
        ‖Δ‖ = ‖(u₀ * v₁ + v₀ * u₁) - ((u₀ * v₁ + v₀ * u₁) - Δ)‖ := by ring_nf
        _ ≤ ‖u₀ * v₁ + v₀ * u₁‖ + ‖(u₀ * v₁ + v₀ * u₁) - Δ‖ := norm_sub_le _ _
        _ = ‖(u₀ * v₁ + v₀ * u₁) - Δ‖ + ‖u₀ * v₁ + v₀ * u₁‖ := add_comm _ _
    linarith

private lemma det_lower_bound_of_ratio {u₀ v₀ u₁ v₁ : ℂ} {c₁ c₂ δ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : δ₀ = min (1 / 2) (min (c₁ / 2) (1 / (2 * c₂))))
    (hsq₀ : 3 / 4 ≤ ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2)
    (hsq₁ : 3 / 4 ≤ ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2)
    (hanti : ‖u₀ * v₁ + v₀ * u₁‖ ≤ δ₀ / 4)
    (j₀ : Fin 2)
    (hratio : c₁ < ‖(if j₀ = 0 then u₀ else u₁) / (if j₀ = 0 then v₀ else v₁)‖ ∧
      ‖(if j₀ = 0 then u₀ else u₁) / (if j₀ = 0 then v₀ else v₁)‖ < c₂) :
    δ₀ / 2 ≤ ‖u₀ * v₁ - u₁ * v₀‖ := by
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀]; positivity
  set uj : ℂ := if j₀ = 0 then u₀ else u₁
  set vj : ℂ := if j₀ = 0 then v₀ else v₁
  obtain ⟨hratio_low, hratio_high⟩ := hratio
  rw [norm_div] at hratio_low hratio_high
  have hvj_ne : vj ≠ 0 := by
    intro h0
    rw [h0, norm_zero, div_zero] at hratio_low
    linarith
  have huj_sq : 3 / 4 ≤ ‖uj‖ ^ 2 + ‖vj‖ ^ 2 := by
    fin_cases j₀
    · simpa [uj, vj] using hsq₀
    · simpa [uj, vj] using hsq₁
  have huj_ge : δ₀ ≤ ‖uj‖ := by
    by_cases hv_half : 1 / 2 ≤ ‖vj‖
    · have h1 : c₁ * ‖vj‖ ≤ ‖uj‖ := ((lt_div_iff₀ (norm_pos_iff.mpr hvj_ne)).mp hratio_low).le
      have h2 : δ₀ ≤ c₁ / 2 := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    · push Not at hv_half
      have hvj_sq : ‖vj‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg vj]
      have hu_sq : 1 / 2 ≤ ‖uj‖ ^ 2 := by linarith
      have hu_half : 1 / 2 ≤ ‖uj‖ := by nlinarith [norm_nonneg uj]
      have h2 : δ₀ ≤ 1 / 2 := by rw [hδ₀]; exact min_le_left _ _
      linarith
  have hvj_ge : δ₀ ≤ ‖vj‖ := by
    by_cases hv_half : 1 / 2 ≤ ‖vj‖
    · have h2 : δ₀ ≤ 1 / 2 := by rw [hδ₀]; exact min_le_left _ _
      linarith
    · push Not at hv_half
      have hvj_sq : ‖vj‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg vj]
      have hu_sq : 1 / 2 ≤ ‖uj‖ ^ 2 := by linarith
      have hu_half : 1 / 2 ≤ ‖uj‖ := by nlinarith [norm_nonneg uj]
      have h1 : ‖uj‖ ≤ c₂ * ‖vj‖ := ((div_lt_iff₀ (norm_pos_iff.mpr hvj_ne)).mp hratio_high).le
      have h2 : δ₀ ≤ 1 / (2 * c₂) := by rw [hδ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
      have h3 : 1 ≤ 2 * c₂ * ‖vj‖ := by linarith
      have h4 : 1 / (2 * c₂) ≤ ‖vj‖ := (div_le_iff₀' (by positivity)).mpr h3
      exact h2.trans h4
  fin_cases j₀
  · dsimp only [uj, vj, ↓reduceIte] at huj_ge hvj_ge
    have hmax1 : 1 / 2 ≤ ‖u₁‖ ∨ 1 / 2 ≤ ‖v₁‖ := by
      by_contra! hlt; nlinarith [norm_nonneg u₁, norm_nonneg v₁]
    rcases hmax1 with hu1_ge | hv1_ge
    · have hprod : δ₀ ≤ 2 * (‖v₀‖ * ‖u₁‖) := by
        have h1 : δ₀ * (1 / 2) ≤ ‖v₀‖ * ‖u₁‖ :=
          mul_le_mul hvj_ge hu1_ge (by norm_num) (norm_nonneg _)
        linarith
      have hid : 2 * (v₀ * u₁) = (u₀ * v₁ + v₀ * u₁) - (u₀ * v₁ - u₁ * v₀) := by ring
      have h1 : 2 * (‖v₀‖ * ‖u₁‖) = ‖(u₀ * v₁ + v₀ * u₁) - (u₀ * v₁ - u₁ * v₀)‖ := by
        rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
      have h2 := norm_sub_le (u₀ * v₁ + v₀ * u₁) (u₀ * v₁ - u₁ * v₀)
      linarith
    · have hprod : δ₀ ≤ 2 * (‖u₀‖ * ‖v₁‖) := by
        have h1 : δ₀ * (1 / 2) ≤ ‖u₀‖ * ‖v₁‖ :=
          mul_le_mul huj_ge hv1_ge (by norm_num) (norm_nonneg _)
        linarith
      have hid : 2 * (u₀ * v₁) = (u₀ * v₁ - u₁ * v₀) + (u₀ * v₁ + v₀ * u₁) := by ring
      have h1 : 2 * (‖u₀‖ * ‖v₁‖) = ‖(u₀ * v₁ - u₁ * v₀) + (u₀ * v₁ + v₀ * u₁)‖ := by
        rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
      have h2 := norm_add_le (u₀ * v₁ - u₁ * v₀) (u₀ * v₁ + v₀ * u₁)
      linarith
  · simp only [uj, vj, Fin.mk_one, one_ne_zero, ↓reduceIte] at huj_ge hvj_ge
    have hmax0 : 1 / 2 ≤ ‖u₀‖ ∨ 1 / 2 ≤ ‖v₀‖ := by
      by_contra! hlt; nlinarith [norm_nonneg u₀, norm_nonneg v₀]
    rcases hmax0 with hu0_ge | hv0_ge
    · have hprod : δ₀ ≤ 2 * (‖u₀‖ * ‖v₁‖) := by
        have h1 : (1 / 2) * δ₀ ≤ ‖u₀‖ * ‖v₁‖ :=
          mul_le_mul hu0_ge hvj_ge hδ₀_pos.le (norm_nonneg _)
        linarith
      have hid : 2 * (u₀ * v₁) = (u₀ * v₁ - u₁ * v₀) + (u₀ * v₁ + v₀ * u₁) := by ring
      have h1 : 2 * (‖u₀‖ * ‖v₁‖) = ‖(u₀ * v₁ - u₁ * v₀) + (u₀ * v₁ + v₀ * u₁)‖ := by
        rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
      have h2 := norm_add_le (u₀ * v₁ - u₁ * v₀) (u₀ * v₁ + v₀ * u₁)
      linarith
    · have hprod : δ₀ ≤ 2 * (‖v₀‖ * ‖u₁‖) := by
        have h1 : (1 / 2) * δ₀ ≤ ‖v₀‖ * ‖u₁‖ :=
          mul_le_mul hv0_ge huj_ge hδ₀_pos.le (norm_nonneg _)
        linarith
      have hid : 2 * (v₀ * u₁) = (u₀ * v₁ + v₀ * u₁) - (u₀ * v₁ - u₁ * v₀) := by ring
      have h1 : 2 * (‖v₀‖ * ‖u₁‖) = ‖(u₀ * v₁ + v₀ * u₁) - (u₀ * v₁ - u₁ * v₀)‖ := by
        rw [← hid, norm_mul, norm_mul, Complex.norm_ofNat]
      have h2 := norm_sub_le (u₀ * v₁ + v₀ * u₁) (u₀ * v₁ - u₁ * v₀)
      linarith

private lemma det_lower_bound_of_orth {u₀ v₀ u₁ v₁ : ℂ} {δ₀ : ℝ}
    (hδ₀ : δ₀ ≤ 1 / 2)
    (hsq₀ : 3 / 4 ≤ ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2)
    (hsq₁ : 3 / 4 ≤ ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2)
    (hgram : ‖u₀ * star u₁ + v₀ * star v₁‖ ≤ 1 / 4) :
    δ₀ / 2 ≤ ‖u₀ * v₁ - u₁ * v₀‖ := by
  have hdet_sq := norm_det_sq_add_gram_sq u₀ v₀ u₁ v₁
  have hgram_sq : ‖u₀ * star u₁ + v₀ * star v₁‖ ^ 2 ≤ 1 / 16 := by
    nlinarith [norm_nonneg (u₀ * star u₁ + v₀ * star v₁)]
  have hprod_ge : (9 / 16 : ℝ) ≤ (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) * (‖u₁‖ ^ 2 + ‖v₁‖ ^ 2) := by
    nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖v₀‖, sq_nonneg ‖u₁‖, sq_nonneg ‖v₁‖]
  have h1 : (1 / 2 : ℝ) ≤ ‖u₀ * v₁ - u₁ * v₀‖ ^ 2 := by linarith
  have h2 : (1 / 2 : ℝ) ≤ ‖u₀ * v₁ - u₁ * v₀‖ := by
    nlinarith [norm_nonneg (u₀ * v₁ - u₁ * v₀)]
  linarith

private lemma div_sq_le_quarter {C : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm4 : 4 * C ≤ (m : ℝ)) :
    C / (m : ℝ) ^ 2 ≤ 1 / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma norm_sq_add_ge_of_inv_mul {T w₁ w₂ r : ℝ} (hT : 0 < T) (hr : r = 1 / (2 * T))
    (h1 : 3 / 2 ≤ (T * w₁) ^ 2 + (T * w₂) ^ 2) :
    4 * r ^ 2 ≤ w₁ ^ 2 + w₂ ^ 2 := by
  have h2 : (T * w₁) ^ 2 + (T * w₂) ^ 2 = T ^ 2 * (w₁ ^ 2 + w₂ ^ 2) := by ring
  have hT_id : T ^ 2 * (4 * r ^ 2) = 1 := by
    rw [hr]; field_simp [hT.ne']; ring
  nlinarith [sq_nonneg T]

private lemma le_of_le_mul_of_le_one {δ a b : ℝ} (ha : 0 ≤ a)
    (h1 : δ ≤ a * b) (hb : b ≤ 1) : δ ≤ a := by
  nlinarith

private lemma asympSimOn_simplePair_of_isRieszBasis {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) {A B : ℝ}
    (hriesz : IsRieszBasis ℂ Φ A B) (j : Fin 2) :
    AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
      (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
      (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ) := by
  obtain ⟨b, T, hTb⟩ := isRieszBasis_iff_exists_hilbertBasis_cle.mp ⟨A, B, hriesz⟩
  let T_symm_clm : HillSpace →L[ℂ] HillSpace := (T.symm : HillSpace →L[ℂ] HillSpace)
  have hTsymm_pos : 0 < ‖T_symm_clm‖ := by
    by_contra! hle
    have hzero : T_symm_clm = 0 := norm_le_zero_iff.mp hle
    have hi₀ : ι := normalEquiv hΦ (Sum.inl ⟨0, by omega⟩)
    have h1 := congrArg (fun S : HillSpace →L[ℂ] HillSpace ↦ ‖S (Φ hi₀)‖) hzero
    rw [zero_apply, norm_zero] at h1
    have h2 : T_symm_clm (Φ hi₀) = b hi₀ := by
      change T.symm (Φ hi₀) = b hi₀
      rw [← hTb hi₀, T.symm_apply_apply]
    rw [h2, b.orthonormal.1 hi₀] at h1
    norm_num at h1
  have hriesz_low : ∀ {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (c₀ c₁ : ℂ),
      ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 ≤ (‖T_symm_clm‖ * ‖c₀ • Φ i₀ + c₁ • Φ i₁‖) ^ 2 := by
    intro i₀ i₁ hi c₀ c₁
    have horth : ⟪c₀ • b i₀, c₁ • b i₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hi, mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [norm_smul, norm_smul, b.orthonormal.1 i₀, b.orthonormal.1 i₁, mul_one, mul_one] at hpyth
    have hpyth_sq : ‖c₀ • b i₀ + c₁ • b i₁‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
      simpa only [sq] using hpyth
    have hpre : T_symm_clm (c₀ • Φ i₀ + c₁ • Φ i₁) = c₀ • b i₀ + c₁ • b i₁ := by
      change T.symm (c₀ • Φ i₀ + c₁ • Φ i₁) = c₀ • b i₀ + c₁ • b i₁
      rw [map_add, map_smul, map_smul, ← hTb i₀, ← hTb i₁, T.symm_apply_apply, T.symm_apply_apply]
    have hnorm_le : ‖c₀ • b i₀ + c₁ • b i₁‖ ≤ ‖T_symm_clm‖ * ‖c₀ • Φ i₀ + c₁ • Φ i₁‖ := by
      rw [← hpre]; exact T_symm_clm.le_opNorm _
    rw [← hpyth_sq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact hnorm_le)
  let r_inv : ℝ := 1 / (2 * ‖T_symm_clm‖)
  have hr_pos : 0 < r_inv := by positivity
  let δ_sim : ℝ := min (r_inv / 4) (1 / 2)
  have hδ_pos : 0 < δ_sim := by positivity
  have hδ_le_half : δ_sim ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N_dec, C_dec, hC_dec, hN_dec, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  let N_big : ℕ := max (normalCutoff hΦ + 1)
    (max N_dec (max (Nat.ceil (4 * C_dec) + 4)
      (max (Nat.ceil (16 * C_dec / r_inv) + 2) (Nat.ceil (4 * C_dec ^ 2 / r_inv) + 2))))
  have hε_sq : ((-1 : ℂ) ^ ν) ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  rw [asympSimOn_def]
  refine ⟨δ_sim / 2, 2 / δ_sim, by positivity, ?_, ?_⟩
  · have h1 : δ_sim / 2 ≤ 1 / 4 := by linarith
    have h2 : (4 : ℝ) ≤ 2 / δ_sim := by
      rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨N_big, fun m hm hm_simp ↦ ?_⟩
    have hm_cut : normalCutoff hΦ < m := by
      have : normalCutoff hΦ + 1 ≤ m := (le_max_left _ _).trans hm
      omega
    have hm_thresh : spectralThreshold ν q ≤ m :=
      (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
    have hm_dec : N_dec ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hm_c1 : Nat.ceil (4 * C_dec) + 4 ≤ m :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
    have hm_c2 : Nat.ceil (16 * C_dec / r_inv) + 2 ≤ m :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hm
    have hm_c3 : Nat.ceil (4 * C_dec ^ 2 / r_inv) + 2 ≤ m :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let Ψ₀ := normalPairVec hΦ 0 m
    let Ψ₁ := normalPairVec hΦ 1 m
    have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
    obtain ⟨lam₀, lam₁, hd₀, hd₁, hlam_ne, hΨ₀_norm, hΨ₁_norm, heig₀, heig₁⟩ :=
      ((hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).2).mp hm_simp
    rw [isPairNormalBasis_def] at hpair
    have hmem_pair : ∀ k : Fin 2, normalPairVec hΦ k m ∈ LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
      intro k
      have h1 : normalPairVec hΦ k m ∈ Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) := by
        fin_cases k
        · exact Submodule.subset_span (Set.mem_insert Ψ₀ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem Ψ₀ (Set.mem_singleton Ψ₁))
      rw [hpair.2.1, pairProjection_def] at h1
      exact h1
    have hlam₀_rad : ‖lam₀ - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
      let v₀ : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
        ⟨Ψ₀, hmem_pair 0⟩
      refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v₀) ⟨?_, ?_⟩)
      · rw [Module.End.mem_eigenspace_iff]
        exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v₀ lam₀).mpr heig₀
      · intro hv0
        have : Ψ₀ = 0 := congrArg Subtype.val hv0
        dsimp only [Ψ₀] at this
        rw [this, norm_zero] at hΨ₀_norm
        exact zero_ne_one hΨ₀_norm
    have hlam₁_rad : ‖lam₁ - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
      let v₁ : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
        ⟨Ψ₁, hmem_pair 1⟩
      refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v₁) ⟨?_, ?_⟩)
      · rw [Module.End.mem_eigenspace_iff]
        exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v₁ lam₁).mpr heig₁
      · intro hv1
        have : Ψ₁ = 0 := congrArg Subtype.val hv1
        dsimp only [Ψ₁] at this
        rw [this, norm_zero] at hΨ₁_norm
        exact zero_ne_one hΨ₁_norm
    have hbilin0 : hillBilinear Ψ₀ Ψ₁ = 0 := by
      have hgreen := hillBilinear_hillOperator_eq hε_sq hq ⟨Ψ₀, hd₀⟩ ⟨Ψ₁, hd₁⟩
      rw [heig₀, heig₁, hillBilinear_smul_left, hillBilinear_smul_right] at hgreen
      have hdiff : (lam₀ - lam₁) * hillBilinear Ψ₀ Ψ₁ = 0 := by linear_combination hgreen
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne)
    obtain ⟨hh₀_pos, hh₀_neg, hh₀_norm, hsq₀⟩ :=
      hdec m hm_dec lam₀ hlam₀_rad.le ⟨Ψ₀, hd₀⟩ heig₀ hΨ₀_norm
    obtain ⟨hh₁_pos, hh₁_neg, hh₁_norm, hsq₁⟩ :=
      hdec m hm_dec lam₁ hlam₁_rad.le ⟨Ψ₁, hd₁⟩ heig₁ hΨ₁_norm
    let u₀ : ℂ := ⟪hillMode ν (m : ℤ), Ψ₀⟫_ℂ
    let v₀ : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), Ψ₀⟫_ℂ
    let u₁ : ℂ := ⟪hillMode ν (m : ℤ), Ψ₁⟫_ℂ
    let v₁ : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), Ψ₁⟫_ℂ
    let h₀ : HillSpace := Ψ₀ - u₀ • hillMode ν (m : ℤ) - v₀ • hillMode ν (-(m : ℤ) - (ν : ℤ))
    let h₁ : HillSpace := Ψ₁ - u₁ • hillMode ν (m : ℤ) - v₁ • hillMode ν (-(m : ℤ) - (ν : ℤ))
    have hΨ₀_eq : Ψ₀ = u₀ • hillMode ν (m : ℤ) + v₀ • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₀ := by
      dsimp only [h₀]; abel
    have hΨ₁_eq : Ψ₁ = u₁ • hillMode ν (m : ℤ) + v₁ • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₁ := by
      dsimp only [h₁]; abel
    have hu₀_le : ‖u₀‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one])
    have hv₀_le : ‖v₀‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one])
    have hu₁_le : ‖u₁‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one])
    have hv₁_le : ‖v₁‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one])
    have hC_m_le : C_dec / (m : ℝ) ≤ r_inv / 16 := by
      have hm_ge : 16 * C_dec / r_inv ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have h1 : 16 * C_dec ≤ (m : ℝ) * r_inv := (div_le_iff₀ hr_pos).mp hm_ge
      linarith
    have hC2_m2_le : C_dec ^ 2 / (m : ℝ) ^ 2 ≤ r_inv / 4 := by
      have hm_ge : 4 * C_dec ^ 2 / r_inv ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 4 * C_dec ^ 2 ≤ (m : ℝ) * r_inv := (div_le_iff₀ hr_pos).mp hm_ge
      nlinarith
    have hsum_uv_le : ‖u₀ * v₁ + v₀ * u₁‖ ≤ r_inv / 4 := by
      have hb := hillBilinear_of_mode_decomp (by omega : 1 ≤ m) hΨ₀_eq hΨ₁_eq
        hh₀_pos hh₀_neg hh₁_pos hh₁_neg
      rw [hbilin0] at hb
      have heq : u₀ * v₁ + v₀ * u₁ = -hillBilinear h₀ h₁ := by linear_combination -hb
      rw [heq, norm_neg]
      calc
        ‖hillBilinear h₀ h₁‖ ≤ ‖h₀‖ * ‖h₁‖ := norm_hillBilinear_le h₀ h₁
        _ ≤ (C_dec / (m : ℝ)) * (C_dec / (m : ℝ)) :=
            mul_le_mul hh₀_norm hh₁_norm (norm_nonneg _) (by positivity)
        _ = C_dec ^ 2 / (m : ℝ) ^ 2 := by ring
        _ ≤ r_inv / 4 := hC2_m2_le
    let Δ_det : ℂ := u₀ * v₁ - u₁ * v₀
    let w₁ : HillSpace := v₁ • Ψ₀ - v₀ • Ψ₁
    let w₂ : HillSpace := u₁ • Ψ₀ - u₀ • Ψ₁
    have hw₁_eq : w₁ = Δ_det • hillMode ν (m : ℤ) + (v₁ • h₀ - v₀ • h₁) := by
      dsimp only [w₁, Δ_det]
      conv_lhs => rw [hΨ₀_eq, hΨ₁_eq]
      simp only [smul_add, sub_smul, smul_smul]
      rw [mul_comm v₁ u₀, mul_comm v₀ u₁, mul_comm v₁ v₀]
      abel
    have hw₂_eq : w₂ = (-Δ_det) • hillMode ν (-(m : ℤ) - (ν : ℤ)) + (u₁ • h₀ - u₀ • h₁) := by
      dsimp only [w₂, Δ_det]
      conv_lhs => rw [hΨ₀_eq, hΨ₁_eq]
      simp only [smul_add, neg_smul, sub_smul, smul_smul]
      rw [mul_comm u₁ u₀, mul_comm u₁ v₀, mul_comm u₀ v₁]
      abel
    have hw₁_le : ‖w₁‖ ≤ ‖Δ_det‖ + r_inv / 8 := by
      rw [hw₁_eq]
      calc
        ‖Δ_det • hillMode ν (m : ℤ) + (v₁ • h₀ - v₀ • h₁)‖
            ≤ ‖Δ_det • hillMode ν (m : ℤ)‖ + (‖v₁ • h₀‖ + ‖v₀ • h₁‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ = ‖Δ_det‖ + (‖v₁‖ * ‖h₀‖ + ‖v₀‖ * ‖h₁‖) := by
              rw [norm_smul, norm_hillMode, mul_one, norm_smul, norm_smul]
        _ ≤ ‖Δ_det‖ + (1 * (C_dec / (m : ℝ)) + 1 * (C_dec / (m : ℝ))) := by gcongr
        _ ≤ ‖Δ_det‖ + r_inv / 8 := by linarith
    have hw₂_le : ‖w₂‖ ≤ ‖Δ_det‖ + r_inv / 8 := by
      rw [hw₂_eq]
      calc
        ‖(-Δ_det) • hillMode ν (-(m : ℤ) - (ν : ℤ)) + (u₁ • h₀ - u₀ • h₁)‖
            ≤ ‖(-Δ_det) • hillMode ν (-(m : ℤ) - (ν : ℤ))‖ + (‖u₁ • h₀‖ + ‖u₀ • h₁‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ = ‖Δ_det‖ + (‖u₁‖ * ‖h₀‖ + ‖u₀‖ * ‖h₁‖) := by
              rw [norm_smul, norm_neg, norm_hillMode, mul_one, norm_smul, norm_smul]
        _ ≤ ‖Δ_det‖ + (1 * (C_dec / (m : ℝ)) + 1 * (C_dec / (m : ℝ))) := by gcongr
        _ ≤ ‖Δ_det‖ + r_inv / 8 := by linarith
    have hi_ne : normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 0)) ≠
        normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 1)) := by
      intro heq
      have h1 := (normalEquiv hΦ).injective heq
      have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inr.inj h1)
      exact Fin.zero_ne_one h2
    have hw₁_low : ‖v₁‖ ^ 2 + ‖v₀‖ ^ 2 ≤ (‖T_symm_clm‖ * ‖w₁‖) ^ 2 := by
      have h := hriesz_low hi_ne v₁ (-v₀)
      have hw_eq : w₁ = v₁ • Φ (normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 0))) +
          (-v₀) • Φ (normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 1))) := by
        dsimp only [w₁, Ψ₀, Ψ₁]
        rw [normalPairVec_of_gt hΦ 0 hm_cut, normalPairVec_of_gt hΦ 1 hm_cut, neg_smul,
          sub_eq_add_neg]
      rw [norm_neg, ← hw_eq] at h
      exact h
    have hw₂_low : ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 ≤ (‖T_symm_clm‖ * ‖w₂‖) ^ 2 := by
      have h := hriesz_low hi_ne u₁ (-u₀)
      have hw_eq : w₂ = u₁ • Φ (normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 0))) +
          (-u₀) • Φ (normalEquiv hΦ (Sum.inr (⟨m, hm_cut⟩, 1))) := by
        dsimp only [w₂, Ψ₀, Ψ₁]
        rw [normalPairVec_of_gt hΦ 0 hm_cut, normalPairVec_of_gt hΦ 1 hm_cut, neg_smul,
          sub_eq_add_neg]
      rw [norm_neg, ← hw_eq] at h
      exact h
    have hm_ge4 : 4 * C_dec ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hsq₀_ge : 3 / 4 ≤ ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := by
      have h1 := (abs_le.mp hsq₀).1
      have h2 := div_sq_le_quarter (by omega : 1 ≤ m) hm_ge4
      linarith
    have hsq₁_ge : 3 / 4 ≤ ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
      have h1 := (abs_le.mp hsq₁).1
      have h2 := div_sq_le_quarter (by omega : 1 ≤ m) hm_ge4
      linarith
    have hw_sq : 4 * r_inv ^ 2 ≤ ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 :=
      norm_sq_add_ge_of_inv_mul hTsymm_pos rfl (by linarith)
    have hlow_Δ : 4 * r_inv ^ 2 ≤
        (‖u₀ * v₁ - u₁ * v₀‖ + r_inv / 8) ^ 2 + (‖u₀ * v₁ - u₁ * v₀‖ + r_inv / 8) ^ 2 :=
      hw_sq.trans (add_le_add
        (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hw₁_le))
        (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hw₂_le)))
    obtain ⟨hu₀v₁_ge, hv₀u₁_ge⟩ := det_lower_bound_of_anti_and_gram hr_pos hsum_uv_le hlow_Δ
    have hall_ge : ∀ k : Fin 2, δ_sim ≤ ‖⟪hillMode ν (m : ℤ), normalPairVec hΦ k m⟫_ℂ‖ ∧
        δ_sim ≤ ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ k m⟫_ℂ‖ := by
      intro k
      have hδ_le_r : δ_sim ≤ r_inv / 4 := min_le_left _ _
      fin_cases k
      · exact ⟨hδ_le_r.trans (le_of_le_mul_of_le_one (norm_nonneg _) hu₀v₁_ge hv₁_le),
          hδ_le_r.trans (le_of_le_mul_of_le_one (norm_nonneg _) hv₀u₁_ge hu₁_le)⟩
      · exact ⟨hδ_le_r.trans (le_of_le_mul_of_le_one (norm_nonneg _)
            (by rwa [mul_comm] at hv₀u₁_ge) hv₀_le),
          hδ_le_r.trans (le_of_le_mul_of_le_one (norm_nonneg _)
            (by rwa [mul_comm] at hu₀v₁_ge) hu₀_le)⟩
    have hall_le : ‖⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ‖ ≤ 1 ∧
        ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ‖ ≤ 1 := by
      fin_cases j
      · exact ⟨hu₀_le, hv₀_le⟩
      · exact ⟨hu₁_le, hv₁_le⟩
    obtain ⟨hu_ge, hv_ge⟩ := hall_ge j
    obtain ⟨hu_le, hv_le⟩ := hall_le
    rw [norm_div]
    refine ⟨?_, ?_⟩
    · have h1 : δ_sim / 1 ≤ ‖⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ‖ /
          ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ‖ :=
        div_le_div₀ (norm_nonneg _) hu_ge (hδ_pos.trans_le hv_ge) hv_le
      linarith
    · have h1 : ‖⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ‖ /
          ‖⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ‖ ≤ 1 / δ_sim :=
        div_le_div₀ zero_le_one hu_le hδ_pos hv_ge
      have h2 : 1 / δ_sim < 2 / δ_sim := div_lt_div_of_pos_right one_lt_two hδ_pos
      exact h1.trans_lt h2

/-! ### Reverse implication `(iii) ⇒ (i)` via Bari's theorem -/

private noncomputable def tailIndexEquiv {ν N₀ M_cut : ℕ} (hν : ν = 0 ∨ ν = 1)
    (hN₀_le_M : N₀ ≤ M_cut) :
    ℤ ≃ Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) :=
  let LowMid := Fin (2 * N₀ + 1 + ν) ⊕ (Finset.Ioc N₀ M_cut × Fin 2)
  have hcard_Icc : (Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)).card =
      2 * M_cut + 1 + ν := by rw [Int.card_Icc]; omega
  have hcard_lowMid : Fintype.card LowMid = 2 * M_cut + 1 + ν := by
    dsimp only [LowMid]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Nat.card_Ioc]
    omega
  let e_low : LowMid ≃ {k : ℤ // k ∈ Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)} :=
    Fintype.equivOfCardEq (by simp [hcard_lowMid, hcard_Icc])
  let e_high : ({m : ℕ // M_cut < m} × Fin 2) ≃
      {k : ℤ // k ∉ Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)} :=
    { toFun := fun ⟨m, j⟩ ↦
        if (j : ℕ) = 0 then ⟨(m.1 : ℤ), by simp only [Finset.mem_Icc]; omega⟩
        else ⟨-(m.1 : ℤ) - (ν : ℤ), by simp only [Finset.mem_Icc]; omega⟩
      invFun := fun ⟨k, hk⟩ ↦
        if hpos : 0 ≤ k then
          (⟨k.toNat, by simp only [Finset.mem_Icc] at hk; omega⟩, 0)
        else
          (⟨(-k - (ν : ℤ)).toNat, by
            simp only [Finset.mem_Icc] at hk
            rcases hν with rfl | rfl <;> omega⟩, 1)
      left_inv := fun ⟨⟨m, hm⟩, j⟩ ↦ by
        fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_nonneg, ↓reduceDIte]
          exact Prod.ext (Subtype.ext (Int.toNat_natCast m)) rfl
        · have hneg : ¬ (0 ≤ -(m : ℤ) - (ν : ℤ)) := by omega
          simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, hneg, ↓reduceDIte]
          exact Prod.ext (Subtype.ext (by dsimp only; omega)) rfl
      right_inv := fun ⟨k, hk⟩ ↦ by
        by_cases hpos : 0 ≤ k
        · simp only [hpos, ↓reduceDIte, Fin.val_zero, ↓reduceIte]
          ext; exact Int.toNat_of_nonneg hpos
        · simp only [hpos, ↓reduceDIte, Fin.val_one, one_ne_zero, ↓reduceIte]
          ext; dsimp only; omega }
  let e_split : LowMid ⊕ ({m : ℕ // M_cut < m} × Fin 2) ≃
      Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl j) => Sum.inl j
        | Sum.inl (Sum.inr (⟨m, hm⟩, j)) => Sum.inr (⟨m, (Finset.mem_Ioc.mp hm).1⟩, j)
        | Sum.inr (⟨m, hm⟩, j) => Sum.inr (⟨m, lt_of_le_of_lt hN₀_le_M hm⟩, j)
      invFun := fun y ↦ match y with
        | Sum.inl j => Sum.inl (Sum.inl j)
        | Sum.inr (⟨m, hm⟩, j) =>
          if hle : m ≤ M_cut then Sum.inl (Sum.inr (⟨m, Finset.mem_Ioc.mpr ⟨hm, hle⟩⟩, j))
          else Sum.inr (⟨m, lt_of_not_ge hle⟩, j)
      left_inv := fun x ↦ by
        rcases x with (j | ⟨⟨m, hm⟩, j⟩) | ⟨⟨m, hm⟩, j⟩
        · rfl
        · dsimp only; split_ifs with h
          · rfl
          · exact absurd (Finset.mem_Ioc.mp hm).2 h
        · have hnot : ¬ (m ≤ M_cut) := not_le.mpr hm
          dsimp only; split_ifs
          rfl
      right_inv := fun y ↦ by
        rcases y with j | ⟨⟨m, hm⟩, j⟩
        · rfl
        · dsimp only; split_ifs <;> rfl }
  (Equiv.Set.sumCompl _).symm.trans ((Equiv.sumCongr e_low.symm e_high.symm).trans e_split)

private lemma tailIndexEquiv_of_nonneg {ν N₀ M_cut : ℕ} (hν : ν = 0 ∨ ν = 1)
    (hN₀_le_M : N₀ ≤ M_cut) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)) (hpos : 0 ≤ k) :
    tailIndexEquiv hν hN₀_le_M k =
      Sum.inr (⟨k.toNat, by simp only [Finset.mem_Icc] at hk; omega⟩, 0) := by
  dsimp only [tailIndexEquiv, Equiv.trans_apply]
  have hsc : (Equiv.Set.sumCompl
      (Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ) : Set ℤ)).symm k = Sum.inr ⟨k, hk⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_notMem hk
  rw [hsc]
  simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs
  rfl

private lemma tailIndexEquiv_of_neg {ν N₀ M_cut : ℕ} (hν : ν = 0 ∨ ν = 1)
    (hN₀_le_M : N₀ ≤ M_cut) {k : ℤ}
    (hk : k ∉ Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)) (hneg : ¬ 0 ≤ k) :
    tailIndexEquiv hν hN₀_le_M k =
      Sum.inr (⟨(-k - (ν : ℤ)).toNat, by
        simp only [Finset.mem_Icc] at hk
        rcases hν with rfl | rfl <;> omega⟩, 1) := by
  dsimp only [tailIndexEquiv, Equiv.trans_apply]
  have hsc : (Equiv.Set.sumCompl
      (Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ) : Set ℤ)).symm k = Sum.inr ⟨k, hk⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_notMem hk
  rw [hsc]
  simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs
  rfl

private lemma isRieszBasis_of_finiteJordanChains_and_exists_asympSim {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) (hfinJ : HasFiniteJordanChains ν q)
    (hasymp : ∃ j : Fin 2, AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
      (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
      (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ)) :
    ∃ A B : ℝ, IsRieszBasis ℂ Φ A B := by
  simp_rw [asympSimOn_def] at hasymp
  obtain ⟨j₀, c₁, c₂, hc₁, hc₁₂, hasymp_ev⟩ := hasymp
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  have hnoJ_ev := hasFiniteJordanChains_iff_eventually.mp hfinJ
  obtain ⟨N_dec, C_dec, hC_dec, hN_dec, hdec⟩ :=
    exists_eigenfunction_mode_decomposition ν hq (localizationRadius q)
  let δ₀ : ℝ := min (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  rw [Filter.eventually_atTop] at hasymp_ev hnoJ_ev
  obtain ⟨N_a, hN_a⟩ := hasymp_ev
  obtain ⟨N_j, hN_j⟩ := hnoJ_ev
  let N₀ : ℕ := normalCutoff hΦ
  let N₂ : ℕ := max (N₀ + 2) (max N_a (max N_j (max N_dec
    (max (Nat.ceil (4 * C_dec) + 4) (Nat.ceil (4 * C_dec ^ 2 / δ₀) + 4)))))
  have hN₂_pos : 1 ≤ N₂ := by
    have : N₀ + 2 ≤ N₂ := le_max_left _ _; omega
  let u₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ 0 m⟫_ℂ
  let v₀ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ 0 m⟫_ℂ
  let u₁ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ 1 m⟫_ℂ
  let v₁ : ℕ → ℂ := fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ 1 m⟫_ℂ
  have hε_sq : ((-1 : ℂ) ^ ν) ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hpair_prop : ∀ m : ℕ, N₂ ≤ m →
      (‖u₀ m‖ ≤ 1 ∧ ‖v₀ m‖ ≤ 1 ∧ ‖u₁ m‖ ≤ 1 ∧ ‖v₁ m‖ ≤ 1) ∧
      δ₀ / 2 ≤ ‖u₀ m * v₁ m - u₁ m * v₀ m‖ ∧
      ‖normalPairVec hΦ 0 m - (u₀ m • hillMode ν (m : ℤ) +
        v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)))‖ ≤ C_dec / (m : ℝ) ∧
      ‖normalPairVec hΦ 1 m - (u₁ m • hillMode ν (m : ℤ) +
        v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ)))‖ ≤ C_dec / (m : ℝ) := by
    intro m hm
    have hm_cut : N₀ < m := by
      have : N₀ + 2 ≤ m := (le_max_left _ _).trans hm; omega
    have hm_thresh : spectralThreshold ν q ≤ m :=
      (spectralThreshold_le_normalCutoff hΦ).trans (le_of_lt hm_cut)
    have hm_Na : N_a ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hm_Nj : N_j ≤ m :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
    have hm_dec : N_dec ≤ m :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hm
    have hm_c1 : Nat.ceil (4 * C_dec) + 4 ≤ m :=
      (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans hm
    have hm_c2 : Nat.ceil (4 * C_dec ^ 2 / δ₀) + 4 ≤ m :=
      (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC_m2_le : C_dec / (m : ℝ) ^ 2 ≤ 1 / 4 := by
      have hm_ge : 4 * C_dec ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hC2_m2_le : C_dec ^ 2 / (m : ℝ) ^ 2 ≤ δ₀ / 4 := by
      have hm_ge : 4 * C_dec ^ 2 / δ₀ ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 4 * C_dec ^ 2 ≤ (m : ℝ) * δ₀ := (div_le_iff₀ hδ₀_pos).mp hm_ge
      nlinarith
    let Ψ₀ := normalPairVec hΦ 0 m
    let Ψ₁ := normalPairVec hΦ 1 m
    have hpair := isPairNormalBasis_normalPairVec hΦ hm_cut
    have hnoJ := hN_j m hm_Nj
    have hnot_b3 : ¬ ∃ (lam : ℂ) (hd₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
        (hd₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
        ‖Ψ₀‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, hd₀⟩ = lam • Ψ₀ ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, hd₁⟩ - lam • Ψ₁ = Ψ₀ := by
      rw [← (hpair.hasJordanChainAt_iff_branch3 hν hq hm_thresh).1]; exact hnoJ
    have hpair_basis := hpair
    rw [isPairNormalBasis_def] at hpair
    have hmem_pair : ∀ k : Fin 2, normalPairVec hΦ k m ∈ LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
      intro k
      have h1 : normalPairVec hΦ k m ∈ Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) := by
        fin_cases k
        · exact Submodule.subset_span (Set.mem_insert Ψ₀ _)
        · exact Submodule.subset_span (Set.mem_insert_of_mem Ψ₀ (Set.mem_singleton Ψ₁))
      rw [hpair.2.1, pairProjection_def] at h1
      exact h1
    rcases hpair.2.2 with ⟨lam₀, lam₁, hd₀, hd₁, hlam_ne, hΨ₀_norm, hΨ₁_norm, heig₀, heig₁⟩ |
        ⟨lam, hd₀, hd₁, hΨ₀_norm, hΨ₁_norm, horth, heig₀, heig₁⟩ | hb3
    · have hlam₀_rad : ‖lam₀ - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
        let v_e : LinearMap.range
            (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
          ⟨Ψ₀, hmem_pair 0⟩
        refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
          (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e) ⟨?_, ?_⟩)
        · rw [Module.End.mem_eigenspace_iff]
          exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam₀).mpr heig₀
        · intro hv0
          have : Ψ₀ = 0 := congrArg Subtype.val hv0
          dsimp only [Ψ₀] at this
          rw [this, norm_zero] at hΨ₀_norm
          exact zero_ne_one hΨ₀_norm
      have hlam₁_rad : ‖lam₁ - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
        let v_e : LinearMap.range
            (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
          ⟨Ψ₁, hmem_pair 1⟩
        refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
          (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e) ⟨?_, ?_⟩)
        · rw [Module.End.mem_eigenspace_iff]
          exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam₁).mpr heig₁
        · intro hv1
          have : Ψ₁ = 0 := congrArg Subtype.val hv1
          dsimp only [Ψ₁] at this
          rw [this, norm_zero] at hΨ₁_norm
          exact zero_ne_one hΨ₁_norm
      obtain ⟨hh₀_pos, hh₀_neg, hh₀_norm, hsq₀⟩ :=
        hdec m hm_dec lam₀ hlam₀_rad.le ⟨Ψ₀, hd₀⟩ heig₀ hΨ₀_norm
      obtain ⟨hh₁_pos, hh₁_neg, hh₁_norm, hsq₁⟩ :=
        hdec m hm_dec lam₁ hlam₁_rad.le ⟨Ψ₁, hd₁⟩ heig₁ hΨ₁_norm
      have hbnd_m : ‖u₀ m‖ ≤ 1 ∧ ‖v₀ m‖ ≤ 1 ∧ ‖u₁ m‖ ≤ 1 ∧ ‖v₁ m‖ ≤ 1 :=
        ⟨(norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one])⟩
      have hsq₀_ge : 3 / 4 ≤ ‖u₀ m‖ ^ 2 + ‖v₀ m‖ ^ 2 := by
        have h1 := (abs_le.mp hsq₀).1; linarith
      have hsq₁_ge : 3 / 4 ≤ ‖u₁ m‖ ^ 2 + ‖v₁ m‖ ^ 2 := by
        have h1 := (abs_le.mp hsq₁).1; linarith
      have hbilin0 : hillBilinear Ψ₀ Ψ₁ = 0 := by
        have hgreen := hillBilinear_hillOperator_eq hε_sq hq ⟨Ψ₀, hd₀⟩ ⟨Ψ₁, hd₁⟩
        rw [heig₀, heig₁, hillBilinear_smul_left, hillBilinear_smul_right] at hgreen
        have hdiff : (lam₀ - lam₁) * hillBilinear Ψ₀ Ψ₁ = 0 := by linear_combination hgreen
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne)
      let h₀ : HillSpace :=
        Ψ₀ - u₀ m • hillMode ν (m : ℤ) - v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
      let h₁ : HillSpace :=
        Ψ₁ - u₁ m • hillMode ν (m : ℤ) - v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
      have hΨ₀_eq : Ψ₀ = u₀ m • hillMode ν (m : ℤ) +
          v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₀ := by dsimp only [h₀]; abel
      have hΨ₁_eq : Ψ₁ = u₁ m • hillMode ν (m : ℤ) +
          v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₁ := by dsimp only [h₁]; abel
      have hsum_uv_le : ‖u₀ m * v₁ m + v₀ m * u₁ m‖ ≤ δ₀ / 4 := by
        have hb := hillBilinear_of_mode_decomp (by omega : 1 ≤ m) hΨ₀_eq hΨ₁_eq
          hh₀_pos hh₀_neg hh₁_pos hh₁_neg
        rw [hbilin0] at hb
        have heq : u₀ m * v₁ m + v₀ m * u₁ m = -hillBilinear h₀ h₁ := by linear_combination -hb
        rw [heq, norm_neg]
        calc
          ‖hillBilinear h₀ h₁‖ ≤ ‖h₀‖ * ‖h₁‖ := norm_hillBilinear_le h₀ h₁
          _ ≤ (C_dec / (m : ℝ)) * (C_dec / (m : ℝ)) :=
              mul_le_mul hh₀_norm hh₁_norm (norm_nonneg _) (by positivity)
          _ = C_dec ^ 2 / (m : ℝ) ^ 2 := by ring
          _ ≤ δ₀ / 4 := hC2_m2_le
      have hm_simp : IsSimplePairAt ν q m :=
        ((hpair_basis.hasJordanChainAt_iff_branch3 hν hq hm_thresh).2).mpr
          ⟨lam₀, lam₁, hd₀, hd₁, hlam_ne, hΨ₀_norm, hΨ₁_norm, heig₀, heig₁⟩
      have hratio_j₀ : c₁ < ‖(if j₀ = 0 then u₀ m else u₁ m) /
          (if j₀ = 0 then v₀ m else v₁ m)‖ ∧
          ‖(if j₀ = 0 then u₀ m else u₁ m) / (if j₀ = 0 then v₀ m else v₁ m)‖ < c₂ := by
        fin_cases j₀
        · exact hN_a m hm_Na hm_simp
        · exact hN_a m hm_Na hm_simp
      have hdet_m : δ₀ / 2 ≤ ‖u₀ m * v₁ m - u₁ m * v₀ m‖ :=
        det_lower_bound_of_ratio hc₁ hc₂ rfl hsq₀_ge hsq₁_ge hsum_uv_le j₀ hratio_j₀
      refine ⟨hbnd_m, hdet_m, ?_, ?_⟩
      · simpa only [Ψ₀, u₀, v₀, sub_sub] using hh₀_norm
      · simpa only [Ψ₁, u₁, v₁, sub_sub] using hh₁_norm
    · have hlam_rad : ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
        let v_e : LinearMap.range
            (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap :=
          ⟨Ψ₀, hmem_pair 0⟩
        refine norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator hν hq hm_thresh
          (Module.End.hasEigenvalue_of_hasEigenvector (x := v_e) ⟨?_, ?_⟩)
        · rw [Module.End.mem_eigenspace_iff]
          exact (pairOperator_apply_eq_smul_iff hν hq hm_thresh v_e lam).mpr heig₀
        · intro hv0
          have : Ψ₀ = 0 := congrArg Subtype.val hv0
          dsimp only [Ψ₀] at this
          rw [this, norm_zero] at hΨ₀_norm
          exact zero_ne_one hΨ₀_norm
      obtain ⟨hh₀_pos, hh₀_neg, hh₀_norm, hsq₀⟩ :=
        hdec m hm_dec lam hlam_rad.le ⟨Ψ₀, hd₀⟩ heig₀ hΨ₀_norm
      obtain ⟨hh₁_pos, hh₁_neg, hh₁_norm, hsq₁⟩ :=
        hdec m hm_dec lam hlam_rad.le ⟨Ψ₁, hd₁⟩ heig₁ hΨ₁_norm
      have hbnd_m : ‖u₀ m‖ ≤ 1 ∧ ‖v₀ m‖ ≤ 1 ∧ ‖u₁ m‖ ≤ 1 ∧ ‖v₁ m‖ ≤ 1 :=
        ⟨(norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₀_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one]),
         (norm_inner_le_norm _ _).trans (by rw [norm_hillMode, hΨ₁_norm, mul_one])⟩
      have hsq₀_ge : 3 / 4 ≤ ‖u₀ m‖ ^ 2 + ‖v₀ m‖ ^ 2 := by
        have h1 := (abs_le.mp hsq₀).1; linarith
      have hsq₁_ge : 3 / 4 ≤ ‖u₁ m‖ ^ 2 + ‖v₁ m‖ ^ 2 := by
        have h1 := (abs_le.mp hsq₁).1; linarith
      let h₀ : HillSpace :=
        Ψ₀ - u₀ m • hillMode ν (m : ℤ) - v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
      let h₁ : HillSpace :=
        Ψ₁ - u₁ m • hillMode ν (m : ℤ) - v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
      have hΨ₀_eq : Ψ₀ = u₀ m • hillMode ν (m : ℤ) +
          v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₀ := by dsimp only [h₀]; abel
      have hΨ₁_eq : Ψ₁ = u₁ m • hillMode ν (m : ℤ) +
          v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₁ := by dsimp only [h₁]; abel
      have hne_modes : (m : ℤ) ≠ -(m : ℤ) - (ν : ℤ) := by omega
      have hinner_eq : ⟪Ψ₀, Ψ₁⟫_ℂ = star (u₀ m) * u₁ m + star (v₀ m) * v₁ m + ⟪h₀, h₁⟫_ℂ := by
        have h0p : ⟪hillModeBasis ν (m : ℤ), h₀⟫_ℂ = 0 := by
          rw [hillModeBasis_apply]; exact hh₀_pos
        have h0n : ⟪hillModeBasis ν (-(m : ℤ) - (ν : ℤ)), h₀⟫_ℂ = 0 := by
          rw [hillModeBasis_apply]; exact hh₀_neg
        have h1p : ⟪hillModeBasis ν (m : ℤ), h₁⟫_ℂ = 0 := by
          rw [hillModeBasis_apply]; exact hh₁_pos
        have h1n : ⟪hillModeBasis ν (-(m : ℤ) - (ν : ℤ)), h₁⟫_ℂ = 0 := by
          rw [hillModeBasis_apply]; exact hh₁_neg
        conv_lhs => rw [hΨ₀_eq, hΨ₁_eq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          ← hillModeBasis_apply, orthonormal_iff_ite.mp (hillModeBasis ν).orthonormal,
          hne_modes, hne_modes.symm, ↓reduceIte, h1p, h1n]
        rw [← inner_conj_symm h₀ (hillModeBasis ν (m : ℤ)), h0p, map_zero,
          ← inner_conj_symm h₀ (hillModeBasis ν (-(m : ℤ) - (ν : ℤ))), h0n, map_zero]
        simp only [starRingEnd_apply, mul_zero, mul_one, add_zero, zero_add]
        ring
      rw [horth] at hinner_eq
      have hgram_le : ‖u₀ m * star (u₁ m) + v₀ m * star (v₁ m)‖ ≤ 1 / 4 := by
        have hstar : u₀ m * star (u₁ m) + v₀ m * star (v₁ m) =
            star (star (u₀ m) * u₁ m + star (v₀ m) * v₁ m) := by
          simp only [star_add, star_mul, star_star]; ring
        have heq : star (u₀ m) * u₁ m + star (v₀ m) * v₁ m = -⟪h₀, h₁⟫_ℂ := by
          linear_combination hinner_eq.symm
        rw [hstar, norm_star, heq, norm_neg]
        calc
          ‖⟪h₀, h₁⟫_ℂ‖ ≤ ‖h₀‖ * ‖h₁‖ := norm_inner_le_norm h₀ h₁
          _ ≤ (C_dec / (m : ℝ)) * (C_dec / (m : ℝ)) :=
              mul_le_mul hh₀_norm hh₁_norm (norm_nonneg _) (by positivity)
          _ = C_dec ^ 2 / (m : ℝ) ^ 2 := by ring
          _ ≤ δ₀ / 4 := hC2_m2_le
          _ ≤ 1 / 4 := by linarith [min_le_left (1 / 2) (min (c₁ / 2) (1 / (2 * c₂)))]
      have hdet_ge : δ₀ / 2 ≤ ‖u₀ m * v₁ m - u₁ m * v₀ m‖ :=
        det_lower_bound_of_orth (min_le_left _ _) hsq₀_ge hsq₁_ge hgram_le
      refine ⟨hbnd_m, hdet_ge, ?_, ?_⟩
      · simpa only [Ψ₀, u₀, v₀, sub_sub] using hh₀_norm
      · simpa only [Ψ₁, u₁, v₁, sub_sub] using hh₁_norm
    · exact absurd hb3 hnot_b3
  obtain ⟨A, hA_apply⟩ := exists_pair_exchange_cle hν hN₂_pos u₀ v₀ u₁ v₁ (half_pos hδ₀_pos)
    (fun m hm ↦ (hpair_prop m hm).1) (fun m hm ↦ (hpair_prop m hm).2.1)
  let M_cut : ℕ := N₂ - 1
  have hN₀_le_M : N₀ ≤ M_cut := by
    have : N₀ + 2 ≤ N₂ := le_max_left _ _; omega
  let τ : ℤ ≃ Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) :=
    tailIndexEquiv hν hN₀_le_M
  let σ_tot : ℤ ≃ ι := τ.trans (normalEquiv hΦ)
  let ψ : ℤ → HillSpace := Φ ∘ σ_tot
  let w : ℤ → HillSpace := fun k ↦ A.symm (ψ k)
  have hw_dense : Dense (Submodule.span ℂ (Set.range w) : Set HillSpace) := by
    have hψ_range : Set.range ψ = Set.range Φ := σ_tot.surjective.range_comp Φ
    have hψ_dense : Dense (Submodule.span ℂ (Set.range ψ) : Set HillSpace) := by
      rw [hψ_range]; exact dense_span_range_of_isNormalRootSystem hν hq hΦ
    have hw_span : (Submodule.span ℂ (Set.range w) : Set HillSpace) =
        A.symm '' (Submodule.span ℂ (Set.range ψ) : Set HillSpace) := by
      have hmap : Submodule.span ℂ (Set.range w) =
          (Submodule.span ℂ (Set.range ψ)).map A.symm.toLinearEquiv.toLinearMap := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact ⟨ψ k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
        · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.subset_span ⟨k, rfl⟩
      rw [hmap]
      ext y; simp
    rw [hw_span]
    intro y
    obtain ⟨x, hx⟩ := A.symm.surjective y
    rw [← hx]
    exact image_closure_subset_closure_image A.symm.continuous ⟨x, hψ_dense x, rfl⟩
  let Asymm_clm : HillSpace →L[ℂ] HillSpace := (A.symm : HillSpace →L[ℂ] HillSpace)
  let S_fin : Finset ℤ := Finset.Icc (-(M_cut : ℤ) - (ν : ℤ)) (M_cut : ℤ)
  have hw_tail_le : ∀ k : ℤ, k ∉ S_fin →
      ‖w k - hillModeBasis ν k‖ ^ 2 ≤ (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (k : ℝ) ^ 2 := by
    intro k hk
    have hk_not : ¬ (-(M_cut : ℤ) - (ν : ℤ) ≤ k ∧ k ≤ (M_cut : ℤ)) := by
      simpa only [S_fin, Finset.mem_Icc] using hk
    by_cases hpos : 0 ≤ k
    · let m : ℕ := k.toNat
      have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg hpos
      have hm_ge : N₂ ≤ m := by omega
      have hm_cut : N₀ < m := by omega
      have hψ_k : ψ k = normalPairVec hΦ 0 m := by
        dsimp only [ψ, σ_tot, τ, Function.comp_apply, Equiv.trans_apply]
        rw [tailIndexEquiv_of_nonneg hν hN₀_le_M hk hpos]
        exact (normalPairVec_of_gt hΦ 0 hm_cut).symm
      have hw_diff : w k - hillModeBasis ν k = Asymm_clm (normalPairVec hΦ 0 m -
          (u₀ m • hillMode ν (m : ℤ) + v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)))) := by
        dsimp only [w]
        change A.symm (ψ k) - hillModeBasis ν k = A.symm _
        rw [hψ_k, hillModeBasis_apply, ← hm_eq, ← (hA_apply m hm_ge).1, map_sub,
          A.symm_apply_apply]
      have hnorm_w : ‖w k - hillModeBasis ν k‖ ≤ ‖Asymm_clm‖ * (C_dec / (m : ℝ)) := by
        rw [hw_diff]
        exact (Asymm_clm.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hpair_prop m hm_ge).2.2.1 (norm_nonneg _))
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_cast : (k : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
      rw [hk_cast]
      have hsq : ‖w k - hillModeBasis ν k‖ ^ 2 ≤ (‖Asymm_clm‖ * (C_dec / (m : ℝ))) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact hnorm_w)
      calc
        ‖w k - hillModeBasis ν k‖ ^ 2 ≤ (‖Asymm_clm‖ * (C_dec / (m : ℝ))) ^ 2 := hsq
        _ = (‖Asymm_clm‖ * C_dec) ^ 2 / (m : ℝ) ^ 2 := by ring
        _ ≤ (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (m : ℝ) ^ 2 := by
            gcongr; nlinarith [norm_nonneg Asymm_clm]
    · let m : ℕ := (-k - (ν : ℤ)).toNat
      have hm_eq : -(m : ℤ) - (ν : ℤ) = k := by
        have h1 : ((-k - (ν : ℤ)).toNat : ℤ) = -k - (ν : ℤ) := Int.toNat_of_nonneg (by omega)
        omega
      have hm_ge : N₂ ≤ m := by omega
      have hm_cut : N₀ < m := by omega
      have hψ_k : ψ k = normalPairVec hΦ 1 m := by
        dsimp only [ψ, σ_tot, τ, Function.comp_apply, Equiv.trans_apply]
        rw [tailIndexEquiv_of_neg hν hN₀_le_M hk hpos]
        exact (normalPairVec_of_gt hΦ 1 hm_cut).symm
      have hw_diff : w k - hillModeBasis ν k = Asymm_clm (normalPairVec hΦ 1 m -
          (u₁ m • hillMode ν (m : ℤ) + v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ)))) := by
        dsimp only [w]
        change A.symm (ψ k) - hillModeBasis ν k = A.symm _
        rw [hψ_k, hillModeBasis_apply, ← hm_eq, ← (hA_apply m hm_ge).2, map_sub,
          A.symm_apply_apply]
      have hnorm_w : ‖w k - hillModeBasis ν k‖ ≤ ‖Asymm_clm‖ * (C_dec / (m : ℝ)) := by
        rw [hw_diff]
        exact (Asymm_clm.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hpair_prop m hm_ge).2.2.2 (norm_nonneg _))
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_sq_le : (k : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
        have hk_eq : (k : ℝ) = -((m : ℝ) + (ν : ℝ)) := by
          have h1 : (k : ℝ) = -(m : ℝ) - (ν : ℝ) := by exact_mod_cast hm_eq.symm
          linarith
        have hν_le : (ν : ℝ) ≤ 1 := by rcases hν with rfl | rfl <;> norm_num
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
        rw [hk_eq]
        nlinarith
      have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (by omega))
      have hsq : ‖w k - hillModeBasis ν k‖ ^ 2 ≤ (‖Asymm_clm‖ * (C_dec / (m : ℝ))) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact hnorm_w)
      calc
        ‖w k - hillModeBasis ν k‖ ^ 2 ≤ (‖Asymm_clm‖ * (C_dec / (m : ℝ))) ^ 2 := hsq
        _ = (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (2 * (m : ℝ)) ^ 2 := by ring
        _ ≤ (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hk_sq_pos hk_sq_le
  have hw_sum : Summable (fun k : ℤ ↦ ‖w k - hillModeBasis ν k‖ ^ 2) := by
    let maj : ℤ → ℝ := fun k ↦ if k ∈ S_fin then ‖w k - hillModeBasis ν k‖ ^ 2
      else (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (k : ℝ) ^ 2
    let g_tail : ℤ → ℝ := fun k ↦ if k ∈ S_fin then 0
      else (2 * ‖Asymm_clm‖ * C_dec) ^ 2 / (k : ℝ) ^ 2
    let g_fin : ℤ → ℝ := fun k ↦ if k ∈ S_fin then ‖w k - hillModeBasis ν k‖ ^ 2 else 0
    have h1 : Summable (fun k : ℤ ↦ (2 * ‖Asymm_clm‖ * C_dec) ^ 2 * (1 / (k : ℝ) ^ 2)) :=
      ((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).mul_left _
    have hg_tail : Summable g_tail := by
      refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [g_tail]; split_ifs <;> positivity)
        (fun k ↦ ?_) h1
      dsimp only [g_tail]; split_ifs
      · positivity
      · rw [mul_one_div]
    have hg_fin : Summable g_fin :=
      summable_of_ne_finset_zero (s := S_fin) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
    have hmaj_sum : Summable maj := by
      have heq : maj = fun k ↦ g_fin k + g_tail k := by
        ext k; dsimp only [maj, g_fin, g_tail]; split_ifs <;> ring
      rw [heq]
      exact hg_fin.add hg_tail
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmaj_sum
    dsimp only [maj]
    split_ifs with hk
    · exact le_rfl
    · exact hw_tail_le k hk
  obtain ⟨A₀, B₀, hw_riesz⟩ :=
    exists_isRieszBasis_of_summable_norm_sub_sq (hillModeBasis ν) hw_dense hw_sum
  obtain ⟨b', T', hT'⟩ :=
    isRieszBasis_iff_exists_hilbertBasis_cle.mp ⟨A₀, B₀, hw_riesz⟩
  have hψ_riesz : ∃ A₁ B₁ : ℝ, IsRieszBasis ℂ ψ A₁ B₁ := by
    refine isRieszBasis_iff_exists_hilbertBasis_cle.mpr
      ⟨b', T'.trans A, fun k ↦ ?_⟩
    simp only [ContinuousLinearEquiv.trans_apply, hT' k, w, A.apply_symm_apply]
  obtain ⟨A₁, B₁, hψ_rb⟩ := hψ_riesz
  exact ⟨A₁, B₁, (isRieszBasis_comp_equiv_iff σ_tot).mp hψ_rb⟩

/-! ### Main equivalence theorems (Theorem 2) -/

/-- **Shkalikov–Veliev Riesz-basis equivalence (`arXiv:1407.0216v1`, Theorem 2,
lines 207–219)**: for any $q \in L^1([0, 1]; \mathbb{C})$, $\nu \in \{0, 1\}$, and any normal
system of root functions $\Phi$ of $L_{q, (-1)^\nu}$, the following three assertions are
equivalent:
1. $\Phi$ forms a Riesz basis of $L^2([0, 1]; \mathbb{C})$;
2. $L_{q, (-1)^\nu}$ has at most finitely many Jordan chains and $u_{m, j} \sim v_{m, j}$ on
   simple pairs for both $j \in \{0, 1\}$;
3. $L_{q, (-1)^\nu}$ has at most finitely many Jordan chains and $u_{m, j} \sim v_{m, j}$ on
   simple pairs for at least one $j \in \{0, 1\}$. -/
theorem veliev_rieszBasis_tfae {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) :
    List.TFAE
      [ ∃ A B : ℝ, IsRieszBasis ℂ Φ A B,
        HasFiniteJordanChains ν q ∧ ∀ j : Fin 2,
          AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
            (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
            (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ),
        HasFiniteJordanChains ν q ∧ ∃ j : Fin 2,
          AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
            (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
            (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨A, B, hriesz⟩
    exact ⟨hasFiniteJordanChains_of_isRieszBasis hν hq hΦ hriesz,
      fun j ↦ asympSimOn_simplePair_of_isRieszBasis hν hq hΦ hriesz j⟩
  tfae_have 2 → 3 := fun ⟨hfinJ, hall⟩ ↦ ⟨hfinJ, ⟨0, hall 0⟩⟩
  tfae_have 3 → 1 := fun ⟨hfinJ, hex⟩ ↦
    isRieszBasis_of_finiteJordanChains_and_exists_asympSim hν hq hΦ hfinJ hex
  tfae_finish

/-- Explicit two-way equivalence form of `veliev_rieszBasis_tfae`. -/
theorem veliev_rieszBasis_iff {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) :
    (∃ A B : ℝ, IsRieszBasis ℂ Φ A B) ↔
      HasFiniteJordanChains ν q ∧ ∀ j : Fin 2,
        AsympSimOn {m : ℕ | IsSimplePairAt ν q m}
          (fun m ↦ ⟪hillMode ν (m : ℤ), normalPairVec hΦ j m⟫_ℂ)
          (fun m ↦ ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), normalPairVec hΦ j m⟫_ℂ) :=
  (veliev_rieszBasis_tfae hν hq hΦ).out 1 2

end Papers.arxiv_1407_0216.SturmLiouville

end
