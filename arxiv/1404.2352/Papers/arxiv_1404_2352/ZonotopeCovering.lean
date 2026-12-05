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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1404_2352.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Zonotope Feasibility, Gaussian Channel Concentration, and Sphere Covering

This module establishes deterministic Hahn–Banach zonotope feasibility criteria, transpose
invariance of the i.i.d. Gaussian channel measure `gaussianChannelMeasure`, single-direction
upper $\ell_2^2$ and lower $\ell_1$ exponential tail bounds, and a sphere-covering union bound
yielding high-probability uniform $\ell_1$ lower bounds on $\mathbf{H}^\top \mathbf{v}$ for
unit vectors $\mathbf{v} \in \mathbb{S}^{m-1}$.

## Main declarations

- `exists_mem_box_mulVec_eq_of_dual_le`, `exists_mem_box_mulVec_eq_of_norm_le_inf_l1`:
  Hahn–Banach zonotope feasibility from dual $\ell_1$ lower bounds.
- `measurePreserving_transpose_gaussianChannelMeasure`,
  `map_transpose_mulVec_gaussianChannelMeasure`: transpose invariance and unit-direction law
  under `gaussianChannelMeasure`.
- `gaussian_col_sq_sum_tail_le`, `integral_exp_neg_16_abs_gaussianReal_le`,
  `gaussian_col_l1_sum_tail_le`: single-direction Gaussian tail bounds.
- `sphereCoverNet`, `goodChannelSet`, `exists_goodChannelSet_measureReal_ge`: high-probability
  measurable event on which $\mathbf{H}^\top$ satisfies a uniform $\ell_1$ lower bound over
  $\mathbb{S}^{m-1}$.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_1404_2352

/-! ### Section 1: Hahn–Banach Zonotope Feasibility -/

/-- Dual Hahn–Banach characterization of zonotope membership: if every unit vector
$v \in \mathbb{R}^m$ satisfies $|\langle v, b\rangle| \le r \|\mathbf{H}^\top v\|_1$, then
there exists $u \in [-r, r]^n$ with $\mathbf{H} u = b$. -/
theorem exists_mem_box_mulVec_eq_of_dual_le {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hdual : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 →
      |∑ i : Fin m, v i * b i| ≤ r * ∑ j : Fin n, |∑ i : Fin m, H i j * v i|) :
    ∃ u : Fin n → ℝ, (∀ j, |u j| ≤ r) ∧ H.mulVec u = b := by
  let B : Set (Fin n → ℝ) := {u | ∀ j : Fin n, |u j| ≤ r}
  have hB_eq : B = Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-r) r) := by
    ext u
    simp only [B, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hB_compact : IsCompact B := by
    rw [hB_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_convex : Convex ℝ B := by
    rw [hB_eq]
    exact convex_pi fun _ _ ↦ convex_Icc (-r) r
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin H)
  have hT_apply : ∀ u : Fin n → ℝ, T u = WithLp.toLp 2 (H.mulVec u) := fun _ ↦ rfl
  let K : Set (EuclideanSpace ℝ (Fin m)) := T '' B
  have hK_compact : IsCompact K := hB_compact.image T.continuous_of_finiteDimensional
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_convex : Convex ℝ K := hB_convex.linear_image T
  by_cases hbK : WithLp.toLp 2 b ∈ K
  · rcases hbK with ⟨u, huB, huEq⟩
    refine ⟨u, huB, ?_⟩
    exact (WithLp.toLp_injective 2) (by simpa [hT_apply] using huEq)
  · obtain ⟨f, s, hfK, hsb⟩ :=
      geometric_hahn_banach_closed_point hK_convex hK_closed hbK
    let v₀ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ f (EuclideanSpace.single i (1 : ℝ)))
    have hf_eq : ∀ y : EuclideanSpace ℝ (Fin m), f y = ∑ i : Fin m, v₀ i * y i := by
      intro y
      have hy : y = ∑ i : Fin m, y i • EuclideanSpace.single i (1 : ℝ) := by
        ext i
        simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h0K : (0 : EuclideanSpace ℝ (Fin m)) ∈ K := by
      refine ⟨0, fun j ↦ by simpa using hr, ?_⟩
      simp [hT_apply]
    have hf_pos : 0 < f (WithLp.toLp 2 b) := by
      have h0s : f 0 < s := hfK 0 h0K
      rw [map_zero] at h0s
      linarith
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have : f (WithLp.toLp 2 b) = 0 := by simp [hf_eq, hv0]
      linarith
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let v : EuclideanSpace ℝ (Fin m) := ‖v₀‖⁻¹ • v₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv₀_pos, inv_mul_cancel₀ hv₀_pos.ne']
    let u : Fin n → ℝ := fun j ↦ if 0 ≤ ∑ i : Fin m, H i j * v i then r else -r
    have huB : u ∈ B := by
      intro j
      simp only [u]
      split_ifs <;> simp [abs_of_nonneg hr]
    have hTu_lt : f (T u) < f (WithLp.toLp 2 b) := (hfK (T u) ⟨u, huB, rfl⟩).trans hsb
    have hscaled_lt : ‖v₀‖⁻¹ * f (T u) < ‖v₀‖⁻¹ * f (WithLp.toLp 2 b) :=
      mul_lt_mul_of_pos_left hTu_lt (inv_pos.mpr hv₀_pos)
    have hscale_eval : ∀ w : Fin m → ℝ,
        ‖v₀‖⁻¹ * f (WithLp.toLp 2 w) = ∑ i : Fin m, v i * w i := by
      intro w
      rw [hf_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, mul_assoc]
    have hTu_val : ‖v₀‖⁻¹ * f (T u) = r * ∑ j : Fin n, |∑ i : Fin m, H i j * v i| := by
      rw [hT_apply, hscale_eval]
      have hswap : ∑ i : Fin m, v i * H.mulVec u i =
          ∑ j : Fin n, u j * ∑ i : Fin m, H i j * v i := by
        calc
          ∑ i : Fin m, v i * H.mulVec u i
              = ∑ i : Fin m, ∑ j : Fin n, v i * (H i j * u j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          _ = ∑ j : Fin n, ∑ i : Fin m, v i * (H i j * u j) := Finset.sum_comm
          _ = ∑ j : Fin n, u j * ∑ i : Fin m, H i j * v i := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]
      · rw [abs_of_neg (not_le.mp hsign)]; ring
    have hb_val : ‖v₀‖⁻¹ * f (WithLp.toLp 2 b) = ∑ i : Fin m, v i * b i := hscale_eval b
    have hbound := hdual v hv_norm
    have hle_abs : ∑ i : Fin m, v i * b i ≤ |∑ i : Fin m, v i * b i| := le_abs_self _
    linarith

/-- Corollary of Hahn–Banach zonotope feasibility using Cauchy–Schwarz and a uniform lower
bound $c_1 \le \|\mathbf{H}^\top v\|_1$ over unit vectors $v \in \mathbb{S}^{m-1}$. -/
theorem exists_mem_box_mulVec_eq_of_norm_le_inf_l1 {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {r c₁ : ℝ} (hr : 0 ≤ r)
    (hb : ‖WithLp.toLp 2 b‖ ≤ r * c₁)
    (hinf : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 →
      c₁ ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v i|) :
    ∃ u : Fin n → ℝ, (∀ j, |u j| ≤ r) ∧ H.mulVec u = b := by
  refine exists_mem_box_mulVec_eq_of_dual_le H b hr fun v hv ↦ ?_
  have hinner : ∑ i : Fin m, v i * b i = ⟪v, WithLp.toLp 2 b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  calc
    |∑ i : Fin m, v i * b i| = |⟪v, WithLp.toLp 2 b⟫| := by rw [hinner]
    _ ≤ ‖v‖ * ‖WithLp.toLp 2 b‖ := abs_real_inner_le_norm v (WithLp.toLp 2 b)
    _ = ‖WithLp.toLp 2 b‖ := by rw [hv, one_mul]
    _ ≤ r * c₁ := hb
    _ ≤ r * ∑ j : Fin n, |∑ i : Fin m, H i j * v i| :=
      mul_le_mul_of_nonneg_left (hinf v hv) hr

/-! ### Section 2: Transpose Invariance of the Gaussian Channel Measure -/

/-- Measurable equivalence flattening an $m \times n$ matrix into a function on
$\mathrm{Fin}\, m \times \mathrm{Fin}\, n$. -/
private def uncurryMatrixEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ᵐ (Fin m × Fin n → ℝ) where
  toFun H p := H p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv f := by ext ⟨i, j⟩; rfl
  measurable_toFun := by
    change Measurable (fun (H : Fin m → Fin n → ℝ) (p : Fin m × Fin n) ↦ H p.1 p.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (f : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin n) ↦ f (i, j))
    fun_prop

/-- Flattening `gaussianChannelMeasure m n` yields the i.i.d. product Gaussian measure on
$\mathrm{Fin}\, m \times \mathrm{Fin}\, n$. -/
private lemma measurePreserving_uncurryMatrixEquiv (m n : ℕ) :
    MeasurePreserving (uncurryMatrixEquiv m n)
      (gaussianChannelMeasure m n)
      (Measure.pi fun _ : Fin m × Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨(uncurryMatrixEquiv m n).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (uncurryMatrixEquiv m n).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (uncurryMatrixEquiv m n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin m ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
    ext H
    constructor
    · intro h i _ j _
      exact h (i, j) trivial
    · rintro h ⟨i, j⟩ _
      exact h i trivial j trivial
  rw [hpre, gaussianChannelMeasure_def]
  change (Measure.pi fun _ : Fin m ↦ gaussianRowMeasure n)
      (Set.univ.pi fun i : Fin m ↦ Set.univ.pi fun j : Fin n ↦ s (i, j)) = _
  rw [Measure.pi_pi]
  simp_rw [gaussianRowMeasure_def, Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin m × Fin n ↦
    ProbabilityTheory.gaussianReal 0 1 (s p)).symm

/-- The transpose map $\mathbf{H} \mapsto \mathbf{H}^\top$ preserves the i.i.d. standard
Gaussian channel measure. -/
theorem measurePreserving_transpose_gaussianChannelMeasure (m n : ℕ) :
    MeasurePreserving (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ)
      (gaussianChannelMeasure m n) (gaussianChannelMeasure n m) := by
  have h1 := measurePreserving_uncurryMatrixEquiv m n
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin m ↦ ProbabilityTheory.gaussianReal 0 1)
    (Equiv.prodComm (Fin m) (Fin n))
  have h3 := (measurePreserving_uncurryMatrixEquiv n m).symm
  have hcomp := (h3.comp (h2.comp h1))
  have hfun : (⇑(uncurryMatrixEquiv n m).symm ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin m ↦ ℝ)
        (Equiv.prodComm (Fin m) (Fin n))) ∘
      ⇑(uncurryMatrixEquiv m n)) =
      (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) := by
    ext H j i
    rfl
  rwa [hfun] at hcomp

/-- For any unit vector $v \in \mathbb{S}^{m-1}$, the column-dot-product vector
$j \mapsto \sum_{i=1}^m H_{i,j} v_i$ under `gaussianChannelMeasure m n` has law
`gaussianRowMeasure n`. -/
theorem map_transpose_mulVec_gaussianChannelMeasure {m n : ℕ} (v : EuclideanSpace ℝ (Fin m))
    (hv : ‖v‖ = 1) :
    (gaussianChannelMeasure m n).map (fun H j ↦ ∑ i : Fin m, H i j * v i) =
      gaussianRowMeasure n := by
  have hcomp : (fun (H : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) ↦ ∑ i : Fin m, H i j * v i) =
      (fun (G : Matrix (Fin n) (Fin m) ℝ) (j : Fin n) ↦ ∑ i : Fin m, G j i * v i) ∘
        Matrix.transpose := rfl
  have hrow_meas : Measurable (fun (h : Fin m → ℝ) ↦ ∑ i : Fin m, h i * v i) := by fun_prop
  have hG_meas : Measurable
      (fun (G : Matrix (Fin n) (Fin m) ℝ) (j : Fin n) ↦ ∑ i : Fin m, G j i * v i) := by
    change Measurable (fun (G : Fin n → Fin m → ℝ) j ↦ ∑ i : Fin m, G j i * v i)
    fun_prop
  have hmp := measurePreserving_transpose_gaussianChannelMeasure m n
  rw [hcomp, ← Measure.map_map hG_meas hmp.measurable, hmp.map_eq, gaussianChannelMeasure_def]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianRowMeasure m)
    (f := fun (_ : Fin n) (h : Fin m → ℝ) ↦ ∑ i : Fin m, h i * v i)
    (fun _ ↦ hrow_meas.aemeasurable)
  change (Measure.pi fun _ : Fin n ↦ gaussianRowMeasure m).map
      (fun G j ↦ ∑ i : Fin m, G j i * v i) = gaussianRowMeasure n
  rw [hpi, gaussianRowMeasure_def n]
  refine congrArg (Measure.pi (α := fun _ : Fin n ↦ ℝ)) (funext fun _ ↦ ?_)
  rw [map_dotProduct_gaussianRowMeasure (WithLp.ofLp v)]
  congr 1
  apply NNReal.coe_injective
  change sqNorm (WithLp.ofLp v) = 1
  rw [sqNorm_eq_euclidean_norm_sq, hv, one_pow]

/-! ### Section 3: Single-Direction Gaussian Upper and $\ell_1$ Lower Tail Bounds -/

/-- Upper tail bound on the chi-squared sum $\sum_{j=1}^n (\sum_{i=1}^m H_{i,j} v_i)^2$ along
a fixed unit direction $v \in \mathbb{S}^{m-1}$. -/
theorem gaussian_col_sq_sum_tail_le {m n : ℕ} (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) :
    (gaussianChannelMeasure m n).real
        {H | 4 * (n : ℝ) < ∑ j : Fin n, (∑ i : Fin m, H i j * v i) ^ 2} ≤
      (Real.exp (-1) * Real.sqrt 2) ^ n := by
  let φ : Matrix (Fin m) (Fin n) ℝ → Fin n → ℝ := fun H j ↦ ∑ i : Fin m, H i j * v i
  have hφ : Measurable φ := by
    change Measurable (fun (H : Fin m → Fin n → ℝ) j ↦ ∑ i : Fin m, H i j * v i)
    fun_prop
  let A : Set (Fin n → ℝ) := {z | 4 * (n : ℝ) < ∑ j : Fin n, (z j) ^ 2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : {H : Matrix (Fin m) (Fin n) ℝ |
      4 * (n : ℝ) < ∑ j : Fin n, (∑ i : Fin m, H i j * v i) ^ 2} = φ ⁻¹' A := rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply hφ hA_meas,
    map_transpose_mulVec_gaussianChannelMeasure v hv, ← Measure.real_def]
  have hint_set : (1 / 4 : ℝ) ∈ ProbabilityTheory.integrableExpSet
      (fun z : Fin n → ℝ ↦ ∑ j : Fin n, (1 : ℝ) * (z j) ^ 2) (gaussianRowMeasure n) := by
    rw [gaussianRowMeasure_def,
      TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
    intro _
    norm_num
  have hint : Integrable (fun z : Fin n → ℝ ↦
      Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2)) (gaussianRowMeasure n) := by
    simpa [ProbabilityTheory.integrableExpSet] using hint_set
  have hmgf : ∫ z : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2)
      ∂(gaussianRowMeasure n) = (Real.sqrt 2) ^ n := by
    have h := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
      (w := fun _ : Fin n ↦ (1 : ℝ)) (t := (1 / 4 : ℝ)) (fun _ ↦ by norm_num)
    simp only [ProbabilityTheory.mgf, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    rw [gaussianRowMeasure_def, h]
    congr 1
    have h1 : (1 - 2 * (1 / 4 : ℝ) * 1) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  have hmarkov : Real.exp (n : ℝ) * (gaussianRowMeasure n).real A ≤
      ∫ z : Fin n → ℝ, Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2)
        ∂(gaussianRowMeasure n) := by
    have hle : ∀ z ∈ A, Real.exp (n : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2) := by
      intro z hz
      apply Real.exp_le_exp.mpr
      simp only [A, Set.mem_ofPred_eq] at hz
      linarith
    calc
      Real.exp (n : ℝ) * (gaussianRowMeasure n).real A
          = ∫ _ in A, Real.exp (n : ℝ) ∂(gaussianRowMeasure n) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A, Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2) ∂(gaussianRowMeasure n) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hA_meas hle
      _ ≤ ∫ z, Real.exp ((1 / 4 : ℝ) * ∑ j : Fin n, (z j) ^ 2) ∂(gaussianRowMeasure n) :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [hmgf] at hmarkov
  have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have hmul : (gaussianRowMeasure n).real A ≤ Real.exp (-(n : ℝ)) * (Real.sqrt 2) ^ n := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' hexp_pos]
    exact hmarkov
  have hpow : Real.exp (-(n : ℝ)) * (Real.sqrt 2) ^ n = (Real.exp (-1) * Real.sqrt 2) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rwa [hpow] at hmul

/-- Moment generating bound $\mathbb{E}[\exp(-16 |Z|)] \le 13 / 40$ for
$Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_exp_neg_16_abs_gaussianReal_le :
    ∫ z : ℝ, Real.exp (-16 * |z|) ∂(ProbabilityTheory.gaussianReal 0 1) ≤ (13 / 40 : ℝ) := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let S : Set ℝ := Set.Icc (-(1 / 8 : ℝ)) (1 / 8)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hf_meas : Measurable (fun z : ℝ ↦ Real.exp (-16 * |z|)) := by fun_prop
  have hf_int : Integrable (fun z : ℝ ↦ Real.exp (-16 * |z|)) γ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by have := abs_nonneg z; linarith)
  have hsplit : ∫ z : ℝ, Real.exp (-16 * |z|) ∂γ =
      (∫ z in S, Real.exp (-16 * |z|) ∂γ) + (∫ z in Sᶜ, Real.exp (-16 * |z|) ∂γ) :=
    (integral_add_compl hS_meas hf_int).symm
  have hpart1 : ∫ z in S, Real.exp (-16 * |z|) ∂γ ≤ (1 / 8 : ℝ) := by
    have hle1 : ∫ z in S, Real.exp (-16 * |z|) ∂γ ≤ γ.real S := by
      calc
        ∫ z in S, Real.exp (-16 * |z|) ∂γ ≤ ∫ _ in S, (1 : ℝ) ∂γ :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp)) hS_meas
            fun z _ ↦ Real.exp_le_one_iff.mpr (by have := abs_nonneg z; linarith)
        _ = γ.real S := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hmeasS : γ.real S ≤ (1 / 8 : ℝ) := by
      have hpdf_le : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z ≤ (1 / 2 : ℝ) := by
        intro z
        rw [ProbabilityTheory.gaussianPDFReal_def]
        have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have h4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi * (1 : ℝ≥0) := by
            simp only [NNReal.coe_one, mul_one]
            linarith
          exact (Real.le_sqrt (by norm_num) (by linarith)).mpr h4
        have hinv : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hsqrt
        have hexp : Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        calc
          (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0)))
              ≤ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (1 / 2 : ℝ) := by simpa using hinv
      have hγ_eq : γ.real S = ∫ z in S, ProbabilityTheory.gaussianPDFReal 0 1 z ∂volume := by
        rw [Measure.real_def,
          show γ = volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) from
            ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ hS_meas, ProbabilityTheory.gaussianPDF_def]
        exact (integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)
          (ProbabilityTheory.measurable_gaussianPDFReal 0 1).aestronglyMeasurable).symm
      rw [hγ_eq]
      have hpdf_int : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) S volume :=
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      have hvolS : volume.real S = (1 / 4 : ℝ) := by
        simp [S]
        norm_num
      calc
        ∫ z in S, ProbabilityTheory.gaussianPDFReal 0 1 z ∂volume
            ≤ ∫ _ in S, (1 / 2 : ℝ) ∂volume :=
          setIntegral_mono_on hpdf_int
            (integrableOn_const (by simp [S])) hS_meas
            fun z _ ↦ hpdf_le z
        _ = volume.real S * (1 / 2 : ℝ) := by rw [setIntegral_const, smul_eq_mul]
        _ = (1 / 8 : ℝ) := by rw [hvolS]; norm_num
    exact hle1.trans hmeasS
  have hpart2 : ∫ z in Sᶜ, Real.exp (-16 * |z|) ∂γ ≤ (1 / 5 : ℝ) := by
    have hexp2 : Real.exp (-2 : ℝ) ≤ (1 / 5 : ℝ) := by
      have hq : (5 : ℝ) ≤ Real.exp 2 := by
        have h := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
        linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hq
    calc
      ∫ z in Sᶜ, Real.exp (-16 * |z|) ∂γ ≤ ∫ _ in Sᶜ, (1 / 5 : ℝ) ∂γ := by
        refine setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
          hS_meas.compl fun z hz ↦ ?_
        have habs : (1 / 8 : ℝ) < |z| := by
          rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hz
          rcases hz with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (Real.exp_le_exp.mpr (by linarith)).trans hexp2
      _ = γ.real Sᶜ * (1 / 5 : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (1 / 5 : ℝ) := by
        have hle1 : γ.real Sᶜ ≤ 1 := by
          simpa only [probReal_univ] using measureReal_mono (μ := γ) (Set.subset_univ Sᶜ)
        linarith
      _ = (1 / 5 : ℝ) := one_mul _
  linarith

/-- Lower tail bound on the $\ell_1$ norm $\sum_{j=1}^n |\sum_{i=1}^m H_{i,j} v_i|$ along
a fixed unit direction $v \in \mathbb{S}^{m-1}$. -/
theorem gaussian_col_l1_sum_tail_le {m n : ℕ} (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) :
    (gaussianChannelMeasure m n).real
        {H | ∑ j : Fin n, |∑ i : Fin m, H i j * v i| < (n : ℝ) / 32} ≤
      (13 / 20 : ℝ) ^ n := by
  let φ : Matrix (Fin m) (Fin n) ℝ → Fin n → ℝ := fun H j ↦ ∑ i : Fin m, H i j * v i
  have hφ : Measurable φ := by
    change Measurable (fun (H : Fin m → Fin n → ℝ) j ↦ ∑ i : Fin m, H i j * v i)
    fun_prop
  let A : Set (Fin n → ℝ) := {z | ∑ j : Fin n, |z j| < (n : ℝ) / 32}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (by fun_prop) measurable_const
  have hpre : {H : Matrix (Fin m) (Fin n) ℝ |
      ∑ j : Fin n, |∑ i : Fin m, H i j * v i| < (n : ℝ) / 32} = φ ⁻¹' A := rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply hφ hA_meas,
    map_transpose_mulVec_gaussianChannelMeasure v hv, ← Measure.real_def]
  have hmeas_exp : Measurable (fun z : Fin n → ℝ ↦ Real.exp (-16 * ∑ j : Fin n, |z j|)) := by
    fun_prop
  have hint : Integrable (fun z : Fin n → ℝ ↦
      Real.exp (-16 * ∑ j : Fin n, |z j|)) (gaussianRowMeasure n) := by
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have hnn : 0 ≤ ∑ j : Fin n, |z j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith)
  have hmarkov : Real.exp (-(n : ℝ) / 2) * (gaussianRowMeasure n).real A ≤
      ∫ z : Fin n → ℝ, Real.exp (-16 * ∑ j : Fin n, |z j|) ∂(gaussianRowMeasure n) := by
    have hle : ∀ z ∈ A, Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-16 * ∑ j : Fin n, |z j|) := by
      intro z hz
      apply Real.exp_le_exp.mpr
      simp only [A, Set.mem_ofPred_eq] at hz
      linarith
    calc
      Real.exp (-(n : ℝ) / 2) * (gaussianRowMeasure n).real A
          = ∫ _ in A, Real.exp (-(n : ℝ) / 2) ∂(gaussianRowMeasure n) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A, Real.exp (-16 * ∑ j : Fin n, |z j|) ∂(gaussianRowMeasure n) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hA_meas hle
      _ ≤ ∫ z, Real.exp (-16 * ∑ j : Fin n, |z j|) ∂(gaussianRowMeasure n) :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hprod_eq : (∫ z : Fin n → ℝ, Real.exp (-16 * ∑ j : Fin n, |z j|) ∂(gaussianRowMeasure n)) =
      (∫ x : ℝ, Real.exp (-16 * |x|) ∂(ProbabilityTheory.gaussianReal 0 1)) ^ n := by
    have hrew : (fun z : Fin n → ℝ ↦ Real.exp (-16 * ∑ j : Fin n, |z j|)) =
        fun z : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp (-16 * |z j|) := by
      ext z
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hrew, gaussianRowMeasure_def,
      integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : ℝ) ↦ Real.exp (-16 * |x|))]
    simp
  have hprod_le : (∫ x : ℝ, Real.exp (-16 * |x|) ∂(ProbabilityTheory.gaussianReal 0 1)) ^ n ≤
      (13 / 40 : ℝ) ^ n := by
    refine pow_le_pow_left₀ ?_ integral_exp_neg_16_abs_gaussianReal_le n
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      have := Real.exp_one_lt_d9
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hcomb : (gaussianRowMeasure n).real A ≤ Real.exp ((n : ℝ) / 2) * (13 / 40 : ℝ) ^ n := by
    have h1 : Real.exp (-(n : ℝ) / 2) * (gaussianRowMeasure n).real A ≤ (13 / 40 : ℝ) ^ n :=
      hmarkov.trans (hprod_eq.le.trans hprod_le)
    calc
      (gaussianRowMeasure n).real A
          = Real.exp ((n : ℝ) / 2) * (Real.exp (-(n : ℝ) / 2) * (gaussianRowMeasure n).real A) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
      _ ≤ Real.exp ((n : ℝ) / 2) * (13 / 40 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hpow : Real.exp ((n : ℝ) / 2) * (13 / 40 : ℝ) ^ n =
      (Real.exp (1 / 2 : ℝ) * (13 / 40 : ℝ)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  calc
    (gaussianRowMeasure n).real A ≤ (Real.exp (1 / 2 : ℝ) * (13 / 40 : ℝ)) ^ n := by
      rwa [hpow] at hcomb
    _ ≤ (13 / 20 : ℝ) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      linarith

/-! ### Section 4: Sphere Covering Net and Uniform $\ell_1$ Lower Bound -/

/-- A chosen finite $\eta$-covering net of the unit sphere $\mathbb{S}^{m-1} \subset \mathbb{R}^m$
obtained from `TauCeti.exists_finset_isCover_sphere`. -/
def sphereCoverNet (m : ℕ) (η : ℝ≥0) (hη : η ≠ 0) : Finset (EuclideanSpace ℝ (Fin m)) :=
  Classical.choose (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin m)) hη)

/-- Every point of `sphereCoverNet m η hη` lies on the unit sphere $\mathbb{S}^{m-1}$. -/
theorem sphereCoverNet_subset_sphere (m : ℕ) (η : ℝ≥0) (hη : η ≠ 0) :
    (sphereCoverNet m η hη : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1 :=
  (Classical.choose_spec (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin m)) hη)).1

/-- Every unit vector in $\mathbb{S}^{m-1}$ is within distance $\eta$ of `sphereCoverNet m η hη`. -/
theorem exists_mem_sphereCoverNet_dist_le (m : ℕ) (η : ℝ≥0) (hη : η ≠ 0)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1) :
    ∃ v₀ ∈ sphereCoverNet m η hη, ‖v - v₀‖ ≤ (η : ℝ) := by
  have hcov := (Classical.choose_spec (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin m)) hη)).2.1
  have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by simp [hv]
  obtain ⟨v₀, hv₀_mem, hv₀_dist⟩ := hcov hv_sph
  refine ⟨v₀, hv₀_mem, ?_⟩
  rw [← dist_eq_norm]
  exact edist_le_coe.mp hv₀_dist

/-- Cardinality bound $|N| \le (1 + 2 / \eta)^m$ for `sphereCoverNet m η hη`. -/
theorem card_sphereCoverNet_le (m : ℕ) (η : ℝ≥0) (hη : η ≠ 0) :
    ((sphereCoverNet m η hη).card : ℝ) ≤ (1 + 2 / (η : ℝ)) ^ m := by
  have h := (Classical.choose_spec (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin m)) hη)).2.2
  exact h.trans_eq (by rw [finrank_euclideanSpace_fin])

/-- Good channel event on which $\mathbf{H}^\top$ is bounded on the $1/4$-sphere net and
has $\ell_1$ norm at least $n / 32$ on the $1/300$-sphere net. -/
def goodChannelSet (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  (⋂ v ∈ sphereCoverNet m (1 / 4 : ℝ≥0) (by norm_num),
      {H : Matrix (Fin m) (Fin n) ℝ |
        ∑ j : Fin n, (∑ i : Fin m, H i j * v i) ^ 2 ≤ 4 * (n : ℝ)}) ∩
    (⋂ v ∈ sphereCoverNet m (1 / 300 : ℝ≥0) (by norm_num),
      {H : Matrix (Fin m) (Fin n) ℝ |
        (n : ℝ) / 32 ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v i|})

/-- Defining formula for `goodChannelSet`. -/
theorem goodChannelSet_def (m n : ℕ) : goodChannelSet m n =
    (⋂ v ∈ sphereCoverNet m (1 / 4 : ℝ≥0) (by norm_num),
      {H : Matrix (Fin m) (Fin n) ℝ |
        ∑ j : Fin n, (∑ i : Fin m, H i j * v i) ^ 2 ≤ 4 * (n : ℝ)}) ∩
    (⋂ v ∈ sphereCoverNet m (1 / 300 : ℝ≥0) (by norm_num),
      {H : Matrix (Fin m) (Fin n) ℝ |
        (n : ℝ) / 32 ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v i|}) := by rfl

/-- The event `goodChannelSet m n` is measurable. -/
theorem measurableSet_goodChannelSet (m n : ℕ) : MeasurableSet (goodChannelSet m n) := by
  rw [goodChannelSet_def]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun v _ ↦ ?_
    exact measurableSet_le (by fun_prop) measurable_const
  · refine Finset.measurableSet_biInter _ fun v _ ↦ ?_
    exact measurableSet_le measurable_const (by fun_prop)

/-- Deterministic net-to-sphere bootstrap: every matrix $H \in \mathrm{goodChannelSet}\; m\; n$
satisfies the uniform $\ell_1$ lower bound $n / 50 \le \|\mathbf{H}^\top v\|_1$ for all
unit vectors $v \in \mathbb{S}^{m-1}$. -/
theorem uniform_l1_lower_bound_of_mem_goodChannelSet {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : H ∈ goodChannelSet m n) (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) :
    (n : ℝ) / 50 ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v i| := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin H.transpose).comp
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)).toContinuousLinearMap
  have hL_apply : ∀ (w : EuclideanSpace ℝ (Fin m)) (j : Fin n),
      L w j = ∑ i : Fin m, H i j * w i := by
    intro w j
    simp [L, Matrix.vecMul, dotProduct, mul_comm]
  have hL_norm_sq : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖L w‖ ^ 2 = ∑ j : Fin n, (∑ i : Fin m, H i j * w i) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hL_apply]
  have hL_net1 : ∀ w ∈ sphereCoverNet m (1 / 4 : ℝ≥0) (by norm_num),
      ‖L w‖ ≤ 2 * Real.sqrt n := by
    intro w hw
    have hmem : ∑ j : Fin n, (∑ i : Fin m, H i j * w i) ^ 2 ≤ 4 * (n : ℝ) := by
      have h1 := hH.1
      simp only [Set.mem_iInter] at h1
      exact h1 w hw
    have hsq : ‖L w‖ ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
      rw [hL_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    nlinarith [norm_nonneg (L w), Real.sqrt_nonneg (n : ℝ)]
  have hL_opNorm : ‖L‖ ≤ (8 / 3 : ℝ) * Real.sqrt n := by
    have hbound : ‖L‖ ≤ 2 * Real.sqrt n + (1 / 4 : ℝ) * ‖L‖ := by
      refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun w ↦ ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let u : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
        obtain ⟨u₀, hu₀_mem, hdist⟩ :=
          exists_mem_sphereCoverNet_dist_le m (1 / 4 : ℝ≥0) (by norm_num) hu_norm
        have hdist' : ‖u - u₀‖ ≤ (1 / 4 : ℝ) := by simpa using hdist
        have hLu : ‖L u‖ ≤ 2 * Real.sqrt n + (1 / 4 : ℝ) * ‖L‖ := by
          have heq : L u = L u₀ + L (u - u₀) := by rw [← map_add, add_sub_cancel]
          have h1 : ‖L u‖ ≤ ‖L u₀‖ + ‖L (u - u₀)‖ := by rw [heq]; exact norm_add_le _ _
          have h2 : ‖L u₀‖ ≤ 2 * Real.sqrt n := hL_net1 u₀ hu₀_mem
          have h3 : ‖L (u - u₀)‖ ≤ ‖L‖ * (1 / 4 : ℝ) :=
            (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist' (norm_nonneg L))
          linarith
        have hLw : ‖L w‖ = ‖w‖ * ‖L u‖ := by
          have hw_eq : w = ‖w‖ • u := by
            simp [u, smul_smul, mul_inv_cancel₀ hw_pos.ne']
          conv_lhs => rw [hw_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos]
        rw [hLw, mul_comm]
        exact mul_le_mul_of_nonneg_right hLu hw_pos.le
    linarith
  obtain ⟨v₂, hv₂_mem, hdist2_nn⟩ :=
    exists_mem_sphereCoverNet_dist_le m (1 / 300 : ℝ≥0) (by norm_num) hv
  have hdist2 : ‖v - v₂‖ ≤ (1 / 300 : ℝ) := by simpa using hdist2_nn
  have hnet2 : (n : ℝ) / 32 ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v₂ i| := by
    have h2 := hH.2
    simp only [Set.mem_iInter] at h2
    exact h2 v₂ hv₂_mem
  have hl1_diff : ∑ j : Fin n, |L (v - v₂) j| ≤ (8 / 900 : ℝ) * (n : ℝ) := by
    have hcs : (∑ j : Fin n, |L (v - v₂) j|) ^ 2 ≤ (n : ℝ) * ‖L (v - v₂)‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ)) (fun j : Fin n ↦ |L (v - v₂) j|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hcs_sqrt : ∑ j : Fin n, |L (v - v₂) j| ≤ Real.sqrt n * ‖L (v - v₂)‖ := by
      have hsq : (∑ j : Fin n, |L (v - v₂) j|) ^ 2 ≤ (Real.sqrt n * ‖L (v - v₂)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hcs
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin n ↦ |L (v - v₂) j|)
          fun _ _ ↦ abs_nonneg _,
        mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (norm_nonneg (L (v - v₂)))]
    calc
      ∑ j : Fin n, |L (v - v₂) j| ≤ Real.sqrt n * ‖L (v - v₂)‖ := hcs_sqrt
      _ ≤ Real.sqrt n * (‖L‖ * ‖v - v₂‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt n * (((8 / 3 : ℝ) * Real.sqrt n) * (1 / 300 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul hL_opNorm hdist2 (norm_nonneg _) (by positivity)
      _ = (8 / 900 : ℝ) * (Real.sqrt n) ^ 2 := by ring
      _ = (8 / 900 : ℝ) * (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have htri : ∑ j : Fin n, |∑ i : Fin m, H i j * v₂ i| - ∑ j : Fin n, |L (v - v₂) j| ≤
      ∑ j : Fin n, |∑ i : Fin m, H i j * v i| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq : (∑ i : Fin m, H i j * v₂ i) = (∑ i : Fin m, H i j * v i) - L (v - v₂) j := by
      rw [hL_apply]
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have habs : |∑ i : Fin m, H i j * v₂ i| ≤ |∑ i : Fin m, H i j * v i| + |L (v - v₂) j| := by
      rw [heq]
      exact abs_sub _ _
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Elementary exponential-vs-polynomial inequality: if $2000 m \le n$, then
$601^m \cdot (13 / 20)^n \le (7 / 10)^n$. -/
private lemma pow_601_mul_pow_13_div_20_le {m n : ℕ} (hm_le : 2000 * m ≤ n) :
    (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n ≤ (7 / 10 : ℝ) ^ n := by
  have hbern : (2 : ℝ) ≤ (14 / 13 : ℝ) ^ 13 := by
    have h := one_add_mul_le_pow (a := (1 / 13 : ℝ)) (by norm_num) 13
    have h1 : (1 : ℝ) + 1 / 13 = 14 / 13 := by norm_num
    have h2 : (1 : ℝ) + (13 : ℕ) * (1 / 13 : ℝ) = 2 := by norm_num
    rwa [h1, h2] at h
  have h601 : (601 : ℝ) ≤ (14 / 13 : ℝ) ^ 2000 := by
    have h10 : (1024 : ℝ) ≤ (14 / 13 : ℝ) ^ 130 := by
      have hpow10 : (2 : ℝ) ^ 10 ≤ ((14 / 13 : ℝ) ^ 13) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) hbern 10
      rw [← pow_mul] at hpow10
      norm_num at hpow10 ⊢
    have hmono : (14 / 13 : ℝ) ^ 130 ≤ (14 / 13 : ℝ) ^ 2000 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (by norm_num : (601 : ℝ) ≤ 1024).trans (h10.trans hmono)
  have hpowm : (601 : ℝ) ^ m ≤ (14 / 13 : ℝ) ^ n := by
    calc
      (601 : ℝ) ^ m ≤ ((14 / 13 : ℝ) ^ 2000) ^ m := pow_le_pow_left₀ (by norm_num) h601 m
      _ = (14 / 13 : ℝ) ^ (2000 * m) := (pow_mul _ _ _).symm
      _ ≤ (14 / 13 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hm_le
  calc
    (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n ≤ (14 / 13 : ℝ) ^ n * (13 / 20 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hpowm (by positivity)
    _ = ((14 / 13 : ℝ) * (13 / 20 : ℝ)) ^ n := (mul_pow _ _ _).symm
    _ = (7 / 10 : ℝ) ^ n := by norm_num

/-- High-probability measure lower bound for `goodChannelSet m n` whenever $2000 m \le n$. -/
theorem measureReal_goodChannelSet_ge {m n : ℕ} (hm_le : 2000 * m ≤ n) :
    1 - 2 * (7 / 10 : ℝ) ^ n ≤ (gaussianChannelMeasure m n).real (goodChannelSet m n) := by
  let N1 : Finset (EuclideanSpace ℝ (Fin m)) := sphereCoverNet m (1 / 4 : ℝ≥0) (by norm_num)
  let N2 : Finset (EuclideanSpace ℝ (Fin m)) := sphereCoverNet m (1 / 300 : ℝ≥0) (by norm_num)
  let B1 : EuclideanSpace ℝ (Fin m) → Set (Matrix (Fin m) (Fin n) ℝ) := fun v ↦
    {H : Matrix (Fin m) (Fin n) ℝ | 4 * (n : ℝ) < ∑ j : Fin n, (∑ i : Fin m, H i j * v i) ^ 2}
  let B2 : EuclideanSpace ℝ (Fin m) → Set (Matrix (Fin m) (Fin n) ℝ) := fun v ↦
    {H : Matrix (Fin m) (Fin n) ℝ | ∑ j : Fin n, |∑ i : Fin m, H i j * v i| < (n : ℝ) / 32}
  have hcard1 : (N1.card : ℝ) ≤ (9 : ℝ) ^ m := by
    have h := card_sphereCoverNet_le m (1 / 4 : ℝ≥0) (by norm_num)
    have hbase : (1 : ℝ) + 2 / ((1 / 4 : ℝ≥0) : ℝ) = 9 := by norm_num
    rwa [hbase] at h
  have hcard2 : (N2.card : ℝ) ≤ (601 : ℝ) ^ m := by
    have h := card_sphereCoverNet_le m (1 / 300 : ℝ≥0) (by norm_num)
    have hbase : (1 : ℝ) + 2 / ((1 / 300 : ℝ≥0) : ℝ) = 601 := by norm_num
    rwa [hbase] at h
  have hcompl_eq : (goodChannelSet m n)ᶜ = (⋃ v ∈ N1, B1 v) ∪ (⋃ v ∈ N2, B2 v) := by
    ext H
    simp [goodChannelSet_def, N1, N2, B1, B2]
  have hpart1 : (gaussianChannelMeasure m n).real (⋃ v ∈ N1, B1 v) ≤
      (9 : ℝ) ^ m * (Real.exp (-1) * Real.sqrt 2) ^ n := by
    calc
      (gaussianChannelMeasure m n).real (⋃ v ∈ N1, B1 v)
          ≤ ∑ v ∈ N1, (gaussianChannelMeasure m n).real (B1 v) :=
        measureReal_biUnion_finset_le N1 B1
      _ ≤ ∑ _v ∈ N1, (Real.exp (-1) * Real.sqrt 2) ^ n := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvn : ‖v‖ = 1 := by
          have := sphereCoverNet_subset_sphere m (1 / 4 : ℝ≥0) (by norm_num) hv
          simpa [Metric.mem_sphere] using this
        exact gaussian_col_sq_sum_tail_le v hvn
      _ = (N1.card : ℝ) * (Real.exp (-1) * Real.sqrt 2) ^ n := by simp
      _ ≤ (9 : ℝ) ^ m * (Real.exp (-1) * Real.sqrt 2) ^ n :=
        mul_le_mul_of_nonneg_right hcard1 (by positivity)
  have hpart2 : (gaussianChannelMeasure m n).real (⋃ v ∈ N2, B2 v) ≤
      (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n := by
    calc
      (gaussianChannelMeasure m n).real (⋃ v ∈ N2, B2 v)
          ≤ ∑ v ∈ N2, (gaussianChannelMeasure m n).real (B2 v) :=
        measureReal_biUnion_finset_le N2 B2
      _ ≤ ∑ _v ∈ N2, (13 / 20 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvn : ‖v‖ = 1 := by
          have := sphereCoverNet_subset_sphere m (1 / 300 : ℝ≥0) (by norm_num) hv
          simpa [Metric.mem_sphere] using this
        exact gaussian_col_l1_sum_tail_le v hvn
      _ = (N2.card : ℝ) * (13 / 20 : ℝ) ^ n := by simp
      _ ≤ (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcard2 (by positivity)
  have hbase_le : Real.exp (-1) * Real.sqrt 2 ≤ (13 / 20 : ℝ) := by
    have hsqrt : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
      have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_left (by norm_num)).mpr this
    have hexp : Real.exp (-1) ≤ (2 / 5 : ℝ) := by
      have hgt : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) hgt
      linarith
    nlinarith [Real.exp_pos (-1 : ℝ), Real.sqrt_nonneg 2]
  have hterm1 : (9 : ℝ) ^ m * (Real.exp (-1) * Real.sqrt 2) ^ n ≤ (7 / 10 : ℝ) ^ n := by
    calc
      (9 : ℝ) ^ m * (Real.exp (-1) * Real.sqrt 2) ^ n
          ≤ (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
          (pow_le_pow_left₀ (by positivity) hbase_le n) (by positivity) (by positivity)
      _ ≤ (7 / 10 : ℝ) ^ n := pow_601_mul_pow_13_div_20_le hm_le
  have hterm2 : (601 : ℝ) ^ m * (13 / 20 : ℝ) ^ n ≤ (7 / 10 : ℝ) ^ n :=
    pow_601_mul_pow_13_div_20_le hm_le
  have hcompl_le : (gaussianChannelMeasure m n).real (goodChannelSet m n)ᶜ ≤
      2 * (7 / 10 : ℝ) ^ n := by
    rw [hcompl_eq]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hprob : (gaussianChannelMeasure m n).real (goodChannelSet m n)ᶜ =
      1 - (gaussianChannelMeasure m n).real (goodChannelSet m n) := by
    rw [probReal_compl_eq_one_sub (measurableSet_goodChannelSet m n)]
  linarith

/-- Existence of a measurable high-probability channel event $E_H$ on which $\mathbf{H}^\top$
satisfies the uniform $\ell_1$ lower bound $n / 50 \le \|\mathbf{H}^\top v\|_1$ for all unit
vectors $v \in \mathbb{S}^{m-1}$. -/
theorem exists_goodChannelSet_measureReal_ge {m n : ℕ} (hm_le : 2000 * m ≤ n) :
    ∃ E_H : Set (Matrix (Fin m) (Fin n) ℝ), MeasurableSet E_H ∧
      (1 - 2 * (7 / 10 : ℝ) ^ n ≤ (gaussianChannelMeasure m n).real E_H) ∧
      ∀ H ∈ E_H, ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 →
        (n : ℝ) / 50 ≤ ∑ j : Fin n, |∑ i : Fin m, H i j * v i| :=
  ⟨goodChannelSet m n, measurableSet_goodChannelSet m n, measureReal_goodChannelSet_ge hm_le,
    fun _ hH v hv ↦ uniform_l1_lower_bound_of_mem_goodChannelSet hH v hv⟩

end Papers.arxiv_1404_2352
